import ZesuExec.Fn.Scratch.RS.Runs
import ZesuExec.Vc.Tactics
import ZesuExec.Vc.Facts

/-!
# `scratch_arena.remap` in the obligation framework

Plan `RS` over `RS.image`, `σ = Machine` (the entry machine). Two cut points: the entry, and the
instruction after the null test of `chunks`, where the machine is the entry's but for `a3`,
which holds the chunk.
-/

namespace ZesuExec.Fn.Scratch.RS
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc ZesuExec.Fn

theorem rodata_image (m : Machine) : RodataLoaded RS.image m := fun a b h => by
  simp [RS.image, Image.rodataByte?] at h

theorem cutOK_S {P : Plan Machine RS.image} {pc : Nat} {ov : Nat → Option Sym}
    {rs : List Region} {A : Machine → Machine → Prop} {sh : Machine → Shape}
    {bud : Machine → Machine → Nat}
    (hrs : ∀ m, (sh m).map (·.2) = rs)
    (h : ∀ g m, A g m → (∀ p ∈ sh m, RegionOk p) ∧ ((sh m).map (·.1)).Pairwise Fn.Disjoint ∧
      (∀ i : Fin 32, i.val ≠ 0 → ∀ s, ov i.val = some s →
        s.eval (entryEnv m ((sh m).map (·.1))) = m.reg i) ∧
      (∀ r j, r < rs.length → j < (entryEnv m ((sh m).map (·.1))).size r →
        (m.mem ((entryEnv m ((sh m).map (·.1))).base r + BitVec.ofNat 64 j)).isSome) ∧
      m.pc.toNat = pc) :
    CutOK P (⟨pc, Fn.entryState ov rs [], A, envS sh, bud⟩ : Cut Machine) := by
  intro g m hA
  obtain ⟨hok, hd, hov, hpres, hpc⟩ := h g m hA
  have hwf := entry_wf (m := m) (ov := ov) (ks := []) (sh m) hok hd
  have hmt := entry_match (m := m) (regs := (sh m).map (·.1)) (ov := ov) (rs := rs) (ks := [])
    hov hpres (by simp)
  rw [hrs m] at hwf
  exact ⟨hwf, hmt, rodata_image m, hpc⟩

/-! ## Entry cut: region 0 is `ctx.chunks` -/

theorem cutE {P : Plan Machine RS.image} {pc : Nat} {A : Machine → Machine → Prop}
    {bud : Machine → Machine → Nat}
    (hA : ∀ g m, A g m → CtxOk m ∧ m.pc.toNat = pc) :
    CutOK P (⟨pc, SE, A, envS shapeE, bud⟩ : Cut Machine) :=
  cutOK_S (sh := shapeE) (fun _ => rfl) fun g m h => by
    obtain ⟨⟨hR, hP⟩, hpc⟩ := hA g m h
    refine ⟨by simp only [shapeE, List.mem_singleton, forall_eq]; exact regionOk_word hR.1 hR.2,
      by simp [shapeE], fun i hi s hs => ?_, fun r j hr hj => ?_, hpc⟩
    · simp only [ovE] at hs; split at hs
      · next h => cases hs; have : i = 10 := Fin.ext h; subst this
                  show m.reg 10 + 16 + BitVec.ofInt 64 (-16) = m.reg 10; simp; bv_omega
      · simp at hs
    · simp only [List.length_singleton, Nat.lt_one_iff] at hr; subst hr
      have hj8 : j < 8 := by simpa [Env.size, entryEnv, shapeE] using hj
      simpa [Env.base, entryEnv, shapeE] using hP j hj8

theorem chunks_eval {e : Machine} {S : SState} (hS : S = SE) (hwf : Env.WF (envS shapeE e e) S)
    (hm : Match (envS shapeE e e) S e) : (Sym.init 0 0 8).eval (envS shapeE e e) = chunks e := by
  subst hS
  have := word_cst hwf hm (r := 0) (off := 0) (R := wordR) rfl (by show 0 + 8 ≤ 8; decide)
  rw [show (envS shapeE e e).base 0 + BitVec.ofNat 64 0 = e.reg 10 + 16 by simp [envS, entryEnv,
    Env.base, shapeE]] at this
  exact this.symm

end ZesuExec.Fn.Scratch.RS

namespace ZesuExec.Fn.Scratch
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc ZesuExec.Fn.Scratch.RS

def rsAE (e m : Machine) : Prop := m = e ∧ m.pc.toNat = remapEntry ∧ RemapPre e
def rsAJ (e m : Machine) : Prop :=
  RemapPre e ∧ m.pc.toNat = remapJ ∧ m.mem = e.mem ∧ (∀ i : Fin 32, i.val ≠ 13 → m.reg i = e.reg i) ∧
    m.reg 13 = chunks e ∧ chunks e ≠ 0

def shapeRJ (m : Machine) : Shape := [((m.reg 13 + 8, 16), capR), ((m.reg 2 - 16, 16), frameR)]

def rsE : Cut Machine := ⟨addr% RS, SE, rsAE, envS shapeE, fun _ _ => 22⟩
def rsJ : Cut Machine := ⟨addr% RS + 0x8, SRJ, rsAJ, envS shapeRJ, fun _ _ => 20⟩

def rsPlan : Plan Machine RS.image where
  cuts := [rsE, rsJ]
  fuel := 48
  leaves := fun pc => if pc = addr% RS then rsRunE_leaves else if pc = addr% RS + 0x8 then rsRunJ_leaves
    else []
  callee := fun _ => none
  Post := RemapPost

zesu_plan RS := rsPlan

theorem RS.cut_0 : CutOK RS.plan RS.plan.cuts[0]! :=
  cutE fun _ _ h => by obtain ⟨rfl, hpc, hpre⟩ := h; exact ⟨hpre.2.1, hpc⟩

theorem RS.cut_8 : CutOK RS.plan RS.plan.cuts[1]! :=
  cutOK_S (sh := shapeRJ) (fun _ => rfl) fun e m h => by
    obtain ⟨hpre, hpc, hmem, hreg, h13, hne⟩ := h
    obtain ⟨hstk, hR, hP, hd⟩ := hpre.2.2 hne
    have h2 : m.reg 2 = e.reg 2 := hreg 2 (by decide)
    have hstk' := stack_same hstk h2 hmem
    refine ⟨?_, ?_, fun i hi s hs => ?_, fun r j hr hj => ?_, hpc⟩
    · simp only [shapeRJ, List.mem_cons, List.mem_nil_iff, or_false]
      rintro q (rfl | rfl)
      · rw [h13]; exact regionOk_cap hR.1 hR.2
      · exact regionOk_frame hstk'
    · simp only [shapeRJ, List.map_cons, List.map_nil, List.pairwise_cons, List.mem_singleton,
        forall_eq, List.Pairwise.nil, and_true, List.not_mem_nil, false_implies, implies_true]
      rw [h13, h2]; exact hd
    · simp only [ovRJ] at hs
      by_cases e13 : i.val = 13
      · simp [e13] at hs; subst hs; have : i = 13 := Fin.ext e13
        subst this; show m.reg 13 + 8 + BitVec.ofInt 64 (-8) = m.reg 13; simp; bv_omega
      by_cases e2 : i.val = 2
      · simp [e2] at hs; subst hs; have : i = 2 := Fin.ext e2
        subst this; show m.reg 2 - 16 + BitVec.ofInt 64 16 = m.reg 2; simp [BitVec.sub_add_cancel]
      simp [e13, e2] at hs
    · simp only [List.length_cons, List.length_nil] at hr
      have hr2 : r = 0 ∨ r = 1 := by omega
      rcases hr2 with rfl | rfl
      · have hj16 : j < 16 := by simpa [Env.size, entryEnv, shapeRJ] using hj
        simp only [Env.base, entryEnv, shapeRJ, List.map_cons, List.map_nil, List.getD_cons_zero, h13,
          hmem]
        exact hP j hj16
      · have hj16 : j < 16 := by simpa [Env.size, entryEnv, shapeRJ] using hj
        simp only [Env.base, entryEnv, shapeRJ, List.map_cons, List.map_nil, List.getD_cons_succ,
          List.getD_cons_zero]
        simpa using hstk'.2.2.2 j hj16

end ZesuExec.Fn.Scratch
