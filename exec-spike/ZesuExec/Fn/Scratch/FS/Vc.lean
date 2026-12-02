import ZesuExec.Fn.Scratch.FS.Runs

/-!
# `scratch_arena.free` in the obligation framework

Plan `FS` over `FS.image`, `σ = Machine` (the entry machine): the entry (budget 16) and `FS+0x8`
after the null test (budget 14), where the machine is the entry's but for `a0`, which holds the
chunk (region 0 the newest chunk's `used` word, region 1 the frame).
-/

namespace ZesuExec.Fn.Scratch
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc ZesuExec.Fn.Scratch.FS

def fsAE (e m : Machine) : Prop := m = e ∧ m.pc.toNat = freeEntry ∧ FreePre e
def fsAJ (e m : Machine) : Prop :=
  FreePre e ∧ m.pc.toNat = freeJ ∧ m.mem = e.mem ∧ (∀ i : Fin 32, i.val ≠ 10 → m.reg i = e.reg i) ∧
    m.reg 10 = chunks e ∧ chunks e ≠ 0

def shapeFJ (m : Machine) : Shape := [((m.reg 10 + 16, 8), wordR), ((m.reg 2 - 16, 16), frameR)]

def fsE : Cut Machine := ⟨addr% FS, SE, fsAE, envS shapeE, fun _ _ => 16⟩
def fsJ : Cut Machine := ⟨addr% FS + 0x8, SFJ, fsAJ, envS shapeFJ, fun _ _ => 14⟩

def fsPlan : Plan Machine FS.image where
  cuts := [fsE, fsJ]
  fuel := 32
  leaves := fun pc => if pc = addr% FS then fsRunE_leaves else if pc = addr% FS + 0x8 then fsRunJ_leaves
    else []
  callee := fun _ => none
  Post := FreePost

zesu_plan FS := fsPlan

theorem FS.cut_0 : CutOK FS.plan FS.plan.cuts[0]! :=
  cutE fun _ _ h => by obtain ⟨rfl, hpc, hpre⟩ := h; exact ⟨hpre.2.1, hpc⟩

theorem FS.cut_8 : CutOK FS.plan FS.plan.cuts[1]! :=
  cutOK_S (sh := shapeFJ) (fun _ => rfl) fun e m h => by
    obtain ⟨hpre, hpc, hmem, hreg, h10, hne⟩ := h
    obtain ⟨hstk, hR, hP, hd⟩ := hpre.2.2 hne
    have h2 : m.reg 2 = e.reg 2 := hreg 2 (by decide)
    have hstk' := stack_same hstk h2 hmem
    refine ⟨?_, ?_, fun i hi s hs => ?_, fun r j hr hj => ?_, hpc⟩
    · simp only [shapeFJ, List.mem_cons, List.mem_nil_iff, or_false]
      rintro q (rfl | rfl)
      · rw [h10]; exact regionOk_word hR.1 (by have := hR.2; omega)
      · exact regionOk_frame hstk'
    · simp only [shapeFJ, List.map_cons, List.map_nil, List.pairwise_cons, List.mem_singleton,
        forall_eq, List.Pairwise.nil, and_true, List.not_mem_nil, false_implies, implies_true]
      rw [h10, h2]; exact hd
    · simp only [ovFJ] at hs
      by_cases e10 : i.val = 10
      · simp [e10] at hs; subst hs; have : i = 10 := Fin.ext e10
        subst this; show m.reg 10 + 16 + BitVec.ofInt 64 (-16) = m.reg 10; simp; bv_omega
      by_cases e2 : i.val = 2
      · simp [e2] at hs; subst hs; have : i = 2 := Fin.ext e2
        subst this; show m.reg 2 - 16 + BitVec.ofInt 64 16 = m.reg 2; simp [BitVec.sub_add_cancel]
      simp [e10, e2] at hs
    · simp only [List.length_cons, List.length_nil] at hr
      have hr2 : r = 0 ∨ r = 1 := by omega
      rcases hr2 with rfl | rfl
      · have hj8 : j < 8 := by simpa [Env.size, entryEnv, shapeFJ] using hj
        simp only [Env.base, entryEnv, shapeFJ, List.map_cons, List.map_nil, List.getD_cons_zero, h10,
          hmem]
        exact hP j hj8
      · have hj16 : j < 16 := by simpa [Env.size, entryEnv, shapeFJ] using hj
        simp only [Env.base, entryEnv, shapeFJ, List.map_cons, List.map_nil, List.getD_cons_succ,
          List.getD_cons_zero]
        simpa using hstk'.2.2.2 j hj16

end ZesuExec.Fn.Scratch
