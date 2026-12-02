import ZesuExec.Fn.SortBlock.C9057.LvLib

/-!
# `sort.block.block__anon_9057`: the merge levels' ends (programme plan S28)

* `B9057+0x19c0` (after the 4-way branch) → `B9057+0x19cc`: `s1 = items.ptr - 24` from slot 256.
* `B9057+0x19cc` (`iterator.nextLevel()`): `decimal_step`, `numerator_step` of group size `2g`
  (`decAt_grp`), to the next level head while `decimal_step < len`, else (`2g = D`) to the
  epilogue with the items sorted (`minv_done`).
* `B9057+0x349c` (the 4-way branch's first `nextLevel` half) → `B9057+0x19c0`: `decimal_step` into
  slot 112, `s11 = items.ptr` from slot 248.
* The cut lemmas of the four level cuts (`lvF_iff`, `cutF_facts`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR)

set_option maxRecDepth 4000

/-! ## Cut lemmas -/

theorem B9057.cut_19c0 : CutOK B9057.plan B9057.plan.cuts[186]! := by
  cut_intro
  intro m mh hA
  obtain ⟨g, D, hpre, hpc, hcom, -⟩ := lvF_iff.mp hA
  exact ⟨(cutF_facts hpre hcom).1, (cutF_facts hpre hcom).2, hcom.1, hpc⟩

theorem B9057.cut_19cc : CutOK B9057.plan B9057.plan.cuts[187]! := by
  cut_intro
  intro m mh hA
  obtain ⟨g, D, hpre, hpc, hcom, -⟩ := lvF_iff.mp hA
  exact ⟨(cutF_facts hpre hcom).1, (cutF_facts hpre hcom).2, hcom.1, hpc⟩

theorem B9057.cut_1a18 : CutOK B9057.plan B9057.plan.cuts[188]! := by
  cut_intro
  intro m mh hA
  obtain ⟨g, D, hpre, hpc, hcom, -⟩ := lvF_iff.mp hA
  exact ⟨(cutF_facts hpre hcom).1, (cutF_facts hpre hcom).2, hcom.1, hpc⟩

theorem B9057.cut_349c : CutOK B9057.plan B9057.plan.cuts[189]! := by
  cut_intro
  intro m mh hA
  obtain ⟨g, D, hpre, hpc, hcom, -⟩ := lvF_iff.mp hA
  exact ⟨(cutF_facts hpre hcom).1, (cutF_facts hpre hcom).2, hcom.1, hpc⟩

/-! ## `B9057+0x19c0` → `B9057+0x19cc` -/

theorem B9057.leaf_19c0_0 : LeafGoal B9057.plan B9057.plan.cuts[186]! (B9057.plan.leaves addr% B9057 + 0x19c0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, hpre, hpc, hcom, hlv, hsl, hit, hr⟩ := lvF_iff.mp hA
  have hl28 := lvLen hpre
  simp only [Lv.regs, RegsAre] at hr
  obtain ⟨g18, g22, g27, -⟩ := hr
  have s256 : (Sym.init 0 256 8).eval (envF cfg m mh) = pmk m 24 :=
    lvSlot hsl (by simp [Lv.slots, lvBase])
  refine ⟨by simp, by dsimp only; unfold bLe; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  exit_intro
  all_goals dsimp only
  · exact he
  · refine lvF_iff.mpr ⟨g, D, hpre, he, hcom', hlv, hsl', lvItems_same hall hit, ?_⟩
    simp only [Lv.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 9).trans s256, (Rotate.reg_at hm' 18).trans g18,
      (Rotate.reg_at hm' 22).trans g22, (Rotate.reg_at hm' 27).trans g27, trivial⟩
  · unfold bLe
    rw [lvSlS hsl' (by simp [Lv.slots, lvBase]) hlv hl28, lvSlS hsl (by simp [Lv.slots, lvBase]) hlv hl28]
    omega

/-! ## The level's end `B9057+0x19cc` -/

section
variable {m mh : Machine} {g D : Nat}

theorem lvE_S2 (hlv : LvOk m g D) (hl : len m < 2 ^ 28)
    (s112 : (Sym.init 0 112 8).eval (envF cfg m mh) = w (lS m D g))
    (s128 : (Sym.init 0 128 8).eval (envF cfg m mh) = w (lR m D g))
    (g22 : mh.reg (Fin.ofNat 32 22) = w D) :
    (Sym.bin .or (.bin .sll (.init 0 112 8) (.lit 1)) (.bin .xor (.bin .sltu (.bin .sll (.init 0 128 8)
      (.lit 1)) (.var 22)) (.lit 1))).eval (envF cfg m mh) = w (lS m D (2 * g)) := by
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; omega
  have hb := C10553.lS_bounds hlv
  simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval,
    envF_vars cfg m mh _ (by decide : 22 < 32), s112, s128, g22]
  exact lvS2 (C10553.lv_sR hlv) hD26 (by simp only [lS] at hb; omega)

theorem lvE_R2 (hlv : LvOk m g D) (hl : len m < 2 ^ 28)
    (s128 : (Sym.init 0 128 8).eval (envF cfg m mh) = w (lR m D g))
    (g22 : mh.reg (Fin.ofNat 32 22) = w D) :
    (Sym.bin .sub (.bin .sll (.init 0 128 8) (.lit 1)) (.bin .and (.bin .add (.bin .sltu
      (.bin .sll (.init 0 128 8) (.lit 1)) (.var 22)) (.lit 18446744073709551615)) (.var 22))).eval
      (envF cfg m mh) = w (lR m D (2 * g)) := by
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; omega
  simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval,
    envF_vars cfg m mh _ (by decide : 22 < 32), s128, g22]
  exact C10553.lv_R2 (C10553.lv_sR hlv) hD26

end

theorem B9057.leaf_19cc_0 : LeafGoal B9057.plan B9057.plan.cuts[187]! (B9057.plan.leaves addr% B9057 + 0x19cc)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, hpre, hpc, hcom, hlv, hsl, hit, hr⟩ := lvF_iff.mp hA
  simp only [Lv.done, if_true] at hit
  have hR := C10553.lv_sR hlv
  have hl28 := lvLen hpre
  simp only [Lv.regs, RegsAre] at hr
  obtain ⟨g9, g18, g22, g27, -⟩ := hr
  have s112 : (Sym.init 0 112 8).eval (envF cfg m mh) = w (lS m D g) :=
    lvSlot hsl (by simp [Lv.slots, lvBase])
  have s128 : (Sym.init 0 128 8).eval (envF cfg m mh) = w (lR m D g) :=
    lvSlot hsl (by simp [Lv.slots, lvBase])
  have hS2 := lvE_S2 hlv hl28 s112 s128 g22
  have hR2 := lvE_R2 hlv hl28 s128 g22
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval] at hc0
  rw [hS2, Sym.eval_var, envF_vars cfg m mh _ (by decide : 18 < 32), g18] at hc0
  have h1 : lS m D (2 * g) ≤ len m := by
    have := decAt_mono (S := C10553.sS m D) hR (C10553.lv_two_le hlv).1
    rw [decAt_D hR, ← C10553.lv_len hlv] at this; exact this
  have hlt : lS m D (2 * g) < len m := by
    simp only [BitVec.ult, w, BitVec.toNat_ofNat, decide_eq_true_eq] at hc0; omega
  have h2g : 2 * g < D := by
    rcases Nat.lt_or_ge (2 * g) D with h' | h'
    · exact h'
    · have e : 2 * g = D := by have := (C10553.lv_two_le hlv).1; omega
      have := C10553.lv_len hlv
      simp only [lS, e, decAt_D hR] at hlt; omega
  have hlv' : LvOk m (2 * g) D :=
    ⟨hlv.1, hlv.2.1, hlv.2.2.1, hlv.2.2.2.1, by have := hlv.2.2.2.2.1; omega, h2g,
      (C10553.lv_two_le hlv).2⟩
  refine ⟨by simp, by dsimp only; unfold bLe; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have r24 : m'.reg (Fin.ofNat 32 24) = w (lS m D (2 * g)) := (Rotate.reg_at hm' 24).trans hS2
  have hsl' : SlotsAre m' (frame cfg m) (Lv.slots m (2 * g) D .head) :=
    SlotsAre.append (lvSlotsKeep hm' (by decide) (by rfl) (SlotsAre.left hsl))
      ⟨lvU64Val hm' (by decide) rfl (by decide) hR2, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · refine lvF_iff.mpr ⟨2 * g, D, hpre, he, hst.1, hlv', hsl', by simpa [Lv.done] using lvItems_keep hst.2 hit, ?_⟩
    simp only [Lv.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 9).trans g9, (Rotate.reg_at hm' 18).trans g18,
      (Rotate.reg_at hm' 22).trans g22, r24, (Rotate.reg_at hm' 27).trans g27, trivial⟩
  · unfold bLv bLe
    rw [show m'.reg 24 = m'.reg (Fin.ofNat 32 24) from rfl, r24, lvToNat hlv' hl28,
      lvSlS hsl (by simp [Lv.slots, lvBase]) hlv hl28]
    have := C10553.log2_lS hlv
    have := lvLog2 hlv hl28
    omega

theorem B9057.leaf_19cc_1 : LeafGoal B9057.plan B9057.plan.cuts[187]! (B9057.plan.leaves addr% B9057 + 0x19cc)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, hpre, hpc, hcom, hlv, hsl, hit, hr⟩ := lvF_iff.mp hA
  simp only [Lv.done, if_true] at hit
  have hR := C10553.lv_sR hlv
  have hl28 := lvLen hpre
  simp only [Lv.regs, RegsAre] at hr
  obtain ⟨g9, g18, g22, g27, -⟩ := hr
  have s112 : (Sym.init 0 112 8).eval (envF cfg m mh) = w (lS m D g) :=
    lvSlot hsl (by simp [Lv.slots, lvBase])
  have s128 : (Sym.init 0 128 8).eval (envF cfg m mh) = w (lR m D g) :=
    lvSlot hsl (by simp [Lv.slots, lvBase])
  have hS2 := lvE_S2 hlv hl28 s112 s128 g22
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval] at hc0
  rw [hS2, Sym.eval_var, envF_vars cfg m mh _ (by decide : 18 < 32), g18] at hc0
  have h2g : 2 * g = D := by
    rcases Nat.lt_or_ge (2 * g) D with h' | h'
    · exfalso
      have hlv' : LvOk m (2 * g) D :=
        ⟨hlv.1, hlv.2.1, hlv.2.2.1, hlv.2.2.2.1, by have := hlv.2.2.2.2.1; omega, h',
          (C10553.lv_two_le hlv).2⟩
      have := (C10553.lS_bounds hlv').2
      simp [BitVec.ult, w] at hc0; omega
    · have := (C10553.lv_two_le hlv).1; omega
  rw [h2g] at hit
  refine ⟨by simp, by dsimp only; unfold bLe; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact epiF_iff.mpr ⟨hpre, he, hst.1, lvSorts hR (lvItems_keep hst.2 hit)⟩
  · unfold bLe; omega

/-! ## `B9057+0x349c` → `B9057+0x19c0` -/

theorem B9057.leaf_349c_0 : LeafGoal B9057.plan B9057.plan.cuts[189]! (B9057.plan.leaves addr% B9057 + 0x349c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, hpre, hpc, hcom, hlv, hsl, hit, hr⟩ := lvF_iff.mp hA
  have hl28 := lvLen hpre
  simp only [Lv.regs, RegsAre] at hr
  obtain ⟨g10, g18, g22, -⟩ := hr
  have s248 : (Sym.init 0 248 8).eval (envF cfg m mh) = ptr m :=
    lvSlot hsl (by simp [Lv.slots, lvBase])
  have v10 : (Sym.var 10).eval (envF cfg m mh) = w (lS m D g) := by
    rw [Sym.eval_var, envF_vars cfg m mh _ (by decide)]; exact g10
  refine ⟨by simp, by dsimp only; unfold bLx; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (Lv.slots m g D .endB) := by
    have hk := lvSlotsKeep hm' (by decide) (by rfl) hsl
    simp only [Lv.slots] at hk ⊢
    exact SlotsAre.append (SlotsAre.left hk) ⟨lvU64Val hm' (by decide) rfl (by decide) v10,
      SlotsAre.right hk⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · refine lvF_iff.mpr ⟨g, D, hpre, he, hst.1, hlv, hsl', lvItems_keep hst.2 hit, ?_⟩
    simp only [Lv.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 18).trans g18, (Rotate.reg_at hm' 22).trans g22,
      (Rotate.reg_at hm' 27).trans s248, trivial⟩
  · unfold bLx bLe
    rw [lvSlS hsl' (by simp [Lv.slots, lvBase]) hlv hl28, show mh.reg 10 = mh.reg (Fin.ofNat 32 10) from rfl,
      g10, lvToNat hlv hl28]
    omega

end ZesuExec.Fn.SortBlock.C9057
