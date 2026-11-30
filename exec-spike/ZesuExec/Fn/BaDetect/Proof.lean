import ZesuExec.Fn.BaDetect.CutOk

/-!
# `detectAndRecord`: cut lemmas and leaves of the multi-entry region
-/

namespace ZesuExec.Fn.BaDetect
open ZesuExec ZesuExec.Machine ZesuExec.Sym ZesuExec.Vc ZesuExec.Fn.HashMap

set_option hygiene false in
/-- `CutOK` of a frame-only cut whose assertion starts with `Core` and states its `pc` third. -/
macro "fcut" : tactic => `(tactic| (
  cut_intro; intro σ m hA
  obtain ⟨hwf, hm, hro⟩ := cutF hA.1
  first | exact ⟨hwf, hm, hro, hA.2.2.1⟩ | exact ⟨hwf, hm, hro, hA.2.2⟩))

theorem BAD.cut_25d0 : CutOK BAD.plan BAD.plan.cuts[3]! := by fcut
theorem BAD.cut_26d4 : CutOK BAD.plan BAD.plan.cuts[6]! := by fcut
theorem BAD.cut_26d8 : CutOK BAD.plan BAD.plan.cuts[7]! := by fcut
theorem BAD.cut_26dc : CutOK BAD.plan BAD.plan.cuts[8]! := by fcut
theorem BAD.cut_2780 : CutOK BAD.plan BAD.plan.cuts[12]! := by fcut
theorem BAD.cut_27dc : CutOK BAD.plan BAD.plan.cuts[14]! := by fcut
theorem BAD.cut_287c : CutOK BAD.plan BAD.plan.cuts[17]! := by fcut
theorem BAD.cut_28f4 : CutOK BAD.plan BAD.plan.cuts[22]! := by fcut

theorem BAD.leaf_26d4_0 :
    LeafGoal BAD.plan BAD.plan.cuts[6]! (BAD.plan.leaves (addr% BAD + 0x26d4))[0]! := by
  leaf_intro
  intro σ m hA _
  obtain ⟨hC, hH, -, j, hacc, hsto⟩ := hA
  obtain ⟨-, hm, -⟩ := cutF hC
  refine ⟨by simp, by simp only; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  match_regs hm'
  simp only [Sym.eval, entryEnv_vars, Fin.reduceOfNat, Fin.isValue, BitVec.ofInt_ofNat, Env.base, entryEnv, frm, List.getD_cons_zero, BitVec.add_zero] at hm'_r2 hm'_r8 hm'_r9 hm'_r19 hm'_r21 hm'_r24 hm'_r25 hm'_r26
  simp only [ExitOk] at he
  exit_intro
  · simpa using he
  · dsimp only
    obtain ⟨hC', hH'⟩ := leaf_frame hC hH (by simp [Env.base, entryEnv, frm])
      (by simp [Env.size, entryEnv, frm])
      (by intro r R h _; rcases r with _ | r; rfl; simp [SF, entryState] at h)
      rfl rfl (by simp [SF, entryState]) (by simp) hm hm' hso hm'_r2
      (by rw [hm'_r8]; exact BitVec.sub_add_cancel _ _) (by rw [hm'_r19]; exact hC.2.2.2.2.2.2.1)
      (by rw [hm'_r21]; exact hC.2.2.2.2.2.2.2.1)
    obtain ⟨ha1, ha2, ha3, ha4⟩ := hacc
    refine ⟨hC', hH', by simpa using he, j, ⟨ha1, ha2, ha3, by rw [hm'_r9]; exact ha4⟩,
      ⟨by rw [hm'_r24]; exact hsto.1, by rw [hm'_r25]; exact hsto.2⟩, ?_, fun _ => ?_⟩ <;>
      simp [sk, hm'_r26]
  · dsimp only
    simp only [acc, ix, hm'_r9, sk, hm'_r26, Ri, BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero]
    omega

end ZesuExec.Fn.BaDetect
