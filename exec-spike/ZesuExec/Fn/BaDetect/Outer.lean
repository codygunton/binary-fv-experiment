import ZesuExec.Fn.BaDetect.Proof

/-!
# `detectAndRecord`: the outer iterator over `evm_state` (cuts `BAD+0x259c`..`BAD+0x262c`,
`BAD+0x28e4`) and the epilogue `BAD+0x28f4`
-/

namespace ZesuExec.Fn.BaDetect
open ZesuExec ZesuExec.Machine ZesuExec.Sym ZesuExec.Vc ZesuExec.Fn.HashMap

theorem BAD.leaf_25d0_0 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[3]!
      ((BAD.plan img).leaves (addr% BAD + 0x25d0))[0]! := by
  intro img
  leaf_intro
  intro σ m hA _
  obtain ⟨hC, hH, -, hemd, h10, hlt, h15, h14, h23⟩ := hA
  obtain ⟨-, hm, -⟩ := cutF hC
  refine ⟨by simp, by simp only; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  match_regs hm'
  simp only [Sym.eval, Fin.reduceOfNat, Fin.isValue, BitVec.ofInt_ofNat, Env.base, entryEnv, frm, List.getD_cons_zero, BitVec.add_zero, BinOp.eval] at hm'_r2 hm'_r8 hm'_r9 hm'_r10 hm'_r11 hm'_r12 hm'_r13 hm'_r14 hm'_r19 hm'_r21 hm'_r23
  simp only [ExitOk] at he
  bad_exit_at c16c
  · simpa using he
  · try dsimp only
    obtain ⟨hC', hH'⟩ := leaf_frame hC hH (by simp [Env.base, entryEnv, frm])
      (by simp [Env.size, entryEnv, frm])
      (by intro r R h _; rcases r with _ | r; rfl; simp [SF, entryState] at h)
      rfl rfl (by simp [SF, entryState]) (by simp) hm hm' hso hm'_r2
      (by rw [hm'_r8]; exact BitVec.sub_add_cancel _ _) (by rw [hm'_r19]; exact hC.2.2.2.2.2.2.1)
      (by rw [hm'_r21]; exact hC.2.2.2.2.2.2.2.1)
    have h9 : m.reg 9 = w (ix m) := by simp [ix]
    refine ⟨hC', hH', by simpa using he, hemd, by rw [hm'_r10]; exact h10,
      by rw [hm'_r23]; exact h23, ix m, hlt, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm'_r9, h9]; apply BitVec.eq_of_toNat_eq; simp
    · rw [hm'_r11, h10, h15, h9]
    · rw [hm'_r13, h15, h9]; apply BitVec.eq_of_toNat_eq
      have := (m.reg 9).isLt
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, ix]
      omega
    · rw [hm'_r12, h15, h9]; apply BitVec.eq_of_toNat_eq
      have := (m.reg 9).isLt
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
        Nat.reduceMod, Nat.reducePow, ix]
      omega
    · rw [hm'_r14, h14, h15, h9]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have : σ.ecap < 2 ^ 64 := by simp only [Sig.ecap, cap]; exact BitVec.isLt _
      omega
  · try dsimp only
    simp only [acc, ix, hm'_r9] at *
    have : (m.reg 9 + 1#64).toNat = (m.reg 9).toNat + 1 := by
      have : σ.ecap < 2 ^ 64 := by simp only [Sig.ecap, cap]; exact BitVec.isLt _
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    rw [this]
    have hs : σ.ecap + 1 - ((m.reg 9).toNat + 1) = σ.ecap - (m.reg 9).toNat := by omega
    rw [hs]; omega

end ZesuExec.Fn.BaDetect
