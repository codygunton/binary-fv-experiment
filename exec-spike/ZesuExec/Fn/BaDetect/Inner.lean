import ZesuExec.Fn.BaDetect.Proof

namespace ZesuExec.Fn.BaDetect
open ZesuExec ZesuExec.Machine ZesuExec.Sym ZesuExec.Vc ZesuExec.Fn.HashMap

theorem BAD.leaf_26d8_0 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[7]!
      ((BAD.plan img).leaves (addr% BAD + 0x26d8))[0]! := by
  intro img
  leaf_intro
  intro σ m hA _
  obtain ⟨hC, hH, -, j, hacc, hsto, hk1, hk2⟩ := hA
  obtain ⟨-, hm, -⟩ := cutF hC
  refine ⟨by simp, by simp only; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  match_regs hm'
  simp only [Sym.eval, Fin.reduceOfNat, Fin.isValue, BitVec.ofInt_ofNat, Env.base, entryEnv, frm, List.getD_cons_zero, BitVec.add_zero] at hm'_r2 hm'_r8 hm'_r9 hm'_r19 hm'_r21 hm'_r24 hm'_r25 hm'_r26
  simp only [ExitOk] at he
  bad_exit_at c250
  · simpa using he
  · try dsimp only
    obtain ⟨hC', hH'⟩ := leaf_frame hC hH (by simp [Env.base, entryEnv, frm])
        (by simp [Env.size, entryEnv, frm])
        (by intro r R h _; rcases r with _ | r; rfl; simp [SF, entryState] at h)
        rfl rfl (by simp [SF, entryState]) (by simp) hm hm' hso hm'_r2
        (by rw [hm'_r8]; exact BitVec.sub_add_cancel _ _) (by rw [hm'_r19]; exact hC.2.2.2.2.2.2.1)
        (by rw [hm'_r21]; exact hC.2.2.2.2.2.2.2.1)
    obtain ⟨ha1, ha2, ha3, ha4⟩ := hacc
    refine ⟨hC', hH', by simpa using he, j, ⟨ha1, ha2, ha3, by rw [hm'_r9]; exact ha4⟩,
      ⟨by rw [hm'_r24]; exact hsto.1, by rw [hm'_r25]; exact hsto.2⟩, ?_, fun h => ?_⟩
    · simpa [sk, hm'_r26] using hk1
    · simpa [sk, hm'_r26] using hk2 h
  · try dsimp only
    simp only [acc, ix, hm'_r9, sk, hm'_r26]
    omega

theorem BAD.leaf_287c_0 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[17]!
      ((BAD.plan img).leaves (addr% BAD + 0x287c))[0]! := by
  intro img
  leaf_intro
  intro σ m hA _
  obtain ⟨hC, hH, -, h23, ⟨j, ha1, ha2, ha3, ha4⟩, -⟩ := hA
  obtain ⟨-, hm, -⟩ := cutF hC
  refine ⟨by simp, by simp only; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  match_regs hm'
  simp only [Sym.eval, Fin.reduceOfNat, Fin.isValue, BitVec.ofInt_ofNat, Env.base, entryEnv, frm, List.getD_cons_zero, BitVec.add_zero] at hm'_r2 hm'_r8 hm'_r9 hm'_r19 hm'_r21 hm'_r23
  simp only [ExitOk] at he
  bad_exit_at c458
  · simpa using he
  · try dsimp only
    obtain ⟨hC', hH'⟩ := leaf_frame hC hH (by simp [Env.base, entryEnv, frm])
        (by simp [Env.size, entryEnv, frm])
        (by intro r R h _; rcases r with _ | r; rfl; simp [SF, entryState] at h)
        rfl rfl (by simp [SF, entryState]) (by simp) hm hm' hso hm'_r2
        (by rw [hm'_r8]; exact BitVec.sub_add_cancel _ _) (by rw [hm'_r19]; exact hC.2.2.2.2.2.2.1)
        (by rw [hm'_r21]; exact hC.2.2.2.2.2.2.2.1)
    have hlt : σ.ecap < 2 ^ 64 := by simp only [Sig.ecap, cap]; exact BitVec.isLt _
    refine ⟨hC', hH', by simpa using he, by rw [hm'_r23]; exact h23, ha1, ?_⟩
    simp only [ix, hm'_r9, ha4, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · try dsimp only
    simp only [acc, ix, hm'_r9]
    omega

end ZesuExec.Fn.BaDetect
