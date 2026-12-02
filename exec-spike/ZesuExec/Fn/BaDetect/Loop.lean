import ZesuExec.Fn.BaDetect.Leaf

namespace ZesuExec.Fn.BaDetect
open ZesuExec ZesuExec.Machine ZesuExec.Sym ZesuExec.Vc ZesuExec.Fn.HashMap

theorem BAD.leaf_26dc_0 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[8]!
      ((BAD.plan img).leaves (addr% BAD + 0x26dc))[0]! := by
  intro img
  leaf_intro
  intro σ m hA _
  obtain ⟨hC, hH, -, j, hacc, -⟩ := hA
  obtain ⟨-, hm, -⟩ := cutF hC
  refine ⟨by simp, by simp only [Ri]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  match_regs hm'
  leaf_regs
  simp only [ExitOk] at he
  bad_exit_at c458
  · simpa using he
  · try dsimp only
    frame_keep
    have := acc_ix hC.1 hacc
    refine ⟨hC', hH', by simpa using he, by rw [hm'_r23]; exact ctx_rd hC, hacc.1, ?_⟩
    simp only [ix, hm'_r9] at this ⊢; have := hacc.2.1; omega
  · try dsimp only
    simp only [acc, ix, hm'_r9, Ri]; omega

theorem BAD.leaf_26dc_1 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[8]!
      ((BAD.plan img).leaves (addr% BAD + 0x26dc))[1]! := by
  intro img
  leaf_intro
  intro σ m hA hcond
  obtain ⟨hC, hH, -, j, hacc, hsto, -⟩ := hA
  have h0 := sto_size0 hC.1 hacc
  exfalso
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, SBool.eval,
    Sym.eval_var, Sym.eval_lit, entryEnv_vars] at hcond
  simp only [Fin.reduceOfNat, Fin.isValue, beq_iff_eq, bne_iff_ne, ne_eq] at hcond
  rw [hsto.1, hsto.2] at hcond
  exact hcond.2.1 (by rw [h0 hcond.1])

theorem BAD.leaf_26dc_2 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[8]!
      ((BAD.plan img).leaves (addr% BAD + 0x26dc))[2]! := by
  intro img
  leaf_intro
  intro σ m hA hcond
  obtain ⟨hC, hH, -, j, hacc, hsto, -⟩ := hA
  have h0 := sto_size0 hC.1 hacc
  exfalso
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, SBool.eval,
    Sym.eval_var, Sym.eval_lit, entryEnv_vars] at hcond
  simp only [Fin.reduceOfNat, Fin.isValue, beq_iff_eq, bne_iff_ne, ne_eq] at hcond
  rw [hsto.1, hsto.2] at hcond
  exact hcond.2.1 (by rw [h0 hcond.1])

theorem BAD.leaf_26dc_3 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[8]!
      ((BAD.plan img).leaves (addr% BAD + 0x26dc))[3]! := by
  intro img
  leaf_intro
  intro σ m hA _
  obtain ⟨hC, hH, -, j, hacc, -⟩ := hA
  obtain ⟨-, hm, -⟩ := cutF hC
  refine ⟨by simp, by simp only [Ri]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  match_regs hm'
  leaf_regs
  simp only [ExitOk] at he
  bad_exit_at c458
  · simpa using he
  · try dsimp only
    frame_keep
    have := acc_ix hC.1 hacc
    refine ⟨hC', hH', by simpa using he, by rw [hm'_r23]; exact ctx_rd hC, hacc.1, ?_⟩
    simp only [ix, hm'_r9] at this ⊢; have := hacc.2.1; omega
  · try dsimp only
    simp only [acc, ix, hm'_r9, Ri]; omega

theorem BAD.leaf_26dc_4 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[8]!
      ((BAD.plan img).leaves (addr% BAD + 0x26dc))[4]! := by
  intro img
  leaf_intro
  intro σ m hA hcond
  obtain ⟨hC, hH, -, j, hacc, hsto, hk1, hk2⟩ := hA
  obtain ⟨-, hm, -⟩ := cutF hC
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, SBool.eval,
    Sym.eval_var, Sym.eval_lit, entryEnv_vars] at hcond
  simp only [Fin.reduceOfNat, Fin.isValue, bne_iff_ne, ne_eq] at hcond
  rw [hsto.1] at hcond
  refine ⟨by simp, by simp only [Ri]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  match_regs hm'
  leaf_regs
  simp only [ExitOk] at he
  bad_exit_at c25c
  · simpa using he
  · try dsimp only
    frame_keep
    obtain ⟨ha1, ha2, ha3, ha4⟩ := hacc
    refine ⟨hC', hH', by simpa using he, by rw [hm'_r23]; exact ctx_rd hC, j,
      ⟨ha1, ha2, ha3, by rw [hm'_r9]; exact ha4⟩,
      ⟨by rw [hm'_r24]; exact hsto.1, by rw [hm'_r25]; exact hsto.2⟩, hcond.1, ?_⟩
    simpa [sk, hm'_r26] using hk2 hcond.1
  · try dsimp only
    simp only [acc, ix, hm'_r9, sk, hm'_r26]; omega

theorem BAD.leaf_2780_0 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[12]!
      ((BAD.plan img).leaves (addr% BAD + 0x2780))[0]! := by
  intro img
  leaf_intro
  intro σ m hA hcond
  obtain ⟨hC, hH, -, j, k, hacc, hsto, hslot, -, -, -, -, -⟩ := hA
  obtain ⟨-, hm, -⟩ := cutF hC
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, SBool.eval,
    Sym.eval_lit, eval_init_frm, bne_iff_ne, ne_eq] at hcond
  refine ⟨by simp, by simp only [Ri, PS]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  match_regs hm'
  leaf_regs
  simp only [ExitOk] at he
  bad_exit_at c250
  · simpa using he
  · try dsimp only
    frame_keep
    obtain ⟨L, hL1, hL2⟩ := hH'
    have hs := scap_le hC.1 hacc hslot.1
    have hk : sk m' = k + 1 := by
      simp only [sk, hm'_r26, hslot.2.2, BitVec.toNat_ofNat]; have := hslot.2.1; omega
    obtain ⟨ha1, ha2, ha3, ha4⟩ := hacc
    refine ⟨hC', ⟨L, hL1, trackOkX_noex (fun i h => hcond h.1) hL2⟩, by simpa using he, j,
      ⟨ha1, ha2, ha3, by rw [hm'_r9]; exact ha4⟩,
      ⟨by rw [hm'_r24]; exact hsto.1, by rw [hm'_r25]; exact hsto.2⟩, ?_, fun _ => ?_⟩
    · rw [hk]; have := hslot.2.1; omega
    · rw [hk]; exact hslot.2.1
  · try dsimp only
    simp only [acc, ix, hm'_r9, sk, hm'_r26, PS]; omega

theorem BAD.leaf_2780_1 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[12]!
      ((BAD.plan img).leaves (addr% BAD + 0x2780))[1]! := by
  intro img
  leaf_intro
  intro σ m hA hcond
  obtain ⟨hC, hH, -, j, k, hacc, hsto, hslot, hused, h18, h27, h23, herr⟩ := hA
  obtain ⟨-, hm, -⟩ := cutF hC
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, SBool.eval,
    Sym.eval_lit, eval_init_frm, beq_iff_eq] at hcond
  refine ⟨by simp, by simp only [Ri, PS]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hmem := mem_keep hm hm' rfl rfl (by simp [SF, entryState]) hso
  have hk := rd_keep hmem
  match_regs hm'
  leaf_regs
  simp only [ExitOk] at he
  bad_exit_at c300
  · simpa using he
  · try dsimp only
    frame_keep
    have hx : exF σ m' = exF σ m := by
      funext i; simp only [exF, errC, fndC, vptrC, inner, valAt, valsP, blk, mdp, hk]
    obtain ⟨ha1, ha2, ha3, ha4⟩ := hacc
    have he0 : errC σ m' = 0 := by simp only [errC, hk]; exact hcond
    refine ⟨⟨hC', by rw [hx]; exact hH', by simpa using he, j, k,
      ⟨ha1, ha2, ha3, by rw [hm'_r9]; exact ha4⟩,
      ⟨by rw [hm'_r24]; exact hsto.1, by rw [hm'_r25]; exact hsto.2⟩,
      ⟨hslot.1, hslot.2.1, by rw [hm'_r26]; exact hslot.2.2⟩, hused, by rw [hm'_r18]; exact h18,
      by rw [hm'_r27]; exact h27, by rw [hm'_r23]; exact h23, fun _ => ?_⟩, he0⟩
    have := herr (by simpa only [errC, hk] using he0)
    simpa only [errC, vptrC, inner, valAt, valsP, blk, mdp, cap, Used, mb, hk] using this
  · try dsimp only
    simp only [acc, ix, hm'_r9, sk, hm'_r26, PS]; omega

theorem BAD.leaf_27dc_0 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[14]!
      ((BAD.plan img).leaves (addr% BAD + 0x27dc))[0]! := by
  intro img
  leaf_intro
  intro σ m hA _
  obtain ⟨hC, hH, -, ⟨j, k, hacc, hsto, hslot⟩, -⟩ := hA
  obtain ⟨-, hm, -⟩ := cutF hC
  refine ⟨by simp, by simp only [Ri, PS]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  match_regs hm'
  leaf_regs
  simp only [ExitOk] at he
  bad_exit_at c24c
  · simpa using he
  · try dsimp only
    frame_keep
    have hs := scap_le hC.1 hacc hslot.1
    have hk : sk m' = k + 1 := by
      simp only [sk, hm'_r26, hslot.2.2, BitVec.toNat_ofNat]; have := hslot.2.1; omega
    obtain ⟨ha1, ha2, ha3, ha4⟩ := hacc
    refine ⟨hC', hH', by simpa using he, j, ⟨ha1, ha2, ha3, by rw [hm'_r9]; exact ha4⟩,
      ⟨by rw [hm'_r24]; exact hsto.1, by rw [hm'_r25]; exact hsto.2⟩, ?_, fun _ => ?_⟩
    · rw [hk]; have := hslot.2.1; omega
    · rw [hk]; exact hslot.2.1
  · try dsimp only
    simp only [acc, ix, hm'_r9, sk, hm'_r26, PS]; omega

theorem BAD.leaf_27dc_1 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[14]!
      ((BAD.plan img).leaves (addr% BAD + 0x27dc))[1]! := by
  intro img
  leaf_intro
  intro σ m hA hcond
  obtain ⟨hC, hH, -, ⟨j, k, hacc, hsto, hslot⟩, herr⟩ := hA
  obtain ⟨-, hm, -⟩ := cutF hC
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, SBool.eval,
    Sym.eval_lit, eval_init_frm, beq_iff_eq] at hcond
  refine ⟨by simp, by simp only [Ri, PS]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hmem := mem_keep hm hm' rfl rfl (by simp [SF, entryState]) hso
  have hk := rd_keep hmem
  match_regs hm'
  leaf_regs
  simp only [ExitOk] at he
  bad_exit_at c358
  · simpa using he
  · try dsimp only
    frame_keep
    obtain ⟨ha1, ha2, ha3, ha4⟩ := hacc
    have he0 : errU σ m' = 0 := by simp only [errU, hk]; exact hcond
    refine ⟨⟨hC', hH', by simpa using he, ⟨j, k, ⟨ha1, ha2, ha3, by rw [hm'_r9]; exact ha4⟩,
      ⟨by rw [hm'_r24]; exact hsto.1, by rw [hm'_r25]; exact hsto.2⟩,
      ⟨hslot.1, hslot.2.1, by rw [hm'_r26]; exact hslot.2.2⟩⟩, fun _ => ?_⟩, he0⟩
    have := herr (by simpa only [errU, hk] using he0)
    simpa only [errU, vptrU, Live, inner, valAt, valsP, blk, mdp, cap, Used, mb, hk] using this
  · try dsimp only
    simp only [acc, ix, hm'_r9, sk, hm'_r26, PS]; omega

theorem BAD.leaf_287c_1 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[17]!
      ((BAD.plan img).leaves (addr% BAD + 0x287c))[1]! := by
  intro img
  leaf_intro
  intro σ m hA hcond
  obtain ⟨hC, hH, -, h23, hj, h18, hf⟩ := hA
  obtain ⟨-, hm, -⟩ := cutF hC
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, SBool.eval,
    Sym.eval_lit, eval_init_frm, bne_iff_ne, ne_eq] at hcond
  refine ⟨by simp, by simp only; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hmem := mem_keep hm hm' rfl rfl (by simp [SF, entryState]) hso
  have hk := rd_keep hmem
  match_regs hm'
  leaf_regs
  simp only [ExitOk] at he
  bad_exit_at c3f8
  · simpa using he
  · try dsimp only
    frame_keep
    obtain ⟨j, ha1, ha2, ha3, ha4⟩ := hj
    have hf0 : fndI σ m' ≠ 0 := by simp only [fndI, hk]; exact hcond
    refine ⟨⟨hC', hH', by simpa using he, by rw [hm'_r23]; exact h23,
      ⟨j, ha1, ha2, ha3, by rw [hm'_r9]; exact ha4⟩, ?_, fun _ => ?_⟩, hf0⟩
    · rw [hm'_r18, h18]; simp only [mdp, hk]
    · have := hf (by simpa only [fndI, hk] using hf0)
      simpa only [fndI, idxI, cap, Used, mb, blk, mdp, hk] using this
  · try dsimp only
    simp only [acc, ix, hm'_r9]; omega

theorem BAD.leaf_28f4_0 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[22]!
      ((BAD.plan img).leaves (addr% BAD + 0x28f4))[0]! := by
  intro img
  leaf_intro
  intro σ m hA _
  obtain ⟨hC, ⟨L, hL, -⟩, -⟩ := hA
  obtain ⟨-, hm, -⟩ := cutF hC
  have hs : ∀ q < 13, rd m σ.fb (0x818 - 8 * q) 8 = σ.m.reg (savedReg.getD q 0) := fun q hq =>
    rd_frame (hC.2.2.2.2.2.2.2.2.1 q hq)
  have hm2 : BitVec.ofNat 64 18446744073709551614 = ~~~(1 : Word) := by decide
  have hra : rd m σ.fb 2072 8 = σ.m.reg 1 := hs 0 (by omega)
  refine ⟨?_, by simp, fun m' hm' he hso => ?_⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq, Oblig.holds, Sym.eval_bin,
      eval_init_frm, Sym.eval_lit, BinOp.eval, hra, hm2]
    exact hC.1.2.2.2.1
  dsimp only at hm' he hso
  have hmem := mem_keep hm hm' rfl rfl (by simp [SF, entryState]) hso
  match_regs hm'
  leaf_regs
  simp only [ExitOk, Sym.eval_bin, eval_init_frm, Sym.eval_lit, BinOp.eval, hra, hm2] at he
  exit_intro
  refine ⟨⟨he, ?_⟩, fun a ha => by rw [hmem]; exact hC.2.2.2.1 a ha,
    L, σ.A.heap_frame L m m' hL (fun a _ => by rw [hmem]) fun b hb j hj => by
      rw [hmem]; exact ((σ.A.live_ok L m hL).2 b hb).2 j hj⟩
  simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, by rw [hm'_r8]; exact hs 1 (by omega), by rw [hm'_r9]; exact hs 2 (by omega),
    by rw [hm'_r18]; exact hs 3 (by omega), by rw [hm'_r19]; exact hs 4 (by omega),
    by rw [hm'_r20]; exact hs 5 (by omega), by rw [hm'_r21]; exact hs 6 (by omega),
    by rw [hm'_r22]; exact hs 7 (by omega), by rw [hm'_r23]; exact hs 8 (by omega),
    by rw [hm'_r24]; exact hs 9 (by omega), by rw [hm'_r25]; exact hs 10 (by omega),
    by rw [hm'_r26]; exact hs 11 (by omega), by rw [hm'_r27]; exact hs 12 (by omega)⟩
  rw [hm'_r2]; exact BitVec.sub_add_cancel _ _

end ZesuExec.Fn.BaDetect
