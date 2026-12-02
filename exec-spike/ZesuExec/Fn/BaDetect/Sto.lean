import ZesuExec.Fn.BaDetect.Leaf

namespace ZesuExec.Fn.BaDetect
open ZesuExec ZesuExec.Machine ZesuExec.Sym ZesuExec.Vc ZesuExec.Fn.HashMap

theorem sto_region {img : Image} {σ : Sig img} {m : Machine} {j : Nat} (h24 : m.reg 24 = smd σ j) :
    (m.reg 24 - w 24, 24 + capAt σ.m (m.reg 24)) = (blk σ.m (σ.sh j), 24 + scap σ j) := by
  rw [h24]; rfl

theorem BAD.cut_26e8 : ∀ img : Image, CutOK (BAD.plan img) (BAD.plan img).cuts[9]! := by
  intro img; cut_intro; intro σ m hA
  obtain ⟨hC, -, hpc, -, j, hacc, hsto, hne, -⟩ := hA
  obtain ⟨hok, hd, -, hp, -⟩ := sto_head hC hacc hne
  have : Env.WF (entryEnv m [frm σ, (m.reg 24 - w 24, 24 + capAt σ.m (m.reg 24))]) S25c ∧
      Match (entryEnv m [frm σ, (m.reg 24 - w 24, 24 + capAt σ.m (m.reg 24))]) S25c m := by
    rw [sto_region hsto.1]
    refine cutHead hC hok hd hp (l := [(24, .ptr 1 24)]) ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq]
    simp only [Sym.eval, Env.base, entryEnv, List.getD_cons_succ, List.getD_cons_zero, blk]
    simp only [Fin.reduceOfNat, Fin.isValue, hsto.1]; exact BitVec.sub_add_cancel _ _
  exact ⟨this.1, this.2, hC.2.1, hpc⟩

theorem BAD.leaf_26e8_1 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[9]!
      ((BAD.plan img).leaves (addr% BAD + 0x26e8))[1]! := by
  intro img
  leaf_intro
  intro σ m hA _
  have hm : Match (entryEnv m [frm σ, (m.reg 24 - w 24, 24 + capAt σ.m (m.reg 24))]) S25c m :=
    (BAD.cut_26e8 img σ m hA).2.1
  obtain ⟨hC, hH, -, h23, j, hacc, hsto, hne, hk⟩ := hA
  have hs := scap_le hC.1 hacc hne
  refine ⟨by simp [Oblig.holds, Env.size, entryEnv, Sym.eval_lit, sto_region hsto.1]; omega,
    by simp only [Ri]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  match_regs hm'
  leaf_regs
  simp only [ExitOk] at he
  bad_exit_at c458
  · simpa using he
  · try dsimp only
    frame_keep
    have := acc_ix hC.1 hacc
    refine ⟨hC', hH', by simpa using he, by rw [hm'_r23]; exact h23, hacc.1, ?_⟩
    simp only [ix, hm'_r9] at this ⊢; have := hacc.2.1; omega
  · try dsimp only
    simp only [acc, ix, hm'_r9, Ri]; omega

theorem BAD.leaf_26e8_0 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[9]!
      ((BAD.plan img).leaves (addr% BAD + 0x26e8))[0]! := by
  intro img
  leaf_intro
  intro σ m hA hcond
  have hm : Match (entryEnv m [frm σ, (m.reg 24 - w 24, 24 + capAt σ.m (m.reg 24))]) S25c m :=
    (BAD.cut_26e8 img σ m hA).2.1
  obtain ⟨hC, hH, -, h23, j, hacc, hsto, hne, hk⟩ := hA
  have hs := scap_le hC.1 hacc hne
  have hcap := (sto_head hC hacc hne).2.2.2.2 16 4 (by omega)
  have hx := zext32 (m.reg 26) (by simp only [sk] at hk; omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, SBool.eval,
    Sym.eval_bin, Sym.eval_var, eval_init, List.getD_cons_succ, List.getD_cons_zero,
    Sym.eval_lit, BinOp.eval, entryEnv_vars, sto_region hsto.1, hcap, Fin.reduceOfNat,
    Fin.isValue, hx, bne_iff_ne, ne_eq] at hcond
  have hlt : sk m < scap σ j := by
    have : scap σ j ≠ sk m := fun h => hcond (by
      apply BitVec.eq_of_toNat_eq; simp only [sk, scap, cap] at h ⊢; omega)
    omega
  refine ⟨by simp [Oblig.holds, Env.size, entryEnv, Sym.eval_lit, sto_region hsto.1]; omega,
    by simp only [Ri]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  match_regs hm'
  leaf_regs
  simp only [ExitOk] at he
  bad_exit_at c2a4
  · simpa using he
  · try dsimp only
    frame_keep
    have hk26 : m.reg 26 = w (sk m) := (w_toNat _).symm
    have hb : m.reg 24 - w 24 = blk σ.m (σ.sh j) := by rw [hsto.1]; rfl
    rw [hx] at hm'_r10 hm'_r11 hm'_r12 hm'_r13 hm'_r14 hm'_r18 hm'_r27
    rw [hb, hcap] at hm'_r11
    obtain ⟨ha1, ha2, ha3, ha4⟩ := hacc
    have hc16 : (rd σ.m (blk σ.m (σ.sh j)) 16 4).toNat = scap σ j := rfl
    refine ⟨hC', hH', by simpa using he, by rw [hm'_r23]; exact h23, j, sk m,
      ⟨ha1, ha2, ha3, by rw [hm'_r9]; exact ha4⟩,
      ⟨by rw [hm'_r24, BitVec.sub_add_cancel]; exact hsto.1, by rw [hm'_r25]; exact hsto.2⟩,
      ⟨hne, hlt, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [hm'_r26]; apply BitVec.eq_of_toNat_eq
      simp only [sk, BitVec.toNat_add, BitVec.toNat_ofNat] at hs hlt ⊢
    · rw [hm'_r10, BitVec.sub_add_cancel, hsto.1, hk26]
    · rw [hm'_r18]; apply BitVec.eq_of_toNat_eq
      simp only [sk, BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow] at hs hlt ⊢; omega
    · rw [hm'_r27]; apply BitVec.eq_of_toNat_eq
      simp only [sk, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
        Nat.reduceMod, Nat.reducePow] at hs hlt ⊢; omega
    · rw [hm'_r11]; apply BitVec.eq_of_toNat_eq
      simp only [sk, BitVec.toNat_sub, BitVec.toNat_ofNat, hc16] at hs hlt ⊢; omega
  · try dsimp only
    have hlt' := hlt
    have hsk : sk m' = sk m + 1 := by
      simp only [sk, hm'_r26, BitVec.toNat_add, BitVec.toNat_ofNat] at hlt' hs ⊢; omega
    have := Ri_succ (k := sk m) (by omega)
    rw [hsk]; simp only [acc, ix, hm'_r9]; omega

end ZesuExec.Fn.BaDetect
