import ZesuExec.Fn.BaDetect.Leaf

namespace ZesuExec.Fn.BaDetect
open ZesuExec ZesuExec.Machine ZesuExec.Sym ZesuExec.Vc ZesuExec.Fn.HashMap

theorem sto_region' {img : Image} {σ : Sig img} {m : Machine} {j : Nat} (h24 : m.reg 24 = smd σ j) :
    (m.reg 24 - w 24, 24 + capAt σ.m (m.reg 24)) = (blk σ.m (σ.sh j), 24 + scap σ j) := by
  rw [h24]; rfl

theorem BAD.cut_2730 : ∀ img : Image, CutOK (BAD.plan img) (BAD.plan img).cuts[10]! := by
  intro img; cut_intro; intro σ m hA
  obtain ⟨hC, -, hpc, -, j, k, hacc, hsto, hslot, h10, -⟩ := hA
  obtain ⟨hok, hd, -, hp, -⟩ := sto_head hC hacc hslot.1
  have : Env.WF ((entryEnv m [frm σ, (m.reg 24 - w 24, 24 + capAt σ.m (m.reg 24))]).setVars 40
        (fun _ => m.reg 10 - m.reg 24)) S2a4 ∧
      Match ((entryEnv m [frm σ, (m.reg 24 - w 24, 24 + capAt σ.m (m.reg 24))]).setVars 40
        (fun _ => m.reg 10 - m.reg 24)) S2a4 m := by
    rw [sto_region' hsto.1]
    refine cutHeadSV hC hok hd hp (l := [(24, .ptr 1 24), (10, .bin .add (.ptr 1 24) (.var 40))]) ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    simp only [Sym.eval, Env.base, Env.setVars, entryEnv, List.getD_cons_succ, List.getD_cons_zero,
      blk, BinOp.eval, Fin.reduceOfNat, Fin.isValue, hsto.1]
    constructor
    · exact BitVec.sub_add_cancel _ _
    · simp only [BitVec.ofInt_ofNat, BitVec.sub_add_cancel, smd, Nat.le_refl, ↓reduceIte]
      bv_omega
  exact ⟨this.1, this.2, hC.2.1, hpc⟩

theorem BAD.leaf_2730_0 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[10]!
      ((BAD.plan img).leaves (addr% BAD + 0x2730))[0]! := by
  intro img
  leaf_intro
  intro σ m hA hcond
  have hm : Match ((entryEnv m [frm σ, (m.reg 24 - w 24, 24 + capAt σ.m (m.reg 24))]).setVars 40
    (fun _ => m.reg 10 - m.reg 24)) S2a4 m := (BAD.cut_2730 img σ m hA).2.1
  obtain ⟨hC, hH, -, h23, j, k, hacc, hsto, hslot, h10, h18, h27, h11⟩ := hA
  have hs := scap_le hC.1 hacc hslot.1
  have hv : m.reg 10 - m.reg 24 = w k := by rw [h10, hsto.1]; bv_omega
  have hb : m.reg 24 - w 24 = blk σ.m (σ.sh j) := by rw [hsto.1]; rfl
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq, SBool.eval, Sym.eval_sext,
    Sym.eval_lit, eval_initx_sv] at hcond
  simp only [Sym.eval_var, Env.setVars, ↓reduceIte, Nat.sub_self, hv, List.getD_cons_succ,
    List.getD_cons_zero, hb, sext8_rd, decide_eq_true_eq, Nat.le_refl] at hcond
  have hwk : (w k).toNat = k := by simp only [BitVec.toNat_ofNat]; have := hslot.2.1; omega
  have hrd := (sto_head hC hacc hslot.1).2.2.2.2
  rw [hwk, hrd _ _ (by have := hslot.2.1; omega)] at hcond
  have hsz : capAt σ.m (m.reg 24) = scap σ j := by rw [hsto.1]; rfl
  refine ⟨?_, by simp only [Ri, PS]; omega, fun m' hm' he hso => ?_⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
      Oblig.holds, Sym.eval_var, Sym.eval_lit, Env.size, Env.setVars, entryEnv,
      List.getD_cons_succ, List.getD_cons_zero, Nat.le_refl, ↓reduceIte, Nat.sub_self, hv, hwk,
      hsz]
    have := hslot.2.1; have := cap_ge (sto_wf hC.1 hacc).1 hslot.1
    simp only [BitVec.toNat_ofNat]; omega
  dsimp only at hm' he hso
  match_regs hm'
  leaf_regs
  simp only [ExitOk] at he
  bad_exit_at c2d0
  · simpa using he
  · try dsimp only
    frame_keep
    rw [hb, hrd _ _ (by omega)] at hm'_r18
    obtain ⟨ha1, ha2, ha3, ha4⟩ := hacc
    refine ⟨hC', hH', by simpa using he, j, k, ⟨ha1, ha2, ha3, by rw [hm'_r9]; exact ha4⟩,
      ⟨by rw [hm'_r24, BitVec.sub_add_cancel]; exact hsto.1, by rw [hm'_r25]; exact hsto.2⟩,
      ⟨hslot.1, hslot.2.1, by rw [hm'_r26]; exact hslot.2.2⟩,
      by simpa only [Used, mb, Nat.one_mul] using hcond, ?_, by rw [hm'_r27]; exact h27⟩
    rw [hm'_r18, h18]; simp only [HashMap.valAt, valsP, Nat.mul_comm]; rfl
  · try dsimp only
    simp only [acc, ix, hm'_r9, sk, hm'_r26]; omega


end ZesuExec.Fn.BaDetect
