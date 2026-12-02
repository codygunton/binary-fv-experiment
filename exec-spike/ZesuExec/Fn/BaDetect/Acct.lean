import ZesuExec.Fn.BaDetect.Leaf

namespace ZesuExec.Fn.BaDetect
open ZesuExec ZesuExec.Machine ZesuExec.Sym ZesuExec.Vc ZesuExec.Fn.HashMap

theorem blk_add24 (mm : Machine) (h : Word) : blk mm h + BitVec.ofInt 64 24 = mdp mm h := by
  simp only [blk]; exact BitVec.sub_add_cancel _ _

theorem acct_head {img : Image} {σ : Sig img} {m : Machine} (hc : Core σ m) (hne : σ.emd ≠ 0) :
    RegionOk ((blk σ.m σ.H, 24 + σ.ecap), headR) ∧
      Disjoint (σ.fb, frameN) (blk σ.m σ.H, 24 + σ.ecap) ∧
      Disjoint (σ.H, 16) (blk σ.m σ.H, 24 + σ.ecap) ∧
      (∀ j < 24 + σ.ecap, (m.mem (blk σ.m σ.H + w j)).isSome) ∧
      ∀ off n, off + n ≤ 24 + σ.ecap → rd m (blk σ.m σ.H) off n = rd σ.m (blk σ.m σ.H) off n :=
  head_ok hc acctLay_ok (by decide) hc.1.2.2.2.2.2.2.2.2.2.2.1.1 hne fun a ha => .inr (.inl ha)

theorem BAD.cut_259c : ∀ img : Image, CutOK (BAD.plan img) (BAD.plan img).cuts[1]! := by
  intro img; cut_intro; intro σ m hA
  obtain ⟨hC, -, hpc, hne, h10, h23, -⟩ := hA
  obtain ⟨hok, hd, hp⟩ := ctx_ok hC
  obtain ⟨hok2, hd2, hd3, hp2, -⟩ := acct_head hC hne
  have : Env.WF (entryEnv m [frm σ, ctxHdr σ, (blk σ.m σ.H, 24 + σ.ecap)]) S110 ∧
      Match (entryEnv m [frm σ, ctxHdr σ, (blk σ.m σ.H, 24 + σ.ecap)]) S110 m := by
    refine ⟨entry_wf [((σ.fb, frameN), frameR), ((σ.H, 16), ctxR),
      ((blk σ.m σ.H, 24 + σ.ecap), headR)]
      (by simpa using ⟨frame_regionOk hC.1, hok, hok2⟩)
      (by simpa using ⟨⟨hd, hd2⟩, hd3⟩), entry_match ?_ ?_ (by simp)⟩
    · refine hov_of ?_
      have he := frm_eval (regs := [ctxHdr σ, (blk σ.m σ.H, 24 + σ.ecap)]) hC
      simp only [fr, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
        or_false, forall_eq_or_imp, forall_eq]
      refine ⟨he.1, he.2, ?_, ?_⟩
      · simp only [Sym.eval, Env.base, entryEnv, List.getD_cons_succ, List.getD_cons_zero,
          blk_add24]; exact h10.symm
      · simp only [Sym.eval, Env.base, entryEnv, ctxHdr, List.getD_cons_succ,
          List.getD_cons_zero, H_ctx]; exact h23.symm
    · intro r j hr hj
      simp at hr
      rcases r with _ | _ | _ | r
      · simp only [Env.size, Env.base, entryEnv, frm, List.getD_cons_zero] at hj ⊢
        exact frame_present hC j hj
      · simp only [Env.size, Env.base, entryEnv, ctxHdr, List.getD_cons_succ,
          List.getD_cons_zero] at hj ⊢
        exact hp j hj
      · simp only [Env.size, Env.base, entryEnv, List.getD_cons_succ,
          List.getD_cons_zero] at hj ⊢
        exact hp2 j hj
      · omega
  exact ⟨this.1, this.2, hC.2.1, hpc⟩


theorem BAD.leaf_259c_0 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[1]!
      ((BAD.plan img).leaves (addr% BAD + 0x259c))[0]! := by
  intro img
  leaf_intro
  intro σ m hA _
  have hm : Match (entryEnv m [frm σ, ctxHdr σ, (blk σ.m σ.H, 24 + σ.ecap)]) S110 m :=
    (BAD.cut_259c img σ m hA).2.1
  obtain ⟨hC, hH, -⟩ := hA
  refine ⟨by simp, by simp only; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  match_regs hm'
  leaf_regs
  simp only [ExitOk] at he
  bad_exit_at c468
  · simpa using he
  · try dsimp only
    frame_keep
    exact ⟨hC', hH', by simpa using he⟩
  · try dsimp only
    omega

theorem BAD.leaf_259c_2 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[1]!
      ((BAD.plan img).leaves (addr% BAD + 0x259c))[2]! := by
  intro img
  leaf_intro
  intro σ m hA _
  have hm : Match (entryEnv m [frm σ, ctxHdr σ, (blk σ.m σ.H, 24 + σ.ecap)]) S110 m :=
    (BAD.cut_259c img σ m hA).2.1
  obtain ⟨hC, hH, -⟩ := hA
  refine ⟨by simp [Oblig.holds, Env.size, entryEnv, Sym.eval_lit]; omega, by simp only; omega,
    fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  match_regs hm'
  leaf_regs
  simp only [ExitOk] at he
  bad_exit_at c468
  · simpa using he
  · try dsimp only
    frame_keep
    exact ⟨hC', hH', by simpa using he⟩
  · try dsimp only
    omega

theorem BAD.leaf_259c_1 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[1]!
      ((BAD.plan img).leaves (addr% BAD + 0x259c))[1]! := by
  intro img
  leaf_intro
  intro σ m hA hcond
  have hm : Match (entryEnv m [frm σ, ctxHdr σ, (blk σ.m σ.H, 24 + σ.ecap)]) S110 m :=
    (BAD.cut_259c img σ m hA).2.1
  obtain ⟨hC, hH, -, hne, h10, h23, hix⟩ := hA
  have hcap := (acct_head hC hne).2.2.2.2 16 4 (by omega)
  have hel := ecap_le hC.1 hne
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, SBool.eval,
    Sym.eval_sext, Sym.eval_bin, Sym.eval_var, eval_init, ctxHdr, List.getD_cons_succ,
    List.getD_cons_zero, Sym.eval_lit, BinOp.eval, entryEnv_vars, hcap, bne_iff_ne, ne_eq] at hcond
  refine ⟨by simp [Oblig.holds, Env.size, entryEnv, Sym.eval_lit]; omega, by simp only; omega,
    fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  match_regs hm'
  leaf_regs
  simp only [ExitOk] at he
  bad_exit_at c144
  · simpa using he
  · try dsimp only
    frame_keep
    have hx := zext32 (m.reg 9) (by simp only [ix] at hix; omega)
    simp only [Fin.reduceOfNat, Fin.isValue, hx] at hcond
    refine ⟨hC', hH', by simpa using he, hne,
      (by rw [hm'_r10]; simp only [blk]; exact BitVec.sub_add_cancel _ _), ?_,
      (by rw [hm'_r15, hm'_r9, hx]), (by rw [hm'_r14, hcap]; exact (w_toNat _).symm),
      (by rw [hm'_r23]; exact H_ctx σ)⟩
    have : σ.ecap ≠ ix m := fun h => hcond.2 (by
      apply BitVec.eq_of_toNat_eq; simp only [ix, Sig.ecap, cap] at h ⊢; omega)
    simp only [ix, hm'_r9] at this hix ⊢; omega
  · try dsimp only
    simp only [acc, ix, hm'_r9]; omega

end ZesuExec.Fn.BaDetect