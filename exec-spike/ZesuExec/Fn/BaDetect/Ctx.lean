import ZesuExec.Fn.BaDetect.Leaf

namespace ZesuExec.Fn.BaDetect
open ZesuExec ZesuExec.Machine ZesuExec.Sym ZesuExec.Vc ZesuExec.Fn.HashMap

theorem ctx_reg23 {img : Image} {σ : Sig img} {m : Machine} (h : m.reg 23 = σ.ctx) :
    (Sym.ptr 1 (-0x328)).eval (entryEnv m [frm σ, ctxHdr σ]) = m.reg 23 := by
  have hz : (w 0x328 : Word) + BitVec.ofInt 64 (-0x328) = 0 := by decide
  simp only [Sym.eval, Env.base, entryEnv, ctxHdr, List.getD_cons_succ, List.getD_cons_zero, h,
    Sig.H, BitVec.add_assoc, hz]
  exact BitVec.add_zero _

/-- The start state of a cut over the frame and `evm_state`'s header. -/
theorem cutCtx {img : Image} {σ : Sig img} {m : Machine} (hc : Core σ m) {l : List (Nat × Sym)}
    (hl : ∀ p ∈ l, p.2.eval (entryEnv m [frm σ, ctxHdr σ]) = m.reg (Fin.ofNat 32 p.1)) :
    Env.WF (entryEnv m [frm σ, ctxHdr σ]) (entryState (ovL (fr ++ l)) [frameR, ctxR] []) ∧
      Match (entryEnv m [frm σ, ctxHdr σ]) (entryState (ovL (fr ++ l)) [frameR, ctxR] []) m := by
  obtain ⟨hok, hd, hp⟩ := ctx_ok hc
  refine ⟨entry_wf [((σ.fb, frameN), frameR), ((σ.H, 16), ctxR)]
    (by simpa using ⟨frame_regionOk hc.1, hok⟩) (by simpa using hd), entry_match ?_ ?_ (by simp)⟩
  · refine hov_of ?_
    have he := frm_eval (regs := [ctxHdr σ]) hc
    simp only [fr, List.cons_append, List.nil_append, List.mem_cons, forall_eq_or_imp]
    exact ⟨he.1, he.2, hl⟩
  · intro r j hr hj
    simp at hr
    rcases r with _ | _ | r
    · simp only [Env.size, Env.base, entryEnv, frm, List.getD_cons_zero] at hj ⊢
      exact frame_present hc j hj
    · simp only [Env.size, Env.base, entryEnv, ctxHdr, List.getD_cons_succ,
        List.getD_cons_zero] at hj ⊢
      exact hp j hj
    · omega

theorem BAD.cut_25b8 : ∀ img : Image, CutOK (BAD.plan img) (BAD.plan img).cuts[2]! := by
  intro img; cut_intro; intro σ m hA
  obtain ⟨hC, -, hpc, -, h10, h23⟩ := hA
  have := cutCtx hC (l := [(10, .lit 0), (23, .ptr 1 (-0x328))]) (by
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by simp [Sym.eval, h10], ctx_reg23 h23⟩)
  exact ⟨this.1, this.2, hC.2.1, hpc⟩

theorem BAD.cut_28e4 : ∀ img : Image, CutOK (BAD.plan img) (BAD.plan img).cuts[21]! := by
  intro img; cut_intro; intro σ m hA
  obtain ⟨hC, -, hpc, h23, -⟩ := hA
  have := cutCtx hC (l := [(23, .ptr 1 (-0x328))]) (by simpa using ctx_reg23 h23)
  exact ⟨this.1, this.2, hC.2.1, hpc⟩

theorem BAD.leaf_25b8_0 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[2]!
      ((BAD.plan img).leaves (addr% BAD + 0x25b8))[0]! := by
  intro img
  leaf_intro
  intro σ m hA _
  have hm : Match (entryEnv m [frm σ, ctxHdr σ]) S12c m := (BAD.cut_25b8 img σ m hA).2.1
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

theorem BAD.leaf_25b8_1 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[2]!
      ((BAD.plan img).leaves (addr% BAD + 0x25b8))[1]! := by
  intro img
  leaf_intro
  intro σ m hA hcond
  obtain ⟨hC, -, -, he0, -⟩ := hA
  have hs := (hC.1.2.2.2.2.2.2.2.2.2.2.1.2.1 he0).1
  have h0 : rd σ.m σ.H 8 4 = 0 := BitVec.eq_of_toNat_eq (by simpa [size] using hs)
  exfalso
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, SBool.eval,
    Sym.eval_sext, eval_init, ctxHdr, List.getD_cons_succ, List.getD_cons_zero, Sym.eval_lit,
    hdr_rd hC (show 8 + 4 ≤ 16 by omega), h0] at hcond
  exact absurd hcond.1 (by decide)

theorem BAD.leaf_25b8_2 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[2]!
      ((BAD.plan img).leaves (addr% BAD + 0x25b8))[2]! := by
  intro img
  leaf_intro
  intro σ m hA hcond
  obtain ⟨hC, -, -, he0, -⟩ := hA
  have hs := (hC.1.2.2.2.2.2.2.2.2.2.2.1.2.1 he0).1
  have h0 : rd σ.m σ.H 8 4 = 0 := BitVec.eq_of_toNat_eq (by simpa [size] using hs)
  exfalso
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, SBool.eval,
    Sym.eval_sext, eval_init, ctxHdr, List.getD_cons_succ, List.getD_cons_zero, Sym.eval_lit,
    hdr_rd hC (show 8 + 4 ≤ 16 by omega), h0] at hcond
  exact absurd hcond.1 (by decide)

theorem BAD.leaf_28e4_1 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[21]!
      ((BAD.plan img).leaves (addr% BAD + 0x28e4))[1]! := by
  intro img
  leaf_intro
  intro σ m hA hcond
  obtain ⟨hC, -, -, -, he0, -⟩ := hA
  exfalso
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, SBool.eval,
    eval_init, ctxHdr, List.getD_cons_succ, List.getD_cons_zero, Sym.eval_lit,
    hdr_rd hC (show 0 + 8 ≤ 16 by omega), beq_iff_eq] at hcond
  exact he0 hcond

theorem BAD.leaf_28e4_0 : ∀ img : Image,
    LeafGoal (BAD.plan img) (BAD.plan img).cuts[21]!
      ((BAD.plan img).leaves (addr% BAD + 0x28e4))[0]! := by
  intro img
  leaf_intro
  intro σ m hA _
  have hm : Match (entryEnv m [frm σ, ctxHdr σ]) S458 m := (BAD.cut_28e4 img σ m hA).2.1
  obtain ⟨hC, hH, -, h23, he0, hix⟩ := hA
  refine ⟨by simp, by simp only; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  match_regs hm'
  leaf_regs
  simp only [ExitOk] at he
  bad_exit_at c110
  · simpa using he
  · try dsimp only
    frame_keep
    refine ⟨hC', hH', by simpa using he, he0, ?_, by rw [hm'_r23]; exact H_ctx σ, by
      simp only [ix, hm'_r9]; exact hix⟩
    rw [hm'_r10, hdr_rd hC (by omega)]; rfl
  · try dsimp only
    simp only [acc, ix, hm'_r9]; omega

end ZesuExec.Fn.BaDetect
