import ZesuExec.Fn.SortBlock.C9057.IpS3Leaves2
import ZesuExec.Fn.SortBlock.IpRollMergeStep

/-!
# `sort.block.block__anon_9057`: `mergeExternal`'s element copy (S33 wave 2, W3)

`B9057+0x5ae4` (`ir`, `lt(items[la + ll + bi + t], cache[ai])` returned): the next element of the
merge copied to `items[la + ai + bi + t]` (`elToItems`), the merge state advanced
(`mergeAtX_takeY`/`mergeAtX_takeX`), as `PwLeaves4.lean`'s `leaf_33d4_*`.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe neg)
open ZesuExec.Fn.SortBlock.C9057.S3

set_option maxRecDepth 8000

namespace W3

/-- The rows of a one-element copy. -/
theorem row_cpy1 (Gd Gs : Nat → Nat → Byte) (d s z : Nat) :
    row cfg.E (C10553.cpyG Gd Gs d s 1) z = if z = d then row cfg.E Gs s else row cfg.E Gd z := by
  rw [cpyG_one]
  by_cases h : z = d
  · subst h; simp [row]
  · simp [row, h]

/-- `vset` twice over `v16`, zero from `16` on. -/
theorem vsetw_tail (x : Vars) {k1 k2 a b : Nat} (h1 : k1 < 16 := by decide) (h2 : k2 < 16 := by decide) :
    ∀ j, 16 ≤ j → vset (vset (v16 x) k1 a) k2 b j = 0 :=
  fun j hj => by simp only [vset, v16]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- The merge budgets over two machines with the drop's slots. -/
theorem bM_same {m mh m' : Machine} {x : Vars} (hsl : SlotsAre mh (frame cfg m) (pS m x ++ dS m x))
    (hsl' : SlotsAre m' (frame cfg m) (pS m x ++ dS m x)) (wk K : Nat) : bM wk K m m' = bM wk K m mh := by
  have e := fun o h => sN_same hsl hsl' (fun p hp => hp) (o := o) h
  have eI : bI0 m m' = bI0 m mh := by
    have h112 := e 112 (by simp [pS, ip3S, i1B, exists_or, exists_eq', exists_eq])
    simp only [sN] at h112
    simp only [bI0, slS, h112]
  simp only [bM, pD, bF9, eI,
    e 208 (by simp [pS, exists_or, exists_eq', exists_eq]),
    e 344 (by simp [dS, exists_or, exists_eq', exists_eq]),
    e 336 (by simp [dS, rS, exists_or, exists_eq', exists_eq]),
    e 264 (by simp [dS, rS, exists_or, exists_eq', exists_eq]),
    e 272 (by simp [dS, rS, exists_or, exists_eq', exists_eq]),
    e 376 (by simp [dS, exists_or, exists_eq', exists_eq]),
    e 312 (by simp [pS, ip3S, exists_or, exists_eq', exists_eq])]

end W3

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5ae4_2 : LeafGoal B9057.plan B9057.plan.cuts[342]! (B9057.plan.leaves addr% B9057 + 0x5ae4)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s3F_A8 hA
  have hn := drop_nums hlv hip hP
  have hl28 := lvLen hpre
  obtain ⟨he, hK, hb2a, hla, -, -, hl1, hl2, hl3, -, -⟩ := hn
  have hr' := hr
  simp only [S3.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hcc, hdp, hspl, hmt, ⟨h512, hMA, hMX⟩, hai, hbt, h10⟩ := hP
  have hbt' := hbt
  rw [rows_len] at hbt'
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, S3.env, envEl, entryEnv] using hc _ List.mem_cons_self)
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [S3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, elVars, r24, r23,
    bne_iff_ne, ne_eq] at hc1
  have hlt' : x 13 + x 14 + 1 < x 10 - (xla m x + xll m x) := by
    have := mt (C10553.end_iff (b := xla m x + xll m x + x 13) (e := x 10) (t := x 14) (by omega) (by omega)
      (by omega)).2 hc1
    omega
  refine ⟨by simp, by dsimp only; simp only [S3.bud, bM, bF9, bI0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  change Match (envEl 22 21 9 m mh) _ m' at hm'
  change SameOutside (InWritable (envEl 22 21 9 m mh) (SEl 22 21 9)) mh m' at hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hS', hC', hfk⟩ := elToItems hpre hcom hm' hso rfl rfl (s := 0) (rs := 22) (.inl ⟨rfl, rfl⟩) rfl rfl
    (k := xla m x + x 12 + (x 13 + x 14)) (e := xla m x + xll m x + (x 13 + x 14)) (by omega)
    (by rw [r9]; exact congrArg (ip m) (by omega)) (Gs := G)
    (fun o ho => by
      have := hs (xla m x + xll m x + (x 13 + x 14)) (by omega) o (by simp only [cfgE]; omega)
      simp only [cfgE] at this
      rw [r22, ip, add_w_add, show xla m x + xll m x + x 13 + x 14 = xla m x + xll m x + (x 13 + x 14) by omega]
      exact this) hcc hs
  have hsl' := slots_frame hfk rfl hsl
  rw [show xla m x + xll m x + x 13 + x 14 = xla m x + xll m x + (x 13 + x 14) by omega] at hlt
  obtain ⟨hMA', hMX'⟩ := mergeAtX_takeY hMA hMX hai (by rw [rows_len]; omega) (by omega) hlt
    (fun z => W3.row_cpy1 G G _ _ z)
  have g10 : m'.reg (Fin.ofNat 32 10) = neg (x 14 + 1) := by
    rw [Rotate.reg_at hm' 10]
    show (Sym.bin .add (.var 23) (.lit 18446744073709551615)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, elVars, r23]
    exact C10553.neg_succ (by omega)
  have g9 : m'.reg (Fin.ofNat 32 9) = ip m (xla m x + x 12 + x 13 + (x 14 + 1)) := by
    rw [Rotate.reg_at hm' 9]; show (Sym.ptr 2 24).eval _ = _
    rw [Sym.eval_ptr, elBase2, r9, show BitVec.ofInt 64 24 = w (24 * 1) from rfl, ip_add]
    exact congrArg (ip m) (by omega)
  have g22 : m'.reg (Fin.ofNat 32 22) = ip m (xla m x + xll m x + x 13 + (x 14 + 1)) := by
    rw [Rotate.reg_at hm' 22]; show (Sym.ptr 0 24).eval _ = _
    rw [Sym.eval_ptr, elBase0, r22, show BitVec.ofInt 64 24 = w (24 * 1) from rfl, ip_add]
    exact congrArg (ip m) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s3F_of (ph := .ih) (vset (v16 x) 14 (x 14 + 1)) (vset_tail x) hpre he hcom' hlv hip hsl' ?_ ?_ h8
    · refine ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hS', hC', hdp, hspl, hmt, ⟨h512, hMA', hMX'⟩, hai, ?_⟩
      show x 13 + (x 14 + 1) < (xY m x (xG3 m x Gr)).length
      rw [rows_len]; omega
    · refine ⟨g9, g10, (Rotate.reg_at hm' 18).trans r18, (Rotate.reg_at hm' 19).trans r19,
        (Rotate.reg_at hm' 20).trans r20, ?_, g22,
        (Rotate.reg_at hm' 24).trans r24, (Rotate.reg_at hm' 25).trans r25, (Rotate.reg_at hm' 26).trans r26,
        (Rotate.reg_at hm' 27).trans r27, trivial⟩
      rw [Rotate.reg_at hm' 21]; show (Sym.ptr 1 0).eval _ = _
      rw [Sym.eval_ptr, elBase1, r21]; exact BitVec.add_zero _
  · have e := fun o h => sN_same hsl hsl' (fun p hp => hp) (o := o) h
    have eI : bI0 m m' = bI0 m mh := by
      have h112 := e 112 (by simp [S3.slots, pS, ip3S, i1B, exists_or, exists_eq', exists_eq])
      simp only [sN] at h112
      simp only [bI0, slS, h112]
    simp only [S3.bud, bM, pD, bF9, eI, rN, tN, g10, r23, r25, (Rotate.reg_at hm' 25).trans r25,
      e 208 (by simp [S3.slots, pS, exists_or, exists_eq', exists_eq]),
      e 344 (by simp [S3.slots, dS, exists_or, exists_eq', exists_eq]),
      e 336 (by simp [S3.slots, dS, rS, exists_or, exists_eq', exists_eq]),
      e 264 (by simp [S3.slots, dS, rS, exists_or, exists_eq', exists_eq]),
      e 272 (by simp [S3.slots, dS, rS, exists_or, exists_eq', exists_eq]),
      e 376 (by simp [S3.slots, dS, exists_or, exists_eq', exists_eq]),
      e 312 (by simp [S3.slots, pS, ip3S, exists_or, exists_eq', exists_eq]),
      C10553.neg_toNat (show x 14 + 1 < 2 ^ 64 by omega), C10553.neg_toNat (show x 14 < 2 ^ 64 by omega),
      C10553.w_toNat (show xla m x + x 12 + x 13 < 2 ^ 64 by omega)]
    have n344 : sN 344 m mh = x 10 := by
      rw [sN_val hsl (v := w (x 10)) (by simp [S3.slots, dS])]
      exact C10553.w_toNat (by omega)
    rw [n344]
    omega


set_option maxHeartbeats 400000 in
theorem B9057.leaf_5ae4_3 : LeafGoal B9057.plan B9057.plan.cuts[342]! (B9057.plan.leaves addr% B9057 + 0x5ae4)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s3F_A8 hA
  have hn := drop_nums hlv hip hP
  have hl28 := lvLen hpre
  obtain ⟨he, hK, hb2a, hla, -, -, hl1, hl2, hl3, -, -⟩ := hn
  have hr' := hr
  simp only [S3.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hcc, hdp, hspl, hmt, ⟨h512, hMA, hMX⟩, hai, hbt, h10⟩ := hP
  have hbt' := hbt
  rw [rows_len] at hbt'
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, S3.env, envEl, entryEnv] using hc _ List.mem_cons_self)
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [S3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, elVars, r24, r23,
    beq_iff_eq] at hc1
  have hend : x 10 - (xla m x + xll m x + x 13) = x 14 + 1 :=
    (C10553.end_iff (b := xla m x + xll m x + x 13) (e := x 10) (t := x 14) (by omega) (by omega)
      (by omega)).1 hc1
  refine ⟨by simp, by dsimp only; simp only [S3.bud, bM, bF9, bI0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  change Match (envEl 22 21 9 m mh) _ m' at hm'
  change SameOutside (InWritable (envEl 22 21 9 m mh) (SEl 22 21 9)) mh m' at hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hS', hC', hfk⟩ := elToItems hpre hcom hm' hso rfl rfl (s := 0) (rs := 22) (.inl ⟨rfl, rfl⟩) rfl rfl
    (k := xla m x + x 12 + (x 13 + x 14)) (e := xla m x + xll m x + (x 13 + x 14)) (by omega)
    (by rw [r9]; exact congrArg (ip m) (by omega)) (Gs := G)
    (fun o ho => by
      have := hs (xla m x + xll m x + (x 13 + x 14)) (by omega) o (by simp only [cfgE]; omega)
      simp only [cfgE] at this
      rw [r22, ip, add_w_add, show xla m x + xll m x + x 13 + x 14 = xla m x + xll m x + (x 13 + x 14) by omega]
      exact this) hcc hs
  have hsl' := slots_frame hfk rfl hsl
  rw [show xla m x + xll m x + x 13 + x 14 = xla m x + xll m x + (x 13 + x 14) by omega] at hlt
  obtain ⟨hMA', hMX'⟩ := mergeAtX_takeY hMA hMX hai (by rw [rows_len]; omega) (by omega) hlt
    (fun z => W3.row_cpy1 G G _ _ z)
  have g25 : m'.reg (Fin.ofNat 32 25) = w (xla m x + x 12 + (x 13 + x 14 + 1)) := by
    rw [Rotate.reg_at hm' 25]
    show (Sym.bin .add (.bin .sub (.var 25) (.var 23)) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, elVars, r25, r23,
      C10553.w_sub_neg (show x 14 < 2 ^ 64 by omega), C10553.w_add_one]
    exact congrArg w (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s3F_of (ph := .fin) (vset (v16 x) 13 (x 13 + x 14 + 1)) (vset_tail x) hpre he hcom' hlv hip hsl' ?_ ?_ h8
    · refine ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hS', hC', hdp, hspl, hmt, ⟨h512, hMA', hMX'⟩, .inr ?_⟩
      show x 13 + x 14 + 1 = (xY m x (xG3 m x Gr)).length
      rw [rows_len]; omega
    · exact ⟨(Rotate.reg_at hm' 18).trans r18, (Rotate.reg_at hm' 20).trans r20, g25,
        (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · simp only [S3.bud]
    rw [W3.bM_same hsl hsl']
    simp only [bM, rN, tN, r23, r25, C10553.neg_toNat (show x 14 < 2 ^ 64 by omega),
      C10553.w_toNat (show xla m x + x 12 + x 13 < 2 ^ 64 by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5ae4_0 : LeafGoal B9057.plan B9057.plan.cuts[342]! (B9057.plan.leaves addr% B9057 + 0x5ae4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s3F_A8 hA
  have hn := drop_nums hlv hip hP
  have hl28 := lvLen hpre
  obtain ⟨he, hK, hb2a, hla, -, -, hl1, hl2, hl3, -, -⟩ := hn
  have hr' := hr
  simp only [S3.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hcc, hdp, hspl, hmt, ⟨h512, hMA, hMX⟩, hai, hbt, h10⟩ := hP
  have hbt' := hbt
  rw [rows_len] at hbt'
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, S3.env, envEl, entryEnv] using hc _ List.mem_cons_self)
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [S3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, elVars, r18, r27,
    C10553.w_add_one, wNeIff (show x 12 + 1 < 2 ^ 64 by omega) (show xll m x < 2 ^ 64 by omega)] at hc1
  refine ⟨by simp, by dsimp only; simp only [S3.bud, bM, bF9, bI0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  change Match (envEl 22 21 9 m mh) _ m' at hm'
  change SameOutside (InWritable (envEl 22 21 9 m mh) (SEl 22 21 9)) mh m' at hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hS', hC', hfk⟩ := elToItems hpre hcom hm' hso rfl rfl (s := 1) (rs := 21) (.inr ⟨rfl, rfl⟩) rfl rfl
    (k := xla m x + x 12 + (x 13 + x 14)) (e := x 12) (by omega)
    (by rw [r9]; exact congrArg (ip m) (by omega)) (Gs := Ch)
    (fun o ho => by
      have := hcc (x 12) (by omega) o (by simp only [cfgE]; omega)
      simp only [cfgE] at this
      rw [r21, cpk, add_w_add]; exact this) hcc hs
  have hsl' := slots_frame hfk rfl hsl
  rw [show xla m x + xll m x + x 13 + x 14 = xla m x + xll m x + (x 13 + x 14) by omega] at hlt
  obtain ⟨hMA', hMX'⟩ := mergeAtX_takeX hMA hMX hai (by rw [rows_len]; omega) (by omega) hlt
    (fun z => W3.row_cpy1 G Ch _ _ z)
  have g25 : m'.reg (Fin.ofNat 32 25) = w (xla m x + (x 12 + 1) + (x 13 + x 14)) := by
    rw [Rotate.reg_at hm' 25]
    show (Sym.bin .add (.bin .sub (.var 25) (.var 23)) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, elVars, r25, r23,
      C10553.w_sub_neg (show x 14 < 2 ^ 64 by omega), C10553.w_add_one]
    exact congrArg w (by omega)
  have g24 : m'.reg (Fin.ofNat 32 24) = w (xla m x + xll m x + (x 13 + x 14)) := by
    rw [Rotate.reg_at hm' 24]
    show (Sym.bin .sub (.var 26) (.var 23)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, elVars, r26, r23,
      C10553.w_sub_neg (show x 14 < 2 ^ 64 by omega)]
    exact congrArg w (by omega)
  have g18 : m'.reg (Fin.ofNat 32 18) = w (x 12 + 1) := by
    rw [Rotate.reg_at hm' 18]
    show (Sym.bin .add (.var 18) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, elVars, r18, C10553.w_add_one]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s3F_of (ph := .oh) (vset (vset (v16 x) 12 (x 12 + 1)) 13 (x 13 + x 14)) (W3.vsetw_tail x) hpre he
      hcom' hlv hip hsl' ?_ ?_ h8
    · refine ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hS', hC', hdp, hspl, hmt, ⟨h512, hMA', hMX'⟩,
        (show x 12 + 1 < xll m x by omega), ?_⟩
      show x 13 + x 14 < (xY m x (xG3 m x Gr)).length
      rw [rows_len]; omega
    · exact ⟨g18, (Rotate.reg_at hm' 19).trans r19, (Rotate.reg_at hm' 20).trans r20, g24, g25,
        (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · have n344 : sN 344 m mh = x 10 := by
      rw [sN_val hsl (v := w (x 10)) (by simp [S3.slots, dS])]
      exact C10553.w_toNat (by omega)
    have n344' : sN 344 m m' = x 10 := by
      rw [sN_val hsl' (v := w (x 10)) (by simp [S3.slots, dS])]
      exact C10553.w_toNat (by omega)
    simp only [S3.bud]
    rw [W3.bM_same hsl hsl']
    simp only [bM, rN, tN, r23, r25, g25, n344, n344', C10553.neg_toNat (show x 14 < 2 ^ 64 by omega),
      C10553.w_toNat (show xla m x + x 12 + x 13 < 2 ^ 64 by omega),
      C10553.w_toNat (show xla m x + (x 12 + 1) + (x 13 + x 14) < 2 ^ 64 by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5ae4_1 : LeafGoal B9057.plan B9057.plan.cuts[342]! (B9057.plan.leaves addr% B9057 + 0x5ae4)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s3F_A8 hA
  have hn := drop_nums hlv hip hP
  have hl28 := lvLen hpre
  obtain ⟨he, hK, hb2a, hla, -, -, hl1, hl2, hl3, -, -⟩ := hn
  have hr' := hr
  simp only [S3.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hcc, hdp, hspl, hmt, ⟨h512, hMA, hMX⟩, hai, hbt, h10⟩ := hP
  have hbt' := hbt
  rw [rows_len] at hbt'
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, S3.env, envEl, entryEnv] using hc _ List.mem_cons_self)
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [S3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, elVars, r18, r27,
    C10553.w_add_one, wBeqIff (show x 12 + 1 < 2 ^ 64 by omega) (show xll m x < 2 ^ 64 by omega)] at hc1
  refine ⟨by simp, by dsimp only; simp only [S3.bud, bM, bF9, bI0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  change Match (envEl 22 21 9 m mh) _ m' at hm'
  change SameOutside (InWritable (envEl 22 21 9 m mh) (SEl 22 21 9)) mh m' at hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hS', hC', hfk⟩ := elToItems hpre hcom hm' hso rfl rfl (s := 1) (rs := 21) (.inr ⟨rfl, rfl⟩) rfl rfl
    (k := xla m x + x 12 + (x 13 + x 14)) (e := x 12) (by omega)
    (by rw [r9]; exact congrArg (ip m) (by omega)) (Gs := Ch)
    (fun o ho => by
      have := hcc (x 12) (by omega) o (by simp only [cfgE]; omega)
      simp only [cfgE] at this
      rw [r21, cpk, add_w_add]; exact this) hcc hs
  have hsl' := slots_frame hfk rfl hsl
  rw [show xla m x + xll m x + x 13 + x 14 = xla m x + xll m x + (x 13 + x 14) by omega] at hlt
  obtain ⟨hMA', hMX'⟩ := mergeAtX_takeX hMA hMX hai (by rw [rows_len]; omega) (by omega) hlt
    (fun z => W3.row_cpy1 G Ch _ _ z)
  have g25 : m'.reg (Fin.ofNat 32 25) = w (xla m x + (x 12 + 1) + (x 13 + x 14)) := by
    rw [Rotate.reg_at hm' 25]
    show (Sym.bin .add (.bin .sub (.var 25) (.var 23)) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, elVars, r25, r23,
      C10553.w_sub_neg (show x 14 < 2 ^ 64 by omega), C10553.w_add_one]
    exact congrArg w (by omega)
  have g18 : m'.reg (Fin.ofNat 32 18) = w (x 12 + 1) := by
    rw [Rotate.reg_at hm' 18]
    show (Sym.var 27).eval _ = _
    rw [Sym.eval_var, elVars, r27, hc1]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s3F_of (ph := .fin) (vset (vset (v16 x) 12 (x 12 + 1)) 13 (x 13 + x 14)) (W3.vsetw_tail x) hpre he
      hcom' hlv hip hsl' ?_ ?_ h8
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hS', hC', hdp, hspl, hmt, ⟨h512, hMA', hMX'⟩,
        .inl (show x 12 + 1 = xll m x from hc1)⟩
    · exact ⟨g18, (Rotate.reg_at hm' 20).trans r20, g25, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · simp only [S3.bud]
    rw [W3.bM_same hsl hsl']
    simp only [bM, rN, tN, r23, r25, C10553.neg_toNat (show x 14 < 2 ^ 64 by omega),
      C10553.w_toNat (show xla m x + x 12 + x 13 < 2 ^ 64 by omega)]
    omega
end ZesuExec.Fn.SortBlock.C9057
