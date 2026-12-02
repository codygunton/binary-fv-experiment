import ZesuExec.Fn.SortBlock.C9057.IpS3Leaves1

/-!
# `sort.block.block__anon_9057`: segment 3's comparator calls (S33)

`mergeExternal`'s inner head `B9057+0x5ad0` (`ih`) → `lt(items[la + ll + bi + t], cache[ai])` →
`B9057+0x5ae4` (`ir`), as `PwLeaves4.lean`'s `leaf_33c0_0`.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe neg)
open ZesuExec.Fn.SortBlock.C9057.S3

set_option maxRecDepth 8000


/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))
set_option maxHeartbeats 400000 in
theorem B9057.leaf_5ad0_0 : LeafGoal B9057.plan B9057.plan.cuts[341]! (B9057.plan.leaves addr% B9057 + 0x5ad0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s3F_A8 hA
  have hn := drop_nums hlv hip hP
  have hl28 := lvLen hpre
  obtain ⟨he, hK, -, -, -, -, hl1, hl2, hl3, -, -⟩ := hn
  have hr' := hr
  simp only [S3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r18, r19, r20, r21, r22, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hcc, hdp, hspl, hmt, hmx, hal, hbt⟩ := hP
  have hbt' := hbt
  rw [rows_len] at hbt'
  have h512 := hmx.1
  refine ⟨by simp, by dsimp only; simp only [S3.bud, bM, bF9, bI0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  change Match (envF cfg m mh) _ m' at hm'
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' G := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hcc.keep fun _ _ _ _ => hall _
  have hk : RegsAre m' (S3.regs m x .ir) := by
    simp only [S3.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 9).trans r9, (Rotate.reg_at hm' 18).trans r18, (Rotate.reg_at hm' 19).trans r19,
      (Rotate.reg_at hm' 20).trans r20, (Rotate.reg_at hm' 21).trans r21, (Rotate.reg_at hm' 22).trans r22,
      (Rotate.reg_at hm' 23).trans r10, (Rotate.reg_at hm' 24).trans r24, (Rotate.reg_at hm' 25).trans r25,
      (Rotate.reg_at hm' 26).trans r26, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  have g1 : m'.reg 1 = w addr% B9057 + 0x5ae4 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = ip m (xla m x + xll m x + x 13 + x 14) := (Rotate.reg_at hm' 10).trans r22
  have g11 : m'.reg 11 = cpk m (x 12) := (Rotate.reg_at hm' 11).trans r21
  have E1 : EAt m m' (m'.reg 10) G (xla m x + xll m x + x 13 + x 14) := .inl ⟨hs', by omega, g10⟩
  have E0 : EAt m m' (m'.reg 11) Ch (x 12) := .inr ⟨hC', by omega, g11⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · refine callE_pre hpre hcom' E1 E0 ?_ (by unfold RetAligned; rw [g1]; decide)
    rw [g10, g11]; intro e
    have a := (E1.range hpre 0 (by decide)).2
    have b := (E0.range hpre 0 (by decide)).2
    rw [g10, e] at a; rw [g11] at b
    have hd := items_stack hpre
    have hst := (pre_stack hpre).2.2.1
    rw [cfg_stack] at hd
    simp only [cfgE] at *
    rcases a with ⟨a1, a2, a3⟩ | ⟨a, a'⟩ <;> rcases b with ⟨b1, b2, b3⟩ | ⟨b, b'⟩ <;> rcases hd with hd | hd <;> omega
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', h10'', hpc'', hcs, hfk, hik⟩ := callE_post hpre hcom' E1 E0 hpost
  all_goals have hsl'' := slots_frame hfk rfl hsl'
  all_goals have hk'' := qRegsSaved hcs rfl hk
  · rw [hpc'', g1]; decide
  · exact s3F_of (ph := .ir) (v16 x) (v16_tail x) hpre (by rw [hpc'', g1]; decide) hcom'' hlv hip hsl''
      ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs'.keep hik, cache_frame hfk hC', hdp, hspl, hmt, hmx, hal, hbt, h10''⟩ hk'' h8
  · have e := fun o h => sN_same hsl hsl'' (fun p hp => hp) (o := o) h
    have eI : bI0 m m'' = bI0 m mh := by
      have h112 := e 112 (by simp [S3.slots, pS, ip3S, i1B, exists_or, exists_eq', exists_eq])
      simp only [sN] at h112
      simp only [bI0, slS, h112]
    have hk3 := hk''
    simp only [S3.regs, RegsAre] at hk3
    obtain ⟨-, -, -, -, -, -, q23, -, q25, -⟩ := hk3
    simp only [S3.bud, bM, pD, bF9, eI, rN, tN, q23, q25, r10, r25,
      e 208 (by simp [S3.slots, pS, exists_or, exists_eq', exists_eq]),
      e 344 (by simp [S3.slots, dS, exists_or, exists_eq', exists_eq]),
      e 336 (by simp [S3.slots, dS, rS, exists_or, exists_eq', exists_eq]),
      e 264 (by simp [S3.slots, dS, rS, exists_or, exists_eq', exists_eq]),
      e 272 (by simp [S3.slots, dS, rS, exists_or, exists_eq', exists_eq]),
      e 376 (by simp [S3.slots, dS, exists_or, exists_eq', exists_eq]),
      e 312 (by simp [S3.slots, pS, ip3S, exists_or, exists_eq', exists_eq])]
    simp only [ltC, AeLessThan.bound]
    omega

/-! ## The `minA` scan: `B9057+0x5b5c` (`sc`) → `lt(items[bs + q·K], items[mn])` → `B9057+0x5b84` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5b5c_0 : LeafGoal B9057.plan B9057.plan.cuts[343]! (B9057.plan.leaves addr% B9057 + 0x5b5c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s3F_A8 hA
  have hl28 := lvLen hpre
  obtain ⟨-, -, hel, -⟩ := C10553.pair_bounds hlv hip.2.2
  have hr' := hr
  simp only [S3.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Ch, G, hctx, hs, hcc, hri, hbb, hF⟩ := hP
  obtain ⟨hix, hdc, hspl, hq1, hq, i0, hi0, hmn, hle⟩ := hF
  obtain ⟨hK0, -, -, -, -, hbAe, hbs⟩ := hri.1
  have hel' : xe m x ≤ len m := hel
  have hm1 : (x 12 + 1) * xK m x ≤ ((xP m x).n - x 9) * xK m x :=
    Nat.mul_le_mul_right _ (by simp only [xn] at hq; omega)
  have hm2 : i0 * xK m x < x 12 * xK m x := Nat.mul_lt_mul_of_pos_right hi0 hK0
  have hfA : xbs m x + x 12 * xK m x < len m := by
    simp only [Nat.add_mul, Nat.one_mul] at hm1; simp only [xbs, xK, xe] at *; omega
  have hmnl : x 11 < len m := by rw [hmn]; simp only [xbs, xK] at *; omega
  have hne : x 11 ≠ xbs m x + x 12 * xK m x := by rw [hmn]; simp only [xbs, xK] at *; omega
  have hs24 := fun (k : Nat) (hk : k < 2 ^ 32) => ev24 hk
  refine ⟨by simp, by dsimp only; simp only [S3.bud, bF9, bI0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  change Match (envF cfg m mh) _ m' at hm'
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' G := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hcc.keep fun _ _ _ _ => hall _
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hk : RegsAre m' (S3.regs m x .sr) := by
    simp only [S3.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 9).trans r9, (Rotate.reg_at hm' 18).trans r18, (Rotate.reg_at hm' 19).trans r19,
      (Rotate.reg_at hm' 20).trans r20, (Rotate.reg_at hm' 21).trans r21, (Rotate.reg_at hm' 22).trans r22,
      (Rotate.reg_at hm' 23).trans r23, (Rotate.reg_at hm' 24).trans r24, (Rotate.reg_at hm' 26).trans r26,
      (Rotate.reg_at hm' 27).trans r27, trivial⟩
  have g1 : m'.reg 1 = w addr% B9057 + 0x5b84 := Rotate.reg_at hm' 1
  have g10 : m'.reg (Fin.ofNat 32 10) = ip m (xbs m x + x 12 * xK m x) := by
    rd hm' 10
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 27 (by decide), v 20 (by decide), r27, r20]
    rw [hs24 _ (by omega)]
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (x 11) := by
    rd hm' 11
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 27 (by decide), v 9 (by decide), r27, r9]
    rw [hs24 _ (by omega)]
  have E1 : EAt m m' (m'.reg 10) G (xbs m x + x 12 * xK m x) := .inl ⟨hs', hfA, g10⟩
  have E0 : EAt m m' (m'.reg 11) G (x 11) := .inl ⟨hs', hmnl, g11⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · refine callE_pre hpre hcom' E1 E0 ?_ (by unfold RetAligned; rw [g1]; decide)
    intro e
    exact ip_ne (by omega) (by omega) (Ne.symm hne) (g10.symm.trans (e.trans g11))
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', h10'', hpc'', hcs, hfk, hik⟩ := callE_post hpre hcom' E1 E0 hpost
  all_goals have hsl'' := slots_frame hfk rfl hsl'
  all_goals have hk'' := qRegsSaved hcs rfl hk
  · rw [hpc'', g1]; decide
  · exact s3F_of (ph := .sr) (v16 x) (v16_tail x) hpre (by rw [hpc'', g1]; decide) hcom'' hlv hip hsl''
      ⟨G1, Gp, Ch, G, hctx, hs'.keep hik, cache_frame hfk hC', hri, hbb,
        hix, hdc, hspl, hq1, hq, ⟨i0, hi0, hmn, hle⟩, h10''⟩ hk'' h8
  · have e := fun o h => sN_same hsl hsl'' (fun p hp => hp) (o := o) h
    have eI : bI0 m m'' = bI0 m mh := by
      have h112 := e 112 (by simp [S3.slots, pS, ip3S, i1B, exists_or, exists_eq', exists_eq])
      simp only [sN] at h112
      simp only [bI0, slS, h112]
    have hk3 := hk''
    simp only [S3.regs, RegsAre] at hk3
    obtain ⟨-, -, -, q20, -, q22, q23, q24, q26, -⟩ := hk3
    simp only [S3.bud, pS9, bF9, eI, rN, q20, q22, q23, q24, q26, r20, r22, r23, r24, r26,
      e 208 (by simp [S3.slots, pS, exists_or, exists_eq', exists_eq]),
      e 328 (by simp [S3.slots, rS, exists_or, exists_eq', exists_eq]),
      e 336 (by simp [S3.slots, rS, exists_or, exists_eq', exists_eq]),
      e 264 (by simp [S3.slots, rS, exists_or, exists_eq', exists_eq]),
      e 272 (by simp [S3.slots, rS, exists_or, exists_eq', exists_eq])]
    simp only [ltC, AeLessThan.bound]
    omega

/-! ## `mergeInternal`: `B9057+0x662c` (`im`) → `lt(items[la + ll + bi], buffer2[ai])` → `B9057+0x6648` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_662c_0 : LeafGoal B9057.plan B9057.plan.cuts[352]! (B9057.plan.leaves addr% B9057 + 0x662c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s3F_A8 hA
  have hn := drop_nums hlv hip hP
  have hl28 := lvLen hpre
  obtain ⟨he, hK, hb2a, hla, hb12, -, hl1, hl2, hl3, -, hb2⟩ := hn
  have hr' := hr
  simp only [S3.regs, RegsAre] at hr'
  obtain ⟨r10, r19, r22, r23, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hcc, hdp, hspl, hmt, hmi, hal, hbt⟩ := hP
  have hbt' := hbt
  rw [rows_len] at hbt'
  have hb2' := hb2 hmi.1
  have s368 : (Sym.init 0 368 8).eval (envF cfg m mh) = ip m (xb2s m x + x 12) :=
    lvSlot hsl (by simp [S3.slots])
  refine ⟨by simp, by dsimp only; simp only [S3.bud, bM, bF9, bI0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  change Match (envF cfg m mh) _ m' at hm'
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' G := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hcc.keep fun _ _ _ _ => hall _
  have hk : RegsAre m' (S3.regs m x .ir2) := by
    simp only [S3.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 18).trans r10, (Rotate.reg_at hm' 19).trans r19,
      (Rotate.reg_at hm' 22).trans r22, (Rotate.reg_at hm' 23).trans r23, trivial⟩
  have g1 : m'.reg 1 = w addr% B9057 + 0x6648 := Rotate.reg_at hm' 1
  have g10 : m'.reg (Fin.ofNat 32 10) = ip m (xla m x + xll m x + x 13) := (Rotate.reg_at hm' 10).trans r22
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (xb2s m x + x 12) := (Rotate.reg_at hm' 11).trans s368
  have E1 : EAt m m' (m'.reg 10) G (xla m x + xll m x + x 13) := .inl ⟨hs', by omega, g10⟩
  have E0 : EAt m m' (m'.reg 11) G (xb2s m x + x 12) := .inl ⟨hs', by simp only [xb2s] at *; omega, g11⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · refine callE_pre hpre hcom' E1 E0 ?_ (by unfold RetAligned; rw [g1]; decide)
    intro e
    exact ip_ne (by omega) (by simp only [xb2s] at *; omega) (by simp only [xb2s] at *; omega)
      (g10.symm.trans (e.trans g11))
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', h10'', hpc'', hcs, hfk, hik⟩ := callE_post hpre hcom' E1 E0 hpost
  all_goals have hsl'' := slots_frame hfk rfl hsl'
  all_goals have hk'' := qRegsSaved hcs rfl hk
  · rw [hpc'', g1]; decide
  · exact s3F_of (ph := .ir2) (v16 x) (v16_tail x) hpre (by rw [hpc'', g1]; decide) hcom'' hlv hip hsl''
      ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs'.keep hik, cache_frame hfk hC', hdp, hspl, hmt, hmi, hal, hbt, h10''⟩ hk'' h8
  · have e := fun o h => sN_same hsl hsl'' (fun p hp => hp) (o := o) h
    have eI : bI0 m m'' = bI0 m mh := by
      have h112 := e 112 (by simp [S3.slots, pS, ip3S, i1B, exists_or, exists_eq', exists_eq])
      simp only [sN] at h112
      simp only [bI0, slS, h112]
    have hk3 := hk''
    simp only [S3.regs, RegsAre] at hk3
    obtain ⟨q18, -⟩ := hk3
    simp only [S3.bud, bM, pD, bF9, eI, rN, q18, r10,
      e 208 (by simp [S3.slots, pS, exists_or, exists_eq', exists_eq]),
      e 344 (by simp [S3.slots, iS2, dS, exists_or, exists_eq', exists_eq]),
      e 328 (by simp [S3.slots, iS2, dS, rS, exists_or, exists_eq', exists_eq]),
      e 336 (by simp [S3.slots, iS2, dS, rS, exists_or, exists_eq', exists_eq]),
      e 264 (by simp [S3.slots, iS2, dS, rS, exists_or, exists_eq', exists_eq]),
      e 272 (by simp [S3.slots, iS2, dS, rS, exists_or, exists_eq', exists_eq]),
      e 376 (by simp [S3.slots, iS2, dS, exists_or, exists_eq', exists_eq]),
      e 312 (by simp [S3.slots, pS, ip3S, exists_or, exists_eq', exists_eq])]
    simp only [ltC, AeLessThan.bound]
    omega

end ZesuExec.Fn.SortBlock.C9057
