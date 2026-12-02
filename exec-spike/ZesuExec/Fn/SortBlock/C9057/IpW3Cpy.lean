import ZesuExec.Fn.SortBlock.C9057.IpW3Fin

/-!
# `sort.block.block__anon_9057`: `mergeExternal`'s final `memcpy` (S33 wave 2, W3)

`B9057+0x5c2c` (`fin`, one side used up) → `memcpy(items[la + ai + bi], cache[ai], ll − ai)` →
`B9057+0x5c70` (`cr`): the merge done (`mergedP_doneX`/`mergedP_doneY_cpy`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe neg cpyG)
open ZesuExec.Fn.SortBlock.C9057.S3

set_option maxRecDepth 8000

namespace W3

theorem cpyG_zero (Gd Gs : Nat → Nat → Byte) (d s : Nat) : cpyG Gd Gs d s 0 = Gd := by
  funext e o; simp only [cpyG]; rw [if_neg (by omega)]

/-- A `memcpy` into the cache keeps the frame from the cache's end (`12680`, `pull`) on. -/
theorem cacheCpy_hi {m mh m'' : Machine} (h : Pre cfg m) (hp : ziskMemcpy mh = some m'') {d n : Nat}
    (h10 : mh.reg 10 = cpk m d) (h12 : mh.reg 12 = w (24 * n)) (hdn : d + n ≤ 512) :
    ∀ j, 12680 ≤ j → j < cfg.fs → m''.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
  intro j hj1 hj2
  have hst := frame_in_stack h hj2
  refine memcpy_out hp (fun hx => ?_) (stack_not_scratch h hst)
  have hin := dst_in9 (cache_fit9 h).1 hdn h10 h12 hx
  have hc := cbase_toNat9 h
  unfold InRange at hin
  rw [frame_addr h hj2] at hin
  omega

/-- Frame slots below the cache or from its end, kept. -/
theorem slots_lohi {m mh m' : Machine} {L : List (Nat × Word)}
    (hk : ∀ j < cfg.fs, (j < 392 ∨ 12680 ≤ j) → m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j))
    (hL : (L.all fun p => decide ((p.1 + 8 ≤ 392 ∨ 12680 ≤ p.1) ∧ p.1 + 8 ≤ 13104)) = true)
    (hs : SlotsAre mh (frame cfg m) L) : SlotsAre m' (frame cfg m) L := by
  induction L with
  | nil => trivial
  | cons p L ih =>
    obtain ⟨o, v⟩ := p
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hL
    exact ⟨hs.1.keep fun t ht => hk _ (by rw [cfg_fs]; omega) (by omega), ih hL.2 hs.2⟩

end W3

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5c2c_0 : LeafGoal B9057.plan B9057.plan.cuts[345]! (B9057.plan.leaves addr% B9057 + 0x5c2c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s3F_A8 hA
  have hn := drop_nums hlv hip hP
  have hl28 := lvLen hpre
  obtain ⟨he, hK, hb2a, hla, -, -, hl1, hl2, hl3, -, -⟩ := hn
  have hr' := hr
  simp only [S3.regs, RegsAre] at hr'
  obtain ⟨r18, r20, r25, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hcc, hdp, hspl, hmt, ⟨h512, hMA, hMX⟩, hend⟩ := hP
  have hai := hMA.2.1
  have hbi := hMA.2.2.1
  rw [rows_len] at hbi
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
  have g1 : m'.reg 1 = w addr% B9057 + 0x5c70 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = ip m (xla m x + x 12 + x 13) := by
    refine (Rotate.reg_at hm' 10).trans ?_
    show (Sym.bin .add (.var 20) (.bin .sub (.bin .sll (.var 25) (.lit 5)) (.bin .sll (.var 25) (.lit 3)))).eval
      (envF cfg m mh) = _
    rw [Sym.eval_bin, vF (by decide) r20, w24s (vF (by decide) r25) (by omega)]; rfl
  have g11 : m'.reg 11 = cpk m (x 12) := by
    refine (Rotate.reg_at hm' 11).trans ?_
    show (Sym.bin .add (.ptr 0 392) (.bin .sub (.bin .sll (.var 18) (.lit 5)) (.bin .sll (.var 18) (.lit 3)))).eval
      (envF cfg m mh) = _
    rw [addCpk cpkS (w24s (vF (by decide) r18) (by omega)), Nat.zero_add]
  have g12 : m'.reg 12 = w (24 * (xll m x - x 12)) := by
    refine (Rotate.reg_at hm' 12).trans ?_
    show (Sym.bin .sub (.bin .sll (.bin .sub (.var 27) (.var 18)) (.lit 5))
      (.bin .sll (.bin .sub (.var 27) (.var 18)) (.lit 3))).eval (envF cfg m mh) = _
    exact w24s (subS (vF (by decide) r27) (vF (by decide) r18) (by omega) (by omega)) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre9 hpre hcom' hs' hC' false g10 g11 g12 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hfk, hrk⟩ := cpyCI9 hpre hcom' hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x5c70 := by rw [memcpy_eq hpost]; dsimp only; rw [g1]; decide
  all_goals have hsl'' := slots_frame hfk rfl hsl'
  · exact hpc''
  · have hMP : MergedP cfg.E cfg.key (xP m x) (xG3 m x Gr) (cpyG G Ch (xla m x + x 12 + x 13) (x 12) (xll m x - x 12))
        (xla m x) (xll m x) (xL m x Gp) (xY m x (xG3 m x Gr)) (xla m x + xll m x + (xY m x (xG3 m x Gr)).length) := by
      rcases hend with h | h
      · rw [h] at hMA ⊢
        rw [Nat.sub_self, W3.cpyG_zero]
        exact mergedP_doneX hMA (fun _ => hMX) (fun h5 => absurd h5 (by omega))
      · rw [h] at hMA ⊢
        exact mergedP_doneY_cpy hMA hMX h512 (by omega)
    refine s3F_of (ph := .cr) (v16 x) (v16_tail x) hpre hpc'' hcom'' hlv hip hsl''
      ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hI'', hC'', hdp, hspl, hmt, h512,
        C10553.MergedP.of_eq hMP (show xla m x + xll m x + (xY m x (xG3 m x Gr)).length = x 10 by
          rw [rows_len]; omega)⟩ trivial h8
  · simp only [S3.bud]
    rw [W3.bM_same hsl hsl'']
    simp only [bM, Callee.memcpy]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5c7c_3 : LeafGoal B9057.plan B9057.plan.cuts[347]! (B9057.plan.leaves addr% B9057 + 0x5c7c)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s3F_A8 hA
  have hn := drop_nums hlv hip hP
  have hl28 := lvLen hpre
  obtain ⟨he, hK, hb2a, hla, hb12, hb2, hl1, hl2, hl3, -, -⟩ := hn
  have hr' := hr
  simp only [S3.regs, RegsAre] at hr'
  obtain ⟨r1, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hcc, hdp, hspl, hmt, hMg⟩ := hP
  have hlK : x 5 ≤ xK m x := hdp.1.1.2.2.2.1
  have hsp1 : xbs m x - x 5 ≤ x 10 := hspl.1
  have s200 : (Sym.init 0 200 8).eval (envF cfg m mh) = w (lS m (x 1) (x 0) / iB m (x 1) (x 0) (x 3)) :=
    lvSlot hsl (by simp [S3.slots, pS, ip3S])
  have s64 : (Sym.init 0 64 8).eval (envF cfg m mh) = w (24 * xK m x) :=
    lvSlot hsl (by simp [S3.slots, pS, ip3S])
  have hKd : xK m x = lS m (x 1) (x 0) / iB m (x 1) (x 0) (x 3) + 1 := rfl
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [S3.env, SBool.eval, Sym.eval_lit, s200] at c2
  rw [C10553.w_ult (by omega) (by omega)] at c2
  simp only [decide_eq_true_eq] at c2
  have hK512 : xK m x ≤ 512 := by omega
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
  have g1 : m'.reg 1 = w addr% B9057 + 0x5cc4 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = cpk m 0 := (Rotate.reg_at hm' 10).trans cpkS
  have g11 : m'.reg 11 = ip m (xbs m x) := (Rotate.reg_at hm' 11).trans (vF (by decide) r1)
  have g12 : m'.reg 12 = w (24 * xK m x) := (Rotate.reg_at hm' 12).trans s64
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre9 hpre hcom' hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega) (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hfk, hrk⟩ := cpyIC9 hpre hcom' hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x5cc4 := by rw [memcpy_eq hpost]; dsimp only; rw [g1]; decide
  all_goals have hhi := W3.cacheCpy_hi hpre hpost g10 g12 (by omega)
  all_goals have hsl'' : SlotsAre m'' (frame cfg m) (S3.slots m x .md) :=
    W3.slots_lohi (fun j hj hj' => hj'.elim (fun h => hfk j h) (fun h => hhi j h hj)) rfl hsl'
  · exact hpc''
  · refine s3F_of (ph := .cc) (v16 x) (v16_tail x) hpre hpc'' hcom'' hlv hip hsl''
      ⟨G1, Gp, Chr, Gr, _, G, hctx, hI'', hC'', hdp, hspl, hmt, ⟨G, hMg, .inl ⟨hK512, rfl, ?_⟩⟩, hK512⟩ trivial h8
    exact C10553.rowsAt_cpyG_in _ _ (Nat.le_refl _) (Nat.le_refl _)
  · obtain ⟨hb, h312, h376⟩ := W3.bP_same hsl hsl''
    have n376 : sN 376 m mh = xbs m x - x 10 := by
      rw [sN_val hsl (v := w (xbs m x - x 10)) (by simp [S3.slots, dS])]
      exact C10553.w_toNat (by omega)
    have n312 : sN 312 m mh = xK m x := by
      rw [sN_val hsl (v := w (xK m x)) (by simp [S3.slots, pS, ip3S])]
      exact C10553.w_toNat (by omega)
    simp only [S3.bud, bM, Callee.memcpy, h376, n376, n312]
    omega

end ZesuExec.Fn.SortBlock.C9057
