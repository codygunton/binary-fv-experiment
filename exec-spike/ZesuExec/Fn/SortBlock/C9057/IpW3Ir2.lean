import ZesuExec.Fn.SortBlock.C9057.IpW3Ir

/-!
# `sort.block.block__anon_9057`: `mergeInternal`'s ends (S33 wave 2, W3)

The arms of `B9057+0x6648` (`ir2`) after one side is used up: `lastA` done (`ai + 1 = ll`, slot
304 = `la + ll`) and `Y` done (`bi + 1 = |Y|`, `ai < ll`). Two arms are infeasible by arithmetic:
`lastA` used up yet `la + ll ≠ la + ai + 1` (`6648_2`), `Y` used up with `la + ll = la + ai`
(`6648_4`).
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

set_option maxHeartbeats 400000 in
theorem B9057.leaf_6648_2 : LeafGoal B9057.plan B9057.plan.cuts[353]! (B9057.plan.leaves addr% B9057 + 0x6648)[2]! := by
  -- infeasible (arithmetic): `ai + 1 ≥ ll` and `ai < ll` give `la + ll = la + ai + 1`
  leaf_intro
  intro m mh hA hc
  exfalso
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s3F_A hA
  have hn := drop_nums hlv hip hP
  have hl28 := lvLen hpre
  obtain ⟨he, hK, hb2a, hla, hb12, -, hl1, hl2, hl3, -, hb2⟩ := hn
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hcc, hdp, hspl, hmt, ⟨h512, hMA, hMI⟩, hai, hbt, h10⟩ := hP
  have hE : S3.env m mh .ir2 = envIr m mh := rfl
  have s192 : (Sym.init 2 192 8).eval (envIr m mh) = w (x 12) := W3.irSlot hsl (by simp [S3.slots])
  have s56 : (Sym.init 2 56 8).eval (envIr m mh) = w (xll m x) := W3.irSlot hsl (by simp [S3.slots, iS2])
  have s304 : (Sym.init 2 304 8).eval (envIr m mh) = w (xla m x + xll m x) :=
    W3.irSlot hsl (by simp [S3.slots, iS2, dS, rS])
  have s328 : (Sym.init 2 328 8).eval (envIr m mh) = w (xla m x) := W3.irSlot hsl (by simp [S3.slots, iS2, dS, rS])
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [hE, SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s192, s56, C10553.w_add_one] at hc1
  rw [C10553.w_ult (by omega) (by omega)] at hc1
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hc1
  have hc2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [hE, SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s192, s304, s328, C10553.w_add_one,
    C10553.w_add, wNeIff (show xla m x + xll m x < 2 ^ 64 by omega)
      (show x 12 + 1 + xla m x < 2 ^ 64 by omega)] at hc2
  omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_6648_4 : LeafGoal B9057.plan B9057.plan.cuts[353]! (B9057.plan.leaves addr% B9057 + 0x6648)[4]! := by
  -- infeasible (arithmetic): `la + ll = la + ai` with `ai < ll`
  leaf_intro
  intro m mh hA hc
  exfalso
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s3F_A hA
  have hn := drop_nums hlv hip hP
  have hl28 := lvLen hpre
  obtain ⟨he, hK, hb2a, hla, hb12, -, hl1, hl2, hl3, -, hb2⟩ := hn
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hcc, hdp, hspl, hmt, ⟨h512, hMA, hMI⟩, hai, hbt, h10⟩ := hP
  have hE : S3.env m mh .ir2 = envIr m mh := rfl
  have s192 : (Sym.init 2 192 8).eval (envIr m mh) = w (x 12) := W3.irSlot hsl (by simp [S3.slots])
  have s304 : (Sym.init 2 304 8).eval (envIr m mh) = w (xla m x + xll m x) :=
    W3.irSlot hsl (by simp [S3.slots, iS2, dS, rS])
  have s328 : (Sym.init 2 328 8).eval (envIr m mh) = w (xla m x) := W3.irSlot hsl (by simp [S3.slots, iS2, dS, rS])
  have hc2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [hE, SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s192, s304, s328,
    C10553.w_add, wBeqIff (show xla m x + xll m x < 2 ^ 64 by omega)
      (show x 12 + xla m x < 2 ^ 64 by omega)] at hc2
  omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_6648_1 : LeafGoal B9057.plan B9057.plan.cuts[353]! (B9057.plan.leaves addr% B9057 + 0x6648)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s3F_A8 hA
  have hn := drop_nums hlv hip hP
  have hl28 := lvLen hpre
  obtain ⟨he, hK, hb2a, hla, hb12, -, hl1, hl2, hl3, -, hb2⟩ := hn
  have hr' := hr
  simp only [S3.regs, RegsAre] at hr'
  obtain ⟨r18, r19, r22, r23, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hcc, hdp, hspl, hmt, ⟨h512, hMA, hMI⟩, hai, hbt, h10⟩ := hP
  have hb2' := hb2 h512
  have hbt' := hbt
  rw [rows_len] at hbt'
  have hE : S3.env m mh .ir2 = envIr m mh := rfl
  have h368 : FrameU64 mh (frame cfg m) 368 (ip m (xb2s m x + x 12)) := SlotsAre.get hsl (by simp [S3.slots])
  have s192 : (Sym.init 2 192 8).eval (envIr m mh) = w (x 12) := W3.irSlot hsl (by simp [S3.slots])
  have s56 : (Sym.init 2 56 8).eval (envIr m mh) = w (xll m x) := W3.irSlot hsl (by simp [S3.slots, iS2])
  have s384 : (Sym.init 2 384 8).eval (envIr m mh) = ip m (xbs m x) := W3.irSlot hsl (by simp [S3.slots, iS2, dS])
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, S3.env, envIr, entryEnv] using hc _ List.mem_cons_self)
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [hE, SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s192, s56, C10553.w_add_one] at hc1
  rw [C10553.w_ult (by omega) (by omega)] at hc1
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hc1
  have hll : x 12 + 1 = xll m x := by omega
  refine ⟨by simp, by dsimp only; simp only [S3.bud, bM, bF9, bI0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  change Match (envIr m mh) _ m' at hm'
  change SameOutside (InWritable (envIr m mh) SIr) mh m' at hso
  have hb0 : (envIr m mh).base 0 = ip m (xla m x + xll m x + x 13) := W3.irBase0.trans r22
  have hb1 : (envIr m mh).base 1 = ip m (xla m x + x 12 + x 13) := by
    rw [W3.irBase1]; exact (congrArg (· - w 11) r23).trans (pSubC _ _)
  have hb3 : (envIr m mh).base 3 = ip m (xb2s m x + x 12) := W3.irBase3 h368
  obtain ⟨hcom', hs', hfk⟩ := W3.irStep hpre hcom (.inr ⟨rfl, rfl, rfl⟩) hm' hso rfl (by decide) (by decide) rfl rfl
    hb1 hb3 hb0 (by omega) (by simp only [xb2s] at *; omega) (by omega) (by simp only [xb2s] at *; omega) hs
  obtain ⟨hMA', hMI'⟩ := mergeAtI_takeX (Gm' := swG G (xla m x + x 12 + x 13) (xb2s m x + x 12))
    hMA hMI hai hbt (by omega) (by simp only [xb2s] at *; omega) hlt
    (fun z => by rw [W3.row_swG])
  rw [hll] at hMA' hMI'
  have hMP := mergedP_doneX (Ch := Ch) hMA' (fun h => (by omega : False).elim) (fun _ => hMI')
  have hsl' := slots_frame hfk rfl hsl
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s3F_of (ph := .md) (v16 x) (v16_tail x) hpre he hcom' hlv hip (W3.slots_dS (SlotsAre.left hsl')) ?_ ?_ h8
    · refine ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', hcc.keep fun e he' o ho => ?_, hdp, hspl, hmt,
        C10553.MergedP.of_eq hMP (show xla m x + xll m x + (xY m x (xG3 m x Gr)).length = x 10 by
          rw [rows_len]; omega)⟩
      rw [cbase, add_w_add]; exact hfk _ (by simp only [cfg_fs, cfgE] at *; omega)
    · exact ⟨(Rotate.reg_at hm' 1).trans s384, trivial⟩
  · have hd := W3.slots_dS (SlotsAre.left hsl)
    have hd' := W3.slots_dS (SlotsAre.left hsl')
    simp only [S3.bud]
    rw [W3.bM_same hd hd']
    simp only [bM]
    omega

theorem W3.ipK11 (m : Machine) (a k : Nat) : ip m a + w 11 + w (24 * k) = ip m (a + k + 0) + w 11 := by
  rw [Nat.add_zero, ip, ip, Nat.mul_add, ← add_w_add, BitVec.add_assoc (ptr m + w (24 * a)), BitVec.add_comm (w 11),
    ← BitVec.add_assoc]

set_option maxHeartbeats 400000 in
theorem B9057.leaf_6648_5 : LeafGoal B9057.plan B9057.plan.cuts[353]! (B9057.plan.leaves addr% B9057 + 0x6648)[5]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s3F_A8 hA
  have hn := drop_nums hlv hip hP
  have hl28 := lvLen hpre
  obtain ⟨he, hK, hb2a, hla, hb12, -, hl1, hl2, hl3, -, hb2⟩ := hn
  have hr' := hr
  simp only [S3.regs, RegsAre] at hr'
  obtain ⟨r18, r19, r22, r23, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hcc, hdp, hspl, hmt, ⟨h512, hMA, hMI⟩, hai, hbt, h10⟩ := hP
  have hb2' := hb2 h512
  have hbt' := hbt
  rw [rows_len] at hbt'
  have hE : S3.env m mh .ir2 = envIr m mh := rfl
  have h368 : FrameU64 mh (frame cfg m) 368 (ip m (xb2s m x + x 12)) := SlotsAre.get hsl (by simp [S3.slots])
  have s360 : (Sym.init 2 360 8).eval (envIr m mh) = w (x 10 - (xla m x + xll m x)) :=
    W3.irSlot hsl (by simp [S3.slots, iS2])
  have s192 : (Sym.init 2 192 8).eval (envIr m mh) = w (x 12) := W3.irSlot hsl (by simp [S3.slots])
  have s304 : (Sym.init 2 304 8).eval (envIr m mh) = w (xla m x + xll m x) :=
    W3.irSlot hsl (by simp [S3.slots, iS2, dS, rS])
  have s328 : (Sym.init 2 328 8).eval (envIr m mh) = w (xla m x) := W3.irSlot hsl (by simp [S3.slots, iS2, dS, rS])
  have s384 : (Sym.init 2 384 8).eval (envIr m mh) = ip m (xbs m x) := W3.irSlot hsl (by simp [S3.slots, iS2, dS])
  have s32 : (Sym.init 2 32 8).eval (envIr m mh) = ip m (xb2s m x) + w 11 :=
    W3.irSlot hsl (by simp [S3.slots, pS, ip3S])
  have s240 : (Sym.init 2 240 8).eval (envIr m mh) = ptr m + w 11 :=
    W3.irSlot hsl (by simp [S3.slots, pS, ip3S, i1B, Lv.slots, lvBase])
  have s168 : (Sym.init 2 168 8).eval (envIr m mh) = w (32 * xla m x) := W3.irSlot hsl (by simp [S3.slots, iS2])
  have s176 : (Sym.init 2 176 8).eval (envIr m mh) = w (8 * xla m x) := W3.irSlot hsl (by simp [S3.slots, iS2])
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, S3.env, envIr, entryEnv] using hc _ List.mem_cons_self)
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [hE, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, W3.irVars, r19, s360,
    C10553.w_add_one] at hc1
  rw [C10553.w_ult (by omega) (by omega)] at hc1
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hc1
  have hY : x 13 + 1 = x 10 - (xla m x + xll m x) := by omega
  refine ⟨by simp, by dsimp only; simp only [S3.bud, bM, bF9, bI0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  change Match (envIr m mh) _ m' at hm'
  change SameOutside (InWritable (envIr m mh) SIr) mh m' at hso
  have hb0 : (envIr m mh).base 0 = ip m (xla m x + xll m x + x 13) := W3.irBase0.trans r22
  have hb1 : (envIr m mh).base 1 = ip m (xla m x + x 12 + x 13) := by
    rw [W3.irBase1]; exact (congrArg (· - w 11) r23).trans (pSubC _ _)
  have hb3 : (envIr m mh).base 3 = ip m (xb2s m x + x 12) := W3.irBase3 h368
  obtain ⟨hcom', hs', hfk⟩ := W3.irStep hpre hcom (.inl ⟨rfl, rfl, rfl⟩) hm' hso rfl (by decide) (by decide) rfl rfl
    hb0 hb1 hb3 (by omega) (by omega) (by simp only [xb2s] at *; omega) (by omega) hs
  obtain ⟨hMA', hMI'⟩ := mergeAtI_takeY (Gm' := swG G (xla m x + xll m x + x 13) (xla m x + x 12 + x 13))
    hMA hMI hai hbt (by omega) (by simp only [xb2s] at *; omega) hlt
    (fun z => by rw [W3.swG_comm, W3.row_swG])
  have hsl' := slots_frame hfk rfl hsl
  have g1 : m'.reg (Fin.ofNat 32 1) = ip m (xbs m x) := (Rotate.reg_at hm' 1).trans s384
  have g10 : m'.reg (Fin.ofNat 32 10) = w (xll m x - x 12 - 0) := by
    refine (Rotate.reg_at hm' 10).trans ?_
    show (Sym.bin .sub (.init 2 304 8) (.bin .add (.init 2 192 8) (.init 2 328 8))).eval (envIr m mh) = _
    simp only [Sym.eval_bin, BinOp.eval, s304, s192, s328, C10553.w_add]
    rw [wsub (by omega) (by omega)]; exact congrArg w (by omega)
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (xb2s m x + x 12 + 0) + w 11 := by
    refine (Rotate.reg_at hm' 11).trans ?_
    show (Sym.bin .add (.init 2 32 8) (.bin .sub (.bin .sll (.init 2 192 8) (.lit 5))
      (.bin .sll (.init 2 192 8) (.lit 3)))).eval (envIr m mh) = _
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s32, s192]
    rw [ev24 (by omega)]; exact W3.ipK11 m _ _
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (xla m x + x 12 + (x 13 + 1) + 0) + w 11 := by
    refine (Rotate.reg_at hm' 12).trans ?_
    show (Sym.bin .add (.bin .add (.init 2 240 8) (.bin .sub (.init 2 168 8) (.init 2 176 8)))
      (.bin .sub (.bin .sll (.var 18) (.lit 5)) (.bin .sll (.var 18) (.lit 3)))).eval (envIr m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, W3.irVars, s240, s168, s176, r18]
    rw [wsub (by omega) (by omega), ev24 (by omega), show 32 * xla m x - 8 * xla m x = 24 * xla m x by omega,
      BitVec.add_assoc (ptr m), BitVec.add_comm (w 11) (w (24 * xla m x)), ← BitVec.add_assoc,
      show ptr m + w (24 * xla m x) = ip m (xla m x) from rfl, W3.ipK11]
    exact congrArg (fun k => ip m k + w 11) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s3F_of (ph := .bs2) (vset (vset (v16 x) 13 (x 13 + 1)) 14 0) (W3.vsetw_tail x) hpre he hcom' hlv hip
      (W3.slots_dS (SlotsAre.left hsl')) ?_ ?_ h8
    · refine ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', hcc.keep fun e he' o ho => ?_, hdp, hspl, hmt, h512, _,
        hMA', hMI', ?_, (show 0 < xll m x - x 12 by omega), (bswapG_zero _ _ _).symm⟩
      · rw [cbase, add_w_add]; exact hfk _ (by simp only [cfg_fs, cfgE] at *; omega)
      · show x 13 + 1 = (xY m x (xG3 m x Gr)).length
        rw [rows_len]; exact hY
    · exact ⟨g1, g10, g11, g12, trivial⟩
  · have hd := W3.slots_dS (SlotsAre.left hsl)
    have hd' := W3.slots_dS (SlotsAre.left hsl')
    have n344 : sN 344 m mh = x 10 := by
      rw [sN_val hsl (v := w (x 10)) (by simp [S3.slots, iS2, dS])]; exact C10553.w_toNat (by omega)
    have n328 : sN 328 m mh = xla m x := by
      rw [sN_val hsl (v := w (xla m x)) (by simp [S3.slots, iS2, dS, rS])]; exact C10553.w_toNat (by omega)
    have n18 : rN 18 mh = x 12 + x 13 + 1 := by simp only [rN, r18, w, BitVec.toNat_ofNat]; omega
    have n10 : rN 10 m' = xll m x - x 12 - 0 := by simp only [rN, g10, w, BitVec.toNat_ofNat]; omega
    simp only [S3.bud, n344, n328, n18, n10]
    rw [W3.bM_same hd hd']
    simp only [bM]
    omega

end ZesuExec.Fn.SortBlock.C9057
