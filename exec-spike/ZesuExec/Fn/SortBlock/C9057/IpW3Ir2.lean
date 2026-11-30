import ZesuExec.Fn.SortBlock.C9057.IpW3Ir
import ZesuExec.Image.Names

/-!
# `sort.block.block__anon_9057`: `mergeInternal`'s ends (S33 wave 2, W3)

The arms of `B9057+0x6648` (`ir2`) after one side is used up: `lastA` done (`ai + 1 = ll`, slot
304 = `la + ll`) and `Y` done (`bi + 1 = |Y|`, `ai < ll`). Two arms are infeasible by arithmetic:
`lastA` used up yet `la + ll ≠ la + ai + 1` (`6648_2`), `Y` used up with `la + ll = la + ai`
(`6648_4`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs RegsAre)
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
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s3F_A hA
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
  · refine s3F_of (ph := .md) (v16 x) (v16_tail x) hpre he hcom' hlv hip (W3.slots_dS (SlotsAre.left hsl')) ?_ ?_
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

end ZesuExec.Fn.SortBlock.C9057
