import ZesuExec.Fn.SortBlock.C9057.IpW3Bw2
import ZesuExec.Fn.SortBlock.C10553.IpMergeLib

/-!
# `sort.block.block__anon_9057`: `mergeInternal`'s end (S33 wave 2, W3)

`B9057+0x6a0c` (`bs2`): the last element of the final `blockSwap` of `buffer2`'s rest → the merge
done (`md`, `B9057+0x5c7c`), by `mergedP_doneY_swap` (`C10553/IpMergeLib.lean`).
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

set_option maxHeartbeats 400000 in
theorem B9057.leaf_6a0c_1 : LeafGoal B9057.plan B9057.plan.cuts[354]! (B9057.plan.leaves addr% B9057 + 0x6a0c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s3F_A8 hA
  have hn := drop_nums hlv hip hP
  have hl28 := lvLen hpre
  obtain ⟨he, hK, hb2a, hla, hb12, -, hl1, hl2, hl3, -, hb2⟩ := hn
  have hr' := hr
  simp only [S3.regs, RegsAre] at hr'
  obtain ⟨r1, r10, r11, r12, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hcc, hdp, hspl, hmt, h512, Gm, hMA, hMI, hbY, hi, hG⟩ := hP
  have hb2' := hb2 h512
  have hai := hMA.2.1
  have hbY' := hbY
  rw [rows_len] at hbY'
  have hE : S3.env m mh .bs2 = envSw 12 11 11 11 m mh := rfl
  have hc0 := hc _ List.mem_cons_self
  simp only [hE, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, swVars, r10,
    W3.w_dec (show 1 ≤ xll m x - x 12 - x 14 by omega) (by omega),
    pwEq0 (show xll m x - x 12 - x 14 - 1 < 2 ^ 64 by omega)] at hc0
  refine ⟨by simp, by dsimp only; simp only [S3.bud, bM, bF9, bI0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := xla m x + x 12 + x 13 + x 14) (y := xb2s m x + x 12 + x 14) (by rw [r12]; exact pSubC _ _)
    (by rw [r11]; exact pSubC _ _) (by omega) (by simp only [xb2s] at *; omega)
    (by simp only [xb2s] at *; omega) hs
  have hG' : swG G (xla m x + x 12 + x 13 + x 14) (xb2s m x + x 12 + x 14) =
      bswapG Gm (xla m x + x 12 + (xY m x (xG3 m x Gr)).length) (xb2s m x + x 12) (xll m x - x 12) := by
    rw [hG, show xll m x - x 12 = x 14 + 1 by omega, ← hbY]
    exact bswapG_succ Gm hi (.inr (.inl (by simp only [xb2s] at *; omega)))
  rw [hG'] at hs'
  rw [hbY] at hMA hMI
  have hMP := mergedP_doneY_swap hMA hMI h512 (by omega) (by simp only [xb2s] at *; omega)
  have hsl' := slots_frame hfk rfl hsl
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s3F_of (ph := .md) (v16 x) (v16_tail x) hpre he hcom' hlv hip hsl' ?_ ?_ h8
    · refine ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', hcc.keep fun e he' o ho => ?_, hdp, hspl, hmt,
        C10553.MergedP.of_eq hMP (show xla m x + xll m x + (xY m x (xG3 m x Gr)).length = x 10 by
          rw [rows_len]; omega)⟩
      rw [cbase, add_w_add]; exact hfk _ (by simp only [cfg_fs, cfgE] at *; omega)
    · exact ⟨(Rotate.reg_at hm' 1).trans r1, trivial⟩
  · have n10 : rN 10 mh = xll m x - x 12 - x 14 := by
      simp only [rN, r10, w, BitVec.toNat_ofNat]; omega
    simp only [S3.bud]
    rw [W3.bM_same hsl hsl']
    simp only [bM, n10]
    omega

end ZesuExec.Fn.SortBlock.C9057
