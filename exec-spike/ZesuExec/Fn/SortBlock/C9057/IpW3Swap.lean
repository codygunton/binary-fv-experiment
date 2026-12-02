import ZesuExec.Fn.SortBlock.C9057.IpW3Merge
import ZesuExec.Fn.SortBlock.IpRollLem

/-!
# `sort.block.block__anon_9057`: the drop's `blockSwap` loops (S33 wave 2, W3)

`B9057+0x5c7c` (`md`, the merge done, `block_size > 512`) → the `blockSwap(bs, buffer2.start, K)`
loop `B9057+0x621c` (`b2`) with no element swapped.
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
theorem B9057.leaf_5c7c_2 : LeafGoal B9057.plan B9057.plan.cuts[347]! (B9057.plan.leaves addr% B9057 + 0x5c7c)[2]! := by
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
  have s80 : (Sym.init 0 80 8).eval (envF cfg m mh) = ip m (xb2s m x) + w 11 :=
    lvSlot hsl (by simp [S3.slots, pS, ip3S])
  have s312 : (Sym.init 0 312 8).eval (envF cfg m mh) = w (xK m x) :=
    lvSlot hsl (by simp [S3.slots, pS, ip3S])
  have hKd : xK m x = lS m (x 1) (x 0) / iB m (x 1) (x 0) (x 3) + 1 := rfl
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [S3.env, SBool.eval, Sym.eval_lit, s200] at c2
  rw [C10553.w_ult (by omega) (by omega)] at c2
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at c2
  have hK512 : 512 < xK m x := by omega
  have n376 : sN 376 m mh = xbs m x - x 10 := by
    rw [sN_val hsl (v := w (xbs m x - x 10)) (by simp [S3.slots, dS])]
    exact C10553.w_toNat (by omega)
  have n312 : sN 312 m mh = xK m x := by
    rw [sN_val hsl (v := w (xK m x)) (by simp [S3.slots, pS, ip3S])]
    exact C10553.w_toNat (by omega)
  refine ⟨by simp, by dsimp only; simp only [S3.bud, bM, bF9, bI0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  change Match (envF cfg m mh) _ m' at hm'
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have g10 : m'.reg (Fin.ofNat 32 10) = w 0 := by
    rw [Rotate.reg_at hm' 10]; rfl
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (xb2s m x + 0) + w 11 := by
    rw [Rotate.reg_at hm' 11]; show (Sym.init 0 80 8).eval _ = _
    rw [s80]; rfl
  have g12 : m'.reg (Fin.ofNat 32 12) = w (xK m x - 0) := by
    rw [Rotate.reg_at hm' 12]; show (Sym.init 0 312 8).eval _ = _
    rw [s312]; rfl
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s3F_of (ph := .b2) (vset (v16 x) 12 0) (vset_tail x) hpre he hcom' hlv hip hsl' ?_ ?_ h8
    · exact ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs.keep fun _ _ _ _ => hall _, hcc.keep fun _ _ _ _ => hall _,
        hdp, hspl, hmt, G, hMg, (bswapG_zero G _ _).symm, hK512, hK⟩
    · exact ⟨(Rotate.reg_at hm' 1).trans r1, g10, g11, g12, trivial⟩
  · simp only [S3.bud, bM, bF9, pD, sN_keep hall, bI0_keep hall, rN, g10, n376, n312]
    simp only [w, BitVec.toNat_ofNat]
    omega

namespace W3

/-- `a + (−1)` for `a ≥ 1`. -/
theorem w_dec {n : Nat} (h : 1 ≤ n) (hn : n < 2 ^ 64) :
    w n + BitVec.ofNat 64 18446744073709551615 = w (n - 1) := by
  obtain ⟨b', rfl⟩ : ∃ b', n = b' + 1 := ⟨n - 1, by omega⟩
  rw [← C10553.w_add, BitVec.add_assoc, show w 1 + BitVec.ofNat 64 18446744073709551615 = 0 by decide]
  simp

/-- The drop's slots out of `mergeInternal`'s. -/
theorem slots_dS {m mh : Machine} {x : Vars} (h : SlotsAre mh (frame cfg m) (pS m x ++ iS2 m x)) :
    SlotsAre mh (frame cfg m) (pS m x ++ dS m x) :=
  slotsSub h fun p hp => by
    simp only [iS2, List.mem_append] at hp ⊢
    rcases hp with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

end W3

/-! ## `blockSwap` of `buffer2`'s rest at `mergeInternal`'s end (`B9057+0x6a0c`, `SSw 12 11 11 11`) -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_6a0c_0 : LeafGoal B9057.plan B9057.plan.cuts[354]! (B9057.plan.leaves addr% B9057 + 0x6a0c)[0]! := by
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
  rw [rows_len] at hbY
  have hE : S3.env m mh .bs2 = envSw 12 11 11 11 m mh := rfl
  have hc0 := hc _ List.mem_cons_self
  simp only [hE, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, swVars, r10,
    W3.w_dec (show 1 ≤ xll m x - x 12 - x 14 by omega) (by omega)] at hc0
  have hc0' : xll m x - x 12 - x 14 - 1 ≠ 0 := fun h => by
    rw [h] at hc0; exact absurd hc0 (by decide)
  refine ⟨by simp, by dsimp only; simp only [S3.bud, bM, bF9, bI0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := xla m x + x 12 + x 13 + x 14) (y := xb2s m x + x 12 + x 14) (by rw [r12]; exact pSubC _ _)
    (by rw [r11]; exact pSubC _ _) (by omega) (by simp only [xb2s] at *; omega)
    (by simp only [xb2s] at *; omega) hs
  have hG' : swG G (xla m x + x 12 + x 13 + x 14) (xb2s m x + x 12 + x 14) =
      bswapG Gm (xla m x + x 12 + x 13) (xb2s m x + x 12) (x 14 + 1) := by
    rw [hG]; exact bswapG_succ Gm hi (.inr (.inl (by simp only [xb2s] at *; omega)))
  rw [hG'] at hs'
  have hsl' := slots_frame hfk rfl hsl
  have g10 : m'.reg (Fin.ofNat 32 10) = w (xll m x - x 12 - (x 14 + 1)) := by
    rw [Rotate.reg_at hm' 10]
    show (Sym.bin .add (.var 10) (.lit 18446744073709551615)).eval (envSw 12 11 11 11 m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, swVars, r10,
      W3.w_dec (show 1 ≤ xll m x - x 12 - x 14 by omega) (by omega)]
    exact congrArg w (by omega)
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (xb2s m x + x 12 + (x 14 + 1)) + w 11 := by
    rw [Rotate.reg_at hm' 11]; show (Sym.ptr 1 35).eval (envSw 12 11 11 11 m mh) = _
    rw [Sym.eval_ptr, swBase1, r11, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (xla m x + x 12 + x 13 + (x 14 + 1)) + w 11 := by
    rw [Rotate.reg_at hm' 12]; show (Sym.ptr 0 35).eval (envSw 12 11 11 11 m mh) = _
    rw [Sym.eval_ptr, swBase0, r12, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s3F_of (ph := .bs2) (vset (v16 x) 14 (x 14 + 1)) (vset_tail x) hpre he hcom' hlv hip hsl' ?_ ?_ h8
    · refine ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', hcc.keep fun e he' o ho => ?_, hdp, hspl, hmt, h512, Gm, hMA, hMI,
        by rw [rows_len]; exact hbY, (show x 14 + 1 < xll m x - x 12 by omega), rfl⟩
      rw [cbase, add_w_add]; exact hfk _ (by simp only [cfg_fs, cfgE] at *; omega)
    · exact ⟨(Rotate.reg_at hm' 1).trans r1, g10, g11, g12, trivial⟩
  · have n10 : rN 10 mh = xll m x - x 12 - x 14 := by
      simp only [rN, r10, w, BitVec.toNat_ofNat]; omega
    have n10' : rN 10 m' = xll m x - x 12 - (x 14 + 1) := by
      simp only [rN, g10, w, BitVec.toNat_ofNat]; omega
    simp only [S3.bud]
    rw [W3.bM_same hsl hsl']
    simp only [bM, n10, n10']
    omega

end ZesuExec.Fn.SortBlock.C9057
