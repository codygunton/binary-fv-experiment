import ZesuExec.Fn.SortBlock.C9057.IpW1Lib
import ZesuExec.Image.Names

/-!
# `sort.block.block__anon_9057`: segment 2's leaves, the `minA` scan's start (S33 wave 2, W1)

`B9057+0x5710` (`B_split` known, `findA = blockA.start + K`, `minA = blockA.start`): more blocks
left → segment 3's scan `B9057+0x5b5c`; one block left → `B9057+0x572c` (the scan done).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe pnn pfl)
open ZesuExec.Fn.SortBlock.C9057.S2
open W1

set_option maxRecDepth 8000

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5710_0 : LeafGoal B9057.plan B9057.plan.cuts[337]! (B9057.plan.leaves addr% B9057 + 0x5710)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Ch, G, hctx, hs, hC, hR, hB, h8e, hix, hD, hSp⟩ := hP
  obtain ⟨hel, hl28, h6e, h78, h8e', hlabs, hbs6, h54, hala⟩ := s2roll_nums hpre hlv hip hctx hR hB h8e
  obtain ⟨hnK, hK2⟩ := s2n_le_K hlv hip
  have hKe := s2K_le hlv hip
  obtain ⟨-, hixn, -, hlbK, -, -, hbs⟩ := hR.1
  have hbs' : ybs m x + (yn m x - x 9) * yK m x = x 6 := hbs
  have hbsd : ybs m x = yla m x + yll m x + x 4 := rfl
  have h04 := s2_not_first hctx hR hB hD
  have e1 : ylb1 m x = ybs m x := if_neg h04
  have hsp1 : x 10 ≤ ybs m x := hSp.2.1
  have hsp0 : ybs m x - x 5 ≤ x 10 := hSp.1
  have hr' := hr
  simp only [S2.regs, s2RollR, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r21, r22, r18, r19, r23, r24, r25, r26, r27, -⟩ := hr'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [S2.env, SBool.eval, Sym.eval_bin, BinOp.eval, Sym.eval_var, v 25 (by decide), v 23 (by decide),
    v 24 (by decide), r25, r23, r24, C10553.w_add] at c1
  rw [C10553.w_ult (by omega) (by omega)] at c1
  have hlt : ybs m x + yK m x < x 6 := of_decide_eq_true c1
  have hn2 : 1 < yn m x - x 9 := by
    rcases Nat.lt_or_ge 1 (yn m x - x 9) with h | h
    · exact h
    · have := Nat.mul_le_mul_right (yK m x) h; omega
  have hq : (x 6 - (ybs m x + yK m x)) / yK m x ≤ yn m x := by
    apply Nat.div_le_of_le_mul
    have := Nat.mul_le_mul_right (yK m x) (Nat.sub_le (yn m x) (x 9))
    rw [Nat.mul_comm (yK m x)]; omega
  have hS := lvSlS hsl (by simp [s2Base, ip3S, i1B]) hlv hl28
  refine ⟨by simp, by simp only [S2.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.env] at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (s2Base m x ++ S2.slots m x .f68) := lvSlotsKeep hm' (by simp) (by rfl) hsl
  have f336 : FrameU64 m' (frame cfg m) 336 (w (ybs m x + yK m x)) := by
    refine lvU64Val hm' (by simp) (by rfl) (by decide) ?_
    simp only [Sym.eval_bin, BinOp.eval, Sym.eval_var, v 25 (by decide), v 23 (by decide), r25, r23, C10553.w_add]
  have g9 : m'.reg (Fin.ofNat 32 9) = w (ybs m x) := by rd hm' 9; rw [Sym.eval_var, v 25 (by decide), r25]
  have g20 : m'.reg (Fin.ofNat 32 20) = w (ybs m x + 1 * yK m x) := by
    rd hm' 20
    simp only [Sym.eval_bin, BinOp.eval, Sym.eval_var, v 25 (by decide), v 23 (by decide), r25, r23,
      C10553.w_add, Nat.one_mul]
  obtain ⟨k21, k22, k18, k19, k23, k24, k26, k27, -⟩ := ip_regs_keep hm'
    (l := [(21, ip m (x 9)), (22, w (x 10)), (18, w (8 * ybs m x)), (19, w (32 * ybs m x)),
      (23, w (yK m x)), (24, w (x 6)), (26, w (ylb1 m x)), (27, ptr m)]) (by rfl)
    ⟨r21, r22, r18, r19, r23, r24, r26, r27, trivial⟩
  rw [e1] at k26
  have hB0 := hsl'.left
  have hsl3 : SlotsAre m' (frame cfg m) (S3.S3.slots m (setMS x (ybs m x) 1) .sc) := by
    refine SlotsAre.append (SlotsAre.append hB0.left ⟨hB0.right.2.1, trivial⟩) ?_
    exact ⟨SlotsAre.get hsl' (off := 184) (v := w (ye m x)) (by simp [s2Base]),
      SlotsAre.get hsl' (off := 8) (v := w (ye m x - yK m x)) (by simp [S2.slots, s2Loop]),
      SlotsAre.get hsl' (off := 264) (v := w (x 7)) (by simp [S2.slots, s2Loop]),
      SlotsAre.get hsl' (off := 272) (v := w (x 8)) (by simp [S2.slots, s2Loop]),
      SlotsAre.get hsl' (off := 24) (v := ip m (x 7)) (by simp [S2.slots, s2Loop]),
      SlotsAre.get hsl' (off := 352) (v := w (x 6)) (by simp [S2.slots, s2Head]),
      SlotsAre.get hsl' (off := 296) (v := w (x 9)) (by simp [S2.slots, s2Head]),
      SlotsAre.get hsl' (off := 328) (v := w (yla m x)) (by simp [S2.slots, s2Head]),
      SlotsAre.get hsl' (off := 304) (v := w (yla m x + yll m x)) (by simp [S2.slots, s2Head]),
      SlotsAre.get hsl' (off := 320) (v := w (ybs m x)) (by simp [S2.slots, s2Head]),
      f336, trivial⟩
  have hMin : MinTag cfg.E cfg.key (s2P m x) G (ybs m x) 1 (ybs m x) :=
    ⟨0, by omega, by simp, fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using MergeInPlace.leBy_refl _⟩
  have hS3 := lvSlS hsl' (by simp [s2Base, ip3S, i1B]) hlv hl28
  exit_intro
  all_goals dsimp only
  · exact he
  · exact S3.s3F_of (ph := .sc) (s2vars (setMS x (ybs m x) 1)) (s2vars_tail _) hpre he hst.1 hlv hip hsl3
      ⟨G1, Gp, Ch, G, hctx, hs.keep hst.2, cacheKeep9 hm' (by simp) (by rfl) hC, hR, hB,
        hix, hD, hSp, Nat.le_refl 1, hn2, hMin⟩
      ⟨g9, k18, k19, g20, k21, k22, k23, k24, k26, k27, trivial⟩
  · simp only [S2.bud, S3.S3.bud, bF2, S3.bF9, bI0, bD2, psi2, S3.pS9, S3.psi9, s3sN_eq, s3rN_eq]
    rw [hS, hS3, s2sN hsl (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl' (o := 208) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl (o := 328) (v := yla m x) (by simp [S2.slots, s2Head]) (by omega),
      s2sN hsl' (o := 328) (v := yla m x) (by simp [S2.slots, s2Head]) (by omega),
      s2sN hsl (o := 264) (v := x 7) (by simp [S2.slots, s2Loop]) (by omega),
      s2sN hsl' (o := 264) (v := x 7) (by simp [S2.slots, s2Loop]) (by omega),
      s2sN hsl (o := 272) (v := x 8) (by simp [S2.slots, s2Loop]) (by omega),
      s2sN hsl' (o := 272) (v := x 8) (by simp [S2.slots, s2Loop]) (by omega),
      s2sN (L := [(336, w (ybs m x + yK m x))]) (o := 336) (v := ybs m x + yK m x) ⟨f336, trivial⟩ (by simp)
        (by omega),
      s2rN r25 (by omega), s2rN r22 (by omega), s2rN k22 (by omega), s2rN r23 (by omega),
      s2rN k23 (by omega), s2rN r24 (by omega), s2rN k24 (by omega), s2rN g20 (by omega),
      s2rN k26 (by omega)]
    cases (x 7 != x 8) <;> simp only [Bool.false_eq_true, if_false, if_true, Nat.one_mul] <;> omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5710_1 : LeafGoal B9057.plan B9057.plan.cuts[337]! (B9057.plan.leaves addr% B9057 + 0x5710)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Ch, G, hctx, hs, hC, hR, hB, h8e, hix, hD, hSp⟩ := hP
  obtain ⟨hel, hl28, h6e, h78, h8e', hlabs, hbs6, h54, hala⟩ := s2roll_nums hpre hlv hip hctx hR hB h8e
  obtain ⟨hnK, hK2⟩ := s2n_le_K hlv hip
  have hKe := s2K_le hlv hip
  obtain ⟨-, hixn, -, hlbK, -, -, hbs⟩ := hR.1
  have hbs' : ybs m x + (yn m x - x 9) * yK m x = x 6 := hbs
  have hbsd : ybs m x = yla m x + yll m x + x 4 := rfl
  have hsp1 : x 10 ≤ ybs m x := hSp.2.1
  have hsp0 : ybs m x - x 5 ≤ x 10 := hSp.1
  have hr' := hr
  simp only [S2.regs, s2RollR, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r21, r22, r18, r19, r23, r24, r25, r26, r27, -⟩ := hr'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [S2.env, SBool.eval, Sym.eval_bin, BinOp.eval, Sym.eval_var, v 25 (by decide), v 23 (by decide),
    v 24 (by decide), r25, r23, r24, C10553.w_add] at c1
  rw [C10553.w_ult (by omega) (by omega)] at c1
  have hge : x 6 ≤ ybs m x + yK m x := by simp at c1; omega
  have hn1 : yn m x - x 9 = 1 := by
    rcases Nat.lt_or_ge 1 (yn m x - x 9) with h | h
    · have := Nat.mul_le_mul_right (yK m x) (show 2 ≤ yn m x - x 9 by omega); omega
    · omega
  have hS := lvSlS hsl (by simp [s2Base, ip3S, i1B]) hlv hl28
  refine ⟨by simp, by simp only [S2.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.env] at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have f336 : FrameU64 m' (frame cfg m) 336 (w (ybs m x + yK m x)) := by
    refine lvU64Val hm' (by simp) (by rfl) (by decide) ?_
    simp only [Sym.eval_bin, BinOp.eval, Sym.eval_var, v 25 (by decide), v 23 (by decide), r25, r23, C10553.w_add]
  have hsl' : SlotsAre m' (frame cfg m) (s2Base m x ++ S2.slots m x .f84) :=
    SlotsAre.append (lvSlotsKeep hm' (by simp) (by rfl) hsl.left)
      (SlotsAre.append (lvSlotsKeep hm' (by simp) (by rfl) hsl.right) ⟨f336, trivial⟩)
  have g9 : m'.reg (Fin.ofNat 32 9) = w (ybs m x) := by rd hm' 9; rw [Sym.eval_var, v 25 (by decide), r25]
  obtain ⟨k21, k22, k18, k19, k23, k26, k27, -⟩ := ip_regs_keep hm'
    (l := [(21, ip m (x 9)), (22, w (x 10)), (18, w (8 * ybs m x)), (19, w (32 * ybs m x)),
      (23, w (yK m x)), (26, w (ylb1 m x)), (27, ptr m)]) (by rfl)
    ⟨r21, r22, r18, r19, r23, r26, r27, trivial⟩
  have hMin : MinTag cfg.E cfg.key (s2P m x) G (ybs m x) ((s2P m x).n - x 9) (ybs m x) :=
    ⟨0, by show 0 < yn m x - x 9; omega, by simp, fun i hi => by
      obtain rfl : i = 0 := by have : i < yn m x - x 9 := hi; omega
      simpa using MergeInPlace.leBy_refl _⟩
  have hS' := lvSlS hsl' (by simp [s2Base, ip3S, i1B]) hlv hl28
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s2F_of (ph := .f84) (s2vars (setMS x (ybs m x) 0)) (s2vars_tail _) hpre he hst.1 hlv hip hsl'
      ⟨G1, Gp, Ch, G, Ch, G, hctx, hs.keep hst.2, cacheKeep9 hm' (by simp) (by rfl) hC, ⟨hR, hB, hix, hD⟩,
        hSp, hMin, rfl, rfl⟩
      ⟨g9, k18, k19, k21, k22, k23, k26, k27, trivial⟩
  · simp only [S2.bud, bF2, bI0, bD2, psi2]
    rw [hS, hS', s2sN hsl (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl' (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl (o := 328) (v := yla m x) (by simp [S2.slots, s2Head]) (by omega),
      s2sN hsl' (o := 328) (v := yla m x) (by simp [S2.slots, s2Head]) (by omega),
      s2sN hsl (o := 264) (v := x 7) (by simp [S2.slots, s2Loop]) (by omega),
      s2sN hsl' (o := 264) (v := x 7) (by simp [S2.slots, s2Loop]) (by omega),
      s2sN hsl (o := 272) (v := x 8) (by simp [S2.slots, s2Loop]) (by omega),
      s2sN hsl' (o := 272) (v := x 8) (by simp [S2.slots, s2Loop]) (by omega),
      s2sN hsl' (o := 336) (v := ybs m x + yK m x) (by simp [S2.slots]) (by omega),
      s2rN r25 (by omega), s2rN r22 (by omega), s2rN k22 (by omega), s2rN r23 (by omega),
      s2rN k23 (by omega), s2rN r24 (by omega)]
    cases (x 7 != x 8) <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega

end ZesuExec.Fn.SortBlock.C9057
