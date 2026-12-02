import ZesuExec.Fn.SortBlock.C9057.IpW1Lib

/-!
# `sort.block.block__anon_9057`: segment 2's leaves, the `minA` scan's start (S33 wave 2, W1)

`B9057+0x5710` (`B_split` known, `findA = blockA.start + K`, `minA = blockA.start`): more blocks
left → segment 3's scan `B9057+0x5b5c`; one block left → `B9057+0x572c` (the scan done).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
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
      ⟨g9, k18, k19, g20, k21, k22, k23, k24, k26, k27, trivial⟩ h8e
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
      ⟨g9, k18, k19, k21, k22, k23, k26, k27, trivial⟩ h8e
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

/-! ## `B9057+0x572c` → `B9057+0x578c`: the drop's slots stored, `blockSwap(blockA.start, minA, K)` starts
(alternative `d0` for `minA ≠ blockA.start`, `d2` for `minA = blockA.start`) -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_572c_0 : LeafGoal B9057.plan B9057.plan.cuts[338]! (B9057.plan.leaves addr% B9057 + 0x572c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s2F_A8 hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hC, hDP, hSp, hMin, rfl, rfl⟩ := hP
  obtain ⟨hR, hB, hix, hD⟩ := hDP
  have hl28 := lvLen hpre
  obtain ⟨-, -, hel, -⟩ := C10553.pair_bounds hlv hip.2.2
  have hel' : ye m x ≤ len m := hel
  obtain ⟨hnK, hK2⟩ := s2n_le_K hlv hip
  have hKe := s2K_le hlv hip
  have h04 := s2_not_first hctx hR hB hD
  have e1 : ylb1 m x = ybs m x := if_neg h04
  have hsp1 : x 10 ≤ ybs m x := hSp.2.1
  have hsp0 : ybs m x - x 5 ≤ x 10 := hSp.1
  obtain ⟨i0, hi0, hmn, hle⟩ := hMin
  have hmn' : x 11 = ybs m x + i0 * yK m x := hmn
  obtain ⟨-, hixn, h54, hlbK, -, h6e, hbs⟩ := hR.1
  have h6e' : x 6 ≤ ye m x := h6e
  have hbs' : ybs m x + (yn m x - x 9) * yK m x = x 6 := hbs
  have hbsd : ybs m x = yla m x + yll m x + x 4 := rfl
  have hmnl : x 11 + yK m x ≤ x 6 := by
    have : i0 + 1 ≤ yn m x - x 9 := hi0
    have := Nat.mul_le_mul_right (yK m x) this; rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hr' := hr
  simp only [S2.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r21, r22, r23, r26, r27, -⟩ := hr'
  rw [e1] at r26
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hS := lvSlS hsl (by simp [s2Base, ip3S, i1B]) hlv hl28
  have s240 := lvSlot hsl (off := 240) (v := ptr m + w 11) (by simp [s2Base, ip3S, i1B, Lv.slots, lvBase])
  refine ⟨by simp, by simp only [S2.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.env] at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have w24bs : w (32 * ybs m x) - w (8 * ybs m x) = w (24 * ybs m x) := by
    rw [w_sub' (by omega) (by omega)]; congr 1; omega
  have hipbs : ptr m + w (24 * ybs m x) = ip m (ybs m x) := rfl
  have f344 : FrameU64 m' (frame cfg m) 344 (w (x 10)) := by
    refine lvU64Val hm' (by simp) (by rfl) (by decide) ?_
    rw [Sym.eval_var, v 22 (by decide), r22]
  have f288 : FrameU64 m' (frame cfg m) 288 (w (ylb1 m x)) := by
    refine lvU64Val hm' (by simp) (by rfl) (by decide) ?_
    rw [Sym.eval_var, v 26 (by decide), r26, e1]
  have f376 : FrameU64 m' (frame cfg m) 376 (w (ybs m x - x 10)) := by
    refine lvU64Val hm' (by simp) (by rfl) (by decide) ?_
    simp only [Sym.eval_bin, BinOp.eval, Sym.eval_var, v 26 (by decide), v 22 (by decide), r26, r22]
    exact w_sub' (by omega) (by omega)
  have f384 : FrameU64 m' (frame cfg m) 384 (ip m (ybs m x)) := by
    refine lvU64Val hm' (by simp) (by rfl) (by decide) ?_
    simp only [Sym.eval_bin, BinOp.eval, Sym.eval_var, v 27 (by decide), v 19 (by decide), v 18 (by decide),
      r27, r19, r18, w24bs, hipbs]
  have hR0 := hsl.right
  have hsl' : SlotsAre m' (frame cfg m) (s2Base m x ++ S2.slots m x .d0) :=
    SlotsAre.append (lvSlotsKeep hm' (by simp) (by rfl) hsl.left)
      (SlotsAre.append (lvSlotsKeep hm' (by simp) (by rfl) hR0.left)
        ⟨f288, lvU64Keep hm' (by simp) (by rfl) hR0.right.1, f344, f376, f384, trivial⟩)
  have g1 : m'.reg (Fin.ofNat 32 1) = ip m (ybs m x) := by
    rd hm' 1
    simp only [Sym.eval_bin, BinOp.eval, Sym.eval_var, v 27 (by decide), v 19 (by decide), v 18 (by decide),
      r27, r19, r18, w24bs, hipbs]
  have g10 : m'.reg (Fin.ofNat 32 10) = w (setMS x (x 11) 0 12) := by rd hm' 10; rfl
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (x 11 + setMS x (x 11) 0 12) + w 11 := by
    rd hm' 11
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 9 (by decide), r9, ix24_eval, s240]
    rw [C10553.w_toNat (show x 11 < 2 ^ 64 by omega)]
    show ptr m + w 11 + w (24 * x 11) = ptr m + w (24 * (x 11 + 0)) + w 11
    rw [Nat.add_zero, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (w 11)]
  have g12 : m'.reg (Fin.ofNat 32 12) = w (yK m x - setMS x (x 11) 0 12) := by
    rd hm' 12; rw [Sym.eval_var, v 23 (by decide), r23]; rfl
  have g21 : m'.reg (Fin.ofNat 32 21) = ip m (x 9) := by rd hm' 21; rw [Sym.eval_var, v 21 (by decide), r21]
  have hS' := lvSlS hsl' (by simp [s2Base, ip3S, i1B]) hlv hl28
  have k264 : sN2 264 m m' = sN2 264 m mh := by
    unfold sN2; rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (v := w (x 7)) (by simp [S2.slots, s2Loop])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (v := w (x 7)) (by simp [S2.slots, s2Loop]))]
  have k272 : sN2 272 m m' = sN2 272 m mh := by
    unfold sN2; rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (v := w (x 8)) (by simp [S2.slots, s2Loop])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (v := w (x 8)) (by simp [S2.slots, s2Loop]))]
  have hbud : S2.bud m m' .d0 + 100 ≤ S2.bud m mh .f84 := by
    simp only [S2.bud, bF2, bI0, bD2, bE2, psi2]
    rw [hS, hS', k264, k272, s2sN hsl (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl' (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl (o := 328) (v := yla m x) (by simp [S2.slots, s2Head]) (by omega),
      s2sN hsl' (o := 328) (v := yla m x) (by simp [S2.slots, s2Head]) (by omega),
      s2sN hsl (o := 336) (v := ybs m x + yK m x) (by simp [S2.slots]) (by omega),
      s2sN hsl' (o := 336) (v := ybs m x + yK m x) (by simp [S2.slots]) (by omega),
      s2sN hsl' (o := 312) (v := yK m x) (by simp [s2Base, ip3S]) (by omega),
      s2sN hsl' (o := 344) (v := x 10) (by simp [S2.slots]) (by omega),
      s2rN r22 (by omega), s2rN r23 (by omega), s2rN g12 (by simp only [setMS]; omega)]
    simp only [setMS, if_false, Nat.reduceEqDiff, Nat.sub_zero]
    cases (sN2 264 m mh != sN2 272 m mh) <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega
  by_cases hb : x 11 = ybs m x
  · refine ExitGoal.at_cut (by rfl)
      ⟨S2.cs2d2, (Plan.getElem!_mem _ (i := 393) (by decide) : S2.cs2d2 ∈ _), ?_, ?_, ?_⟩
    · exact he
    · exact s2F_of (ph := .d2) (s2vars (setMS x (x 11) 0)) (s2vars_tail _) hpre he hst.1 hlv hip hsl'
        ⟨G1, Gp, Ch, G, Ch, G, hctx, hs.keep hst.2, cacheKeep9 hm' (by simp) (by rfl) hC,
          ⟨hR, hB, hix, hD⟩, hSp, ⟨i0, hi0, hmn, hle⟩,
          by show G = bswapG G (ybs m x) (x 11) 0; rw [bswapG_zero],
          show 0 < yK m x by omega, rfl, rfl, hb⟩
        ⟨g1, g10, g11, g12, g21, trivial⟩ h8
    · show S2.bud m m' .d2 ≤ S2.bud m mh .f84 - (24 - 0)
      have : S2.bud m m' .d2 = S2.bud m m' .d0 := rfl
      omega
  · refine ExitGoal.at_cut (by rfl)
      ⟨S2.cs2 .d0, (Plan.getElem!_mem _ (i := 339) (by decide) : S2.cs2 .d0 ∈ _), ?_, ?_, ?_⟩
    · exact he
    · exact s2F_of (ph := .d0) (s2vars (setMS x (x 11) 0)) (s2vars_tail _) hpre he hst.1 hlv hip hsl'
        ⟨G1, Gp, Ch, G, Ch, G, hctx, hs.keep hst.2, cacheKeep9 hm' (by simp) (by rfl) hC,
          ⟨hR, hB, hix, hD⟩, hSp, ⟨i0, hi0, hmn, hle⟩,
          by show G = bswapG G (ybs m x) (x 11) 0; rw [bswapG_zero],
          show 0 < yK m x by omega, rfl, rfl, hb⟩
        ⟨g1, g10, g11, g12, g21, trivial⟩ h8
    · show S2.bud m m' .d0 ≤ S2.bud m mh .f84 - (24 - 0)
      omega

end ZesuExec.Fn.SortBlock.C9057
