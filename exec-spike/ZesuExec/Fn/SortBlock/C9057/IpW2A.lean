import ZesuExec.Fn.SortBlock.C9057.IpW2Lib

/-!
# `sort.block.block__anon_9057`: the rolling loop's head and `lastB`'s comparator into the drop (S33 wave 2, W2)

`B9057+0x55f8` (the loop head, `SIx (24·a3)`) and `B9057+0x5664` (`lt(lastB.last, items[indexA])`
returned, `SIx (s6 − s5)`) into `B9057+0x56b8`: `items[indexA]` copied to the frame's temporary
(`+12856`), `lastA`, `blockA`, `indexA` stored. With `lastB` empty and `blockB` empty the drop is
taken (`DropCond`'s second case); with `lt` false its first case. The two exits that test
`lastB.start ≥u lastB.end` with `lastB` nonempty, and the head's `lastB` empty with
`lastB.start <u lastB.end`, are infeasible (arithmetic).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe pnn pfl w_ult)
open ZesuExec.Fn.SortBlock.C9057.S2

set_option maxRecDepth 8000

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

namespace W2

theorem shlw {x k : Nat} (hk : k < 64) (hx : 2 ^ k * x < 2 ^ 64) :
    w x <<< ((BitVec.ofNat 64 k).toNat % 64) = w (2 ^ k * x) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : x ≤ 2 ^ k * x := Nat.le_mul_of_pos_left x (Nat.two_pow_pos k)
  simp only [BitVec.toNat_shiftLeft, w, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mul_comm, Nat.mod_eq_of_lt hx]

theorem winj {a b : Nat} (h : w a = w b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [w, BitVec.toNat_ofNat] at this; omega

/-- `lastB`'s registers: `lastB.start ≤ lastB.end ≤ blockA.start`, the difference `lbl`. -/
theorem ylb_nums {m : Machine} {x : Vars} (h54 : x 5 ≤ x 4) (h4 : x 4 ≤ ybs m x) :
    ylb0 m x ≤ ylb1 m x ∧ ylb1 m x ≤ ybs m x ∧ ylb1 m x - ylb0 m x = x 5 := by
  simp only [ylb0, ylb1]; split <;> omega

end W2

/-! ## Infeasible exits (arithmetic) -/

-- infeasible (arithmetic)
theorem B9057.leaf_55f8_0 : LeafGoal B9057.plan B9057.plan.cuts[332]! (B9057.plan.leaves addr% B9057 + 0x55f8)[0]! := by
  leaf_intro
  intro m mh hA hc
  have c1 := hc _ List.mem_cons_self
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [S2.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, beq_iff_eq] at c1 c3
  exfalso
  simp only [BitVec.ult, decide_eq_true_eq] at c3
  bv_omega

-- infeasible (arithmetic)
theorem B9057.leaf_5664_1 : LeafGoal B9057.plan B9057.plan.cuts[333]! (B9057.plan.leaves addr% B9057 + 0x5664)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Ch, G, hctx, hs, hC, hR, hB, h8e, -, h5, -⟩ := hP
  obtain ⟨hel, hl28, h6e, h78, -, hlabs, hbs6, h54, hala⟩ := s2roll_nums hpre hlv hip hctx hR hB h8e
  have h4 : x 4 ≤ ybs m x := by simp only [ybs, RPar.bs]; omega
  obtain ⟨l1, l2, l3⟩ := W2.ylb_nums h54 h4
  simp only [S2.regs, s2RollR, RegsAre, List.cons_append, List.nil_append] at hr
  obtain ⟨-, r20, -, -, -, -, -, -, -, r26, -⟩ := hr
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [S2.env, SBool.eval, Sym.eval_var] at c2
  rw [show (S2.envIx ixRet m mh).vars 20 = mh.reg (Fin.ofNat 32 20) from rfl,
    show (S2.envIx ixRet m mh).vars 26 = mh.reg (Fin.ofNat 32 26) from rfl, r20, r26,
    w_ult (by omega) (by omega)] at c2
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c2
  exfalso; omega

-- infeasible (arithmetic)
theorem B9057.leaf_5664_3 : LeafGoal B9057.plan B9057.plan.cuts[333]! (B9057.plan.leaves addr% B9057 + 0x5664)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Ch, G, hctx, hs, hC, hR, hB, h8e, -, h5, -⟩ := hP
  obtain ⟨hel, hl28, h6e, h78, -, hlabs, hbs6, h54, hala⟩ := s2roll_nums hpre hlv hip hctx hR hB h8e
  have h4 : x 4 ≤ ybs m x := by simp only [ybs, RPar.bs]; omega
  obtain ⟨l1, l2, l3⟩ := W2.ylb_nums h54 h4
  simp only [S2.regs, s2RollR, RegsAre, List.cons_append, List.nil_append] at hr
  obtain ⟨-, r20, -, -, -, -, -, -, -, r26, -⟩ := hr
  have c2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [S2.env, SBool.eval, Sym.eval_var] at c2
  rw [show (S2.envIx ixRet m mh).vars 20 = mh.reg (Fin.ofNat 32 20) from rfl,
    show (S2.envIx ixRet m mh).vars 26 = mh.reg (Fin.ofNat 32 26) from rfl, r20, r26,
    w_ult (by omega) (by omega)] at c2
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c2
  exfalso; omega

/-! ## `B9057+0x55f8` → `B9057+0x56b8`: `lastB` and `blockB` empty, the drop -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_55f8_1 : LeafGoal B9057.plan B9057.plan.cuts[332]! (B9057.plan.leaves addr% B9057 + 0x55f8)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Ch, G, hctx, hs, hC, hR, hB, h8e, hix⟩ := hP
  obtain ⟨hel, hl28, h6e, h78, -, hlabs, hbs6, h54, hala⟩ := s2roll_nums hpre hlv hip hctx hR hB h8e
  have h4 : x 4 ≤ ybs m x := by simp only [ybs, RPar.bs]; omega
  obtain ⟨l1, l2, l3⟩ := W2.ylb_nums h54 h4
  have b8 : x 8 ≤ ye m x := h8e
  obtain ⟨-, hamA, hmAe, hna, -⟩ := s2_pair hctx
  have hr' := hr
  simp only [S2.regs, RegsAre] at hr'
  obtain ⟨r1, r12, r13, r15, r20, r23, r24, r26, r27, -⟩ := hr'
  have v : ∀ i, (S2.envIx ixHead m mh).vars i = mh.reg (Fin.ofNat 32 i) := fun _ => rfl
  have s264 : (Sym.init 0 264 8).eval (S2.envIx ixHead m mh) = w (x 7) :=
    W2.slotRd hsl (by simp [S2.slots, s2Loop])
  have s272 : (Sym.init 0 272 8).eval (S2.envIx ixHead m mh) = w (x 8) :=
    W2.slotRd hsl (by simp [S2.slots, s2Loop])
  have c1 := hc _ List.mem_cons_self
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [S2.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, beq_iff_eq,
    v, r26, r20, s264, s272] at c1 c2
  have e78 : x 8 = x 7 := W2.winj c2 (by omega) (by omega)
  have e5 : x 5 = 0 := by
    rw [w_sub' l1 (by omega), l3] at c1
    have := W2.winj (b := 0) c1 (by omega) (by decide); omega
  have hS := lvSlS hsl (by simp [s2Base, ip3S, i1B]) hlv hl28
  refine ⟨by simp, by simp only [cs2, S2.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.env] at hm' he hso
  simp only [ExitOk] at he
  have hm2 : Match (W2.fE m mh [(mh.reg 27 + ixHead mh, 24)]) _ m' := hm'
  have hst := W2.ixRun hpre hcom hm' hso (by decide) (by decide) rfl rfl
  have hoff : ixHead mh = w (24 * x 9) := by
    simp only [ixHead]; rw [show (13 : Fin 32) = Fin.ofNat 32 13 from rfl, r13]
    simp only [w, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have hb1 : mh.reg 27 + ixHead mh = ip m (x 9) := by
    rw [show (27 : Fin 32) = Fin.ofNat 32 27 from rfl, r27, hoff]
  have g9 : m'.reg (Fin.ofNat 32 9) = w (x 5) := by
    rd hm' 9; simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v, r26, r20]
    rw [w_sub' l1 (by omega), l3]
  have g18 : m'.reg (Fin.ofNat 32 18) = w (8 * ybs m x) := by
    rd hm' 18; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, r1]
    exact W2.shlw (k := 3) (by decide) (by omega)
  have g19 : m'.reg (Fin.ofNat 32 19) = w (32 * ybs m x) := by
    rd hm' 19; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, r1]
    exact W2.shlw (k := 5) (by decide) (by omega)
  have g20 : m'.reg (Fin.ofNat 32 20) = w (ylb0 m x) := by rd hm' 20; rw [Sym.eval_var, v, r20]
  have g21 : m'.reg (Fin.ofNat 32 21) = ip m (x 9) := by
    rd hm' 21; simp only [Sym.eval_ptr, S2.envIx, entryEnv, Env.base, List.getD_cons_succ,
      List.getD_cons_zero]
    rw [← hb1]; exact BitVec.add_zero _
  have g22 : m'.reg (Fin.ofNat 32 22) = w (ylb0 m x) := by
    rd hm' 22; rw [Sym.eval_var, v, r26]; congr 1; omega
  have g23 : m'.reg (Fin.ofNat 32 23) = w (yK m x) := by rd hm' 23; rw [Sym.eval_var, v, r23]
  have g24 : m'.reg (Fin.ofNat 32 24) = w (x 6) := by rd hm' 24; rw [Sym.eval_var, v, r24]
  have g25 : m'.reg (Fin.ofNat 32 25) = w (ybs m x) := by rd hm' 25; rw [Sym.eval_var, v, r1]
  have g26 : m'.reg (Fin.ofNat 32 26) = w (ylb1 m x) := by rd hm' 26; rw [Sym.eval_var, v, r26]
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := by
    rd hm' 27
    simp only [Sym.eval_bin, Sym.eval_ptr, Sym.eval_var, Sym.eval_lit, BinOp.eval, S2.envIx, entryEnv,
      Env.base, List.getD_cons_succ, List.getD_cons_zero]
    rw [ix24_eval, show w (24 * (mh.reg (Fin.ofNat 32 13)).toNat) = ixHead mh from rfl,
      show (BitVec.ofInt 64 0 : Word) = 0 from rfl]
    have r27' : mh.reg 27 = ptr m := r27
    rw [← r27']; bv_omega
  have hK := hsl.left
  have hk := W2.slotsKeep hm2 (by decide) (by rfl) hsl
  have f296 : FrameU64 m' (frame cfg m) 296 (w (x 9)) :=
    W2.u64Val hm2 (by decide) (by rfl) (by decide) (by rw [Sym.eval_var]; exact r13)
  have f304 : FrameU64 m' (frame cfg m) 304 (w (yla m x + yll m x)) :=
    W2.u64Val hm2 (by decide) (by rfl) (by decide) (by rw [Sym.eval_var]; exact r15)
  have f320 : FrameU64 m' (frame cfg m) 320 (w (ybs m x)) :=
    W2.u64Val hm2 (by decide) (by rfl) (by decide) (by rw [Sym.eval_var]; exact r1)
  have f352 : FrameU64 m' (frame cfg m) 352 (w (x 6)) :=
    W2.u64Val hm2 (by decide) (by rfl) (by decide) (by rw [Sym.eval_var]; exact r24)
  have hsl' : SlotsAre m' (frame cfg m) (s2Base m x ++ S2.slots m x .f10) :=
    SlotsAre.append hk.left (SlotsAre.append (hk.right.left (L' := [(328, w (yla m x))]))
      ⟨f296, f304, f320, hk.right.right.1, f352, trivial⟩)
  have hS' := lvSlS hsl' (by simp [s2Base, ip3S, i1B]) hlv hl28
  have hT := W2.tmpOf hm2 (by decide) hb1 (by omega) hs (by rfl) (by rfl) (by rfl)
  have e184 := s2sN hsl (o := 184) (v := ye m x) (by simp [s2Base]) (by omega)
  have e184' := s2sN hsl' (o := 184) (v := ye m x) (by simp [s2Base]) (by omega)
  have e328 := s2sN hsl (o := 328) (v := yla m x) (by simp [S2.slots]) (by omega)
  have e328' := s2sN hsl' (o := 328) (v := yla m x) (by simp [S2.slots, s2Head]) (by omega)
  have e264 := s2sN hsl (o := 264) (v := x 7) (by simp [S2.slots, s2Loop]) (by omega)
  have e272 := s2sN hsl (o := 272) (v := x 8) (by simp [S2.slots, s2Loop]) (by omega)
  have e264' := s2sN hsl' (o := 264) (v := x 7) (by simp [S2.slots, s2Loop]) (by omega)
  have e272' := s2sN hsl' (o := 272) (v := x 8) (by simp [S2.slots, s2Loop]) (by omega)
  have q1 := s2rN r1 (by omega)
  have q20 := s2rN r20 (by omega)
  have q26 := s2rN r26 (by omega)
  have q9' := s2rN g9 (by omega)
  have q25' := s2rN g25 (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s2F_of (ph := .f10) (s2vars x) (s2vars_tail x) hpre he hst.1 hlv hip hsl'
      ⟨G1, Gp, Ch, G, hctx, hs.keep hst.2, W2.cacheKeep hpre hcom hm2 (by decide) (by rfl) hC, hR, hB,
        h8e, hix, .inr e78.symm, hT⟩ ?_
    simp only [S2.regs, s2RollR, RegsAre, List.cons_append, List.nil_append]
    exact ⟨g9, g20, g21, g22, g18, g19, g23, g24, g25, g26, g27, trivial⟩
  · simp only [cs2, S2.bud, bF2, bI0]
    rw [hS, hS', e184, e184', e328, e328', e264, e272, e264', e272', q1, q20, q26, q9', q25', l3]
    omega

end ZesuExec.Fn.SortBlock.C9057
