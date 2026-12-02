import ZesuExec.Fn.SortBlock.C9057.IpW1Lib

/-!
# `sort.block.block__anon_9057`: segment 2's leaves, `binaryFirst` over `lastB` (S33 wave 2, W1)
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe pnn pfl)
open ZesuExec.Fn.SortBlock.C9057.S2

set_option maxRecDepth 8000
/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

namespace W1

/-- `x` with the search's `cur` (`x 10`) and `size` (`x 11`) set. -/
def setCS (x : Vars) (c s : Nat) : Vars := fun j => if j = 10 then c else if j = 11 then s else x j

end W1

open W1

/-! ## `B9057+0x56b8` → `B9057+0x56c0`: `lastB` nonempty, `binaryFirst` starts -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_56b8_1 : LeafGoal B9057.plan B9057.plan.cuts[334]! (B9057.plan.leaves addr% B9057 + 0x56b8)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Ch, G, hctx, hs, hC, hR, hB, h8e, hix, hD, hT⟩ := hP
  obtain ⟨hel, hl28, h6e, h78, h8e', hlabs, hbs6, h54, hala⟩ := s2roll_nums hpre hlv hip hctx hR hB h8e
  have b4 : x 4 ≤ ybs m x := by simp only [ybs, RPar.bs]; omega
  have hr' := hr
  simp only [S2.regs, s2RollR, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r9, r20, r21, r22, r18, r19, r23, r24, r25, r26, r27, -⟩ := hr'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hl0 : ylb0 m x ≤ ybs m x := by unfold ylb0; split <;> omega
  have hl1 : ylb1 m x ≤ ybs m x := by unfold ylb1; split <;> omega
  have c1 := hc _ List.mem_cons_self
  simp only [S2.env, SBool.eval, Sym.eval_var, v 20 (by decide), v 26 (by decide), r20, r26] at c1
  rw [C10553.w_ult (by omega) (by omega)] at c1
  have hlt : ylb0 m x < ylb1 m x := of_decide_eq_true c1
  have h04 : ¬ (x 9 = 0 ∧ x 4 = 0) := fun h => by
    simp only [ylb0, ylb1, if_pos h] at hlt; exact absurd hlt (by omega)
  have e0 : ylb0 m x = ybs m x - x 5 := if_neg h04
  have e1 : ylb1 m x = ybs m x := if_neg h04
  have hS := lvSlS hsl (by simp [s2Base, ip3S, i1B]) hlv hl28
  refine ⟨by simp, by simp only [S2.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.env] at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have g9 : m'.reg (Fin.ofNat 32 9) = w (x 5) := by rd hm' 9; rw [Sym.eval_var, v 9 (by decide), r9]
  have g21 : m'.reg (Fin.ofNat 32 21) = ip m (x 9) := by rd hm' 21; rw [Sym.eval_var, v 21 (by decide), r21]
  have g22 : m'.reg (Fin.ofNat 32 22) = w (ybs m x - x 5) := by
    rd hm' 22; rw [Sym.eval_var, v 20 (by decide), r20, e0]
  have g18 : m'.reg (Fin.ofNat 32 18) = w (8 * ybs m x) := by rd hm' 18; rw [Sym.eval_var, v 18 (by decide), r18]
  have g19 : m'.reg (Fin.ofNat 32 19) = w (32 * ybs m x) := by rd hm' 19; rw [Sym.eval_var, v 19 (by decide), r19]
  have g23 : m'.reg (Fin.ofNat 32 23) = w (yK m x) := by rd hm' 23; rw [Sym.eval_var, v 23 (by decide), r23]
  have g24 : m'.reg (Fin.ofNat 32 24) = w (x 6) := by rd hm' 24; rw [Sym.eval_var, v 24 (by decide), r24]
  have g25 : m'.reg (Fin.ofNat 32 25) = w (ybs m x) := by rd hm' 25; rw [Sym.eval_var, v 25 (by decide), r25]
  have g26 : m'.reg (Fin.ofNat 32 26) = w (ylb1 m x) := by rd hm' 26; rw [Sym.eval_var, v 26 (by decide), r26]
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := by rd hm' 27; rw [Sym.eval_var, v 27 (by decide), r27]
  have hsl' : SlotsAre m' (frame cfg m) (s2Base m x ++ S2.slots m x .f18) := lvSlotsKeep hm' (by simp) (by rfl) hsl
  have hS' := lvSlS hsl' (by simp [s2Base, ip3S, i1B]) hlv hl28
  have hT' : Tmp2 m m' G (x 9) := hT.keep fun _ _ _ _ => hall _
  have k184 := s2sN hsl (o := 184) (v := ye m x) (by simp [s2Base]) (by omega)
  have k184' := s2sN hsl' (o := 184) (v := ye m x) (by simp [s2Base]) (by omega)
  have k328 := s2sN hsl (o := 328) (v := yla m x) (by simp [S2.slots, s2Head]) (by omega)
  have k328' := s2sN hsl' (o := 328) (v := yla m x) (by simp [S2.slots, s2Head]) (by omega)
  have k264 := s2sN hsl (o := 264) (v := x 7) (by simp [S2.slots, s2Loop]) (by omega)
  have k264' := s2sN hsl' (o := 264) (v := x 7) (by simp [S2.slots, s2Loop]) (by omega)
  have k272 := s2sN hsl (o := 272) (v := x 8) (by simp [S2.slots, s2Loop]) (by omega)
  have k272' := s2sN hsl' (o := 272) (v := x 8) (by simp [S2.slots, s2Loop]) (by omega)
  have q25 := s2rN r25 (by omega)
  have q25' := s2rN g25 (by omega)
  have q9 := s2rN r9 (by omega)
  have q9' := s2rN g9 (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s2F_of (ph := .f18) (s2vars (setCS x (ybs m x - x 5) (x 5))) (s2vars_tail _) hpre he hst.1 hlv hip
      hsl' ⟨G1, Gp, Ch, G, hctx, hs.keep hst.2, cacheKeep9 hm' (by simp) (by rfl) hC, hR, hB, h8e, hix, hD, hT',
        C10553.search_start hR, show 0 < x 5 by omega⟩
      ⟨g9, g21, g22, g18, g19, g23, g24, g25, g26, g27, trivial⟩
  · simp only [S2.bud, bF2, bI0]
    rw [hS, hS', k184, k184', k328, k328', k264, k264', k272, k272', q25, q25', q9, q9']
    omega

/-! ## `B9057+0x56c0` → `lt(items[cur + size/2], v)` → `B9057+0x56f0` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_56c0_0 : LeafGoal B9057.plan B9057.plan.cuts[335]! (B9057.plan.leaves addr% B9057 + 0x56c0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Ch, G, hctx, hs, hC, hR, hB, h8e, hix, hD, hT, hSr, hpos⟩ := hP
  obtain ⟨hel, hl28, h6e, h78, h8e', hlabs, hbs6, h54, hala⟩ := s2roll_nums hpre hlv hip hctx hR hB h8e
  have hSc : x 10 + x 11 ≤ ybs m x := hSr.2.1
  have hr' := hr
  simp only [S2.regs, s2RollR, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r9, r21, r22, r18, r19, r23, r24, r25, r26, r27, -⟩ := hr'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hS := lvSlS hsl (by simp [s2Base, ip3S, i1B]) hlv hl28
  have hel2 : x 10 + x 11 / 2 < len m := by omega
  refine ⟨by simp, by simp only [S2.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.env] at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hT' : Tmp2 m m' G (x 9) := hT.keep fun _ _ _ _ => hall _
  have hs' := hs.keep hst.2
  have hsl' := SlotsAre.same hall hsl
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B9057 + 0x56f0 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g11 : m'.reg 11 = frame cfg m + w 12856 := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl]
    rd hm' 11; simp [Sym.eval, envF, entryEnv, Env.base]
  have g20 : m'.reg (Fin.ofNat 32 20) = w (x 11 / 2) := by
    rd hm' 20
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 9 (by decide), r9]
    exact w_srl1 (by omega)
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (x 10 + x 11 / 2)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl]
    rd hm' 10
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 9 (by decide), v 22 (by decide),
      v 27 (by decide), r9, r22, r27, w_srl1 (show x 11 < 2 ^ 64 by omega), ix24_eval]
    rw [C10553.w_toNat (show x 10 < 2 ^ 64 by omega), C10553.w_toNat (show x 11 / 2 < 2 ^ 64 by omega),
      BitVec.add_assoc, C10553.w_add, cfgE]
    congr 2; omega
  have hkr := ip_regs_keep hm' (l := S2.regs m x .f18) (by rfl) hr
  have hR' : RegsAre m' (S2.regs m x .f48) := by
    simp only [S2.regs, s2RollR, RegsAre, List.cons_append, List.nil_append] at hkr ⊢
    obtain ⟨k9, k21, k22, k18, k19, k23, k24, k25, k26, k27, -⟩ := hkr
    exact ⟨k9, g20, k21, k22, k18, k19, k23, k24, k25, k26, k27, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callT_pre hpre hst.1 hs' hel2 hT' g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq := callT_post hpre hst.1 hs' hel2 hT' g10 g11 hpost
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x56f0 := by rw [hq.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' : SlotsAre m'' (frame cfg m) (s2Base m x ++ S2.slots m x .f48) :=
    slots_keepF hq.2.2.2.2.1 (by rfl) hsl'
  all_goals have hR'' : RegsAre m'' (S2.regs m x .f48) := regs_saved hq.2.2.2.1 (by rfl) hR'
  · exact hpc''
  · have hCk : CacheIs m m'' Ch := (hC.keep fun _ _ _ _ => hall _).keep fun e he o ho => by
      unfold cbase; rw [add_w_add]
      exact hq.2.2.2.2.1 _ (by simp only [cfg_fs, cfgE] at *; omega)
    exact s2F_of (ph := .f48) (s2vars x) (s2vars_tail x) hpre hpc'' hq.1 hlv hip hS''
      ⟨G1, Gp, Ch, G, hctx, hs'.keep hq.2.2.2.2.2, hCk, hR, hB, h8e, hix, hD, tmp_keepF hq.2.2.2.2.1 hT',
        hSr, hpos, hq.2.1⟩ hR''
  · have hS2 := lvSlS hS'' (by simp [s2Base, ip3S, i1B]) hlv hl28
    have hR2 := hR''
    simp only [S2.regs, s2RollR, RegsAre, List.cons_append, List.nil_append] at hR2
    obtain ⟨-, q20, -, -, -, -, -, -, q25, -⟩ := hR2
    simp only [S2.bud, bF2, bI0, psi2, ltC, AeLessThan.bound]
    rw [hS, hS2, s2sN hsl (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hS'' (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl (o := 328) (v := yla m x) (by simp [S2.slots, s2Head]) (by omega),
      s2sN hS'' (o := 328) (v := yla m x) (by simp [S2.slots, s2Head]) (by omega),
      s2sN hsl (o := 264) (v := x 7) (by simp [S2.slots, s2Loop]) (by omega),
      s2sN hS'' (o := 264) (v := x 7) (by simp [S2.slots, s2Loop]) (by omega),
      s2sN hsl (o := 272) (v := x 8) (by simp [S2.slots, s2Loop]) (by omega),
      s2sN hS'' (o := 272) (v := x 8) (by simp [S2.slots, s2Loop]) (by omega),
      s2rN r25 (by omega), s2rN q25 (by omega), s2rN r9 (by omega), s2rN q20 (by omega)]
    omega

/-! ## `B9057+0x56f0`: one step of `binaryFirst` (`cur += lt ? size/2 + size%2 : 0`, `size /= 2`) -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_56f0_0 : LeafGoal B9057.plan B9057.plan.cuts[336]! (B9057.plan.leaves addr% B9057 + 0x56f0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Ch, G, hctx, hs, hC, hR, hB, h8e, hix, hD, hT, hSr, hpos, h10⟩ := hP
  obtain ⟨hel, hl28, h6e, h78, h8e', hlabs, hbs6, h54, hala⟩ := s2roll_nums hpre hlv hip hctx hR hB h8e
  have hSc : x 10 + x 11 ≤ ybs m x := hSr.2.1
  have hr' := hr
  simp only [S2.regs, s2RollR, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r9, r20, r21, r22, r18, r19, r23, r24, r25, r26, r27, -⟩ := hr'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [S2.env, SBool.eval, Sym.eval_var, Sym.eval_lit, v 20 (by decide), r20, bne_iff_ne, ne_eq] at c1
  have hd2 : 0 < x 11 / 2 := by
    rcases Nat.eq_zero_or_pos (x 11 / 2) with h | h
    · exact absurd (by rw [h]) c1
    · exact h
  have hS := lvSlS hsl (by simp [s2Base, ip3S, i1B]) hlv hl28
  refine ⟨by simp, by simp only [S2.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.env] at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hsl' : SlotsAre m' (frame cfg m) (s2Base m x ++ S2.slots m x .f18) := SlotsAre.same hall hsl
  have g9 : m'.reg (Fin.ofNat 32 9) = w (x 11 / 2) := by rd hm' 9; rw [Sym.eval_var, v 20 (by decide), r20]
  have g22 : m'.reg (Fin.ofNat 32 22) = w (binC9 G (x 9) (x 10) (x 11)) := by
    rd hm' 22
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 20 (by decide),
      v 9 (by decide), v 22 (by decide), r20, r9, r22]
    rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10]
    exact binC9_word G (by omega)
  obtain ⟨k21, k18, k19, k23, k24, k25, k26, k27, -⟩ := ip_regs_keep hm'
    (l := [(21, ip m (x 9)), (18, w (8 * ybs m x)), (19, w (32 * ybs m x)), (23, w (yK m x)), (24, w (x 6)),
      (25, w (ybs m x)), (26, w (ylb1 m x)), (27, ptr m)]) (by rfl)
    ⟨r21, r18, r19, r23, r24, r25, r26, r27, trivial⟩
  have hS' := lvSlS hsl' (by simp [s2Base, ip3S, i1B]) hlv hl28
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s2F_of (ph := .f18) (s2vars (setCS x (binC9 G (x 9) (x 10) (x 11)) (x 11 / 2))) (s2vars_tail _) hpre he
      hst.1 hlv hip hsl'
      ⟨G1, Gp, Ch, G, hctx, hs.keep hst.2, hC.keep fun _ _ _ _ => hall _, hR, hB, h8e, hix, hD,
        hT.keep fun _ _ _ _ => hall _, s2_bin_step hR hSr (by omega), hd2⟩
      ⟨g9, k21, g22, k18, k19, k23, k24, k25, k26, k27, trivial⟩
  · simp only [S2.bud, bF2, bI0]
    rw [hS, hS', s2sN hsl (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl' (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl (o := 328) (v := yla m x) (by simp [S2.slots, s2Head]) (by omega),
      s2sN hsl' (o := 328) (v := yla m x) (by simp [S2.slots, s2Head]) (by omega),
      s2sN hsl (o := 264) (v := x 7) (by simp [S2.slots, s2Loop]) (by omega),
      s2sN hsl' (o := 264) (v := x 7) (by simp [S2.slots, s2Loop]) (by omega),
      s2sN hsl (o := 272) (v := x 8) (by simp [S2.slots, s2Loop]) (by omega),
      s2sN hsl' (o := 272) (v := x 8) (by simp [S2.slots, s2Loop]) (by omega),
      s2rN r25 (by omega), s2rN k25 (by omega), s2rN r20 (by omega), s2rN g9 (by omega)]
    omega

/-! ## `B9057+0x56f0` → `B9057+0x5710`: the search done, `B_split` in `s6` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_56f0_1 : LeafGoal B9057.plan B9057.plan.cuts[336]! (B9057.plan.leaves addr% B9057 + 0x56f0)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Ch, G, hctx, hs, hC, hR, hB, h8e, hix, hD, hT, hSr, hpos, h10⟩ := hP
  obtain ⟨hel, hl28, h6e, h78, h8e', hlabs, hbs6, h54, hala⟩ := s2roll_nums hpre hlv hip hctx hR hB h8e
  obtain ⟨hnK, hK2⟩ := s2n_le_K hlv hip
  obtain ⟨-, hixn, -, hlbK, -, -, hbs⟩ := hR.1
  have hbs' : ybs m x + (yn m x - x 9) * yK m x = x 6 := hbs
  have hlbK' : x 5 ≤ yK m x := hlbK
  have hbsd : ybs m x = yla m x + yll m x + x 4 := rfl
  have hSc : x 10 + x 11 ≤ ybs m x := hSr.2.1
  have hSl : ybs m x - x 5 ≤ x 10 := hSr.1
  have hr' := hr
  simp only [S2.regs, s2RollR, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r9, r20, r21, r22, r18, r19, r23, r24, r25, r26, r27, -⟩ := hr'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [S2.env, SBool.eval, Sym.eval_var, Sym.eval_lit, v 20 (by decide), r20, beq_iff_eq] at c1
  have hd2 : x 11 / 2 = 0 := (w_eq_zero9 (by omega)).mp c1
  have hS := lvSlS hsl (by simp [s2Base, ip3S, i1B]) hlv hl28
  have hsp := s2_bin_step hR hSr hpos
  rw [hd2] at hsp
  have hsp' := C10553.split_of_search hsp
  have hb1 : binC9 G (x 9) (x 10) (x 11) ≤ ybs m x := hsp'.2.1
  have hb0 : ybs m x - x 5 ≤ binC9 G (x 9) (x 10) (x 11) := hsp'.1
  have hq : (x 6 - (ybs m x + yK m x)) / yK m x ≤ yn m x := by
    apply Nat.div_le_of_le_mul
    have := Nat.mul_le_mul_right (yK m x) (Nat.sub_le (yn m x) (x 9))
    rw [Nat.mul_comm (yK m x)]; omega
  refine ⟨by simp, by simp only [S2.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.env] at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hsl' : SlotsAre m' (frame cfg m) (s2Base m x ++ S2.slots m x .f68) := SlotsAre.same hall hsl
  have g22 : m'.reg (Fin.ofNat 32 22) = w (binC9 G (x 9) (x 10) (x 11)) := by
    rd hm' 22
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 20 (by decide),
      v 9 (by decide), v 22 (by decide), r20, r9, r22]
    rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10]
    exact binC9_word G (by omega)
  obtain ⟨k21, k18, k19, k23, k24, k25, k26, k27, -⟩ := ip_regs_keep hm'
    (l := [(21, ip m (x 9)), (18, w (8 * ybs m x)), (19, w (32 * ybs m x)), (23, w (yK m x)), (24, w (x 6)),
      (25, w (ybs m x)), (26, w (ylb1 m x)), (27, ptr m)]) (by rfl)
    ⟨r21, r18, r19, r23, r24, r25, r26, r27, trivial⟩
  have hS' := lvSlS hsl' (by simp [s2Base, ip3S, i1B]) hlv hl28
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s2F_of (ph := .f68) (s2vars (setCS x (binC9 G (x 9) (x 10) (x 11)) 0)) (s2vars_tail _) hpre he
      hst.1 hlv hip hsl'
      ⟨G1, Gp, Ch, G, hctx, hs.keep hst.2, hC.keep fun _ _ _ _ => hall _, hR, hB, h8e, hix, hD, hsp'⟩
      ⟨k21, g22, k18, k19, k23, k24, k25, k26, k27, trivial⟩
  · have hKe := s2K_le hlv hip
    have hbK : ybs m x + yK m x ≤ x 6 := by
      have := Nat.mul_le_mul_right (yK m x) (show 1 ≤ yn m x - x 9 by omega); omega
    simp only [S2.bud, bF2, bI0, bD2, psi2]
    rw [hS, hS', s2sN hsl (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl' (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl (o := 328) (v := yla m x) (by simp [S2.slots, s2Head]) (by omega),
      s2sN hsl' (o := 328) (v := yla m x) (by simp [S2.slots, s2Head]) (by omega),
      s2sN hsl (o := 264) (v := x 7) (by simp [S2.slots, s2Loop]) (by omega),
      s2sN hsl' (o := 264) (v := x 7) (by simp [S2.slots, s2Loop]) (by omega),
      s2sN hsl (o := 272) (v := x 8) (by simp [S2.slots, s2Loop]) (by omega),
      s2sN hsl' (o := 272) (v := x 8) (by simp [S2.slots, s2Loop]) (by omega),
      s2rN r25 (by omega), s2rN k25 (by omega), s2rN r20 (by omega), s2rN g22 (by omega),
      s2rN k23 (by omega), s2rN k24 (by omega), hd2]
    cases (x 7 != x 8) <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega

/-! ## `B9057+0x56b8` → `B9057+0x5710`: `lastB` empty, `B_split = blockA.start` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_56b8_0 : LeafGoal B9057.plan B9057.plan.cuts[334]! (B9057.plan.leaves addr% B9057 + 0x56b8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Ch, G, hctx, hs, hC, hR, hB, h8e, hix, hD, hT⟩ := hP
  obtain ⟨hel, hl28, h6e, h78, h8e', hlabs, hbs6, h54, hala⟩ := s2roll_nums hpre hlv hip hctx hR hB h8e
  obtain ⟨hnK, hK2⟩ := s2n_le_K hlv hip
  obtain ⟨hK0, -, hmAe, -⟩ := s2_pair hctx
  have hKe := s2K_le hlv hip
  obtain ⟨-, hixn, -, hlbK, -, -, hbs⟩ := hR.1
  have hbs' : ybs m x + (yn m x - x 9) * yK m x = x 6 := hbs
  have hbsd : ybs m x = yla m x + yll m x + x 4 := rfl
  have hr' := hr
  simp only [S2.regs, s2RollR, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r9, r20, r21, r22, r18, r19, r23, r24, r25, r26, r27, -⟩ := hr'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hl0 : ylb0 m x ≤ ybs m x := by unfold ylb0; split <;> omega
  have hl1 : ylb1 m x ≤ ybs m x := by unfold ylb1; split <;> omega
  have c1 := hc _ List.mem_cons_self
  simp only [S2.env, SBool.eval, Sym.eval_var, v 20 (by decide), v 26 (by decide), r20, r26] at c1
  rw [C10553.w_ult (by omega) (by omega)] at c1
  have hge : ylb1 m x ≤ ylb0 m x := by simp at c1; omega
  have h04 : ¬ (x 9 = 0 ∧ x 4 = 0) := by
    intro h04
    have h6 : x 6 = ymA m x + x 4 := hR.2.2.2.2.2.2.2.2.2 h04.1
    have hK0' : 0 < yK m x := hK0
    have hmAe' : ymA m x < ye m x := hmAe
    rcases hD with ⟨h0, -⟩ | hbb
    · omega
    · rcases hB with ⟨h1, h2⟩ | ⟨-, h2⟩
      · have : x 8 = min (x 6 + yK m x) (ye m x) := h2
        omega
      · have : x 6 = ye m x := h2
        omega
  have e0 : ylb0 m x = ybs m x - x 5 := if_neg h04
  have e1 : ylb1 m x = ybs m x := if_neg h04
  have h50 : x 5 = 0 := by omega
  have hSp : Split cfg.E cfg.key (s2P m x) G (x 4) (x 5) (x 6) (x 9) (ybs m x) := by
    refine ⟨Nat.sub_le _ _, Nat.le_refl _, fun y hy => ?_, fun y hy => ?_⟩
    · rw [show ybs m x - ((s2P m x).bs (x 4) (x 6) (x 9) - x 5) = 0 by simp only [ybs]; omega] at hy
      simp [rowsAt] at hy
    · rw [show (s2P m x).bs (x 4) (x 6) (x 9) - ybs m x = 0 by simp only [ybs]; omega] at hy
      simp [rowsAt] at hy
  have hbK : ybs m x + yK m x ≤ x 6 := by
    have := Nat.mul_le_mul_right (yK m x) (show 1 ≤ yn m x - x 9 by omega); omega
  have hq : (x 6 - (ybs m x + yK m x)) / yK m x ≤ yn m x := by
    apply Nat.div_le_of_le_mul
    have := Nat.mul_le_mul_right (yK m x) (Nat.sub_le (yn m x) (x 9))
    rw [Nat.mul_comm (yK m x)]; omega
  have hS := lvSlS hsl (by simp [s2Base, ip3S, i1B]) hlv hl28
  refine ⟨by simp, by simp only [S2.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.env] at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hsl' : SlotsAre m' (frame cfg m) (s2Base m x ++ S2.slots m x .f68) := SlotsAre.same hall hsl
  obtain ⟨k21, k22, k18, k19, k23, k24, k25, k26, k27, -⟩ := ip_regs_keep hm'
    (l := [(21, ip m (x 9)), (22, w (ylb0 m x)), (18, w (8 * ybs m x)), (19, w (32 * ybs m x)),
      (23, w (yK m x)), (24, w (x 6)), (25, w (ybs m x)), (26, w (ylb1 m x)), (27, ptr m)]) (by rfl)
    ⟨r21, r22, r18, r19, r23, r24, r25, r26, r27, trivial⟩
  rw [e0, h50, Nat.sub_zero] at k22
  have hS' := lvSlS hsl' (by simp [s2Base, ip3S, i1B]) hlv hl28
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s2F_of (ph := .f68) (s2vars (setCS x (ybs m x) 0)) (s2vars_tail _) hpre he
      hst.1 hlv hip hsl'
      ⟨G1, Gp, Ch, G, hctx, hs.keep hst.2, hC.keep fun _ _ _ _ => hall _, hR, hB, h8e, hix, hD, hSp⟩
      ⟨k21, k22, k18, k19, k23, k24, k25, k26, k27, trivial⟩
  · simp only [S2.bud, bF2, bI0, bD2, psi2]
    rw [hS, hS', s2sN hsl (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl' (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl (o := 328) (v := yla m x) (by simp [S2.slots, s2Head]) (by omega),
      s2sN hsl' (o := 328) (v := yla m x) (by simp [S2.slots, s2Head]) (by omega),
      s2sN hsl (o := 264) (v := x 7) (by simp [S2.slots, s2Loop]) (by omega),
      s2sN hsl' (o := 264) (v := x 7) (by simp [S2.slots, s2Loop]) (by omega),
      s2sN hsl (o := 272) (v := x 8) (by simp [S2.slots, s2Loop]) (by omega),
      s2sN hsl' (o := 272) (v := x 8) (by simp [S2.slots, s2Loop]) (by omega),
      s2rN r25 (by omega), s2rN k25 (by omega), s2rN r9 (by omega), s2rN k22 (by omega),
      s2rN k23 (by omega), s2rN k24 (by omega), h50]
    cases (x 7 != x 8) <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega

end ZesuExec.Fn.SortBlock.C9057
