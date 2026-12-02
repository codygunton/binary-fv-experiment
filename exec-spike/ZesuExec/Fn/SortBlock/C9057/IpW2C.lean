import ZesuExec.Fn.SortBlock.C9057.IpW2A
import ZesuExec.Fn.SortBlock.C9057.QwLib
import ZesuExec.Fn.SortBlock.C9057.Ip1Leaves2

/-!
# `sort.block.block__anon_9057`: the loop head's comparator `lt(lastB.last, items[indexA])` (S33 wave 2, W2)

`B9057+0x55f8` with `lastB` nonempty: the head's stores, then the comparator on `items[blockA.start − 1]`
(`lastB`'s last element, `a0 = items.ptr − 24 + 24·lastB.end`) and `items[indexA]` (`a1`, region 1);
it returns to `B9057+0x5664`.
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

set_option maxHeartbeats 400000 in
theorem B9057.leaf_55f8_6 : LeafGoal B9057.plan B9057.plan.cuts[332]! (B9057.plan.leaves addr% B9057 + 0x55f8)[6]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Ch, G, hctx, hs, hC, hR, hB, h8e, hix⟩ := hP
  obtain ⟨hel, hl28, h6e, h78, -, hlabs, hbs6, h54, hala⟩ := s2roll_nums hpre hlv hip hctx hR hB h8e
  have h4 : x 4 ≤ ybs m x := by simp only [ybs, RPar.bs]; omega
  have h5l : ybs m x - x 5 ≥ yla m x := by simp only [ybs, yla, RPar.bs]; omega
  obtain ⟨l1, l2, l3⟩ := W2.ylb_nums h54 h4
  have b8 : x 8 ≤ ye m x := h8e
  obtain ⟨-, hamA, hmAe, hna, -⟩ := s2_pair hctx
  have hix' : x 9 < yn m x := hix
  have hr' := hr
  simp only [S2.regs, RegsAre] at hr'
  obtain ⟨r1, r12, r13, r15, r20, r23, r24, r26, r27, -⟩ := hr'
  have v : ∀ i, (S2.envIx ixHead m mh).vars i = mh.reg (Fin.ofNat 32 i) := fun _ => rfl
  have c0 := hc _ List.mem_cons_self
  simp only [S2.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, r26, r20] at c0
  rw [w_sub' l1 (by omega), l3] at c0
  have h5 : 0 < x 5 := by
    rcases Nat.eq_zero_or_pos (x 5) with h | h
    · rw [h] at c0; exact absurd c0 (by decide)
    · exact h
  have hnf : ¬ (x 9 = 0 ∧ x 4 = 0) := fun h => by omega
  have e1 : ylb1 m x = ybs m x := if_neg hnf
  have hS := lvSlS hsl (by simp [s2Base, ip3S, i1B]) hlv hl28
  refine ⟨by simp, by simp only [S2.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.env] at hm' he hso
  simp only [ExitOk] at he
  have hm2 : Match (W2.fE m mh [(mh.reg 27 + ixHead mh, 24)]) _ m' := hm'
  have hst := W2.ixRun hpre hcom hm' hso (by decide) (by decide) rfl rfl
  have hoff : ixHead mh = w (24 * x 9) := by
    simp only [ixHead]; rw [show (13 : Fin 32) = Fin.ofNat 32 13 from rfl, r13]
    simp only [w, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have hb1 : mh.reg 27 + ixHead mh = ip m (x 9) := by
    rw [show (27 : Fin 32) = Fin.ofNat 32 27 from rfl, r27, hoff]
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B9057 + 0x5664 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g9 : m'.reg (Fin.ofNat 32 9) = w (x 5) := by
    rd hm' 9; simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v, r26, r20]
    rw [w_sub' l1 (by omega), l3]
  have g10 : m'.reg 10 = ip m (ybs m x - 1) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl]
    rd hm' 10; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, r26, r12]
    rw [ix24_eval, C10553.w_toNat (by omega), e1, ip_pmk (by omega) (by omega), cfgE]
  have g11 : m'.reg 11 = ip m (x 9) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl]
    rd hm' 11; simp only [Sym.eval_ptr, S2.envIx, entryEnv, Env.base, List.getD_cons_succ,
      List.getD_cons_zero]
    rw [← hb1]; exact BitVec.add_zero _
  have g18 : m'.reg (Fin.ofNat 32 18) = w (8 * ybs m x) := by
    rd hm' 18; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, r1]
    exact W2.shlw (k := 3) (by decide) (by omega)
  have g19 : m'.reg (Fin.ofNat 32 19) = w (32 * ybs m x) := by
    rd hm' 19; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, r1]
    exact W2.shlw (k := 5) (by decide) (by omega)
  have g20 : m'.reg (Fin.ofNat 32 20) = w (ylb0 m x) := by rd hm' 20; rw [Sym.eval_var, v, r20]
  have g21 : m'.reg (Fin.ofNat 32 21) = w (8 * x 9) := by
    rd hm' 21; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, r13]
    exact W2.shlw (k := 3) (by decide) (by omega)
  have g22 : m'.reg (Fin.ofNat 32 22) = w (32 * x 9) := by
    rd hm' 22; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, r13]
    exact W2.shlw (k := 5) (by decide) (by omega)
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
  have hR' : RegsAre m' (S2.regs m x .ebc) := by
    simp only [S2.regs, s2RollR, RegsAre, List.cons_append, List.nil_append]
    exact ⟨g9, g20, g21, g22, g18, g19, g23, g24, g25, g26, g27, trivial⟩
  have hk := W2.slotsKeep hm2 (by decide) (by rfl) hsl
  have f296 : FrameU64 m' (frame cfg m) 296 (w (x 9)) :=
    W2.u64Val hm2 (by decide) (by rfl) (by decide) (by rw [Sym.eval_var]; exact r13)
  have f304 : FrameU64 m' (frame cfg m) 304 (w (yla m x + yll m x)) :=
    W2.u64Val hm2 (by decide) (by rfl) (by decide) (by rw [Sym.eval_var]; exact r15)
  have f320 : FrameU64 m' (frame cfg m) 320 (w (ybs m x)) :=
    W2.u64Val hm2 (by decide) (by rfl) (by decide) (by rw [Sym.eval_var]; exact r1)
  have f352 : FrameU64 m' (frame cfg m) 352 (w (x 6)) :=
    W2.u64Val hm2 (by decide) (by rfl) (by decide) (by rw [Sym.eval_var]; exact r24)
  have hsl' : SlotsAre m' (frame cfg m) (s2Base m x ++ S2.slots m x .ebc) :=
    SlotsAre.append hk.left (SlotsAre.append (hk.right.left (L' := [(328, w (yla m x))]))
      ⟨f296, f304, f320, hk.right.right.1, f352, trivial⟩)
  have hC' := W2.cacheKeep hpre hcom hm2 (by decide) (by rfl) hC
  have hs' := hs.keep hst.2
  have hbx : ybs m x - 1 < len m := by omega
  have hxl : x 9 < len m := by omega
  have E1 : EAt m m' (m'.reg 10) G (ybs m x - 1) := .inl ⟨hs', hbx, g10⟩
  have E0 : EAt m m' (m'.reg 11) G (x 9) := .inl ⟨hs', hxl, g11⟩
  have hne : m'.reg 10 ≠ m'.reg 11 := by
    rw [g10, g11]; intro h
    have := congrArg BitVec.toNat h
    rw [el_ip hpre hbx, el_ip hpre hxl] at this; omega
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callE_pre hpre hst.1 E1 E0 hne
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq := callE_post hpre hst.1 E1 E0 hpost
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x5664 := by rw [hq.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' : SlotsAre m'' (frame cfg m) (s2Base m x ++ S2.slots m x .ebc) :=
    slots_keepF hq.2.2.2.2.1 (by rfl) hsl'
  all_goals have hR'' : RegsAre m'' (S2.regs m x .ebc) := regs_saved hq.2.2.2.1 (by rfl) hR'
  · exact hpc''
  · exact s2F_of (ph := .ebc) (s2vars x) (s2vars_tail x) hpre hpc'' hq.1 hlv hip hS''
      ⟨G1, Gp, Ch, G, hctx, hs'.keep hq.2.2.2.2.2, cache_frame hq.2.2.2.2.1 hC', hR, hB, h8e, hix, h5,
        hq.2.1⟩ hR''
  · have hS2 := lvSlS hS'' (by simp [s2Base, ip3S, i1B]) hlv hl28
    have hR2 := hR''
    simp only [S2.regs, s2RollR, RegsAre, List.cons_append, List.nil_append] at hR2
    obtain ⟨q9, -, -, -, -, -, -, -, q25, -⟩ := hR2
    simp only [S2.bud, bF2, bI0, ltC, AeLessThan.bound]
    rw [hS, hS2, s2sN hsl (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hS'' (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl (o := 328) (v := yla m x) (by simp [S2.slots]) (by omega),
      s2sN hS'' (o := 328) (v := yla m x) (by simp [S2.slots, s2Head]) (by omega),
      s2sN hsl (o := 264) (v := x 7) (by simp [S2.slots, s2Loop]) (by omega),
      s2sN hS'' (o := 264) (v := x 7) (by simp [S2.slots, s2Loop]) (by omega),
      s2sN hsl (o := 272) (v := x 8) (by simp [S2.slots, s2Loop]) (by omega),
      s2sN hS'' (o := 272) (v := x 8) (by simp [S2.slots, s2Loop]) (by omega),
      s2rN r1 (by omega), s2rN q25 (by omega), s2rN q9 (by omega), s2rN r26 (by omega),
      s2rN r20 (by omega), l3]
    omega

end ZesuExec.Fn.SortBlock.C9057
