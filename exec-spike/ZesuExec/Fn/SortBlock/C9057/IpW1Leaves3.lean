import ZesuExec.Fn.SortBlock.C9057.IpW1Lib

/-!
# `sort.block.block__anon_9057`: segment 2's leaves, the tagging end and the rolling loop's set-up (S33 wave 2, W1)

`B9057+0x52b4` (`firstA` larger than the cache: `buffer2` nonempty, its `blockSwap` starts at
`B9057+0x5340`); `B9057+0x5490` → `B9057+0x5538` (the loop's set-up, `n > 0`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe pnn pfl)
open ZesuExec.Fn.SortBlock.C9057.S2
open W1

namespace W1

/-- `x` with `x 10` set. -/
def set10 (x : Vars) (c : Nat) : Vars := fun j => if j = 10 then c else x j

/-- The rolling loop's start state over `x`: `lr = lbl = 0`, `blockA.end = blockB.start = A.end`,
`blockB.end = min(A.end + K, B.end)`, `ix = 0`. -/
def rollV (m : Machine) (x : Vars) : Vars := fun j =>
  if j = 4 then 0 else if j = 5 then 0 else if j = 6 then ymA m x else if j = 7 then ymA m x
  else if j = 8 then min (ymA m x + yK m x) (ye m x) else if j = 9 then 0 else x j

theorem w_dec {n : Nat} (h0 : 0 < n) : w n + BitVec.ofNat 64 18446744073709551615 = w (n - 1) := by
  obtain ⟨b', rfl⟩ : ∃ b', n = b' + 1 := ⟨n - 1, by omega⟩
  rw [← C10553.w_add, BitVec.add_assoc, show w 1 + BitVec.ofNat 64 18446744073709551615 = 0 by decide]
  simp

end W1

set_option maxRecDepth 8000

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

/-! ## `B9057+0x52b4`: `firstA > 512` with `buffer2` empty is infeasible (`K > 512` → `buffer2` nonempty) -/

-- infeasible (arithmetic)
set_option maxHeartbeats 400000 in
theorem B9057.leaf_52b4_0 : LeafGoal B9057.plan B9057.plan.cuts[326]! (B9057.plan.leaves addr% B9057 + 0x52b4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, G, hctx, -, -, -⟩ := hP
  obtain ⟨hK, hamA, hmAe, -, hb2, hb2a, -⟩ := s2_pair hctx
  have hbig : 512 < yK m x → yb2s m x < (s2P m x).b2e := hctx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hl28 := lvLen hpre
  obtain ⟨-, -, hel, -⟩ := C10553.pair_bounds hlv hip.2.2
  have hfK : yf m x < yK m x := Nat.mod_lt _ hK
  have hfA : yf m x ≤ ymA m x - ya m x := Nat.mod_le _ _
  have hel' : ye m x ≤ len m := hel
  have hb2e : (s2P m x).b2e = b2e m (x 0) (x 1) (x 3) := rfl
  have hbs2 : yb2s m x = b2s m (x 0) (x 1) (x 3) := rfl
  have hr' := hr
  simp only [S2.regs, RegsAre] at hr'
  obtain ⟨r10, -⟩ := hr'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s96 := lvSlot hsl (off := 96) (v := w (yb2s m x)) (by simp [s2Base, ip3S])
  have s88 := lvSlot hsl (off := 88) (v := w ((s2P m x).b2e)) (by simp [s2Base, ip3S])
  have c1 := hc _ List.mem_cons_self
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [S2.env, SBool.eval, Sym.eval_var, Sym.eval_lit, v 10 (by decide), r10, s96, s88] at c1 c2
  rw [show (513#64) = w 513 from rfl, C10553.w_ult (by omega) (by decide)] at c1
  rw [w_beq (by omega) (by omega)] at c2
  have hc2 := of_decide_eq_true c2
  simp at c1
  omega
/-! ## `B9057+0x52b4` → `B9057+0x5340`: `blockSwap(A.start, buffer2.start, firstA)` starts -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_52b4_1 : LeafGoal B9057.plan B9057.plan.cuts[326]! (B9057.plan.leaves addr% B9057 + 0x52b4)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, G, hctx, hs, hNeed, hG⟩ := hP
  obtain ⟨hK, hamA, hmAe, -, hb2, hb2a, -⟩ := s2_pair hctx
  have hl28 := lvLen hpre
  obtain ⟨-, -, hel, -⟩ := C10553.pair_bounds hlv hip.2.2
  have hfK : yf m x < yK m x := Nat.mod_lt _ hK
  have hfA : yf m x ≤ ymA m x - ya m x := Nat.mod_le _ _
  have hel' : ye m x ≤ len m := hel
  have hb2e : (s2P m x).b2e = b2e m (x 0) (x 1) (x 3) := rfl
  have hbs2 : yb2s m x = b2s m (x 0) (x 1) (x 3) := rfl
  have hr' := hr
  simp only [S2.regs, RegsAre] at hr'
  obtain ⟨r10, r19, r20, -⟩ := hr'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s96 := lvSlot hsl (off := 96) (v := w (yb2s m x)) (by simp [s2Base, ip3S])
  have s88 := lvSlot hsl (off := 88) (v := w ((s2P m x).b2e)) (by simp [s2Base, ip3S])
  have c1 := hc _ List.mem_cons_self
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [S2.env, SBool.eval, Sym.eval_var, Sym.eval_lit, v 10 (by decide), r10, s96, s88] at c1 c2
  rw [show (513#64) = w 513 from rfl, C10553.w_ult (by omega) (by decide)] at c1
  rw [w_bne (by omega) (by omega)] at c2
  simp at c1 c2
  have hbne : yb2s m x < (s2P m x).b2e := by omega
  have hS := lvSlS hsl (by simp [s2Base, ip3S, i1B]) hlv hl28
  refine ⟨by simp, by simp only [S2.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.env] at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hsl0 : SlotsAre m' (frame cfg m) (s2Base m x ++ S2.slots m x .b0c) := SlotsAre.same hall hsl
  have hsl' : SlotsAre m' (frame cfg m) (s2Base m x ++ S2.slots m x .b98) :=
    SlotsAre.append hsl0.left (hsl0.right.left (L' := [(336, w (ya m x + yf m x)), (384, w (24 * ya m x))]))
  have g1 : m'.reg (Fin.ofNat 32 1) = w (ya m x + yf m x) := by
    rd hm' 1; exact lvSlot hsl (by simp [S2.slots])
  have g10 : m'.reg (Fin.ofNat 32 10) = w (yf m x - 0) := by
    rd hm' 10; rw [Sym.eval_var, v 10 (by decide), r10, Nat.sub_zero]
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (yb2s m x + 0) + w 11 := by
    rd hm' 11; rw [Nat.add_zero]; exact lvSlot hsl (by simp [s2Base, ip3S])
  have g19 : m'.reg (Fin.ofNat 32 19) = w (ybl m x) := by rd hm' 19; rw [Sym.eval_var, v 19 (by decide), r19]
  have g21 : m'.reg (Fin.ofNat 32 21) = ip m (ya m x + 0) + w 11 := by
    rd hm' 21
    simp only [Sym.eval_bin, BinOp.eval, lvSlot hsl (off := 240) (v := ptr m + w 11)
      (by simp [s2Base, ip3S, i1B, Lv.slots, lvBase]),
      lvSlot hsl (off := 384) (v := w (24 * ya m x)) (by simp [S2.slots])]
    rw [Nat.add_zero, ip]; ac_rfl
  have hS' := lvSlS hsl' (by simp [s2Base, ip3S, i1B]) hlv hl28
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s2F_of (ph := .b98) (s2vars (set10 x 0)) (s2vars_tail _) hpre he hst.1 hlv hip hsl'
      ⟨G1, Gp, G, hctx, hs.keep hst.2, hNeed,
        show G = bswapG (tagG Gp (ya m x + yf m x) (yK m x) (yn m x)) (ya m x) (yb2s m x) 0 by
          rw [bswapG_zero]; exact hG,
        show 0 < yf m x by omega, show 512 < yf m x by omega, hbne⟩
      ⟨g1, g10, g11, g19, g21, trivial⟩
  · simp only [S2.bud, bF2, bI0]
    rw [hS, hS', s2sN hsl (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl' (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl (o := 328) (v := ya m x) (by simp [S2.slots, s2Pre]) (by omega),
      s2sN hsl' (o := 328) (v := ya m x) (by simp [S2.slots, s2Pre]) (by omega),
      s2rN r10 (by omega), s2rN g10 (by omega)]
    omega

/-! ## `B9057+0x5490` → `B9057+0x5538`: the rolling loop's set-up (`n > 0`) -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5490_0 : LeafGoal B9057.plan B9057.plan.cuts[329]! (B9057.plan.leaves addr% B9057 + 0x5490)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨⟨G1, Gp, Ch, G, hctx, hs, hC, hR, hB, h8e, -⟩, h4, h5, h6, h7, h8, h9⟩ := hP
  obtain ⟨hK, hamA, hmAe, -, -, -, -⟩ := s2_pair hctx
  have hl28 := lvLen hpre
  obtain ⟨-, -, hel, -⟩ := C10553.pair_bounds hlv hip.2.2
  have hKe := s2K_le hlv hip
  have hfK : yf m x < yK m x := Nat.mod_lt _ hK
  have hfA : yf m x ≤ ymA m x - ya m x := Nat.mod_le _ _
  have hdiv : yf m x + yK m x * yn m x = ymA m x - ya m x := Nat.mod_add_div _ _
  have hel' : ye m x ≤ len m := hel
  have hla : yla m x = ya m x := by
    show (s2P m x).a + (s2P m x).Ac (x 9) + (x 6 - (s2P m x).mA - x 4) = (s2P m x).a
    rw [h9, h4, h6]
    show (s2P m x).a + 0 + ((s2P m x).mA - (s2P m x).mA - 0) = _
    simp
  have hll : yll m x = yf m x := by simp only [yll, RPar.ll, h9, if_true]
  have hbs0 : ybs m x = ya m x + yf m x := by
    show yla m x + yll m x + x 4 = _; rw [hla, hll, h4, Nat.add_zero]
  have hl0 : ylb0 m x = 0 := if_pos ⟨h9, h4⟩
  have hl1 : ylb1 m x = 0 := if_pos ⟨h9, h4⟩
  have hr' := hr
  simp only [S2.regs, RegsAre] at hr'
  obtain ⟨r1, r19, -⟩ := hr'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s352 := lvSlot hsl (off := 352) (v := w (ymA m x)) (by simp [S2.slots, s2Pre])
  have c1 := hc _ List.mem_cons_self
  simp only [S2.env, SBool.eval, Sym.eval_var, v 1 (by decide), r1, s352] at c1
  rw [w_bne (by omega) (by omega)] at c1
  simp at c1
  have hn : 0 < yn m x := by
    rcases Nat.eq_zero_or_pos (yn m x) with h | h
    · rw [h, Nat.mul_zero, Nat.add_zero] at hdiv; omega
    · exact h
  have hS := lvSlS hsl (by simp [s2Base, ip3S, i1B]) hlv hl28
  refine ⟨by simp, by simp only [S2.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.env] at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have s312 := lvSlot hsl (off := 312) (v := w (yK m x)) (by simp [s2Base, ip3S])
  have s184 := lvSlot hsl (off := 184) (v := w (ye m x)) (by simp [s2Base])
  have g1 : m'.reg (Fin.ofNat 32 1) = w (ybs m x) := by
    rd hm' 1; rw [Sym.eval_var, v 1 (by decide), r1, hbs0]
  have g11 : m'.reg (Fin.ofNat 32 11) = w (x 7) := by rd hm' 11; rw [s352, h7]
  have g12 : m'.reg (Fin.ofNat 32 12) = pmk m 24 := by
    rd hm' 12; exact lvSlot hsl (by simp [s2Base, ip3S, i1B, Lv.slots, lvBase])
  have g13 : m'.reg (Fin.ofNat 32 13) = w (x 9) := by
    rd hm' 13; rw [h9]; exact lvSlot hsl (by simp [s2Base, ip3S])
  have g15 : m'.reg (Fin.ofNat 32 15) = w (yla m x + yll m x) := by
    rd hm' 15; rw [Sym.eval_var, v 1 (by decide), r1, hla, hll]
  have g19 : m'.reg (Fin.ofNat 32 19) = w (x 8) := by
    rd hm' 19
    simp only [Sym.eval_bin, BinOp.eval, Sym.eval_var, v 19 (by decide), r19, s352, C10553.w_add, h8]
    congr 1; simp only [ybl]; omega
  have g20 : m'.reg (Fin.ofNat 32 20) = w (ylb0 m x) := by rd hm' 20; rw [hl0]; rfl
  have g23 : m'.reg (Fin.ofNat 32 23) = w (yK m x) := by rd hm' 23; exact s312
  have g24 : m'.reg (Fin.ofNat 32 24) = w (x 6) := by rd hm' 24; rw [s352, h6]
  have g26 : m'.reg (Fin.ofNat 32 26) = w (ylb1 m x) := by rd hm' 26; rw [hl1]; rfl
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := by
    rd hm' 27; exact lvSlot hsl (by simp [s2Base, ip3S, i1B, Lv.slots, lvBase])
  have f8 : FrameU64 m' (frame cfg m) 8 (w (ye m x - yK m x)) := by
    refine lvU64Val hm' (by simp) (by rfl) (by decide) ?_
    simp only [Sym.eval_bin, BinOp.eval, s184, s312]
    exact w_sub' (by omega) (by omega)
  have f328 : FrameU64 m' (frame cfg m) 328 (w (yla m x)) := by
    rw [hla]; exact lvU64Keep hm' (by simp) (by rfl) (SlotsAre.get hsl (by simp [S2.slots, s2Pre]))
  have hsl' : SlotsAre m' (frame cfg m) (s2Base m x ++ S2.slots m x .d90) :=
    SlotsAre.append (lvSlotsKeep hm' (by simp) (by rfl) hsl.left) ⟨f8, f328, trivial⟩
  have hS' := lvSlS hsl' (by simp [s2Base, ip3S, i1B]) hlv hl28
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s2F_of (ph := .d90) (s2vars x) (s2vars_tail x) hpre he hst.1 hlv hip hsl'
      ⟨G1, Gp, Ch, G, hctx, hs.keep hst.2, cacheKeep9 hm' (by simp) (by rfl) hC, hR, hB, h8e,
        show x 9 < yn m x by omega⟩
      ⟨g1, g11, g12, g13, g15, g19, g20, g23, g24, g26, g27, trivial⟩
  · simp only [S2.bud, bF2, bI0, psi2]
    rw [hS, hS', s2sN hsl (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl' (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl (o := 328) (v := ya m x) (by simp [S2.slots, s2Pre]) (by omega),
      s2sN hsl' (o := 328) (v := yla m x) (by simp [S2.slots]) (by omega),
      s2rN g1 (by omega), s2rN g11 (by omega), s2rN g19 (by omega), s2rN g20 (by omega),
      s2rN g26 (by omega), hl0, hl1]
    cases (x 7 != x 8) <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega

/-! ## `B9057+0x5340`: one element of `blockSwap(A.start, buffer2.start, firstA)` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5340_0 : LeafGoal B9057.plan B9057.plan.cuts[328]! (B9057.plan.leaves addr% B9057 + 0x5340)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Gc, hctx, hs, hNeed, hG, hx10, hf5, hbne⟩ := hP
  obtain ⟨hK, hamA, hmAe, -, hb2, hb2a, hb2K⟩ := s2_pair hctx
  have hKb := (hb2K hbne).2
  have hl28 := lvLen hpre
  obtain ⟨-, -, hel, -⟩ := C10553.pair_bounds hlv hip.2.2
  have hfK : yf m x < yK m x := Nat.mod_lt _ hK
  have hfA : yf m x ≤ ymA m x - ya m x := Nat.mod_le _ _
  have hel' : ye m x ≤ len m := hel
  have hr' := hr
  simp only [S2.regs, RegsAre] at hr'
  obtain ⟨r1, r10, r11, r19, r21, -⟩ := hr'
  have c1 := hc _ List.mem_cons_self
  simp only [S2.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, swVars, r10] at c1
  rw [w_dec (by omega), w_bne (by omega) (by decide)] at c1
  simp at c1
  have hS := lvSlS hsl (by simp [s2Base, ip3S, i1B]) hlv hl28
  refine ⟨by simp, by simp only [S2.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.env] at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := ya m x + x 10) (y := yb2s m x + x 10) (by rw [r21]; exact pSubC _ _)
    (by rw [r11]; exact pSubC _ _) (by omega) (by omega) (by omega) hs
  have hsl' : SlotsAre m' (frame cfg m) (s2Base m x ++ S2.slots m x .b98) :=
    slots_frame hfk (by simp [s2Base, S2.slots, s2Pre, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  have g1 := (ZesuExec.Fn.Rotate.reg_at hm' 1).trans r1
  have g19 := (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19
  have g10 : m'.reg (Fin.ofNat 32 10) = w (yf m x - (x 10 + 1)) := by
    rd hm' 10
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, swVars, r10]
    rw [w_dec (by omega)]; congr 1
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (yb2s m x + (x 10 + 1)) + w 11 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; show (Sym.ptr 1 35).eval _ = _
    rw [Sym.eval_ptr, swBase1, r11, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have g21 : m'.reg (Fin.ofNat 32 21) = ip m (ya m x + (x 10 + 1)) + w 11 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 21]; show (Sym.ptr 0 35).eval _ = _
    rw [Sym.eval_ptr, swBase0, r21, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have hG' : swG Gc (ya m x + x 10) (yb2s m x + x 10) =
      bswapG (tagG Gp (ya m x + yf m x) (yK m x) (yn m x)) (ya m x) (yb2s m x) (x 10 + 1) := by
    rw [hG]; exact bswapG_succ _ hx10 (.inr (.inl (by omega)))
  rw [hG'] at hs'
  have hS' := lvSlS hsl' (by simp [s2Base, ip3S, i1B]) hlv hl28
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s2F_of (ph := .b98) (s2vars (set10 x (x 10 + 1))) (s2vars_tail _) hpre he hcom' hlv hip hsl'
      ⟨G1, Gp, _, hctx, hs', hNeed, rfl, show x 10 + 1 < yf m x by omega, hf5, hbne⟩
      ⟨g1, g10, g11, g19, g21, trivial⟩
  · simp only [S2.bud, bF2, bI0]
    rw [hS, hS', s2sN hsl (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl' (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl (o := 328) (v := ya m x) (by simp [S2.slots, s2Pre]) (by omega),
      s2sN hsl' (o := 328) (v := ya m x) (by simp [S2.slots, s2Pre]) (by omega),
      s2rN r10 (by omega), s2rN g10 (by omega)]
    omega

/-! ## `B9057+0x5340` → `B9057+0x5490`: the `blockSwap` done, the rolling loop's start (`roll_init`) -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5340_1 : LeafGoal B9057.plan B9057.plan.cuts[328]! (B9057.plan.leaves addr% B9057 + 0x5340)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Gc, hctx, hs, hNeed, hG, hx10, hf5, hbne⟩ := hP
  obtain ⟨hK, hamA, hmAe, -, hb2, hb2a, hb2K⟩ := s2_pair hctx
  have hKb := (hb2K hbne).2
  have hl28 := lvLen hpre
  obtain ⟨-, -, hel, -⟩ := C10553.pair_bounds hlv hip.2.2
  have hKe := s2K_le hlv hip
  have hfK : yf m x < yK m x := Nat.mod_lt _ hK
  have hfA : yf m x ≤ ymA m x - ya m x := Nat.mod_le _ _
  have hel' : ye m x ≤ len m := hel
  have hr' := hr
  simp only [S2.regs, RegsAre] at hr'
  obtain ⟨r1, r10, r11, r19, r21, -⟩ := hr'
  have c1 := hc _ List.mem_cons_self
  simp only [S2.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, swVars, r10] at c1
  rw [w_dec (by omega), w_beq (by omega) (by decide)] at c1
  simp at c1
  have hS := lvSlS hsl (by simp [s2Base, ip3S, i1B]) hlv hl28
  refine ⟨by simp, by simp only [S2.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.env] at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := ya m x + x 10) (y := yb2s m x + x 10) (by rw [r21]; exact pSubC _ _)
    (by rw [r11]; exact pSubC _ _) (by omega) (by omega) (by omega) hs
  have hsl' : SlotsAre m' (frame cfg m) (s2Base m x ++ S2.slots m x .ce8) :=
    slots_frame hfk (by simp [s2Base, S2.slots, s2Pre, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  have g1 := (ZesuExec.Fn.Rotate.reg_at hm' 1).trans r1
  have g19 := (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19
  have hG' : swG Gc (ya m x + x 10) (yb2s m x + x 10) =
      bswapG (tagG Gp (ya m x + yf m x) (yK m x) (yn m x)) (ya m x) (yb2s m x) (yf m x) := by
    rw [hG, show yf m x = x 10 + 1 by omega]; exact bswapG_succ _ hx10 (.inr (.inl (by omega)))
  rw [hG'] at hs'
  obtain ⟨Ch, hC⟩ := cacheAny9 hpre hcom'
  have hRI := roll_init hctx.2.2 (Ch := Ch) (.inr ⟨by omega, rfl⟩)
  have hS' := lvSlS hsl' (by simp [s2Base, ip3S, i1B]) hlv hl28
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s2F_of (ph := .ce8) (s2vars (rollV m x)) (s2vars_tail _) hpre he hcom' hlv hip hsl'
      ⟨⟨G1, Gp, Ch, _, hctx, hs', hC, hRI, .inl ⟨rfl, rfl⟩, Nat.min_le_right _ _, trivial⟩,
        rfl, rfl, rfl, rfl, rfl, rfl⟩
      ⟨g1, g19, trivial⟩
  · simp only [S2.bud, bF2, bI0]
    rw [hS, hS', s2sN hsl (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl' (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl (o := 328) (v := ya m x) (by simp [S2.slots, s2Pre]) (by omega),
      s2sN hsl' (o := 328) (v := ya m x) (by simp [S2.slots, s2Pre]) (by omega),
      s2rN r10 (by omega)]
    omega

end ZesuExec.Fn.SortBlock.C9057
