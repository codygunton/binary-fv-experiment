import ZesuExec.Fn.SortBlock.C9057.IpW1Lib

/-!
# `sort.block.block__anon_9057`: segment 2's leaves into the last merge (S33 wave 2, W1)

No A block left (`ix = n`): `B9057+0x5490` (no full A block at all, `n = 0`) and `B9057+0x5570` (after the
last drop) → segment 4's `B9057+0x7390` (`S4.f0`, `lastA` merged with the rest of `B`).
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

namespace W1

/-- The first 13 variables of `x`, the rest `0` (segment 4's forms). -/
def v13 (x : Vars) : Vars := fun j => if j < 13 then x j else 0

theorem v13_tail (x : Vars) : ∀ j, 13 ≤ j → v13 x j = 0 := fun j hj => by
  simp only [v13]; rw [if_neg (by omega)]

theorem s4sN_eq (o : Nat) (m mh : Machine) : S4.sN4 o m mh = sN2 o m mh := rfl
theorem s4rN_eq (r : Nat) (mh : Machine) : S4.rN4 r mh = rN2 r mh := rfl

/-- Segment 4's slots at `B9057+0x7390` from segment 2's base slots. -/
theorem s4f0_slots {m mh : Machine} {x : Vars} (h : SlotsAre mh (frame cfg m) (s2Base m x)) :
    SlotsAre mh (frame cfg m) (ip3S m (x 0) (x 1) (x 3) ++ S4.S4.slots m (v13 x) .f0) := by
  have hB : SlotsAre mh (frame cfg m) (ip3S m (x 0) (x 1) (x 3) ++ IpH9.slots m (x 0) (x 1) (x 2) .b0 ++
      [(184, w (ye m x)), (208, w (ye m x))]) := h
  exact SlotsAre.append hB.left.left (SlotsAre.append (SlotsAre.append hB.left.right ⟨hB.right.2.1, trivial⟩)
    trivial)

end W1

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5490_1 : LeafGoal B9057.plan B9057.plan.cuts[329]! (B9057.plan.leaves addr% B9057 + 0x5490)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨⟨G1, Gp, Ch, G, hctx, hs, hC, hR, hB, h8e, -⟩, h4, h5, h6, h7, h8, h9⟩ := hP
  obtain ⟨hK, hamA, hmAe, -, -, -, -⟩ := s2_pair hctx
  have hl28 := lvLen hpre
  obtain ⟨-, -, hel, -⟩ := C10553.pair_bounds hlv hip.2.2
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
  have hr' := hr
  simp only [S2.regs, RegsAre] at hr'
  obtain ⟨r1, r19, -⟩ := hr'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s352 := lvSlot hsl (off := 352) (v := w (ymA m x)) (by simp [S2.slots, s2Pre])
  have s328 := lvSlot hsl (off := 328) (v := w (ya m x)) (by simp [S2.slots, s2Pre])
  have s376 := lvSlot hsl (off := 376) (v := w (ymA m x - ya m x)) (by simp [S2.slots, s2Pre])
  have s184 := lvSlot hsl (off := 184) (v := w (ye m x)) (by simp [s2Base])
  have s248 := lvSlot hsl (off := 248) (v := ptr m) (by simp [s2Base, ip3S, i1B, Lv.slots, lvBase])
  have c1 := hc _ List.mem_cons_self
  simp only [S2.env, SBool.eval, Sym.eval_var, v 1 (by decide), r1, s352] at c1
  rw [w_beq (by omega) (by omega)] at c1
  have hmA : ymA m x = ya m x + yf m x := of_decide_eq_true c1
  have hn : yn m x = 0 := by
    rcases Nat.eq_zero_or_pos (yn m x) with h | h
    · exact h
    · have := Nat.le_mul_of_pos_right (yK m x) h; omega
  have hS := lvSlS hsl (by simp [s2Base, ip3S, i1B]) hlv hl28
  refine ⟨by simp, by simp only [S2.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.env] at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hsl' := SlotsAre.same hall hsl
  have g13 : m'.reg (Fin.ofNat 32 13) = w (ye m x) := by rd hm' 13; exact s184
  have g15 : m'.reg (Fin.ofNat 32 15) = w (yla m x + yll m x) := by rd hm' 15; rw [s352, hla, hll, hmA]
  have g18 : m'.reg (Fin.ofNat 32 18) = w (yla m x) := by rd hm' 18; rw [s328, hla]
  have g26 : m'.reg (Fin.ofNat 32 26) = w (yll m x) := by rd hm' 26; rw [s376, hll]; congr 1; omega
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := by rd hm' 27; exact s248
  have hS' := lvSlS hsl' (by simp [s2Base, ip3S, i1B]) hlv hl28
  exit_intro
  all_goals dsimp only
  · exact he
  · exact S4.s4F_of (ph := .f0) (v13 x) (v13_tail x) hpre he hst.1 hlv hip (s4f0_slots hsl'.left)
      ⟨G1, Gp, Ch, G, Ch, G, hctx, hs.keep hst.2, hC.keep fun _ _ _ _ => hall _, hR,
        show x 9 = yn m x by omega, rfl, rfl⟩
      ⟨g13, g15, g18, g26, g27, trivial⟩
  · simp only [S2.bud, S4.S4.bud, bF2, S4.bF9, bI0, s4sN_eq, s4rN_eq]
    rw [hS, hS', s2sN hsl (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl' (o := 208) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl (o := 328) (v := ya m x) (by simp [S2.slots, s2Pre]) (by omega),
      s2rN g18 (by omega), hla]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5570_1 : LeafGoal B9057.plan B9057.plan.cuts[331]! (B9057.plan.leaves addr% B9057 + 0x5570)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Ch, G, hctx, hs, hC, hR, hB, h8e, hix0, h54⟩ := hP
  obtain ⟨hel, hl28, h6e, h78, -, hlabs, hbs6, -, hala⟩ := s2roll_nums hpre hlv hip hctx hR hB h8e
  obtain ⟨hK0, hixn, -, -, -, -, hbs⟩ := hR.1
  have hbs' : ybs m x + (yn m x - x 9) * yK m x = x 6 := hbs
  have hixn' : x 9 ≤ yn m x := hixn
  have hll : yll m x = yK m x := by simp only [yll, RPar.ll]; rw [if_neg (by omega)]
  have hbsd : ybs m x = yla m x + yK m x + x 4 := by simp only [ybs, RPar.bs]; rw [← hll]
  have hK0' : 0 < yK m x := hK0
  have hS := lvSlS hsl (by simp [s2Base, ip3S, i1B]) hlv hl28
  have s320 := lvSlot hsl (off := 320) (v := w (ybs m x - yK m x)) (by simp [S2.slots])
  have s376 := lvSlot hsl (off := 376) (v := w (x 4)) (by simp [S2.slots])
  have s336 := lvSlot hsl (off := 336) (v := w (ybs m x)) (by simp [S2.slots])
  have s352 := lvSlot hsl (off := 352) (v := w (x 6)) (by simp [S2.slots])
  have s312 := lvSlot hsl (off := 312) (v := w (yK m x)) (by simp [s2Base, ip3S])
  have s248 := lvSlot hsl (off := 248) (v := ptr m) (by simp [s2Base, ip3S, i1B, Lv.slots, lvBase])
  have s184 := lvSlot hsl (off := 184) (v := w (ye m x)) (by simp [s2Base])
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, S2.env, s352, s336] at c1
  rw [w_beq (by omega) (by omega)] at c1
  have h6b : x 6 = ybs m x := of_decide_eq_true c1
  have hixl : x 9 = yn m x := by
    rcases Nat.lt_or_ge (x 9) (yn m x) with h | h
    · have := Nat.le_mul_of_pos_left (yK m x) (show 0 < yn m x - x 9 by omega); omega
    · omega
  refine ⟨by simp, by simp only [S2.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.env] at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have wla : w (ybs m x - yK m x) - w (x 4) = w (yla m x) := by
    rw [w_sub' (by omega) (by omega)]; congr 1; omega
  have g13 : m'.reg (Fin.ofNat 32 13) = w (ye m x) := by rd hm' 13; exact s184
  have g15 : m'.reg (Fin.ofNat 32 15) = w (yla m x + yll m x) := by
    rd hm' 15; simp only [Sym.eval_bin, BinOp.eval, s320, s376, s312, wla, C10553.w_add, hll]
  have g18 : m'.reg (Fin.ofNat 32 18) = w (yla m x) := by
    rd hm' 18; simp only [Sym.eval_bin, BinOp.eval, s320, s376, wla]
  have g26 : m'.reg (Fin.ofNat 32 26) = w (yll m x) := by rd hm' 26; rw [s312, hll]
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := by rd hm' 27; exact s248
  have hsl' : SlotsAre m' (frame cfg m) (s2Base m x) := lvSlotsKeep hm' (by simp) (by rfl) hsl.left
  have hS' := lvSlS hsl' (by simp [s2Base, ip3S, i1B]) hlv hl28
  exit_intro
  all_goals dsimp only
  · exact he
  · exact S4.s4F_of (ph := .f0) (v13 x) (v13_tail x) hpre he hst.1 hlv hip (s4f0_slots hsl')
      ⟨G1, Gp, Ch, G, Ch, G, hctx, hs.keep hst.2, cacheKeep9 hm' (by simp) (by rfl) hC, hR, hixl, rfl, rfl⟩
      ⟨g13, g15, g18, g26, g27, trivial⟩
  · simp only [S2.bud, S4.S4.bud, bF2, S4.bF9, bI0, psi2, s4sN_eq, s4rN_eq]
    rw [hS, hS', s2sN hsl (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl' (o := 208) (v := ye m x) (by simp [s2Base]) (by omega),
      s2sN hsl (o := 320) (v := ybs m x - yK m x) (by simp [S2.slots]) (by omega),
      s2sN hsl (o := 376) (v := x 4) (by simp [S2.slots]) (by omega),
      s2sN hsl (o := 336) (v := ybs m x) (by simp [S2.slots]) (by omega),
      s2rN g18 (by omega)]
    cases (sN2 264 m mh != sN2 272 m mh) <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega

end ZesuExec.Fn.SortBlock.C9057
