import ZesuExec.Fn.SortBlock.C9057.IpS1Leaves2

/-!
# `sort.block.block__anon_9057`: the rotation's first two reversals (S33 segment 1; plan 321, 322)

`B9057+0x4bc8` (`rA`, reversing `A`) and `B9057+0x4d88` (`rB`, reversing `B`): one swap of two
elements per iteration (`swStep`, `swG_revAt`); after the last swap the next reversal starts with
`t = 0` (its head computes the pointers from slots 184, 328, 352 and `s2 = 24·B.end`). The exits that
skip a reversal need a run of fewer than 2 elements and are infeasible (arithmetic).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs revAt rev)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR w_ult w_add pa pb pe pn0 pnn pfl)

set_option maxRecDepth 8000

/-- The rotation's slots are frame slots. -/
theorem s1RotFrame {m : Machine} {g D j s : Nat} {ph : Ip9B} :
    ((Ip9B.slots m g D j s ph).all fun p => decide (p.1 + 8 ≤ 13104)) = true := by
  cases ph <;> simp [Ip9B.slots, ip9BS, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]

/-! ## `rA` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_4bc8_0 : LeafGoal B9057.plan B9057.plan.cuts[321]! (B9057.plan.leaves addr% B9057 + 0x4bc8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, t, hpre, hpc, hcom, hlv, ⟨hip, ht⟩, hsl, ⟨G1, Gc, hG1, hp, hs, hlt⟩, hr⟩ := ip9BF_iff.mp hA
  obtain ⟨h1, -, h3, h4, hl28, -⟩ := ip9_bounds hpre hlv hip
  simp only [Ip9B.regs, RegsAre] at hr
  obtain ⟨r10, r11, r12, r13, r18, -⟩ := hr
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_ptr, swVars, swBase1, r10, r13] at hc0
  rw [pSubC, ip, pAddInt (y := 24 * (ia m D g s j + t) + 35) (by omega), ip, add_w_add,
    pNe (by omega) (by omega)] at hc0
  have hS := lvSlS hsl (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
  obtain ⟨h208, hwp, h384⟩ := s1WP (L := [(352, _), (184, _), (328, _)]) (by simpa [Ip9B.slots] using hsl) hl28 h4
    (by omega)
  have hw := ipDiff24 m (c := 11)
    (show ia m D g s j + t ≤ ia m D g s j + (pb m D g j - ia m D g s j) / 2 by omega) (by omega)
  refine ⟨by simp, by dsimp only; unfold bQ9; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := pb m D g j - 1 - t) (y := ia m D g s j + t) (by rw [r12]; exact pSubC _ _)
    (by rw [r10]; exact pSubC _ _) (by omega) (by omega) (by omega) hs
  rw [swG_revAt Gc (by omega) (.inr ⟨by omega, by omega⟩)] at hs'
  have hsl' := slots_frame hfk s1RotFrame hsl
  have g10 : m'.reg (Fin.ofNat 32 10) = ip m (ia m D g s j + (t + 1)) + w 11 := by
    rw [Rotate.reg_at hm' 10]; show (Sym.ptr 1 35).eval _ = _
    rw [Sym.eval_ptr, swBase1, r10, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (pb m D g j - 1 - (t + 1)) + w 12 := by
    rw [Rotate.reg_at hm' 12]; show (Sym.ptr 0 (-12)).eval _ = _
    rw [Sym.eval_ptr, swBase0, r12, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have g11 := (Rotate.reg_at hm' 11).trans r11
  have g13 := (Rotate.reg_at hm' 13).trans r13
  have g18 := (Rotate.reg_at hm' 18).trans r18
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip9BF_iff.mpr ⟨g, D, j, s, t + 1, hpre, he, hcom', hlv, ⟨hip, by omega⟩, hsl',
      ⟨G1, Gc, hG1, hp, hs', hlt⟩, ?_⟩
    simp only [Ip9B.regs, RegsAre]
    exact ⟨g10, g11, g12, g13, g18, trivial⟩
  · have hS' := lvSlS hsl' (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
    obtain ⟨h208', hwp', h384'⟩ := s1WP (L := [(352, _), (184, _), (328, _)]) (by simpa [Ip9B.slots] using hsl')
      hl28 h4 (by omega)
    have hw' := ipDiff24 m (c := 11)
      (show ia m D g s j + (t + 1) ≤ ia m D g s j + (pb m D g j - ia m D g s j) / 2 by omega) (by omega)
    unfold bQ9 wR bI0; dsimp only
    rw [hS, hS', h208, h208', hwp, hwp', h384, h384', g13, g10, r13, r10, hw, hw']
    omega

/-- `rA`'s end: `B` has at least 2 elements, so `(B.end − A.start − |A|) / 2 ≠ 0`. -/
theorem s1_rA_hB {m mh : Machine} (hA : (ip9BF addr% B9057 + 0x4bc8 .rA).A m mh)
    (hc1 : (((((Sym.init 2 184 8).eval (envSw 12 12 10 11 m mh) - (Sym.init 2 328 8).eval (envSw 12 12 10 11 m mh)) -
      mh.reg (Fin.ofNat 32 11)) >>> ((BitVec.ofNat 64 1).toNat % 64)) == 0#64) = true) :
    False := by
  obtain ⟨g, D, j, s, t, hpre, hpc, hcom, hlv, ⟨hip, -⟩, hsl, -, hr⟩ := ip9BF_iff.mp hA
  obtain ⟨h1, -, h3, h4, hl28, -⟩ := ip9_bounds hpre hlv hip
  simp only [Ip9B.regs, RegsAre] at hr
  obtain ⟨-, r11, -⟩ := hr
  rw [swSlot hsl (off := 184) (v := w (pe m D g j)) (by simp [Ip9B.slots]),
    swSlot hsl (off := 328) (v := w (ia m D g s j)) (by simp [Ip9B.slots]), r11,
    wsub (show ia m D g s j ≤ pe m D g j by omega) (by omega),
    wsub (show pb m D g j - ia m D g s j ≤ pe m D g j - ia m D g s j by omega) (by omega),
    pwSrl1 (by omega), pwEq0 (by omega)] at hc1
  omega

theorem B9057.leaf_4bc8_1 : LeafGoal B9057.plan B9057.plan.cuts[321]! (B9057.plan.leaves addr% B9057 + 0x4bc8)[1]! := by
  -- infeasible (arithmetic): `|B| ≥ 2`
  leaf_intro
  intro m mh hA hc
  exfalso
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, swVars] at hc1
  exact s1_rA_hB hA hc1

theorem B9057.leaf_4bc8_2 : LeafGoal B9057.plan B9057.plan.cuts[321]! (B9057.plan.leaves addr% B9057 + 0x4bc8)[2]! := by
  -- infeasible (arithmetic): `|B| ≥ 2`
  leaf_intro
  intro m mh hA hc
  exfalso
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, swVars] at hc1
  exact s1_rA_hB hA hc1

set_option maxHeartbeats 400000 in
theorem B9057.leaf_4bc8_3 : LeafGoal B9057.plan B9057.plan.cuts[321]! (B9057.plan.leaves addr% B9057 + 0x4bc8)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, t, hpre, hpc, hcom, hlv, ⟨hip, ht⟩, hsl, ⟨G1, Gc, hG1, hp, hs, hlt⟩, hr⟩ := ip9BF_iff.mp hA
  obtain ⟨h1, -, h3, h4, hl28, -⟩ := ip9_bounds hpre hlv hip
  simp only [Ip9B.regs, RegsAre] at hr
  obtain ⟨r10, r11, r12, r13, r18, -⟩ := hr
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_ptr, swVars, swBase1, r10, r13] at hc0
  rw [pSubC, ip, pAddInt (y := 24 * (ia m D g s j + t) + 35) (by omega), ip, add_w_add,
    pBeq (by omega) (by omega)] at hc0
  have s184 : (Sym.init 2 184 8).eval (envSw 12 12 10 11 m mh) = w (pe m D g j) :=
    swSlot hsl (by simp [Ip9B.slots])
  have s328 : (Sym.init 2 328 8).eval (envSw 12 12 10 11 m mh) = w (ia m D g s j) :=
    swSlot hsl (by simp [Ip9B.slots])
  have s352 : (Sym.init 2 352 8).eval (envSw 12 12 10 11 m mh) = w (pb m D g j) :=
    swSlot hsl (by simp [Ip9B.slots])
  have s224 : (Sym.init 2 224 8).eval (envSw 12 12 10 11 m mh) = pmk m 12 :=
    swSlot hsl (by simp [Ip9B.slots, ip9BS, ip3S, i1B, Lv.slots, lvBase])
  have s240 : (Sym.init 2 240 8).eval (envSw 12 12 10 11 m mh) = ptr m + w 11 :=
    swSlot hsl (by simp [Ip9B.slots, ip9BS, ip3S, i1B, Lv.slots, lvBase])
  have hS := lvSlS hsl (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
  obtain ⟨h208, hwp, h384⟩ := s1WP (L := [(352, _), (184, _), (328, _)]) (by simpa [Ip9B.slots] using hsl) hl28 h4
    (by omega)
  have hw := ipDiff24 m (c := 11)
    (show ia m D g s j + t ≤ ia m D g s j + (pb m D g j - ia m D g s j) / 2 by omega) (by omega)
  refine ⟨by simp, by dsimp only; unfold bQ9; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := pb m D g j - 1 - t) (y := ia m D g s j + t) (by rw [r12]; exact pSubC _ _)
    (by rw [r10]; exact pSubC _ _) (by omega) (by omega) (by omega) hs
  rw [swG_revAt Gc (by omega) (.inr ⟨by omega, by omega⟩),
    show t + 1 = (pb m D g j - ia m D g s j) / 2 by omega, Rotate.revAt_full] at hs'
  have hsl' := slots_frame hfk s1RotFrame hsl
  have g10 : m'.reg (Fin.ofNat 32 10) = w (pe m D g j - ia m D g s j) := by
    rw [Rotate.reg_at hm' 10]; show (Sym.bin .sub (.init 2 184 8) (.init 2 328 8)).eval _ = _
    simp only [Sym.eval_bin, BinOp.eval, s184, s328]; exact wsub (by omega) (by omega)
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (pe m D g j - 1 - 0) + w 12 := by
    rw [Rotate.reg_at hm' 11]; show (Sym.bin .add (.init 2 224 8) (.var 18)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, swVars, s224, r18]
    rw [pmk_add (by decide) (by omega), ip, add_w_add]; exact pw_congr (by omega)
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (pb m D g j + 0) + w 11 := by
    rw [Rotate.reg_at hm' 12]
    show (Sym.bin .add (.init 2 240 8) (.bin .sub (.bin .sll (.init 2 352 8) (.lit 5))
      (.bin .sll (.init 2 352 8) (.lit 3)))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s240, s352]
    rw [w24 _ (by omega), add_w_add, ip, add_w_add]
    exact pw_congr (by omega)
  have g13 : m'.reg (Fin.ofNat 32 13) = ip m (pb m D g j + (pe m D g j - pb m D g j) / 2) + w 11 := by
    rw [Rotate.reg_at hm' 13]
    show (Sym.bin .add (.bin .add (.init 2 240 8) (.bin .sub (.bin .sll (.init 2 352 8) (.lit 5))
      (.bin .sll (.init 2 352 8) (.lit 3)))) (.bin .sub
      (.bin .sll (.bin .srl (.bin .sub (.bin .sub (.init 2 184 8) (.init 2 328 8)) (.var 11)) (.lit 1)) (.lit 5))
      (.bin .sll (.bin .srl (.bin .sub (.bin .sub (.init 2 184 8) (.init 2 328 8)) (.var 11)) (.lit 1))
        (.lit 3)))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_lit, Sym.eval_var, BinOp.eval, swVars, r11, s240, s352, s184, s328]
    rw [wsub (show ia m D g s j ≤ pe m D g j by omega) (by omega),
      wsub (show pb m D g j - ia m D g s j ≤ pe m D g j - ia m D g s j by omega) (by omega), pwSrl1 (by omega),
      w24 _ (by omega), w24 _ (by omega), add_w_add, add_w_add, ip, add_w_add]
    exact pw_congr (by omega)
  have g18 := (Rotate.reg_at hm' 18).trans r18
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip9BF_iff.mpr ⟨g, D, j, s, 0, hpre, he, hcom', hlv, ⟨hip, by omega⟩, hsl',
      ⟨G1, Gc, hG1, hp, by dsimp only; rw [Rotate.revAt_zero]; exact hs', hlt⟩, ?_⟩
    simp only [Ip9B.regs, RegsAre]
    exact ⟨g10, g11, g12, g13, g18, trivial⟩
  · have hS' := lvSlS hsl' (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
    obtain ⟨h208', hwp', h384'⟩ := s1WP (L := [(352, _), (184, _), (328, _)]) (by simpa [Ip9B.slots] using hsl')
      hl28 h4 (by omega)
    have hw' := ipDiff24 m (c := 11)
      (show pb m D g j + 0 ≤ pb m D g j + (pe m D g j - pb m D g j) / 2 by omega) (by omega)
    have g10' : m'.reg 10 = w (pe m D g j - ia m D g s j) := g10
    unfold bQ9 wR bI0; dsimp only
    rw [hS, hS', h208, h208', hwp, h384, h384', g13, g12, g10', r13, r10, hw, hw',
      C10553.w_toNat (x := pe m D g j - ia m D g s j) (by omega)]
    omega

/-! ## `rB` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_4d88_0 : LeafGoal B9057.plan B9057.plan.cuts[322]! (B9057.plan.leaves addr% B9057 + 0x4d88)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, t, hpre, hpc, hcom, hlv, ⟨hip, ht⟩, hsl, ⟨G1, Gc, hG1, hp, hs, hlt⟩, hr⟩ := ip9BF_iff.mp hA
  obtain ⟨h1, -, h3, h4, hl28, -⟩ := ip9_bounds hpre hlv hip
  simp only [Ip9B.regs, RegsAre] at hr
  obtain ⟨r10, r11, r12, r13, r18, -⟩ := hr
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_ptr, swVars, swBase1, r12, r13] at hc0
  rw [pSubC, ip, pAddInt (y := 24 * (pb m D g j + t) + 35) (by omega), ip, add_w_add,
    pNe (by omega) (by omega)] at hc0
  have hS := lvSlS hsl (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
  obtain ⟨h208, hwp, h384⟩ := s1WP (L := [(352, _), (184, _), (328, _)]) (by simpa [Ip9B.slots] using hsl) hl28 h4
    (by omega)
  have hw := ipDiff24 m (c := 11)
    (show pb m D g j + t ≤ pb m D g j + (pe m D g j - pb m D g j) / 2 by omega) (by omega)
  refine ⟨by simp, by dsimp only; unfold bQ9; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := pe m D g j - 1 - t) (y := pb m D g j + t) (by rw [r11]; exact pSubC _ _)
    (by rw [r12]; exact pSubC _ _) (by omega) (by omega) (by omega) hs
  rw [swG_revAt _ (by omega) (.inr ⟨by omega, by omega⟩)] at hs'
  have hsl' := slots_frame hfk s1RotFrame hsl
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (pb m D g j + (t + 1)) + w 11 := by
    rw [Rotate.reg_at hm' 12]; show (Sym.ptr 1 35).eval _ = _
    rw [Sym.eval_ptr, swBase1, r12, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (pe m D g j - 1 - (t + 1)) + w 12 := by
    rw [Rotate.reg_at hm' 11]; show (Sym.ptr 0 (-12)).eval _ = _
    rw [Sym.eval_ptr, swBase0, r11, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have g10 := (Rotate.reg_at hm' 10).trans r10
  have g13 := (Rotate.reg_at hm' 13).trans r13
  have g18 := (Rotate.reg_at hm' 18).trans r18
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip9BF_iff.mpr ⟨g, D, j, s, t + 1, hpre, he, hcom', hlv, ⟨hip, by omega⟩, hsl',
      ⟨G1, Gc, hG1, hp, hs', hlt⟩, ?_⟩
    simp only [Ip9B.regs, RegsAre]
    exact ⟨g10, g11, g12, g13, g18, trivial⟩
  · have hS' := lvSlS hsl' (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
    obtain ⟨h208', hwp', h384'⟩ := s1WP (L := [(352, _), (184, _), (328, _)]) (by simpa [Ip9B.slots] using hsl')
      hl28 h4 (by omega)
    have hw' := ipDiff24 m (c := 11)
      (show pb m D g j + (t + 1) ≤ pb m D g j + (pe m D g j - pb m D g j) / 2 by omega) (by omega)
    have g10' : m'.reg 10 = w (pe m D g j - ia m D g s j) := g10
    have r10' : mh.reg 10 = w (pe m D g j - ia m D g s j) := r10
    unfold bQ9 wR bI0; dsimp only
    rw [hS, hS', h208, h208', h384, h384', g13, g12, g10', r10', r13, r12, hw, hw',
      C10553.w_toNat (x := pe m D g j - ia m D g s j) (by omega)]
    omega

theorem B9057.leaf_4d88_1 : LeafGoal B9057.plan B9057.plan.cuts[322]! (B9057.plan.leaves addr% B9057 + 0x4d88)[1]! := by
  -- infeasible (arithmetic): `B.end − A.start ≥ 2`
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, t, hpre, hpc, hcom, hlv, ⟨hip, -⟩, hsl, -, hr⟩ := ip9BF_iff.mp hA
  exfalso
  obtain ⟨h1, -, h3, h4, hl28, -⟩ := ip9_bounds hpre hlv hip
  simp only [Ip9B.regs, RegsAre] at hr
  obtain ⟨r10, -⟩ := hr
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, swVars, r10] at hc1
  rw [pwSrl1 (by omega), pwEq0 (by omega)] at hc1
  omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_4d88_2 : LeafGoal B9057.plan B9057.plan.cuts[322]! (B9057.plan.leaves addr% B9057 + 0x4d88)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, t, hpre, hpc, hcom, hlv, ⟨hip, ht⟩, hsl, ⟨G1, Gc, hG1, hp, hs, hlt⟩, hr⟩ := ip9BF_iff.mp hA
  obtain ⟨h1, -, h3, h4, hl28, -⟩ := ip9_bounds hpre hlv hip
  simp only [Ip9B.regs, RegsAre] at hr
  obtain ⟨r10, r11, r12, r13, r18, -⟩ := hr
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_ptr, swVars, swBase1, r12, r13] at hc0
  rw [pSubC, ip, pAddInt (y := 24 * (pb m D g j + t) + 35) (by omega), ip, add_w_add,
    pBeq (by omega) (by omega)] at hc0
  have s208 : (Sym.init 2 208 8).eval (envSw 11 12 12 11 m mh) = w (pe m D g j) :=
    swSlot hsl (by simp [Ip9B.slots, ip9BS])
  have s384 : (Sym.init 2 384 8).eval (envSw 11 12 12 11 m mh) = w (24 * ia m D g s j) :=
    swSlot hsl (by simp [Ip9B.slots, ip9BS])
  have s224 : (Sym.init 2 224 8).eval (envSw 11 12 12 11 m mh) = pmk m 12 :=
    swSlot hsl (by simp [Ip9B.slots, ip9BS, ip3S, i1B, Lv.slots, lvBase])
  have s240 : (Sym.init 2 240 8).eval (envSw 11 12 12 11 m mh) = ptr m + w 11 :=
    swSlot hsl (by simp [Ip9B.slots, ip9BS, ip3S, i1B, Lv.slots, lvBase])
  have s248 : (Sym.init 2 248 8).eval (envSw 11 12 12 11 m mh) = ptr m :=
    swSlot hsl (by simp [Ip9B.slots, ip9BS, ip3S, i1B, Lv.slots, lvBase])
  have hS := lvSlS hsl (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
  obtain ⟨h208, hwp, h384⟩ := s1WP (L := [(352, _), (184, _), (328, _)]) (by simpa [Ip9B.slots] using hsl) hl28 h4
    (by omega)
  have hw := ipDiff24 m (c := 11)
    (show pb m D g j + t ≤ pb m D g j + (pe m D g j - pb m D g j) / 2 by omega) (by omega)
  refine ⟨by simp, by dsimp only; unfold bQ9; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := pe m D g j - 1 - t) (y := pb m D g j + t) (by rw [r11]; exact pSubC _ _)
    (by rw [r12]; exact pSubC _ _) (by omega) (by omega) (by omega) hs
  rw [swG_revAt _ (by omega) (.inr ⟨by omega, by omega⟩),
    show t + 1 = (pe m D g j - pb m D g j) / 2 by omega, Rotate.revAt_full] at hs'
  have hsl' := slots_frame hfk s1RotFrame hsl
  have g1 : m'.reg (Fin.ofNat 32 1) = w (pe m D g j) := (Rotate.reg_at hm' 1).trans s208
  have g10 : m'.reg (Fin.ofNat 32 10) = ip m (ia m D g s j + 0) + w 11 := by
    rw [Rotate.reg_at hm' 10]; show (Sym.bin .add (.init 2 240 8) (.init 2 384 8)).eval _ = _
    simp only [Sym.eval_bin, BinOp.eval, s240, s384, ip, add_w_add]
    exact pw_congr (by omega)
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (ia m D g s j + (pe m D g j - ia m D g s j) / 2) + w 11 := by
    rw [Rotate.reg_at hm' 11]
    show (Sym.bin .add (.bin .add (.init 2 240 8) (.init 2 384 8)) (.bin .sub
      (.bin .sll (.bin .srl (.var 10) (.lit 1)) (.lit 5))
      (.bin .sll (.bin .srl (.var 10) (.lit 1)) (.lit 3)))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_lit, Sym.eval_var, BinOp.eval, swVars, r10, s240, s384]
    rw [pwSrl1 (by omega), w24 _ (by omega), add_w_add, add_w_add, ip, add_w_add]
    exact pw_congr (by omega)
  have g18 : m'.reg (Fin.ofNat 32 18) = ip m (pe m D g j - 1 - 0) + w 12 := by
    rw [Rotate.reg_at hm' 18]; show (Sym.bin .add (.init 2 224 8) (.var 18)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, swVars, s224, r18]
    rw [pmk_add (by decide) (by omega), ip, add_w_add]; exact pw_congr (by omega)
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := (Rotate.reg_at hm' 27).trans s248
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip9BF_iff.mpr ⟨g, D, j, s, 0, hpre, he, hcom', hlv, ⟨hip, by omega⟩, hsl',
      ⟨G1, Gc, hG1, hp, by dsimp only; rw [Rotate.revAt_zero]; exact hs', hlt⟩, ?_⟩
    simp only [Ip9B.regs, RegsAre]
    exact ⟨g1, g10, g11, g18, g27, trivial⟩
  · have hS' := lvSlS hsl' (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
    obtain ⟨h208', hwp', h384'⟩ := s1WP (L := [(352, _), (184, _), (328, _)]) (by simpa [Ip9B.slots] using hsl')
      hl28 h4 (by omega)
    have hw' := ipDiff24 m (c := 11)
      (show ia m D g s j + 0 ≤ ia m D g s j + (pe m D g j - ia m D g s j) / 2 by omega) (by omega)
    have r10' : mh.reg 10 = w (pe m D g j - ia m D g s j) := r10
    unfold bQ9 wR bI0; dsimp only
    rw [hS, hS', h208, h208', h384, h384', g11, g10, r10', r13, r12, hw, hw',
      C10553.w_toNat (x := pe m D g j - ia m D g s j) (by omega)]
    omega

end ZesuExec.Fn.SortBlock.C9057
