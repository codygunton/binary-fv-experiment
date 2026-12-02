import ZesuExec.Fn.SortBlock.C9057.Ip1Leaves9

/-!
# `sort.block.block__anon_9057`: the pair loop's head into the pair's body (S28, P3; plan 314, 316)

`B9057+0x4a00` → `B9057+0x4ab4` (`b0`): the iterator advanced over the pair (`A.end = pb`, `B.end = pe`,
`numerator` after the pair and its flag stored in slots 232/216, as `C10553/Ip3LeavesA.lean`'s
`ihead_words`), `A.start = pa` (pair `j > 0`) or `pa + count = F` (pair 0, `pull[0]` taken out).
At `B9057+0x4ab4`, `pull[1]`'s arms with `pull[1].from ≠ pull[1].to` are infeasible (`pull[1] = 0`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR w_ult w_add pa pb pe pn0 pnn pfl)

set_option maxRecDepth 8000

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

/-- The head's symbolic words (`ra = pa`, `a1 = pn0`, `a5 = D`, slots 128/112): `numerator +
numerator_step` and its flag, `A.end`, `numerator` after `A` plus the step, its flag, `B.end`. -/
def hqN1 : Sym := .bin .add (.var 11) (.init 0 128 8)
def hqC1 : Sym := .bin .sltu hqN1 (.var 15)
def hqS10 : Sym := .bin .add (.bin .add (.var 1) (.init 0 112 8)) (.bin .xor hqC1 (.lit 1))
def hqS5 : Sym := .bin .sub (.bin .add hqN1 (.init 0 128 8))
  (.bin .and (.bin .add hqC1 (.lit 18446744073709551615)) (.var 15))
def hqS7 : Sym := .bin .sltu hqS5 (.var 15)
def hqS6 : Sym := .bin .add (.bin .add hqS10 (.init 0 112 8)) (.bin .xor hqS7 (.lit 1))
/-- The head's stores into the body (newest first). -/
def hqHW : List Write := [⟨0, 216, 8, hqS7⟩, ⟨0, 232, 8, hqS5⟩]

section
variable {m mh m' : Machine} {g D j s : Nat} {ss : SState}

theorem qhead_words (hpre : Pre cfg m) (hlv : LvOk m g D) (hj : 2 * j * g < D)
    {L : List (Nat × Word)} (hsl : SlotsAre mh (frame cfg m) L)
    (h128 : (128, w (lR m D g)) ∈ L) (h112 : (112, w (lS m D g)) ∈ L)
    (hh : RegsAre mh (IpH9.regs m g D j s .head)) :
    hqS10.eval (envF cfg m mh) = w (pb m D g j) ∧ hqS5.eval (envF cfg m mh) = w (pnn m D g j) ∧
      hqS7.eval (envF cfg m mh) = pfl m D g j ∧ hqS6.eval (envF cfg m mh) = w (pe m D g j) := by
  simp only [IpH9.regs, RegsAre] at hh
  obtain ⟨r1, r11, r15, -⟩ := hh
  have s128 := lvSlot hsl h128
  have s112 := lvSlot hsl h112
  have hl28 := lvLen hpre
  have hD := hlv.1
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; omega
  have hn0 : pn0 m D g j < D := numAt_lt hD _
  have hlR : lR m D g < D := numAt_lt hD _
  have hb := C10553.lS_bounds hlv
  obtain ⟨hab, hbe, hel, -⟩ := C10553.pair_bounds hlv hj
  obtain ⟨e1, -, e3, -⟩ := C10553.pair_succ (m := m) (g := g) (j := j) hD
  have hnn : pnn m D g j < 2 * D := by
    have := numAt_lt (R := C10553.sR m D) hD ((2 * j + 1) * g); simp only [pnn]; omega
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 : hqC1.eval (envF cfg m mh) = w (if pn0 m D g j + lR m D g < D then 1 else 0) := by
    simp only [hqC1, hqN1, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 11 (by decide), v 15 (by decide),
      s128, r11, r15, w_add]
    exact C10553.w_sltu (by omega) (by omega)
  have s10 : hqS10.eval (envF cfg m mh) = w (pb m D g j) := by
    simp only [hqS10, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, c1, v 1 (by decide),
      s112, r1, C10553.w_flip, w_add, e1]
  have s5 : hqS5.eval (envF cfg m mh) = w (pnn m D g j) := by
    simp only [hqS5, hqN1, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, c1, v 11 (by decide),
      v 15 (by decide), s128, r11, r15, w_add]
    rw [C10553.w_subcarry _ (by omega) (by omega) (fun h => by omega)]
    have := (C10553.pair_succ (m := m) (g := g) (j := j) hD).2.1
    simp only [pnn, this]
    by_cases h : pn0 m D g j + lR m D g < D <;> simp only [h, if_true, if_false] <;> congr 1 <;> omega
  have s7 : hqS7.eval (envF cfg m mh) = pfl m D g j := by
    simp only [hqS7, Sym.eval_bin, Sym.eval_var, BinOp.eval, s5, v 15 (by decide), r15,
      w_ult (show pnn m D g j < 2 ^ 64 by omega) (show D < 2 ^ 64 by omega), pfl]
    by_cases h : pnn m D g j < D <;> simp [h]
  have s6 : hqS6.eval (envF cfg m mh) = w (pe m D g j) := by
    simp only [hqS6, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, s10, s7, s112, pfl]
    rw [show (if pnn m D g j < D then (1 : Word) else 0) = w (if pnn m D g j < D then 1 else 0) by
      by_cases h : pnn m D g j < D <;> simp [h], C10553.w_flip, w_add, w_add, e3]
  exact ⟨s10, s5, s7, s6⟩

theorem qb_slots (hm : Match (envF cfg m mh) ss m') (hr : ss.regions.length = 1) (hw : ss.mem = hqHW)
    (hsl : SlotsAre mh (frame cfg m) (ip3S m g D s ++ IpH9.slots m g D j .head))
    (w5 : hqS5.eval (envF cfg m mh) = w (pnn m D g j)) (w7 : hqS7.eval (envF cfg m mh) = pfl m D g j) :
    SlotsAre m' (frame cfg m) (ip3S m g D s ++ IpH9.slots m g D j .b0) :=
  SlotsAre.append (lvSlotsKeep hm (by omega) (by rw [hw]; try rfl) hsl.left)
    ⟨lvU64Val hm (by omega) (by rw [hw]; try rfl) (by decide) w5,
      lvU64Val hm (by omega) (by rw [hw]; try rfl) (by decide) w7, trivial⟩

/-- Pair `j > 0` starts at `4` or later. -/
theorem q_pa_pos (hlv : LvOk m g D) (hj : 2 * j * g < D) (h0 : j ≠ 0) : 4 ≤ pa m D g j := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hj' : 2 * j' * g < D := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hj
  obtain ⟨h1, h2, -, -⟩ := C10553.pair_bounds (j := j') hlv hj'
  rw [C10553.pa_succ]; omega

theorem q_pa0 : pa m D g 0 = 0 := by simp [pa, lv, decAt_zero]

end

/-! ## `B9057+0x4a00` → `B9057+0x4ab4` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_4a00_0 : LeafGoal B9057.plan B9057.plan.cuts[314]! (B9057.plan.leaves addr% B9057 + 0x4a00)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, hpre, hpc, hcom, hlv, hip, hsl, hit, hr⟩ := ih9F_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨hab, hbe, hel, -⟩ := C10553.pair_bounds hlv hip.2.2
  obtain ⟨w10, w5, w7, w6⟩ := qhead_words hpre hlv hip.2.2 hsl
    (by simp [ip3S, i1B, Lv.slots, lvBase, IpH9.slots]) (by simp [ip3S, i1B, IpH9.slots]) hr
  have hr' := hr
  simp only [IpH9.regs, RegsAre] at hr'
  obtain ⟨r1, -, -, r27, -⟩ := hr'
  have s12704 := lvSlot hsl (off := 12704) (v := w 0) (by simp [ip3S, ipPull, IpH9.slots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, envF_vars cfg m mh 1 (by decide), r1, s12704] at hc0
  have hj0 : j ≠ 0 := by
    rintro rfl; rw [q_pa0] at hc0; exact absurd hc0 (by decide)
  have hS := lvSlS hsl (by simp [ip3S, i1B, IpH9.slots]) hlv hl28
  refine ⟨by simp, by dsimp only; unfold bPq; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := qb_slots hm' rfl rfl hsl w5 w7
  have g1 : m'.reg (Fin.ofNat 32 1) = w (pe m D g j) := by rd hm' 1; exact w6
  have g9 : m'.reg (Fin.ofNat 32 9) = w (pe m D g j) := by rd hm' 9; exact w6
  have g10 : m'.reg (Fin.ofNat 32 10) = w (pa m D g j) := by
    rd hm' 10; simp only [Sym.eval_var, envF_vars cfg m mh 1 (by decide), r1]
  have g19 : m'.reg (Fin.ofNat 32 19) = w (ia m D g s j) := by
    rd hm' 19; simp only [Sym.eval_var, envF_vars cfg m mh 1 (by decide), r1, ia, if_neg hj0]
  have g22 : m'.reg (Fin.ofNat 32 22) = w (pb m D g j) := by rd hm' 22; exact w10
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27
  have hS' := lvSlS hsl' (by simp [ip3S, i1B, IpH9.slots]) hlv hl28
  obtain ⟨G1, Gc, h1, h2, h3⟩ := hit
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ih9F_iff.mpr ⟨g, D, j, s, hpre, he, hst.1, hlv, hip, hsl', ⟨G1, Gc, h1, h2, h3.keep hst.2⟩,
      g1, g9, g10, g19, g22, g27, trivial⟩
  · unfold bPb bPq bI0
    rw [hS, hS', g10, show mh.reg 1 = mh.reg (Fin.ofNat 32 1) from rfl, r1]
    simp only [w, BitVec.toNat_ofNat]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_4a00_5 : LeafGoal B9057.plan B9057.plan.cuts[314]! (B9057.plan.leaves addr% B9057 + 0x4a00)[5]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, hpre, hpc, hcom, hlv, hip, hsl, hit, hr⟩ := ih9F_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨hab, hbe, hel, -⟩ := C10553.pair_bounds hlv hip.2.2
  obtain ⟨w10, w5, w7, w6⟩ := qhead_words hpre hlv hip.2.2 hsl
    (by simp [ip3S, i1B, Lv.slots, lvBase, IpH9.slots]) (by simp [ip3S, i1B, IpH9.slots]) hr
  have hr' := hr
  simp only [IpH9.regs, RegsAre] at hr'
  obtain ⟨r1, -, -, r27, -⟩ := hr'
  obtain ⟨h21, hB2, h2B, hFdef, hBF, hFL, hLn, -, hss⟩ := i2_sizes hpre hlv hip.1 hip.2.1
  have s12704 := lvSlot hsl (off := 12704) (v := w 0) (by simp [ip3S, ipPull, IpH9.slots])
  have s12696 := lvSlot hsl (off := 12696) (v := w (iF m D g s)) (by simp [ip3S, ipPull, IpH9.slots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, envF_vars cfg m mh 1 (by decide), r1, s12704] at hc0
  have hj0 : j = 0 := by
    refine Decidable.byContradiction fun h0 => ?_
    have := q_pa_pos hlv hip.2.2 h0
    have h := congrArg BitVec.toNat (beq_iff_eq.mp hc0)
    rw [C10553.w_toNat (by omega), C10553.w_toNat (by omega)] at h
    omega
  subst hj0
  have hS := lvSlS hsl (by simp [ip3S, i1B, IpH9.slots]) hlv hl28
  refine ⟨by simp, by dsimp only; unfold bPq; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := qb_slots hm' rfl rfl hsl w5 w7
  have g1 : m'.reg (Fin.ofNat 32 1) = w (pe m D g 0) := by rd hm' 1; exact w6
  have g9 : m'.reg (Fin.ofNat 32 9) = w (pe m D g 0) := by rd hm' 9; exact w6
  have g10 : m'.reg (Fin.ofNat 32 10) = w (pa m D g 0) := by
    rd hm' 10; simp only [Sym.eval_var, envF_vars cfg m mh 1 (by decide), r1]
  have g19 : m'.reg (Fin.ofNat 32 19) = w (ia m D g s 0) := by
    rd hm' 19
    rw [show ia m D g s 0 = iF m D g s from if_pos rfl]
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, envF_vars cfg m mh 1 (by decide), r1, s12696, q_pa0]
    rw [w_add, Nat.add_zero]
  have g22 : m'.reg (Fin.ofNat 32 22) = w (pb m D g 0) := by rd hm' 22; exact w10
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27
  have hS' := lvSlS hsl' (by simp [ip3S, i1B, IpH9.slots]) hlv hl28
  obtain ⟨G1, Gc, h1, h2, h3⟩ := hit
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ih9F_iff.mpr ⟨g, D, 0, s, hpre, he, hst.1, hlv, hip, hsl', ⟨G1, Gc, h1, h2, h3.keep hst.2⟩,
      g1, g9, g10, g19, g22, g27, trivial⟩
  · unfold bPb bPq bI0
    rw [hS, hS', g10, show mh.reg 1 = mh.reg (Fin.ofNat 32 1) from rfl, r1]
    simp only [w, BitVec.toNat_ofNat]
    omega

/-! ## `B9057+0x4ab4`: `pull[1]`'s infeasible arms (`pull[1].from = to = 0`) -/

theorem qb_pull1 {pc : Nat} {m mh : Machine} (hA : (ih9F pc .b0).A m mh) :
    (Sym.init 0 12720 8).eval (envF cfg m mh) = w 0 ∧ (Sym.init 0 12728 8).eval (envF cfg m mh) = w 0 := by
  obtain ⟨g, D, j, s, -, -, -, -, -, hsl, -, -⟩ := ih9F_iff.mp hA
  exact ⟨lvSlot hsl (by simp [ip3S, ipPull, IpH9.slots]), lvSlot hsl (by simp [ip3S, ipPull, IpH9.slots])⟩

theorem B9057.leaf_4ab4_2 : LeafGoal B9057.plan B9057.plan.cuts[316]! (B9057.plan.leaves addr% B9057 + 0x4ab4)[2]! := by
  -- infeasible (arithmetic): `pull[1].from < pull[1].to` with both `0`
  leaf_intro
  intro m mh hA hc
  obtain ⟨p0, p1⟩ := qb_pull1 hA
  have c := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, p0, p1] at c
  exact absurd c (by decide)

theorem B9057.leaf_4ab4_3 : LeafGoal B9057.plan B9057.plan.cuts[316]! (B9057.plan.leaves addr% B9057 + 0x4ab4)[3]! := by
  -- infeasible (arithmetic): `pull[1].from < pull[1].to` with both `0`
  leaf_intro
  intro m mh hA hc
  obtain ⟨p0, p1⟩ := qb_pull1 hA
  have c := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, p0, p1] at c
  exact absurd c (by decide)

theorem B9057.leaf_4ab4_4 : LeafGoal B9057.plan B9057.plan.cuts[316]! (B9057.plan.leaves addr% B9057 + 0x4ab4)[4]! := by
  -- infeasible (arithmetic): `pull[1].to < pull[1].from` with both `0`
  leaf_intro
  intro m mh hA hc
  obtain ⟨p0, p1⟩ := qb_pull1 hA
  have c := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, p0, p1] at c
  exact absurd c (by decide)

theorem B9057.leaf_4ab4_5 : LeafGoal B9057.plan B9057.plan.cuts[316]! (B9057.plan.leaves addr% B9057 + 0x4ab4)[5]! := by
  -- infeasible (arithmetic): `pull[1].to < pull[1].from` with both `0`
  leaf_intro
  intro m mh hA hc
  obtain ⟨p0, p1⟩ := qb_pull1 hA
  have c := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, p0, p1] at c
  exact absurd c (by decide)

end ZesuExec.Fn.SortBlock.C9057
