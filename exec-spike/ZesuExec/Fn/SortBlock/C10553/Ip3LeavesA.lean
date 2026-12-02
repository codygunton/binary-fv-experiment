import ZesuExec.Fn.SortBlock.C10553.Ip4LeavesA
import ZesuExec.Fn.SortBlock.IpRollDrop
import ZesuExec.Fn.SortBlock.C10553.IpPairOk

/-!
# `sort.block.block__anon_10553`: the pair loop head, tagging, leaves (S28, P3; plan 365–372)
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy Inv MergeOf Sorted)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

/-! ## Helpers -/

section
variable {m mh : Machine} {g D j s : Nat}

/-- `find < decimal_step`. -/
theorem iF_lt_lS (hL : 512 ≤ lS m D g) (hs : IsSqrt (lS m D g) s) : iF m D g s < lS m D g := by
  have h22 := sqrt_ge hs hL
  have hd := div_sqrt_le hs (by omega)
  have : 3 * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
  have := hs.1
  show ipFind (lS m D g) s < lS m D g
  unfold ipFind ipBuf; split <;> omega

/-- `find ≥ 2`. -/
theorem two_le_iF (hL : 512 ≤ lS m D g) (hs : IsSqrt (lS m D g) s) : 2 ≤ iF m D g s := by
  have h22 := sqrt_ge hs hL
  have : s ≤ lS m D g / s := (Nat.le_div_iff_mul_le (by omega)).2 hs.1
  show 2 ≤ ipFind (lS m D g) s
  unfold ipFind ipBuf; split <;> omega

/-- A pair after the first starts at `4` or later. -/
theorem pa_pos (hlv : LvOk m g D) (hj : 2 * j * g < D) (h0 : j ≠ 0) : 4 ≤ pa m D g j := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hj' : 2 * j' * g < D := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hj
  obtain ⟨h1, h2, -, -⟩ := pair_bounds (j := j') hlv hj'
  rw [pa_succ]; omega

end

/-- The head's symbolic words (`ihF .head`: `t2 = pa`, `a0 = pn0`, `a5 = D`, slots 264/280):
`numerator + numerator_step` and its flag, `A.end` (`s6`), `numerator` after `A` plus the step
(`t3`), its flag (`t4`), `B.end` (`t2`, `s8`). -/
def hN1 : Sym := .bin .add (.var 10) (.init 0 264 8)
def hC1 : Sym := .bin .sltu hN1 (.var 15)
def hS10 : Sym := .bin .add (.bin .add (.var 7) (.init 0 280 8)) (.bin .xor hC1 (.lit 1))
def hS5 : Sym := .bin .sub (.bin .add hN1 (.init 0 264 8))
  (.bin .and (.bin .add hC1 (.lit 18446744073709551615)) (.var 15))
def hS7 : Sym := .bin .sltu hS5 (.var 15)
def hS6 : Sym := .bin .add (.bin .add hS10 (.init 0 280 8)) (.bin .xor hS7 (.lit 1))
/-- `numerator` after the pair (`add0`: `t3 - ((t4 - 1) & D)`). -/
def hN2 : Sym := .bin .sub (.var 28) (.bin .and (.bin .add (.var 29) (.lit 18446744073709551615)) (.init 0 272 8))

section
variable {m mh : Machine} {g D j s : Nat}

theorem ihead_words (hpre : Pre cfg m) (hlv : LvOk m g D) (hj : 2 * j * g < D)
    {L : List (Nat × Word)} (hsl : SlotsAre mh (frame cfg m) L)
    (h264 : (264, w (lR m D g)) ∈ L) (h280 : (280, w (lS m D g)) ∈ L)
    (hh : RegsAre mh (IpH.regs m g D j .head)) :
    hS10.eval (envF cfg m mh) = w (pb m D g j) ∧ hS5.eval (envF cfg m mh) = w (pnn m D g j) ∧
      hS7.eval (envF cfg m mh) = pfl m D g j ∧ hS6.eval (envF cfg m mh) = w (pe m D g j) := by
  simp only [IpH.regs, RegsAre] at hh
  obtain ⟨r7, r10, r15, -⟩ := hh
  have s264 := slot_init hsl h264
  have s280 := slot_init hsl h280
  have hl26 := len_lt hpre
  have hD := hlv.1
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; omega
  have hn0 : pn0 m D g j < D := numAt_lt hD _
  have hlR : lR m D g < D := numAt_lt hD _
  have hb := lS_bounds hlv
  obtain ⟨hab, hbe, hel, -⟩ := pair_bounds hlv hj
  obtain ⟨e1, -, e3, -⟩ := pair_succ (m := m) (g := g) (j := j) hD
  have hnn : pnn m D g j < 2 * D := by
    have := numAt_lt (R := sR m D) hD ((2 * j + 1) * g); simp only [pnn]; omega
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 : hC1.eval (envF cfg m mh) = w (if pn0 m D g j + lR m D g < D then 1 else 0) := by
    simp only [hC1, hN1, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 10 (by decide), v 15 (by decide),
      s264, r10, r15, w_add]
    exact w_sltu (by omega) (by omega)
  have s10 : hS10.eval (envF cfg m mh) = w (pb m D g j) := by
    simp only [hS10, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, c1, v 7 (by decide),
      s280, r7, w_flip, w_add, e1]
  have s5 : hS5.eval (envF cfg m mh) = w (pnn m D g j) := by
    simp only [hS5, hN1, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, c1, v 10 (by decide),
      v 15 (by decide), s264, r10, r15, w_add]
    rw [w_subcarry _ (by omega) (by omega) (fun h => by omega)]
    have := (pair_succ (m := m) (g := g) (j := j) hD).2.1
    simp only [pnn, this]
    by_cases h : pn0 m D g j + lR m D g < D <;> simp only [h, if_true, if_false] <;> congr 1 <;> omega
  have s7 : hS7.eval (envF cfg m mh) = pfl m D g j := by
    simp only [hS7, Sym.eval_bin, Sym.eval_var, BinOp.eval, s5, v 15 (by decide), r15,
      w_ult (show pnn m D g j < 2 ^ 64 by omega) (show D < 2 ^ 64 by omega), pfl]
    by_cases h : pnn m D g j < D <;> simp [h]
  have s6 : hS6.eval (envF cfg m mh) = w (pe m D g j) := by
    simp only [hS6, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, s10, s7, s280, pfl]
    rw [show (if pnn m D g j < D then (1 : Word) else 0) = w (if pnn m D g j < D then 1 else 0) by
      by_cases h : pnn m D g j < D <;> simp [h], w_flip, w_add, w_add, e3]
  exact ⟨s10, s5, s7, s6⟩

/-- `numerator` after the pair, from `t3`, `t4` and slot 272. -/
theorem hN2_word (hlv : LvOk m g D) (hl : len m < 2 ^ 26)
    (r28 : mh.reg (Fin.ofNat 32 28) = w (pnn m D g j)) (r29 : mh.reg (Fin.ofNat 32 29) = pfl m D g j)
    (s272 : (Sym.init 0 272 8).eval (envF cfg m mh) = w D) :
    hN2.eval (envF cfg m mh) = w (pn0 m D g (j + 1)) := by
  have hD := hlv.1
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; omega
  have hnn : pnn m D g j < 2 * D := by
    have := numAt_lt (R := sR m D) hD ((2 * j + 1) * g); have := numAt_lt (R := sR m D) hD g
    simp only [pnn, lR] at *; omega
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  simp only [hN2, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 28 (by decide),
    v 29 (by decide), r28, r29, s272, pfl]
  rw [show (if pnn m D g j < D then (1 : Word) else 0) = w (if pnn m D g j < D then 1 else 0) by
    by_cases h : pnn m D g j < D <;> simp [h], w_add,
    w_subcarry _ (by omega) (by omega) (fun h => by omega), pn0_succ, (pair_succ (m := m) (g := g) (j := j) hD).2.2.2]
  by_cases h : pnn m D g j < D <;> simp only [h, if_true, if_false] <;> congr 1 <;> omega

end

/-! ## `B10553+0x3edc` (after the rotation) → `B10553+0x3f00` -/

theorem B10553.leaf_3edc_0 : LeafGoal B10553.plan B10553.plan.cuts[365]! (B10553.plan.leaves addr% B10553 + 0x3edc)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, hpre, hpc, hcom, hlv, hip, hsl, hit, hb, hr⟩ := ihF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, -⟩ := pair_bounds hlv hip.2.2
  have hS := slS_eq hsl (by simp [ipSlots]) hlv hl26
  have h192 : MergeInPlace.u64 mh (frame cfg m) 192 = pe m D g j := by
    rw [MergeInPlace.u64_frame (v := w (pe m D g j)) (SlotsAre.get hsl (by simp [IpH.slots]))]
    simp only [w, BitVec.toNat_ofNat]; omega
  refine ⟨by simp, by dsimp only; simp only [bIr]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkb := regs_run_keep hm' (by rfl) hb
  have g7 : m'.reg (Fin.ofNat 32 7) = w (pe m D g j) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 7]; exact slot_init hsl (by simp [IpH.slots])
  have g28 : m'.reg (Fin.ofNat 32 28) = w (pnn m D g j) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 28]; exact slot_init hsl (by simp [IpH.slots])
  have g29 : m'.reg (Fin.ofNat 32 29) = pfl m D g j := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 29]; exact slot_init hsl (by simp [IpH.slots])
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ihF_iff.mpr ⟨g, D, j, s, hpre, he, hst.1, hlv, hip, ?_, ?_, hkb, ?_⟩
    · show SlotsAre _ _ (ipSlots m g D s ++ ipPull m g D s ++ [])
      rw [List.append_nil]; exact SlotsAre.left hsl'
    · obtain ⟨G1, Gc, h1, h2, h3⟩ := hit; exact ⟨G1, Gc, h1, h2, h3.keep hst.2⟩
    · simp only [IpH.regs, RegsAre]; exact ⟨g7, g28, g29, trivial⟩
  · have hS' := slS_eq hsl' (by simp [ipSlots]) hlv hl26
    simp only [bIh, bIr, bI0]
    rw [hS, hS', h192, show m'.reg 7 = m'.reg (Fin.ofNat 32 7) from rfl, g7]
    simp only [w, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega

/-! ## `B10553+0x3f00` (pair done) → the next pair's head -/

theorem B10553.leaf_3f00_0 : LeafGoal B10553.plan B10553.plan.cuts[366]! (B10553.plan.leaves addr% B10553 + 0x3f00)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, hpre, hpc, hcom, hlv, hip, hsl, hit, hb, hr⟩ := ihF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, -⟩ := pair_bounds hlv hip.2.2
  have hr' := hr
  simp only [IpH.regs, RegsAre] at hr'
  obtain ⟨r7, r28, r29, -⟩ := hr'
  have s232 := slot_init hsl (off := 232) (v := w (len m)) (by simp [ipSlots, lvSlots])
  have s272 := slot_init hsl (off := 272) (v := w D) (by simp [ipSlots, lvSlots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, envF_vars cfg m mh 7 (by decide), r7, s232] at hc0
  have hlt : pe m D g j < len m := by
    rw [w_ult (by omega) (by omega)] at hc0; simpa using hc0
  have hj' := pair_next hlv hlt
  have hS := slS_eq hsl (by simp [ipSlots]) hlv hl26
  refine ⟨by simp, by dsimp only; simp only [bIh]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkb := regs_run_keep hm' (by rfl) hb
  have g7 : m'.reg (Fin.ofNat 32 7) = w (pe m D g j) := (ZesuExec.Fn.Rotate.reg_at hm' 7).trans r7
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ihF_iff.mpr ⟨g, D, j + 1, s, hpre, he, hst.1, hlv, ⟨hip.1, hip.2.1, hj'⟩, hsl', ?_, hkb, ?_⟩
    · obtain ⟨G1, Gc, h1, h2, h3⟩ := hit; exact ⟨G1, Gc, h1, h2, h3.keep hst.2⟩
    · simp only [IpH.regs, RegsAre, pa_succ]
      refine ⟨g7, ?_, ?_, trivial⟩
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 10]; exact hN2_word hlv hl26 r28 r29 s272
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 15]; exact s272
  · have hS' := slS_eq hsl' (by simp [ipSlots]) hlv hl26
    simp only [bIh, bI0]
    rw [hS, hS', show m'.reg 7 = m'.reg (Fin.ofNat 32 7) from rfl, g7,
      show mh.reg 7 = mh.reg (Fin.ofNat 32 7) from rfl, r7]
    omega

/-! ## The head `B10553+0x3f2c`: infeasible leaves -/

theorem B10553.leaf_3f2c_1 : LeafGoal B10553.plan B10553.plan.cuts[367]! (B10553.plan.leaves addr% B10553 + 0x3f2c)[1]! := by
  -- infeasible (arithmetic)
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, hpre, hpc, hcom, hlv, hip, hsl, hit, hb, hr⟩ := ihF_iff.mp hA
  have hl26 := len_lt hpre
  have hF2 := two_le_iF hip.1 hip.2.1
  have hFl := iF_lt_lS hip.1 hip.2.1
  have hb' := lS_bounds hlv
  have s80 := slot_init hsl (off := 80) (v := w 0) (by simp [ipSlots])
  have s88 := slot_init hsl (off := 88) (v := w (iF m D g s - 1)) (by simp [ipSlots])
  have c := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exfalso
  simp only [SBool.eval, s80, s88] at c
  rw [w_ult (by omega) (by omega)] at c
  simp at c; omega

theorem B10553.leaf_3f2c_2 : LeafGoal B10553.plan B10553.plan.cuts[367]! (B10553.plan.leaves addr% B10553 + 0x3f2c)[2]! := by
  -- infeasible (arithmetic)
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, hpre, hpc, hcom, hlv, hip, hsl, hit, hb, hr⟩ := ihF_iff.mp hA
  have s80 := slot_init hsl (off := 80) (v := w 0) (by simp [ipSlots])
  have s88 := slot_init hsl (off := 88) (v := w (iF m D g s - 1)) (by simp [ipSlots])
  have c := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exfalso
  simp only [SBool.eval] at c
  rw [s88, s80] at c; simp [BitVec.ult] at c

theorem B10553.leaf_3f2c_3 : LeafGoal B10553.plan B10553.plan.cuts[367]! (B10553.plan.leaves addr% B10553 + 0x3f2c)[3]! := by
  -- infeasible (arithmetic)
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, hpre, hpc, hcom, hlv, hip, hsl, hit, hb, hr⟩ := ihF_iff.mp hA
  have s80 := slot_init hsl (off := 80) (v := w 0) (by simp [ipSlots])
  have s88 := slot_init hsl (off := 88) (v := w (iF m D g s - 1)) (by simp [ipSlots])
  have c := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exfalso
  simp only [SBool.eval] at c
  rw [s88, s80] at c; simp [BitVec.ult] at c

/-! ## `B10553+0x3f00` → P4 (`B.end ≥ len`: every pair merged) -/

section
variable {m mh : Machine} {g D j s : Nat}

/-- `buffer2`'s length is `F − bs` (both `0` when `s ≤ 512`). -/
theorem b2_len : b2s m D g s ≤ b2e m D g s ∧ b2e m D g s - b2s m D g s = iN m D g s ∧
    (2 ≤ iN m D g s → b2s m D g s = iBs m D g s) ∧ b2e m D g s ≤ iF4 m D g s ∧
    iN m D g s ≤ iF4 m D g s := by
  simp only [b2s, b2e, iN, iF4, iBs, ipFind]; split <;> omega

/-- The facts at `add0` when `B.end ≥ len`: the pair loop's end (`IpEnd`), P4's slots. -/
theorem add0_end (hpre : Pre cfg m) (hlv : LvOk m g D) (hip : IpOk m g D s j)
    (hit : IpIt m mh g D s (j + 1)) (hge : len m ≤ pe m D g j) :
    ∃ G1 Gc, IpEnd m D g s G1 Gc ∧ SliceIs cfg.E (len m) (ptr m) mh Gc := by
  obtain ⟨G1, Gc, h1, h2, h3⟩ := hit
  exact ⟨G1, Gc, ⟨j + 1, h1, h2, by omega, pair_last hlv hge⟩, h3⟩

theorem ip4_sub : ∀ p ∈ ip4Base m g D s, p ∈ ipSlots m g D s ++ ipPull m g D s ++ ([] : List (Nat × Word)) := by
  intro p hp
  simp only [ip4Base, ip4Pull, lvSlots, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  simp only [ipSlots, ipPull, lvSlots, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false]
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

end

theorem B10553.leaf_3f00_1 : LeafGoal B10553.plan B10553.plan.cuts[366]! (B10553.plan.leaves addr% B10553 + 0x3f00)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, hpre, hpc, hcom, hlv, hip, hsl, hit, hb, hr⟩ := ihF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, -⟩ := pair_bounds hlv hip.2.2
  have hip4 : Ip4Ok m g D s := ⟨hip.1, hip.2.1⟩
  have hz := ip_sizes hpre hlv hip4
  have hr' := hr
  simp only [IpH.regs, RegsAre] at hr'
  obtain ⟨r7, r28, r29, -⟩ := hr'
  have s232 := slot_init hsl (off := 232) (v := w (len m)) (by simp [ipSlots, lvSlots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, envF_vars cfg m mh 7 (by decide), r7, s232] at hc0
  have hge : len m ≤ pe m D g j := by
    rw [w_ult (by omega) (by omega)] at hc0; simpa using hc0
  have hS := slS_eq hsl (by simp [ipSlots]) hlv hl26
  have hn := b2_len (m := m) (D := D) (g := g) (s := s)
  have s216 := slot_init hsl (off := 216) (v := w (b2s m D g s)) (by simp [ipSlots])
  have s256 := slot_init hsl (off := 256) (v := w (b2e m D g s)) (by simp [ipSlots])
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s216, s256] at hc1
  rw [w_sub hn.1 (by omega), hn.2.1] at hc1
  have hn2 : iN m D g s < 2 := by
    simp only [w, BitVec.ult, BitVec.toNat_ofNat] at hc1
    rw [Nat.mod_eq_of_lt (show iN m D g s < 2 ^ 64 by omega)] at hc1; simpa using hc1
  obtain ⟨G1, Gc, hend, hsI⟩ := add0_end hpre hlv hip hit hge
  have hBR := bBR_of (ph := .rd0) (a := 0) (b := 0) (slots_sub hsl ip4_sub) hpre hlv hip4
  refine ⟨by simp, by dsimp only; simp only [bIh]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hsl4 : SlotsAre m' (frame cfg m) (Ip4.slots m g D s 0 0 .rd0) := slots_sub hsl' ip4_sub
  have hBR' := bBR_of hsl4 hpre hlv hip4
  have hkb := regs_run_keep hm' (by rfl) hb
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, 0, 0, 0, 0, 0, hpre, he, hst.1, hlv, hip4, hsl4,
      ⟨Gc, ins_end hpre hlv hip4 hend (insAt_le_one (by omega) (Nat.le_refl _)), hsI.keep hst.2⟩,
      regs_sub hkb (by simp [ipBase, pwBase]), trivial⟩
  · simp only [bI4, bIh, bI0]
    rw [hBR'.1, hBR'.2, hS, show mh.reg 7 = mh.reg (Fin.ofNat 32 7) from rfl, r7]
    simp only [w, BitVec.toNat_ofNat]
    have : iE m D g ≤ len m := iE_le' hlv
    omega

theorem B10553.leaf_3f00_2 : LeafGoal B10553.plan B10553.plan.cuts[366]! (B10553.plan.leaves addr% B10553 + 0x3f00)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, hpre, hpc, hcom, hlv, hip, hsl, hit, hb, hr⟩ := ihF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, -⟩ := pair_bounds hlv hip.2.2
  have hip4 : Ip4Ok m g D s := ⟨hip.1, hip.2.1⟩
  have hz := ip_sizes hpre hlv hip4
  have hr' := hr
  simp only [IpH.regs, RegsAre] at hr'
  obtain ⟨r7, r28, r29, -⟩ := hr'
  have s232 := slot_init hsl (off := 232) (v := w (len m)) (by simp [ipSlots, lvSlots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, envF_vars cfg m mh 7 (by decide), r7, s232] at hc0
  have hge : len m ≤ pe m D g j := by
    rw [w_ult (by omega) (by omega)] at hc0; simpa using hc0
  have hS := slS_eq hsl (by simp [ipSlots]) hlv hl26
  have hn := b2_len (m := m) (D := D) (g := g) (s := s)
  have s216 := slot_init hsl (off := 216) (v := w (b2s m D g s)) (by simp [ipSlots])
  have s256 := slot_init hsl (off := 256) (v := w (b2e m D g s)) (by simp [ipSlots])
  have s368 := slot_init hsl (off := 368) (v := ip m (b2s m D g s)) (by simp [ipSlots])
  have e19 : (Sym.bin .sub (.init 0 256 8) (.init 0 216 8)).eval (envF cfg m mh) = w (iN m D g s) := by
    simp only [Sym.eval_bin, BinOp.eval, s216, s256]; rw [w_sub hn.1 (by omega), hn.2.1]
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval] at hc1
  rw [e19] at hc1
  have hn2 : 2 ≤ iN m D g s := by
    simp only [Sym.eval_lit, w, BitVec.ult, BitVec.toNat_ofNat] at hc1
    rw [Nat.mod_eq_of_lt (show iN m D g s < 2 ^ 64 by omega)] at hc1; simpa using hc1
  have hbs := hn.2.2.1 hn2
  obtain ⟨G1, Gc, hend, hsI⟩ := add0_end hpre hlv hip hit hge
  have hsub : ∀ p ∈ Ip4.slots m g D s 1 0 .ih, p ∈ ipSlots m g D s ++ ipPull m g D s ++ ([] : List (Nat × Word)) := by
    intro p hp
    simp only [Ip4.slots, List.mem_append] at hp
    rcases hp with hp | hp
    · exact ip4_sub p hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [ipSlots, ← hbs]
  have hBR := bBR_of (slots_sub hsl hsub) hpre hlv hip4
  refine ⟨by simp, by dsimp only; simp only [bIh]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hsl4 : SlotsAre m' (frame cfg m) (Ip4.slots m g D s 1 0 .ih) := slots_sub hsl' hsub
  have hBR' := bBR_of hsl4 hpre hlv hip4
  have hkb := regs_run_keep hm' (by rfl) hb
  have g19 : m'.reg (Fin.ofNat 32 19) = w (iN m D g s) := by rw [ZesuExec.Fn.Rotate.reg_at hm' 19]; exact e19
  have g20 : m'.reg (Fin.ofNat 32 20) = w (1 - 1) := by rw [ZesuExec.Fn.Rotate.reg_at hm' 20]; rfl
  have g21 : m'.reg (Fin.ofNat 32 21) = w 1 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 21]; rfl
  have g22 : m'.reg (Fin.ofNat 32 22) = ip m (iBs m D g s + 1 - 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 22, Nat.add_sub_cancel, ← hbs]; exact s368
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, 1, 0, 0, 0, 0, hpre, he, hst.1, hlv, hip4, hsl4,
      ⟨G1, Gc, Gc, hend, insAt_le_one (Nat.le_refl _) (by omega), hsI.keep hst.2, Nat.le_refl _, by omega⟩,
      regs_sub hkb (by simp [ipBase, pwBase]), ?_⟩
    simp only [Ip4.regs, RegsAre]; exact ⟨g19, g20, g21, g22, trivial⟩
  · simp only [bI4, bIh, bI0]
    rw [hBR'.1, hBR'.2, hS, show mh.reg 7 = mh.reg (Fin.ofNat 32 7) from rfl, r7,
      rg_of g19 (by omega), rg_of g21 (by decide)]
    simp only [w, BitVec.toNat_ofNat]
    have : iE m D g ≤ len m := iE_le' hlv
    omega

theorem B10553.leaf_3f2c_4 : LeafGoal B10553.plan B10553.plan.cuts[367]! (B10553.plan.leaves addr% B10553 + 0x3f2c)[4]! := by
  -- infeasible (arithmetic)
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, hpre, hpc, hcom, hlv, hip, hsl, hit, hb, hr⟩ := ihF_iff.mp hA
  have hl26 := len_lt hpre
  have hFl := iF_lt_lS hip.1 hip.2.1
  have hb' := lS_bounds hlv
  obtain ⟨hab, hbe, hel, -⟩ := pair_bounds hlv hip.2.2
  obtain ⟨e1, -⟩ := pair_succ (m := m) (g := g) (j := j) hlv.1
  have s40 := slot_init hsl (off := 40) (v := w (iF m D g s)) (by simp [ipSlots])
  have w10 := (ihead_words hpre hlv hip.2.2 hsl (by simp [ipSlots]) (by simp [ipSlots]) hr).1
  simp only [hS10, hC1, hN1] at w10
  have c := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exfalso
  simp only [SBool.eval] at c
  rw [w10, s40] at c
  have := congrArg BitVec.toNat (beq_iff_eq.mp c)
  simp only [w, BitVec.toNat_ofNat] at this
  split at e1 <;> omega

/-! ## The head `B10553+0x3f2c` → `B10553+0x4000` (pair `j` starts) -/

/-- The head's variables `(g, D, j, s)` as a witness of the pair loop's interior forms. -/
private def hx4 (g D j s : Nat) : Vars :=
  fun i => if i = 0 then g else if i = 1 then D else if i = 2 then j else if i = 3 then s else 0

theorem B10553.leaf_3f2c_0 : LeafGoal B10553.plan B10553.plan.cuts[367]! (B10553.plan.leaves addr% B10553 + 0x3f2c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, hpre, hpc, hcom, hlv, hip, hsl, hit, hb, hr⟩ := ihF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, -⟩ := pair_bounds hlv hip.2.2
  obtain ⟨w10, w5, w7, w6⟩ := ihead_words hpre hlv hip.2.2 hsl (by simp [ipSlots]) (by simp [ipSlots]) hr
  have hr' := hr
  simp only [IpH.regs, RegsAre] at hr'
  obtain ⟨r7, r10, r15, -⟩ := hr'
  have s168 := slot_init hsl (off := 168) (v := w 0) (by simp [ipSlots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, envF_vars cfg m mh 7 (by decide), r7, s168] at hc0
  have hj0 : j ≠ 0 := by rintro rfl; simp [pa_zero] at hc0
  have hS := slS_eq hsl (by simp [ipSlots]) hlv hl26
  have hfa : 4 ≤ pa m D g j := pa_pos hlv hip.2.2 hj0
  refine ⟨by simp, by dsimp only; simp only [bIh]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkb := regs_run_keep hm' (by rfl) hb
  have v7 : (envF cfg m mh).vars 7 = w (pa m D g j) := (envF_vars cfg m mh 7 (by decide)).trans r7
  have g7 : m'.reg (Fin.ofNat 32 7) = w (pe m D g j) := (ZesuExec.Fn.Rotate.reg_at hm' 7).trans w6
  have g11 : m'.reg (Fin.ofNat 32 11) = w (pa m D g j) := (ZesuExec.Fn.Rotate.reg_at hm' 11).trans v7
  have g19 : m'.reg (Fin.ofNat 32 19) = w (pa m D g j) := (ZesuExec.Fn.Rotate.reg_at hm' 19).trans v7
  have g22 : m'.reg (Fin.ofNat 32 22) = w (pb m D g j) := (ZesuExec.Fn.Rotate.reg_at hm' 22).trans w10
  have g24 : m'.reg (Fin.ofNat 32 24) = w (pe m D g j) := (ZesuExec.Fn.Rotate.reg_at hm' 24).trans w6
  have g28 : m'.reg (Fin.ofNat 32 28) = w (pnn m D g j) := (ZesuExec.Fn.Rotate.reg_at hm' 28).trans w5
  have g29 : m'.reg (Fin.ofNat 32 29) = pfl m D g j := (ZesuExec.Fn.Rotate.reg_at hm' 29).trans w7
  have hia : ia m D g s j = pa m D g j := if_neg hj0
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (hx4 g D j s)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · obtain ⟨G1, Gc, h1, h2, h3⟩ := hit
      exact ⟨G1, Gc, ⟨h1, h2, pairOk_head hpre hlv hip h1 h2⟩, h3.keep hst.2⟩
    · simp only [I3.regs, RegsAre]
      refine ⟨g7, regsAre_get hkb (by simp [ipBase, pwBase]), g11, regsAre_get hkb (by simp [ipBase, pwBase]),
        ?_, g22, regsAre_get hkb (r := 23) (v := w (iK m D g s)) (by simp [ipBase, pwBase]), g24,
        regsAre_get hkb (by simp [ipBase, pwBase]), regsAre_get hkb (by simp [ipBase, pwBase]), g28, g29, trivial⟩
      rw [g19]; exact congrArg w hia.symm
  · have hS' := slS_eq hsl' (by simp [ipSlots]) hlv hl26
    obtain ⟨e1, -, e3, -⟩ := pair_succ (m := m) (g := g) (j := j) hlv.1
    have hL := hip.1
    simp only [I3.bud, bF, bIh, bI0, rN]
    rw [hS, hS', g24, g19, show mh.reg 7 = mh.reg (Fin.ofNat 32 7) from rfl, r7]
    simp only [w, BitVec.toNat_ofNat]
    split at e1 <;> split at e3 <;> omega

theorem B10553.leaf_3f2c_5 : LeafGoal B10553.plan B10553.plan.cuts[367]! (B10553.plan.leaves addr% B10553 + 0x3f2c)[5]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, hpre, hpc, hcom, hlv, hip, hsl, hit, hb, hr⟩ := ihF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, -⟩ := pair_bounds hlv hip.2.2
  obtain ⟨w10, w5, w7, w6⟩ := ihead_words hpre hlv hip.2.2 hsl (by simp [ipSlots]) (by simp [ipSlots]) hr
  have hr' := hr
  simp only [IpH.regs, RegsAre] at hr'
  obtain ⟨r7, r10, r15, -⟩ := hr'
  have s168 := slot_init hsl (off := 168) (v := w 0) (by simp [ipSlots])
  have s40 := slot_init hsl (off := 40) (v := w (iF m D g s)) (by simp [ipSlots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, envF_vars cfg m mh 7 (by decide), r7, s168] at hc0
  have hj0 : j = 0 := by
    refine Classical.byContradiction fun h => ?_
    have := pa_pos hlv hip.2.2 h
    have e := congrArg BitVec.toNat (beq_iff_eq.mp hc0)
    simp only [w, BitVec.toNat_ofNat] at e; omega
  have hpa : pa m D g j = 0 := by rw [hj0]; exact pa_zero
  have hFl := iF_lt_lS hip.1 hip.2.1
  have hS := slS_eq hsl (by simp [ipSlots]) hlv hl26
  obtain ⟨e1, -, e3, -⟩ := pair_succ (m := m) (g := g) (j := j) hlv.1
  have hL := hip.1
  refine ⟨by simp, by dsimp only; simp only [bIh]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkb := regs_run_keep hm' (by rfl) hb
  have v7 : (envF cfg m mh).vars 7 = w (pa m D g j) := (envF_vars cfg m mh 7 (by decide)).trans r7
  have g7 : m'.reg (Fin.ofNat 32 7) = w (pe m D g j) := (ZesuExec.Fn.Rotate.reg_at hm' 7).trans w6
  have g11 : m'.reg (Fin.ofNat 32 11) = w (pa m D g j) := (ZesuExec.Fn.Rotate.reg_at hm' 11).trans v7
  have g19 : m'.reg (Fin.ofNat 32 19) = w (iF m D g s) := (ZesuExec.Fn.Rotate.reg_at hm' 19).trans s40
  have g22 : m'.reg (Fin.ofNat 32 22) = w (pb m D g j) := (ZesuExec.Fn.Rotate.reg_at hm' 22).trans w10
  have g24 : m'.reg (Fin.ofNat 32 24) = w (pe m D g j) := (ZesuExec.Fn.Rotate.reg_at hm' 24).trans w6
  have g28 : m'.reg (Fin.ofNat 32 28) = w (pnn m D g j) := (ZesuExec.Fn.Rotate.reg_at hm' 28).trans w5
  have g29 : m'.reg (Fin.ofNat 32 29) = pfl m D g j := (ZesuExec.Fn.Rotate.reg_at hm' 29).trans w7
  have hia : ia m D g s j = iF m D g s := if_pos hj0
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (hx4 g D j s)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · obtain ⟨G1, Gc, h1, h2, h3⟩ := hit
      exact ⟨G1, Gc, ⟨h1, h2, pairOk_head hpre hlv hip h1 h2⟩, h3.keep hst.2⟩
    · simp only [I3.regs, RegsAre]
      refine ⟨g7, regsAre_get hkb (by simp [ipBase, pwBase]), g11, regsAre_get hkb (by simp [ipBase, pwBase]),
        ?_, g22, regsAre_get hkb (r := 23) (v := w (iK m D g s)) (by simp [ipBase, pwBase]), g24,
        regsAre_get hkb (by simp [ipBase, pwBase]), regsAre_get hkb (by simp [ipBase, pwBase]), g28, g29, trivial⟩
      rw [g19]; exact congrArg w hia.symm
  · have hS' := slS_eq hsl' (by simp [ipSlots]) hlv hl26
    simp only [I3.bud, bF, bIh, bI0, rN]
    rw [hS, hS', g24, g19, show mh.reg 7 = mh.reg (Fin.ofNat 32 7) from rfl, r7]
    simp only [w, BitVec.toNat_ofNat]
    split at e1 <;> split at e3 <;> omega

/-! ## `B10553+0x4000` → `B10553+0x405c` and the infeasible `pull[1]` tests -/

section
variable {m mh m' : Machine} {ss : SState}

/-- `aed0` → `af2c`: a run that keeps the items, the slots and the registers `af2c` needs. -/
theorem aed0_af2c {x : Vars} (hpre : Pre cfg m) (hcom : Common cfg m mh) (hlv : LvOk m (x 0) (x 1))
    (hip : IpOk m (x 0) (x 1) (x 3) (x 2))
    (hsl : SlotsAre mh (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .aed0))
    (hP : I3.P m mh x .aed0) (hR : RegsAre mh (I3.regs m x .aed0))
    (hm' : Match (envF cfg m mh) ss m')
    (hso : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m') (he : m'.pc.toNat = addr% B10553 + 0x405c)
    (hchk : ss.regions.length = 1 ∧ noCover ss.mem 0 (savedOffs cfg) = true ∧
      ss.reg 2 = .ptr 0 0 ∧ ss.reg 8 = .ptr 0 cfg.fs)
    (hkeep : ((ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3)).all fun p => keepB ss.mem p.1) = true)
    (hkr : ((I3.regs m x .af2c).all fun p => decide (p.1 < 32) && decide (ss.reg p.1 = .var p.1)) = true) :
    (i3F .af2c).A m m' ∧ I3.bud m m' .af2c + 100 ≤ I3.bud m mh .aed0 := by
  have hst := stepF_net hpre hcom hm' hso hchk
  have hrl : 0 < ss.regions.length := by rw [hchk.1]; decide
  have hl26 := len_lt hpre
  have hsl0 := hsl
  simp only [I3.slots, List.append_nil] at hsl0
  have hsl' : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ []) := by
    rw [List.append_nil]; exact slotsAre_keep hm' hrl hkeep hsl0
  have hk := regs_run_keep hm' hkr (regs_sub hR (by simp [I3.regs]))
  refine ⟨i3F_of (vars16 x) (vars16_tail x) hpre he hst.1 hlv hip hsl' ?_ hk, ?_⟩
  · obtain ⟨G1, Gp, h1, h2⟩ := hP; exact ⟨G1, Gp, h1, h2.keep hst.2⟩
  · have hS := slS_eq hsl0 (by simp [ipSlots]) hlv hl26
    have hS' := slS_eq hsl' (by simp [ipSlots]) hlv hl26
    have e24 : rN 24 m' = rN 24 mh := by
      unfold rN; rw [regsAre_get hk (r := 24) (v := w (xe m x)) (by simp [I3.regs]),
        regsAre_get hR (r := 24) (v := w (xe m x)) (by simp [I3.regs])]
    have e19 : rN 19 m' = rN 19 mh := by
      unfold rN; rw [regsAre_get hk (r := 19) (v := w (xa m x)) (by simp [I3.regs]),
        regsAre_get hR (r := 19) (v := w (xa m x)) (by simp [I3.regs])]
    simp only [I3.bud, bF, bI0]; rw [hS, hS', e24, e19]; omega

end

theorem B10553.leaf_4000_0 : LeafGoal B10553.plan B10553.plan.cuts[368]! (B10553.plan.leaves addr% B10553 + 0x4000)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨h1, h2⟩ := aed0_af2c hpre hcom hlv hip hsl hP hR hm' hso he ⟨rfl, by decide, rfl, rfl⟩ (by rfl) (by rfl)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact h1
  · omega

theorem B10553.leaf_4000_1 : LeafGoal B10553.plan B10553.plan.cuts[368]! (B10553.plan.leaves addr% B10553 + 0x4000)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨h1, h2⟩ := aed0_af2c hpre hcom hlv hip hsl hP hR hm' hso he ⟨rfl, by decide, rfl, rfl⟩ (by rfl) (by rfl)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact h1
  · omega

theorem B10553.leaf_4000_2 : LeafGoal B10553.plan B10553.plan.cuts[368]! (B10553.plan.leaves addr% B10553 + 0x4000)[2]! := by
  -- infeasible (arithmetic)
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  have s64 := slot_init hsl (off := 64) (v := w 0) (by simp [ipSlots])
  have s72 := slot_init hsl (off := 72) (v := w 0) (by simp [ipSlots])
  have c := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exfalso
  simp only [SBool.eval, I3.env, s64, s72] at c; exact absurd c (by decide)

theorem B10553.leaf_4000_3 : LeafGoal B10553.plan B10553.plan.cuts[368]! (B10553.plan.leaves addr% B10553 + 0x4000)[3]! := by
  -- infeasible (arithmetic)
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  have s64 := slot_init hsl (off := 64) (v := w 0) (by simp [ipSlots])
  have s72 := slot_init hsl (off := 72) (v := w 0) (by simp [ipSlots])
  have c := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exfalso
  simp only [SBool.eval, I3.env, s64, s72] at c; exact absurd c (by decide)

theorem B10553.leaf_4000_4 : LeafGoal B10553.plan B10553.plan.cuts[368]! (B10553.plan.leaves addr% B10553 + 0x4000)[4]! := by
  -- infeasible (arithmetic)
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  have s64 := slot_init hsl (off := 64) (v := w 0) (by simp [ipSlots])
  have s72 := slot_init hsl (off := 72) (v := w 0) (by simp [ipSlots])
  have c := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exfalso
  simp only [SBool.eval, I3.env, s64, s72] at c; exact absurd c (by decide)

theorem B10553.leaf_4000_5 : LeafGoal B10553.plan B10553.plan.cuts[368]! (B10553.plan.leaves addr% B10553 + 0x4000)[5]! := by
  -- infeasible (arithmetic)
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  have s64 := slot_init hsl (off := 64) (v := w 0) (by simp [ipSlots])
  have s72 := slot_init hsl (off := 72) (v := w 0) (by simp [ipSlots])
  have c := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exfalso
  simp only [SBool.eval, I3.env, s64, s72] at c; exact absurd c (by decide)

/-! ## `B10553+0x405c` → the comparator `lt(B.last, A.first)` → `B10553+0x409c` -/

section
variable {m : Machine} {x : Vars}

/-- The pair's bounds at its start. -/
theorem xpre_bounds (hlv : LvOk m (x 0) (x 1)) (hip : IpOk m (x 0) (x 1) (x 3) (x 2))
    {G1 Gp : Nat → Nat → Byte} (hc : PCtx m (x 0) (x 1) (x 3) (x 2) G1 Gp) :
    xa m x ≤ xmA m x ∧ xmA m x + 4 ≤ xe m x ∧ xe m x ≤ len m ∧ 4 ≤ xmA m x := by
  obtain ⟨-, -, hok⟩ := hc
  obtain ⟨-, -, -, -, -, -, ham, -⟩ := hok
  obtain ⟨hab, hbe, hel, -⟩ := pair_bounds hlv hip.2.2
  exact ⟨ham, hbe, hel, Nat.le_trans (Nat.le_add_left 4 _) hab⟩

end

theorem B10553.leaf_405c_0 : LeafGoal B10553.plan B10553.plan.cuts[369]! (B10553.plan.leaves addr% B10553 + 0x405c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  obtain ⟨G1, Gp, hctx, hs⟩ := hP
  obtain ⟨ham, hme, hel, hm4⟩ := xpre_bounds hlv hip hctx
  have hl26 := len_lt hpre
  have hsl0 := hsl
  simp only [I3.slots, List.append_nil] at hsl0
  have hS := slS_eq hsl0 (by simp [ipSlots]) hlv hl26
  have r7 : mh.reg (Fin.ofNat 32 7) = w (xe m x) := regsAre_get hR (by simp [I3.regs])
  have r9 : mh.reg (Fin.ofNat 32 9) = ptr m + w 0 := regsAre_get hR (by simp [I3.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = w (xa m x) := regsAre_get hR (by simp [I3.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w (xe m x) := regsAre_get hR (by simp [I3.regs])
  have r25 : mh.reg (Fin.ofNat 32 25) = pm m := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  have r28 : mh.reg (Fin.ofNat 32 28) = w (pnn m (x 1) (x 0) (x 2)) := regsAre_get hR (by simp [I3.regs])
  have r29 : mh.reg (Fin.ofNat 32 29) = pfl m (x 1) (x 0) (x 2) := regsAre_get hR (by simp [I3.regs])
  have e24 : rN 24 mh = xe m x := by unfold rN; rw [r24]; simp only [w, BitVec.toNat_ofNat]; omega
  have e19 : rN 19 mh = xa m x := by unfold rN; rw [r19]; simp only [w, BitVec.toNat_ofNat]; omega
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gp := hs.keep hst.2
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hslk := slotsAre_keep hm' (by decide) (by rfl) hsl0
  have f176 : FrameU64 m' (frame cfg m) 176 (pfl m (x 1) (x 0) (x 2)) :=
    frameU64_val hm' (by decide) (sv := .var 29) rfl (by decide) (by rw [Sym.eval_var, v 29 (by decide)]; exact r29)
  have f184 : FrameU64 m' (frame cfg m) 184 (w (pnn m (x 1) (x 0) (x 2))) :=
    frameU64_val hm' (by decide) (sv := .var 28) rfl (by decide) (by rw [Sym.eval_var, v 28 (by decide)]; exact r28)
  have f192 : FrameU64 m' (frame cfg m) 192 (w (pe m (x 1) (x 0) (x 2))) :=
    frameU64_val hm' (by decide) (sv := .var 7) rfl (by decide) (by rw [Sym.eval_var, v 7 (by decide)]; exact r7)
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .af6c) :=
    SlotsAre.append hslk ⟨f176, f184, f192, trivial⟩
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x409c := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (xe m x - 1)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .add (.var 25) (.bin .mul (.var 24) (.var 27))).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 25 (by decide), v 24 (by decide),
      v 27 (by decide), r25, r24, r27, w_mul, BitVec.add_assoc, w_add, cfgE, pm]
    congr 1; apply BitVec.eq_of_toNat_eq; simp only [w, BitVec.toNat_ofNat]; omega
  have e11 : (Sym.bin .add (.var 9) (.bin .mul (.var 19) (.var 27))).eval (envF cfg m mh) =
      ptr m + w (cfg.E * xa m x) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 19 (by decide),
      v 27 (by decide), r9, r19, r27, w_mul, cfgE]
    rw [BitVec.add_assoc, w_add, Nat.zero_add, Nat.mul_comm]
  have g11 : m'.reg 11 = ptr m + w (cfg.E * xa m x) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]; exact e11
  have g20 : m'.reg (Fin.ofNat 32 20) = ip m (xa m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 20]; exact e11
  have hk := regs_run_keep hm' (l := [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xa m x)),
    (22, w (xmA m x)), (23, w (xK m x)), (24, w (xe m x)), (25, pm m), (27, w 104)]) (by rfl)
    (regs_sub hR (by simp [I3.regs]))
  have hR6 : RegsAre m' (I3.regs m x .af6c) := by
    simp only [RegsAre] at hk
    simp only [I3.regs, RegsAre]
    obtain ⟨k9, k18, k19, k22, k23, k24, k25, k27, -⟩ := hk
    exact ⟨k9, k18, k19, g20, k22, k23, k24, k25, k27, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hs' (by omega) (by omega) (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq := call_post hpre hst.1 hs' (e1 := xe m x - 1) (e0 := xa m x) (by omega) (by omega) g10 g11 hpost
  · rw [hq.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · exact i3F_of (vars16 x) (vars16_tail x) hpre
      (by rw [hq.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
      hq.1 hlv hip (slotsW_call hpre hst.1 hpost hsl' rfl) ⟨G1, Gp, hctx, hq.2.1, hq.2.2.1⟩
      (regsW_call hq.2.2.2.2 rfl hR6)
  · have hsl'' := slotsW_call hpre hst.1 hpost hsl' rfl
    have hS'' := slS_eq hsl'' (by simp [ipSlots]) hlv hl26
    have h192 : sN 192 m m'' = xe m x := by
      unfold sN; rw [MergeInPlace.u64_frame (v := w (xe m x)) (SlotsAre.get hsl'' (by simp [I3.slots]))]
      simp only [w, BitVec.toNat_ofNat]; omega
    have h19 : rN 19 m'' = xa m x := by
      unfold rN; rw [show m''.reg (Fin.ofNat 32 19) = m''.reg 19 from rfl, hq.2.2.2.2 19 (by decide),
        show m'.reg 19 = m'.reg (Fin.ofNat 32 19) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 19]
      show (mh.reg (Fin.ofNat 32 19)).toNat = _
      rw [r19]; simp only [w, BitVec.toNat_ofNat]; omega
    simp only [I3.bud, bF, bI0]; rw [hS'', hS, h192, h19, e24, e19]
    simp only [ltC, BaLessThan.bound]; omega

/-! ## The pair done without a merge (rotation, or already in order) -/

/-- Pair `j` done: the items `G'` a sorted permutation of `[ia, pe)`, the rest kept. -/
theorem ip_pair_done {m mh : Machine} {g D s j : Nat} {G1 Gp G' : Nat → Nat → Byte}
    (hpre : Pre cfg m) (hlv : LvOk m g D) (hip : IpOk m g D s j) (hc : PCtx m g D s j G1 Gp)
    (hout : ∀ e o, (e < ia m D g s j ∨ pe m D g j ≤ e) → G' e o = Gp e o)
    (hpair : SortedPerm cfg.key (rowsAt cfg.E Gp (ia m D g s j) (pe m D g j - ia m D g s j))
      (rowsAt cfg.E G' (ia m D g s j) (pe m D g j - ia m D g s j)))
    (hs : SliceIs cfg.E (len m) (ptr m) mh G') : IpIt m mh g D s (j + 1) := by
  obtain ⟨hG1, hp, hok⟩ := hc
  have hR := lv_sR hlv
  obtain ⟨-, -, -, hj2⟩ := pair_bounds hlv hip.2.2
  have hz := ip_sizes hpre hlv ⟨hip.1, hip.2.1⟩
  have hF1 : iF m D g s ≤ lv (sS m D) (sR m D) D g 1 := by
    simp only [lv, Nat.one_mul]; exact hz.2.2.1
  have h12 : lv (sS m D) (sR m D) D g 1 ≤ lv (sS m D) (sR m D) D g 2 := lv_mono hR (by omega)
  have hFa : iF m D g s ≤ ia m D g s j := by
    by_cases h0 : j = 0
    · simp [ia, h0]
    · have := lv_mono (S := sS m D) (g := g) hR (show 2 ≤ 2 * j by omega)
      simp only [ia, h0, if_false, pa]; omega
  have hae : ia m D g s j ≤ pe m D g j := by
    obtain ⟨-, -, -, -, -, -, h1, h2, -⟩ := hok; exact Nat.le_of_lt (Nat.lt_of_le_of_lt h1 h2)
  have hbF : iB m D g s ≤ iF m D g s := ipBuf_le_find
  have epe : pe m D g j = lv (sS m D) (sR m D) D g (2 * j + 2) := rfl
  have eF : iF4 m D g s = iF m D g s := rfl
  have eB : iBs m D g s = iB m D g s := rfl
  have eia : ia m D g s j = (if j = 0 then iF m D g s else lv (sS m D) (sR m D) D g (2 * j)) := rfl
  refine ⟨G1, G', hG1, ippair_step hR hp hj2 hbF
    (Nat.le_trans hF1 (by rw [lv_two]; exact lv_mono hR (by omega))) rfl hFa hae
    (fun e o he => hout e o (by omega)) ?_ hpair, hs⟩
  rw [rowsAt_congr' (G' := Gp) fun e _ he o => hout e o (.inl (by omega))]

/-! ## `B10553+0x409c`: `lt(B.last, A.first)` → the rotation (`B10553+0x3edc`) or the next comparison -/

theorem B10553.leaf_409c_0 : LeafGoal B10553.plan B10553.plan.cuts[370]! (B10553.plan.leaves addr% B10553 + 0x409c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  obtain ⟨G1, Gp, hctx, hs, h10⟩ := hP
  obtain ⟨ham, hme, hel, hm4⟩ := xpre_bounds hlv hip hctx
  have hl26 := len_lt hpre
  have hS := slS_eq hsl (by simp [ipSlots]) hlv hl26
  have r19 : mh.reg (Fin.ofNat 32 19) = w (xa m x) := regsAre_get hR (by simp [I3.regs])
  have r20 : mh.reg (Fin.ofNat 32 20) = ip m (xa m x) := regsAre_get hR (by simp [I3.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = w (xmA m x) := regsAre_get hR (by simp [I3.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w (xe m x) := regsAre_get hR (by simp [I3.regs])
  have e19 : rN 19 mh = xa m x := by unfold rN; rw [r19]; simp only [w, BitVec.toNat_ofNat]; omega
  have h192 : sN 192 m mh = xe m x := by
    unfold sN; rw [MergeInPlace.u64_frame (v := w (xe m x)) (SlotsAre.get hsl (by simp [I3.slots]))]
    simp only [w, BitVec.toNat_ofNat]; omega
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envF, entryEnv] using hc _ List.mem_cons_self)
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gp := hs.keep hst.2
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x3edc := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ptr m + w (cfg.E * xa m x) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 20).eval (envF cfg m mh) = _
    rw [Sym.eval_var, v 20 (by decide), r20, cfgE]
  have g11 : m'.reg 11 = w (xe m x - xa m x) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.bin .sub (.var 24) (.var 19)).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 24 (by decide), v 19 (by decide), r24, r19]
    exact w_sub (by omega) (by omega)
  have g12 : m'.reg 12 = w (xmA m x - xa m x) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .sub (.var 22) (.var 19)).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), v 19 (by decide), r22, r19]
    exact w_sub (by omega) (by omega)
  have hkb : RegsAre m' (ipBase m (x 0) (x 1) (x 3)) := by
    have := regs_sub hR (L' := ipBase m (x 0) (x 1) (x 3)) (by simp [I3.regs, ipBase, pwBase])
    exact regs_run_keep hm' (by rfl) this
  have hn : (w (xe m x - xa m x)).toNat = xe m x - xa m x := by
    simp only [w, BitVec.toNat_ofNat]; omega
  have hwin : ∀ y, InRange (Rotate.ptr m') (Rotate.C10572.cfg.E * Rotate.len m') y →
      InRange (ptr m) (cfg.E * len m) y := by
    intro y hy
    have hfit := pre_hfit hpre
    simp only [Rotate.ptr, Rotate.len, g10, g11, hn, show Rotate.C10572.cfg.E = 104 from rfl,
      InRange, cfgE] at hy hfit ⊢
    rw [toNat_add_ofNat (by omega)] at hy
    omega
  exit_intro
  all_goals dsimp only
  · exact he
  · exact rot_pre hpre hst.1 hs' (a := xa m x) (n := xe m x - xa m x)
      (k := xmA m x - xa m x) (by omega) (by omega) g10 g11 g12
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hpost, hpr⟩ := hpost
  · rw [hpost.1.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hrs := rot_post hpre hst.1 hs' (by omega) (by omega) hel g10 g11 g12 hpost
    have hcm : Common cfg m m'' := common_call_items hpre hst.1 (rot_frame_in hpre hst.1)
      (SameOutside.mono hpost.2.1 fun y hy => hy.elim (fun h' => .inl (hwin y h')) .inr) hpr
      (hpost.1.2 2 (by decide)) (hpost.1.2 8 (by decide))
    refine ihF_iff.mpr ⟨x 0, x 1, x 2, x 3, hpre,
      by rw [hpost.1.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hcm, hlv, hip, slotsW_rot hpre hst.1 hpost hwin hsl' rfl, ?_, regsW_call hpost.1.2 rfl hkb, trivial⟩
    refine ip_pair_done hpre hlv hip hctx (fun e o he => ?_) ?_ hrs
    · have he' : e < xa m x ∨ xe m x ≤ e := he
      have : ¬ (xa m x ≤ e ∧ e < xe m x) := by omega
      simp only [rotG, this, if_false]
    · obtain ⟨-, -, hok⟩ := hctx
      obtain ⟨hA, hB, -⟩ := hok
      rw [rowsAt_rotG Gp (by omega) (by omega)]
      have eAB : rowsAt cfg.E Gp (xa m x) (xe m x - xa m x) =
          rowsAt cfg.E Gp (xa m x) (xmA m x - xa m x) ++ rowsAt cfg.E Gp (xmA m x) (xe m x - xmA m x) := by
        rw [show xe m x - xa m x = (xmA m x - xa m x) + (xe m x - xmA m x) by omega, rowsAt_add,
          show xa m x + (xmA m x - xa m x) = xmA m x by omega]
      rw [eAB]
      refine pair_rot hA hB ?_
      by_cases h0 : xmA m x = xa m x
      · intro a ha; simp [h0, rowsAt_zero] at ha
      obtain ⟨a, ha⟩ : ∃ a, xmA m x - xa m x = a + 1 := ⟨xmA m x - xa m x - 1, by omega⟩
      obtain ⟨b, hb'⟩ : ∃ b, xe m x - xmA m x = b + 1 := ⟨xe m x - xmA m x - 1, by omega⟩
      have hA' : Sorted cfg.key (rowsAt cfg.E Gp (xa m x) (xmA m x - xa m x)) := hA
      have hB' : Sorted cfg.key (rowsAt cfg.E Gp (xmA m x) (xe m x - xmA m x)) := hB
      rw [ha, rowsAt_cons] at hA'
      rw [hb', rowsAt_snoc] at hB'
      rw [ha, rowsAt_cons, hb', rowsAt_snoc]
      rw [show xmA m x + b = xe m x - 1 by omega] at hB' ⊢
      exact pair_rot_all hA' hB' hlt
  · have hsl'' := slotsW_rot hpre hst.1 hpost hwin hsl' rfl
    have hS'' := slS_eq hsl'' (by simp [ipSlots]) hlv hl26
    have h192' : MergeInPlace.u64 m'' (frame cfg m) 192 = xe m x := by
      rw [MergeInPlace.u64_frame (v := w (xe m x)) (SlotsAre.get hsl'' (by simp [I3.slots]))]
      simp only [w, BitVec.toNat_ofNat]; omega
    simp only [bIr, I3.bud, bF, bI0]; rw [hS'', hS, h192', h192, e19]
    simp only [rotC, Rotate.C10572.bound]; omega

theorem B10553.leaf_409c_1 : LeafGoal B10553.plan B10553.plan.cuts[370]! (B10553.plan.leaves addr% B10553 + 0x409c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  obtain ⟨G1, Gp, hctx, hs, h10⟩ := hP
  obtain ⟨ham, hme, hel, hm4⟩ := xpre_bounds hlv hip hctx
  have hl26 := len_lt hpre
  have hS := slS_eq hsl (by simp [ipSlots]) hlv hl26
  have r9 : mh.reg (Fin.ofNat 32 9) = ptr m + w 0 := regsAre_get hR (by simp [I3.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = w (xa m x) := regsAre_get hR (by simp [I3.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = w (xmA m x) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  have e19 : rN 19 mh = xa m x := by unfold rN; rw [r19]; simp only [w, BitVec.toNat_ofNat]; omega
  have h192 : sN 192 m mh = xe m x := by
    unfold sN; rw [MergeInPlace.u64_frame (v := w (xe m x)) (SlotsAre.get hsl (by simp [I3.slots]))]
    simp only [w, BitVec.toNat_ofNat]; omega
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envF, entryEnv] using hc _ List.mem_cons_self)
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gp := hs.keep hst.2
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x40b8 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have e10 : (Sym.bin .add (.var 9) (.bin .mul (.var 22) (.var 27))).eval (envF cfg m mh) =
      ptr m + w (cfg.E * xmA m x) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 22 (by decide),
      v 27 (by decide), r9, r22, r27, w_mul, cfgE]
    rw [BitVec.add_assoc, w_add, Nat.zero_add, Nat.mul_comm]
  have g10 : m'.reg 10 = ptr m + w (cfg.E * xmA m x) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]; exact e10
  have g11 : m'.reg 11 = ptr m + w (cfg.E * (xmA m x - 1)) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.bin .add (Sym.bin .add (.var 9) (.bin .mul (.var 22) (.var 27)))
      (.lit 18446744073709551512)).eval (envF cfg m mh) = _
    rw [Sym.eval_bin, e10, Sym.eval_lit]; simp only [BinOp.eval, cfgE]; exact ip_pred _ (by omega)
  have hR6 : RegsAre m' (I3.regs m x .af88) := regs_run_keep hm' (by rfl) hR
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hs' (by omega) (by omega) (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq := call_post hpre hst.1 hs' (e1 := xmA m x) (e0 := xmA m x - 1) (by omega) (by omega) g10 g11 hpost
  · rw [hq.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · exact i3F_of (vars16 x) (vars16_tail x) hpre
      (by rw [hq.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
      hq.1 hlv hip (slotsW_call hpre hst.1 hpost hsl' rfl) ⟨G1, Gp, hctx, hq.2.1, hlt, hq.2.2.1⟩
      (regsW_call hq.2.2.2.2 rfl hR6)
  · have hsl'' := slotsW_call hpre hst.1 hpost hsl' rfl
    have hS'' := slS_eq hsl'' (by simp [ipSlots]) hlv hl26
    have h192' : sN 192 m m'' = xe m x := by
      unfold sN; rw [MergeInPlace.u64_frame (v := w (xe m x)) (SlotsAre.get hsl'' (by simp [I3.slots]))]
      simp only [w, BitVec.toNat_ofNat]; omega
    have h19 : rN 19 m'' = xa m x := by
      unfold rN; rw [show m''.reg (Fin.ofNat 32 19) = m''.reg 19 from rfl, hq.2.2.2.2 19 (by decide),
        show m'.reg 19 = m'.reg (Fin.ofNat 32 19) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 19]
      show (mh.reg (Fin.ofNat 32 19)).toNat = _
      rw [r19]; simp only [w, BitVec.toNat_ofNat]; omega
    simp only [I3.bud, bF, bI0]; rw [hS'', hS, h192', h192, h19, e19]
    simp only [ltC, BaLessThan.bound]; omega

/-! ## `B10553+0x40b8`: `lt(B.first, A.last)` → pair done, or the tagging -/

section
variable {m : Machine} {x : Vars}

/-- `A ++ B` split at `mA`. -/
theorem xrows_AB (G : Nat → Nat → Byte) (h1 : xa m x ≤ xmA m x) (h2 : xmA m x ≤ xe m x) :
    rowsAt cfg.E G (xa m x) (xe m x - xa m x) =
      rowsAt cfg.E G (xa m x) (xmA m x - xa m x) ++ rowsAt cfg.E G (xmA m x) (xe m x - xmA m x) := by
  rw [show xe m x - xa m x = (xmA m x - xa m x) + (xe m x - xmA m x) by omega, rowsAt_add,
    show xa m x + (xmA m x - xa m x) = xmA m x by omega]

/-- `B.first` not below `A.last`: the pair is sorted. -/
theorem xpair_sorted {G1 Gp : Nat → Nat → Byte} (hlv : LvOk m (x 0) (x 1))
    (hip : IpOk m (x 0) (x 1) (x 3) (x 2)) (hc : PCtx m (x 0) (x 1) (x 3) (x 2) G1 Gp)
    (hlt : lt3 Gp (xmA m x) (xmA m x - 1) = false) :
    Sorted cfg.key (rowsAt cfg.E Gp (xa m x) (xe m x - xa m x)) := by
  obtain ⟨ham, hme, hel, hm4⟩ := xpre_bounds hlv hip hc
  obtain ⟨-, -, hok⟩ := hc
  obtain ⟨hA, hB, -⟩ := hok
  have hA' : Sorted cfg.key (rowsAt cfg.E Gp (xa m x) (xmA m x - xa m x)) := hA
  have hB' : Sorted cfg.key (rowsAt cfg.E Gp (xmA m x) (xe m x - xmA m x)) := hB
  rw [xrows_AB Gp ham (by omega)]
  refine pair_keep hA' hB' ?_
  by_cases h0 : xmA m x = xa m x
  · intro a ha; simp [h0, rowsAt_zero] at ha
  obtain ⟨a, ha⟩ : ∃ a, xmA m x - xa m x = a + 1 := ⟨xmA m x - xa m x - 1, by omega⟩
  obtain ⟨b, hb'⟩ : ∃ b, xe m x - xmA m x = b + 1 := ⟨xe m x - xmA m x - 1, by omega⟩
  rw [ha, rowsAt_snoc] at hA' ⊢
  rw [hb', rowsAt_cons] at hB' ⊢
  rw [show xa m x + a = xmA m x - 1 by omega] at hA' ⊢
  exact pair_keep_all hA' hB' hlt

end

theorem w_umod {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : w a % w b = w (a % b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [w, BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)]

/-- `block_size ≤ decimal_step`. -/
theorem iK_le {m : Machine} {g D s : Nat} (hL : 512 ≤ lS m D g) (hs : IsSqrt (lS m D g) s) :
    iK m D g s ≤ lS m D g := by
  have h22 := sqrt_ge hs hL
  have h1 : s ≤ lS m D g := Nat.le_trans (Nat.le_mul_self s) hs.1
  have h2 : 1 ≤ lS m D g / s := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  show lS m D g / (lS m D g / s + 1) + 1 ≤ lS m D g
  have : lS m D g / (lS m D g / s + 1) < lS m D g := Nat.div_lt_self (by omega) (by omega)
  omega

theorem B10553.leaf_40b8_0 : LeafGoal B10553.plan B10553.plan.cuts[371]! (B10553.plan.leaves addr% B10553 + 0x40b8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  obtain ⟨G1, Gp, hctx, hs, hlt1, h10⟩ := hP
  obtain ⟨ham, hme, hel, hm4⟩ := xpre_bounds hlv hip hctx
  have hl26 := len_lt hpre
  have hS := slS_eq hsl (by simp [ipSlots]) hlv hl26
  have h192 : sN 192 m mh = xe m x := by
    unfold sN; rw [MergeInPlace.u64_frame (v := w (xe m x)) (SlotsAre.get hsl (by simp [I3.slots]))]
    simp only [w, BitVec.toNat_ofNat]; omega
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envF, entryEnv] using hc _ List.mem_cons_self)
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have g7 : m'.reg (Fin.ofNat 32 7) = w (pe m (x 1) (x 0) (x 2)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 7]; exact slot_init hsl (by simp [I3.slots])
  have g28 : m'.reg (Fin.ofNat 32 28) = w (pnn m (x 1) (x 0) (x 2)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 28]; exact slot_init hsl (by simp [I3.slots])
  have g29 : m'.reg (Fin.ofNat 32 29) = pfl m (x 1) (x 0) (x 2) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 29]; exact slot_init hsl (by simp [I3.slots])
  have hkb : RegsAre m' (ipBase m (x 0) (x 1) (x 3)) := by
    have := regs_sub hR (L' := ipBase m (x 0) (x 1) (x 3)) (by simp [I3.regs, ipBase, pwBase])
    exact regs_run_keep hm' (by rfl) this
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ihF_iff.mpr ⟨x 0, x 1, x 2, x 3, hpre, he, hst.1, hlv, hip, ?_, ?_, hkb, ?_⟩
    · show SlotsAre _ _ (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ [])
      rw [List.append_nil]; exact SlotsAre.left hsl'
    · refine ip_pair_done (G' := Gp) hpre hlv hip hctx (fun _ _ _ => rfl)
        ⟨List.Perm.refl _, xpair_sorted hlv hip hctx hlt⟩ (hs.keep hst.2)
    · simp only [IpH.regs, RegsAre]; exact ⟨g7, g28, g29, trivial⟩
  · have hS' := slS_eq hsl' (by simp [ipSlots]) hlv hl26
    simp only [bIh, I3.bud, bF, bI0]
    rw [hS, hS', h192, show m'.reg 7 = m'.reg (Fin.ofNat 32 7) from rfl, g7]
    simp only [w, BitVec.toNat_ofNat]
    have : pe m (x 1) (x 0) (x 2) = xe m x := rfl
    rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- `firstA`'s length and `t4 = A.start + firstA.length` as the run computes them. -/
def hF : Sym := .bin .remu (.bin .sub (.var 22) (.var 19)) (.var 23)
def hT4 : Sym := .bin .add hF (.var 19)

section
variable {m mh : Machine} {x : Vars}

/-- The facts at `af88` for the tagging leaves. -/
theorem af88_words (hpre : Pre cfg m) (hlv : LvOk m (x 0) (x 1)) (hip : IpOk m (x 0) (x 1) (x 3) (x 2))
    {G1 Gp : Nat → Nat → Byte} (hctx : PCtx m (x 0) (x 1) (x 3) (x 2) G1 Gp)
    (hR : RegsAre mh (I3.regs m x .af88)) :
    0 < xK m x ∧ xK m x < len m ∧ xf m x + xK m x * xn m x = xmA m x - xa m x ∧
      hF.eval (envF cfg m mh) = w (xf m x) ∧ hT4.eval (envF cfg m mh) = w (xa m x + xf m x) ∧
      (Sym.bin .sub (.var 22) (.var 19)).eval (envF cfg m mh) = w (xmA m x - xa m x) ∧
      (Sym.bin .sub (.var 24) (.var 22)).eval (envF cfg m mh) = w (xe m x - xmA m x) := by
  obtain ⟨ham, hme, hel, hm4⟩ := xpre_bounds hlv hip hctx
  have hl26 := len_lt hpre
  have hK0 : 0 < xK m x := hctx.2.2.2.2.2.2.2.1
  have hKl : xK m x ≤ lS m (x 1) (x 0) := iK_le hip.1 hip.2.1
  have hLl := lS_bounds hlv
  have r19 : mh.reg (Fin.ofNat 32 19) = w (xa m x) := regsAre_get hR (by simp [I3.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = w (xmA m x) := regsAre_get hR (by simp [I3.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w (xK m x) := regsAre_get hR (by simp [I3.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w (xe m x) := regsAre_get hR (by simp [I3.regs])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have eS : (Sym.bin .sub (.var 22) (.var 19)).eval (envF cfg m mh) = w (xmA m x - xa m x) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), v 19 (by decide), r22, r19]
    exact w_sub ham (by omega)
  have eF : hF.eval (envF cfg m mh) = w (xf m x) := by
    simp only [hF, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), v 19 (by decide),
      v 23 (by decide), r22, r19, r23]
    rw [w_sub ham (by omega)]
    exact w_umod (by omega) (by omega)
  refine ⟨hK0, by omega, Nat.mod_add_div _ _, eF, ?_, eS, ?_⟩
  · simp only [hT4, Sym.eval_bin, Sym.eval_var, BinOp.eval, eF, v 19 (by decide), r19, w_add, Nat.add_comm]
  · simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 24 (by decide), v 22 (by decide), r24, r22]
    exact w_sub (by omega) (by omega)

end

theorem B10553.leaf_40b8_1 : LeafGoal B10553.plan B10553.plan.cuts[371]! (B10553.plan.leaves addr% B10553 + 0x40b8)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  obtain ⟨G1, Gp, hctx, hs, hlt1, h10⟩ := hP
  obtain ⟨ham, hme, hel, hm4⟩ := xpre_bounds hlv hip hctx
  obtain ⟨hK0, hKl, hdm, eF, eT4, eS, eA1⟩ := af88_words hpre hlv hip hctx hR
  have hl26 := len_lt hpre
  have hS := slS_eq hsl (by simp [ipSlots]) hlv hl26
  have h192 : sN 192 m mh = xe m x := by
    unfold sN; rw [MergeInPlace.u64_frame (v := w (xe m x)) (SlotsAre.get hsl (by simp [I3.slots]))]
    simp only [w, BitVec.toNat_ofNat]; omega
  have r19 : mh.reg (Fin.ofNat 32 19) = w (xa m x) := regsAre_get hR (by simp [I3.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = w (xmA m x) := regsAre_get hR (by simp [I3.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w (xK m x) := regsAre_get hR (by simp [I3.regs])
  have e19 : rN 19 mh = xa m x := by unfold rN; rw [r19]; simp only [w, BitVec.toNat_ofNat]; omega
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envF, entryEnv] using hc _ List.mem_cons_self)
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have c2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, I3.env] at c1 c2
  have eT4' := eT4
  simp only [hT4, hF] at eT4'
  rw [eT4', Sym.eval_var, v 22 (by decide), r22,
    w_ult (by omega) (by omega)] at c1
  rw [show Sym.eval (envF cfg m mh) (Sym.bin .sub (.var 24) (.var 22)) = _ from eA1, Sym.eval_var,
    v 23 (by decide), r23, w_ult (by omega) (by omega)] at c2
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true', Nat.not_lt] at c1 c2
  have hn0 : xn m x = 0 := by
    rcases Nat.mul_eq_zero.mp (show xK m x * xn m x = 0 by omega) with h | h <;> omega
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have k := regs_run_keep hm' (by rfl) hR
  simp only [I3.regs, RegsAre] at k
  obtain ⟨k9, k18, k19, k20, k22, k23, k24, k25, k27, -⟩ := k
  have g10 : m'.reg (Fin.ofNat 32 10) = w (xf m x) := by rw [ZesuExec.Fn.Rotate.reg_at hm' 10]; exact eF
  have g21 : m'.reg (Fin.ofNat 32 21) = w (min (xK m x) (xe m x - xmA m x)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 21, Nat.min_eq_left (by omega)]
    show (Sym.var 23).eval (envF cfg m mh) = _
    rw [Sym.eval_var, v 23 (by decide), r23]
  have g26 : m'.reg (Fin.ofNat 32 26) = w (xmA m x - xa m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 26]; exact eS
  have g29 : m'.reg (Fin.ofNat 32 29) = w (xa m x + xf m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 29]; exact eT4
  have hR' : RegsAre m' (I3.regs m x .b020) := by
    simp only [I3.regs, RegsAre]
    exact ⟨k9, g10, k18, k19, k20, g21, k22, k23, k24, k25, g26, k27, g29, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 x) (vars16_tail x) hpre he hst.1 hlv hip hsl' ?_ hR'
    exact ⟨G1, Gp, Gp, hctx, hs.keep hst.2, ⟨hlt1, hlt⟩,
      show Gp = tagG Gp (xa m x + xf m x) (xK m x) (xn m x) by rw [hn0, tagG_zero]⟩
  · have hS' := slS_eq hsl' (by simp [ipSlots]) hlv hl26
    have h192' : sN 192 m m' = xe m x := by
      unfold sN; rw [MergeInPlace.u64_frame (v := w (xe m x)) (SlotsAre.get hsl' (by simp [I3.slots]))]
      simp only [w, BitVec.toNat_ofNat]; omega
    have e19' : rN 19 m' = xa m x := by unfold rN; rw [k19]; simp only [w, BitVec.toNat_ofNat]; omega
    have e10' : rN 10 m' = xf m x := by unfold rN; rw [g10]; simp only [w, BitVec.toNat_ofNat]; omega
    simp only [I3.bud, bF, bI0]; rw [hS, hS', h192, h192', e19, e19', e10']
    omega

theorem B10553.leaf_40b8_2 : LeafGoal B10553.plan B10553.plan.cuts[371]! (B10553.plan.leaves addr% B10553 + 0x40b8)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  obtain ⟨G1, Gp, hctx, hs, hlt1, h10⟩ := hP
  obtain ⟨ham, hme, hel, hm4⟩ := xpre_bounds hlv hip hctx
  obtain ⟨hK0, hKl, hdm, eF, eT4, eS, eA1⟩ := af88_words hpre hlv hip hctx hR
  have hl26 := len_lt hpre
  have hS := slS_eq hsl (by simp [ipSlots]) hlv hl26
  have h192 : sN 192 m mh = xe m x := by
    unfold sN; rw [MergeInPlace.u64_frame (v := w (xe m x)) (SlotsAre.get hsl (by simp [I3.slots]))]
    simp only [w, BitVec.toNat_ofNat]; omega
  have r19 : mh.reg (Fin.ofNat 32 19) = w (xa m x) := regsAre_get hR (by simp [I3.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = w (xmA m x) := regsAre_get hR (by simp [I3.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w (xK m x) := regsAre_get hR (by simp [I3.regs])
  have e19 : rN 19 mh = xa m x := by unfold rN; rw [r19]; simp only [w, BitVec.toNat_ofNat]; omega
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envF, entryEnv] using hc _ List.mem_cons_self)
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have c2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, I3.env] at c1 c2
  have eT4' := eT4
  simp only [hT4, hF] at eT4'
  rw [eT4', Sym.eval_var, v 22 (by decide), r22,
    w_ult (by omega) (by omega)] at c1
  rw [show Sym.eval (envF cfg m mh) (Sym.bin .sub (.var 24) (.var 22)) = _ from eA1, Sym.eval_var,
    v 23 (by decide), r23, w_ult (by omega) (by omega)] at c2
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true', Nat.not_lt] at c1 c2
  have hn0 : xn m x = 0 := by
    rcases Nat.mul_eq_zero.mp (show xK m x * xn m x = 0 by omega) with h | h <;> omega
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have k := regs_run_keep hm' (by rfl) hR
  simp only [I3.regs, RegsAre] at k
  obtain ⟨k9, k18, k19, k20, k22, k23, k24, k25, k27, -⟩ := k
  have g10 : m'.reg (Fin.ofNat 32 10) = w (xf m x) := by rw [ZesuExec.Fn.Rotate.reg_at hm' 10]; exact eF
  have g21 : m'.reg (Fin.ofNat 32 21) = w (min (xK m x) (xe m x - xmA m x)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 21, Nat.min_eq_right (by omega)]; exact eA1
  have g26 : m'.reg (Fin.ofNat 32 26) = w (xmA m x - xa m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 26]; exact eS
  have g29 : m'.reg (Fin.ofNat 32 29) = w (xa m x + xf m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 29]; exact eT4
  have hR' : RegsAre m' (I3.regs m x .b020) := by
    simp only [I3.regs, RegsAre]
    exact ⟨k9, g10, k18, k19, k20, g21, k22, k23, k24, k25, g26, k27, g29, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 x) (vars16_tail x) hpre he hst.1 hlv hip hsl' ?_ hR'
    exact ⟨G1, Gp, Gp, hctx, hs.keep hst.2, ⟨hlt1, hlt⟩,
      show Gp = tagG Gp (xa m x + xf m x) (xK m x) (xn m x) by rw [hn0, tagG_zero]⟩
  · have hS' := slS_eq hsl' (by simp [ipSlots]) hlv hl26
    have h192' : sN 192 m m' = xe m x := by
      unfold sN; rw [MergeInPlace.u64_frame (v := w (xe m x)) (SlotsAre.get hsl' (by simp [I3.slots]))]
      simp only [w, BitVec.toNat_ofNat]; omega
    have e19' : rN 19 m' = xa m x := by unfold rN; rw [k19]; simp only [w, BitVec.toNat_ofNat]; omega
    have e10' : rN 10 m' = xf m x := by unfold rN; rw [g10]; simp only [w, BitVec.toNat_ofNat]; omega
    simp only [I3.bud, bF, bI0]; rw [hS, hS', h192, h192', e19, e19', e10']
    omega

/-- The variables with the tagging loop's counter `x 10 = 0`. -/
def x10z (x : Vars) : Vars := fun i => if i = 10 then 0 else x i

theorem B10553.leaf_40b8_3 : LeafGoal B10553.plan B10553.plan.cuts[371]! (B10553.plan.leaves addr% B10553 + 0x40b8)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  obtain ⟨G1, Gp, hctx, hs, hlt1, h10⟩ := hP
  obtain ⟨ham, hme, hel, hm4⟩ := xpre_bounds hlv hip hctx
  obtain ⟨hK0, hKl, hdm, eF, eT4, eS, eA1⟩ := af88_words hpre hlv hip hctx hR
  have hl26 := len_lt hpre
  have hS := slS_eq hsl (by simp [ipSlots]) hlv hl26
  have h192 : sN 192 m mh = xe m x := by
    unfold sN; rw [MergeInPlace.u64_frame (v := w (xe m x)) (SlotsAre.get hsl (by simp [I3.slots]))]
    simp only [w, BitVec.toNat_ofNat]; omega
  have r19 : mh.reg (Fin.ofNat 32 19) = w (xa m x) := regsAre_get hR (by simp [I3.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = w (xmA m x) := regsAre_get hR (by simp [I3.regs])
  have e19 : rN 19 mh = xa m x := by unfold rN; rw [r19]; simp only [w, BitVec.toNat_ofNat]; omega
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envF, entryEnv] using hc _ List.mem_cons_self)
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, I3.env] at c1
  have eT4' := eT4
  simp only [hT4, hF] at eT4'
  rw [eT4', Sym.eval_var, v 22 (by decide), r22,
    w_ult (by omega) (by omega)] at c1
  simp only [decide_eq_true_eq] at c1
  have hn0 : 0 < xn m x := by
    rcases Nat.eq_zero_or_pos (xn m x) with h | h
    · rw [h, Nat.mul_zero] at hdm; omega
    · exact h
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have k := regs_run_keep hm' (by rfl) hR
  simp only [I3.regs, RegsAre] at k
  obtain ⟨k9, k18, k19, k20, k22, k23, k24, k25, k27, -⟩ := k
  have g10 : m'.reg (Fin.ofNat 32 10) = w (xf m x) := by rw [ZesuExec.Fn.Rotate.reg_at hm' 10]; exact eF
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m 0 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; exact slot_init hsl (by simp [ipSlots])
  have g12 : m'.reg (Fin.ofNat 32 12) = w (xa m x + xf m x + 0 * xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 12, Nat.zero_mul, Nat.add_zero]; exact eT4
  have g26 : m'.reg (Fin.ofNat 32 26) = w (xmA m x - xa m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 26]; exact eS
  have g29 : m'.reg (Fin.ofNat 32 29) = w (xa m x + xf m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 29]; exact eT4
  have hR' : RegsAre m' (I3.regs m (x10z x) .afd4) := by
    simp only [I3.regs, RegsAre]
    exact ⟨k9, g10, g11, g12, k18, k19, k20, k22, k23, k24, k25, g26, k27, g29, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (x10z x)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ hR'
    exact ⟨G1, Gp, Gp, hctx, hs.keep hst.2, ⟨hlt1, hlt⟩,
      show Gp = tagG Gp (xa m x + xf m x) (xK m x) 0 by rw [tagG_zero], hn0⟩
  · have hS' := slS_eq hsl' (by simp [ipSlots]) hlv hl26
    have h192' : sN 192 m m' = xe m x := by
      unfold sN; rw [MergeInPlace.u64_frame (v := w (xe m x)) (SlotsAre.get hsl' (by simp [I3.slots]))]
      simp only [w, BitVec.toNat_ofNat]; omega
    have e19' : rN 19 m' = xa m x := by unfold rN; rw [k19]; simp only [w, BitVec.toNat_ofNat]; omega
    have e22' : rN 22 m' = xmA m x := by unfold rN; rw [k22]; simp only [w, BitVec.toNat_ofNat]; omega
    have e12' : rN 12 m' = xa m x + xf m x := by
      unfold rN; rw [g12, Nat.zero_mul, Nat.add_zero]; simp only [w, BitVec.toNat_ofNat]; omega
    simp only [I3.bud, bF, bI0]; rw [hS, hS', h192, h192', e19, e19', e22', e12']
    omega

/-! ## `B10553+0x4104` → the tag swap's byte loop `B10553+0x4114` (byte `0`) -/

/-- The variables with the byte counter `x 11 = 0`. -/
def x11z (x : Vars) : Vars := fun i => if i = 11 then 0 else x i

theorem B10553.leaf_4104_0 : LeafGoal B10553.plan B10553.plan.cuts[372]! (B10553.plan.leaves addr% B10553 + 0x4104)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  obtain ⟨G1, Gp, G, hctx, hs, hneed, hG, hk⟩ := hP
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r9 : mh.reg (Fin.ofNat 32 9) = ptr m + w 0 := regsAre_get hR (by simp [I3.regs])
  have r11 : mh.reg (Fin.ofNat 32 11) = ip m (x 10) := regsAre_get hR (by simp [I3.regs])
  have r12 : mh.reg (Fin.ofNat 32 12) = w (xa m x + xf m x + x 10 * xK m x) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  have k := regs_run_keep hm' (by rfl) hR
  simp only [I3.regs, RegsAre] at k
  obtain ⟨k9, k10, k11, k12, k18, k19, k20, k22, k23, k24, k25, k26, k27, k29, -⟩ := k
  have g13 : m'.reg (Fin.ofNat 32 13) = w 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 13]; rfl
  have g14 : m'.reg (Fin.ofNat 32 14) = ip m (xa m x + xf m x + x 10 * xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 14]
    show (Sym.bin .add (.var 9) (.bin .mul (.var 12) (.var 27))).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 12 (by decide),
      v 27 (by decide), r9, r12, r27, w_mul]
    rw [BitVec.add_assoc, w_add, Nat.zero_add, Nat.mul_comm]
  have g15 : m'.reg (Fin.ofNat 32 15) = ip m (x 10) + w 0 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 15]
    show (Sym.var 11).eval (envF cfg m mh) = _
    rw [Sym.eval_var, v 11 (by decide), r11]; simp
  have hR' : RegsAre m' (I3.regs m (x11z x) .afe4) := by
    simp only [I3.regs, RegsAre]
    exact ⟨k9, k10, k11, k12, g13, g14, g15, k18, k19, k20, k22, k23, k24, k25, k26, k27, k29, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (x11z x)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ hR'
    refine ⟨G1, Gp, G, hctx, hs.keep hst.2, hneed, ?_⟩
    show G = xchB (x 10) (xa m x + xf m x + x 10 * xK m x) 0 (tagG Gp (xa m x + xf m x) (xK m x) (x 10)) ∧
      x 10 < xn m x ∧ 0 < cfg.E
    rw [xchB_zero]; exact ⟨hG, hk, by rw [cfgE]; decide⟩
  · have e13 : rN 13 m' = 0 := by unfold rN; rw [g13]; rfl
    have hl26 := len_lt hpre
    have hS := slS_eq hsl (by simp [ipSlots]) hlv hl26
    have hS' := slS_eq hsl' (by simp [ipSlots]) hlv hl26
    have h192 : sN 192 m mh = sN 192 m m' := by
      unfold sN
      rw [MergeInPlace.u64_frame (v := w (pe m (x 1) (x 0) (x 2))) (SlotsAre.get hsl (by simp [I3.slots])),
        MergeInPlace.u64_frame (v := w (pe m (x 1) (x 0) (x 2))) (SlotsAre.get hsl' (by simp [I3.slots]))]
    have e : ∀ r ∈ [12, 19, 22], rN r m' = rN r mh := by
      intro r hr
      unfold rN
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [k12, r12]
      · rw [k19, regsAre_get hR (r := 19) (v := w (xa m x)) (by simp [I3.regs])]
      · rw [k22, regsAre_get hR (r := 22) (v := w (xmA m x)) (by simp [I3.regs])]
    simp only [I3.bud, bF, bI0]
    rw [hS, hS', h192, e13, e 12 (by simp), e 19 (by simp), e 22 (by simp)]
    omega

end ZesuExec.Fn.SortBlock.C10553
