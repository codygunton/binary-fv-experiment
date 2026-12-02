import ZesuExec.Fn.SortBlock.C10553.PwLeaves

/-!
# `sort.block.block__anon_10553`: the 2-way cache branch's pair ends (programme plan S28)

* `B10553+0x3458` → `B10553+0x33b0`: `B.first` not below `A.last`, the pair is already in order
  (`pinv_keep`, `pair_keep_all`).
* `B10553+0x3648` → `B10553+0x33b0` (the join after the rest of the cache is copied back).
* `B10553+0x33b0` → the next pair (`B10553+0x33e8`, `B.end < len`) or the level's end (`B10553+0x21d0`,
  every pair merged: `pinv_end`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy Sorted Inv)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 4000

/-! ## Rows of a pair -/

theorem rowsAt_snoc {E : Nat} (G : Nat → Nat → Byte) (a n : Nat) :
    rowsAt E G a (n + 1) = rowsAt E G a n ++ [row E G (a + n)] := by
  unfold rowsAt; rw [List.range_succ, List.map_append]; rfl

theorem rowsAt_cons {E : Nat} (G : Nat → Nat → Byte) (a n : Nat) :
    rowsAt E G a (n + 1) = row E G a :: rowsAt E G (a + 1) n := by
  unfold rowsAt; rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => by simp [Function.comp, Nat.add_assoc, Nat.add_comm 1]

section
variable {m : Machine} {g D j : Nat} {Gc : Nat → Nat → Byte}

theorem lvRows_A : lvRows cfg.E Gc (sS m D) (sR m D) D g (2 * j) =
    rowsAt cfg.E Gc (pa m D g j) (pb m D g j - pa m D g j) := rfl

theorem lvRows_B : lvRows cfg.E Gc (sS m D) (sR m D) D g (2 * j + 1) =
    rowsAt cfg.E Gc (pb m D g j) (pe m D g j - pb m D g j) := by
  simp only [lvRows, pb, pe, show 2 * j + 1 + 1 = 2 * j + 2 by omega]

/-- `B.first` not below `A.last`, both runs sorted: the pair is sorted. -/
theorem pair_sorted_keep (hR : sR m D < D)
    (hinv : PInv cfg (G0 cfg m) (sS m D) (sR m D) D g j Gc) (hj2 : (2 * j + 2) * g ≤ D)
    (hab : pa m D g j < pb m D g j) (hbe : pb m D g j < pe m D g j)
    (h : ltBy cfg.key (row cfg.E Gc (pb m D g j)) (row cfg.E Gc (pb m D g j - 1)) = false) :
    Sorted cfg.key (lvRows cfg.E Gc (sS m D) (sR m D) D (2 * g) j) := by
  obtain ⟨hA, hB⟩ := pinv_pair hinv hj2
  rw [lvRows_two Gc hR]
  rw [lvRows_A] at hA ⊢
  rw [lvRows_B] at hB ⊢
  obtain ⟨a, ha⟩ : ∃ a, pb m D g j - pa m D g j = a + 1 := ⟨pb m D g j - pa m D g j - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, pe m D g j - pb m D g j = b + 1 := ⟨pe m D g j - pb m D g j - 1, by omega⟩
  rw [ha, rowsAt_snoc] at hA ⊢
  rw [hb, rowsAt_cons] at hB ⊢
  have e : pa m D g j + a = pb m D g j - 1 := by omega
  rw [e] at hA ⊢
  exact pair_keep hA hB (pair_keep_all hA hB h)

end

/-! ## Facts of the next pair -/

section
variable {m : Machine} {g D j : Nat}

theorem pn0_succ : pn0 m D g (j + 1) = numAt (sR m D) D ((2 * j + 2) * g) := by
  simp only [pn0, show 2 * (j + 1) = 2 * j + 2 by omega]

theorem pa_succ : pa m D g (j + 1) = pe m D g j := by
  simp only [pa, pe, show 2 * (j + 1) = 2 * j + 2 by omega]

/-- `B.end < len`: another pair follows. -/
theorem pair_next (hlv : LvOk m g D) (hlt : pe m D g j < len m) : 2 * (j + 1) * g < D := by
  have hR : sR m D < D := Nat.mod_lt _ hlv.1
  rcases Nat.lt_or_ge (2 * (j + 1) * g) D with h | h
  · exact h
  · have := decAt_mono (S := sS m D) hR (show D ≤ (2 * j + 2) * g by rw [show 2 * j + 2 = 2 * (j + 1) by omega]; exact h)
    rw [decAt_D hR] at this
    have hl : len m = D * sS m D + sR m D := (Nat.div_add_mod _ _).symm
    simp only [pe, lv] at hlt; omega

/-- `B.end ≥ len`: the level is done. -/
theorem pair_last (hlv : LvOk m g D) (hge : len m ≤ pe m D g j) :
    D ≤ 2 * (j + 1) * g := by
  have hR : sR m D < D := Nat.mod_lt _ hlv.1
  have hS : 0 < sS m D := by
    have := (Nat.le_div_iff_mul_le hlv.1).2 (show 4 * D ≤ len m from hlv.2.1); simp only [sS]; omega
  rcases Nat.lt_or_ge (2 * (j + 1) * g) D with h | h
  · have := decAt_lt_len (S := sS m D) hR hS (k := (2 * j + 2) * g) (by rw [show 2 * j + 2 = 2 * (j + 1) by omega]; exact h)
    have hl : len m = D * sS m D + sR m D := (Nat.div_add_mod _ _).symm
    simp only [pe, lv] at hge; omega
  · exact h

end

/-! ## Runs that keep registers and memory -/

section
variable {m mh m' : Machine} {ss : SState}

/-- Registers a run does not touch. -/
theorem regs_run_keep (hm : Match (envF cfg m mh) ss m') :
    ∀ {l : List (Nat × Word)}, (l.all fun p => decide (p.1 < 32) && decide (ss.reg p.1 = .var p.1)) = true →
      RegsAre mh l → RegsAre m' l
  | [], _, _ => trivial
  | (r, v) :: l, hk, ⟨h1, h2⟩ => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hk
    refine ⟨?_, regs_run_keep hm hk.2 h2⟩
    rw [ZesuExec.Fn.Rotate.reg_at hm r hk.1.1, hk.1.2, Sym.eval_var, envF_vars cfg m mh r hk.1.1]; exact h1

/-- The value a frame slot holds, as the run reads it. -/
theorem slot_init {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) {off : Nat} {v : Word}
    (hm : (off, v) ∈ L) : (Sym.init 0 off 8).eval (envF cfg m mh) = v :=
  init_frame (fun _ => rfl) (SlotsAre.get hs hm)

/-- `bP` read off its register and slot 280. -/
theorem bP_eq {L : List (Nat × Word)} {rp K p g D : Nat} (hs : SlotsAre mh (frame cfg m) L)
    (hm : (280, w (lS m D g)) ∈ L) (hlv : LvOk m g D) (hl : len m < 2 ^ 26)
    (hr : mh.reg (Fin.ofNat 32 rp) = w p) (hp : p ≤ len m) :
    bP rp K m mh = 2 ^ 56 * (31 - Nat.log2 (lS m D g)) + 2 ^ 20 + 2 ^ 30 * (len m - p) + K := by
  unfold bP; rw [slS_eq hs hm hlv hl, hr]; simp only [w, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]

end

/-- `s5 - ((s7 - 1) & D)`: `numerator` after the pair. -/
def eN2 : Sym := .bin .sub (.var 21) (.bin .and (.bin .add (.var 23) (.lit 18446744073709551615)) (.var 20))

/-! ## The leaves -/

theorem B10553.leaf_3458_0 : LeafGoal B10553.plan B10553.plan.cuts[206]! (B10553.plan.leaves addr% B10553 + 0x3458)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨⟨Gc, hinv, hs, hlt1, h10⟩, hj⟩, hb, hr⟩ := pwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, hj2⟩ := pair_bounds hlv hj
  have hR : sR m D < D := Nat.mod_lt _ hlv.1
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hb0 := bP_eq (rp := 24) (K := 100) (p := pa m D g j) hsl (by simp [Pw.slots]) hlv hl26
    (regsAre_get hr (by simp [Pw.regs])) (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hk := regs_run_keep hm' (by rfl) (regsAre_append.mpr ⟨hb, hr⟩)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine pwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, he, hst.1, hlv, h512, hsl',
      ⟨⟨Gc, pinv_keep hR hinv hj2 (pair_sorted_keep hR hinv hj2 (by omega) (by omega) hlt), hs.keep hst.2⟩, hj⟩,
      regsAre_append.mp hk |>.1, ?_⟩
    simp only [Pw.regs, RegsAre]
    exact ⟨regsAre_get hk (by simp [Pw.regs]), regsAre_get hk (by simp [Pw.regs]),
      regsAre_get hk (by simp [Pw.regs]), regsAre_get hk (by simp [Pw.regs]),
      regsAre_get hk (by simp [Pw.regs]), trivial⟩
  · have hb1 := bP_eq (rp := 22) (K := 1200) (p := pe m D g j) hsl' (by simp [Pw.slots]) hlv hl26
      (regsAre_get hk (by simp [Pw.regs])) hel
    rw [hb0, hb1]; omega

theorem B10553.leaf_3648_0 : LeafGoal B10553.plan B10553.plan.cuts[215]! (B10553.plan.leaves addr% B10553 + 0x3648)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨hit, hj⟩, hb, hr⟩ := pwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, hj2⟩ := pair_bounds hlv hj
  have hb0 := bP_eq (rp := 22) (K := 1300) (p := pe m D g j) hsl (by simp [Pw.slots]) hlv hl26
    (regsAre_get hr (by simp [Pw.regs])) hel
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hk := regs_run_keep hm' (by rfl) (regsAre_append.mpr ⟨hb, hr⟩)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact pwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, he, hst.1, hlv, h512, hsl', ⟨pi_keep hst.2 hit, hj⟩,
      regsAre_append.mp hk |>.1, regsAre_append.mp hk |>.2⟩
  · have hb1 := bP_eq (rp := 22) (K := 1200) (p := pe m D g j) hsl' (by simp [Pw.slots]) hlv hl26
      (regsAre_get hk (by simp [Pw.regs])) hel
    rw [hb0, hb1]; omega

section
variable {m mh : Machine} {g D j : Nat}

/-- `numerator` after the pair, from `s5`, `s7`, `D`. -/
theorem n2_word (hlv : LvOk m g D) (hl : len m < 2 ^ 26)
    (r21 : mh.reg (Fin.ofNat 32 21) = w (pnn m D g j)) (r23 : mh.reg (Fin.ofNat 32 23) = pfl m D g j)
    (r20 : mh.reg (Fin.ofNat 32 20) = w D) :
    eN2.eval (envF cfg m mh) = w (pn0 m D g (j + 1)) := by
  have hD := hlv.1
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; omega
  have hnn : pnn m D g j < 2 * D := by
    have := numAt_lt (R := sR m D) hD ((2 * j + 1) * g); have := numAt_lt (R := sR m D) hD g
    simp only [pnn, lR] at *; omega
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  simp only [eN2, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 21 (by decide),
    v 23 (by decide), v 20 (by decide), r21, r23, r20, pfl]
  rw [show (if pnn m D g j < D then (1 : Word) else 0) = w (if pnn m D g j < D then 1 else 0) by
    by_cases h : pnn m D g j < D <;> simp [h], w_add,
    w_subcarry _ (by omega) (by omega) (fun h => by omega), pn0_succ, (pair_succ (m := m) (g := g) (j := j) hD).2.2.2]
  by_cases h : pnn m D g j < D <;> simp only [h, if_true, if_false] <;> congr 1 <;> omega

end

theorem B10553.leaf_33b0_0 : LeafGoal B10553.plan B10553.plan.cuts[208]! (B10553.plan.leaves addr% B10553 + 0x33b0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨hit, hj⟩, hb, hr⟩ := pwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, hj2⟩ := pair_bounds hlv hj
  have hr' := hr
  simp only [Pw.regs, RegsAre] at hr'
  obtain ⟨r20, r21, r22, r23, r25, -⟩ := hr'
  have hb0 := bP_eq (rp := 22) (K := 1200) hsl (by simp [Pw.slots]) hlv hl26 r22 hel
  have s232 := slot_init hsl (off := 232) (v := w (len m)) (by simp [Pw.slots, lvSlots])
  have s264 := slot_init hsl (off := 264) (v := w (lR m D g)) (by simp [Pw.slots])
  have s280 := slot_init hsl (off := 280) (v := w (lS m D g)) (by simp [Pw.slots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, envF_vars cfg m mh 22 (by decide), r22, s232] at hc0
  have hlt : pe m D g j < len m := by
    rw [w_ult (by omega) (by omega)] at hc0; simpa using hc0
  have hj' := pair_next hlv hlt
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkb := regs_run_keep hm' (by rfl) hb
  have g22 : m'.reg (Fin.ofNat 32 22) = w (pe m D g j) := (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22
  exit_intro
  all_goals dsimp only
  · exact he
  · refine pwF_iff.mpr ⟨g, D, j + 1, 0, 0, 0, hpre, he, hst.1, hlv, h512, hsl', ⟨pi_keep hst.2 hit, hj'⟩, hkb, ?_⟩
    simp only [Pw.regs, RegsAre, pa_succ]
    refine ⟨?_, ?_, ?_, (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20, g22,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 10]; exact n2_word hlv hl26 r21 r23 r20
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 14]; exact s264
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 15]; exact s280
  · have hb1 := bP_eq (rp := 22) (K := 1100) hsl' (by simp [Pw.slots]) hlv hl26 g22 hel
    rw [hb0, hb1]; omega

theorem B10553.leaf_33b0_1 : LeafGoal B10553.plan B10553.plan.cuts[208]! (B10553.plan.leaves addr% B10553 + 0x33b0)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨⟨Gc, hinv, hs⟩, hj⟩, hb, hr⟩ := pwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, hj2⟩ := pair_bounds hlv hj
  have hr' := hr
  simp only [Pw.regs, RegsAre] at hr'
  obtain ⟨r20, r21, r22, r23, r25, -⟩ := hr'
  have hb0 := bP_eq (rp := 22) (K := 1200) hsl (by simp [Pw.slots]) hlv hl26 r22 hel
  have s232 := slot_init hsl (off := 232) (v := w (len m)) (by simp [Pw.slots, lvSlots])
  have s264 := slot_init hsl (off := 264) (v := w (lR m D g)) (by simp [Pw.slots])
  have s280 := slot_init hsl (off := 280) (v := w (lS m D g)) (by simp [Pw.slots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, envF_vars cfg m mh 22 (by decide), r22, s232] at hc0
  have hge : len m ≤ pe m D g j := by
    rw [w_ult (by omega) (by omega)] at hc0; simpa using hc0
  have hD2 := pair_last hlv hge
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have g15 : m'.reg (Fin.ofNat 32 15) = w (lS m D g) := by rw [ZesuExec.Fn.Rotate.reg_at hm' 15]; exact s280
  exit_intro
  all_goals dsimp only
  · exact he
  · refine lvF_iff.mpr ⟨g, D, hpre, he, hst.1, hlv, SlotsAre.left (L' := _) hsl',
      ⟨Gc, pinv_end hlv.2.2.2.2.1 hinv hD2, hs.keep hst.2⟩, ?_⟩
    simp only [lvRegs, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, ?_, g15, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20, (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, trivial⟩
    rw [ZesuExec.Fn.Rotate.reg_at hm' 14]; exact s264
  · unfold bLe
    rw [show m'.reg 15 = m'.reg (Fin.ofNat 32 15) from rfl, g15, lv_reg15 hlv hl26, hb0]
    omega

end ZesuExec.Fn.SortBlock.C10553
