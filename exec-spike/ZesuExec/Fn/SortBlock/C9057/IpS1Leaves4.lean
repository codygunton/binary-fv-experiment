import ZesuExec.Fn.SortBlock.C9057.IpS1Leaves3
import ZesuExec.Fn.SortBlock.IpRollPair

/-!
# `sort.block.block__anon_9057`: the pair done without a merge (S33 segment 1; plan 320, 323, 324)

* `rC` (`B9057+0x4f34`, reversing `[A.start, B.end)`): after the last swap the three reversals are
  the rotation (`pwRot3`, 10553's `rotG`), a sorted permutation of the pair (`pair_rot`), so the
  pair is done (`B9057+0x49bc`, `IpPair (j+1)` by `ippair_step`);
* `B9057+0x4b38` with `lt(items[B.end-1], items[A.start])` false → `lt(items[A.end], items[A.end-1])`
  → `B9057+0x50a0` (`k`);
* `B9057+0x50a0`: false → the pair already in order (`pair_keep`), done; the exits to the merge's
  `B9057+0x58b4` with `firstA.end ≥ A.end` are infeasible (arithmetic: `|A| ≥ s ≥ block_size`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (Sorted ltBy)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs revAt rev)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR w_ult w_add pa pb pe pn0 pnn pfl)

set_option maxRecDepth 8000

/-! ## The pair's model -/

/-- A sub-range of a range is a sublist. -/
theorem s1_rowsAt_sublist {E : Nat} (G : Nat → Nat → Byte) {a N b l : Nat} (h1 : a ≤ b)
    (h2 : b + l ≤ a + N) : (rowsAt E G b l).Sublist (rowsAt E G a N) := by
  rw [show N = (b - a) + (l + (a + N - b - l)) by omega, rowsAt_add, rowsAt_add,
    show a + (b - a) = b by omega]
  exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

theorem s1_sorted_sub {E : Nat} {key : List Byte → List Byte} {G : Nat → Nat → Byte}
    {a N b l : Nat} (hs : Sorted key (rowsAt E G a N)) (h1 : a ≤ b) (h2 : b + l ≤ a + N) :
    Sorted key (rowsAt E G b l) :=
  List.Pairwise.sublist (s1_rowsAt_sublist G h1 h2) hs

/-- `A`, `B` of pair `j` are sorted in the items after `j` pairs. -/
theorem s1_sorted_AB {m : Machine} {g D s j : Nat} {G1 Gc : Nat → Nat → Byte}
    (hpre : Pre cfg m) (hlv : LvOk m g D) (hip : IpOk9 m g D s j)
    (hp : IpPair cfg (G0 cfg m) (len m / D) (len m % D) D g (iF m D g s) (iB m D g s) j G1 Gc) :
    Sorted cfg.key (rowsAt cfg.E Gc (ia m D g s j) (pb m D g j - ia m D g s j)) ∧
      Sorted cfg.key (rowsAt cfg.E Gc (pb m D g j) (pe m D g j - pb m D g j)) := by
  obtain ⟨hL, hsq, hj⟩ := hip
  obtain ⟨-, -, -, -, -, hsrt⟩ := hp
  obtain ⟨hab, hbe, hel, hle⟩ := C10553.pair_bounds hlv hj
  obtain ⟨h21, hB2, h2B, hFdef, hBF, hFL, hLn, -, hss⟩ := i2_sizes hpre hlv hL hsq
  have h1 : lv (len m / D) (len m % D) D g 1 = lS m D g := C10553.lv_one
  have h0 : lv (len m / D) (len m % D) D g 0 = 0 := C10553.lv_zero'
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have hs0 := hsrt 0 (Nat.le_refl _) (by have := hlv.2.2.2.2.2.1; omega)
      simp only [lvRows, h0, h1, Nat.sub_zero] at hs0
      rw [show ia m D g s 0 = iF m D g s from if_pos rfl, show pb m D g 0 = lS m D g from C10553.lv_one]
      exact s1_sorted_sub hs0 (Nat.zero_le _) (by omega)
    · have hs0 := hsrt (2 * j) (Nat.le_refl _) (by rw [Nat.add_mul]; rw [Nat.add_mul] at hle; omega)
      rw [show ia m D g s j = pa m D g j from if_neg (by omega)]
      exact hs0
  · exact hsrt (2 * j + 1) (by omega) (by rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega]; exact hle)

/-- Pair `j` done: the items `G'` a sorted permutation of `[A.start, B.end)`, the rest kept. -/
theorem s1_pair_done {m mh : Machine} {g D s j : Nat} {G1 Gp G' : Nat → Nat → Byte}
    (hpre : Pre cfg m) (hlv : LvOk m g D) (hip : IpOk9 m g D s j)
    (hG1 : MInv cfg (G0 cfg m) (len m / D) (len m % D) D g G1)
    (hp : IpPair cfg (G0 cfg m) (len m / D) (len m % D) D g (iF m D g s) (iB m D g s) j G1 Gp)
    (hout : ∀ e o, (e < ia m D g s j ∨ pe m D g j ≤ e) → G' e o = Gp e o)
    (hpair : SortedPerm cfg.key (rowsAt cfg.E Gp (ia m D g s j) (pe m D g j - ia m D g s j))
      (rowsAt cfg.E G' (ia m D g s j) (pe m D g j - ia m D g s j)))
    (hs : SliceIs cfg.E (len m) (ptr m) mh G') : IpIt9 m mh g D s (j + 1) := by
  have hR := C10553.lv_sR hlv
  obtain ⟨-, -, -, hj2⟩ := C10553.pair_bounds hlv hip.2.2
  obtain ⟨h21, hB2, h2B, hFdef, hBF, hFL, hLn, -, hss⟩ := i2_sizes hpre hlv hip.1 hip.2.1
  obtain ⟨h1, -, h3, h4, hl28, hpa, -⟩ := ip9_bounds hpre hlv hip
  have hl1 : lv (len m / D) (len m % D) D g 1 = lS m D g := C10553.lv_one
  have h12 : lv (len m / D) (len m % D) D g 1 ≤ lv (len m / D) (len m % D) D g (2 * 1) := lv_mono hR (by omega)
  have epe : pe m D g j = lv (len m / D) (len m % D) D g (2 * j + 2) := rfl
  have hFa : iF m D g s ≤ ia m D g s j := by
    by_cases h0 : j = 0
    · subst h0; exact Nat.le_of_eq (if_pos rfl).symm
    · have := lv_mono (S := len m / D) (R := len m % D) (D := D) (g := g) hR (show 2 * 1 ≤ 2 * j by omega)
      rw [show ia m D g s j = pa m D g j from if_neg h0]
      show iF m D g s ≤ lv (len m / D) (len m % D) D g (2 * j)
      omega
  refine ⟨G1, G', hG1, ippair_step (a := ia m D g s j) hR hp hj2 hBF (by rw [lv_two]; omega) rfl hFa
    (by rw [← epe]; omega) (fun e o he => hout e o (by rw [← epe] at he; omega)) ?_ hpair, hs⟩
  rw [rowsAt_congr' (G' := Gp) fun e _ he o => hout e o (.inl (by omega))]

/-- The rotation of two sorted runs with `lt(B.last, A.first)`: a sorted permutation. -/
theorem s1_rot_perm {Gc : Nat → Nat → Byte} {a b e : Nat} (hab : a < b) (hbe : b < e)
    (hA : Sorted cfg.key (rowsAt cfg.E Gc a (b - a))) (hB : Sorted cfg.key (rowsAt cfg.E Gc b (e - b)))
    (hlt : ltR Gc (e - 1) a = true) :
    SortedPerm cfg.key (rowsAt cfg.E Gc a (e - a)) (rowsAt cfg.E (C10553.rotG Gc a b e) a (e - a)) := by
  rw [C10553.rowsAt_rotG Gc (by omega) hbe,
    ← rowsAt_cat Gc (show a + (b - a) = b by omega) (show (b - a) + (e - b) = e - a by omega)]
  refine pair_rot hA hB ?_
  obtain ⟨x, hx⟩ : ∃ x, b - a = x + 1 := ⟨b - a - 1, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, e - b = y + 1 := ⟨e - b - 1, by omega⟩
  rw [hx, C10553.rowsAt_cons] at hA ⊢
  rw [hy, C10553.rowsAt_snoc] at hB ⊢
  rw [show b + y = e - 1 by omega] at hB ⊢
  exact pair_rot_all hA hB hlt

/-- Two sorted runs with not `lt(B.first, A.last)`: already sorted. -/
theorem s1_keep_perm {Gc : Nat → Nat → Byte} {a b e : Nat} (hab : a < b) (hbe : b < e)
    (hA : Sorted cfg.key (rowsAt cfg.E Gc a (b - a))) (hB : Sorted cfg.key (rowsAt cfg.E Gc b (e - b)))
    (hlt : ltR Gc b (b - 1) = false) :
    SortedPerm cfg.key (rowsAt cfg.E Gc a (e - a)) (rowsAt cfg.E Gc a (e - a)) := by
  refine ⟨List.Perm.refl _, ?_⟩
  rw [← rowsAt_cat Gc (show a + (b - a) = b by omega) (show (b - a) + (e - b) = e - a by omega)]
  refine pair_keep hA hB ?_
  obtain ⟨x, hx⟩ : ∃ x, b - a = x + 1 := ⟨b - a - 1, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, e - b = y + 1 := ⟨e - b - 1, by omega⟩
  rw [hx, C10553.rowsAt_snoc] at hA ⊢
  rw [hy, C10553.rowsAt_cons] at hB ⊢
  rw [show a + x = b - 1 by omega] at hA ⊢
  exact pair_keep_all hA hB hlt

/-- The done phase's slots inside a body phase's. -/
theorem s1_slotsDone {mh : Machine} {m : Machine} {g D j s : Nat} {L : List (Nat × Word)}
    (h : SlotsAre mh (frame cfg m) (ip9BS m g D j s ++ L)) :
    SlotsAre mh (frame cfg m) (ip3S m g D s ++ IpH9.slots m g D j .done) :=
  SlotsAre.left (L' := [(208, w (pe m D g j)), (384, w (24 * ia m D g s j))]) (SlotsAre.left h)

/-! ## `rC` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_4f34_0 : LeafGoal B9057.plan B9057.plan.cuts[323]! (B9057.plan.leaves addr% B9057 + 0x4f34)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, t, hpre, hpc, hcom, hlv, ⟨hip, ht⟩, hsl, ⟨G1, Gc, hG1, hp, hs, hlt⟩, hr⟩ := ip9BF_iff.mp hA
  obtain ⟨h1, -, h3, h4, hl28, -⟩ := ip9_bounds hpre hlv hip
  simp only [Ip9B.regs, RegsAre] at hr
  obtain ⟨r1, r10, r11, r18, r27, -⟩ := hr
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_ptr, swVars, swBase1, r10, r11] at hc0
  rw [pSubC, ip, pAddInt (y := 24 * (ia m D g s j + t) + 35) (by omega), ip, add_w_add,
    pNe (by omega) (by omega)] at hc0
  have hS := lvSlS hsl (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
  obtain ⟨h208, hwp, h384⟩ := s1WP (L := [(352, _), (184, _), (328, _)]) (by simpa [Ip9B.slots] using hsl) hl28 h4
    (by omega)
  have hw := ipDiff24 m (c := 11)
    (show ia m D g s j + t ≤ ia m D g s j + (pe m D g j - ia m D g s j) / 2 by omega) (by omega)
  refine ⟨by simp, by dsimp only; unfold bQ9; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := pe m D g j - 1 - t) (y := ia m D g s j + t) (by rw [r18]; exact pSubC _ _)
    (by rw [r10]; exact pSubC _ _) (by omega) (by omega) (by omega) hs
  rw [swG_revAt _ (by omega) (.inr ⟨by omega, by omega⟩)] at hs'
  have hsl' := slots_frame hfk s1RotFrame hsl
  have g10 : m'.reg (Fin.ofNat 32 10) = ip m (ia m D g s j + (t + 1)) + w 11 := by
    rw [Rotate.reg_at hm' 10]; show (Sym.ptr 1 35).eval _ = _
    rw [Sym.eval_ptr, swBase1, r10, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have g18 : m'.reg (Fin.ofNat 32 18) = ip m (pe m D g j - 1 - (t + 1)) + w 12 := by
    rw [Rotate.reg_at hm' 18]; show (Sym.ptr 0 (-12)).eval _ = _
    rw [Sym.eval_ptr, swBase0, r18, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have g1 := (Rotate.reg_at hm' 1).trans r1
  have g11 := (Rotate.reg_at hm' 11).trans r11
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip9BF_iff.mpr ⟨g, D, j, s, t + 1, hpre, he, hcom', hlv, ⟨hip, by omega⟩, hsl',
      ⟨G1, Gc, hG1, hp, hs', hlt⟩, ?_⟩
    simp only [Ip9B.regs, RegsAre]
    exact ⟨g1, g10, g11, g18, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · have hS' := lvSlS hsl' (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
    obtain ⟨h208', hwp', h384'⟩ := s1WP (L := [(352, _), (184, _), (328, _)]) (by simpa [Ip9B.slots] using hsl')
      hl28 h4 (by omega)
    have hw' := ipDiff24 m (c := 11)
      (show ia m D g s j + (t + 1) ≤ ia m D g s j + (pe m D g j - ia m D g s j) / 2 by omega) (by omega)
    unfold bQ9 wR bI0; dsimp only
    rw [hS, hS', h208, h208', h384, h384', g11, g10, r11, r10, hw, hw']
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_4f34_1 : LeafGoal B9057.plan B9057.plan.cuts[323]! (B9057.plan.leaves addr% B9057 + 0x4f34)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, t, hpre, hpc, hcom, hlv, ⟨hip, ht⟩, hsl, ⟨G1, Gc, hG1, hp, hs, hlt⟩, hr⟩ := ip9BF_iff.mp hA
  obtain ⟨h1, -, h3, h4, hl28, -⟩ := ip9_bounds hpre hlv hip
  simp only [Ip9B.regs, RegsAre] at hr
  obtain ⟨r1, r10, r11, r18, r27, -⟩ := hr
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_ptr, swVars, swBase1, r10, r11] at hc0
  rw [pSubC, ip, pAddInt (y := 24 * (ia m D g s j + t) + 35) (by omega), ip, add_w_add,
    pBeq (by omega) (by omega)] at hc0
  have hS := lvSlS hsl (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
  obtain ⟨h208, hwp, h384⟩ := s1WP (L := [(352, _), (184, _), (328, _)]) (by simpa [Ip9B.slots] using hsl) hl28 h4
    (by omega)
  have hw := ipDiff24 m (c := 11)
    (show ia m D g s j + t ≤ ia m D g s j + (pe m D g j - ia m D g s j) / 2 by omega) (by omega)
  obtain ⟨hA', hB'⟩ := s1_sorted_AB hpre hlv hip hp
  refine ⟨by simp, by dsimp only; unfold bQ9; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := pe m D g j - 1 - t) (y := ia m D g s j + t) (by rw [r18]; exact pSubC _ _)
    (by rw [r10]; exact pSubC _ _) (by omega) (by omega) (by omega) hs
  rw [swG_revAt _ (by omega) (.inr ⟨by omega, by omega⟩),
    show t + 1 = (pe m D g j - ia m D g s j) / 2 by omega, Rotate.revAt_full, pwRot3 Gc (by omega) (by omega)] at hs'
  have hsl' := slots_frame hfk s1RotFrame hsl
  have hslD := s1_slotsDone (L := [(352, _), (184, _), (328, _)]) (by simpa [Ip9B.slots] using hsl')
  have g1 := (Rotate.reg_at hm' 1).trans r1
  have hit := s1_pair_done hpre hlv hip hG1 hp (G' := C10553.rotG Gc (ia m D g s j) (pb m D g j) (pe m D g j))
    (fun e o he => by
      have : ¬ (ia m D g s j ≤ e ∧ e < pe m D g j) := by omega
      simp only [C10553.rotG, this, if_false])
    (s1_rot_perm (by omega) (by omega) hA' hB' hlt) hs'
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ih9F_iff.mpr ⟨g, D, j, s, hpre, he, hcom', hlv, hip, hslD, hit,
      g1, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · have hS' := lvSlS hslD (by simp [ip3S, i1B, IpH9.slots]) hlv hl28
    unfold bQ9 bPq wR bI0; dsimp only
    rw [hS, hS', h208, h384, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1, r11, r10, hw,
      C10553.w_toNat (x := pe m D g j) (by omega)]
    omega

/-! ## `B9057+0x4b38` false → `lt(items[A.end], items[A.end - 1])` -/

/-- `&items[x] − 24`. -/
theorem s1_ipPred {m : Machine} {x : Nat} (hx : 1 ≤ x) (h : 24 * x < 2 ^ 64) :
    ip m x + BitVec.ofNat 64 18446744073709551592 = ip m (x - 1) := by
  unfold ip
  rw [show BitVec.ofNat 64 18446744073709551592 = w 18446744073709551592 from rfl, add_w_add]
  refine congrArg (ptr m + ·) (BitVec.eq_of_toNat_eq ?_)
  simp only [w, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_4b38_0 : LeafGoal B9057.plan B9057.plan.cuts[320]! (B9057.plan.leaves addr% B9057 + 0x4b38)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, t, hpre, hpc, hcom, hlv, hip, hsl, ⟨G1, Gc, hG1, hp, hs, h10⟩, hr⟩ := ip9BF_iff.mp hA
  obtain ⟨h1, -, h3, h4, hl28, -⟩ := ip9_bounds hpre hlv hip
  have hr' := hr
  simp only [Ip9B.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r22, r27, -⟩ := hr'
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hS := lvSlS hsl (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
  obtain ⟨h208, hwp, h384⟩ := s1WP (L := []) (by simpa [Ip9B.slots] using hsl) hl28 h4 (by omega)
  refine ⟨by simp, by dsimp only; unfold bQ9; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hik⟩ := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hk0 := lvSlotsKeep hm' (by decide) (by rfl) hsl
  have f352 := lvU64Val hm' (by decide) (off := 352) rfl (by decide)
    ((Sym.eval_var _ _).trans ((v 22 (by decide)).trans r22))
  have hsl' : SlotsAre m' (frame cfg m) (Ip9B.slots m g D j s .k) := by
    simp only [Ip9B.slots]
    exact SlotsAre.append (by simpa [Ip9B.slots] using hk0) ⟨f352, trivial⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hik
  have hk := qRegsRun hm' (l := Ip9B.regs m g D j s 0 .k) (by rfl)
    (by simp only [Ip9B.regs, RegsAre]; exact ⟨r9, r19, r20, r22, r27, trivial⟩)
  have g1 : m'.reg 1 = w addr% B9057 + 0x50a0 := Rotate.reg_at hm' 1
  have e10 : (Sym.bin .add (.var 27) (.bin .sub (.bin .sll (.var 22) (.lit 5)) (.bin .sll (.var 22) (.lit 3)))).eval
      (envF cfg m mh) = ip m (pb m D g j) :=
    w24v (b := .var 27) ((v 27 (by decide)).trans r27) r22 (by decide) (by omega)
  have g10 : m'.reg 10 = ip m (pb m D g j) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, Rotate.reg_at hm' 10]; exact e10
  have g11 : m'.reg 11 = ip m (pb m D g j - 1) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, Rotate.reg_at hm' 11]
    show (Sym.bin .add (Sym.bin .add (.var 27) (.bin .sub (.bin .sll (.var 22) (.lit 5))
      (.bin .sll (.var 22) (.lit 3)))) (.lit 18446744073709551592)).eval _ = _
    rw [Sym.eval_bin, e10, Sym.eval_lit]
    exact s1_ipPred (by omega) (by omega)
  have E1 : EAt m m' (m'.reg 10) Gc (pb m D g j) := .inl ⟨hs', by omega, g10⟩
  have E0 : EAt m m' (m'.reg 11) Gc (pb m D g j - 1) := .inl ⟨hs', by omega, g11⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callE_pre hpre hcom' E1 E0 (by rw [g10, g11]; exact ip_ne (by omega) (by omega) (by omega))
      (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', h10'', hpc'', hcs, hfk, hik'⟩ := callE_post hpre hcom' E1 E0 hpost
  all_goals have hsl'' := slots_frame hfk s1RotFrame hsl'
  all_goals have hk'' := qRegsSaved hcs (by simp [Ip9B.regs]) hk
  · rw [hpc'', g1]; decide
  · exact ip9BF_iff.mpr ⟨g, D, j, s, 0, hpre, by rw [hpc'', g1]; decide, hcom'', hlv, hip, hsl'',
      ⟨G1, Gc, hG1, hp, hs'.keep hik', hlt, h10''⟩, hk''⟩
  · have hS'' := lvSlS hsl'' (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
    obtain ⟨h208'', hwp'', h384''⟩ := s1WP (L := [(352, _)]) (by simpa [Ip9B.slots] using hsl'') hl28 h4 (by omega)
    unfold bQ9 bI0; dsimp only
    rw [hS, hS'', h208, h208'', hwp, hwp'', h384, h384'']
    simp only [ltC, AeLessThan.bound]
    omega

/-! ## `B9057+0x50a0` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_50a0_0 : LeafGoal B9057.plan B9057.plan.cuts[324]! (B9057.plan.leaves addr% B9057 + 0x50a0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, t, hpre, hpc, hcom, hlv, hip, hsl, ⟨G1, Gc, hG1, hp, hs, hlt1, h10⟩, hr⟩ := ip9BF_iff.mp hA
  obtain ⟨h1, -, h3, h4, hl28, -⟩ := ip9_bounds hpre hlv hip
  simp only [Ip9B.regs, RegsAre] at hr
  obtain ⟨r9, r19, r20, r22, r27, -⟩ := hr
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have s208 : (Sym.init 0 208 8).eval (envF cfg m mh) = w (pe m D g j) := lvSlot hsl (by simp [Ip9B.slots, ip9BS])
  have hS := lvSlS hsl (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
  obtain ⟨h208, hwp, h384⟩ := s1WP (L := [(352, _)]) (by simpa [Ip9B.slots] using hsl) hl28 h4 (by omega)
  obtain ⟨hA', hB'⟩ := s1_sorted_AB hpre hlv hip hp
  refine ⟨by simp, by dsimp only; unfold bQ9; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hslD := s1_slotsDone (L := [(352, _)]) (by simpa [Ip9B.slots] using hsl')
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep fun _ _ _ _ => hall _
  have g1 : m'.reg (Fin.ofNat 32 1) = w (pe m D g j) := (Rotate.reg_at hm' 1).trans s208
  have hit := s1_pair_done hpre hlv hip hG1 hp (G' := Gc) (fun _ _ _ => rfl)
    (s1_keep_perm (by omega) (by omega) hA' hB' hlt) hs'
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ih9F_iff.mpr ⟨g, D, j, s, hpre, he, hcom', hlv, hip, hslD, hit,
      g1, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · have hS' := lvSlS hslD (by simp [ip3S, i1B, IpH9.slots]) hlv hl28
    unfold bQ9 bPq bI0
    rw [hS, hS', h208, hwp, h384, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1,
      C10553.w_toNat (x := pe m D g j) (by omega)]
    omega

/-- `firstA.end = A.start + |A| % block_size < A.end`: `|A| ≥ s ≥ block_size`. -/
theorem s1_k_firstA {m mh : Machine} (hA : (ip9BF addr% B9057 + 0x50a0 .k).A m mh)
    (h : (!((mh.reg (Fin.ofNat 32 22) - mh.reg (Fin.ofNat 32 19)).umod ((Sym.init 0 312 8).eval (envF cfg m mh)) +
      mh.reg (Fin.ofNat 32 19)).ult (mh.reg (Fin.ofNat 32 22))) = true) : False := by
  obtain ⟨g, D, j, s, t, hpre, hpc, hcom, hlv, hip, hsl, -, hr⟩ := ip9BF_iff.mp hA
  obtain ⟨h1, h2, h3, h4, hl28, -, hK0, hK, -⟩ := ip9_bounds hpre hlv hip
  simp only [Ip9B.regs, RegsAre] at hr
  obtain ⟨-, r19, -, r22, -⟩ := hr
  have s312 := lvSlot hsl (off := 312) (v := w (ipBlk (lS m D g) s)) (by simp [Ip9B.slots, ip9BS, ip3S])
  rw [r19, r22, s312, wsub (by omega) (by omega)] at h
  have hmod := Nat.mod_lt (pb m D g j - ia m D g s j) hK0
  simp only [BitVec.ult, BitVec.toNat_add, BitVec.umod_eq, BitVec.toNat_umod, w, BitVec.toNat_ofNat, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  rw [Nat.mod_eq_of_lt (show pb m D g j - ia m D g s j < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show ipBlk (lS m D g) s < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show ia m D g s j < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show pb m D g j < 2 ^ 64 by omega)] at h
  rw [Nat.mod_eq_of_lt (show (pb m D g j - ia m D g s j) % ipBlk (lS m D g) s + ia m D g s j < 2 ^ 64 by omega)] at h
  omega

theorem B9057.leaf_50a0_1 : LeafGoal B9057.plan B9057.plan.cuts[324]! (B9057.plan.leaves addr% B9057 + 0x50a0)[1]! := by
  -- infeasible (arithmetic): `firstA.end < A.end`
  leaf_intro
  intro m mh hA hc
  exfalso
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, BinOp.eval, envF_vars cfg m mh 22 (by decide),
    envF_vars cfg m mh 19 (by decide)] at hc1
  exact s1_k_firstA hA hc1

theorem B9057.leaf_50a0_2 : LeafGoal B9057.plan B9057.plan.cuts[324]! (B9057.plan.leaves addr% B9057 + 0x50a0)[2]! := by
  -- infeasible (arithmetic): `firstA.end < A.end`
  leaf_intro
  intro m mh hA hc
  exfalso
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, BinOp.eval, envF_vars cfg m mh 22 (by decide),
    envF_vars cfg m mh 19 (by decide)] at hc1
  exact s1_k_firstA hA hc1

end ZesuExec.Fn.SortBlock.C9057
