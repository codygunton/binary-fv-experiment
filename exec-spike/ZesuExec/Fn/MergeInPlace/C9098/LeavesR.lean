import ZesuExec.Fn.MergeInPlace.C9098.Lib

/-!
# `sort.block.mergeInPlace__anon_9098`: the rotation's leaves

`binaryFirst`'s last latch into the rotation (`cFr` to `cR1`, `cS1`, `cJ0`), the three swap loops
(`cR1`, `cS1`, `cT1`), the joins after the second and third reversal (`cJ0`, `cJ`) and the start
of `binaryLast` (`cJ` to `cLv`, or the epilogue).
-/

namespace ZesuExec.Fn.MergeInPlace.C9098

set_option maxRecDepth 8000
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.Rotate (revAt rev)

/-- `binaryFirst`'s result as the latch computes it. -/
local macro "midS" : term => `((Sym.bin .add (.bin .and (.bin .sra (.bin .sll (.var 10) (.lit 63))
  (.lit 63)) (.bin .add (.var 26) (.bin .and (.var 25) (.lit 1)))) (.var 22) : Sym))

set_option hygiene false in
/-- `conds_tac` for the reversal loops' exits: the last step's `omega` discharges run without
`hc` (its nested word residues make every failed `omega` call slow). -/
macro "conds_rev" : tactic => `(tactic| (
  try simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq, forall_eq_or_imp, SBool.eval,
    List.not_mem_nil, false_implies, implies_true, and_true] at hc
  try simp (disch := decide) only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, Sym.eval_ptr, BinOp.eval,
    eN_v, eF_v, eF_b0, eP_v, eP_b0, eP_b1, eR_v, eR_b0, eR_b1, eR_b2, e0_v,
    hI, hR, Fin.reduceOfNat, Fin.isValue, ofInt_m12, MergeInPlace.add_big, MergeInPlace.mul_big,
    MergeInPlace.add_neg', Nat.reducePow, Nat.reduceSub, BitVec.ofInt_ofNat,
    BitVec.ult, bne_iff_ne, beq_iff_eq, ne_eq, Bool.not_eq_true, decide_eq_true_eq,
    decide_eq_false_iff_not, Bool.not_eq_true', selF, selL, selL', BitVec.zero_add, ↓reduceIte,
    Bool.false_eq_true] at hc
  try simp only [BitVec.toNat_eq] at hc
  try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_shiftLeft,
    BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    BitVec.toNat_and, Nat.and_one_is_mod, Nat.reducePow, Nat.reduceMod, BitVec.toNat_zero,
    wtoNat_zero] at hc
  try simp (disch := (clear hc; omega)) only [Nat.mod_eq_of_lt, MergeInPlace.wsub_mod] at hc))

/-! ## `binaryFirst`'s last latch -/

theorem R9098.leaf_ec_3 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[3]! ((R9098.plan img).leaves addr% R9098 + 0xec)[3]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hFS, hsz, hsl, hcp, hr⟩ hc
  obtain ⟨hRd, has, hf⟩ := id hFS
  obtain ⟨r1, r2, r3, -⟩ := id hRd
  obtain ⟨f1, f2, -, -⟩ := id hf
  have hf' := first_step (round_sortedB hRd) hf hsz
  cases hlt : ltBy (cfg.key m) (el G (curr + size / 2)) (el G as) <;>
    simp only [hlt, Bool.false_eq_true, if_false, if_true] at hf' hr
  all_goals
    lprep
    have hI := And.intro (init_F (c := cfg) h2 (hb.get (off := 0x18) (v := ptr m + w 11) (by simp [baseS])))
      (And.intro (init_F (c := cfg) h2 (hb.get (off := 0x10) (v := ptr m - w 12) (by simp [baseS])))
        (init_F (c := cfg) h2 (hsl.get (off := 0x50) (v := w (24 * as)) (by simp))))
    conds_tac
    replace hf' := first_zero hf' (by omega)
    refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
    dsimp only at hm' he hso
    have hst := step_frame (keep := kSlots [0x28, 0x38, 0x40, 0x48]) hpre hcom hs hm' hso rfl
      (by decide) (by decide) (by decide) rfl rfl (by decide)
    have h28 : FrameU64 m' (f m) 0x28 (w ae) := by slotF (.var 9)
    have h38 : FrameU64 m' (f m) 0x38 (w (ae - as)) := by slotF (.bin .sub (.var 9) (.var 21))
    have h48 : FrameU64 m' (f m) 0x48 (w (8 * ae)) := by slotF (.bin .sll (.var 9) (.lit 3))
    have h40 : FrameU64 m' (f m) 0x40 (w (32 * ae)) := by slotF (.bin .sll (.var 9) (.lit 5))
    have t50 := frame_keep hst.2.2 (by decide) hsl.1
    have hQ := sl_of hst.1 h28
    simp only [ExitOk] at he
    exit_at xR1 img
  · exact he
  · refine ⟨⟨hpre, he, hst.1, SlotsAre.keep hst.2.2 (by kdec) hb⟩, G, as, ae, curr, 0, ?_,
      ⟨hRd, has, hf'⟩, by omega, ⟨t50, h28, h38, h48, h40, trivial⟩, by regs_tac⟩
    rw [Rotate.revAt_zero]; exact hst.2.1
  · bud
  · exact he
  · refine ⟨⟨hpre, he, hst.1, SlotsAre.keep hst.2.2 (by kdec) hb⟩, G, as, ae,
      curr + size % 2 + size / 2, 0, ?_, ⟨hRd, has, hf'⟩, by omega, ⟨t50, h28, h38, h48, h40, trivial⟩,
      by regs_tac⟩
    rw [Rotate.revAt_zero]; exact hst.2.1
  · bud

theorem R9098.leaf_ec_2 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[3]! ((R9098.plan img).leaves addr% R9098 + 0xec)[2]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hFS, hsz, hsl, hcp, hr⟩ hc
  obtain ⟨hRd, has, hf⟩ := id hFS
  obtain ⟨r1, r2, r3, -⟩ := id hRd
  obtain ⟨f1, f2, -, -⟩ := id hf
  have hf' := first_step (round_sortedB hRd) hf hsz
  cases hlt : ltBy (cfg.key m) (el G (curr + size / 2)) (el G as) <;>
    simp only [hlt, Bool.false_eq_true, if_false, if_true] at hf' hr
  all_goals
    lprep
    have hI := And.intro (init_F (c := cfg) h2 (hb.get (off := 0x18) (v := ptr m + w 11) (by simp [baseS])))
      (init_F (c := cfg) h2 (hb.get (off := 0x10) (v := ptr m - w 12) (by simp [baseS])))
    conds_tac
    replace hf' := first_zero hf' (by omega)
    refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
    dsimp only at hm' he hso
    have hst := step_frame (keep := kSlots [0x20, 0x28, 0x30, 0x38, 0x40, 0x48]) hpre hcom hs hm' hso
      rfl (by decide) (by decide) (by decide) rfl rfl (by decide)
    have h28 : FrameU64 m' (f m) 0x28 (w ae) := by slotF (.var 9)
    have t50 := frame_keep hst.2.2 (by decide) hsl.1
    simp only [ExitOk] at he
    exit_at xS1 img
  · exact he
  · have h20 : FrameU64 m' (f m) 0x20 (w (curr - as)) := by slotF (.bin .sub midS (.var 21))
    have h38 : FrameU64 m' (f m) 0x38 (w (8 * curr)) := by slotF (.bin .sll midS (.lit 3))
    have h30 : FrameU64 m' (f m) 0x30 (w (32 * curr)) := by slotF (.bin .sll midS (.lit 5))
    refine ⟨⟨hpre, he, hst.1, SlotsAre.keep hst.2.2 (by kdec) hb⟩, G, as, ae, curr, 0, ?_,
      ⟨hRd, has, hf'⟩, by omega, ⟨t50, h28, h20, h38, h30, trivial⟩, by regs_tac⟩
    rw [Rotate.revAt_zero, Rotate.rev_short G (by omega)]; exact hst.2.1
  · bud
  · exact he
  · have h20 : FrameU64 m' (f m) 0x20 (w (curr + size % 2 + size / 2 - as)) := by
      slotF (.bin .sub midS (.var 21))
    have h38 : FrameU64 m' (f m) 0x38 (w (8 * (curr + size % 2 + size / 2))) := by
      slotF (.bin .sll midS (.lit 3))
    have h30 : FrameU64 m' (f m) 0x30 (w (32 * (curr + size % 2 + size / 2))) := by
      slotF (.bin .sll midS (.lit 5))
    refine ⟨⟨hpre, he, hst.1, SlotsAre.keep hst.2.2 (by kdec) hb⟩, G, as, ae,
      curr + size % 2 + size / 2, 0, ?_, ⟨hRd, has, hf'⟩, by omega, ⟨t50, h28, h20, h38, h30, trivial⟩,
      by regs_tac⟩
    rw [Rotate.revAt_zero, Rotate.rev_short G (by omega)]; exact hst.2.1
  · bud

theorem R9098.leaf_ec_1 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[3]! ((R9098.plan img).leaves addr% R9098 + 0xec)[1]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hFS, hsz, hsl, hcp, hr⟩ hc
  obtain ⟨hRd, has, hf⟩ := id hFS
  obtain ⟨r1, r2, r3, -⟩ := id hRd
  obtain ⟨f1, f2, -, -⟩ := id hf
  have hf' := first_step (round_sortedB hRd) hf hsz
  cases hlt : ltBy (cfg.key m) (el G (curr + size / 2)) (el G as) <;>
    simp only [hlt, Bool.false_eq_true, if_false, if_true] at hf' hr
  all_goals
    lprep
    conds_tac
    replace hf' := first_zero hf' (by omega)
    refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
    dsimp only at hm' he hso
    have hst := step_frame (keep := kSlots [0x20, 0x28, 0x30, 0x38, 0x40, 0x48]) hpre hcom hs hm' hso
      rfl (by decide) (by decide) (by decide) rfl rfl (by decide)
    have h28 : FrameU64 m' (f m) 0x28 (w ae) := by slotF (.var 9)
    have t50 := frame_keep hst.2.2 (by decide) hsl.1
    simp only [ExitOk] at he
    exit_at xJ0 img
  · exact he
  · have h20 : FrameU64 m' (f m) 0x20 (w (curr - as)) := by slotF (.bin .sub midS (.var 21))
    have h38 : FrameU64 m' (f m) 0x38 (w (8 * curr)) := by slotF (.bin .sll midS (.lit 3))
    have h30 : FrameU64 m' (f m) 0x30 (w (32 * curr)) := by slotF (.bin .sll midS (.lit 5))
    refine ⟨⟨hpre, he, hst.1, SlotsAre.keep hst.2.2 (by kdec) hb⟩, G, as, ae, curr, ?_,
      ⟨hRd, has, hf'⟩, ⟨t50, h28, h20, h38, h30, trivial⟩, by regs_tac⟩
    rw [Rotate.rev_short G (by omega), Rotate.rev_short G (by omega)]; exact hst.2.1
  · bud
  · exact he
  · have h20 : FrameU64 m' (f m) 0x20 (w (curr + size % 2 + size / 2 - as)) := by
      slotF (.bin .sub midS (.var 21))
    have h38 : FrameU64 m' (f m) 0x38 (w (8 * (curr + size % 2 + size / 2))) := by
      slotF (.bin .sll midS (.lit 3))
    have h30 : FrameU64 m' (f m) 0x30 (w (32 * (curr + size % 2 + size / 2))) := by
      slotF (.bin .sll midS (.lit 5))
    refine ⟨⟨hpre, he, hst.1, SlotsAre.keep hst.2.2 (by kdec) hb⟩, G, as, ae,
      curr + size % 2 + size / 2, ?_, ⟨hRd, has, hf'⟩, ⟨t50, h28, h20, h38, h30, trivial⟩, by regs_tac⟩
    rw [Rotate.rev_short G (by omega), Rotate.rev_short G (by omega)]; exact hst.2.1
  · bud

/-! ## The first reversal (`A`) -/

theorem R9098.leaf_164_0 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[4]! ((R9098.plan img).leaves addr% R9098 + 0x164)[0]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, i, hs, hM, hi, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  conds_tac
  have hQ := sl_of hcom (hsl.get (off := 0x28) (v := w ae) (by simp [rotS]))
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_swap (keep := List.range 240) (e₁ := as + i) (e₂ := as + (ae - as - 1 - i)) hpre hcom
    hs (by omega) (by omega) (by omega) (by omega) (by omega)
    (hr.get (r := 13) (v := ptr m + w (24 * (as + i) + 11)) (by simp))
    (by rw [show as + (ae - as - 1 - i) = ae - 1 - i by omega]
        exact hr.get (r := 14) (v := ptr m + w (24 * (ae - 1 - i) + 12)) (by simp))
    hm' hso rfl (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide)
  have hit := items_rev hi hst.2.1
  have hsl' := SlotsAre.keep hst.2.2 (by kdec) hsl
  have hQ := And.intro hQ (sl_of hst.1 (hsl'.get (off := 0x28) (v := w ae) (by simp [rotS])))
  simp only [ExitOk] at he
  exit_at xR1 img
  · exact he
  · exact ⟨⟨hpre, he, hst.1, SlotsAre.keep hst.2.2 (by kdec) hb⟩, G, as, ae, mid, i + 1, hit, hM,
      by omega, hsl', by regs_tac⟩
  · bud

theorem R9098.leaf_164_1 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[4]! ((R9098.plan img).leaves addr% R9098 + 0x164)[1]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, i, hs, hM, hi, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  have hI := init_R (c := cfg) (lo := 13) (hi := 14) h2
    (hsl.get (off := 0x38) (v := w (ae - as)) (by simp [rotS]))
  conds_rev
  have hQ := sl_of hcom (hsl.get (off := 0x28) (v := w ae) (by simp [rotS]))
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_swap (keep := kSlots [0x20, 0x30, 0x38]) (e₁ := as + i) (e₂ := as + (ae - as - 1 - i))
    hpre hcom hs (by omega) (by omega) (by omega) (by omega) (by omega)
    (hr.get (r := 13) (v := ptr m + w (24 * (as + i) + 11)) (by simp))
    (by rw [show as + (ae - as - 1 - i) = ae - 1 - i by omega]
        exact hr.get (r := 14) (v := ptr m + w (24 * (ae - 1 - i) + 12)) (by simp))
    hm' hso rfl (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide)
  have hit := items_rev hi hst.2.1
  obtain ⟨t50, t28, -⟩ := SlotsAre.keep (L := rotS as ae) hst.2.2 (by kdec) ⟨hsl.1, hsl.2.1, trivial⟩
  have h20 : FrameU64 m' (f m) 0x20 (w (mid - as)) := by slotR (.bin .sub (.var 22) (.var 21))
  have h38 : FrameU64 m' (f m) 0x38 (w (8 * mid)) := by slotR (.bin .sll (.var 22) (.lit 3))
  have h30 : FrameU64 m' (f m) 0x30 (w (32 * mid)) := by slotR (.bin .sll (.var 22) (.lit 5))
  simp only [ExitOk] at he
  exit_at xJ0 img
  · exact he
  · refine ⟨⟨hpre, he, hst.1, SlotsAre.keep hst.2.2 (by kdec) hb⟩, G, as, ae, mid, ?_, hM,
      ⟨t50, t28, h20, h38, h30, trivial⟩, by regs_tac⟩
    rw [Rotate.rev_short _ (by omega), ← Rotate.revAt_full, show (ae - as) / 2 = i + 1 by omega]
    exact hit
  · bud

theorem R9098.leaf_164_2 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[4]! ((R9098.plan img).leaves addr% R9098 + 0x164)[2]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, i, hs, hM, hi, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  have hI := And.intro (init_R (c := cfg) (lo := 13) (hi := 14) h2
    (hsl.get (off := 0x38) (v := w (ae - as)) (by simp [rotS])))
    (And.intro (init_R (c := cfg) (lo := 13) (hi := 14) h2
      (hsl.get (off := 0x40) (v := w (32 * ae)) (by simp [rotS])))
    (And.intro (init_R (c := cfg) (lo := 13) (hi := 14) h2
      (hsl.get (off := 0x48) (v := w (8 * ae)) (by simp [rotS])))
    (And.intro (init_R (c := cfg) (lo := 13) (hi := 14) h2
      (hb.get (off := 0x18) (v := ptr m + w 11) (by simp [baseS])))
      (init_R (c := cfg) (lo := 13) (hi := 14) h2
        (hb.get (off := 0x10) (v := ptr m - w 12) (by simp [baseS]))))))
  conds_rev
  have hQ := sl_of hcom (hsl.get (off := 0x28) (v := w ae) (by simp [rotS]))
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_swap (keep := kSlots [0x20, 0x30, 0x38]) (e₁ := as + i) (e₂ := as + (ae - as - 1 - i))
    hpre hcom hs (by omega) (by omega) (by omega) (by omega) (by omega)
    (hr.get (r := 13) (v := ptr m + w (24 * (as + i) + 11)) (by simp))
    (by rw [show as + (ae - as - 1 - i) = ae - 1 - i by omega]
        exact hr.get (r := 14) (v := ptr m + w (24 * (ae - 1 - i) + 12)) (by simp))
    hm' hso rfl (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide)
  have hit := items_rev hi hst.2.1
  obtain ⟨t50, t28, -⟩ := SlotsAre.keep (L := rotS as ae) hst.2.2 (by kdec) ⟨hsl.1, hsl.2.1, trivial⟩
  have h20 : FrameU64 m' (f m) 0x20 (w (mid - as)) := by slotR (.bin .sub (.var 22) (.var 21))
  have h38 : FrameU64 m' (f m) 0x38 (w (8 * mid)) := by slotR (.bin .sll (.var 22) (.lit 3))
  have h30 : FrameU64 m' (f m) 0x30 (w (32 * mid)) := by slotR (.bin .sll (.var 22) (.lit 5))
  simp only [ExitOk] at he
  exit_at xS1 img
  · exact he
  · refine ⟨⟨hpre, he, hst.1, SlotsAre.keep hst.2.2 (by kdec) hb⟩, G, as, ae, mid, 0, ?_, hM, by omega,
      ⟨t50, t28, h20, h38, h30, trivial⟩, by regs_tac⟩
    rw [Rotate.revAt_zero, ← Rotate.revAt_full, show (ae - as) / 2 = i + 1 by omega]
    exact hit
  · bud

/-! ## The second reversal (`B[..mid]`) -/

theorem R9098.leaf_314_0 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[5]! ((R9098.plan img).leaves addr% R9098 + 0x314)[0]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, i, hs, hM, hi, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  conds_tac
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_swap (keep := List.range 240) (e₁ := ae + i) (e₂ := ae + (mid - ae - 1 - i)) hpre hcom
    hs (by omega) (by omega) (by omega) (by omega) (by omega)
    (hr.get (r := 10) (v := ptr m + w (24 * (ae + i) + 11)) (by simp))
    (by rw [show ae + (mid - ae - 1 - i) = mid - 1 - i by omega]
        exact hr.get (r := 11) (v := ptr m + w (24 * (mid - 1 - i) + 12)) (by simp))
    hm' hso rfl (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide)
  have hit := items_rev hi hst.2.1
  simp only [ExitOk] at he
  exit_at xS1 img
  · exact he
  · exact ⟨⟨hpre, he, hst.1, SlotsAre.keep hst.2.2 (by kdec) hb⟩, G, as, ae, mid, i + 1, hit, hM,
      by omega, SlotsAre.keep hst.2.2 (by kdec) hsl, by regs_tac⟩
  · bud

theorem R9098.leaf_314_1 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[5]! ((R9098.plan img).leaves addr% R9098 + 0x314)[1]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, i, hs, hM, hi, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  conds_rev
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_swap (keep := List.range 240) (e₁ := ae + i) (e₂ := ae + (mid - ae - 1 - i)) hpre hcom
    hs (by omega) (by omega) (by omega) (by omega) (by omega)
    (hr.get (r := 10) (v := ptr m + w (24 * (ae + i) + 11)) (by simp))
    (by rw [show ae + (mid - ae - 1 - i) = mid - 1 - i by omega]
        exact hr.get (r := 11) (v := ptr m + w (24 * (mid - 1 - i) + 12)) (by simp))
    hm' hso rfl (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide)
  have hit := items_rev hi hst.2.1
  simp only [ExitOk] at he
  exit_at xJ0 img
  · exact he
  · refine ⟨⟨hpre, he, hst.1, SlotsAre.keep hst.2.2 (by kdec) hb⟩, G, as, ae, mid, ?_, hM,
      SlotsAre.keep hst.2.2 (by kdec) hsl, by regs_tac⟩
    rw [← Rotate.revAt_full, show (mid - ae) / 2 = i + 1 by omega]; exact hit
  · bud

/-! ## The third reversal (all of `[as, mid)`) -/

theorem R9098.leaf_460_0 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[6]! ((R9098.plan img).leaves addr% R9098 + 0x460)[0]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, hs, hM, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  have hI := init_F (c := cfg) h2 (hsl.get (off := 0x20) (v := w (mid - as)) (by simp [rotS]))
  conds_tac
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_roF hpre hcom hm' hso rfl rfl rfl rfl (by decide)
  obtain ⟨t50, t28, -⟩ := SlotsAre.same hst.2 hsl
  simp only [ExitOk] at he
  exit_at xJ img
  · exact he
  · refine ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, mid, ?_, hM, ⟨t50, t28, trivial⟩,
      by regs_tac⟩
    unfold R3; rw [Rotate.rev_short _ (by omega)]; exact items_keep hs hst.2
  · bud

theorem R9098.leaf_460_1 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[6]! ((R9098.plan img).leaves addr% R9098 + 0x460)[1]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, hs, hM, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  have hI := And.intro (init_F (c := cfg) h2 (hsl.get (off := 0x20) (v := w (mid - as)) (by simp [rotS])))
    (And.intro (init_F (c := cfg) h2 (hsl.get (off := 0x50) (v := w (24 * as)) (by simp [rotS])))
    (And.intro (init_F (c := cfg) h2 (hsl.get (off := 0x30) (v := w (32 * mid)) (by simp [rotS])))
    (And.intro (init_F (c := cfg) h2 (hsl.get (off := 0x38) (v := w (8 * mid)) (by simp [rotS])))
    (And.intro (init_F (c := cfg) h2 (hb.get (off := 0x18) (v := ptr m + w 11) (by simp [baseS])))
      (init_F (c := cfg) h2 (hb.get (off := 0x10) (v := ptr m - w 12) (by simp [baseS])))))))
  conds_tac
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_roF hpre hcom hm' hso rfl rfl rfl rfl (by decide)
  obtain ⟨t50, t28, -⟩ := SlotsAre.same hst.2 hsl
  simp only [ExitOk] at he
  exit_at xT1 img
  · exact he
  · refine ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, mid, 0, ?_, hM, by omega,
      ⟨t50, t28, trivial⟩, by regs_tac⟩
    rw [Rotate.revAt_zero]; exact items_keep hs hst.2
  · bud

theorem R9098.leaf_4a0_0 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[7]! ((R9098.plan img).leaves addr% R9098 + 0x4a0)[0]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, i, hs, hM, hi, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  conds_tac
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_swap (keep := List.range 240) (e₁ := as + i) (e₂ := as + (mid - as - 1 - i)) hpre hcom
    hs (by omega) (by omega) (by omega) (by omega) (by omega)
    (hr.get (r := 10) (v := ptr m + w (24 * (as + i) + 11)) (by simp))
    (by rw [show as + (mid - as - 1 - i) = mid - 1 - i by omega]
        exact hr.get (r := 11) (v := ptr m + w (24 * (mid - 1 - i) + 12)) (by simp))
    hm' hso rfl (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide)
  have hit := items_rev hi hst.2.1
  simp only [ExitOk] at he
  exit_at xT1 img
  · exact he
  · exact ⟨⟨hpre, he, hst.1, SlotsAre.keep hst.2.2 (by kdec) hb⟩, G, as, ae, mid, i + 1, hit, hM,
      by omega, SlotsAre.keep hst.2.2 (by kdec) hsl, by regs_tac⟩
  · bud

theorem R9098.leaf_4a0_1 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[7]! ((R9098.plan img).leaves addr% R9098 + 0x4a0)[1]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, i, hs, hM, hi, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  conds_rev
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_swap (keep := List.range 240) (e₁ := as + i) (e₂ := as + (mid - as - 1 - i)) hpre hcom
    hs (by omega) (by omega) (by omega) (by omega) (by omega)
    (hr.get (r := 10) (v := ptr m + w (24 * (as + i) + 11)) (by simp))
    (by rw [show as + (mid - as - 1 - i) = mid - 1 - i by omega]
        exact hr.get (r := 11) (v := ptr m + w (24 * (mid - 1 - i) + 12)) (by simp))
    hm' hso rfl (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide)
  have hit := items_rev hi hst.2.1
  simp only [ExitOk] at he
  exit_at xJ img
  · exact he
  · refine ⟨⟨hpre, he, hst.1, SlotsAre.keep hst.2.2 (by kdec) hb⟩, G, as, ae, mid, ?_, hM,
      SlotsAre.keep hst.2.2 (by kdec) hsl, by regs_tac⟩
    unfold R3; rw [← Rotate.revAt_full, show (mid - as) / 2 = i + 1 by omega]; exact hit
  · bud

/-! ## After the rotation -/

theorem R9098.leaf_5ec_0 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[8]! ((R9098.plan img).leaves addr% R9098 + 0x5ec)[0]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, hs, hM, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  have hI := init_F (c := cfg) h2 (hb.get (off := 0) (v := w (bE m)) (by simp [baseS]))
  conds_tac
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_roF hpre hcom hm' hso rfl rfl rfl rfl (by decide)
  simp only [ExitOk] at he
  exit_at xEp img
  · exact he
  · exact ⟨hpre, he, hst.1, R3 G as ae mid, items_keep hs hst.2,
      round_done (join_of_mid hM).1 (.inr (by omega))⟩
  · bud

theorem R9098.leaf_5ec_1 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[8]! ((R9098.plan img).leaves addr% R9098 + 0x5ec)[1]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, hs, hM, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  have hI := And.intro (init_F (c := cfg) h2 (hb.get (off := 0) (v := w (bE m)) (by simp [baseS])))
    (And.intro (init_F (c := cfg) h2 (hb.get (off := 8) (v := ptr m) (by simp [baseS])))
      (init_F (c := cfg) h2 (hsl.get (off := 0x28) (v := w ae) (by simp [rotS]))))
  conds_tac
  have hq := Qf_le (be := bE m) (R := Rb m) (show as ≤ mid - ae + as by omega)
  simp only [Rb, ROT, LST, N, K] at hq
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_roF hpre hcom hm' hso rfl rfl rfl rfl (by decide)
  obtain ⟨t50, t28, -⟩ := SlotsAre.same hst.2 hsl
  have g22 : m'.reg (Fin.ofNat 32 22) = w mid := by rgoal
  have i22 : ix m' 22 = mid := by
    unfold ix; rw [g22, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hA : AsL m' (mid - ae + as) := by
    unfold AsL; rw [sl_of hst.1 t50, sl_of hst.1 t28, i22]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hQ := QL_of (m := m) hA
  simp only [ExitOk] at he
  exit_at xLv img
  · exact he
  · exact ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, R3 G as ae mid, mid - ae + as, mid, items_keep hs hst.2,
      by rw [show mid - ae + as = as + (mid - ae) by omega]; exact join_of_mid hM, by omega, hA,
      by regs_tac⟩
  · bud

end ZesuExec.Fn.MergeInPlace.C9098
