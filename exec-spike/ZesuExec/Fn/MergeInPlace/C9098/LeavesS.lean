import ZesuExec.Fn.MergeInPlace.C9098.Lib

/-!
# `sort.block.mergeInPlace__anon_9098`: the searches' leaves

`binaryFirst` (`cFv`, `cF`, `cFr` back to `cF`) and `binaryLast` (`cLv`, `cL`, `cLr`); the calls
of the comparator (`cF`, `cL`) and the latches after it.
-/

namespace ZesuExec.Fn.MergeInPlace.C9098

set_option maxRecDepth 8000
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.Rotate (revAt rev)

/-! ## `binaryFirst`: the call -/

theorem R9098.leaf_bc_0 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[2]! ((R9098.plan img).leaves addr% R9098 + 0xbc)[0]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hFS, hsz, hsl, hcp, hr⟩ hc
  obtain ⟨hRd, has, hf⟩ := id hFS
  obtain ⟨r1, r2, r3, -⟩ := id hRd
  obtain ⟨f1, f2, -, -⟩ := id hf
  lprep
  have hk := Kstep size hsz
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_none hpre hcom (fun a => nw_N) hm' (entryEnv_vars_lt _ _) hso (by decide)
  have hs' := items_keep hs hst.2
  have hcp' : CopyAt m' (f m) 0x58 G as := copy_keep hst.2 hcp
  have g1 : m'.reg 1 = w addr% R9098 + 0xec := by
    rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl]; rgoal
  have g10 : m'.reg 10 = ptr m + w (24 * (curr + size / 2)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl]; rgoal; wgoal
  have g11 : m'.reg 11 = frame cfg m + w 0x58 := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl]; rgoal; wgoal
  simp only [ExitOk] at he
  exit_call xFr img
  · exact he
  · exact callee_preF hpre hst.1 hs' (by omega) (by decide)
      (by unfold RetAligned; rw [g1]; decide) g10 g11
  all_goals rename_i m'' hpost
  all_goals
    have hq := ret_F hpre hst.1 (SlotsAre.same hst.2 hb) hs' hFS hsz (SlotsAre.same hst.2 hsl)
      hcp' (by regs_tac) g10 g11 g1 hpost
  · exact hq.1.1.2.1
  · exact hq.1
  · have hQ := hq.2
    bud

/-! ## `binaryFirst`: the latch -/

theorem R9098.leaf_ec_0 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[3]! ((R9098.plan img).leaves addr% R9098 + 0xec)[0]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hFS, hsz, hsl, hcp, hr⟩ hc
  obtain ⟨hRd, has, hf⟩ := id hFS
  obtain ⟨r1, r2, r3, -⟩ := id hRd
  obtain ⟨f1, f2, -, -⟩ := id hf
  have hf' := first_step (round_sortedB hRd) hf hsz
  lprep
  conds_tac
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_roF hpre hcom hm' hso rfl rfl rfl rfl (by decide)
  simp only [ExitOk] at he
  exit_at xF img
  · exact he
  · cases hlt : ltBy (cfg.key m) (el G (curr + size / 2)) (el G as) <;>
      simp only [hlt, Bool.false_eq_true, if_false, if_true] at hf' hR
    · refine ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, curr, size / 2, items_keep hs hst.2,
        ⟨hRd, has, hf'⟩, by omega, hsl.same hst.2, copy_keep hst.2 hcp, ?_⟩
      regs_tac
    · exact ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, curr + size % 2 + size / 2, size / 2,
        items_keep hs hst.2, ⟨hRd, has, hf'⟩, by omega, hsl.same hst.2, copy_keep hst.2 hcp, by regs_tac⟩
  · bud

/-! ## `binaryLast`: the call -/

theorem R9098.leaf_63c_0 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[10]! ((R9098.plan img).leaves addr% R9098 + 0x63c)[0]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hLS, hsz, hA, hcp, hr⟩ hc
  obtain ⟨hJ, hlt, hl⟩ := id hLS
  obtain ⟨⟨r1, r2, r3, -⟩, has, -⟩ := id hJ
  obtain ⟨l1, l2, -, -⟩ := id hl
  lprep
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_none hpre hcom (fun a => nw_N) hm' (entryEnv_vars_lt _ _) hso (by decide)
  have hs' := items_keep hs hst.2
  have hcp' : CopyAt m' (f m) 0x70 G as := copy_keep hst.2 hcp
  have e22 : ix m' 22 = ix mh 22 := ix_keep (by rgoal)
  have e50 := sl_same hcom hst.1 hst.2 0x50
  have e28 := sl_same hcom hst.1 hst.2 0x28
  have hA' := AsL_eq e50 e28 e22 hA
  have g1 : m'.reg 1 = w addr% R9098 + 0x66c := by
    rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl]; rgoal
  have g10 : m'.reg 10 = frame cfg m + w 0x70 := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl]; rgoal; wgoal
  have g11 : m'.reg 11 = ptr m + w (24 * (curr + size / 2)) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl]; rgoal; wgoal
  simp only [ExitOk] at he
  exit_call xLr img
  · exact he
  · exact callee_preL hpre hst.1 hs' (by omega) (by decide)
      (by unfold RetAligned; rw [g1]; decide) g10 g11
  all_goals rename_i m'' hpost
  all_goals
    have hq := ret_L hpre hst.1 (SlotsAre.same hst.2 hb) hs' hLS hsz hA' hcp' (by regs_tac) g10 g11
      g1 hpost
  · exact hq.1.1.2.1
  · exact hq.1
  · have hQ := And.intro ((QL_eq (m := m) hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2).trans
      (QL_eq (m := m) e50 e28 e22)) hq.2.2.1
    bud

/-! ## `binaryLast`: the latch -/

theorem R9098.leaf_66c_0 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[11]! ((R9098.plan img).leaves addr% R9098 + 0x66c)[0]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hLS, hsz, hA, hcp, hr⟩ hc
  obtain ⟨hJ, hlt, hl⟩ := id hLS
  obtain ⟨⟨r1, r2, r3, -⟩, has, -⟩ := id hJ
  obtain ⟨l1, l2, -, -⟩ := id hl
  have hl' := last_step (round_sortedA hJ.1) hl hsz
  lprep
  conds_tac
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_roF hpre hcom hm' hso rfl rfl rfl rfl (by decide)
  have e22 : ix m' 22 = ix mh 22 := ix_keep (by rgoal)
  have e50 := sl_same hcom hst.1 hst.2 0x50
  have e28 := sl_same hcom hst.1 hst.2 0x28
  have hQ := QL_eq (m := m) e50 e28 e22
  simp only [ExitOk] at he
  exit_at xL img
  · exact he
  · cases hlv : ltBy (cfg.key m) (el G as) (el G (curr + size / 2)) <;>
      simp only [hlv, Bool.false_eq_true, if_false, if_true] at hl' hR
    · exact ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, curr + size % 2 + size / 2, size / 2,
        items_keep hs hst.2, ⟨hJ, hlt, hl'⟩, by omega, AsL_eq e50 e28 e22 hA, copy_keep hst.2 hcp,
        by regs_tac⟩
    · exact ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, curr, size / 2, items_keep hs hst.2,
        ⟨hJ, hlt, hl'⟩, by omega, AsL_eq e50 e28 e22 hA, copy_keep hst.2 hcp, by regs_tac⟩
  · bud

theorem R9098.leaf_66c_1 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[11]! ((R9098.plan img).leaves addr% R9098 + 0x66c)[1]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hLS, hsz, hA, hcp, hr⟩ hc
  obtain ⟨hJ, hlt, hl⟩ := id hLS
  obtain ⟨⟨r1, r2, r3, -⟩, has, -⟩ := id hJ
  obtain ⟨l1, l2, -, -⟩ := id hl
  have hl' := last_step (round_sortedA hJ.1) hl hsz
  cases hlv : ltBy (cfg.key m) (el G as) (el G (curr + size / 2)) <;>
    simp only [hlv, Bool.false_eq_true, if_false, if_true] at hl' hr
  all_goals
    lprep
    conds_tac
    replace hl' := last_zero hl' (by omega)
    have hR' := round_of_last hJ hl' hlt
    refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
    dsimp only at hm' he hso
    have hst := step_roF hpre hcom hm' hso rfl rfl rfl rfl (by decide)
    simp only [ExitOk] at he
    exit_at xEp img
  · exact he
  · exact ⟨hpre, he, hst.1, G, items_keep hs hst.2, round_done hR' (.inl (by omega))⟩
  · bud
  · exact he
  · exact ⟨hpre, he, hst.1, G, items_keep hs hst.2, round_done hR' (.inl (by omega))⟩
  · bud

theorem R9098.leaf_66c_2 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[11]! ((R9098.plan img).leaves addr% R9098 + 0x66c)[2]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hLS, hsz, hA, hcp, hr⟩ hc
  obtain ⟨hJ, hlt, hl⟩ := id hLS
  obtain ⟨⟨r1, r2, r3, -⟩, has, -⟩ := id hJ
  obtain ⟨l1, l2, -, -⟩ := id hl
  have hl' := last_step (round_sortedA hJ.1) hl hsz
  have hQL := QL_of (m := m) hA
  cases hlv : ltBy (cfg.key m) (el G as) (el G (curr + size / 2)) <;>
    simp only [hlv, Bool.false_eq_true, if_false, if_true] at hl' hr
  all_goals
    lprep
    conds_tac
    replace hl' := last_zero hl' (by omega)
    have hc1 := last_curr hl' has
    have hR' := round_of_last hJ hl' hlt
    have hQ := hQL
    refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
    dsimp only at hm' he hso
    have hst := step_frame (keep := kSlots [0x50]) hpre hcom hs hm' hso rfl (by decide) (by decide)
      (by decide) rfl rfl (by decide)
    simp only [ExitOk] at he
  · have hq := Qf_step (be := bE m) (R := Rb m) hc1 (show curr + size % 2 + size / 2 < bE m by omega)
    simp only [Rb, ROT, LST, N, K] at hq
    have h50 : FrameU64 m' (f m) 0x50 (w (24 * (curr + size % 2 + size / 2))) := by
      slotF (.bin .sub (.bin .sll (.bin .add (.bin .and (.bin .add (.bin .and (.var 10) (.lit 1))
        (.lit 18446744073709551615)) (.bin .add (.var 9) (.bin .and (.var 23) (.lit 1)))) (.var 21))
        (.lit 5)) (.bin .sll (.bin .add (.bin .and (.bin .add (.bin .and (.var 10) (.lit 1))
        (.lit 18446744073709551615)) (.bin .add (.var 9) (.bin .and (.var 23) (.lit 1)))) (.var 21))
        (.lit 3)))
    have g21 : m'.reg (Fin.ofNat 32 21) = w (curr + size % 2 + size / 2) := by rgoal; wgoal
    have hQ := And.intro (Q_of (m := m) g21 (by omega)) hQL
    exit_at xFv img
    · exact he
    · exact ⟨⟨hpre, he, hst.1, SlotsAre.keep hst.2.2 (by kdec) hb⟩, G, curr + size % 2 + size / 2, ae,
        hst.2.1, hR', by omega, hlt, ⟨h50, trivial⟩, by regs_tac⟩
    · bud
  · have hq := Qf_step (be := bE m) (R := Rb m) hc1 (show curr < bE m by omega)
    simp only [Rb, ROT, LST, N, K] at hq
    have h50 : FrameU64 m' (f m) 0x50 (w (24 * curr)) := by
      slotF (.bin .sub (.bin .sll (.bin .add (.bin .and (.bin .add (.bin .and (.var 10) (.lit 1))
        (.lit 18446744073709551615)) (.bin .add (.var 9) (.bin .and (.var 23) (.lit 1)))) (.var 21))
        (.lit 5)) (.bin .sll (.bin .add (.bin .and (.bin .add (.bin .and (.var 10) (.lit 1))
        (.lit 18446744073709551615)) (.bin .add (.var 9) (.bin .and (.var 23) (.lit 1)))) (.var 21))
        (.lit 3)))
    have g21 : m'.reg (Fin.ofNat 32 21) = w curr := by rgoal; wgoal
    have hQ := And.intro (Q_of (m := m) g21 (by omega)) hQL
    exit_at xFv img
    · exact he
    · exact ⟨⟨hpre, he, hst.1, SlotsAre.keep hst.2.2 (by kdec) hb⟩, G, curr, ae,
        hst.2.1, hR', by omega, hlt, ⟨h50, trivial⟩, by regs_tac⟩
    · bud

/-! ## The searches' values -/

theorem R9098.leaf_94_0 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[1]! ((R9098.plan img).leaves addr% R9098 + 0x94)[0]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, hs, hRd, has, hae, hsl, hr⟩ hc
  lprep
  conds_tac
  exfalso; omega

theorem R9098.leaf_94_1 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[1]! ((R9098.plan img).leaves addr% R9098 + 0x94)[1]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, hs, hRd, has, hae, hsl, hr⟩ hc
  lprep
  conds_tac
  exfalso; omega

theorem R9098.leaf_94_2 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[1]! ((R9098.plan img).leaves addr% R9098 + 0x94)[2]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, hs, hRd, has, hae, hsl, hr⟩ hc
  lprep
  conds_tac
  exfalso; omega

theorem R9098.leaf_94_3 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[1]! ((R9098.plan img).leaves addr% R9098 + 0x94)[3]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, hs, hRd, has, hae, hsl, hr⟩ hc
  obtain ⟨r1, r2, r3, -⟩ := id hRd
  lprep
  conds_tac
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_copy (r := 11) (e := as) (d := 0x58) (keep := kBut 0x58) hpre hcom hs (by omega)
    (hr.get (r := 11) (v := ptr m + w (24 * as)) (by simp [eqO])) hm' hso rfl (by decide) (by decide)
    (by decide) (by decide) rfl rfl (by decide)
  simp only [ExitOk] at he
  exit_at xF img
  · exact he
  · exact ⟨⟨hpre, he, hst.1, SlotsAre.keep hst.2.2.2 (by kdec) hb⟩, G, as, ae, ae, bE m - ae, hst.2.1,
      ⟨hRd, has, first_init (by omega)⟩, by omega, SlotsAre.keep hst.2.2.2 (by kdec) hsl, hst.2.2.1,
      by regs_tac⟩
  · bud

theorem R9098.leaf_614_0 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[9]! ((R9098.plan img).leaves addr% R9098 + 0x614)[0]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, hs, hJ, hlt, hA, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, -⟩ := id hJ
  lprep
  conds_tac
  exfalso; omega

theorem R9098.leaf_614_2 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[9]! ((R9098.plan img).leaves addr% R9098 + 0x614)[2]! := by
  intro img
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, hs, hJ, hlt, hA, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, -⟩ := id hJ
  lprep
  conds_tac
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_copy (r := 12) (e := as) (d := 0x70) (keep := kBut 0x70) hpre hcom hs (by omega)
    (hr.get (r := 12) (v := ptr m + w (24 * as)) (by simp [eqL])) hm' hso rfl (by decide) (by decide)
    (by decide) (by decide) rfl rfl (by decide)
  have e22 : ix m' 22 = ix mh 22 := ix_keep (by rgoal)
  have e50 := sl_keep hcom hst.1 hst.2.2.2 (off := 0x50) (by decide)
  have e28 := sl_keep hcom hst.1 hst.2.2.2 (off := 0x28) (by decide)
  have hQ := QL_eq (m := m) e50 e28 e22
  simp only [ExitOk] at he
  exit_at xL img
  · exact he
  · exact ⟨⟨hpre, he, hst.1, SlotsAre.keep hst.2.2.2 (by kdec) hb⟩, G, as, ae, as, ae - as, hst.2.1,
      ⟨hJ, hlt, last_init (by omega)⟩, by omega, AsL_eq e50 e28 e22 hA, hst.2.2.1, by regs_tac⟩
  · bud
end ZesuExec.Fn.MergeInPlace.C9098
