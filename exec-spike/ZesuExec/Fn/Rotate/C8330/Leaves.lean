import ZesuExec.Fn.Rotate.C8330.Vc

/-!
# `mem.rotate__anon_8330`: cut lemmas and leaves

Every item by the shared lemmas of `Fn/Rotate/Cuts.lean` and tactics of `Fn/Rotate/Tac.lean`;
what is this copy's: the cut indices, the inner loops' byte registers, the new loop counters.
The assertions are forms (`C8330/Forms.lean`); the hand-written leaves below go through the
`_iff` lemmas. `zesu_auto R8330` closes the other 7 by `leaf_check` (programme plan S25): the
three outer loop heads to their inner loop, the three inner back edges (one `inner_step`) and
the epilogue (`epi_post`). The 13 below need a slice lemma after the step lemma (`revAt_zero`,
`rev_short`, `slice_next`, `slice_end`), which `leaf_check` does not chain.
-/

namespace ZesuExec.Fn.Rotate.C8330
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Fn.Rotate

/-! ## Cut points -/

theorem R8330.cut_8006464c : CutOK R8330.plan R8330.plan.cuts[0]! := by
  cut_intro; intro m mh hA; obtain ⟨rfl, hpc, hpre⟩ := fE_iff.mp hA
  exact ⟨(cut0_facts hpre).1, (cut0_facts hpre).2, hpre.1, hpc⟩

theorem R8330.cut_80064688 : CutOK R8330.plan R8330.plan.cuts[1]! := by
  cut_intro; intro m mh hA; obtain ⟨-, hpc, hcom, -⟩ := outer_iff.mp hA
  exact ⟨cutO_facts.1, cutO_facts.2, hcom.1, hpc⟩
theorem R8330.cut_800646f8 : CutOK R8330.plan R8330.plan.cuts[3]! := by
  cut_intro; intro m mh hA; obtain ⟨-, hpc, hcom, -⟩ := outer_iff.mp hA
  exact ⟨cutO_facts.1, cutO_facts.2, hcom.1, hpc⟩
theorem R8330.cut_80064758 : CutOK R8330.plan R8330.plan.cuts[5]! := by
  cut_intro; intro m mh hA; obtain ⟨-, hpc, hcom, -⟩ := outer_iff.mp hA
  exact ⟨cutO_facts.1, cutO_facts.2, hcom.1, hpc⟩

theorem R8330.cut_8006469c : CutOK R8330.plan R8330.plan.cuts[2]! := by
  cut_intro; intro m mh hA
  obtain ⟨hpre, hpc, hcom, i, k, hi2, hk, hs, hlo, hhi, -⟩ := inner_iff.mp hA
  have h := cutI_facts hpre (by decide) (by decide) hi2 hk hs hlo hhi
  exact ⟨h.1, h.2, hcom.1, hpc⟩
theorem R8330.cut_8006470c : CutOK R8330.plan R8330.plan.cuts[4]! := by
  cut_intro; intro m mh hA
  obtain ⟨hpre, hpc, hcom, i, k, hi2, hk, hs, hlo, hhi, -⟩ := inner_iff.mp hA
  have h := cutI_facts hpre (by decide) (by decide) hi2 hk hs hlo hhi
  exact ⟨h.1, h.2, hcom.1, hpc⟩
theorem R8330.cut_8006476c : CutOK R8330.plan R8330.plan.cuts[6]! := by
  cut_intro; intro m mh hA
  obtain ⟨hpre, hpc, hcom, i, k, hi2, hk, hs, hlo, hhi, -⟩ := inner_iff.mp hA
  have h := cutI_facts hpre (by decide) (by decide) hi2 hk hs hlo hhi
  exact ⟨h.1, h.2, hcom.1, hpc⟩

theorem R8330.cut_80064798 : CutOK R8330.plan R8330.plan.cuts[7]! := by
  cut_intro; intro m mh hA; obtain ⟨hpre, hpc, hcom, -⟩ := epi_iff.mp hA
  exact ⟨(cutE_facts hpre hcom).1, (cutE_facts hpre hcom).2, hcom.1, hpc⟩

/-! ## Entry (`0x8006464c`): to the epilogue, the third, second, first reversal -/

theorem R8330.leaf_8006464c_0 : LeafGoal R8330.plan R8330.plan.cuts[0]! (R8330.plan.leaves 0x8006464c)[0]! := by
  eprep via fE_iff
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  estep
  exit_intro
  all_goals dsimp only
  · exact he
  · refine epi_iff.mpr ⟨hpre, he, hst.1, ?_⟩
    rw [G3, rev_short _ (by omega), G2, rev_short _ (by omega), G1, rev_short _ (by omega)]
    exact hst.2
  · simp [bound]

theorem R8330.leaf_8006464c_1 : LeafGoal R8330.plan R8330.plan.cuts[0]! (R8330.plan.leaves 0x8006464c)[1]! := by
  eprep via fE_iff
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  estep
  exit_intro
  all_goals dsimp only
  · exact he
  · refine outer_iff.mpr ⟨hpre, he, hst.1, 0, by simp [Ph.L]; omega, ?_, by regs_tac⟩
    rw [revAt_zero]
    show SliceIs _ _ _ _ (G2 cfg mh)
    rw [G2, rev_short _ (by omega), G1, rev_short _ (by omega)]
    exact hst.2
  · bud

theorem R8330.leaf_8006464c_2 : LeafGoal R8330.plan R8330.plan.cuts[0]! (R8330.plan.leaves 0x8006464c)[2]! := by
  eprep via fE_iff
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  estep
  exit_intro
  all_goals dsimp only
  · exact he
  · refine outer_iff.mpr ⟨hpre, he, hst.1, 0, by simp [Ph.L]; omega, ?_, by regs_tac⟩
    rw [revAt_zero]
    show SliceIs _ _ _ _ (G1 cfg mh)
    rw [G1, rev_short _ (by omega)]
    exact hst.2
  · bud

theorem R8330.leaf_8006464c_3 : LeafGoal R8330.plan R8330.plan.cuts[0]! (R8330.plan.leaves 0x8006464c)[3]! := by
  eprep via fE_iff
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  estep
  exit_intro
  all_goals dsimp only
  · exact he
  · refine outer_iff.mpr ⟨hpre, he, hst.1, 0, by simp [Ph.L]; omega, ?_, by regs_tac⟩
    rw [revAt_zero]
    exact hst.2
  · bud

/-! ## Inner loops: the next element pair -/

theorem R8330.leaf_8006469c_1 : LeafGoal R8330.plan R8330.plan.cuts[2]! (R8330.plan.leaves 0x8006469c)[1]! := by
  iprep via inner_iff
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  istep
  have hkE : k + 1 = cfg.E := by simp [cfg]; omega
  rw [hkE] at hst
  exit_intro
  all_goals dsimp only
  · exact he
  · exact outer_iff.mpr ⟨hpre, he, hst.1, i + 1, by simp [Ph.L]; omega, slice_next hst.2 hi2,
      by regs_tac⟩
  · bud

theorem R8330.leaf_8006470c_1 : LeafGoal R8330.plan R8330.plan.cuts[4]! (R8330.plan.leaves 0x8006470c)[1]! := by
  iprep via inner_iff
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  istep
  have hkE : k + 1 = cfg.E := by simp [cfg]; omega
  rw [hkE] at hst
  exit_intro
  all_goals dsimp only
  · exact he
  · exact outer_iff.mpr ⟨hpre, he, hst.1, i + 1, by simp [Ph.L]; omega, slice_next hst.2 hi2,
      by regs_tac⟩
  · bud

theorem R8330.leaf_8006476c_1 : LeafGoal R8330.plan R8330.plan.cuts[6]! (R8330.plan.leaves 0x8006476c)[1]! := by
  iprep via inner_iff
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  istep
  have hkE : k + 1 = cfg.E := by simp [cfg]; omega
  rw [hkE] at hst
  exit_intro
  all_goals dsimp only
  · exact he
  · exact outer_iff.mpr ⟨hpre, he, hst.1, i + 1, by simp [Ph.L]; omega, slice_next hst.2 hi2,
      by regs_tac⟩
  · bud

/-! ## Inner loops: a reversal ends -/

theorem R8330.leaf_8006469c_2 : LeafGoal R8330.plan R8330.plan.cuts[2]! (R8330.plan.leaves 0x8006469c)[2]! := by
  iprep via inner_iff
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  istep
  have hkE : k + 1 = cfg.E := by simp [cfg]; omega
  rw [hkE] at hst
  have hend := slice_end hst.2 hi2 (by simp [Ph.L]; omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine epi_iff.mpr ⟨hpre, he, hst.1, ?_⟩
    rw [G3, rev_short _ (by omega), G2, rev_short _ (by omega)]
    exact hend
  · bud

theorem R8330.leaf_8006469c_3 : LeafGoal R8330.plan R8330.plan.cuts[2]! (R8330.plan.leaves 0x8006469c)[3]! := by
  iprep via inner_iff
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  istep
  have hkE : k + 1 = cfg.E := by simp [cfg]; omega
  rw [hkE] at hst
  have hend := slice_end hst.2 hi2 (by simp [Ph.L]; omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine outer_iff.mpr ⟨hpre, he, hst.1, 0, by simp [Ph.L]; omega, ?_, by regs_tac⟩
    rw [revAt_zero]
    show SliceIs _ _ _ _ (G2 cfg m)
    rw [G2, rev_short _ (by omega)]
    exact hend
  · bud

theorem R8330.leaf_8006469c_4 : LeafGoal R8330.plan R8330.plan.cuts[2]! (R8330.plan.leaves 0x8006469c)[4]! := by
  iprep via inner_iff
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  istep
  have hkE : k + 1 = cfg.E := by simp [cfg]; omega
  rw [hkE] at hst
  have hend := slice_end hst.2 hi2 (by simp [Ph.L]; omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine outer_iff.mpr ⟨hpre, he, hst.1, 0, by simp [Ph.L]; omega, ?_, by regs_tac⟩
    rw [revAt_zero]
    exact hend
  · bud

theorem R8330.leaf_8006470c_2 : LeafGoal R8330.plan R8330.plan.cuts[4]! (R8330.plan.leaves 0x8006470c)[2]! := by
  iprep via inner_iff
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  istep
  have hkE : k + 1 = cfg.E := by simp [cfg]; omega
  rw [hkE] at hst
  have hend := slice_end hst.2 hi2 (by simp [Ph.L]; omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine epi_iff.mpr ⟨hpre, he, hst.1, ?_⟩
    rw [G3, rev_short _ (by omega)]
    exact hend
  · bud

theorem R8330.leaf_8006470c_3 : LeafGoal R8330.plan R8330.plan.cuts[4]! (R8330.plan.leaves 0x8006470c)[3]! := by
  iprep via inner_iff
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  istep
  have hkE : k + 1 = cfg.E := by simp [cfg]; omega
  rw [hkE] at hst
  have hend := slice_end hst.2 hi2 (by simp [Ph.L]; omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine outer_iff.mpr ⟨hpre, he, hst.1, 0, by simp [Ph.L]; omega, ?_, by regs_tac⟩
    rw [revAt_zero]
    exact hend
  · bud

theorem R8330.leaf_8006476c_2 : LeafGoal R8330.plan R8330.plan.cuts[6]! (R8330.plan.leaves 0x8006476c)[2]! := by
  iprep via inner_iff
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  istep
  have hkE : k + 1 = cfg.E := by simp [cfg]; omega
  rw [hkE] at hst
  have hend := slice_end hst.2 hi2 (by simp [Ph.L]; omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact epi_iff.mpr ⟨hpre, he, hst.1, hend⟩
  · bud

zesu_auto R8330

zesu_assemble R8330

end ZesuExec.Fn.Rotate.C8330
