import ZesuExec.Fn.Rotate.C10572.Vc
import ZesuExec.Image.Names

/-!
# `mem.rotate__anon_10572`: cut lemmas and leaves

Every item by the shared lemmas of `Fn/Rotate/Cuts.lean` and tactics of `Fn/Rotate/Tac.lean`;
what is this copy's: the cut indices, the inner loops' byte registers, the new loop counters.
-/

namespace ZesuExec.Fn.Rotate.C10572
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Fn.Rotate

/-! ## Cut points -/

theorem R10572.cut_0 : CutOK R10572.plan R10572.plan.cuts[0]! := by
  cut_intro; rintro m mh ⟨rfl, hpc, hpre⟩
  exact ⟨(cut0_facts hpre).1, (cut0_facts hpre).2, hpre.1, hpc⟩

theorem R10572.cut_34 : CutOK R10572.plan R10572.plan.cuts[1]! := by
  cut_intro; rintro m mh ⟨-, hpc, hcom, -⟩; exact ⟨cutO_facts.1, cutO_facts.2, hcom.1, hpc⟩
theorem R10572.cut_a0 : CutOK R10572.plan R10572.plan.cuts[3]! := by
  cut_intro; rintro m mh ⟨-, hpc, hcom, -⟩; exact ⟨cutO_facts.1, cutO_facts.2, hcom.1, hpc⟩
theorem R10572.cut_104 : CutOK R10572.plan R10572.plan.cuts[5]! := by
  cut_intro; rintro m mh ⟨-, hpc, hcom, -⟩; exact ⟨cutO_facts.1, cutO_facts.2, hcom.1, hpc⟩

theorem R10572.cut_48 : CutOK R10572.plan R10572.plan.cuts[2]! := by
  cut_intro; rintro m mh ⟨hpre, hpc, hcom, i, k, hi2, hk, hs, hlo, hhi, -⟩
  have h := cutI_facts hpre (by decide) (by decide) hi2 hk hs hlo hhi
  exact ⟨h.1, h.2, hcom.1, hpc⟩
theorem R10572.cut_b4 : CutOK R10572.plan R10572.plan.cuts[4]! := by
  cut_intro; rintro m mh ⟨hpre, hpc, hcom, i, k, hi2, hk, hs, hlo, hhi, -⟩
  have h := cutI_facts hpre (by decide) (by decide) hi2 hk hs hlo hhi
  exact ⟨h.1, h.2, hcom.1, hpc⟩
theorem R10572.cut_118 : CutOK R10572.plan R10572.plan.cuts[6]! := by
  cut_intro; rintro m mh ⟨hpre, hpc, hcom, i, k, hi2, hk, hs, hlo, hhi, -⟩
  have h := cutI_facts hpre (by decide) (by decide) hi2 hk hs hlo hhi
  exact ⟨h.1, h.2, hcom.1, hpc⟩

theorem R10572.cut_144 : CutOK R10572.plan R10572.plan.cuts[7]! := by
  cut_intro; rintro m mh ⟨hpre, hpc, hcom, -⟩
  exact ⟨(cutE_facts hpre hcom).1, (cutE_facts hpre hcom).2, hcom.1, hpc⟩

/-! ## Entry (`R10572+0x0`): to the epilogue, the third, second, first reversal -/

theorem R10572.leaf_0_0 : LeafGoal R10572.plan R10572.plan.cuts[0]! (R10572.plan.leaves addr% R10572)[0]! := by
  eprep
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  estep
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨hpre, he, hst.1, ?_⟩
    rw [G3, rev_short _ (by omega), G2, rev_short _ (by omega), G1, rev_short _ (by omega)]
    exact hst.2
  · simp [bound]

theorem R10572.leaf_0_1 : LeafGoal R10572.plan R10572.plan.cuts[0]! (R10572.plan.leaves addr% R10572)[1]! := by
  eprep
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  estep
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨hpre, he, hst.1, 0, by simp [Ph.L]; omega, ?_, by regs_tac⟩
    rw [revAt_zero]
    show SliceIs _ _ _ _ (G2 cfg mh)
    rw [G2, rev_short _ (by omega), G1, rev_short _ (by omega)]
    exact hst.2
  · bud

theorem R10572.leaf_0_2 : LeafGoal R10572.plan R10572.plan.cuts[0]! (R10572.plan.leaves addr% R10572)[2]! := by
  eprep
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  estep
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨hpre, he, hst.1, 0, by simp [Ph.L]; omega, ?_, by regs_tac⟩
    rw [revAt_zero]
    show SliceIs _ _ _ _ (G1 cfg mh)
    rw [G1, rev_short _ (by omega)]
    exact hst.2
  · bud

theorem R10572.leaf_0_3 : LeafGoal R10572.plan R10572.plan.cuts[0]! (R10572.plan.leaves addr% R10572)[3]! := by
  eprep
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  estep
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨hpre, he, hst.1, 0, by simp [Ph.L]; omega, ?_, by regs_tac⟩
    rw [revAt_zero]
    exact hst.2
  · bud

/-! ## Outer loop heads: to the inner loop -/

theorem R10572.leaf_34_0 : LeafGoal R10572.plan R10572.plan.cuts[1]! (R10572.plan.leaves addr% R10572 + 0x34)[0]! := by
  oprep
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  ostep
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ⟨hpre, he, hst.1, i, 0, hi2, by simp [cfg], hst.2, by rgoal <;> wgoal,
      by rgoal <;> wgoal, by regs_tac⟩
  · bud

theorem R10572.leaf_a0_0 : LeafGoal R10572.plan R10572.plan.cuts[3]! (R10572.plan.leaves addr% R10572 + 0xa0)[0]! := by
  oprep
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  ostep
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ⟨hpre, he, hst.1, i, 0, hi2, by simp [cfg], hst.2, by rgoal <;> wgoal,
      by rgoal <;> wgoal, by regs_tac⟩
  · bud

theorem R10572.leaf_104_0 : LeafGoal R10572.plan R10572.plan.cuts[5]! (R10572.plan.leaves addr% R10572 + 0x104)[0]! := by
  oprep
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  ostep
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ⟨hpre, he, hst.1, i, 0, hi2, by simp [cfg], hst.2, by rgoal <;> wgoal,
      by rgoal <;> wgoal, by regs_tac⟩
  · bud

/-! ## Inner loops: the back edge -/

theorem R10572.leaf_48_0 : LeafGoal R10572.plan R10572.plan.cuts[2]! (R10572.plan.leaves addr% R10572 + 0x48)[0]! := by
  iprep
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  istep
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ⟨hpre, he, hst.1, i, k + 1, hi2, by simp [cfg]; omega, hst.2, by rgoal <;> wgoal,
      by rgoal <;> wgoal, by regs_tac⟩
  · bud

theorem R10572.leaf_b4_0 : LeafGoal R10572.plan R10572.plan.cuts[4]! (R10572.plan.leaves addr% R10572 + 0xb4)[0]! := by
  iprep
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  istep
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ⟨hpre, he, hst.1, i, k + 1, hi2, by simp [cfg]; omega, hst.2, by rgoal <;> wgoal,
      by rgoal <;> wgoal, by regs_tac⟩
  · bud

theorem R10572.leaf_118_0 : LeafGoal R10572.plan R10572.plan.cuts[6]! (R10572.plan.leaves addr% R10572 + 0x118)[0]! := by
  iprep
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  istep
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ⟨hpre, he, hst.1, i, k + 1, hi2, by simp [cfg]; omega, hst.2, by rgoal <;> wgoal,
      by rgoal <;> wgoal, by regs_tac⟩
  · bud

/-! ## Inner loops: the next element pair -/

theorem R10572.leaf_48_1 : LeafGoal R10572.plan R10572.plan.cuts[2]! (R10572.plan.leaves addr% R10572 + 0x48)[1]! := by
  iprep
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  istep
  have hkE : k + 1 = cfg.E := by simp [cfg]; omega
  rw [hkE] at hst
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ⟨hpre, he, hst.1, i + 1, by simp [Ph.L]; omega, slice_next hst.2 hi2, by regs_tac⟩
  · bud

theorem R10572.leaf_b4_1 : LeafGoal R10572.plan R10572.plan.cuts[4]! (R10572.plan.leaves addr% R10572 + 0xb4)[1]! := by
  iprep
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  istep
  have hkE : k + 1 = cfg.E := by simp [cfg]; omega
  rw [hkE] at hst
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ⟨hpre, he, hst.1, i + 1, by simp [Ph.L]; omega, slice_next hst.2 hi2, by regs_tac⟩
  · bud

theorem R10572.leaf_118_1 : LeafGoal R10572.plan R10572.plan.cuts[6]! (R10572.plan.leaves addr% R10572 + 0x118)[1]! := by
  iprep
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  istep
  have hkE : k + 1 = cfg.E := by simp [cfg]; omega
  rw [hkE] at hst
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ⟨hpre, he, hst.1, i + 1, by simp [Ph.L]; omega, slice_next hst.2 hi2, by regs_tac⟩
  · bud

/-! ## Inner loops: a reversal ends -/

theorem R10572.leaf_48_2 : LeafGoal R10572.plan R10572.plan.cuts[2]! (R10572.plan.leaves addr% R10572 + 0x48)[2]! := by
  iprep
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  istep
  have hkE : k + 1 = cfg.E := by simp [cfg]; omega
  rw [hkE] at hst
  have hend := slice_end hst.2 hi2 (by simp [Ph.L]; omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨hpre, he, hst.1, ?_⟩
    rw [G3, rev_short _ (by omega), G2, rev_short _ (by omega)]
    exact hend
  · bud

theorem R10572.leaf_48_3 : LeafGoal R10572.plan R10572.plan.cuts[2]! (R10572.plan.leaves addr% R10572 + 0x48)[3]! := by
  iprep
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  istep
  have hkE : k + 1 = cfg.E := by simp [cfg]; omega
  rw [hkE] at hst
  have hend := slice_end hst.2 hi2 (by simp [Ph.L]; omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨hpre, he, hst.1, 0, by simp [Ph.L]; omega, ?_, by regs_tac⟩
    rw [revAt_zero]
    show SliceIs _ _ _ _ (G2 cfg m)
    rw [G2, rev_short _ (by omega)]
    exact hend
  · bud

theorem R10572.leaf_48_4 : LeafGoal R10572.plan R10572.plan.cuts[2]! (R10572.plan.leaves addr% R10572 + 0x48)[4]! := by
  iprep
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  istep
  have hkE : k + 1 = cfg.E := by simp [cfg]; omega
  rw [hkE] at hst
  have hend := slice_end hst.2 hi2 (by simp [Ph.L]; omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨hpre, he, hst.1, 0, by simp [Ph.L]; omega, ?_, by regs_tac⟩
    rw [revAt_zero]
    exact hend
  · bud

theorem R10572.leaf_b4_2 : LeafGoal R10572.plan R10572.plan.cuts[4]! (R10572.plan.leaves addr% R10572 + 0xb4)[2]! := by
  iprep
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  istep
  have hkE : k + 1 = cfg.E := by simp [cfg]; omega
  rw [hkE] at hst
  have hend := slice_end hst.2 hi2 (by simp [Ph.L]; omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨hpre, he, hst.1, ?_⟩
    rw [G3, rev_short _ (by omega)]
    exact hend
  · bud

theorem R10572.leaf_b4_3 : LeafGoal R10572.plan R10572.plan.cuts[4]! (R10572.plan.leaves addr% R10572 + 0xb4)[3]! := by
  iprep
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  istep
  have hkE : k + 1 = cfg.E := by simp [cfg]; omega
  rw [hkE] at hst
  have hend := slice_end hst.2 hi2 (by simp [Ph.L]; omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨hpre, he, hst.1, 0, by simp [Ph.L]; omega, ?_, by regs_tac⟩
    rw [revAt_zero]
    exact hend
  · bud

theorem R10572.leaf_118_2 : LeafGoal R10572.plan R10572.plan.cuts[6]! (R10572.plan.leaves addr% R10572 + 0x118)[2]! := by
  iprep
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  istep
  have hkE : k + 1 = cfg.E := by simp [cfg]; omega
  rw [hkE] at hst
  have hend := slice_end hst.2 hi2 (by simp [Ph.L]; omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ⟨hpre, he, hst.1, hend⟩
  · bud

/-! ## Epilogue (`R10572+0x144`) -/

theorem R10572.leaf_144_0 : LeafGoal R10572.plan R10572.plan.cuts[7]! (R10572.plan.leaves addr% R10572 + 0x144)[0]! := by
  leaf_intro
  rintro m mh ⟨hpre, hpc, hcom, hs⟩ -
  refine ⟨?_, by simp, fun m' hm' he hso => ?_⟩
  · have := hpre.2.2.1
    simp [Oblig.holds, Sym.eval, BinOp.eval, envE, Env.setVars, entryEnv]
    simpa [RetAligned] using this
  · dsimp only at hm' he hso
    exit_intro
    exact epi_post hpre hcom hs hm' hso he (by decide)

zesu_assemble R10572

end ZesuExec.Fn.Rotate.C10572
