import ZesuExec.Fn.Rotate.C8330.Vc
import ZesuExec.Fn.Rotate.Steps
import ZesuExec.Image.Names

/-!
# `mem.rotate__anon_8330`: cut lemmas and leaves

Every item by the shared lemmas of `Fn/Rotate/Cuts.lean` and tactics of `Fn/Rotate/Tac.lean`;
what is this copy's: the cut indices, the inner loops' byte registers, the new loop counters.
The assertions are forms (`C8330/Forms.lean`); the hand-written leaves below go through the
`_iff` lemmas. `zesu_auto R8330` (a query on this module, `zmap autoleaves R8330`, programme
plan S38.2) closes the other 14 by `leaf_check` (programme plan S25, S33; generated
`Auto<k>.lean`, assembled in `Proof.lean`):
the three outer loop heads to their inner loop, the three inner back edges (one `inner_step`),
the epilogue (`epi_post`), and through the slice step lemmas of `Fn/Rotate/Steps.lean` the next
element pair (`slice_next_k`) and four reversal ends (`slice_end_k`, `slice_rev_short`,
`slice_revAt_zero`). Of the 6 below, the entry leaves `0_2`, `0_3` chain but their register
equations (`a5 = ptr + 48·(amt − 1)` after shifts) are beyond the arithmetic stage; `0_0`,
`0_1`, `50_2`, `50_3` need three step lemmas in sequence (`rev_short` twice), deeper than
`leaf_check`'s two.
-/

namespace ZesuExec.Fn.Rotate.C8330
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Fn.Rotate

/-! ## Cut points -/

theorem R8330.cut_0 : CutOK R8330.plan R8330.plan.cuts[0]! := by
  cut_intro; intro m mh hA; obtain ⟨rfl, hpc, hpre⟩ := fE_iff.mp hA
  exact ⟨(cut0_facts hpre).1, (cut0_facts hpre).2, hpre.1, hpc⟩

theorem R8330.cut_3c : CutOK R8330.plan R8330.plan.cuts[1]! := by
  cut_intro; intro m mh hA; obtain ⟨-, hpc, hcom, -⟩ := outer_iff.mp hA
  exact ⟨cutO_facts.1, cutO_facts.2, hcom.1, hpc⟩
theorem R8330.cut_ac : CutOK R8330.plan R8330.plan.cuts[3]! := by
  cut_intro; intro m mh hA; obtain ⟨-, hpc, hcom, -⟩ := outer_iff.mp hA
  exact ⟨cutO_facts.1, cutO_facts.2, hcom.1, hpc⟩
theorem R8330.cut_10c : CutOK R8330.plan R8330.plan.cuts[5]! := by
  cut_intro; intro m mh hA; obtain ⟨-, hpc, hcom, -⟩ := outer_iff.mp hA
  exact ⟨cutO_facts.1, cutO_facts.2, hcom.1, hpc⟩

theorem R8330.cut_50 : CutOK R8330.plan R8330.plan.cuts[2]! := by
  cut_intro; intro m mh hA
  obtain ⟨hpre, hpc, hcom, i, k, hi2, hk, hs, hlo, hhi, -⟩ := inner_iff.mp hA
  have h := cutI_facts hpre (by decide) (by decide) hi2 hk hs hlo hhi
  exact ⟨h.1, h.2, hcom.1, hpc⟩
theorem R8330.cut_c0 : CutOK R8330.plan R8330.plan.cuts[4]! := by
  cut_intro; intro m mh hA
  obtain ⟨hpre, hpc, hcom, i, k, hi2, hk, hs, hlo, hhi, -⟩ := inner_iff.mp hA
  have h := cutI_facts hpre (by decide) (by decide) hi2 hk hs hlo hhi
  exact ⟨h.1, h.2, hcom.1, hpc⟩
theorem R8330.cut_120 : CutOK R8330.plan R8330.plan.cuts[6]! := by
  cut_intro; intro m mh hA
  obtain ⟨hpre, hpc, hcom, i, k, hi2, hk, hs, hlo, hhi, -⟩ := inner_iff.mp hA
  have h := cutI_facts hpre (by decide) (by decide) hi2 hk hs hlo hhi
  exact ⟨h.1, h.2, hcom.1, hpc⟩

theorem R8330.cut_14c : CutOK R8330.plan R8330.plan.cuts[7]! := by
  cut_intro; intro m mh hA; obtain ⟨hpre, hpc, hcom, -⟩ := epi_iff.mp hA
  exact ⟨(cutE_facts hpre hcom).1, (cutE_facts hpre hcom).2, hcom.1, hpc⟩

/-! ## Entry (`R8330+0x0`): to the epilogue, the third, second, first reversal -/

theorem R8330.leaf_0_0 : LeafGoal R8330.plan R8330.plan.cuts[0]! (R8330.plan.leaves addr% R8330)[0]! := by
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

theorem R8330.leaf_0_1 : LeafGoal R8330.plan R8330.plan.cuts[0]! (R8330.plan.leaves addr% R8330)[1]! := by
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

theorem R8330.leaf_0_2 : LeafGoal R8330.plan R8330.plan.cuts[0]! (R8330.plan.leaves addr% R8330)[2]! := by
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

theorem R8330.leaf_0_3 : LeafGoal R8330.plan R8330.plan.cuts[0]! (R8330.plan.leaves addr% R8330)[3]! := by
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

/-! ## Inner loops: a reversal ends -/

theorem R8330.leaf_50_2 : LeafGoal R8330.plan R8330.plan.cuts[2]! (R8330.plan.leaves addr% R8330 + 0x50)[2]! := by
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

theorem R8330.leaf_50_3 : LeafGoal R8330.plan R8330.plan.cuts[2]! (R8330.plan.leaves addr% R8330 + 0x50)[3]! := by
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

end ZesuExec.Fn.Rotate.C8330
