import ZesuExec.Fn.SortBlock.C10553.Plan
import ZesuExec.Vc.Tactics

/-!
# `sort.block.block__anon_10553`: the in-place branch's cut lemmas (S28 sitting 10)

Plan indices 253–471 (P4, P1+P2, P3). Each is one line over the phase's generic cut fact:
`ip4_cut`/`ip4_cutX`/`ip4_cutWd`/`ip4_cutI1…3`/`ip4_cutPull` (`Ip4Cuts.lean`), `i1_cut`/`i1t_cut`/
`i1k_cut`/`i1p_cut`/`i1w2_cut`/`i1w3_cut`/`i1x_cut` (`Ip1Lib.lean`), `ih_cut`/`i3_cut`/`cu3_cut`
(`Ip3Cuts.lean`). The first of each family by hand; the rest from tier-1 provers (`zmap pack`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc

set_option maxRecDepth 8000

theorem B10553.cut_5700 : CutOK B10553.plan B10553.plan.cuts[253]! := by
  cut_intro; intro m mh hA; exact ip4_cut hA
theorem B10553.cut_5aac : CutOK B10553.plan B10553.plan.cuts[278]! := by
  cut_intro; intro m mh hA; exact (ip4_cutX hA).elim
theorem B10553.cut_2c5c : CutOK B10553.plan B10553.plan.cuts[295]! := by
  cut_intro; intro m mh hA; exact i1_cut hA
theorem B10553.cut_2d78 : CutOK B10553.plan B10553.plan.cuts[298]! := by
  cut_intro; intro m mh hA; exact i1x_cut hA
theorem B10553.cut_3edc : CutOK B10553.plan B10553.plan.cuts[365]! := by
  cut_intro; intro m mh hA; exact ih_cut hA
theorem B10553.cut_4000 : CutOK B10553.plan B10553.plan.cuts[368]! := by
  cut_intro; intro m mh hA; exact i3_cut rfl rfl hA
theorem B10553.cut_4244 : CutOK B10553.plan B10553.plan.cuts[380]! := by
  cut_intro; intro m mh hA; exact (cu3_cut hA).elim
theorem B10553.cut_575c : CutOK B10553.plan B10553.plan.cuts[256]! := by
  cut_intro; intro m mh hA; exact ip4_cutWd hA
theorem B10553.cut_57bc : CutOK B10553.plan B10553.plan.cuts[259]! := by
  cut_intro; intro m mh hA; exact ip4_cutPull hA
theorem B10553.cut_59b4 : CutOK B10553.plan B10553.plan.cuts[271]! := by
  cut_intro; intro m mh hA; exact ip4_cutI1 hA
theorem B10553.cut_5a14 : CutOK B10553.plan B10553.plan.cuts[274]! := by
  cut_intro; intro m mh hA; exact ip4_cutI2 hA
theorem B10553.cut_5a64 : CutOK B10553.plan B10553.plan.cuts[277]! := by
  cut_intro; intro m mh hA; exact ip4_cutI3 hA
theorem B10553.cut_2f60 : CutOK B10553.plan B10553.plan.cuts[310]! := by
  cut_intro; intro m mh hA; exact i1t_cut hA
theorem B10553.cut_3754 : CutOK B10553.plan B10553.plan.cuts[326]! := by
  cut_intro; intro m mh hA; exact i1k_cut hA
theorem B10553.cut_3798 : CutOK B10553.plan B10553.plan.cuts[328]! := by
  cut_intro; intro m mh hA; exact i1p_cut hA
theorem B10553.cut_39d8 : CutOK B10553.plan B10553.plan.cuts[342]! := by
  cut_intro; intro m mh hA; exact i1w2_cut hA
theorem B10553.cut_3a2c : CutOK B10553.plan B10553.plan.cuts[345]! := by
  cut_intro; intro m mh hA; exact i1w3_cut hA

end ZesuExec.Fn.SortBlock.C10553
