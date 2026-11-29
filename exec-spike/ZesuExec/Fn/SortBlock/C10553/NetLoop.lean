import ZesuExec.Fn.SortBlock.C10553.Plan
import ZesuExec.Fn.SortBlock.C10553.NetLeafLib
import ZesuExec.Vc.Tactics

/-!
# `sort.block.block__anon_10553`: the network loop's cut lemmas (programme plan S28)

The loop head, the five network entries and the range's end (tier 1, `sonic` provers on `zmap
pack`; `cut_80077158` escalated to tier 2). Their leaves are in `C10553/LoopLeaves.lean` and
`C10553/LvLeaves.lean`; the jump-table load's cut lemma is in `C10553/LoopLeaves.lean`.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc

set_option maxRecDepth 4000

theorem B10553.cut_80077198 : CutOK B10553.plan B10553.plan.cuts[10]! := by
  cut_intro
  intro m mh hA
  exact cutF_of_net hA

theorem B10553.cut_800771f8 : CutOK B10553.plan B10553.plan.cuts[12]! := by
  cut_intro
  intro m mh hA
  exact cutF_of_net hA

theorem B10553.cut_8007735c : CutOK B10553.plan B10553.plan.cuts[13]! := by
  cut_intro
  intro m mh hA
  exact cutF_of_net hA

theorem B10553.cut_80077294 : CutOK B10553.plan B10553.plan.cuts[14]! := by
  cut_intro
  intro m mh hA
  exact cutF_of_net hA

theorem B10553.cut_80077304 : CutOK B10553.plan B10553.plan.cuts[15]! := by
  cut_intro
  intro m mh hA
  exact cutF_of_net hA

theorem B10553.cut_8007723c : CutOK B10553.plan B10553.plan.cuts[16]! := by
  cut_intro
  intro m mh hA
  exact cutF_of_net hA

theorem B10553.cut_80077158 : CutOK B10553.plan B10553.plan.cuts[17]! := by
  cut_intro
  intro m mh hA
  exact cutF_of_net hA

end ZesuExec.Fn.SortBlock.C10553
