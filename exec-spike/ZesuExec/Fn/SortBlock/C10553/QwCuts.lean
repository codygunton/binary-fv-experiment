import ZesuExec.Fn.SortBlock.C10553.QwLib

/-!
# `sort.block.block__anon_10553`: the 4-way cache branch's cut lemmas (programme plan S28)

Every cut of the branch starts in the frame state `SF` (`qw_cut`: `qwF_iff`, `cutF_facts`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc

set_option maxRecDepth 8000

theorem qw_cut {pc : Nat} {ph : Qw} {m mh : Machine} (hA : (qwF pc ph).A m mh) :
    Env.WF (envF cfg m mh) (SF cfg) ∧ Match (envF cfg m mh) (SF cfg) mh ∧
      RodataLoaded zesuImage mh ∧ mh.pc.toNat = pc := by
  obtain ⟨_, _, _, _, _, _, hpre, hpc, hcom, -⟩ := qwF_iff.mp hA
  exact ⟨(cutF_facts hpre hcom).1, (cutF_facts hpre hcom).2, hcom.1, hpc⟩

theorem B10553.cut_226c : CutOK B10553.plan B10553.plan.cuts[216]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_235c : CutOK B10553.plan B10553.plan.cuts[217]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_23a8 : CutOK B10553.plan B10553.plan.cuts[218]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_23c8 : CutOK B10553.plan B10553.plan.cuts[219]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_23fc : CutOK B10553.plan B10553.plan.cuts[220]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_246c : CutOK B10553.plan B10553.plan.cuts[221]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_24a8 : CutOK B10553.plan B10553.plan.cuts[222]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_24b8 : CutOK B10553.plan B10553.plan.cuts[223]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_24d8 : CutOK B10553.plan B10553.plan.cuts[224]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_24fc : CutOK B10553.plan B10553.plan.cuts[225]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_2550 : CutOK B10553.plan B10553.plan.cuts[226]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_2580 : CutOK B10553.plan B10553.plan.cuts[227]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_25b4 : CutOK B10553.plan B10553.plan.cuts[228]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_25e8 : CutOK B10553.plan B10553.plan.cuts[229]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_2620 : CutOK B10553.plan B10553.plan.cuts[230]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_2674 : CutOK B10553.plan B10553.plan.cuts[231]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_26c8 : CutOK B10553.plan B10553.plan.cuts[232]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_2700 : CutOK B10553.plan B10553.plan.cuts[233]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_27d0 : CutOK B10553.plan B10553.plan.cuts[234]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_27fc : CutOK B10553.plan B10553.plan.cuts[235]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_280c : CutOK B10553.plan B10553.plan.cuts[236]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_282c : CutOK B10553.plan B10553.plan.cuts[237]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_2854 : CutOK B10553.plan B10553.plan.cuts[238]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_28dc : CutOK B10553.plan B10553.plan.cuts[239]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_2900 : CutOK B10553.plan B10553.plan.cuts[240]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_292c : CutOK B10553.plan B10553.plan.cuts[241]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_2998 : CutOK B10553.plan B10553.plan.cuts[242]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_29d0 : CutOK B10553.plan B10553.plan.cuts[243]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_2a0c : CutOK B10553.plan B10553.plan.cuts[244]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_2a84 : CutOK B10553.plan B10553.plan.cuts[245]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_2ac8 : CutOK B10553.plan B10553.plan.cuts[246]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_2ad8 : CutOK B10553.plan B10553.plan.cuts[247]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_2af8 : CutOK B10553.plan B10553.plan.cuts[248]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_2b1c : CutOK B10553.plan B10553.plan.cuts[249]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_2b80 : CutOK B10553.plan B10553.plan.cuts[250]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_2b9c : CutOK B10553.plan B10553.plan.cuts[251]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_2bc8 : CutOK B10553.plan B10553.plan.cuts[252]! := by
  cut_intro; intro m mh hA; exact qw_cut hA

end ZesuExec.Fn.SortBlock.C10553
