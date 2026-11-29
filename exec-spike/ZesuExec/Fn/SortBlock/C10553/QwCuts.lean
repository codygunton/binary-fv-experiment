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

theorem B10553.cut_8007913c : CutOK B10553.plan B10553.plan.cuts[216]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_8007922c : CutOK B10553.plan B10553.plan.cuts[217]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_80079278 : CutOK B10553.plan B10553.plan.cuts[218]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_80079298 : CutOK B10553.plan B10553.plan.cuts[219]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_800792cc : CutOK B10553.plan B10553.plan.cuts[220]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_8007933c : CutOK B10553.plan B10553.plan.cuts[221]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_80079378 : CutOK B10553.plan B10553.plan.cuts[222]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_80079388 : CutOK B10553.plan B10553.plan.cuts[223]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_800793a8 : CutOK B10553.plan B10553.plan.cuts[224]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_800793cc : CutOK B10553.plan B10553.plan.cuts[225]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_80079420 : CutOK B10553.plan B10553.plan.cuts[226]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_80079450 : CutOK B10553.plan B10553.plan.cuts[227]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_80079484 : CutOK B10553.plan B10553.plan.cuts[228]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_800794b8 : CutOK B10553.plan B10553.plan.cuts[229]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_800794f0 : CutOK B10553.plan B10553.plan.cuts[230]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_80079544 : CutOK B10553.plan B10553.plan.cuts[231]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_80079598 : CutOK B10553.plan B10553.plan.cuts[232]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_800795d0 : CutOK B10553.plan B10553.plan.cuts[233]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_800796a0 : CutOK B10553.plan B10553.plan.cuts[234]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_800796cc : CutOK B10553.plan B10553.plan.cuts[235]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_800796dc : CutOK B10553.plan B10553.plan.cuts[236]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_800796fc : CutOK B10553.plan B10553.plan.cuts[237]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_80079724 : CutOK B10553.plan B10553.plan.cuts[238]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_800797ac : CutOK B10553.plan B10553.plan.cuts[239]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_800797d0 : CutOK B10553.plan B10553.plan.cuts[240]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_800797fc : CutOK B10553.plan B10553.plan.cuts[241]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_80079868 : CutOK B10553.plan B10553.plan.cuts[242]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_800798a0 : CutOK B10553.plan B10553.plan.cuts[243]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_800798dc : CutOK B10553.plan B10553.plan.cuts[244]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_80079954 : CutOK B10553.plan B10553.plan.cuts[245]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_80079998 : CutOK B10553.plan B10553.plan.cuts[246]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_800799a8 : CutOK B10553.plan B10553.plan.cuts[247]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_800799c8 : CutOK B10553.plan B10553.plan.cuts[248]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_800799ec : CutOK B10553.plan B10553.plan.cuts[249]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_80079a50 : CutOK B10553.plan B10553.plan.cuts[250]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_80079a6c : CutOK B10553.plan B10553.plan.cuts[251]! := by
  cut_intro; intro m mh hA; exact qw_cut hA
theorem B10553.cut_80079a98 : CutOK B10553.plan B10553.plan.cuts[252]! := by
  cut_intro; intro m mh hA; exact qw_cut hA

end ZesuExec.Fn.SortBlock.C10553
