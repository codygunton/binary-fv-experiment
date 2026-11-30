import ZesuExec.Fn.Interp.LeavesD

/-!
# `runDispatch`: items of the joins, the dispatch head and the epilogue (plan S34 step 3)

Plan indices (`cuts_eq`): `cE` 0, `cDisp` 1, `cEpi` 2, the handler heads 3–89 (`ADD` 4, `MLOAD`
19, `PUSH1` 25), `cAddB` 90, `cAddD` 91, `cPushB` 92, `cPushD` 93.
-/

namespace ZesuExec.Fn.Interp
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Machine
open ZesuExec.Fn.MergeInPlace (w)

theorem push1D_leaves : runPush1D_leaves = runAddD_leaves := by decide

/-! ## `ADD`'s join `RD+0x198` -/

theorem RD.cut_198 : CutOK RD.plan RD.plan.cuts[91]! := by
  cut_intro; intro σ mh hA
  exact ⟨(cutH_facts hA.1).1, (cutH_facts hA.1).2, hA.1.lay.1, hA.2.1⟩

theorem RD.leaf_198_0 : LeafGoal RD.plan RD.plan.cuts[91]! (RD.plan.leaves addr% RD + 0x198)[0]! :=
  D_leaf0 addD
theorem RD.leaf_198_1 : LeafGoal RD.plan RD.plan.cuts[91]! (RD.plan.leaves addr% RD + 0x198)[1]! :=
  D_leaf1 addD
theorem RD.leaf_198_2 : LeafGoal RD.plan RD.plan.cuts[91]! (RD.plan.leaves addr% RD + 0x198)[2]! :=
  D_leaf2 addD
theorem RD.leaf_198_3 : LeafGoal RD.plan RD.plan.cuts[91]! (RD.plan.leaves addr% RD + 0x198)[3]! :=
  D_leaf3 addD

/-! ## `PUSH1`'s join `RD+0x1c0c` -/

theorem RD.cut_1c0c : CutOK RD.plan RD.plan.cuts[93]! := by
  cut_intro; intro σ mh hA
  exact ⟨(cutH_facts hA.1).1, (cutH_facts hA.1).2, hA.1.lay.1, hA.2.1⟩

theorem RD.leaf_1c0c_0 : LeafGoal RD.plan RD.plan.cuts[93]! (RD.plan.leaves addr% RD + 0x1c0c)[0]! := by
  show LeafGoal RD.plan (cD push1D) runPush1D_leaves[0]!
  rw [push1D_leaves]; exact D_leaf0 push1D
theorem RD.leaf_1c0c_1 : LeafGoal RD.plan RD.plan.cuts[93]! (RD.plan.leaves addr% RD + 0x1c0c)[1]! := by
  show LeafGoal RD.plan (cD push1D) runPush1D_leaves[1]!
  rw [push1D_leaves]; exact D_leaf1 push1D
theorem RD.leaf_1c0c_2 : LeafGoal RD.plan RD.plan.cuts[93]! (RD.plan.leaves addr% RD + 0x1c0c)[2]! := by
  show LeafGoal RD.plan (cD push1D) runPush1D_leaves[2]!
  rw [push1D_leaves]; exact D_leaf2 push1D
theorem RD.leaf_1c0c_3 : LeafGoal RD.plan RD.plan.cuts[93]! (RD.plan.leaves addr% RD + 0x1c0c)[3]! := by
  show LeafGoal RD.plan (cD push1D) runPush1D_leaves[3]!
  rw [push1D_leaves]; exact D_leaf3 push1D

/-! ## The dispatch head and the epilogue: cut lemmas -/

theorem RD.cut_84 : CutOK RD.plan RD.plan.cuts[1]! := by
  cut_intro; intro σ mh hA
  exact ⟨(cutH_facts hA.1).1, (cutH_facts hA.1).2, hA.1.lay.1, hA.2.1⟩

theorem RD.cut_54ac : CutOK RD.plan RD.plan.cuts[2]! := by
  cut_intro; intro σ mh hA
  exact ⟨(cutH_facts hA.1).1, (cutH_facts hA.1).2, hA.1.lay.1, hA.2.1⟩

/-! ## The handler heads of `ADD` and `PUSH1`: cut lemmas -/

theorem RD.cut_d8 : CutOK RD.plan RD.plan.cuts[4]! := by
  cut_intro; intro σ mh hA
  exact ⟨(cutH_facts hA.1).1, (cutH_facts hA.1).2, hA.1.lay.1, hA.2.1⟩

theorem RD.cut_1b5c : CutOK RD.plan RD.plan.cuts[25]! := by
  cut_intro; intro σ mh hA
  exact ⟨(cutH_facts hA.1).1, (cutH_facts hA.1).2, hA.1.lay.1, hA.2.1⟩

end ZesuExec.Fn.Interp
