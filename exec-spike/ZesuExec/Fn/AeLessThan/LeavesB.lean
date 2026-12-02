import ZesuExec.Fn.AeLessThan.Leaves

/-! `buildAccessedEntries…lt`: the leaves of byte cuts 2–10 (`bleaf`, `Leaves.lean`). -/

namespace ZesuExec.Fn.AeLessThan
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Machine
open ZesuExec.Fn.MergeInPlace (lexLt)

theorem Ae.leaf_158_0 : LeafGoal Ae.plan Ae.plan.cuts[1]! (Ae.plan.leaves addr% Ae + 0x158)[0]! := by bleaf
theorem Ae.leaf_158_1 : LeafGoal Ae.plan Ae.plan.cuts[1]! (Ae.plan.leaves addr% Ae + 0x158)[1]! := by bleaf
theorem Ae.leaf_158_2 : LeafGoal Ae.plan Ae.plan.cuts[1]! (Ae.plan.leaves addr% Ae + 0x158)[2]! := by bleaf
theorem Ae.leaf_158_3 : LeafGoal Ae.plan Ae.plan.cuts[1]! (Ae.plan.leaves addr% Ae + 0x158)[3]! := by bleaf
theorem Ae.leaf_178_0 : LeafGoal Ae.plan Ae.plan.cuts[2]! (Ae.plan.leaves addr% Ae + 0x178)[0]! := by bleaf
theorem Ae.leaf_178_1 : LeafGoal Ae.plan Ae.plan.cuts[2]! (Ae.plan.leaves addr% Ae + 0x178)[1]! := by bleaf
theorem Ae.leaf_178_2 : LeafGoal Ae.plan Ae.plan.cuts[2]! (Ae.plan.leaves addr% Ae + 0x178)[2]! := by bleaf
theorem Ae.leaf_178_3 : LeafGoal Ae.plan Ae.plan.cuts[2]! (Ae.plan.leaves addr% Ae + 0x178)[3]! := by bleaf
theorem Ae.leaf_194_0 : LeafGoal Ae.plan Ae.plan.cuts[3]! (Ae.plan.leaves addr% Ae + 0x194)[0]! := by bleaf
theorem Ae.leaf_194_1 : LeafGoal Ae.plan Ae.plan.cuts[3]! (Ae.plan.leaves addr% Ae + 0x194)[1]! := by bleaf
theorem Ae.leaf_194_2 : LeafGoal Ae.plan Ae.plan.cuts[3]! (Ae.plan.leaves addr% Ae + 0x194)[2]! := by bleaf
theorem Ae.leaf_194_3 : LeafGoal Ae.plan Ae.plan.cuts[3]! (Ae.plan.leaves addr% Ae + 0x194)[3]! := by bleaf
theorem Ae.leaf_1b0_0 : LeafGoal Ae.plan Ae.plan.cuts[4]! (Ae.plan.leaves addr% Ae + 0x1b0)[0]! := by bleaf
theorem Ae.leaf_1b0_1 : LeafGoal Ae.plan Ae.plan.cuts[4]! (Ae.plan.leaves addr% Ae + 0x1b0)[1]! := by bleaf
theorem Ae.leaf_1b0_2 : LeafGoal Ae.plan Ae.plan.cuts[4]! (Ae.plan.leaves addr% Ae + 0x1b0)[2]! := by bleaf
theorem Ae.leaf_1b0_3 : LeafGoal Ae.plan Ae.plan.cuts[4]! (Ae.plan.leaves addr% Ae + 0x1b0)[3]! := by bleaf
theorem Ae.leaf_1cc_0 : LeafGoal Ae.plan Ae.plan.cuts[5]! (Ae.plan.leaves addr% Ae + 0x1cc)[0]! := by bleaf
theorem Ae.leaf_1cc_1 : LeafGoal Ae.plan Ae.plan.cuts[5]! (Ae.plan.leaves addr% Ae + 0x1cc)[1]! := by bleaf
theorem Ae.leaf_1cc_2 : LeafGoal Ae.plan Ae.plan.cuts[5]! (Ae.plan.leaves addr% Ae + 0x1cc)[2]! := by bleaf
theorem Ae.leaf_1cc_3 : LeafGoal Ae.plan Ae.plan.cuts[5]! (Ae.plan.leaves addr% Ae + 0x1cc)[3]! := by bleaf
theorem Ae.leaf_1e8_0 : LeafGoal Ae.plan Ae.plan.cuts[6]! (Ae.plan.leaves addr% Ae + 0x1e8)[0]! := by bleaf
theorem Ae.leaf_1e8_1 : LeafGoal Ae.plan Ae.plan.cuts[6]! (Ae.plan.leaves addr% Ae + 0x1e8)[1]! := by bleaf
theorem Ae.leaf_1e8_2 : LeafGoal Ae.plan Ae.plan.cuts[6]! (Ae.plan.leaves addr% Ae + 0x1e8)[2]! := by bleaf
theorem Ae.leaf_1e8_3 : LeafGoal Ae.plan Ae.plan.cuts[6]! (Ae.plan.leaves addr% Ae + 0x1e8)[3]! := by bleaf
theorem Ae.leaf_204_0 : LeafGoal Ae.plan Ae.plan.cuts[7]! (Ae.plan.leaves addr% Ae + 0x204)[0]! := by bleaf
theorem Ae.leaf_204_1 : LeafGoal Ae.plan Ae.plan.cuts[7]! (Ae.plan.leaves addr% Ae + 0x204)[1]! := by bleaf
theorem Ae.leaf_204_2 : LeafGoal Ae.plan Ae.plan.cuts[7]! (Ae.plan.leaves addr% Ae + 0x204)[2]! := by bleaf
theorem Ae.leaf_204_3 : LeafGoal Ae.plan Ae.plan.cuts[7]! (Ae.plan.leaves addr% Ae + 0x204)[3]! := by bleaf
theorem Ae.leaf_220_0 : LeafGoal Ae.plan Ae.plan.cuts[8]! (Ae.plan.leaves addr% Ae + 0x220)[0]! := by bleaf
theorem Ae.leaf_220_1 : LeafGoal Ae.plan Ae.plan.cuts[8]! (Ae.plan.leaves addr% Ae + 0x220)[1]! := by bleaf
theorem Ae.leaf_220_2 : LeafGoal Ae.plan Ae.plan.cuts[8]! (Ae.plan.leaves addr% Ae + 0x220)[2]! := by bleaf
theorem Ae.leaf_220_3 : LeafGoal Ae.plan Ae.plan.cuts[8]! (Ae.plan.leaves addr% Ae + 0x220)[3]! := by bleaf
theorem Ae.leaf_23c_0 : LeafGoal Ae.plan Ae.plan.cuts[9]! (Ae.plan.leaves addr% Ae + 0x23c)[0]! := by bleaf
theorem Ae.leaf_23c_1 : LeafGoal Ae.plan Ae.plan.cuts[9]! (Ae.plan.leaves addr% Ae + 0x23c)[1]! := by bleaf
theorem Ae.leaf_23c_2 : LeafGoal Ae.plan Ae.plan.cuts[9]! (Ae.plan.leaves addr% Ae + 0x23c)[2]! := by bleaf
theorem Ae.leaf_23c_3 : LeafGoal Ae.plan Ae.plan.cuts[9]! (Ae.plan.leaves addr% Ae + 0x23c)[3]! := by bleaf

end ZesuExec.Fn.AeLessThan
