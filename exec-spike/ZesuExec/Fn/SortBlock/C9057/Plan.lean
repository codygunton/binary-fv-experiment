import ZesuExec.Fn.SortBlock.C9057.Vc
import ZesuExec.Fn.SortBlock.C9057.NetTable
import ZesuExec.Fn.SortBlock.C9057.LvTable
import ZesuExec.Fn.SortBlock.C9057.IpTable

/-!
# `sort.block.block__anon_9057`: the plan `B9057` (programme plan S28)

The cuts in order (indices are stable: new cuts go at the end): the short input's eight
(`C9057/Vc.lean`, indices 0–7), then the network loop's (`C9057/NetTable.lean`, 178, indices
8–185), then the merge levels' (`C9057/LvTable.lean`, 49, indices 186–234), then the in-place
branch's (`C9057/IpTable.lean`, from 235).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc

/-- The cuts and their leaves. -/
def cutTable : List (Cut Machine × List Leaf) := shortTable ++ netTable ++ lvTable ++ ipTable

def vcPlan : Plan Machine zesuImage where
  cuts := cutTable.map (·.1)
  fuel := 400
  leaves := fun pc => ((cutTable.find? fun p => p.1.pc == pc).map (·.2)).getD []
  leavesAlt := fun pc k =>
    ((cutTable.find? fun p => p.1.pc == pc && p.1.alt.idx == k).map (·.2)).getD []
  callee := calleeAt
  tail := tailAt
  Post := Post cfg

zesu_plan B9057 := vcPlan

end ZesuExec.Fn.SortBlock.C9057
