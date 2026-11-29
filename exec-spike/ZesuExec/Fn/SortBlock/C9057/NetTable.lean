import ZesuExec.Fn.SortBlock.C9057.Callees

/-!
# `sort.block.block__anon_9057`: the network loop's cuts in the plan

`netTable` is the network loop's cuts and their leaves, appended to the plan after the short
input's (`C9057/Plan.lean`), in the order of `C9057/NetVc*.lean`.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc

def netTable : List (Cut Machine × List Leaf) := []

end ZesuExec.Fn.SortBlock.C9057
