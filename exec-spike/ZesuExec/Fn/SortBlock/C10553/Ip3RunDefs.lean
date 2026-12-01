import ZesuExec.Fn.SortBlock.C10553.Ip3States
import ZesuExec.Image.Names

/-!
# `sort.block.block__anon_10553`: runs of the in-place pair loop (programme plan S28, phase P3)

One run per cut point of the pair loop `B10553+0x3edc … B10553+0x5684`: from the frame state `SF` at
call returns, joins and loop heads, from `SBK` (`Ip3States.lean`) at the 22 byte-swap loops; `B10553+0x4580` (`blockSwap(blockA.start, minA)`) has a second run
from `SB1` for `minA = blockA.start` (the two addresses coincide).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

end ZesuExec.Fn.SortBlock.C10553
