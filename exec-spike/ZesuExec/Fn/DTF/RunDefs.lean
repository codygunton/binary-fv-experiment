import ZesuExec.Fn.DTF.Regions
import ZesuExec.Sym.Tactic
import ZesuExec.Fn.DTF.Image

/-!
# DTF runs (programme plan S7 step 3): one `sym_run` per cut point, all with the plan's cut list

Fuel 300 (the longest segment, the result write from `DTF+0x28b8` to the epilogue cut, is 77
instructions).
-/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym

end ZesuExec.Fn.DTF
