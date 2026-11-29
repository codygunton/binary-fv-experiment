import ZesuExec.Fn.DTF.LeavesGen
import ZesuExec.Fn.DTF.Exit
import ZesuExec.Fn.DTF.Entry
import ZesuExec.Fn.DTF.Jump
import ZesuExec.Fn.DTF.AuthOwn
import ZesuExec.Fn.DTF.AuthFields
import ZesuExec.Fn.DTF.AuthStore
import ZesuExec.Fn.DTF.ErrWrite
import ZesuExec.Fn.DTF.AlOrigin
import ZesuExec.Fn.DTF.AuthOrigin

/-!
# DTF assembly (programme plan S7 step 3)

`zesu_assemble DTF`: `DTF.Open` holds every cut lemma and leaf neither `zesu_auto` nor
`Leaves.lean` proved; `DTF.reach_from : DTF.Open → ∀ c ∈ DTF.plan.cuts, ∀ σ m, c.A σ m → Reaches …`
is conditional on `DTF.Open` only (`txAccessList`'s callee is `TX.tx_spec`).
-/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym ZesuExec.Vc

zesu_assemble DTF

end ZesuExec.Fn.DTF
