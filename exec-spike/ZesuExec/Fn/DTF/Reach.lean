import ZesuExec.Fn.DTF.LeavesGen
import ZesuExec.Fn.DTF.Exit
import ZesuExec.Fn.DTF.Entry
import ZesuExec.Fn.DTF.Jump
import ZesuExec.Fn.DTF.AuthOwn
import ZesuExec.Fn.DTF.AuthFields
import ZesuExec.Fn.DTF.AuthStore
import ZesuExec.Fn.DTF.ErrWrite
import ZesuExec.Fn.DTF.AlOrigin
import ZesuExec.Fn.DTF.HashOrigin
import ZesuExec.Fn.DTF.AuthOrigin
import ZesuExec.Fn.DTF.Dc4

/-!
# DTF assembly (programme plan S7 step 3)

`zesu_assemble DTF`: every cut lemma and leaf is proved (no open item), so it gives
`DTF.reach : ∀ img, image.Sub img → ∀ c ∈ (DTF.plan img).cuts, ∀ σ m, c.A σ m → Reaches …`
(`txAccessList`'s callee is TX's contract over `img`, `σ.cTX`).
-/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym ZesuExec.Vc

zesu_assemble DTF

end ZesuExec.Fn.DTF
