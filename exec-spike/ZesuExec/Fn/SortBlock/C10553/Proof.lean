import ZesuExec.Fn.SortBlock.C10553.Leaves
import ZesuExec.Fn.SortBlock.C10553.RunAliases
import ZesuExec.Fn.SortBlock.C10553.LoopLeaves
import ZesuExec.Fn.SortBlock.C10553.NetLoop
import ZesuExec.Fn.SortBlock.C10553.NetLeaves4
import ZesuExec.Fn.SortBlock.C10553.NetLeaves5
import ZesuExec.Fn.SortBlock.C10553.NetLeaves6
import ZesuExec.Fn.SortBlock.C10553.NetLeaves7
import ZesuExec.Fn.SortBlock.C10553.NetLeaves8
import ZesuExec.Fn.SortBlock.C10553.LvLeaves
import ZesuExec.Fn.SortBlock.C10553.PwLeaves
import ZesuExec.Fn.SortBlock.C10553.PwLeaves2
import ZesuExec.Fn.SortBlock.C10553.PwLeaves3
import ZesuExec.Fn.SortBlock.C10553.PwLeaves4
import ZesuExec.Fn.SortBlock.C10553.PwLeaves5
import ZesuExec.Fn.SortBlock.C10553.PwLeaves6
import ZesuExec.Fn.SortBlock.C10553.QwCuts
import ZesuExec.Fn.SortBlock.C10553.QwLeaves1
import ZesuExec.Fn.SortBlock.C10553.QwLeaves2
import ZesuExec.Fn.SortBlock.C10553.QwLeavesA
import ZesuExec.Fn.SortBlock.C10553.QwLeavesB
import ZesuExec.Fn.SortBlock.C10553.QwLeavesC
import ZesuExec.Fn.SortBlock.C10553.QwLeavesD
import ZesuExec.Fn.SortBlock.C10553.QwLeavesE
import ZesuExec.Fn.SortBlock.C10553.QwLeavesF
import ZesuExec.Fn.SortBlock.C10553.QwLeavesG
import ZesuExec.Fn.SortBlock.C10553.Ip4LeavesA
import ZesuExec.Fn.SortBlock.C10553.Ip4LeavesA2
import ZesuExec.Fn.SortBlock.C10553.Ip4LeavesB
import ZesuExec.Fn.SortBlock.C10553.Ip4LeavesC
import ZesuExec.Fn.SortBlock.C10553.Ip4LeavesC2
import ZesuExec.Fn.SortBlock.C10553.Ip4LeavesC3
import ZesuExec.Fn.SortBlock.C10553.Ip4LeavesD
import ZesuExec.Fn.SortBlock.C10553.Ip4LeavesD2
import ZesuExec.Fn.SortBlock.C10553.Ip4LeavesE
import ZesuExec.Fn.SortBlock.C10553.IpCutLemmas
import ZesuExec.Fn.SortBlock.C10553.IpCutsGen
import ZesuExec.Fn.SortBlock.C10553.Ip3CutsBK
import ZesuExec.Fn.SortBlock.C10553.Ip1LeavesA
import ZesuExec.Fn.SortBlock.C10553.Ip1LeavesB
import ZesuExec.Fn.SortBlock.C10553.Ip3LeavesA
import ZesuExec.Fn.SortBlock.C10553.Ip3LeavesA2
import ZesuExec.Fn.SortBlock.C10553.Ip3LeavesB
import ZesuExec.Fn.SortBlock.C10553.Ip3LeavesB2
import ZesuExec.Fn.SortBlock.C10553.Ip3LeavesC
import ZesuExec.Fn.SortBlock.C10553.Ip3LeavesD
import ZesuExec.Fn.SortBlock.C10553.Ip3LeavesD2
import ZesuExec.Fn.SortBlock.C10553.Ip3LeavesE
import ZesuExec.Fn.SortBlock.C10553.Auto

/-!
# `sort.block.block__anon_10553`: `B10553.reach` and `b10553_spec_of`

`zesu_assemble B10553` takes the 472 cut theorems and every leaf theorem (the files above; the
run equations by name from `RunAliases.lean`) and gives `B10553.reach`; the plan and its runs are
over `imageC` (the copies' and their callees' code, `Fn/SortBlock/Ctx.lean`). At the entry cut
`cE`, whose assertion is `Pre` of the entry machine (`PreAt cfg imageC`, with `KeysDistinct`: the
flag is set, and the callees' contracts `Ctx`) and whose budget is `bound`, it is
`b10553_spec_image`; `b10553_spec_of` carries it to any image containing `imageC`, given the
callees' contracts over `imageC` (programme plan S38.5). `Final.lean` states the end theorems at
`zesuImage`.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Machine ZesuExec.Fn.SortBlock

set_option maxHeartbeats 400000 in
zesu_assemble B10553

theorem cE_mem : cE ∈ B10553.plan.cuts := by
  show cE ∈ cutTable.map (·.1)
  exact List.mem_map_of_mem (f := (·.1)) (a := (cE, runE_leaves)) List.mem_cons_self

/-- The copy over `imageC`, from `Pre` (`PreI cfg`: `PreAt cfg imageC` and the callees'
contracts) to `Post cfg`. -/
theorem b10553_spec_image : Spec imageC entry bound (Pre cfg) (Post cfg) :=
  fun m hpc hpre => B10553.reach cE cE_mem m m (fE_iff.mpr ⟨rfl, hpc, hpre⟩)

/-- The copy meets its contract over any image `img` containing `imageC`, given the callees'
contracts over `imageC`. -/
theorem b10553_spec_of (img : Image) (h : imageC.Sub img) (hctx : Ctx) : Contract img :=
  Spec.of_sub h b10553_spec_image fun _ hp => PreI.of_preAt h hp hctx

end ZesuExec.Fn.SortBlock.C10553
