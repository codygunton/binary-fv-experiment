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
import ZesuExec.Sail.Run

/-!
# `sort.block.block__anon_10553`: `B10553.reach`, `b10553_spec` and `b10553_sail`

`zesu_assemble B10553` takes the 472 cut theorems and every leaf theorem (the files above; the
run equations by name from `RunAliases.lean`) and gives `B10553.reach`. At the entry cut `cE`,
whose assertion is `Pre` of the entry machine (with `KeysDistinct`: the flag is set) and whose
budget is `bound`, it is `b10553_spec`; `sail_reaches` lifts it to the Sail model. The
postcondition is written out (it is `Post cfg`): a return, memory changed only in the items, the
stack and the scratch word, and the items a sorted permutation of the entry's (`SortedPerm`, the
model) by the entries' 20-byte addresses (`BaLessThan.key`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.SailLink ZesuExec.Machine ZesuExec.Fn.SortBlock

set_option maxHeartbeats 400000 in
zesu_assemble B10553

theorem cE_mem : cE ∈ B10553.plan.cuts := by
  show cE ∈ cutTable.map (·.1)
  exact List.mem_map_of_mem (f := (·.1)) (a := (cE, runE_leaves)) List.mem_cons_self

theorem b10553_spec : Spec zesuImage entry bound (Pre cfg)
    (fun m m' => Returns m m' ∧ SameOutside (Writes cfg m) m m' ∧
      SortedPerm cfg.key (elems cfg m (ptr m) (len m)) (elems cfg m' (ptr m) (len m))) :=
  fun m hpc hpre => B10553.reach cE cE_mem m m (fE_iff.mpr ⟨rfl, hpc, hpre⟩)

theorem b10553_sail {m : Machine} {s : BinaryFv.RiscV.State} (h : Rel zesuImage m s)
    (hpc : m.pc.toNat = entry) (hpre : Pre cfg m) :
    SailReaches zesuImage bound (fun s' => ∃ m', Rel zesuImage m' s' ∧
      (Returns m m' ∧ SameOutside (Writes cfg m) m m' ∧
        SortedPerm cfg.key (elems cfg m (ptr m) (len m)) (elems cfg m' (ptr m) (len m)))) s :=
  sail_reaches h (b10553_spec m hpc hpre)

end ZesuExec.Fn.SortBlock.C10553
