import ZesuExec.Fn.MemSwap.C9080.Runs
import ZesuExec.Vc.Assemble

/-!
# `mem.swap__anon_9080` in the obligation framework

`σ` is the entry machine `m`. Two cuts at the entry: `cE` (alt 0, the elements disjoint, state
`S0`) and `cQ` (alt 1, `a0 = a1`, state `SQ`); `PreAt image` is their disjunction. Each has one
leaf, the return after 82 instructions; the budget is `bound`. The plan is over `image`.
-/

namespace ZesuExec.Fn.MemSwap.C9080
open ZesuExec ZesuExec.Sym ZesuExec.Vc

def cE : Cut Machine where
  pc := entry
  S := S0
  A := fun m mh => mh = m ∧ mh.pc.toNat = entry ∧ PreAt image m ∧
    Disjoint (m.reg 10, E) (m.reg 11, E)
  env := fun m _ => env0 m
  budget := fun _ _ => bound

def cQ : Cut Machine where
  pc := entry
  S := SQ
  A := fun m mh => mh = m ∧ mh.pc.toNat = entry ∧ PreAt image m ∧ m.reg 10 = m.reg 11
  env := fun m _ => envQ m
  budget := fun _ _ => bound
  alt := 1

def vcPlan : Plan Machine image where
  cuts := [cE, cQ]
  fuel := 200
  leaves := fun pc => if pc = entry then runE_leaves else []
  leavesAlt := fun pc k => if pc = entry ∧ k = 1 then runQ_leaves else []
  callee := fun _ => none
  Post := Post

zesu_plan Swap9080 := vcPlan

end ZesuExec.Fn.MemSwap.C9080
