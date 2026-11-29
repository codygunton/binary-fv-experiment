import ZesuExec.Fn.SortBlock.C9057.Forms

/-!
# `sort.block.block__anon_9057`: the short input's cuts

| index | pc | form | state |
|---:|---|---|---|
| 0 | `0x8006b858` | `fE` | `S0 cfg` |
| 1 | `0x8006b8d8` | `fD8` (after `lt(x1, x0)`, three elements) | `Rotate.SO` |
| 2 | `0x8006b8f0` | `fF0` (after `if … swap(0, 1)`) | `Rotate.SO` |
| 3 | `0x8006b904` | `f904` (after `lt(x2, x1)`) | `Rotate.SO` |
| 4 | `0x8006b920` | `f920` (after `swap(1, 2)`) | `Rotate.SO` |
| 5 | `0x8006b930` | `f930` (after the second `lt(x1, x0)`) | `SE cfg` |
| 6 | `0x800740c8` | `f40c8` (after `lt(x1, x0)`, two elements) | `SE cfg` |
| 7 | `0x80074124` | `epiF` (the epilogue join) | `SE cfg` |

The cuts at `0x8006b930` and `0x800740c8` are in the epilogue's state: their runs restore the
frame and tail-call `mem.swap` (`swap(0, 1)`).

Budgets: `bound = 2^64` at the entry; otherwise the longest path to the return, a comparator call
`AeLessThan.bound` (400), a `mem.swap` call `MemSwap.C9080.bound` (82), with margin.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc

def bound : Nat := 2 ^ 64

def cE : Cut Machine := ⟨entry, S0 cfg, fE.A, fun m _ => env0 cfg m, fun _ _ => bound⟩
def cD8 : Cut Machine := ⟨0x8006b8d8, Rotate.SO, fD8.A, fun _ mh => Rotate.envO mh, fun _ _ => 1250⟩
def cF0 : Cut Machine := ⟨0x8006b8f0, Rotate.SO, fF0.A, fun _ mh => Rotate.envO mh, fun _ _ => 1150⟩
def c904 : Cut Machine := ⟨0x8006b904, Rotate.SO, f904.A, fun _ mh => Rotate.envO mh, fun _ _ => 700⟩
def c920 : Cut Machine := ⟨0x8006b920, Rotate.SO, f920.A, fun _ mh => Rotate.envO mh, fun _ _ => 600⟩
def c930 : Cut Machine := ⟨0x8006b930, SE cfg, f930.A, fun m mh => envE cfg m mh, fun _ _ => 150⟩
def c40c8 : Cut Machine := ⟨0x800740c8, SE cfg, f40c8.A, fun m mh => envE cfg m mh, fun _ _ => 150⟩
def cEp : Cut Machine := ⟨epi, SE cfg, epiF.A, fun m mh => envE cfg m mh, fun _ _ => 20⟩

/-- The short input's cuts and their leaves (plan indices 0–7). -/
def shortTable : List (Cut Machine × List Leaf) := [
  (cE, runE_leaves), (cD8, runD8_leaves), (cF0, runF0_leaves), (c904, run904_leaves),
  (c920, run920_leaves), (c930, run930_leaves), (c40c8, run40c8_leaves), (cEp, runEp_leaves)]

end ZesuExec.Fn.SortBlock.C9057
