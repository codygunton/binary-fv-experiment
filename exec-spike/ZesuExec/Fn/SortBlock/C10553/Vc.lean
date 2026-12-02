import ZesuExec.Fn.SortBlock.C10553.Forms
import ZesuExec.Vc.Assemble

/-!
# `sort.block.block__anon_10553` in the obligation framework

Plan `B10553` over `σ = ` the entry machine. Cut points (new ones are appended at the end of
`cuts`, so existing indices and leaf names stay):

| index | pc | form | state |
|---:|---|---|---|
| 0 | `B10553+0x0` | `fE` | `S0 cfg` |
| 1 | `B10553+0x80` | `f50` (after `lt(x1, x0)`, three elements) | `Rotate.SO` |
| 2 | `B10553+0x8c` | `f5c` (`swap(0, 1)`, byte `k`) | `SW cfg 10 0` |
| 3 | `B10553+0xb8` | `f88` (after `lt(x2, x1)`) | `Rotate.SO` |
| 4 | `B10553+0xc8` | `f98` (`swap(1, 2)`) | `SW cfg 19 104` |
| 5 | `B10553+0xf0` | `fc0` (after the second `lt(x1, x0)`) | `Rotate.SO` |
| 6 | `B10553+0xfc` | `fcc` (`swap(0, 1)`) | `SW cfg 9 0` |
| 7 | `B10553+0x5d30` | `fcc00` (after `lt(x1, x0)`, two elements) | `Rotate.SO` |
| 8 | `B10553+0x5d38` | `fcc08` (`swap(0, 1)`) | `SW cfg 9 0` |
| 9 | `B10553+0x5d50` | `epiF` (the epilogue join) | `SE cfg` |

The comparator calls return to `B10553+0x80`, `B10553+0xb8`, `B10553+0xf0`, `B10553+0x5d30`; their
contract is `BaLessThan.Contract imageC`, carried by the assertions (`Ctx`), with `Preserved`
(`ltC`).

Budgets: `bound = 2^64` at the entry (`Spec.lean`; the sort's instruction count for any length below
`2^32 / 104` is far below it); a swap loop costs 6 instructions per byte (`bW`, the byte index
read off the loop register), a comparator call `BaLessThan.bound`; the constants are the longest
path to the epilogue plus its 18 instructions.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc

/-! ## Budgets -/

/-- The byte index of a swap loop: register `lo` minus the items' base minus `base`. -/
def kOf (lo base : Nat) (m mh : Machine) : Nat := (mh.reg (Fin.ofNat 32 lo) - ptr m).toNat - base

def bW (lo base K : Nat) (m mh : Machine) : Nat := 6 * (cfg.E - kOf lo base m mh) + K

/-! ## The comparator -/

/-- `computeHash…lessThan` over `imageC`: called where its `PreAt imageC` and the callees'
contracts `Ctx` hold, it returns with `Post` and `Preserved`. -/
def ltC : Callee Machine imageC where
  entry := BaLessThan.entry
  bound := BaLessThan.bound
  Pre _ _ m := BaLessThan.PreAt imageC m ∧ Ctx
  Post _ _ m m' := BaLessThan.Post m m' ∧ Fn.Preserved m m'
  spec _ _ := fun m hpc hpre => Fn.Reaches.preserve (hpre.2.ba m hpc hpre.1)

/-! ## The short input's cuts (the plan is in `C10553/Plan.lean`) -/

def cE : Cut Machine := ⟨entry, S0 cfg, fE.A, fun m _ => env0 cfg m, fun _ _ => bound⟩
def c50 : Cut Machine := ⟨addr% B10553 + 0x80, Rotate.SO, f50.A, fun _ mh => Rotate.envO mh, fun _ _ => 2730⟩
def c5c : Cut Machine := ⟨addr% B10553 + 0x8c, SW cfg 10 0, f5c.A, fun _ mh => envW cfg 10 0 mh, bW 10 0 2095⟩
def c88 : Cut Machine := ⟨addr% B10553 + 0xb8, Rotate.SO, f88.A, fun _ mh => Rotate.envO mh, fun _ _ => 1690⟩
def c98 : Cut Machine :=
  ⟨addr% B10553 + 0xc8, SW cfg 19 104, f98.A, fun _ mh => envW cfg 19 104 mh, bW 19 208 1054⟩
def cc0 : Cut Machine := ⟨addr% B10553 + 0xf0, Rotate.SO, fc0.A, fun _ mh => Rotate.envO mh, fun _ _ => 650⟩
def ccc : Cut Machine := ⟨addr% B10553 + 0xfc, SW cfg 9 0, fcc.A, fun _ mh => envW cfg 9 0 mh, bW 9 0 21⟩
def cc00 : Cut Machine := ⟨addr% B10553 + 0x5d30, Rotate.SO, fcc00.A, fun _ mh => Rotate.envO mh, fun _ _ => 650⟩
def cc08 : Cut Machine := ⟨addr% B10553 + 0x5d38, SW cfg 9 0, fcc08.A, fun _ mh => envW cfg 9 0 mh, bW 9 0 20⟩
def cEp : Cut Machine := ⟨epi, SE cfg, epiF.A, fun m mh => envE cfg m mh, fun _ _ => 20⟩

end ZesuExec.Fn.SortBlock.C10553
