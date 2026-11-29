import ZesuExec.Fn.SortBlock.C10553.Forms
import ZesuExec.Fn.BaLessThan.Proof
import ZesuExec.Vc.Assemble

/-!
# `sort.block.block__anon_10553` in the obligation framework

Plan `B10553` over `σ = ` the entry machine. Cut points (new ones are appended at the end of
`cuts`, so existing indices and leaf names stay):

| index | pc | form | state |
|---:|---|---|---|
| 0 | `0x80076ed0` | `fE` | `S0 cfg` |
| 1 | `0x80076f50` | `f50` (after `lt(x1, x0)`, three elements) | `Rotate.SO` |
| 2 | `0x80076f5c` | `f5c` (`swap(0, 1)`, byte `k`) | `SW cfg 10 0` |
| 3 | `0x80076f88` | `f88` (after `lt(x2, x1)`) | `Rotate.SO` |
| 4 | `0x80076f98` | `f98` (`swap(1, 2)`) | `SW cfg 19 104` |
| 5 | `0x80076fc0` | `fc0` (after the second `lt(x1, x0)`) | `Rotate.SO` |
| 6 | `0x80076fcc` | `fcc` (`swap(0, 1)`) | `SW cfg 9 0` |
| 7 | `0x8007cc00` | `fcc00` (after `lt(x1, x0)`, two elements) | `Rotate.SO` |
| 8 | `0x8007cc08` | `fcc08` (`swap(0, 1)`) | `SW cfg 9 0` |
| 9 | `0x8007cc20` | `epiF` (the epilogue join) | `SE cfg` |

The comparator calls return to `0x80076f50`, `0x80076f88`, `0x80076fc0`, `0x8007cc00`; their
contract is `BaLessThan.l5392_spec` with `Preserved` (`ltC`).

Budgets: `bound = 2^64` at the entry (the sort's instruction count for any length below
`2^32 / 104` is far below it); a swap loop costs 6 instructions per byte (`bW`, the byte index
read off the loop register), a comparator call `BaLessThan.bound`; the constants are the longest
path to the epilogue plus its 18 instructions.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc

/-! ## Budgets -/

def bound : Nat := 2 ^ 64

/-- The byte index of a swap loop: register `lo` minus the items' base minus `base`. -/
def kOf (lo base : Nat) (m mh : Machine) : Nat := (mh.reg (Fin.ofNat 32 lo) - ptr m).toNat - base

def bW (lo base K : Nat) (m mh : Machine) : Nat := 6 * (cfg.E - kOf lo base m mh) + K

/-! ## The comparator -/

/-- `computeHash…lessThan` (`BaLessThan.l5392_spec`), with `Preserved`. -/
def ltC : Callee Machine zesuImage where
  entry := BaLessThan.entry
  bound := BaLessThan.bound
  Pre _ _ m := BaLessThan.Pre m
  Post _ _ m m' := BaLessThan.Post m m' ∧ Fn.Preserved m m'
  spec _ _ := fun m hpc hpre => Fn.Reaches.preserve (BaLessThan.l5392_spec m hpc hpre)

/-! ## The plan -/

def cE : Cut Machine := ⟨entry, S0 cfg, fE.A, fun m _ => env0 cfg m, fun _ _ => bound⟩
def c50 : Cut Machine := ⟨0x80076f50, Rotate.SO, f50.A, fun _ mh => Rotate.envO mh, fun _ _ => 2730⟩
def c5c : Cut Machine := ⟨0x80076f5c, SW cfg 10 0, f5c.A, fun _ mh => envW cfg 10 0 mh, bW 10 0 2095⟩
def c88 : Cut Machine := ⟨0x80076f88, Rotate.SO, f88.A, fun _ mh => Rotate.envO mh, fun _ _ => 1690⟩
def c98 : Cut Machine :=
  ⟨0x80076f98, SW cfg 19 104, f98.A, fun _ mh => envW cfg 19 104 mh, bW 19 208 1054⟩
def cc0 : Cut Machine := ⟨0x80076fc0, Rotate.SO, fc0.A, fun _ mh => Rotate.envO mh, fun _ _ => 650⟩
def ccc : Cut Machine := ⟨0x80076fcc, SW cfg 9 0, fcc.A, fun _ mh => envW cfg 9 0 mh, bW 9 0 21⟩
def cc00 : Cut Machine := ⟨0x8007cc00, Rotate.SO, fcc00.A, fun _ mh => Rotate.envO mh, fun _ _ => 650⟩
def cc08 : Cut Machine := ⟨0x8007cc08, SW cfg 9 0, fcc08.A, fun _ mh => envW cfg 9 0 mh, bW 9 0 20⟩
def cEp : Cut Machine := ⟨epi, SE cfg, epiF.A, fun m mh => envE cfg m mh, fun _ _ => 20⟩

def vcPlan : Plan Machine zesuImage where
  cuts := [cE, c50, c5c, c88, c98, cc0, ccc, cc00, cc08, cEp]
  fuel := 400
  leaves := fun pc =>
    if pc = entry then runE_leaves else if pc = 0x80076f50 then run50_leaves
    else if pc = 0x80076f5c then run5c_leaves else if pc = 0x80076f88 then run88_leaves
    else if pc = 0x80076f98 then run98_leaves else if pc = 0x80076fc0 then runc0_leaves
    else if pc = 0x80076fcc then runcc_leaves else if pc = 0x8007cc00 then runcc00_leaves
    else if pc = 0x8007cc08 then runcc08_leaves else if pc = epi then runEp_leaves else []
  callee := fun r =>
    if r = 0x80076f50 ∨ r = 0x80076f88 ∨ r = 0x80076fc0 ∨ r = 0x8007cc00 then some ltC else none
  Post := Post cfg

zesu_plan B10553 := vcPlan

end ZesuExec.Fn.SortBlock.C10553
