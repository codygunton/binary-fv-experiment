import ZesuExec.Fn.SortBlock.C10553.Runs
import ZesuExec.Vc.Form

/-!
# `sort.block.block__anon_10553`: cut assertions in the assertion form (programme plan S24, S28)

`σ` is the entry machine `m`. The short-input arms (`items.len < 4`) in the source are
`if lt(x1, x0) swap(0, 1)` (two elements) and the insertion sort of three
`if lt(x1, x0) swap(0, 1); if lt(x2, x1) { swap(1, 2); if lt(x1, x0) swap(0, 1) }`; the code
calls the comparator `computeHash…lessThan` for each `lt` and swaps two elements byte by byte.
The items at each point are a function of the entry items `G0 cfg m`: `G1 m` after the first
conditional swap, `G2 m` after the second (`if lt(x2, x1) swap(1, 2)`).

* `fE`: the entry machine and `Pre`.
* `retF pc n e G eqs` (after a comparator call): `Pre`, `len = n`, `Common`, the items `G m`, `a0`
  the comparator's result on elements `e + 1` and `e` (`lt`), and the copy's register equations.
* `swapF pc n i lo off G eqs` (a swap loop before byte `x 0`): `lt (G m) i`, the items `G m`
  with the first `x 0` bytes of elements `i` and `i + 1` exchanged (`revAt i 2 0 (x 0)`), register
  `lo` at that byte of element `i` plus `off`.
* `epiF` (the epilogue join): `Pre`, `Common`, and the items some `G` whose rows are a sorted
  permutation of the entry's.

`RetA`, `SwapA`, `EpiA`, `EntA` are the same assertions as propositions; `retF_iff`, `swapF_iff`,
`epiF_iff`, `fE_iff`: each form means its proposition.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy)
open ZesuExec.Fn.Rotate (SliceIs revAt rev)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

instance (E n : Nat) (p : Word) (m : Machine) (G : Nat → Nat → Byte) :
    Decidable (SliceIs E n p m G) := by unfold SliceIs; infer_instance

/-! ## The short arms' item states -/

/-- Element `e + 1` of `G` is below element `e` (the comparator's answer). -/
def lt (G : Nat → Nat → Byte) (e : Nat) : Bool := ltBy cfg.key (row cfg.E G (e + 1)) (row cfg.E G e)

/-- After `if lt(x1, x0) swap(0, 1)`. -/
def G1 (m : Machine) : Nat → Nat → Byte :=
  if lt (G0 cfg m) 0 then rev 0 2 (G0 cfg m) else G0 cfg m

/-- After `if lt(x2, x1) swap(1, 2)`. -/
def G2 (m : Machine) : Nat → Nat → Byte := if lt (G1 m) 1 then rev 1 2 (G1 m) else G1 m

def epi : Nat := addr% B10553 + 0x5d50

/-! ## Propositions -/

def EntA (m mh : Machine) : Prop := mh = m ∧ mh.pc.toNat = entry ∧ Pre cfg m

def RetA (pc n e : Nat) (G : Machine → Nat → Nat → Byte) (eqs : Machine → List (Nat × Word))
    (m mh : Machine) : Prop :=
  Pre cfg m ∧ mh.pc.toNat = pc ∧ len m = n ∧ Common cfg m mh ∧
    SliceIs cfg.E (len m) (ptr m) mh (G m) ∧
    mh.reg (Fin.ofNat 32 10) = BaLessThan.res (lt (G m) e) ∧ RegsAre mh (eqs m)

def SwapA (pc n i lo off : Nat) (G : Machine → Nat → Nat → Byte) (eqs : Machine → List (Nat × Word))
    (m mh : Machine) : Prop :=
  Pre cfg m ∧ mh.pc.toNat = pc ∧ len m = n ∧ Common cfg m mh ∧ lt (G m) i = true ∧
    ∃ k, k < cfg.E ∧ SliceIs cfg.E (len m) (ptr m) mh (revAt i 2 0 k (G m)) ∧
      mh.reg (Fin.ofNat 32 lo) = ptr m + w (cfg.E * i + off + k) ∧ RegsAre mh (eqs m)

def Sorts (m mh : Machine) : Prop :=
  ∃ G, SliceIs cfg.E (len m) (ptr m) mh G ∧
    SortedPerm cfg.key (rows cfg.E (G0 cfg m) (len m)) (rows cfg.E G (len m))

def EpiA (m mh : Machine) : Prop :=
  Pre cfg m ∧ mh.pc.toNat = epi ∧ Common cfg m mh ∧ Sorts m mh

/-! ## The forms -/

def preF : Fact Machine := ⟨.atom, "Pre", fun m _ _ => Pre cfg m, none⟩
def commonF : Fact Machine := ⟨.mem, "Common", fun m _ mh => Common cfg m mh, none⟩
def lenF (n : Nat) : Fact Machine := Fact.dec .lin s!"len = {n}" fun m _ _ => len m = n
def sliceF (G : Machine → Vars → Nat → Nat → Byte) : Fact Machine :=
  Fact.dec .mem "items" fun m x mh => SliceIs cfg.E (len m) (ptr m) mh (G m x)

def fE : Form Machine where
  pc := entry
  facts := [⟨.mem, "entry", fun m _ mh => mh = m, none⟩, preF]

def retF (pc n e : Nat) (G : Machine → Nat → Nat → Byte) (eqs : Machine → List (Nat × Word)) :
    Form Machine where
  pc := pc
  regs := fun m _ => (10, BaLessThan.res (lt (G m) e)) :: eqs m
  facts := [preF, lenF n, commonF, sliceF fun m _ => G m]

def swapF (pc n i lo off : Nat) (G : Machine → Nat → Nat → Byte)
    (eqs : Machine → List (Nat × Word)) : Form Machine where
  pc := pc
  nv := 1
  regs := fun m x => (lo, ptr m + w (cfg.E * i + off + x 0)) :: eqs m
  facts := [preF, lenF n, commonF, Fact.dec .atom "swap" fun m _ _ => lt (G m) i = true,
    Fact.dec .lin "k < E" fun _ x _ => x 0 < cfg.E,
    sliceF fun m x => revAt i 2 0 (x 0) (G m)]

def epiF : Form Machine where
  pc := epi
  facts := [preF, commonF, ⟨.atom, "sorted", fun m _ mh => Sorts m mh, none⟩]

/-! ## The forms mean the propositions -/

theorem regsAre_iff {mh : Machine} : ∀ {l : List (Nat × Word)}, RegsAre mh l ↔ Regs mh l
  | [] => Iff.rfl
  | (_, _) :: _ => and_congr Iff.rfl regsAre_iff

variable {m mh : Machine}

theorem fE_iff : fE.A m mh ↔ EntA m mh :=
  ⟨fun ⟨hpc, _, _, he, hp, _⟩ => ⟨he, hpc, hp⟩,
   fun ⟨he, hpc, hp⟩ => ⟨hpc, trivial, trivial, he, hp, trivial⟩⟩

theorem retF_iff {pc n e : Nat} {G : Machine → Nat → Nat → Byte} {eqs : Machine → List (Nat × Word)} :
    (retF pc n e G eqs).A m mh ↔ RetA pc n e G eqs m mh :=
  ⟨fun ⟨hpc, ⟨h10, hr⟩, _, hp, hl, hc, hs, _⟩ => ⟨hp, hpc, hl, hc, hs, h10, regsAre_iff.mpr hr⟩,
   fun ⟨hp, hpc, hl, hc, hs, h10, hr⟩ =>
    ⟨hpc, ⟨h10, regsAre_iff.mp hr⟩, trivial, hp, hl, hc, hs, trivial⟩⟩

theorem swapF_iff {pc n i lo off : Nat} {G : Machine → Nat → Nat → Byte}
    {eqs : Machine → List (Nat × Word)} :
    (swapF pc n i lo off G eqs).A m mh ↔ SwapA pc n i lo off G eqs m mh :=
  ⟨fun ⟨hpc, k, ⟨hlo, hr⟩, _, hp, hl, hc, hlt, hk, hs, _⟩ =>
    ⟨hp, hpc, hl, hc, hlt, k, hk, hs, hlo, regsAre_iff.mpr hr⟩,
   fun ⟨hp, hpc, hl, hc, hlt, k, hk, hs, hlo, hr⟩ =>
    ⟨hpc, k, ⟨hlo, regsAre_iff.mp hr⟩, trivial, hp, hl, hc, hlt, hk, hs, trivial⟩⟩

theorem epiF_iff : epiF.A m mh ↔ EpiA m mh :=
  ⟨fun ⟨hpc, _, _, hp, hc, hs, _⟩ => ⟨hp, hpc, hc, hs⟩,
   fun ⟨hp, hpc, hc, hs⟩ => ⟨hpc, trivial, trivial, hp, hc, hs, trivial⟩⟩

/-! ## This copy's forms -/

def f50 : Form Machine :=
  retF addr% B10553 + 0x80 3 0 (G0 cfg) fun m => [(9, ptr m), (18, ptr m + w 104)]
def f5c : Form Machine :=
  swapF addr% B10553 + 0x8c 3 0 10 0 (G0 cfg) fun m => [(9, ptr m), (18, ptr m + w 104)]
def f88 : Form Machine :=
  retF addr% B10553 + 0xb8 3 1 G1 fun m => [(9, ptr m), (18, ptr m + w 104), (19, ptr m + w 208)]
def f98 : Form Machine :=
  swapF addr% B10553 + 0xc8 3 1 19 104 G1 fun m => [(9, ptr m), (18, ptr m + w 104), (10, ptr m + w 312)]
def fc0 : Form Machine :=
  retF addr% B10553 + 0xf0 3 0 G2 fun m => [(9, ptr m), (18, ptr m + w 104)]
def fcc : Form Machine :=
  swapF addr% B10553 + 0xfc 3 0 9 0 G2 fun m => [(18, ptr m + w 104)]
def fcc00 : Form Machine :=
  retF addr% B10553 + 0x5d30 2 0 (G0 cfg) fun m => [(9, ptr m), (18, ptr m + w 104)]
def fcc08 : Form Machine :=
  swapF addr% B10553 + 0x5d38 2 0 9 0 (G0 cfg) fun m => [(18, ptr m + w 104)]

end ZesuExec.Fn.SortBlock.C10553
