import ZesuExec.Fn.SortBlock.C9057.Forms
import ZesuExec.Fn.SortBlock.C9057.LvRuns
import ZesuExec.Fn.SortBlock.C10553.LvForms

/-!
# `sort.block.block__anon_9057`: the merge levels in the assertion form (programme plan S28)

The merge levels (`while (true)` after the networks, `len ≥ 8`) of `C10553/LvForms.lean` with this
copy's registers and frame slots (the level `LvOk` and the iterator `lS`, `lR` are 10553's, which
name no copy data). A level cut's form `lvF pc ph` has two logical variables, `x 0 = g` and
`x 1 = D`; its registers and slots (the ones live there, liveness over the whole function) by
phase `ph`:

* `head` (`B9057+0x1a18`, the level head): `s1 = items.ptr - 24`, `s2 = len`, `s6 = D`,
  `s8 = decimal_step`, `s11 = items.ptr`, `numerator_step` in slot 128; items `MInv g`;
* `endA` (`B9057+0x19cc`, the level's end after the 2-way branch: `nextLevel`): `s1`, `s2`, `s6`,
  `s11`, `decimal_step` in slot 112, `numerator_step` in slot 128; items `MInv (2g)`;
* `endB` (`B9057+0x19c0`, the level's end after the 4-way branch): `endA` without `s1`;
* `qx` (`B9057+0x349c`, the 4-way branch's exit after its first `nextLevel`): `a0 = decimal_step`,
  `s2`, `s6`, `numerator_step` in slot 128; items `MInv (2g)`.

The slots every phase has: slot 0 (`2^62`), `len` (104), `D` (120), `items.ptr + 23` (136),
`items.ptr - 48` (144), `items.ptr + 47` (152), `items.ptr - 12` (224), `items.ptr + 11` (240),
`items.ptr` (248), `items.ptr - 24` (256).

Budgets: `2^56` per level, read off `decimal_step` (`log2` grows by one per level).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR)

/-- `items.ptr - k`. -/
abbrev pmk (m : Machine) (k : Nat) : Word := ptr m + w (2 ^ 64 - k)

/-- The slots every level phase has. -/
def lvBase (m : Machine) (D : Nat) : List (Nat × Word) :=
  [(0, w (2 ^ 62)), (104, w (len m)), (120, w D), (136, ptr m + w 23), (144, pmk m 48),
    (152, ptr m + w 47), (224, pmk m 12), (240, ptr m + w 11), (248, ptr m), (256, pmk m 24)]

inductive Lv
  | head | endA | endB | qx
  deriving DecidableEq, Repr

def Lv.done : Lv → Bool
  | .head => false
  | _ => true

def Lv.regs (m : Machine) (g D : Nat) : Lv → List (Nat × Word)
  | .head => [(9, pmk m 24), (18, w (len m)), (22, w D), (24, w (lS m D g)), (27, ptr m)]
  | .endA => [(9, pmk m 24), (18, w (len m)), (22, w D), (27, ptr m)]
  | .endB => [(18, w (len m)), (22, w D), (27, ptr m)]
  | .qx => [(10, w (lS m D g)), (18, w (len m)), (22, w D)]

def Lv.slots (m : Machine) (g D : Nat) : Lv → List (Nat × Word)
  | .head | .qx => lvBase m D ++ [(128, w (lR m D g))]
  | .endA | .endB => lvBase m D ++ [(112, w (lS m D g)), (128, w (lR m D g))]

/-- The items: the merge levels' invariant at group size `g`. -/
def LvItems (m mh : Machine) (g D : Nat) : Prop :=
  ∃ Gc, MInv cfg (G0 cfg m) (len m / D) (len m % D) D g Gc ∧ SliceIs cfg.E (len m) (ptr m) mh Gc

def lvF (pc : Nat) (ph : Lv) : Form Machine where
  pc := pc
  nv := 2
  regs := fun m x => ph.regs m (x 0) (x 1)
  facts := [preF, commonF,
    ⟨.lin, "level", fun m x _ => LvOk m (x 0) (x 1), none⟩,
    ⟨.mem, "slots", fun m x mh => SlotsAre mh (frame cfg m) (ph.slots m (x 0) (x 1)), none⟩,
    ⟨.atom, "items", fun m x mh => LvItems m mh (if ph.done then 2 * x 0 else x 0) (x 1), none⟩]

/-- What `lvF` says, as a proposition. -/
def LvA (pc : Nat) (ph : Lv) (m mh : Machine) : Prop :=
  ∃ g D, Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧ LvOk m g D ∧
    SlotsAre mh (frame cfg m) (ph.slots m g D) ∧ LvItems m mh (if ph.done then 2 * g else g) D ∧
    RegsAre mh (ph.regs m g D)

theorem lvF_iff {pc : Nat} {ph : Lv} {m mh : Machine} :
    (lvF pc ph).A m mh ↔ LvA pc ph m mh := by
  simp only [Form.A, lvF, Exs, Form.body, Facts, Slots, LvA, ← regsAre_iff]
  constructor
  · rintro ⟨hpc, g, D, hr, -, hp, hc, hl, hs, hi, -⟩
    exact ⟨g, D, hp, hpc, hc, hl, hs, hi, hr⟩
  · rintro ⟨g, D, hp, hpc, hc, hl, hs, hi, hr⟩
    exact ⟨hpc, g, D, hr, trivial, hp, hc, hl, hs, hi, trivial⟩

/-! ## Budgets -/

/-- `decimal_step` read off its frame slot (112). -/
def slS (m mh : Machine) : Nat := MergeInPlace.u64 mh (frame cfg m) 112

/-- The level head: `2^56` for each level left (`log2 decimal_step` grows by one per level). -/
def bLv (_ mh : Machine) : Nat := 2 ^ 56 * (32 - Nat.log2 (mh.reg 24).toNat)
/-- The level's end: one level less, `2^20` for the end itself, plus `K`. -/
def bLe (K : Nat) (m mh : Machine) : Nat := 2 ^ 56 * (31 - Nat.log2 (slS m mh)) + 2 ^ 20 + K
/-- The 4-way branch's exit: `bLe` with `decimal_step` in `a0`. -/
def bLx (_ mh : Machine) : Nat := 2 ^ 56 * (31 - Nat.log2 (mh.reg 10).toNat) + 2 ^ 20 + 200

def lvC (pc : Nat) (ph : Lv) (b : Machine → Machine → Nat) : Cut Machine :=
  ⟨pc, SF cfg, (lvF pc ph).A, fun m mh => envF cfg m mh, b⟩

def cL218 : Cut Machine := lvC addr% B9057 + 0x19c0 .endB (bLe 100)
def cL224 : Cut Machine := lvC addr% B9057 + 0x19cc .endA (bLe 0)
def cL270 : Cut Machine := lvC addr% B9057 + 0x1a18 .head bLv
def cLecf4 : Cut Machine := lvC addr% B9057 + 0x349c .qx bLx

end ZesuExec.Fn.SortBlock.C9057
