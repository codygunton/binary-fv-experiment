import ZesuExec.Fn.SortBlock.C10553.NetForms
import ZesuExec.Fn.SortBlock.C10553.LvRuns
import ZesuExec.Fn.SortBlock.Level

/-!
# `sort.block.block__anon_10553`: the merge levels in the assertion form (programme plan S28)

The merge levels (`while (true)` after the networks, `len ≥ 8`) work on the levels of group size
`g = 2^j` (`Fn/SortBlock/Level.lean`): the level's iterator is `decimal_step = lS g`,
`numerator_step = lR g` (the base iterator `(S, R) = (len / D, len % D)` taken `g` ranges at a
time). A level cut's form `lvF pc done` has two logical variables, `x 0 = g` and `x 1 = D`; its
registers and frame slots are the ones live at the level head (liveness over the whole
function): `items.ptr`, `numerator_step`, `decimal_step`, `-104`, `D`, `items.ptr - 104`, `104`;
slot 0 (`2^62`), `len`, `D`, `items.ptr - 208`, `items.ptr + 104`, `items.ptr - 104`. The items:
`MInv g` at the head (`done = false`), `MInv (2g)` at the level's end (`done = true`).

Budgets: `2^56` per level, read off `decimal_step` (`log2` grows by one per level).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

/-- The level of group size `g`: `D` a power of two with `4·D ≤ len < 8·D`, `g < D` a power of
two (the level runs while `decimal_step < len`). -/
def LvOk (m : Machine) (g D : Nat) : Prop :=
  0 < D ∧ 4 * D ≤ len m ∧ len m < 8 * D ∧ D = 2 ^ Nat.log2 D ∧ 0 < g ∧ g < D ∧ g = 2 ^ Nat.log2 g

/-- `decimal_step` and `numerator_step` of the level of group size `g`. -/
abbrev lS (m : Machine) (D g : Nat) : Nat := decAt (sS m D) (sR m D) D g
abbrev lR (m : Machine) (D g : Nat) : Nat := numAt (sR m D) D g

/-! ## Facts of a level (used by the cut facts, below the plan) -/

section
variable {m : Machine} {g D : Nat}

theorem lv_sR (h : LvOk m g D) : sR m D < D := Nat.mod_lt _ h.1

theorem lv_len (h : LvOk m g D) : len m = D * sS m D + sR m D := (Nat.div_add_mod (len m) D).symm

/-- `decimal_step` of a level below `D` ranges is below `len`, at least `4`. -/
theorem lS_bounds (h : LvOk m g D) : 4 ≤ lS m D g ∧ lS m D g < len m := by
  obtain ⟨hD0, hD4, hD8, -, hg0, hgD, -⟩ := h
  have hR : sR m D < D := Nat.mod_lt _ hD0
  have hS : 4 ≤ sS m D := (Nat.le_div_iff_mul_le hD0).2 (by omega)
  have h1 : decAt (sS m D) (sR m D) D 1 ≤ decAt (sS m D) (sR m D) D g := decAt_mono hR hg0
  have h2 : decAt (sS m D) (sR m D) D (g + 1) ≤ decAt (sS m D) (sR m D) D D := decAt_mono hR hgD
  rw [decAt_succ hR, decAt_D hR] at h2
  have e1 : decAt (sS m D) (sR m D) D 1 = sS m D := by simp [decAt, Nat.div_eq_of_lt hR]
  have hl : len m = D * sS m D + sR m D := (Nat.div_add_mod _ _).symm
  show 4 ≤ decAt (sS m D) (sR m D) D g ∧ decAt (sS m D) (sR m D) D g < len m
  omega

end

/-- The registers live at the level head. -/
def lvRegs (m : Machine) (g D : Nat) : List (Nat × Word) :=
  [(9, ptr m + w 0), (14, w (lR m D g)), (15, w (lS m D g)), (18, w (2 ^ 64 - 104)), (20, w D),
    (25, ptr m + w (2 ^ 64 - 104)), (27, w 104)]

/-- The frame slots live at the level head. -/
def lvSlots (m : Machine) (D : Nat) : List (Nat × Word) :=
  [(0, w (2 ^ 62)), (232, w (len m)), (272, w D), (360, ptr m + w (2 ^ 64 - 208)),
    (384, ptr m + w 104), (416, ptr m + w (2 ^ 64 - 104))]

/-- The items: the merge levels' invariant at group size `g`. -/
def LvItems (m mh : Machine) (g D : Nat) : Prop :=
  ∃ Gc, MInv cfg (G0 cfg m) (sS m D) (sR m D) D g Gc ∧ SliceIs cfg.E (len m) (ptr m) mh Gc

/-- A level cut: the head (`done = false`, items `MInv g`) or the level's end (`MInv (2g)`). -/
def lvF (pc : Nat) (done : Bool) : Form Machine where
  pc := pc
  nv := 2
  regs := fun m x => lvRegs m (x 0) (x 1)
  facts := [preF, commonF,
    ⟨.lin, "level", fun m x _ => LvOk m (x 0) (x 1), none⟩,
    ⟨.mem, "slots", fun m x mh => SlotsAre mh (frame cfg m) (lvSlots m (x 1)), none⟩,
    ⟨.atom, "items", fun m x mh => LvItems m mh (if done then 2 * x 0 else x 0) (x 1), none⟩]

/-- What `lvF` says, as a proposition. -/
def LvA (pc : Nat) (done : Bool) (m mh : Machine) : Prop :=
  ∃ g D, Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧ LvOk m g D ∧
    SlotsAre mh (frame cfg m) (lvSlots m D) ∧ LvItems m mh (if done then 2 * g else g) D ∧
    RegsAre mh (lvRegs m g D)

theorem lvF_iff {pc : Nat} {done : Bool} {m mh : Machine} :
    (lvF pc done).A m mh ↔ LvA pc done m mh := by
  simp only [Form.A, lvF, Exs, Form.body, Facts, Slots, LvA, ← regsAre_iff]
  constructor
  · rintro ⟨hpc, g, D, hr, -, hp, hc, hl, hs, hi, -⟩
    exact ⟨g, D, hp, hpc, hc, hl, hs, hi, hr⟩
  · rintro ⟨g, D, hp, hpc, hc, hl, hs, hi, hr⟩
    exact ⟨hpc, g, D, hr, trivial, hp, hc, hl, hs, hi, trivial⟩

/-! ## Budgets -/

/-- The level head: `2^56` for each level left (`log2 decimal_step` grows by one per level). -/
def bLv (m mh : Machine) : Nat := 2 ^ 56 * (32 - Nat.log2 (mh.reg 15).toNat)
/-- The level's end: one level less, `2^20` for the end itself. -/
def bLe (m mh : Machine) : Nat := 2 ^ 56 * (31 - Nat.log2 (mh.reg 15).toNat) + 2 ^ 20

def cnLv : Cut Machine := ⟨addr% B10553 + 0x2204, SF cfg, (lvF addr% B10553 + 0x2204 false).A, fun m mh => envF cfg m mh, bLv⟩
def cnLe : Cut Machine := ⟨addr% B10553 + 0x21d0, SF cfg, (lvF addr% B10553 + 0x21d0 true).A, fun m mh => envF cfg m mh, bLe⟩

end ZesuExec.Fn.SortBlock.C10553
