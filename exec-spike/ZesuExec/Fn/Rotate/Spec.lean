import ZesuExec.Fn.Rotate.Model
import ZesuExec.Platform

/-!
# `std.mem.rotate` copies: one contract over the element size (programme plan S16)

`rotate(T, items, amount)` with `a0` = `items.ptr`, `a1` = `items.len`, `a2` = `amount`. A copy
is a `Cfg`: entry, element size `E`, frame size `fs`, the frame slots the prologue saves
(offset, register) and the callee-saved registers the body never writes.

`PreAt c img` (over the image `img`; programme plan S38.4): `amount ≤ len` (Zig's slice bound `items[0..amount]`), the `E·len` bytes of the slice are
present and writable, the frame below `sp` is present and does not meet the slice.
`Post`: a return (callee-saved registers kept), memory changed only in the slice and the frame,
and element `e` of the slice holds the entry's element `(e + amount) % len`.
-/

namespace ZesuExec.Fn.Rotate
open ZesuExec ZesuExec.Sym

structure Cfg where
  entry : Nat
  /-- element size in bytes -/
  E : Nat
  /-- frame size -/
  fs : Nat
  /-- (frame offset, register) of each register the prologue saves -/
  saved : List (Nat × Nat)
  /-- callee-saved registers other than `sp`, `s0` and the saved ones; the body never writes
  them -/
  kept : List Nat
  /-- the saved slots lie in the frame, do not overlap, and name registers -/
  saved_le : ∀ s ∈ saved, s.1 + 8 ≤ fs := by decide
  saved_disj : saved.Pairwise (fun x y => x.1 + 8 ≤ y.1 ∨ y.1 + 8 ≤ x.1) := by decide
  saved_reg : ∀ s ∈ saved, s.2 < 32 := by decide
  fs_align : fs % 16 = 0 := by decide

section
variable (c : Cfg)

def ptr (m : Machine) : Word := m.reg 10
def len (m : Machine) : Nat := (m.reg 11).toNat
def amt (m : Machine) : Nat := (m.reg 12).toNat
def frame (m : Machine) : Word := m.reg 2 - BitVec.ofNat 64 c.fs

/-- The precondition over the image `img` (`Final.lean`: `Pre c` is `PreAt c zesuImage`). -/
def PreAt (img : Image) (m : Machine) : Prop :=
  RodataLoaded img m ∧ StackOk m c.fs ∧ RetAligned m ∧ amt m ≤ len m ∧
  Machine.writable (ptr m).toNat (c.E * len m) = true ∧
  (∀ j < c.E * len m, (m.mem (ptr m + BitVec.ofNat 64 j)).isSome) ∧
  Disjoint (ptr m, c.E * len m) (frame c m, c.fs)

/-- The slice or the frame. -/
def Writes (m : Machine) (a : Word) : Prop :=
  InRange (ptr m) (c.E * len m) a ∨ InRange (frame c m) c.fs a

def Post (m m' : Machine) : Prop :=
  Returns m m' ∧ SameOutside (Writes c m) m m' ∧
  ∀ e < len m, ∀ o < c.E, m'.mem (ptr m + BitVec.ofNat 64 (c.E * e + o)) =
    m.mem (ptr m + BitVec.ofNat 64 (c.E * ((e + amt m) % len m) + o))

/-- Facts every cut after the prologue keeps: `sp` and `s0` as the prologue sets them, `ra` and
the kept registers unchanged, the saved registers in their frame slots, the frame present,
memory changed only in the slice and the frame, rodata loaded. -/
def Common (img : Image) (m mh : Machine) : Prop :=
  RodataLoaded img mh ∧ mh.reg 2 = frame c m ∧ mh.reg 8 = m.reg 2 ∧ mh.reg 1 = m.reg 1 ∧
  (∀ i ∈ c.kept, mh.reg (Fin.ofNat 32 i) = m.reg (Fin.ofNat 32 i)) ∧
  (∀ s ∈ c.saved, ∀ t < 8, mh.mem (frame c m + BitVec.ofNat 64 (s.1 + t)) =
    some (byteOf (m.reg (Fin.ofNat 32 s.2)) t)) ∧
  (∀ j < c.fs, (mh.mem (frame c m + BitVec.ofNat 64 j)).isSome) ∧
  SameOutside (Writes c m) m mh

/-- The memory states at the loop heads of the three reversals, from the entry bytes. -/
def G0 (m : Machine) : Nat → Nat → Byte := bytesOf c.E (ptr m) m
def G1 (m : Machine) : Nat → Nat → Byte := rev 0 (amt m) (G0 c m)
def G2 (m : Machine) : Nat → Nat → Byte := rev (amt m) (len m - amt m) (G1 c m)
def G3 (m : Machine) : Nat → Nat → Byte := rev 0 (len m) (G2 c m)

end

/-! ## Facts from `Pre` -/

section
variable {c : Cfg} {img : Image} {m : Machine}

theorem pre_fit (h : PreAt c img m) : (ptr m).toNat + c.E * len m ≤ Layout.ramHi := by
  have := h.2.2.2.2.1
  simp [Machine.writable, Machine.inRange] at this; omega

theorem pre_frame (h : PreAt c img m) : (frame c m).toNat = (m.reg 2).toNat - c.fs ∧
    Layout.ramLo ≤ (frame c m).toNat ∧ (m.reg 2).toNat ≤ Layout.ramHi ∧
    Layout.ramLo + c.fs ≤ (m.reg 2).toNat := by
  obtain ⟨-, ⟨-, hlo, hhi, -⟩, -⟩ := h
  unfold frame
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  simp only [Layout.ramLo, Layout.ramHi] at hlo hhi ⊢
  have : (m.reg 2).toNat < 2 ^ 64 := (m.reg 2).isLt
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The rotation at the end of the third reversal. -/
theorem post_slice (h : PreAt c img m) {m' : Machine} (hs : SliceIs c.E (len m) (ptr m) m' (G3 c m)) :
    ∀ e < len m, ∀ o < c.E, m'.mem (ptr m + BitVec.ofNat 64 (c.E * e + o)) =
      m.mem (ptr m + BitVec.ofNat 64 (c.E * ((e + amt m) % len m) + o)) := by
  intro e he o ho
  rw [hs e he o ho]
  simp only [G3, G2, G1]
  rw [rev_rotate _ h.2.2.2.1 he]
  have hlt : (e + amt m) % len m < len m := Nat.mod_lt _ (by omega)
  exact (slice_bytesOf h.2.2.2.2.2.1 _ hlt o ho).symm

end

/-! ## Non-vacuity: RAM the witness holds (`Final.lean` builds the witness) -/

/-- RAM bytes the witness holds: `[ramAddr+0x0, ramAddr+0x10000)`. -/
def witnessRam (a : Nat) : Bool := plat% ramAddr ≤ a && a < plat% ramAddr + 0x10000

theorem witnessRam_of {x : Word} {v : Nat} (hx : x.toNat = v) (h1 : plat% ramAddr ≤ v)
    (h2 : v < plat% ramAddr + 0x10000) : witnessRam x.toNat = true := by
  rw [hx]; simp [witnessRam]; omega

end ZesuExec.Fn.Rotate
