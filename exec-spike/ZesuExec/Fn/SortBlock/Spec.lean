import ZesuExec.Fn.SortBlock.Model
import ZesuExec.Fn.Base

/-!
# `std.sort.block.block` copies: the contract (programme plan S28, `OPEN/sortblock/STRATEGY.md` §3)

`block(T, items, context, lessThan)` with `a0` = `items.ptr`, `a1` = `items.len` (the context is
`void`). A copy is a `Cfg`: entry, element size `E`, frame size `fs` (prologue and the 512-element
`cache`), the stack it and its callees use below `sp`, the saved slots, and the element order as
a key of an element's `E` bytes.

`PreAt img`: the rodata of the image `img` loaded, `stack` bytes below `sp` present (`StackOk`), a 4-aligned return address,
`E · len` below `2^32`, the items present writable RAM disjoint from the stack, and the 8-byte
scratch word of the `memcpy` service (`Layout.extraParams`) present and apart from both (the
cache branches copy elements with `memcpy`/`memmove`, which stage their length there).
`KeysDistinct` (only for a copy whose flag `keysDistinct` is set): the entry elements' keys
pairwise distinct. The flag is per copy, set in the copy's `Cfg` and justified from that copy's
caller (`STATEMENTS.md` S28); it is off by default, and with it off `PreAt` is the shared contract
without the conjunct (other callers of `block` sort duplicate keys). `Final.lean` states `Pre`, the
end theorems' precondition, at `zesuImage` (programme plan S38.5).
`Post`: a return (callee-saved registers restored), memory changed only in the items, the stack
and the scratch word, and the items a sorted permutation of the entry's (`SortedPerm`, the model).
-/

namespace ZesuExec.Fn.SortBlock
open ZesuExec ZesuExec.Fn.MergeInPlace

/-- `n` as a word. -/
abbrev w (n : Nat) : Word := BitVec.ofNat 64 n

structure Cfg where
  entry : Nat
  /-- element size in bytes -/
  E : Nat
  /-- frame size (`sp` at the body is `sp - fs`) -/
  fs : Nat
  /-- bytes below the entry `sp` the function and its callees use -/
  stack : Nat
  /-- (frame offset, register) of each register the prologue saves -/
  saved : List (Nat × Nat)
  /-- the order key of an element (its `E` bytes) -/
  key : List Byte → List Byte
  /-- per-copy flag: `Pre` asks for distinct keys (`KeysDistinct`); set only where the copy's
  caller sorts distinct keys (`STATEMENTS.md` S28) -/
  keysDistinct : Bool := false
  fs_le : fs ≤ stack := by decide
  fs_align : fs % 16 = 0 := by decide
  /-- the saved slots lie in the frame, do not overlap, and name registers -/
  saved_le : ∀ s ∈ saved, s.1 + 8 ≤ fs := by decide
  saved_disj : saved.Pairwise (fun x y => x.1 + 8 ≤ y.1 ∨ y.1 + 8 ≤ x.1) := by decide
  saved_reg : ∀ s ∈ saved, s.2 < 32 := by decide

section
variable (c : Cfg)

def ptr (m : Machine) : Word := m.reg 10
def len (m : Machine) : Nat := (m.reg 11).toNat
def frame (m : Machine) : Word := m.reg 2 - w c.fs
/-- The lowest stack byte the function or a callee writes. -/
def low (m : Machine) : Word := m.reg 2 - w c.stack

/-- Element `e` at `p` in `m`: its `E` bytes. -/
def elem (m : Machine) (p : Word) (e : Nat) : List Byte :=
  (List.range c.E).map fun o => (m.mem (p + w (c.E * e + o))).getD 0

/-- The `n` elements at `p` in `m`. -/
def elems (m : Machine) (p : Word) (n : Nat) : List (List Byte) := (List.range n).map (elem c m p)
/-- The `memcpy` service's scratch word (`ziskMemcpyMem` stages the length there). -/
def scratch : Word := w Layout.extraParams

/-- The scratch word present, apart from the items and the stack. -/
def ScratchOk (m : Machine) : Prop :=
  (∀ j < 8, (m.mem (scratch + w j)).isSome) ∧
  Disjoint (ptr m, c.E * len m) (scratch, 8) ∧ Disjoint (low c m, c.stack) (scratch, 8)

/-- The entry elements' keys pairwise distinct. -/
def KeysDistinct (m : Machine) : Prop := ((elems c m (ptr m) (len m)).map c.key).Nodup

def PreAt (img : Image) (m : Machine) : Prop :=
  RodataLoaded img m ∧ StackOk m c.stack ∧ RetAligned m ∧ c.E * len m < 2 ^ 32 ∧
  Machine.writable (ptr m).toNat (c.E * len m) = true ∧
  (∀ j < c.E * len m, (m.mem (ptr m + w j)).isSome) ∧
  Disjoint (ptr m, c.E * len m) (low c m, c.stack) ∧ ScratchOk c m ∧
  (c.keysDistinct = true → KeysDistinct c m)

/-- The items, the stack or the scratch word. -/
def Writes (m : Machine) (a : Word) : Prop :=
  InRange (ptr m) (c.E * len m) a ∨ InRange (low c m) c.stack a ∨ InRange scratch 8 a

def Post (m m' : Machine) : Prop :=
  Returns m m' ∧ SameOutside (Writes c m) m m' ∧
  SortedPerm c.key (elems c m (ptr m) (len m)) (elems c m' (ptr m) (len m))

end

end ZesuExec.Fn.SortBlock
