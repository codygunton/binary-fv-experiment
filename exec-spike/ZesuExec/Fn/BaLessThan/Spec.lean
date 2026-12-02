import ZesuExec.Fn.BaLessThan.Addr
import ZesuExec.Fn.Base
import ZesuExec.Fn.MergeInPlace.Spec

/-!
# `transition.BaTracker.computeHash__anon_5051__struct_5392.lessThan` (`L5392+0x0`, 247 instructions): contract

The comparator `sort.block.block__anon_10553` sorts `bal.EncodeEntry` values (104 bytes) with.
Source (`transition.zig`, `BaTracker.computeHash`): `lessThan(_, a, b) = std.mem.lessThan(u8,
&a.address, &b.address)`, the 20-byte `address` field at offset 80. Zig passes the two 104-byte
values by reference: `a0` = `&a`, `a1` = `&b`. The code (read from the binary) compares byte
`0x50` of both, then on equality saves `ra`, `s0`–`s11` in a 208-byte frame, loads bytes
`0x52`–`0x63` of both (spilling 13 of them into the frame) and byte `0x51`, and compares
byte by byte; the first differing byte decides (`sltu`), all equal gives `false`.

`PreAt img` (over the image `img`; programme plan S38.4): rodata loaded, a 208-byte frame below
`sp`, a 4-aligned return address, and the two
20-byte address fields present, readable, disjoint from each other and from the frame (the
callers pass two different elements of one array, or an element and a copy in their frame:
elements are 104 bytes apart, so their address fields never meet).
`Post`: a return (callee-saved registers restored), memory changed only in the frame, and
`a0 = 1` exactly when `lexLt` (the `std.mem.lessThan(u8, …)` model of
`Fn/MergeInPlace/Model.lean`) holds of the two address fields, else `0`.
`Contract img` is `Spec` over `img`; `Final.lean` states it at `zesuImage` (`Pre`, `l5392_spec`).
-/

namespace ZesuExec.Fn.BaLessThan
open ZesuExec
open ZesuExec.Fn.MergeInPlace (lexLt)

/-- `n` as a word. -/
abbrev w (n : Nat) : Word := BitVec.ofNat 64 n

def entry : Nat := addr% L5392
/-- 68 instructions on the longest path (all 20 bytes equal); the frame is 208 bytes. -/
def bound : Nat := 400
def fs : Nat := 208
/-- offset of `address` in `bal.EncodeEntry` -/
def off : Nat := 80
/-- length of `address` -/
def klen : Nat := 20

/-- The 20-byte address field of the element at `p`, as `m` holds it. -/
def keyAt (m : Machine) (p : Word) : List Byte :=
  (List.range klen).map fun j => (m.mem (p + w (off + j))).getD 0

/-- The address field of an element given as its 104 bytes (the sort's key function). -/
def key (e : List Byte) : List Byte := (e.drop off).take klen

def frame (m : Machine) : Word := m.reg 2 - w fs

/-- The 20 bytes at `p + 80` are present and readable. -/
def FieldOk (m : Machine) (p : Word) : Prop :=
  Machine.readable (p + w off).toNat klen = true ∧ ∀ j < klen, (m.mem (p + w off + w j)).isSome

/-- The precondition over the image `img` (`Final.lean`: `Pre` is `PreAt zesuImage`). -/
def PreAt (img : Image) (m : Machine) : Prop :=
  RodataLoaded img m ∧ StackOk m fs ∧ RetAligned m ∧
  FieldOk m (m.reg 10) ∧ FieldOk m (m.reg 11) ∧
  Disjoint (m.reg 10 + w off, klen) (m.reg 11 + w off, klen) ∧
  Disjoint (m.reg 10 + w off, klen) (frame m, fs) ∧
  Disjoint (m.reg 11 + w off, klen) (frame m, fs)

/-- The result as `a0` holds it. -/
def res (b : Bool) : Word := if b then 1 else 0

def Post (m m' : Machine) : Prop :=
  Returns m m' ∧ SameOutside (InRange (frame m) fs) m m' ∧
  m'.reg 10 = res (lexLt (keyAt m (m.reg 10)) (keyAt m (m.reg 11)))

/-- The contract over the image `img`. -/
def Contract (img : Image) : Prop := Spec img entry bound (PreAt img) Post

end ZesuExec.Fn.BaLessThan
