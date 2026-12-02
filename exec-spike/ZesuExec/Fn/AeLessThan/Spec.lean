import ZesuExec.Fn.AeLessThan.Addr
import ZesuExec.Fn.Base
import ZesuExec.Fn.MergeInPlace.Spec

/-!
# `main.buildAccessedEntries__struct_5732.lt` (`Ae+0x0`, 247 instructions): contract

The comparator `sort.block.block__anon_9057` sorts `SortEntry` values (24 bytes) with.
Source (`main.zig`, `buildAccessedEntries`): `SortEntry = struct { addr: [20]u8, idx: u32 }`,
`lt(_, a, b) = std.mem.lessThan(u8, &a.addr, &b.addr)`. Zig reorders the fields: `idx` is at
offset 0 and the 20-byte `addr` at offset 4 (read from the binary: the loads are bytes
`0x4`–`0x17`). Zig passes the two 24-byte values by reference: `a0` = `&a`, `a1` = `&b`. The
code is the one of `BaLessThan` (`L5392+0x0`) instruction for instruction with the field offset
`0x50` replaced by `0x4`: it compares byte `0x4` of both, then on equality saves `ra`,
`s0`–`s11` in a 208-byte frame, loads bytes `0x6`–`0x17` of both (spilling 13 of them into the
frame) and byte `0x5`, and compares byte by byte; the first differing byte decides (`sltu`), all
equal gives `false`.

`PreAt img` (over the image `img`; programme plan S38.4): rodata loaded, a 208-byte frame below
`sp`, a 4-aligned return address, and the two 20-byte address fields present, readable,
disjoint from each other and from the frame (the caller passes two different elements of one
array, or an element and a copy in its frame: elements are 24 bytes apart, so their address
fields never meet). `Final.lean` states `Pre` (`PreAt zesuImage`).
`Post`: a return (callee-saved registers restored), memory changed only in the frame, and
`a0 = 1` exactly when `lexLt` (the `std.mem.lessThan(u8, …)` model of
`Fn/MergeInPlace/Model.lean`, reached through `Fn/MergeInPlace/Spec.lean`) holds of the two
address fields, else `0`. `Contract img`: `Spec` over `img` from `PreAt img` to `Post`.
-/

namespace ZesuExec.Fn.AeLessThan
open ZesuExec ZesuExec.Fn
open ZesuExec.Fn.MergeInPlace (lexLt)

/-- `n` as a word. -/
abbrev w (n : Nat) : Word := BitVec.ofNat 64 n

def entry : Nat := addr% Ae
/-- 68 instructions on the longest path (all 20 bytes equal); the frame is 208 bytes. -/
def bound : Nat := 400
def fs : Nat := 208
/-- offset of `addr` in `SortEntry` -/
def off : Nat := 4
/-- length of `addr` -/
def klen : Nat := 20

/-- The 20-byte address field of the element at `p`, as `m` holds it. -/
def keyAt (m : Machine) (p : Word) : List Byte :=
  (List.range klen).map fun j => (m.mem (p + w (off + j))).getD 0

/-- The address field of an element given as its 24 bytes (the sort's key function). -/
def key (e : List Byte) : List Byte := (e.drop off).take klen

def frame (m : Machine) : Word := m.reg 2 - w fs

/-- The 20 bytes at `p + 4` are present and readable. -/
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

end ZesuExec.Fn.AeLessThan
