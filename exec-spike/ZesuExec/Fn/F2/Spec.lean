import ZesuExec.Fn.F2.Addr
import ZesuExec.Fn.Base
import ZesuExec.Platform

/-!
# F2 `rlp.decodeItem` (`F2+0x0`, 116 instructions, 2 loops)

Transcribes zesislar's `ZesuSsz/Contracts/RlpDecodeItem.v` (`candidateDecodeItem`,
`candidateResult40`, `C1BResult`, `decodeItemEntryLayout`) and `RlpDecodeItemContract.v`
(`decodeItemC1BDomain`). `a0` = the 40-byte outcome struct, `a1` = input pointer, `a2` = input
length. The function writes the outcome `{payload ptr, payload len, isList, consumed, error}`
and saves `ra`, `s0` in a 16-byte frame.

The contract is stated over any image `img` (programme plan S38.5): `PreAt img` and `Post`;
`Contract img` is `Spec` over `img`. `Final.lean` states it at `zesuImage` (`Pre`, `f2_spec`).
-/

namespace ZesuExec.Fn.F2
open ZesuExec ZesuExec.Fn

def entry : Nat := addr% F2
/-- Longest path: long list with an 8-byte length (23 + 8 * 5 + 2 + 10). -/
def bound : Nat := 75

/-! ## The decoder as a pure function (`candidateDecodeItem`) -/

inductive Item
  | error
  | success (isList : Bool) (header payload : Nat)
  deriving DecidableEq, Repr

/-- `bigEndian`: `fold_left (fun acc b => 256 * acc + b) bytes 0`. -/
def bigEndian (bs : List Byte) : Nat := bs.foldl (fun acc b => 256 * acc + b.toNat) 0

/-- `checkedPayload`. -/
def checkedPayload (len header payload : Nat) (isList : Bool) : Item :=
  if (header + payload) % 2 ^ 64 ≤ len then .success isList header payload else .error

/-- `candidateDecodeItem`: the six return classes of the binary. -/
def decode : List Byte → Item
  | [] => .error
  | pre :: rest =>
    let f := pre.toNat
    let len := rest.length + 1
    if f ≤ 127 then .success false 0 1
    else if f = 128 then .success false 1 0
    else if f ≤ 183 then checkedPayload len 1 (f - 128) false
    else if f ≤ 191 then
      let w := f - 183
      if 1 + w ≤ len then checkedPayload len (1 + w) (bigEndian (rest.take w)) false else .error
    else if f ≤ 247 then checkedPayload len 1 (f - 192) true
    else
      let w := f - 247
      if 1 + w ≤ len then checkedPayload len (1 + w) (bigEndian (rest.take w)) true else .error

/-- Byte `j` of a successful outcome (`successResult40`): payload pointer, payload length,
`isList` byte, bytes 17..23 kept, consumed length, zero error halfword, bytes 34..39 kept. -/
def successByte (ptr payload consumed : Word) (isList : Bool) (before : List Byte) (j : Nat) :
    Byte :=
  if j < 8 then Sym.byteOf ptr j
  else if j < 16 then Sym.byteOf payload (j - 8)
  else if j = 16 then (if isList then 1 else 0)
  else if j < 24 then before.getD j 0
  else if j < 32 then Sym.byteOf consumed (j - 24)
  else if j < 34 then 0
  else before.getD j 0

/-- Byte `j` of an error outcome (`errorResult40`): all zero but byte 32, which is 4. -/
def errorByte (j : Nat) : Byte := if j = 32 then 4 else 0

/-- Byte `j` of the 40-byte outcome after a call with input `input` at `inPtr`, the struct
holding `before` on entry (`candidateResult40`). The empty string `0x80` reports pointer 1. -/
def resultByte (inPtr : Word) (input before : List Byte) (j : Nat) : Byte :=
  match decode input with
  | .error => errorByte j
  | .success isList h p =>
    let ptr : Word := if input.head? = some 128 then 1 else inPtr + BitVec.ofNat 64 h
    successByte ptr (BitVec.ofNat 64 p) (BitVec.ofNat 64 (h + p)) isList before j

def result40 (inPtr : Word) (input before : List Byte) : List Byte :=
  (List.range 40).map (resultByte inPtr input before)

/-! ## Contract -/

/-- `NeZero 32` for the `Fin 32` literals of `m.reg i`, under the name Lean gave this nested
proof while `Pre` was the first declaration here to need it (S31 to S38.4). `PreAt`, `Post` and
`Final.lean`'s `Pre` take it as a local instance, so `Post` and `Pre` elaborate to the terms
they had and their `zesu-status` hashes are unchanged (programme plan S38.5). -/
theorem Pre._proof_1 : NeZero (31 + 1) := Nat.instNeZeroSucc

attribute [local instance high] Pre._proof_1

/-- `decodeItemC1BDomain` plus the owned resources of `decodeItemEntryResources`, over the
image `img`. -/
def PreAt (img : Image) (m : Machine) : Prop :=
  let out := m.reg 10; let inp := m.reg 11; let len := (m.reg 12).toNat
  let fr := m.reg 2 - 16
  RodataLoaded img m ∧ StackOk m 16 ∧ RetAligned m ∧
  -- input: `inputPointer ↦ₘ∗ input`, in a readable interval
  Machine.readable inp.toNat len = true ∧ (∀ j < len, (m.mem (inp + BitVec.ofNat 64 j)).isSome) ∧
  -- outcome: `outputPointer ↦ₘ∗ before`, 40 bytes in RAM, 8-aligned (aligned stores)
  Machine.writable out.toNat 40 = true ∧ out.toNat % 8 = 0 ∧
  (∀ j < 40, (m.mem (out + BitVec.ofNat 64 j)).isSome) ∧
  -- `separateRanges`
  Disjoint (inp, len) (out, 40) ∧ Disjoint (inp, len) (fr, 16) ∧ Disjoint (out, 40) (fr, 16)

/-- `decodeItemExitResources` and `C1BResult`: the outcome struct holds `result40`. -/
def Post (m m' : Machine) : Prop :=
  Returns m m' ∧
  SameOutside (fun a => InRange (m.reg 10) 40 a ∨ InRange (m.reg 2 - 16) 16 a) m m' ∧
  ∀ input before, BytesAt m (m.reg 11) input → input.length = (m.reg 12).toNat →
    BytesAt m (m.reg 10) before → before.length = 40 →
    BytesAt m' (m.reg 10) (result40 (m.reg 11) input before)

/-- F2's contract over the image `img`. -/
def Contract (img : Image) : Prop := Spec img entry bound (PreAt img) Post

end ZesuExec.Fn.F2
