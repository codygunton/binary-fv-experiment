import ZesuExec.Fn.F6.Addr
import ZesuExec.Fn.F3.Spec
import ZesuExec.Fn.Base
import ZesuExec.Platform

/-!
# F6 `rlp_decode.decodeParentHeader` (`F6+0x0`, 367 instructions, 3 loops, 21 calls)

Transcribes zesislar's `ParentHeaderContract.v` (`parentHeaderArgsWellFormed`, the entry and exit
resources, `parentHeaderAllows`), `ParentHeaderRootFacts.v` (`parentHeaderResult80`,
`parentHeaderError80`) and the candidate `Candidates/ParentHeaderCandidate.v`
(`parentHeaderFieldWalk`, `parentHeaderWalk`, `candidateParentHeader`,
`parentHeaderCandidateResult`) with the schedule of `Candidates/ParentHeaderDomain.v`.
`a0` = the 80-byte result (`error!ParentHeader`), `a1`/`a2` = the input slice. The function
decodes the outer list (`rlp.decodeItem`, F2), walks its 19 fields (skips by decodeItem, the
three required integers inline, the optional integers by `rlp_decode.nextUint64`, F3), and either
returns directly or tail-calls `memcpy` to copy the constant error union at `__anon_18759+0x0`. It
uses a 400-byte frame; the callees use 112 bytes below it.

The contract is stated over any image `img` (programme plan S38.5): `PreAt img` and `Post`;
`Contract img` is `Spec` over `img`. `Final.lean` states it at `zesuImage` (`Pre`, `f6_spec`).
-/

namespace ZesuExec.Fn.F6
open ZesuExec

def entry : Nat := addr% F6
/-- The budget of `f6_spec`. -/
def bound : Nat := 2178

/-! ## The function as a pure function of the input bytes -/

/-- `ParentHeaderFieldKind`. -/
inductive Kind | reqSkip | reqInt | optSkip | optInt
  deriving DecidableEq, Repr

def Kind.isInt : Kind → Bool
  | .reqInt | .optInt => true
  | _ => false

def Kind.required : Kind → Bool
  | .reqSkip | .reqInt => true
  | _ => false

/-- `parentHeaderFieldSchedule` (the call PCs dropped). -/
def schedule : List Kind :=
  [.reqSkip, .reqSkip, .reqSkip, .reqSkip, .reqSkip, .reqSkip, .reqSkip, .reqSkip, .reqSkip,
   .reqInt, .reqInt, .reqInt, .optSkip, .optSkip, .optSkip, .optInt, .optSkip, .optInt, .optInt]

/-- `parentHeaderFieldWalk`'s final outcome: `none` for `walkMissingField` / `walkRejectField`,
`some values` for `walkAccept values` (the trace is dropped). -/
def fieldWalk : List Kind → List Byte → List Nat → Option (List Nat)
  | [], _, vals => some vals
  | k :: later, rem, vals =>
    match rem with
    | [] => if k.required then none else some vals
    | _ :: _ =>
      match F2.decode rem with
      | .error => none
      | .success b h p =>
        let rest := rem.drop ((h + p) % 2 ^ 64)
        if k.isInt then
          if b || 8 < p then none
          else fieldWalk later rest (vals ++ [F2.bigEndian ((rem.drop h).take p)])
        else fieldWalk later rest vals

/-- `parentHeaderWalkEnd`: the outer item is a list with a non-empty payload inside the input. -/
def walk (input : List Byte) : Option (List Nat) :=
  match F2.decode input with
  | .success true h p =>
    if 0 < p ∧ h + p ≤ input.length then fieldWalk schedule ((input.drop h).take p) [] else none
  | _ => none

/-- `longLengthWidth`. -/
def longWidth (pre : Nat) : Nat :=
  if 184 ≤ pre ∧ pre ≤ 191 then pre - 183 else if 248 ≤ pre ∧ pre ≤ 255 then pre - 247 else 0

/-- `headerFits` (`RlpDecodeItem.v`): a long header's length does not wrap `2^64`. -/
def headerFits : List Byte → Prop
  | [] => True
  | pre :: rest =>
    longWidth pre.toNat = 0 ∨ rest.length < longWidth pre.toNat ∨
      1 + longWidth pre.toNat + F2.bigEndian (rest.take (longWidth pre.toNat)) < 2 ^ 64

/-! ## Result bytes -/

/-- The 8 bytes at `a` hold `v` (`word64At`). -/
def WordIs (m : Machine) (a : Word) (v : Nat) : Prop :=
  ∀ t < 8, m.mem (a + BitVec.ofNat 64 t) = some (Sym.byteOf (BitVec.ofNat 64 v) t)

/-- `optionalWordAt`: the tag byte, and the value word when present. -/
def OptIs (m : Machine) (res : Word) (vo to : Nat) (v : Option Nat) : Prop :=
  m.mem (res + BitVec.ofNat 64 to) = some (if v.isSome then 1 else 0) ∧
    ∀ n, v = some n → WordIs m (res + BitVec.ofNat 64 vo) n

/-- `parentHeaderResult80` with `candidateHeaderOfValues vals`: three words, three optional
words, the zero error halfword at 72. -/
def ResultOK (m : Machine) (res : Word) (vals : List Nat) : Prop :=
  WordIs m res (vals.getD 0 0) ∧ WordIs m (res + 8) (vals.getD 1 0) ∧
  WordIs m (res + 16) (vals.getD 2 0) ∧ OptIs m res 24 32 vals[3]? ∧ OptIs m res 40 48 vals[4]? ∧
  OptIs m res 56 64 vals[5]? ∧ m.mem (res + 72) = some 0 ∧ m.mem (res + 73) = some 0

/-- `parentHeaderError80`: error tag 3 at byte 72. -/
def ErrorOK (m : Machine) (res : Word) : Prop :=
  m.mem (res + 72) = some 3 ∧ m.mem (res + 73) = some 0

/-! ## Contract -/

/-- `NeZero 32` for the `Fin 32` literals of `m.reg i`, under the name Lean gave this nested
proof while `Pre` was the first declaration here to need it (S31 to S38.4). `PreAt`, `Post` and
`Final.lean`'s `Pre` take it as a local instance, so `Post` and `Pre` elaborate to the terms
they had and their `zesu-status` hashes are unchanged (programme plan S38.5). -/
theorem Pre._proof_1 : NeZero (31 + 1) := Nat.instNeZeroSucc

attribute [local instance high] Pre._proof_1

/-- `parentHeaderArgsWellFormed` and the owned resources of `parentHeaderEntryResources`, over
the image `img`. -/
def PreAt (img : Image) (m : Machine) : Prop :=
  let res := m.reg 10; let inp := m.reg 11; let len := (m.reg 12).toNat; let sp := m.reg 2
  RodataLoaded img m ∧ StackOk m 512 ∧ RetAligned m ∧
  -- input: in the ZisK input buffer, `inputPointer ↦ₘ∗ input`
  Layout.inputLo ≤ inp.toNat ∧ inp.toNat + len ≤ Layout.inputHi ∧
  (∀ j < len, (m.mem (inp + BitVec.ofNat 64 j)).isSome) ∧
  -- result: 80 bytes in RAM, 8-aligned
  Machine.writable res.toNat 80 = true ∧ res.toNat % 8 = 0 ∧
  (∀ j < 80, (m.mem (res + BitVec.ofNat 64 j)).isSome) ∧
  -- the memcpy scratch word
  (∀ j < 8, (m.mem (BitVec.ofNat 64 Layout.extraParams + BitVec.ofNat 64 j)).isSome) ∧
  -- `separateRanges`: result, frame and callee area, scratch
  Disjoint (res, 80) (sp - 512, 512) ∧ Disjoint (BitVec.ofNat 64 Layout.extraParams, 8) (res, 80) ∧
  Disjoint (BitVec.ofNat 64 Layout.extraParams, 8) (sp - 512, 512) ∧
  -- `headerFits` of the outer header
  ∀ input, BytesAt m inp input → input.length = len → headerFits input

/-- `parentHeaderExitResources` with `parentHeaderAllows`: the result is the candidate's. -/
def Post (m m' : Machine) : Prop :=
  let res := m.reg 10; let inp := m.reg 11; let len := (m.reg 12).toNat
  Returns m m' ∧
  SameOutside (fun a => InRange res 80 a ∨ InRange (m.reg 2 - 512) 512 a ∨
    InRange (BitVec.ofNat 64 Layout.extraParams) 8 a) m m' ∧
  ∀ input, BytesAt m inp input → input.length = len →
    match walk input with
    | none => ErrorOK m' res
    | some vals => ResultOK m' res vals

/-- F6's contract over the image `img`. -/
def Contract (img : Image) : Prop := Spec img entry bound (PreAt img) Post

end ZesuExec.Fn.F6
