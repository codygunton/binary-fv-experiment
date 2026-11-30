import ZesuExec.Fn.F6.Spec
import ZesuExec.Fn.F6.Snaps
import ZesuExec.Fn.WinSnap

/-!
# F6 `rlp_decode.decodeParentHeader`: `Pre` and `Post` on Unicorn snapshots (contract rule (b))

`snapOk` on a window snapshot (`Fn/WinSnap.lean`; `tools/snap.py --fn F6`, rendered by
`tools/snap_post.py --kind win`): `Pre`'s numeric conditions (`StackOk 512` without presence,
`RetAligned`, the input in the input buffer, the result writable and 8-aligned, result, frame and
scratch word apart) and `headerFits` of the input (`headerFitsB`); `Returns`; every changed byte
in the result, the frame or the scratch word; and the result after the return is `ErrorOK` when
`walk` of the input fails, else `ResultOK` of its values.
-/

namespace ZesuExec.Fn.F6
open ZesuExec.Fn.Emu

/-- `headerFits` as a test. -/
def headerFitsB : List Byte → Bool
  | [] => true
  | pre :: rest =>
    longWidth pre.toNat == 0 || rest.length < longWidth pre.toNat ||
      1 + longWidth pre.toNat + F2.bigEndian (rest.take (longWidth pre.toNat)) < 2 ^ 64

theorem headerFitsB_iff (l : List Byte) : headerFitsB l = true ↔ headerFits l := by
  cases l <;> simp [headerFitsB, headerFits, or_assoc]

/-- `WordIs` after the return. -/
def wordIsB (s : ESnap) (a v : Nat) : Bool := bytesAtB s a (natBytes 8 (v % 2 ^ 64))

/-- `OptIs` after the return. -/
def optIsB (s : ESnap) (res vo to : Nat) : Option Nat → Bool
  | some v => bytesAtB s (res + to) [1] && wordIsB s (res + vo) v
  | none => bytesAtB s (res + to) [0]

/-- `ResultOK` after the return. -/
def resultOkB (s : ESnap) (res : Nat) (vals : List Nat) : Bool :=
  wordIsB s res (vals.getD 0 0) && wordIsB s (res + 8) (vals.getD 1 0) &&
  wordIsB s (res + 16) (vals.getD 2 0) && optIsB s res 24 32 vals[3]? &&
  optIsB s res 40 48 vals[4]? && optIsB s res 56 64 vals[5]? && bytesAtB s (res + 72) [0, 0]

def snapOk (s : ESnap) : Bool :=
  let res := s.r0 10; let inp := s.r0 11; let len := s.r0 12; let fr := s.r0 2 - 512
  let ep := Layout.extraParams
  stackB s 512 && retAlignedB s && Layout.inputLo ≤ inp && inp + len ≤ Layout.inputHi &&
  Machine.writable res 80 && res % 8 == 0 &&
  apartB res 80 fr 512 && apartB ep 8 res 80 && apartB ep 8 fr 512 &&
  returnsB s && keepsB s (fun a => inR res 80 a || inR fr 512 a || inR ep 8 a) &&
  match s.read false inp len with
  | some input =>
    let i := toBytes input
    headerFitsB i &&
    match walk i with
    | none => bytesAtB s (res + 72) [3, 0]
    | some vals => resultOkB s res vals
  | none => false

/-- Contract rule (b): `Pre` and `Post` hold on the Unicorn snapshots `test/snapshots/F6`,
evaluated by `decide`. -/
theorem post_snapshot : snaps.all snapOk = true := by decide +kernel

end ZesuExec.Fn.F6
