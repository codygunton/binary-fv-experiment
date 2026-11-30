import ZesuExec.Fn.F3.Spec
import ZesuExec.Fn.F3.Snaps
import ZesuExec.Fn.WinSnap

/-!
# F3 `rlp_decode.nextUint64`: `Pre` and `Post` on Unicorn snapshots (contract rule (b))

`snapOk` on a window snapshot (`Fn/WinSnap.lean`; `tools/snap.py --fn F3`, rendered by
`tools/snap_post.py --kind win`): `Pre`'s numeric conditions (`StackOk 112` without presence,
`RetAligned`, result and slice writable and 8-aligned, the input readable, the four ranges apart);
`Returns`; every changed byte in the result, the slice or the 112 stack bytes; and the 16 bytes
of the result and of the slice after the return are `resultByte` and `sliceByte` of the input and
their bytes at entry.
-/

namespace ZesuExec.Fn.F3
open ZesuExec.Fn.Emu

def snapOk (s : ESnap) : Bool :=
  let res := s.r0 10; let sl := s.r0 11; let st := s.r0 2 - 112
  match s.word false sl, s.word false (sl + 8) with
  | some inp, some len =>
    stackB s 112 && retAlignedB s && Machine.writable res 16 && res % 8 == 0 &&
    Machine.writable sl 16 && sl % 8 == 0 && Machine.readable inp len &&
    apartB inp len res 16 && apartB inp len sl 16 && apartB inp len st 112 &&
    apartB res 16 sl 16 && apartB res 16 st 112 && apartB sl 16 st 112 &&
    returnsB s && keepsB s (fun a => inR res 16 a || inR sl 16 a || inR st 112 a) &&
    match s.read false inp len, s.read false res 16, s.read false sl 16 with
    | some input, some old, some slOld =>
      let i := toBytes input
      bytesAtB s res ((List.range 16).map fun j =>
        (resultByte i (BitVec.ofNat 8 (old.getD j 0)) j).toNat) &&
      bytesAtB s sl ((List.range 16).map fun j =>
        (sliceByte (BitVec.ofNat 64 inp) (BitVec.ofNat 64 len) i (BitVec.ofNat 8 (slOld.getD j 0))
          j).toNat)
    | _, _, _ => false
  | _, _ => false

/-- Contract rule (b): `Pre` and `Post` hold on the Unicorn snapshots `test/snapshots/F3`,
evaluated by `decide`. -/
theorem post_snapshot : snaps.all snapOk = true := by decide +kernel

end ZesuExec.Fn.F3
