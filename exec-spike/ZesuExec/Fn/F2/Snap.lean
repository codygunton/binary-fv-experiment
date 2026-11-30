import ZesuExec.Fn.F2.Spec
import ZesuExec.Fn.F2.Snaps
import ZesuExec.Fn.WinSnap

/-!
# F2 `rlp.decodeItem`: `Pre` and `Post` on Unicorn snapshots (contract rule (b))

`snapOk` on a window snapshot (`Fn/WinSnap.lean`; `tools/snap.py --fn F2`, rendered by
`tools/snap_post.py --kind win`): `Pre`'s numeric conditions (`StackOk 16` without presence,
`RetAligned`, the input readable, the outcome writable and 8-aligned, the three ranges apart);
`Returns`; every changed byte in the outcome or the frame; and the outcome's 40 bytes after the
return are `result40` of the input and the outcome's bytes at entry.
-/

namespace ZesuExec.Fn.F2
open ZesuExec.Fn.Emu

def snapOk (s : ESnap) : Bool :=
  let out := s.r0 10; let inp := s.r0 11; let len := s.r0 12; let fr := s.r0 2 - 16
  stackB s 16 && retAlignedB s && Machine.readable inp len && Machine.writable out 40 &&
  out % 8 == 0 && apartB inp len out 40 && apartB inp len fr 16 && apartB out 40 fr 16 &&
  returnsB s && keepsB s (fun a => inR out 40 a || inR fr 16 a) &&
  match s.read false inp len, s.read false out 40 with
  | some input, some before =>
    bytesAtB s out (ofBytes (result40 (BitVec.ofNat 64 inp) (toBytes input) (toBytes before)))
  | _, _ => false

/-- Contract rule (b): `Pre` and `Post` hold on the Unicorn snapshots `test/snapshots/F2`,
evaluated by `decide`. -/
theorem post_snapshot : snaps.all snapOk = true := by decide +kernel

end ZesuExec.Fn.F2
