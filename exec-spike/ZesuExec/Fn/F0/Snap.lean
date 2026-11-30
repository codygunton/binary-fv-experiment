import ZesuExec.Fn.F0.Spec
import ZesuExec.Fn.F0.Snaps
import ZesuExec.Fn.WinSnap

/-!
# F0 `alt_fl_alloc.remap`: `Pre` and `Post` on Unicorn snapshots (contract rule (b))

`snapOk` on a window snapshot (`Fn/WinSnap.lean`; `tools/snap.py --fn F0`, rendered by
`tools/snap_post.py --kind win`): `Pre`'s `StackOk 16` (without presence) and `RetAligned`;
`Returns`, `a0 = 0`, and every changed byte in the 16-byte frame below `sp`.
-/

namespace ZesuExec.Fn.F0
open ZesuExec.Fn.Emu

def snapOk (s : ESnap) : Bool :=
  stackB s 16 && retAlignedB s &&
  returnsB s && s.r1 10 == 0 && keepsB s (inR (s.r0 2 - 16) 16)

/-- Contract rule (b): `Pre` and `Post` hold on the Unicorn snapshots `test/snapshots/F0`,
evaluated by `decide`. -/
theorem post_snapshot : snaps.all snapOk = true := by decide +kernel

end ZesuExec.Fn.F0
