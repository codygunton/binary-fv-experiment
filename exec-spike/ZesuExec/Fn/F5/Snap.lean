import ZesuExec.Fn.F5.Spec
import ZesuExec.Fn.F5.Snaps
import ZesuExec.Fn.F4.Snap

/-!
# F5 `toOwnedSlice` (40-byte entries): `Pre` and `Post` on Unicorn snapshots (contract rule (b))

`ToOwned.snapOk` (`Fn/F4/Snap.lean`) with `entriesElementBytes = 40` and
`entriesEmptyPointer = 8`.
-/

namespace ZesuExec.Fn.F5

/-- Contract rule (b): `Pre` and `Post` hold on the Unicorn snapshots `test/snapshots/F5`,
evaluated by `decide`. -/
theorem post_snapshot : snaps.all (ToOwned.snapOk elemBytes emptyPtr.toNat) = true := by
  decide +kernel

end ZesuExec.Fn.F5
