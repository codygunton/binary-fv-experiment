import ZesuExec.Fn.MergeInPlace.Spec
import ZesuExec.Fn.MergeInPlace.Model
import ZesuExec.Fn.MergeInPlace.Snap
import ZesuExec.Fn.MergeInPlace.C10916.Snaps

/-!
# `sort.block.mergeInPlace__anon_10916`: `Post` on the Unicorn snapshots (contract rule (b))

The snapshots `test/snapshots/M10916` (`tools/snap.py --fn M10916`, inputs
`tools/snap_inputs/merge_u256.json`: `u256` elements that differ only in limb 3, 2, 1 or 0, runs
whose byte order is unlike their numeric order, equal elements across the runs, an empty run
either way, elements before `A` and after `B`), rendered by `tools/snap_post.py --kind merge`
into `Snaps.lean`.
-/

namespace ZesuExec.Fn.MergeInPlace.C10916

/-- The key of a `u256` element on a snapshot: its bytes most significant first (`u256Key`). -/
def snapU256Key (_ : Snap) (x : List Byte) : Option (List Byte) := some x.reverse

/-- Contract rule (b): `Post` (the return, the write set in the 0x110-byte frame and the range, and
`MergeOf` by `lexLt` on the elements' bytes most significant first, i.e. by the `u256` order)
holds on every Unicorn snapshot of the copy. -/
theorem post_snapshot : snaps.all (SnapOk 0x110 snapU256Key) = true := by decide +kernel

end ZesuExec.Fn.MergeInPlace.C10916
