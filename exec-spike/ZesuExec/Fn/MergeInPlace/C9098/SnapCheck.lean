import ZesuExec.Fn.MergeInPlace.C9098.Snap
import ZesuExec.Fn.MergeInPlace.C9098.Snaps

/-!
# `sort.block.mergeInPlace__anon_9098`: `Post` on the Unicorn snapshots (contract rule (b))

The snapshots `test/snapshots/M9098` (`tools/snap.py --fn M9098`, inputs
`tools/snap_inputs/merge_ae.json`: runs of lengths 0–4 each, equal addresses across and within
the runs, an empty run either way, elements before `A` and after `B`, addresses differing only in
their last byte), rendered by `tools/snap_post.py --kind merge --elem 24` into `Snaps.lean`.
-/

namespace ZesuExec.Fn.MergeInPlace.C9098

/-- Contract rule (b): `Post` (the return, the write set in the output range and the 448 stack
bytes of the copy and its comparator, and `MergeOf` by `lexLt` on the address fields) holds on
every Unicorn snapshot of the copy. -/
theorem post_snapshot : snaps.all SnapOk = true := by decide +kernel

end ZesuExec.Fn.MergeInPlace.C9098
