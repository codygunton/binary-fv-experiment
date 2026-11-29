import ZesuExec.Fn.SortBlock.Snap
import ZesuExec.Fn.SortBlock.C9057.Runs
import ZesuExec.Fn.SortBlock.C9057.Snaps

/-!
# `sort.block.block__anon_9057`: `Post` on the Unicorn snapshots (contract rule (b))

The snapshots `test/snapshots/B9057` (`tools/snap.py --fn B9057`, inputs
`tools/snap_inputs/block.json` as for `__anon_10553`, 24-byte `SortEntry` elements with the
`addr` key at offset 4: lengths 0–8 (the short input's arms and the five networks), sorted,
reversed and last-byte-only keys, 20–60 (the 4-way and 2-way cache levels), 1100 and 2048 (the
internal-buffer levels), all with distinct keys), rendered by `tools/snap_post.py --kind block
--elem 24` into `Snaps.lean`. With distinct keys the `mergeInPlace` arm needs a block larger than
the 512-element cache (a level of more than 2^18 elements), so no snapshot reaches it. `SnapOk cfg`
is `Post cfg` (the return, the write set, `SortedPerm` by `AeLessThan.key`) and `Pre`'s
`KeysDistinct` (the flag is set) on each snapshot; one `decide +kernel` per snapshot,
`post_snapshot` their conjunction.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec.Fn.SortBlock

/-- Snapshot `lastbyte5` (len 5). -/
theorem snap0_ok : SnapOk cfg snap0 = true := by decide +kernel

/-- Snapshot `n0` (len 0). -/
theorem snap1_ok : SnapOk cfg snap1 = true := by decide +kernel

/-- Snapshot `n1` (len 1). -/
theorem snap2_ok : SnapOk cfg snap2 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- Snapshot `n1100` (len 1100). -/
theorem snap3_ok : SnapOk cfg snap3 = true := by decide +kernel

/-- Snapshot `n2` (len 2). -/
theorem snap4_ok : SnapOk cfg snap4 = true := by decide +kernel

/-- Snapshot `n20` (len 20). -/
theorem snap5_ok : SnapOk cfg snap5 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- Snapshot `n2048` (len 2048). -/
theorem snap6_ok : SnapOk cfg snap6 = true := by decide +kernel

/-- Snapshot `n3` (len 3). -/
theorem snap7_ok : SnapOk cfg snap7 = true := by decide +kernel

/-- Snapshot `n33` (len 33). -/
theorem snap8_ok : SnapOk cfg snap8 = true := by decide +kernel

/-- Snapshot `n4` (len 4). -/
theorem snap9_ok : SnapOk cfg snap9 = true := by decide +kernel

/-- Snapshot `n47` (len 47). -/
theorem snap10_ok : SnapOk cfg snap10 = true := by decide +kernel

/-- Snapshot `n5` (len 5). -/
theorem snap11_ok : SnapOk cfg snap11 = true := by decide +kernel

/-- Snapshot `n6` (len 6). -/
theorem snap12_ok : SnapOk cfg snap12 = true := by decide +kernel

/-- Snapshot `n60` (len 60). -/
theorem snap13_ok : SnapOk cfg snap13 = true := by decide +kernel

/-- Snapshot `n7` (len 7). -/
theorem snap14_ok : SnapOk cfg snap14 = true := by decide +kernel

/-- Snapshot `n8` (len 8). -/
theorem snap15_ok : SnapOk cfg snap15 = true := by decide +kernel

/-- Snapshot `rev40` (len 40). -/
theorem snap16_ok : SnapOk cfg snap16 = true := by decide +kernel

/-- Snapshot `rev8` (len 8). -/
theorem snap17_ok : SnapOk cfg snap17 = true := by decide +kernel

/-- Snapshot `sorted8` (len 8). -/
theorem snap18_ok : SnapOk cfg snap18 = true := by decide +kernel

/-- Contract rule (b): `Post` and the input's `KeysDistinct` hold on every Unicorn snapshot. -/
theorem post_snapshot : snaps.all (SnapOk cfg) = true := by
  simp only [snaps, List.all_cons, List.all_nil, snap0_ok, snap1_ok, snap2_ok, snap3_ok, snap4_ok, snap5_ok, snap6_ok, snap7_ok, snap8_ok, snap9_ok, snap10_ok, snap11_ok, snap12_ok, snap13_ok, snap14_ok, snap15_ok, snap16_ok, snap17_ok, snap18_ok, Bool.and_true]

end ZesuExec.Fn.SortBlock.C9057
