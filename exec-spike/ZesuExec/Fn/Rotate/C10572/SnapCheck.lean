import ZesuExec.Fn.Rotate.C10572.Spec
import ZesuExec.Fn.Rotate.C10572.Snaps

/-!
# `mem.rotate__anon_10572`: `Post` on the Unicorn snapshots (contract rule (b))

`SnapOk cfg` (`Fn/Rotate/Snap.lean`) on each snapshot of `test/snapshots/R10572` (lengths 0–8,
every amount class): one `decide +kernel` per snapshot, `post_snapshot` their conjunction.
-/

namespace ZesuExec.Fn.Rotate.C10572
open ZesuExec.Fn.Rotate

/-- Snapshot `n0_a0`. -/
theorem snap0_ok : SnapOk cfg snap0 = true := by decide +kernel

/-- Snapshot `n1_a1`. -/
theorem snap1_ok : SnapOk cfg snap1 = true := by decide +kernel

/-- Snapshot `n2_a1`. -/
theorem snap2_ok : SnapOk cfg snap2 = true := by decide +kernel

/-- Snapshot `n3_a0`. -/
theorem snap3_ok : SnapOk cfg snap3 = true := by decide +kernel

/-- Snapshot `n4_a4`. -/
theorem snap4_ok : SnapOk cfg snap4 = true := by decide +kernel

/-- Snapshot `n5_a2`. -/
theorem snap5_ok : SnapOk cfg snap5 = true := by decide +kernel

/-- Snapshot `n6_a1`. -/
theorem snap6_ok : SnapOk cfg snap6 = true := by decide +kernel

/-- Snapshot `n7_a3`. -/
theorem snap7_ok : SnapOk cfg snap7 = true := by decide +kernel

/-- Snapshot `n8_a5`. -/
theorem snap8_ok : SnapOk cfg snap8 = true := by decide +kernel

/-- Contract rule (b): `Post` holds on the Unicorn snapshots `test/snapshots/R10572` (lengths 0–8,
every amount class), evaluated by `decide`. -/
theorem post_snapshot : snaps.all (SnapOk cfg) = true := by
  simp only [snaps, List.all_cons, List.all_nil, snap0_ok, snap1_ok, snap2_ok, snap3_ok, snap4_ok, snap5_ok, snap6_ok, snap7_ok, snap8_ok, Bool.and_true]

end ZesuExec.Fn.Rotate.C10572
