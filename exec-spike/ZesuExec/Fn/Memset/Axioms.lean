import ZesuExec.Fn.Memset.Final
import ZesuExec.Fn.Memset.Sail
import ZesuExec.Fn.Memset.Snap

/-! Axiom guards for the end theorems of `Fn/Memset` (plan Verification item 4). -/

/--
info: 'ZesuExec.Fn.Memset.memset_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Memset.memset_spec

/--
info: 'ZesuExec.Fn.Memset.memset_spec_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Memset.memset_spec_of

/--
info: 'ZesuExec.Fn.Memset.memset_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Memset.memset_sail

/--
info: 'ZesuExec.Fn.Memset.pre_nonvacuous' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Memset.pre_nonvacuous

/-- info: 'ZesuExec.Fn.Memset.post_snapshot' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZesuExec.Fn.Memset.post_snapshot
