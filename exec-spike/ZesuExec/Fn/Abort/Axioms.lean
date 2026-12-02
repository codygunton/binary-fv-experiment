import ZesuExec.Fn.Abort.Final
import ZesuExec.Fn.Abort.Snap

/-! Axiom guards for the end theorems of `Fn/Abort` (plan Verification item 4). -/

/--
info: 'ZesuExec.Fn.Abort.abort_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Abort.abort_spec

/--
info: 'ZesuExec.Fn.Abort.abort_spec_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Abort.abort_spec_of

/--
info: 'ZesuExec.Fn.Abort.abort_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Abort.abort_sail

/--
info: 'ZesuExec.Fn.Abort.pre_nonvacuous' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Abort.pre_nonvacuous

/--
info: 'ZesuExec.Fn.Abort.post_snapshot' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Abort.post_snapshot
