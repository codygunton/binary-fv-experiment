import ZesuExec.Fn.F0.Final
import ZesuExec.Fn.F0.Sail
import ZesuExec.Fn.F0.Snap

/-! Axiom guards for the end theorems of `Fn/F0` (plan Verification item 4). -/

/--
info: 'ZesuExec.Fn.F0.f0_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F0.f0_spec

/--
info: 'ZesuExec.Fn.F0.f0_spec_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F0.f0_spec_of

/--
info: 'ZesuExec.Fn.F0.f0_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F0.f0_sail

/--
info: 'ZesuExec.Fn.F0.pre_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F0.pre_nonvacuous

/-- info: 'ZesuExec.Fn.F0.post_snapshot' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZesuExec.Fn.F0.post_snapshot
