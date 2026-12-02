import ZesuExec.Fn.F3.Final
import ZesuExec.Fn.F3.Sail
import ZesuExec.Compliance.F3
import ZesuExec.Fn.F3.Spec
import ZesuExec.Fn.F3.Snap

/-! Axiom guards for the end theorems of `Fn/F3` (plan Verification item 4). -/

/--
info: 'ZesuExec.Fn.F3.f3_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F3.f3_spec

/--
info: 'ZesuExec.Fn.F3.f3_spec_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F3.f3_spec_of

/--
info: 'ZesuExec.Fn.F3.f3_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F3.f3_sail

/--
info: 'ZesuExec.Compliance.F3.f3_compliance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Compliance.F3.f3_compliance

/--
info: 'ZesuExec.Compliance.F3.f3_compliance_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Compliance.F3.f3_compliance_sail

/--
info: 'ZesuExec.Fn.F3.pre_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F3.pre_nonvacuous

/-- info: 'ZesuExec.Fn.F3.post_snapshot' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZesuExec.Fn.F3.post_snapshot
