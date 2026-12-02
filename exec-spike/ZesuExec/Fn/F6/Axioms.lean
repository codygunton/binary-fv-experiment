import ZesuExec.Fn.F6.Final
import ZesuExec.Fn.F6.Sail
import ZesuExec.Compliance.F6
import ZesuExec.Fn.F6.Vc
import ZesuExec.Fn.F6.Spec
import ZesuExec.Fn.F6.Snap

/-! Axiom guards for the end theorems of `Fn/F6` (plan Verification item 4). -/

/--
info: 'ZesuExec.Fn.F6.f6_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F6.f6_spec

/--
info: 'ZesuExec.Fn.F6.f6_spec_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F6.f6_spec_of

/--
info: 'ZesuExec.Fn.F6.f6_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F6.f6_sail

/--
info: 'ZesuExec.Compliance.F6.f6_compliance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Compliance.F6.f6_compliance

/--
info: 'ZesuExec.Compliance.F6.f6_compliance_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Compliance.F6.f6_compliance_sail

/--
info: 'ZesuExec.Fn.F6.F6.reach' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F6.F6.reach

/--
info: 'ZesuExec.Fn.F6.pre_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F6.pre_nonvacuous

/-- info: 'ZesuExec.Fn.F6.post_snapshot' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZesuExec.Fn.F6.post_snapshot
