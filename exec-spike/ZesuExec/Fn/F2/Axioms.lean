import ZesuExec.Fn.F2.Final
import ZesuExec.Fn.F2.Sail
import ZesuExec.Compliance.F2
import ZesuExec.Fn.F2.Snap

/-! Axiom guards for the end theorems of `Fn/F2` (plan Verification item 4). -/

/--
info: 'ZesuExec.Fn.F2.f2_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F2.f2_spec

/--
info: 'ZesuExec.Fn.F2.f2_spec_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F2.f2_spec_of

/--
info: 'ZesuExec.Fn.F2.f2_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F2.f2_sail

/--
info: 'ZesuExec.Compliance.F2.f2_compliance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Compliance.F2.f2_compliance

/--
info: 'ZesuExec.Compliance.F2.f2_compliance_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Compliance.F2.f2_compliance_sail

/--
info: 'ZesuExec.Fn.F2.F2.reach' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F2.F2.reach

/--
info: 'ZesuExec.Fn.F2.pre_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F2.pre_nonvacuous

/-- info: 'ZesuExec.Fn.F2.post_snapshot' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZesuExec.Fn.F2.post_snapshot
