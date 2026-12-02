import ZesuExec.Fn.F1.Final
import ZesuExec.Fn.F1.Sail
import ZesuExec.Fn.F1.Vc
import ZesuExec.Fn.F1.Snap

/-! Axiom guards for the end theorems of `Fn/F1` (plan Verification item 4). -/

/--
info: 'ZesuExec.Fn.F1.f1_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F1.f1_spec

/--
info: 'ZesuExec.Fn.F1.f1_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F1.f1_sail

/--
info: 'ZesuExec.Fn.F1.F1.reach' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F1.F1.reach

/--
info: 'ZesuExec.Fn.F1.f1_spec_keep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F1.f1_spec_keep

/--
info: 'ZesuExec.Fn.F1.f1_spec_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F1.f1_spec_of

/-- info: 'ZesuExec.Fn.F1.post_snapshot' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZesuExec.Fn.F1.post_snapshot
