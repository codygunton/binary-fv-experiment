import ZesuExec.Fn.F4.Final
import ZesuExec.Fn.F4.Sail
import ZesuExec.Fn.F4.Snap

/-! Axiom guards for the end theorems of `Fn/F4` (plan Verification item 4). -/

/--
info: 'ZesuExec.Fn.F4.f4_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F4.f4_spec

/--
info: 'ZesuExec.Fn.F4.f4_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F4.f4_sail

/--
info: 'ZesuExec.Fn.F4.f4_spec_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F4.f4_spec_of

/--
info: 'ZesuExec.Fn.F4.f4_contract_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F4.f4_contract_of

/-- info: 'ZesuExec.Fn.F4.post_snapshot' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZesuExec.Fn.F4.post_snapshot
