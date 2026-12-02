import ZesuExec.Fn.F5.Final
import ZesuExec.Fn.F5.Sail
import ZesuExec.Fn.F5.Snap

/-! Axiom guards for the end theorems of `Fn/F5` (plan Verification item 4). -/

/--
info: 'ZesuExec.Fn.F5.f5_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F5.f5_spec

/--
info: 'ZesuExec.Fn.F5.f5_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F5.f5_sail

/-- info: 'ZesuExec.Fn.F5.post_snapshot' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZesuExec.Fn.F5.post_snapshot

/--
info: 'ZesuExec.Fn.F5.f5_contract_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F5.f5_contract_of

/--
info: 'ZesuExec.Fn.F5.f5_spec_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.F5.f5_spec_of
