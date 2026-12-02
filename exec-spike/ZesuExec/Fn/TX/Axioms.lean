import ZesuExec.Fn.TX.Final
import ZesuExec.Fn.TX.Sail
import ZesuExec.Compliance.TX
import ZesuExec.Fn.TX.Snap

/-! Axiom guards for the end theorems of `Fn/TX` (plan Verification item 4). -/

/--
info: 'ZesuExec.Fn.TX.TX.reach' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.TX.TX.reach

/--
info: 'ZesuExec.Fn.TX.tx_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.TX.tx_spec

/--
info: 'ZesuExec.Fn.TX.tx_contract_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.TX.tx_contract_of

/--
info: 'ZesuExec.Fn.TX.tx_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.TX.tx_sail

/--
info: 'ZesuExec.Compliance.TX.tx_candidate_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Compliance.TX.tx_candidate_agrees

/--
info: 'ZesuExec.Compliance.TX.tx_compliance_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Compliance.TX.tx_compliance_of

/--
info: 'ZesuExec.Compliance.TX.tx_compliance_sail_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Compliance.TX.tx_compliance_sail_of

/--
info: 'ZesuExec.Compliance.TX.tx_compliance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Compliance.TX.tx_compliance

/--
info: 'ZesuExec.Compliance.TX.tx_compliance_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Compliance.TX.tx_compliance_sail

/-- info: 'ZesuExec.Fn.TX.post_snapshot' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZesuExec.Fn.TX.post_snapshot
