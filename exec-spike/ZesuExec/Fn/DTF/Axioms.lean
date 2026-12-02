import ZesuExec.Fn.DTF.Reach
import ZesuExec.Fn.DTF.Proof
import ZesuExec.Fn.DTF.Sail
import ZesuExec.Fn.DTF.Final
import ZesuExec.Compliance.DTFAgree
import ZesuExec.Compliance.DTF

/-! Axiom guards for the end theorems of `Fn/DTF` (plan Verification item 4). -/

/--
info: 'ZesuExec.Fn.DTF.DTF.reach_from' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.DTF.DTF.reach_from

/--
info: 'ZesuExec.Fn.DTF.DTF.reach' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.DTF.DTF.reach

/--
info: 'ZesuExec.Fn.DTF.dtf_contract_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.DTF.dtf_contract_of

/--
info: 'ZesuExec.Fn.DTF.dtf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.DTF.dtf_spec

/--
info: 'ZesuExec.Fn.DTF.dtf_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.DTF.dtf_sail

/--
info: 'ZesuExec.Fn.DTF.pre_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.DTF.pre_nonvacuous

/--
info: 'ZesuExec.Fn.DTF.post_snapshot' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.DTF.post_snapshot

/--
info: 'ZesuExec.Compliance.DTF.decode_rel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Compliance.DTF.decode_rel

/--
info: 'ZesuExec.Compliance.DTF.dtf_candidate_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Compliance.DTF.dtf_candidate_agrees

/--
info: 'ZesuExec.Compliance.DTF.dtf_compliance_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Compliance.DTF.dtf_compliance_of

/--
info: 'ZesuExec.Compliance.DTF.dtf_compliance_sail_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Compliance.DTF.dtf_compliance_sail_of

/--
info: 'ZesuExec.Compliance.DTF.dtf_compliance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Compliance.DTF.dtf_compliance

/--
info: 'ZesuExec.Compliance.DTF.dtf_compliance_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Compliance.DTF.dtf_compliance_sail
