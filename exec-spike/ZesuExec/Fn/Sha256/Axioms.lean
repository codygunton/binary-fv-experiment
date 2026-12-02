import ZesuExec.Fn.Sha256.Final
import ZesuExec.Fn.Sha256.Sail
import ZesuExec.Fn.Sha256.Snap

/-! Axiom guards for the end theorems of `Fn/Sha256` (plan Verification item 4). -/

/--
info: 'ZesuExec.Fn.Sha256.sha256_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Sha256.sha256_spec

/--
info: 'ZesuExec.Fn.Sha256.sha256_spec_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Sha256.sha256_spec_of

/--
info: 'ZesuExec.Fn.Sha256.sha256_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Sha256.sha256_sail

/--
info: 'ZesuExec.Fn.Sha256.pre_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Sha256.pre_nonvacuous

/-- info: 'ZesuExec.Fn.Sha256.post_snapshot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZesuExec.Fn.Sha256.post_snapshot
