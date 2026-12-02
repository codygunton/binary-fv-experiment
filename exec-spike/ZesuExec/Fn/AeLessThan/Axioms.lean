import ZesuExec.Fn.AeLessThan.Final

/-! Axiom guards for the end theorems of `Fn/AeLessThan` (plan Verification item 4). -/

/--
info: 'ZesuExec.Fn.AeLessThan.ae_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.AeLessThan.ae_spec

/--
info: 'ZesuExec.Fn.AeLessThan.ae_spec_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.AeLessThan.ae_spec_of

/--
info: 'ZesuExec.Fn.AeLessThan.ae_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.AeLessThan.ae_sail

/--
info: 'ZesuExec.Fn.AeLessThan.pre_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.AeLessThan.pre_nonvacuous

/--
info: 'ZesuExec.Fn.AeLessThan.post_snapshot' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.AeLessThan.post_snapshot
