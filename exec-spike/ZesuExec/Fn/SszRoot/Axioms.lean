import ZesuExec.Fn.SszRoot.Final
import ZesuExec.Fn.SszRoot.Snap

/-! Axiom guards for the end theorems of `Fn/SszRoot` (plan Verification item 4). -/

/--
info: 'ZesuExec.Fn.SszRoot.Sparse.sparse_spec_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.SszRoot.Sparse.sparse_spec_of

/--
info: 'ZesuExec.Fn.SszRoot.Prog.prog_spec_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.SszRoot.Prog.prog_spec_of

/--
info: 'ZesuExec.Fn.SszRoot.Sparse.sparseRoot_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.SszRoot.Sparse.sparseRoot_spec

/--
info: 'ZesuExec.Fn.SszRoot.Sparse.sparseRoot_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.SszRoot.Sparse.sparseRoot_sail

/--
info: 'ZesuExec.Fn.SszRoot.Sparse.pre_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.SszRoot.Sparse.pre_nonvacuous

/--
info: 'ZesuExec.Fn.SszRoot.Prog.prog_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.SszRoot.Prog.prog_spec

/--
info: 'ZesuExec.Fn.SszRoot.Prog.progressiveRootAt_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.SszRoot.Prog.progressiveRootAt_spec

/--
info: 'ZesuExec.Fn.SszRoot.Prog.progressiveRootAt_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.SszRoot.Prog.progressiveRootAt_sail

/--
info: 'ZesuExec.Fn.SszRoot.Prog.pre_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.SszRoot.Prog.pre_nonvacuous

/-- info: 'ZesuExec.Fn.SszRoot.Sparse.post_snapshot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZesuExec.Fn.SszRoot.Sparse.post_snapshot

/-- info: 'ZesuExec.Fn.SszRoot.Prog.post_snapshot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZesuExec.Fn.SszRoot.Prog.post_snapshot
