import ZesuExec.Fn.Alloc.Final
import ZesuExec.Fn.Alloc.Inv
import ZesuExec.Fn.Alloc.FreeF.Axioms
import ZesuExec.Fn.Alloc.NonVacuous

/-! Axiom guards for the end theorems of `Fn/Alloc` (plan Verification item 4). -/

/--
info: 'ZesuExec.Fn.Alloc.AllocF.allocf_spec_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Alloc.AllocF.allocf_spec_of

/--
info: 'ZesuExec.Fn.Alloc.AllocF.allocf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Alloc.AllocF.allocf_spec

/--
info: 'ZesuExec.Fn.Alloc.AllocF.allocf_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Alloc.AllocF.allocf_sail

/--
info: 'ZesuExec.Fn.Alloc.init_heap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Alloc.init_heap

/--
info: 'ZesuExec.Fn.Alloc.FreeF.freef_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Alloc.FreeF.freef_sail

/--
info: 'ZesuExec.Fn.Alloc.alloc_free_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Alloc.alloc_free_alloc

/--
info: 'ZesuExec.Fn.Alloc.AllocF.pre_nonvacuous' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Alloc.AllocF.pre_nonvacuous

/--
info: 'ZesuExec.Fn.Alloc.FreeF.pre_nonvacuous' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Alloc.FreeF.pre_nonvacuous

/--
info: 'ZesuExec.Fn.Alloc.AllocF.post_snapshot' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Alloc.AllocF.post_snapshot

/--
info: 'ZesuExec.Fn.Alloc.FreeF.post_snapshot' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Alloc.FreeF.post_snapshot
