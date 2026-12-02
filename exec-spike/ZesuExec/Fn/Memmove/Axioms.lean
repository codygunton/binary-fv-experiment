import ZesuExec.Fn.Memmove.Final
import ZesuExec.Fn.Memmove.Sail
import ZesuExec.Fn.Memmove.Snap

/-! Axiom guards for the end theorems of `Fn/Memmove` (plan Verification item 4). -/

/--
info: 'ZesuExec.Fn.Memmove.memmove_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Memmove.memmove_spec

/--
info: 'ZesuExec.Fn.Memmove.memmove_spec_of' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Memmove.memmove_spec_of

/--
info: 'ZesuExec.Fn.Memmove.memmove_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Memmove.memmove_sail

/--
info: 'ZesuExec.Fn.Memmove.pre_nonvacuous' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Memmove.pre_nonvacuous

/-- info: 'ZesuExec.Fn.Memmove.post_snapshot' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZesuExec.Fn.Memmove.post_snapshot
