import ZesuExec.Fn.Scratch.FreeProof
import ZesuExec.Fn.Scratch.RemapProof
import ZesuExec.Fn.Scratch.NonVacuous
import ZesuExec.Fn.Scratch.AllocProof
import ZesuExec.Fn.Scratch.AllocNonVacuous

/-! Axiom guards for the end theorems of `Fn/Scratch` (plan Verification item 4). -/

/--
info: 'ZesuExec.Fn.Scratch.FS.fs_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Scratch.FS.fs_sail

/--
info: 'ZesuExec.Fn.Scratch.RS.rs_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Scratch.RS.rs_sail

/--
info: 'ZesuExec.Fn.Scratch.FS.pre_nonvacuous' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Scratch.FS.pre_nonvacuous

/--
info: 'ZesuExec.Fn.Scratch.RS.pre_nonvacuous' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Scratch.RS.pre_nonvacuous

/--
info: 'ZesuExec.Fn.Scratch.FS.post_snapshot' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Scratch.FS.post_snapshot

/--
info: 'ZesuExec.Fn.Scratch.RS.post_snapshot' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Scratch.RS.post_snapshot

/--
info: 'ZesuExec.Fn.Scratch.SA.sa_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Scratch.SA.sa_spec

/--
info: 'ZesuExec.Fn.Scratch.SA.sa_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Scratch.SA.sa_sail

/--
info: 'ZesuExec.Fn.Scratch.SA.pre_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Scratch.SA.pre_nonvacuous

/--
info: 'ZesuExec.Fn.Scratch.SA.post_snapshot' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Scratch.SA.post_snapshot
