import ZesuExec.Fn.Scratch.FS.Final

/-! Axiom guards for the end theorems of `Fn/Scratch/FS` (plan Verification item 4). -/

/--
info: 'ZesuExec.Fn.Scratch.FS.fs_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Scratch.FS.fs_spec

/--
info: 'ZesuExec.Fn.Scratch.FS.fs_spec_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Scratch.FS.fs_spec_of

/--
info: 'ZesuExec.Fn.Scratch.FS.fs_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.Scratch.FS.fs_sail
