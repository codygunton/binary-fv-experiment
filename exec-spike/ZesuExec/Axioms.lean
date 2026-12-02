import ZesuExec.Sym.Sound
import ZesuExec.Sail.Step
import ZesuExec.Sail.Forms.Compressed
import ZesuExec.Sail.Run
import ZesuExec.Vc.Sound
import ZesuExec.Sym.Join
import ZesuExec.Sym.Summary
import ZesuExec.Vc.SoundW
import ZesuExec.Vc.SoundRec
import ZesuExec.Fn.Preserve
import ZesuExec.Fn.Abort.Axioms
import ZesuExec.Fn.F0.Axioms
import ZesuExec.Fn.F1.Axioms
import ZesuExec.Fn.F2.Axioms
import ZesuExec.Fn.F3.Axioms
import ZesuExec.Fn.F4.Axioms
import ZesuExec.Fn.F5.Axioms
import ZesuExec.Fn.F6.Axioms
import ZesuExec.Fn.TX.Axioms
import ZesuExec.Fn.DTF.Axioms
import ZesuExec.Fn.Alloc.Axioms
import ZesuExec.Fn.Scratch.Axioms
import ZesuExec.Fn.Rotate.C8330.Axioms
import ZesuExec.Fn.Rotate.C10572.Axioms
import ZesuExec.Fn.Rotate.C12629.Axioms
import ZesuExec.Fn.MergeInPlace.C7964.Axioms
import ZesuExec.Fn.MergeInPlace.C11564.Axioms
import ZesuExec.Fn.MergeInPlace.C10916.Axioms
import ZesuExec.Fn.Memmove.Axioms
import ZesuExec.Fn.Memset.Axioms
import ZesuExec.Fn.SszRoot.Axioms
import ZesuExec.Fn.Sha256.Axioms
import ZesuExec.Fn.BaLessThan.Axioms
import ZesuExec.Fn.Entry.Axioms
import ZesuExec.Fn.SortBlock.C10553.Axioms
import ZesuExec.Fn.AeLessThan.Axioms
import ZesuExec.Fn.MemSwap.C9080.Axioms
import ZesuExec.Fn.MergeInPlace.C9098.Axioms
import ZesuExec.Fn.SortBlock.C9057.Axioms
import ZesuExec.Fn.GuestMain.Axioms

/-! Axiom guards for the framework's soundness theorems (plan Verification item 4). The end
theorems of each function are guarded in its `Fn/<F>/Axioms.lean`, imported here so that every
guard is built and importers of this file (`Test/Vc`) see every end theorem. -/

/--
info: 'ZesuExec.Sym.run_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Sym.run_sound

/--
info: 'ZesuExec.Sym.run_sound_of_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Sym.run_sound_of_sub

/--
info: 'ZesuExec.Sym.runWith_sound_of_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Sym.runWith_sound_of_sub

/--
info: 'ZesuExec.Vc.vc_sound_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Vc.vc_sound_of

/--
info: 'ZesuExec.Vc.vc_soundW_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Vc.vc_soundW_of

/--
info: 'ZesuExec.Image.Sub.of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Image.Sub.of_check

/--
info: 'ZesuExec.Spec.of_sub' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Spec.of_sub

/--
info: 'ZesuExec.Image.RoRange.of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Image.RoRange.of_check

/--
info: 'ZesuExec.SailLink.sail_step_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.SailLink.sail_step_sim

/--
info: 'ZesuExec.SailLink.decC_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.SailLink.decC_sound

/--
info: 'ZesuExec.SailLink.sail_stepC_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.SailLink.sail_stepC_sim

/--
info: 'ZesuExec.SailLink.sail_reaches' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.SailLink.sail_reaches

/--
info: 'ZesuExec.Vc.vc_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Vc.vc_sound

/--
info: 'ZesuExec.Sym.Match.generalise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Sym.Match.generalise

/--
info: 'ZesuExec.Sym.Match.generalise_to' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Sym.Match.generalise_to

/--
info: 'ZesuExec.Sym.runWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Sym.runWith_sound

/--
info: 'ZesuExec.Vc.vc_soundW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Vc.vc_soundW

/--
info: 'ZesuExec.Vc.vc_sound_rec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Vc.vc_sound_rec

/--
info: 'ZesuExec.Fn.svc_framed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.Fn.svc_framed

/--
info: 'ZesuExec.SailLink.sailSvc_rel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZesuExec.SailLink.sailSvc_rel
