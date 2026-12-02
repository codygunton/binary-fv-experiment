import ZesuExec.Fn.Alloc.Final

/-!
# The allocator contract's proved instance, for unconverted importers

`Alloc.contract` and its start-up lemmas are in `Fn/Alloc/Final.lean` since programme plan S38.5
(a converted caller imports that `Final.lean`). This module remains only for the unconverted
modules that import it (`Fn/F4/Spec`, `Fn/TX/Spec`, `Fn/Scratch/AllocSpec`, `ZesuExec.lean`);
delete it once they import `Fn/Alloc/Final.lean`.
-/
