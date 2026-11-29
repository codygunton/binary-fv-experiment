import Lean

/-!
# Functions proved in the spike without a plan (programme plan S2 step 5)

`zesu-status` lists these with `"legacy": true`. A plan whose entry is in this table keeps the
table's end-theorem names instead of `<plan lowercase>_spec` (the spike functions converted to
plans, and the `mergeInPlace` copies, whose plans `R<n>` prove `m<n>_spec`). The names are
checked to exist in `ZesuExec.Test.Vc`.
-/

namespace ZesuExec.Vc
open Lean

structure LegacyFn where
  /-- spike id -/
  fn : String
  entry : Nat
  spec : Name
  sail : Name
  compliance : Option Name

def legacyFns : List LegacyFn := [
  ⟨"F0", 0x8004218c, `ZesuExec.Fn.F0.f0_spec, `ZesuExec.Fn.F0.f0_sail, none⟩,
  ⟨"F1", 0x800cb40c, `ZesuExec.Fn.F1.f1_spec, `ZesuExec.Fn.F1.f1_sail, none⟩,
  ⟨"F2", 0x800d6960, `ZesuExec.Fn.F2.f2_spec, `ZesuExec.Fn.F2.f2_sail,
    some `ZesuExec.Compliance.F2.f2_compliance⟩,
  ⟨"F3", 0x800d6274, `ZesuExec.Fn.F3.f3_spec, `ZesuExec.Fn.F3.f3_sail,
    some `ZesuExec.Compliance.F3.f3_compliance⟩,
  ⟨"F4", 0x800d677c, `ZesuExec.Fn.F4.f4_spec, `ZesuExec.Fn.F4.f4_sail, none⟩,
  ⟨"F5", 0x800d6554, `ZesuExec.Fn.F5.f5_spec, `ZesuExec.Fn.F5.f5_sail, none⟩,
  ⟨"F6", 0x800d5cb8, `ZesuExec.Fn.F6.f6_spec, `ZesuExec.Fn.F6.f6_sail,
    some `ZesuExec.Compliance.F6.f6_compliance⟩,
  ⟨"memmove", 0x800e06d0, `ZesuExec.Fn.Memmove.memmove_spec, `ZesuExec.Fn.Memmove.memmove_sail,
    none⟩,
  ⟨"memset", 0x800e06f0, `ZesuExec.Fn.Memset.memset_spec, `ZesuExec.Fn.Memset.memset_sail, none⟩,
  ⟨"zkvm_sha256", 0x800ea180, `ZesuExec.Fn.Sha256.sha256_spec, `ZesuExec.Fn.Sha256.sha256_sail,
    none⟩,
  ⟨"sparseRoot", 0x80042c0c, `ZesuExec.Fn.SszRoot.Sparse.sparseRoot_spec,
    `ZesuExec.Fn.SszRoot.Sparse.sparseRoot_sail, none⟩,
  ⟨"progressiveRootAt", 0x80042b2c, `ZesuExec.Fn.SszRoot.Prog.progressiveRootAt_spec,
    `ZesuExec.Fn.SszRoot.Prog.progressiveRootAt_sail, none⟩,
  ⟨"sort.block.mergeInPlace__anon_7964", 0x8004f388, `ZesuExec.Fn.MergeInPlace.C7964.m7964_spec,
    `ZesuExec.Fn.MergeInPlace.C7964.m7964_sail, none⟩,
  ⟨"sort.block.mergeInPlace__anon_10916", 0x8008a26c,
    `ZesuExec.Fn.MergeInPlace.C10916.m10916_spec, `ZesuExec.Fn.MergeInPlace.C10916.m10916_sail,
    none⟩,
  ⟨"sort.block.mergeInPlace__anon_11564", 0x80098ddc,
    `ZesuExec.Fn.MergeInPlace.C11564.m11564_spec, `ZesuExec.Fn.MergeInPlace.C11564.m11564_sail,
    none⟩,
  ⟨"sort.block.mergeInPlace__anon_9098", 0x8007416c,
    `ZesuExec.Fn.MergeInPlace.C9098.m9098_spec, `ZesuExec.Fn.MergeInPlace.C9098.m9098_sail,
    none⟩,
  ⟨"_start", 0x800f5b30, `ZesuExec.Fn.Entry.start_spec, `ZesuExec.Fn.Entry.start_sail, none⟩]

end ZesuExec.Vc
