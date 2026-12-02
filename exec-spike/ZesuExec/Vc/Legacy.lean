import Lean
import ZesuExec.Fn.F0.Addr
import ZesuExec.Fn.F1.Addr
import ZesuExec.Fn.F2.Addr
import ZesuExec.Fn.F3.Addr
import ZesuExec.Fn.F4.Addr
import ZesuExec.Fn.F5.Addr
import ZesuExec.Fn.F6.Addr
import ZesuExec.Fn.Memmove.Addr
import ZesuExec.Fn.Memset.Addr
import ZesuExec.Fn.Sha256.Addr
import ZesuExec.Fn.SszRoot.Addr
import ZesuExec.Fn.SszRoot.Prog.Addr
import ZesuExec.Fn.MergeInPlace.C7964.Addr
import ZesuExec.Fn.MergeInPlace.C10916.Addr
import ZesuExec.Fn.MergeInPlace.C11564.Addr
import ZesuExec.Fn.MergeInPlace.C9098.Addr
import ZesuExec.Fn.Entry.Addr
import ZesuExec.Fn.Abort.Addr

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
  ⟨"F0", addr% F0, `ZesuExec.Fn.F0.f0_spec, `ZesuExec.Fn.F0.f0_sail, none⟩,
  ⟨"F1", addr% F1, `ZesuExec.Fn.F1.f1_spec, `ZesuExec.Fn.F1.f1_sail, none⟩,
  ⟨"F2", addr% F2, `ZesuExec.Fn.F2.f2_spec, `ZesuExec.Fn.F2.f2_sail,
    some `ZesuExec.Compliance.F2.f2_compliance⟩,
  ⟨"F3", addr% F3, `ZesuExec.Fn.F3.f3_spec, `ZesuExec.Fn.F3.f3_sail,
    some `ZesuExec.Compliance.F3.f3_compliance⟩,
  ⟨"F4", addr% F4, `ZesuExec.Fn.F4.f4_spec, `ZesuExec.Fn.F4.f4_sail, none⟩,
  ⟨"F5", addr% F5, `ZesuExec.Fn.F5.f5_spec, `ZesuExec.Fn.F5.f5_sail, none⟩,
  ⟨"F6", addr% F6, `ZesuExec.Fn.F6.f6_spec, `ZesuExec.Fn.F6.f6_sail,
    some `ZesuExec.Compliance.F6.f6_compliance⟩,
  ⟨"memmove", addr% memmove, `ZesuExec.Fn.Memmove.memmove_spec, `ZesuExec.Fn.Memmove.memmove_sail,
    none⟩,
  ⟨"memset", addr% memset, `ZesuExec.Fn.Memset.memset_spec, `ZesuExec.Fn.Memset.memset_sail, none⟩,
  ⟨"zkvm_sha256", addr% zkvm_sha256, `ZesuExec.Fn.Sha256.sha256_spec, `ZesuExec.Fn.Sha256.sha256_sail,
    none⟩,
  ⟨"sparseRoot", addr% sparseRoot, `ZesuExec.Fn.SszRoot.Sparse.sparseRoot_spec,
    `ZesuExec.Fn.SszRoot.Sparse.sparseRoot_sail, none⟩,
  ⟨"progressiveRootAt", addr% progressiveRootAt, `ZesuExec.Fn.SszRoot.Prog.progressiveRootAt_spec,
    `ZesuExec.Fn.SszRoot.Prog.progressiveRootAt_sail, none⟩,
  ⟨"sort.block.mergeInPlace__anon_7964", addr% R7964, `ZesuExec.Fn.MergeInPlace.C7964.m7964_spec,
    `ZesuExec.Fn.MergeInPlace.C7964.m7964_sail, none⟩,
  ⟨"sort.block.mergeInPlace__anon_10916", addr% R10916,
    `ZesuExec.Fn.MergeInPlace.C10916.m10916_spec, `ZesuExec.Fn.MergeInPlace.C10916.m10916_sail,
    none⟩,
  ⟨"sort.block.mergeInPlace__anon_11564", addr% R11564,
    `ZesuExec.Fn.MergeInPlace.C11564.m11564_spec, `ZesuExec.Fn.MergeInPlace.C11564.m11564_sail,
    none⟩,
  ⟨"sort.block.mergeInPlace__anon_9098", addr% R9098,
    `ZesuExec.Fn.MergeInPlace.C9098.m9098_spec, `ZesuExec.Fn.MergeInPlace.C9098.m9098_sail,
    none⟩,
  ⟨"_start", addr% _start, `ZesuExec.Fn.Entry.start_guestMain, `ZesuExec.Fn.Entry.start_guestMain_sail,
    none⟩,
  ⟨"zkvm_abort", addr% zkvm_abort, `ZesuExec.Fn.Abort.abort_spec,
    `ZesuExec.Fn.Abort.abort_sail, none⟩]

end ZesuExec.Vc
