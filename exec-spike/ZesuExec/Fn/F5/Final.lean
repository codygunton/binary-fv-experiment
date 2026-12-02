import ZesuExec.Fn.F5.Proof
import ZesuExec.Fn.F5.Witness
import ZesuExec.Fn.F0.Final
import ZesuExec.Fn.Alloc.Final
import ZesuExec.Fn.F4.Final
import ZesuExec.Image.All
import ZesuExec.Fn.Common

/-!
# F5 at the global image (programme plan S38.5)

`Pre` and `Post`, F5's contract at `zesuImage` under its names and statements since S31 (the
shared `ToOwned.Pre` / `ToOwned.Post` of `toOwnedSlice`, whose text is `PreG` / `PostG` at
`zesuImage`), and the end theorems `f5_spec_of` (generic in the allocator contract; TX calls it)
and `f5_spec` (over the proved allocator `Alloc.contract`): `f5_contract_of` at `zesuImage`
(`image_sub`, `Image/All.lean`), with F0's contract from `F0.f0_spec_of`. The non-vacuity witness
of `Pre`.
-/

namespace ZesuExec.Fn.F5
open ZesuExec ZesuExec.Fn.ToOwned

abbrev Pre (A : AllocContract zesuImage) (L : List (Word × Nat)) (items : List Byte) :=
  ToOwned.Pre elemBytes A L items
abbrev Post (A : AllocContract zesuImage) (L : List (Word × Nat)) (items : List Byte) :=
  ToOwned.Post elemBytes A L items emptyPtr

/-- F5 meets its contract for any allocator meeting `AllocContract` (TX calls this). F0's
contract at `zesuImage` is its end theorem `F0.f0_spec` (`F0.Pre` is the text of `F0.PreAt
zesuImage`), so `zesu-status` keeps F0 among F5's proof callees. -/
theorem f5_spec_of (A : AllocContract zesuImage) (L : List (Word × Nat)) (items : List Byte) :
    Spec zesuImage entry bound (Pre A L items) (Post A L items) :=
  f5_contract_of zesuImage image_sub F0.f0_spec A L items

/-- F5 meets its contract over the proved allocator. -/
theorem f5_spec (L : List (Word × Nat)) (items : List Byte) :
    Spec zesuImage entry bound (Pre Alloc.contract L items) (Post Alloc.contract L items) :=
  f5_spec_of Alloc.contract L items

/-- Contract rule (a): `Pre` of the proved allocator holds of `Alloc.initRoM` with a free 4 KiB
RAM window overwritten (`pre_satisfiable`). -/
theorem pre_nonvacuous : ∃ m, Pre Alloc.contract [] [] m :=
  ⟨_, pre_satisfiable elemBytes Alloc.contract Alloc.initRoM Alloc.contract_initRo
    Alloc.initRo_rodata fun a hw hp => by
      have := Alloc.contract_priv_nil hp
      unfold Win at hw; unfold Alloc.Arena Alloc.flBase Alloc.posAddr Alloc.heapTop at this; omega⟩

end ZesuExec.Fn.F5
