import ZesuExec.Fn.F5.Addr
import ZesuExec.Fn.Base
import ZesuExec.Fn.Alloc.Spec
import ZesuExec.Fn.F4.Spec

/-!
# F5 `array_list.Aligned(input.AccessListEntry,null).toOwnedSlice` (`F5+0x0`, 138 instructions)

The shared statement of `toOwnedSlice` (`ToOwned.Pre` / `ToOwned.Post`, `F4/Spec.lean`, whose
helpers `listPtr`, `HeaderIs`, `Apart`, … this file uses) with `entriesElementBytes = 40` and
`entriesEmptyPointer = 8` (`ArrayListContract.v`, `EntriesToOwnedSliceContract.v`); the
allocator calls pass log2 alignment 3.

The contract is stated over any image `img` (programme plan S38.5) and any allocator
`A : AllocContract img`: `PreG img eb` and `PostG img eb empty` are the text of `ToOwned.Pre eb`
and `ToOwned.Post eb empty` with `img` for `zesuImage`; `PreAt`, `PostAt` are F5's instances and
`Contract img` is `Spec` over `img` for every allocator. `Final.lean` states them at
`zesuImage` (`Pre`, `Post`, `f5_spec_of`, `f5_spec`).
-/

namespace ZesuExec.Fn.F5
open ZesuExec ZesuExec.Fn.ToOwned

def entry : Nat := addr% F5
def bound : Nat := 204

/-- `entriesElementBytes`, `entriesEmptyPointer`. -/
def elemBytes : Nat := 40
def emptyPtr : Word := BitVec.ofNat 64 8

section
variable (img : Image) (eb : Nat) (A : AllocContract img) (L : List (Word × Nat))
  (items : List Byte)

/-- Entry: `toOwnedSliceDomain eb` plus the owned resources of `toOwnedSliceEntry`. -/
def PreG (m : Machine) : Prop :=
  let res := m.reg 10; let hdr := m.reg 11; let ao := m.reg 12; let sp := m.reg 2
  let p := listPtr m; let n := listLen m; let c := listCap m
  RodataLoaded img m ∧ StackOk m 112 ∧ RetAligned m ∧
  -- result (`resultBefore`, 24 bytes)
  RamRange res 24 ∧ res.toNat % 8 = 0 ∧ Present m res 24 ∧
  -- list header and list state (`arrayListWellFormed eb`)
  RamRange hdr 24 ∧ hdr.toNat % 8 = 0 ∧ HeaderIs m hdr p n c ∧
  n.toNat ≤ c.toNat ∧ items.length = n.toNat * eb ∧ 0 < p.toNat ∧
  (0 < c.toNat → RamRange p (c.toNat * eb) ∧ (p, c.toNat * eb) ∈ L) ∧
  BytesAt m p items ∧
  -- allocator object `{ctx, alt_fl_alloc.vtable}`
  RamRange ao 16 ∧ ao.toNat % 8 = 0 ∧ (m.load ao 8).isSome ∧
  m.load (ao + 8) 8 = some (BitVec.ofNat 64 vtable) ∧
  -- the memcpy scratch word and the allocator state
  Present m scratch 8 ∧ A.Heap L m ∧
  -- ownership: result, header, allocator object, stack, scratch and buffer are apart and
  -- avoid `Priv L`
  Apart res 24 hdr 24 ∧ Apart res 24 ao 16 ∧ Apart res 24 (sp - 112) 112 ∧ Apart res 24 scratch 8 ∧
  Apart hdr 24 ao 16 ∧ Apart hdr 24 (sp - 112) 112 ∧ Apart hdr 24 scratch 8 ∧
  Apart ao 16 (sp - 112) 112 ∧ Apart ao 16 scratch 8 ∧ Apart (sp - 112) 112 scratch 8 ∧
  (0 < c.toNat → Apart p (c.toNat * eb) res 24 ∧ Apart p (c.toNat * eb) hdr 24 ∧
    Apart p (c.toNat * eb) ao 16 ∧ Apart p (c.toNat * eb) (sp - 112) 112 ∧
    Apart p (c.toNat * eb) scratch 8) ∧
  (∀ a, InRange res 24 a ∨ InRange hdr 24 a ∨ InRange ao 16 a ∨ InRange (sp - 112) 112 a ∨
    InRange scratch 8 a → ¬ A.Priv L a)

/-- Exit: `toOwnedSliceAllows eb empty`, `toOwnedSliceScratchAfter eb`, the allocator state and
the frame. -/
def PostG (empty : Word) (m m' : Machine) : Prop :=
  let res := m.reg 10; let hdr := m.reg 11; let sp := m.reg 2
  let p := listPtr m; let n := listLen m; let c := listCap m
  Returns m m' ∧
  SameOutside (fun a => InRange res 24 a ∨ InRange hdr 24 a ∨ InRange (sp - 112) 112 a ∨
    InRange scratch 8 a ∨ A.Priv L a ∨ (0 < c.toNat ∧ InRange p (c.toNat * eb) a)) m m' ∧
  (if n.toNat = 0 then
     -- free the buffer (if any), the list becomes `arrayListEmpty empty`, the slice is `{p, 0}`
     HeaderIs m' hdr empty 0 0 ∧ ResultImage m m' res p 0 ∧
     A.Heap (if 0 < c.toNat then L.erase (p, c.toNat * eb) else L) m' ∧ ScratchSame m m'
   else
     -- success: a new block of `n * eb` bytes holds the items; the old buffer is freed; the
     -- header keeps the pointer with length and capacity 0
     (∃ p', 0 < p'.toNat ∧ RamRange p' (n.toNat * eb) ∧ BytesAt m' p' items ∧
        HeaderIs m' hdr p 0 0 ∧ ResultImage m m' res p' n ∧
        A.Heap (L.erase (p, c.toNat * eb) ++ [(p', n.toNat * eb)]) m' ∧
        BytesAt m' scratch (wordBytes (BitVec.ofNat 64 (n.toNat * eb)))) ∨
     -- OutOfMemory: error code 2, the list unchanged
     (HeaderIs m' hdr p n c ∧ ErrorImage m m' res 2 ∧ A.Heap L m' ∧ ScratchSame m m'))

end

abbrev PreAt (img : Image) (A : AllocContract img) (L : List (Word × Nat)) (items : List Byte) :=
  PreG img elemBytes A L items
abbrev PostAt (img : Image) (A : AllocContract img) (L : List (Word × Nat)) (items : List Byte) :=
  PostG img elemBytes A L items emptyPtr

/-- F5's contract over `img`, for every allocator meeting `AllocContract img`. -/
def Contract (img : Image) : Prop :=
  ∀ (A : AllocContract img) (L : List (Word × Nat)) (items : List Byte),
    Spec img entry bound (PreAt img A L items) (PostAt img A L items)

end ZesuExec.Fn.F5
