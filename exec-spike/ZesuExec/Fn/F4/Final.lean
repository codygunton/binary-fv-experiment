import ZesuExec.Fn.F4.Proof
import ZesuExec.Fn.F4.Witness
import ZesuExec.Fn.F0.Final
import ZesuExec.Fn.Alloc.Final
import ZesuExec.Image.All
import ZesuExec.Fn.Common

/-!
# F4 at the global image (programme plan S38.5)

`ToOwned.Pre` and `ToOwned.Post` (shared with F5), `F4.Pre` and `F4.Post`: the contract at
`zesuImage` under its names and statements since S31 (the text of `ToOwned.PreAt` and
`ToOwned.PostAt` at `zesuImage`). The end theorems `f4_spec_of` (generic in the allocator
contract; TX and DTF call it) and `f4_spec` (over the proved allocator `Alloc.contract`):
`f4_contract_of` at `zesuImage` (`image_sub`, `Image/All.lean`), with F0's contract from
`F0.f0_spec_of`. The non-vacuity witness of `Pre`.
-/

namespace ZesuExec.Fn.ToOwned
open ZesuExec

section
variable (eb : Nat) (A : AllocContract zesuImage) (L : List (Word × Nat)) (items : List Byte)

/- The register literals (`10 : Fin 32`) of `Pre` and `Post` take `NeZero 32` from
`listPtr._proof_1`, the proof `Spec.lean` abstracted first, as the old `Pre` and `Post` in
`Spec.lean` did, so their elaborated values (and the `pre`/`post` hashes) are the old ones
(D-S38.5-F4-b). -/
attribute [local instance high] listPtr._proof_1

/-- Entry: `toOwnedSliceDomain eb` plus the owned resources of `toOwnedSliceEntry`. -/
def Pre (m : Machine) : Prop :=
  let res := m.reg 10; let hdr := m.reg 11; let ao := m.reg 12; let sp := m.reg 2
  let p := listPtr m; let n := listLen m; let c := listCap m
  RodataLoaded zesuImage m ∧ StackOk m 112 ∧ RetAligned m ∧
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
def Post (empty : Word) (m m' : Machine) : Prop :=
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

open ZesuExec.Sym ZesuExec.Machine in
/-- `remap_step_of` at `zesuImage` with F0's proved contract, under its old name, for the
unconverted F5 (`Fn/F5/Proof.lean`); delete it when F5 is converted. -/
theorem remap_step {eb : Nat} {A : AllocContract zesuImage} {L : List (Word × Nat)}
    {items : List Byte} {m : Machine} (E : Entry eb A L items m)
    {Sl : SState} {mc : Machine} {b : Nat}
    {Q : Machine → Prop} (hSl : Regs4 Sl) (hmc : Match (env0 m) Sl mc)
    (hex : mc.pc.toNat = F0.entry) (hfr : SameOutside (InWritable (env0 m) S0) m mc)
    (hp : Preserved m mc) (hwfB : Sl.wfB 100 = true) (hra : RetAligned mc)
    (g2 : mc.reg 2 = m.reg 2 - 96)
    (k : ∀ m2, Match ((env0 m).setVars 100 fun i => m2.reg (Fin.ofNat 32 i))
        (Sl.override (callOv Sl 100 (some (.lit 0)))) m2 →
      Env.WF ((env0 m).setVars 100 fun i => m2.reg (Fin.ofNat 32 i))
        (Sl.override (callOv Sl 100 (some (.lit 0)))) →
      Returns mc m2 → Inv eb A L m m2 → A.Heap L m2 → ScratchSame m m2 →
      BytesAt m2 (listPtr m) items → Reaches zesuImage b Q m2) :
    Reaches zesuImage (9 + b) Q mc :=
  remap_step_of (F0.f0_spec_of zesuImage F0.image_sub) E hSl hmc hex hfr hp hwfB hra g2 k

end ZesuExec.Fn.ToOwned

namespace ZesuExec.Fn.F4
open ZesuExec ZesuExec.Fn.ToOwned

abbrev Pre (A : AllocContract zesuImage) (L : List (Word × Nat)) (items : List Byte) :=
  ToOwned.Pre elemBytes A L items
abbrev Post (A : AllocContract zesuImage) (L : List (Word × Nat)) (items : List Byte) :=
  ToOwned.Post elemBytes A L items emptyPtr

/-- F4 meets its contract for any allocator meeting `AllocContract` (TX and DTF call this). -/
theorem f4_spec_of (A : AllocContract zesuImage) (L : List (Word × Nat)) (items : List Byte) :
    Spec zesuImage entry bound (Pre A L items) (Post A L items) :=
  f4_contract_of zesuImage image_sub (F0.f0_spec_of zesuImage F0.image_sub) A L items

/-- F4 meets its contract over the proved allocator. -/
theorem f4_spec (L : List (Word × Nat)) (items : List Byte) :
    Spec zesuImage entry bound (Pre Alloc.contract L items) (Post Alloc.contract L items) :=
  f4_spec_of Alloc.contract L items

/-- Contract rule (a): `Pre` of the proved allocator holds of `Alloc.initRoM` with a free 4 KiB
RAM window overwritten (`ToOwned.pre_satisfiable`). -/
theorem pre_nonvacuous : ∃ m, Pre Alloc.contract [] [] m :=
  ⟨_, pre_satisfiable elemBytes Alloc.contract Alloc.initRoM Alloc.contract_initRo
    Alloc.initRo_rodata fun a hw hp => by
      have := Alloc.contract_priv_nil hp
      unfold Win at hw; unfold Alloc.Arena Alloc.flBase Alloc.posAddr Alloc.heapTop at this; omega⟩

end ZesuExec.Fn.F4
