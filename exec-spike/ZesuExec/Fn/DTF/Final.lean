import ZesuExec.Fn.DTF.Proof
import ZesuExec.Fn.F0.Final
import ZesuExec.Fn.F1.Final
import ZesuExec.Fn.F2.Final
import ZesuExec.Fn.F4.Final
import ZesuExec.Fn.TX.Final
import ZesuExec.Fn.Alloc.Final
import ZesuExec.Image.All
import ZesuExec.Fn.Common

/-!
# DTF at the global image (programme plan S38.5)

`Pre` and `Post`, DTF's contract at `zesuImage` under its names and statements (the text of
`PreAt` and `PostAt` at `zesuImage`), and the end theorems `dtf_spec_of` (generic in the allocator
contract) and `dtf_spec` (over the proved allocator `Alloc.contract`): `dtf_contract_of` at
`zesuImage` (`image_sub`, `Image/All.lean`), with the callees' contracts from their end theorems
at `zesuImage`.

The non-vacuity witness of `Pre` (contract rule (a)): `sp = ramAddr+0x1800` (the frame and TX's
stack below it zeroed), the result at `ramAddr+0x2000` (`0x128` zero bytes), the allocator object
`{0, alt_fl_alloc.vtable}` at `ramAddr+0x2200`, `tx_type = 0` and the empty payload at
`ramAddr+0x2300`, the scratch word zeroed, the rodata of the image, over any machine with an empty
heap. `pre_nonvacuous` takes the proved allocator's initial machine (`Alloc.initM`).
-/

namespace ZesuExec.Fn.DTF
open ZesuExec

section
variable (A : AllocContract zesuImage) (g : Params)

/-- Entry (draft): result 0x128 bytes in RAM, the allocator object `{ctx, alt_fl_alloc.vtable}`,
`tx_type ≤ 4` (the binary has no range check before its jump table), the payload in the input
buffer or RAM and in the domain, the scratch word, the allocator state, separation. -/
def Pre (m : Machine) : Prop :=
  let res := m.reg 10; let ao := m.reg 11; let t := (m.reg 12).toNat
  let inp := m.reg 13; let len := (m.reg 14).toNat; let sp := m.reg 2
  let fr := sp - BitVec.ofNat 64 stackBytes
  RodataLoaded zesuImage m ∧ StackOk m stackBytes ∧ RetAligned m ∧
  RamRange res resultBytes ∧ Present m res resultBytes ∧
  RamRange ao 16 ∧ ao.toNat % 8 = 0 ∧ (m.load ao 8).isSome ∧
  m.load (ao + 8) 8 = some (BitVec.ofNat 64 TX.vtable) ∧
  t ≤ 4 ∧
  TX.InputArea inp len ∧ BytesAt m inp g.payload ∧ g.payload.length = len ∧ Domain t g.payload ∧
  Present m TX.scratch 8 ∧ A.Heap g.L m ∧
  TX.Apart res resultBytes ao 16 ∧ TX.Apart inp len res resultBytes ∧ TX.Apart inp len ao 16 ∧
  TX.Apart fr stackBytes res resultBytes ∧ TX.Apart fr stackBytes ao 16 ∧
  TX.Apart fr stackBytes inp len ∧
  TX.Apart TX.scratch 8 res resultBytes ∧ TX.Apart TX.scratch 8 ao 16 ∧
  TX.Apart TX.scratch 8 inp len ∧ TX.Apart TX.scratch 8 fr stackBytes ∧
  (∀ a, InRange res resultBytes a ∨ InRange ao 16 a ∨ InRange inp len a ∨
    InRange fr stackBytes a ∨ InRange TX.scratch 8 a → ¬ A.Priv g.L a)

/-- Exit (draft): on success the error code is 0 and the result holds the reference decoder's
transaction; otherwise the error code is 3 (`error.InvalidBlock`, which the source also returns for
every allocation failure). The heap gains blocks (returned slices, or leaked ones on error). -/
def Post (m m' : Machine) : Prop :=
  let res := m.reg 10; let sp := m.reg 2
  Returns m m' ∧
  SameOutside (fun a => InRange res resultBytes a ∨
    InRange (sp - BitVec.ofNat 64 stackBytes) stackBytes a ∨ InRange TX.scratch 8 a ∨
    A.Priv g.L a) m m' ∧
  Present m' TX.scratch 8 ∧
  (∃ fresh : List (Word × Nat), (∀ b ∈ fresh, 0 < b.2 ∧ RamRange b.1 b.2) ∧
    ∃ L', L'.Perm (g.L ++ fresh) ∧ A.Heap L' m') ∧
  ((∃ tx, decode (m.reg 12).toNat g.payload = some tx ∧
      m'.load (res + BitVec.ofNat 64 errOff) 2 = some 0 ∧ TxAt m' res tx) ∨
   m'.load (res + BitVec.ofNat 64 errOff) 2 = some 3)

end

/-- DTF meets its contract for any allocator meeting `AllocContract`. The callees' contracts at
`zesuImage` are their end theorems (their `Pre`/`Post` are the text of `PreAt`/`PostAt` at
`zesuImage`). -/
theorem dtf_spec_of (A : AllocContract zesuImage) (g : Params) :
    Spec zesuImage entry bound (Pre A g) (Post A g) :=
  dtf_contract_of zesuImage image_sub F0.f0_spec (fun A L items => F1.f1_spec_keep A L items)
    F2.f2_spec (fun A L items => F4.f4_spec_of A L items) (fun A g => TX.tx_spec_of A g) A g

/-- DTF meets its contract over the proved allocator. -/
theorem dtf_spec (g : Params) :
    Spec zesuImage entry bound (Pre Alloc.contract g) (Post Alloc.contract g) :=
  dtf_spec_of Alloc.contract g

/-! ## Non-vacuity -/

def nvByte (a : Nat) : Option Nat :=
  if plat% ramAddr + 0x1800 - stackBytes ≤ a ∧ a < plat% ramAddr + 0x1800 then some 0
  else if plat% ramAddr + 0x2000 ≤ a ∧ a < plat% ramAddr + 0x2000 + resultBytes then some 0
  else if plat% ramAddr + 0x2200 ≤ a ∧ a < plat% ramAddr + 0x2208 then some 0
  else if plat% ramAddr + 0x2208 ≤ a ∧ a < plat% ramAddr + 0x2210 then
    some ((TX.vtable / 256 ^ (a - plat% ramAddr + 0x2208)) % 256)
  else if Layout.extraParams ≤ a ∧ a < Layout.extraParams + 8 then some 0
  else none

def nvMachine (m0 : Machine) : Machine where
  regs := fun i => if i.val = 2 then plat% ramAddr + 0x1800 else if i.val = 1 then plat% romAddr
    else if i.val = 10 then plat% ramAddr + 0x2000 else if i.val = 11 then plat% ramAddr + 0x2200
    else if i.val = 13 then plat% ramAddr + 0x2300 else 0
  pc := BitVec.ofNat 64 entry
  mem := fun a => match zesuImage.rodataByte? a.toNat with
    | some b => some (BitVec.ofNat 8 b)
    | none => match nvByte a.toNat with
      | some b => some (BitVec.ofNat 8 b)
      | none => m0.mem a

def bot : Machine := ⟨fun _ => 0, 0, fun _ => none⟩

theorem nv_mem (m0 : Machine) (a : Word) (h : (nvByte a.toNat).isSome = true) :
    (nvMachine m0).mem a = (nvMachine bot).mem a := by
  simp only [nvMachine]
  split
  · rfl
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h; simp [hb]

theorem nv_load (m0 : Machine) (a : Word) (n : Nat)
    (h : ∀ t < n, (nvByte (a + BitVec.ofNat 64 t).toNat).isSome = true) :
    (nvMachine m0).load a n = (nvMachine bot).load a n :=
  load_congr fun t ht => nv_mem m0 _ (h t ht)

theorem nv_present (m0 : Machine) (a : Word) (n : Nat)
    (h : ∀ t < n, (nvByte (a + BitVec.ofNat 64 t).toNat).isSome = true) :
    ∀ t < n, ((nvMachine m0).mem (a + BitVec.ofNat 64 t)).isSome = true := by
  intro t ht
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h t ht)
  show (match zesuImage.rodataByte? (a + BitVec.ofNat 64 t).toNat with
    | some b => some (BitVec.ofNat 8 b)
    | none => match nvByte (a + BitVec.ofNat 64 t).toNat with
      | some b => some (BitVec.ofNat 8 b)
      | none => m0.mem (a + BitVec.ofNat 64 t)).isSome = true
  split
  · rfl
  · rw [hb]; rfl

/-- The empty payload is in the domain of every arm's decoder (no item header to fit). -/
theorem domain_nil : Domain 0 [] := ⟨fun r h => by simp [accessListInput] at h, by
  simp only [Fits, fieldCount, ItemsFit, TX.HeaderFits, F2.decode, true_and]⟩

/-- `Pre` is satisfiable (`tx_type = 0`, empty payload) for any allocator whose heap predicate
holds of some machine with an empty block list and whose private memory lies above `ramAddr+0x3000`
and away from the scratch word. -/
theorem pre_of_heap (A : AllocContract zesuImage) (m0 : Machine) (h0 : A.Heap [] m0)
    (hP : ∀ a, A.Priv [] a → plat% ramAddr + 0x3000 ≤ a.toNat ∧
      ¬ (Layout.extraParams ≤ a.toNat ∧ a.toNat < Layout.extraParams + 8)) :
    ∃ m, Pre A ⟨[], []⟩ m := by
  have r1 : (nvMachine m0).reg 1 = plat% romAddr := rfl
  have r2 : (nvMachine m0).reg 2 = plat% ramAddr + 0x1800 := rfl
  have r10 : (nvMachine m0).reg 10 = plat% ramAddr + 0x2000 := rfl
  have r11 : (nvMachine m0).reg 11 = plat% ramAddr + 0x2200 := rfl
  have r12 : (nvMachine m0).reg 12 = 0 := rfl
  have r13 : (nvMachine m0).reg 13 = plat% ramAddr + 0x2300 := rfl
  have r14 : (nvMachine m0).reg 14 = 0 := rfl
  have hctx : (nvMachine m0).load plat% ramAddr + 0x2200 8 = some 0 := by
    rw [nv_load m0 _ 8 (by decide)]; decide
  have hvt : (nvMachine m0).load (plat% ramAddr + 0x2200 + 8) 8 = some (BitVec.ofNat 64 TX.vtable) := by
    rw [nv_load m0 _ 8 (by decide)]; decide
  refine ⟨nvMachine m0, ?_⟩
  simp only [Pre, r2, r10, r11, r12, r13, r14]
  refine ⟨?_, ⟨by rw [r2]; decide, by rw [r2]; decide, by rw [r2]; decide, ?_⟩,
    by unfold RetAligned; rw [r1]; decide,
    by unfold RamRange; decide, nv_present m0 _ resultBytes fun t ht => ?_,
    by unfold RamRange; decide, by decide, by rw [hctx]; rfl, hvt, by decide,
    Or.inr (by unfold RamRange; decide), fun i hi => absurd hi (Nat.not_lt_zero _), rfl,
    domain_nil, nv_present m0 _ 8 (by decide), ?_,
    by unfold TX.Apart; decide, by unfold TX.Apart; decide, by unfold TX.Apart; decide,
    by unfold TX.Apart; decide, by unfold TX.Apart; decide, by unfold TX.Apart; decide,
    by unfold TX.Apart; decide, by unfold TX.Apart; decide, by unfold TX.Apart; decide,
    by unfold TX.Apart; decide, ?_⟩
  · intro a b h
    have ha : a < 2 ^ 64 := by
      have := zesu_rodata_range h; unfold Layout.rodataHi at this; omega
    simp [nvMachine, Nat.mod_eq_of_lt ha, h]
  · have hsb : stackBytes = 1584 := rfl
    rw [r2]
    refine nv_present m0 _ stackBytes fun t ht => ?_
    rw [hsb] at ht ⊢
    have e : ((plat% ramAddr + 0x1800 : Word) - BitVec.ofNat 64 1584 + BitVec.ofNat 64 t).toNat =
        plat% ramAddr + 0x11d0 + t := by
      have hs : (plat% ramAddr + 0x1800 : Word).toNat = plat% ramAddr + 0x1800 := by decide
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hs]
      omega
    rw [e]; simp only [nvByte, hsb]; rw [if_pos (by omega)]; rfl
  · have e : ((plat% ramAddr + 0x2000 : Word) + BitVec.ofNat 64 t).toNat = plat% ramAddr + 0x2000 + t := by
      have hs : (plat% ramAddr + 0x2000 : Word).toNat = plat% ramAddr + 0x2000 := by decide
      simp only [resultBytes] at ht
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hs]
      omega
    simp only [resultBytes] at ht
    rw [e]; simp only [nvByte, stackBytes, TX.stackBytes, resultBytes]
    rw [if_neg (by omega), if_pos (by omega)]; rfl
  · refine A.heap_frame [] m0 _ h0 (fun a ha => ?_) (by simp)
    obtain ⟨h1, h2⟩ := hP a ha
    have hro : zesuImage.rodataByte? a.toNat = none := by
      cases hq : zesuImage.rodataByte? a.toNat with
      | none => rfl
      | some b => have := zesu_rodata_range hq; unfold Layout.rodataHi at this; omega
    have hnv : nvByte a.toNat = none := by
      simp only [Layout.extraParams] at h2
      simp only [nvByte, Layout.extraParams, stackBytes, TX.stackBytes, resultBytes]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h2]
    simp [nvMachine, hro, hnv]
  · intro a h ha
    obtain ⟨h1, h2⟩ := hP a ha
    have e1 : ((plat% ramAddr + 0x1800 : Word) - BitVec.ofNat 64 stackBytes).toNat = plat% ramAddr + 0x11d0 := by decide
    have e2 : TX.scratch.toNat = Layout.extraParams := by decide
    have e3 : (plat% ramAddr + 0x2000 : Word).toNat = plat% ramAddr + 0x2000 := by decide
    have e4 : (plat% ramAddr + 0x2200 : Word).toNat = plat% ramAddr + 0x2200 := by decide
    have e5 : (plat% ramAddr + 0x2300 : Word).toNat = plat% ramAddr + 0x2300 := by decide
    have e6 : (0 : Word).toNat = 0 := rfl
    simp only [InRange, e1, e2, e3, e4, e5, e6, BitVec.toNat_ofNat] at h
    simp only [Layout.extraParams, stackBytes, TX.stackBytes, resultBytes] at h h2
    omega

/-- Contract rule (a): a concrete machine (the witness over `Alloc.initM`, `tx_type = 0`, the
empty payload) satisfies `Pre` of the proved allocator. -/
theorem pre_nonvacuous : ∃ m, Pre Alloc.contract ⟨[], []⟩ m :=
  pre_of_heap Alloc.contract Alloc.initM Alloc.contract_init fun a ha => by
    have := Alloc.contract_priv_nil ha
    unfold Alloc.Arena Alloc.flBase Alloc.posAddr Alloc.heapTop at this
    unfold Layout.extraParams; omega

end ZesuExec.Fn.DTF
