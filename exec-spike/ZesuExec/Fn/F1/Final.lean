import ZesuExec.Fn.F1.Proof
import ZesuExec.Fn.F0.Final
import ZesuExec.Fn.Alloc.Contract
import ZesuExec.Image.All
import ZesuExec.Fn.Common

/-!
# F1 at the global image (programme plan S38.4)

`Pre`, `Post` and `PostKeep`, F1's contract at `zesuImage` under its names and statements since
S31 (the text of `PreAt`, `PostAt` and `PostKeepAt` at `zesuImage`), and the end theorems
`f1_spec_keep` (generic in the allocator contract; TX and DTF call it) and `f1_spec` (over the
proved allocator `Alloc.contract`): `f1_spec_of` at `zesuImage` (`image_sub`, `Image/All.lean`),
with F0's contract from `F0.f0_spec_of`. The non-vacuity witness of `Pre`.
-/

namespace ZesuExec.Fn.F1
open ZesuExec

section
variable (A : AllocContract zesuImage) (L : List (Word × Nat)) (items : List Byte)

/-- Entry: `keysEnsureCapacityDomain` plus the owned resources of `keysEnsureCapacityEntry`. -/
def Pre (m : Machine) : Prop :=
  let hdr := m.reg 10; let ao := m.reg 11; let req := m.reg 12; let sp := m.reg 2
  let p := wordAt m hdr; let n := wordAt m (hdr + 8); let c := wordAt m (hdr + 16)
  RodataLoaded zesuImage m ∧ StackOk m 128 ∧ RetAligned m ∧
  -- list header and list state (`arrayListWellFormed keysElementBytes`)
  RamRange hdr 24 ∧ hdr.toNat % 8 = 0 ∧ HeaderIs m hdr p n c ∧
  n.toNat ≤ c.toNat ∧ items.length = n.toNat * elemBytes ∧ 0 < p.toNat ∧
  (0 < c.toNat → RamRange p (c.toNat * elemBytes) ∧ (p, c.toNat * elemBytes) ∈ L) ∧
  BytesAt m p items ∧
  -- allocator object `{ctx, alt_fl_alloc.vtable}`
  RamRange ao 16 ∧ ao.toNat % 8 = 0 ∧ (m.load ao 8).isSome ∧
  m.load (ao + 8) 8 = some (BitVec.ofNat 64 vtable) ∧
  req.toNat < 2 ^ 32 ∧
  -- the memcpy scratch word and the allocator state
  Present m (BitVec.ofNat 64 Layout.extraParams) 8 ∧ A.Heap L m ∧
  -- ownership: header, allocator object, stack, scratch and buffer are apart and avoid `Priv L`
  Apart hdr 24 ao 16 ∧ Apart hdr 24 (sp - 128) 128 ∧ Apart ao 16 (sp - 128) 128 ∧
  Apart hdr 24 (BitVec.ofNat 64 Layout.extraParams) 8 ∧
  Apart ao 16 (BitVec.ofNat 64 Layout.extraParams) 8 ∧
  Apart (sp - 128) 128 (BitVec.ofNat 64 Layout.extraParams) 8 ∧
  (0 < c.toNat → Apart p (c.toNat * elemBytes) hdr 24 ∧ Apart p (c.toNat * elemBytes) ao 16 ∧
    Apart p (c.toNat * elemBytes) (sp - 128) 128 ∧
    Apart p (c.toNat * elemBytes) (BitVec.ofNat 64 Layout.extraParams) 8) ∧
  (∀ a, InRange hdr 24 a ∨ InRange ao 16 a ∨ InRange (sp - 128) 128 a ∨
    InRange (BitVec.ofNat 64 Layout.extraParams) 8 a → ¬ A.Priv L a)

/-- Exit: `keysEnsureCapacityAllows`, `keysEnsureCapacityScratchAfter`, the allocator state
and the frame. -/
def Post (m m' : Machine) : Prop :=
  let hdr := m.reg 10; let req := m.reg 12; let sp := m.reg 2
  let p := wordAt m hdr; let n := wordAt m (hdr + 8); let c := wordAt m (hdr + 16)
  let scratch := BitVec.ofNat 64 Layout.extraParams
  Returns m m' ∧
  SameOutside (fun a => InRange hdr 24 a ∨ InRange (sp - 128) 128 a ∨ InRange scratch 8 a ∨
    A.Priv L a ∨ (0 < c.toNat ∧ InRange p (c.toNat * elemBytes) a)) m m' ∧
  (if req.toNat ≤ c.toNat then
     m'.reg 10 = 0 ∧ HeaderIs m' hdr p n c ∧ A.Heap L m' ∧ ScratchSame m m'
   else
     (m'.reg 10 = 0 ∧ ∃ p', HeaderIs m' hdr p' n (BitVec.ofNat 64 (grown req.toNat)) ∧ 0 < p'.toNat ∧
        RamRange p' (grown req.toNat * elemBytes) ∧ BytesAt m' p' items ∧
        A.Heap ((if 0 < c.toNat then L.erase (p, c.toNat * elemBytes) else L) ++
          [(p', grown req.toNat * elemBytes)]) m' ∧
        BytesAt m' scratch (wordBytes (BitVec.ofNat 64 (n.toNat * elemBytes)))) ∨
     (m'.reg 10 = 2 ∧ HeaderIs m' hdr p n c ∧ A.Heap L m' ∧ ScratchSame m m'))

end

/-- `Post` and, on the no-growth branch, the list's items unchanged: the early return writes
only F1's frame and the header (`f1_spec_keep`). -/
def PostKeep (A : AllocContract zesuImage) (L : List (Word × Nat)) (items : List Byte)
    (m m' : Machine) : Prop :=
  Post A L items m m' ∧
  ((m.reg 12).toNat ≤ (wordAt m (m.reg 10 + 16)).toNat → BytesAt m' (wordAt m (m.reg 10)) items)

/-- F1 meets its contract with the stronger exit `PostKeep` (the items unchanged when the list
does not grow), for any allocator meeting `AllocContract`. -/
theorem f1_spec_keep (A : AllocContract zesuImage) (L : List (Word × Nat)) (items : List Byte) :
    Spec zesuImage entry bound (Pre A L items) (PostKeep A L items) :=
  f1_spec_of zesuImage image_sub (F0.f0_spec_of zesuImage F0.image_sub) A L items

/-- F1 meets its contract over the proved allocator. -/
theorem f1_spec (L : List (Word × Nat)) (items : List Byte) :
    Spec zesuImage entry bound (Pre Alloc.contract L items) (Post Alloc.contract L items) :=
  fun m hpc hpre => (f1_spec_keep Alloc.contract L items m hpc hpre).mono (Nat.le_refl _)
    fun _ h => h.1

/-- `zesuImage`'s read-only bytes lie below RAM (callers carry `RodataLoaded` across runs). -/
theorem zesu_rodata_low {a b : Nat} (h : zesuImage.rodataByte? a = some b) : a < Layout.ramLo := by
  have := zesu_rodata_range h; unfold Layout.rodataHi at this; unfold Layout.ramLo; omega

open ZesuExec.Fn

/-! ## Non-vacuity -/

/-- The witness's own bytes: stack below `sp = ramAddr+0x1000`, header at `ramAddr+0x2000`
(items.ptr 1, length 0, capacity 0), allocator object at `ramAddr+0x2020`, the scratch word. -/
def nvByte (a : Nat) : Option Nat :=
  if plat% ramAddr + 0xf80 ≤ a ∧ a < plat% ramAddr + 0x1000 then some 0
  else if a = plat% ramAddr + 0x2000 then some 1
  else if plat% ramAddr + 0x2000 < a ∧ a < plat% ramAddr + 0x2028 then some 0
  else if plat% ramAddr + 0x2028 ≤ a ∧ a < plat% ramAddr + 0x2030 then some ((vtable / 256 ^ (a - plat% ramAddr + 0x2028)) % 256)
  else if Layout.extraParams ≤ a ∧ a < Layout.extraParams + 8 then some 0
  else none

def nvMachine (m0 : Machine) : Machine where
  regs := fun i => if i.val = 2 then plat% ramAddr + 0x1000 else if i.val = 1 then plat% romAddr
    else if i.val = 10 then plat% ramAddr + 0x2000 else if i.val = 11 then plat% ramAddr + 0x2020 else if i.val = 12 then 1 else 0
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

example (m0 : Machine) : (nvMachine m0).load (BitVec.ofNat 64 plat% ramAddr + 0x2000) 8 = some 1 := by
  rw [nv_load m0 _ 8 (by decide)]; decide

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

/-- `Pre` is satisfiable for any allocator whose heap predicate holds of some machine with an
empty block list and whose memory lies away from the witness's bytes. -/
theorem pre_of_heap (A : AllocContract zesuImage) (m0 : Machine) (h0 : A.Heap [] m0)
    (hP : ∀ a, A.Priv [] a → plat% ramAddr + 0x3000 ≤ a.toNat ∧
      ¬ (Layout.extraParams ≤ a.toNat ∧ a.toNat < Layout.extraParams + 8)) :
    ∃ m, Pre A [] [] m := by
  have r2 : (nvMachine m0).reg 2 = plat% ramAddr + 0x1000 := rfl
  have r10 : (nvMachine m0).reg 10 = plat% ramAddr + 0x2000 := rfl
  have r11 : (nvMachine m0).reg 11 = plat% ramAddr + 0x2020 := rfl
  have r12 : (nvMachine m0).reg 12 = 1 := rfl
  have hp : (nvMachine m0).load plat% ramAddr + 0x2000 8 = some 1 := by rw [nv_load m0 _ 8 (by decide)]; decide
  have hn : (nvMachine m0).load (plat% ramAddr + 0x2000 + 8) 8 = some 0 := by rw [nv_load m0 _ 8 (by decide)]; decide
  have hc : (nvMachine m0).load (plat% ramAddr + 0x2000 + 16) 8 = some 0 := by rw [nv_load m0 _ 8 (by decide)]; decide
  have hctx : (nvMachine m0).load plat% ramAddr + 0x2020 8 = some 0 := by rw [nv_load m0 _ 8 (by decide)]; decide
  have hvt : (nvMachine m0).load (plat% ramAddr + 0x2020 + 8) 8 = some (BitVec.ofNat 64 vtable) := by
    rw [nv_load m0 _ 8 (by decide)]; decide
  have wp : wordAt (nvMachine m0) plat% ramAddr + 0x2000 = 1 := by unfold wordAt; rw [hp]; rfl
  have wn : wordAt (nvMachine m0) (plat% ramAddr + 0x2000 + 8) = 0 := by unfold wordAt; rw [hn]; rfl
  have wc : wordAt (nvMachine m0) (plat% ramAddr + 0x2000 + 16) = 0 := by unfold wordAt; rw [hc]; rfl
  refine ⟨nvMachine m0, ?_⟩
  simp only [Pre, r2, r10, r11, r12, wp, wn, wc]
  have r1 : (nvMachine m0).reg 1 = plat% romAddr := rfl
  refine ⟨?_, ⟨by rw [r2]; decide, by rw [r2]; decide, by rw [r2]; decide, ?_⟩,
    by unfold RetAligned; rw [r1]; decide,
    by unfold RamRange; decide, by decide,
    ⟨hp, hn, hc⟩, by decide, by decide, by decide, fun h => absurd h (by decide),
    fun i h => by simp at h, by unfold RamRange; decide,
    by decide, by rw [hctx]; rfl, hvt, by decide, ?_, ?_, by unfold Apart; decide, by unfold Apart; decide,
    by unfold Apart; decide, by unfold Apart; decide, by unfold Apart; decide, by unfold Apart; decide,
    fun h => absurd h (by decide), ?_⟩
  · intro a b h
    have ha : a < 2 ^ 64 := by
      have := zesu_rodata_range h; unfold Layout.rodataHi at this; omega
    simp [nvMachine, Nat.mod_eq_of_lt ha, h]
  · rw [r2]; exact nv_present m0 _ 128 (by decide)
  · exact nv_present m0 _ 8 (by decide)
  · refine A.heap_frame [] m0 _ h0 (fun a ha => ?_) (by simp)
    obtain ⟨h1, h2⟩ := hP a ha
    have hro : zesuImage.rodataByte? a.toNat = none := by
      cases hq : zesuImage.rodataByte? a.toNat with
      | none => rfl
      | some b => have := zesu_rodata_range hq; unfold Layout.rodataHi at this; omega
    have hnv : nvByte a.toNat = none := by
      simp only [Layout.extraParams] at h2
      simp only [nvByte, Layout.extraParams]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h2]
    simp [nvMachine, hro, hnv]
  · intro a h ha
    obtain ⟨h1, h2⟩ := hP a ha
    have e1 : ((plat% ramAddr + 0x1000 : Word) - 128).toNat = plat% ramAddr + 0xf80 := by decide
    have e2 : (BitVec.ofNat 64 Layout.extraParams).toNat = Layout.extraParams := by decide
    have e3 : (plat% ramAddr + 0x2000 : Word).toNat = plat% ramAddr + 0x2000 := by decide
    have e4 : (plat% ramAddr + 0x2020 : Word).toNat = plat% ramAddr + 0x2020 := by decide
    simp only [InRange, e1, e2, e3, e4] at h
    simp only [Layout.extraParams] at h h2
    omega

/-- Contract rule (a): a concrete machine (the witness over `Alloc.initM`) satisfies `Pre` of
the proved allocator. -/
theorem pre_nonvacuous : ∃ m, Pre Alloc.contract [] [] m :=
  pre_of_heap Alloc.contract Alloc.initM Alloc.contract_init fun a ha => by
    have := Alloc.contract_priv_nil ha
    unfold Alloc.Arena Alloc.flBase Alloc.posAddr Alloc.heapTop at this
    unfold Layout.extraParams; omega

end ZesuExec.Fn.F1
