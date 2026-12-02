import ZesuExec.Fn.TX.Proof
import ZesuExec.Fn.F0.Final
import ZesuExec.Fn.F1.Final
import ZesuExec.Fn.F2.Final
import ZesuExec.Fn.F4.Final
import ZesuExec.Fn.F5.Final
import ZesuExec.Fn.Alloc.Final
import ZesuExec.Image.All
import ZesuExec.Fn.Common

/-!
# TX at the global image (programme plan S38.5)

`Pre`, `OutcomeImage` and `Post`, TX's contract at `zesuImage` under its names and statements
since S31 (the text of `PreAt`, `OutcomeImageAt` and `PostAt` at `zesuImage`), and the end
theorems `tx_spec_of` (generic in the allocator contract; DTF calls it) and `tx_spec` (over the
proved allocator `Alloc.contract`): `tx_contract_of` at `zesuImage` (`image_sub`,
`Image/All.lean`), with the callees' contracts from their end theorems at `zesuImage`. The
non-vacuity witness of `Pre`.
-/

namespace ZesuExec.Fn.TX
open ZesuExec

section
variable (A : AllocContract zesuImage) (g : Params)

/-- Entry: `txAccessListArgsWellFormed` plus the owned resources of
`txAccessListEntryResources`. -/
def Pre (m : Machine) : Prop :=
  let res := m.reg 10; let ao := m.reg 11; let rest := m.reg 12; let sp := m.reg 2
  let inp := wordAt m rest; let len := (wordAt m (rest + 8)).toNat
  let fr := sp - BitVec.ofNat 64 stackBytes
  RodataLoaded zesuImage m ∧ StackOk m stackBytes ∧ RetAligned m ∧
  -- result (24 bytes, `↦ₘ?`)
  RamRange res 24 ∧ res.toNat % 8 = 0 ∧ Present m res 24 ∧
  -- allocator object `{ctx, alt_fl_alloc.vtable}`
  RamRange ao 16 ∧ ao.toNat % 8 = 0 ∧ (m.load ao 8).isSome ∧
  m.load (ao + 8) 8 = some (BitVec.ofNat 64 vtable) ∧
  -- `rest` = `{input pointer, input length}`
  RamRange rest 16 ∧ rest.toNat % 8 = 0 ∧ (m.load rest 8).isSome ∧ (m.load (rest + 8) 8).isSome ∧
  -- the input bytes, in the domain of the meaning
  InputArea inp len ∧ BytesAt m inp g.input ∧ g.input.length = len ∧ Domain g.input ∧
  -- the memcpy scratch word and the allocator state
  Present m scratch 8 ∧ A.Heap g.L m ∧
  -- `separateRanges` of the owned argument ranges, the stack and the scratch word
  Apart res 24 ao 16 ∧ Apart res 24 rest 16 ∧ Apart ao 16 rest 16 ∧
  Apart inp len res 24 ∧ Apart inp len ao 16 ∧ Apart inp len rest 16 ∧
  Apart fr stackBytes res 24 ∧ Apart fr stackBytes ao 16 ∧ Apart fr stackBytes rest 16 ∧
  Apart fr stackBytes inp len ∧
  Apart scratch 8 res 24 ∧ Apart scratch 8 ao 16 ∧ Apart scratch 8 rest 16 ∧
  Apart scratch 8 inp len ∧ Apart scratch 8 fr stackBytes ∧
  -- the owned ranges avoid the allocator's private memory
  (∀ a, InRange res 24 a ∨ InRange ao 16 a ∨ InRange rest 16 a ∨ InRange inp len a ∨
    InRange fr stackBytes a ∨ InRange scratch 8 a → ¬ A.Priv g.L a)

/-- The result and heap of an outcome class (`txAccessListResultImage`,
`txAccessListHeapImage`, `txAccessListReturnedHeap`). -/
def OutcomeImage (res : Word) (m' : Machine) : OutcomeClass → Prop
  | .ok entries =>
    ∃ (p : Word) (is : List EntryImage),
      m'.load res 8 = some p ∧ m'.load (res + 8) 8 = some (BitVec.ofNat 64 entries.length) ∧
      m'.load (res + 16) 2 = some 0 ∧
      is.length = entries.length ∧
      (entries ≠ [] → RamRange p (entrySize * entries.length)) ∧
      BytesAt m' p (entriesBytes entries is) ∧
      (∀ x ∈ List.zip entries is, x.2.padding.length = 4 ∧
        (x.1.keys ≠ [] → RamRange x.2.keysPtr (keySize * x.1.keys.length)) ∧
        BytesAt m' x.2.keysPtr x.1.keys.flatten) ∧
      ∃ L', L'.Perm (g.L ++ returnedBlocks p entries is) ∧ A.Heap L' m'
  | .invalidInput | .allocationFailure =>
    m'.load res 8 = some 0 ∧ m'.load (res + 8) 8 = some 0 ∧ m'.load (res + 16) 8 = some 3 ∧
    -- error paths leak what they allocated
    ∃ leaked : List (Word × Nat), (∀ b ∈ leaked, 0 < b.2 ∧ RamRange b.1 b.2) ∧
      ∃ L', L'.Perm (g.L ++ leaked) ∧ A.Heap L' m'

/-- Exit: `txAccessListExitResources` and `txAccessListAllows` without its Sail half. -/
def Post (m m' : Machine) : Prop :=
  let res := m.reg 10; let rest := m.reg 12; let sp := m.reg 2
  let inp := wordAt m rest; let len := wordAt m (rest + 8)
  Returns m m' ∧
  SameOutside (fun a => InRange res 24 a ∨ InRange rest 16 a ∨
    InRange (sp - BitVec.ofNat 64 stackBytes) stackBytes a ∨ InRange scratch 8 a ∨
    A.Priv g.L a) m m' ∧
  Present m' scratch 8 ∧
  ∃ (cls : OutcomeClass) (consumed : Nat),
    OutcomeAllowed g.input cls consumed ∧
    m'.load rest 8 = some (inp + BitVec.ofNat 64 consumed) ∧
    m'.load (rest + 8) 8 = some (len - BitVec.ofNat 64 consumed) ∧
    OutcomeImage A g res m' cls

end

/-- TX meets its contract for any allocator meeting `AllocContract` (DTF calls this). The
callees' contracts at `zesuImage` are their end theorems (their `Pre`/`Post` are the text of
`PreAt`/`PostAt` at `zesuImage`). -/
theorem tx_spec_of (A : AllocContract zesuImage) (g : Params) :
    Spec zesuImage entry bound (Pre A g) (Post A g) :=
  tx_contract_of zesuImage image_sub F0.f0_spec (fun A L items => F1.f1_spec_keep A L items)
    F2.f2_spec (fun A L items => F4.f4_spec_of A L items)
    (fun A L items => F5.f5_spec_of A L items) A g

/-- TX meets its contract over the proved allocator. -/
theorem tx_spec (g : Params) :
    Spec zesuImage entry bound (Pre Alloc.contract g) (Post Alloc.contract g) :=
  tx_spec_of Alloc.contract g

/--
info: 'ZesuExec.Fn.TX.tx_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tx_spec

/-! ## Non-vacuity -/

open ZesuExec.Fn

/-- The witness's own bytes: 704 stack bytes below `sp = ramAddr+0x1800`, the result at
`ramAddr+0x2000`, the allocator object `{0, vtable}` at `ramAddr+0x2020`, `rest` = `{ramAddr+0x2060, 1}` at
`ramAddr+0x2040`, the input `c0` (an empty access list) at `ramAddr+0x2060`, the scratch word. -/
def nvByte (a : Nat) : Option Nat :=
  if plat% ramAddr + 0x1540 ≤ a ∧ a < plat% ramAddr + 0x1800 then some 0
  else if plat% ramAddr + 0x2000 ≤ a ∧ a < plat% ramAddr + 0x2028 then some 0
  else if plat% ramAddr + 0x2028 ≤ a ∧ a < plat% ramAddr + 0x2030 then some ((vtable / 256 ^ (a - plat% ramAddr + 0x2028)) % 256)
  else if plat% ramAddr + 0x2040 ≤ a ∧ a < plat% ramAddr + 0x2048 then some ((plat% ramAddr + 0x2060 / 256 ^ (a - plat% ramAddr + 0x2040)) % 256)
  else if a = plat% ramAddr + 0x2048 then some 1
  else if plat% ramAddr + 0x2048 < a ∧ a < plat% ramAddr + 0x2050 then some 0
  else if a = plat% ramAddr + 0x2060 then some 0xc0
  else if Layout.extraParams ≤ a ∧ a < Layout.extraParams + 8 then some 0
  else none

def nvMachine (m0 : Machine) : Machine where
  regs := fun i => if i.val = 2 then plat% ramAddr + 0x1800 else if i.val = 1 then plat% romAddr
    else if i.val = 10 then plat% ramAddr + 0x2000 else if i.val = 11 then plat% ramAddr + 0x2020
    else if i.val = 12 then plat% ramAddr + 0x2040 else 0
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

theorem domain_c0 : Domain [0xc0] := by
  have hc : calls [0xc0] = [(outerCall, [0xc0])] := by decide
  have hd : F2.decode [0xc0] = .success true 1 0 := by decide
  refine ⟨?_, by rw [hd]; exact (by decide : 1 + 0 ≤ 2 ^ 30)⟩
  rw [hc]
  intro c hc'
  simp only [List.mem_singleton] at hc'
  subst hc'
  exact Or.inl (by decide)

/-- `Pre` is satisfiable (input `c0`) for any allocator whose heap predicate holds of some
machine with an empty block list and whose private memory lies above `ramAddr+0x3000` and away from
the scratch word. -/
theorem pre_of_heap (A : AllocContract zesuImage) (m0 : Machine) (h0 : A.Heap [] m0)
    (hP : ∀ a, A.Priv [] a → plat% ramAddr + 0x3000 ≤ a.toNat ∧
      ¬ (Layout.extraParams ≤ a.toNat ∧ a.toNat < Layout.extraParams + 8)) :
    ∃ m, Pre A ⟨[0xc0], []⟩ m := by
  have r1 : (nvMachine m0).reg 1 = plat% romAddr := rfl
  have r2 : (nvMachine m0).reg 2 = plat% ramAddr + 0x1800 := rfl
  have r10 : (nvMachine m0).reg 10 = plat% ramAddr + 0x2000 := rfl
  have r11 : (nvMachine m0).reg 11 = plat% ramAddr + 0x2020 := rfl
  have r12 : (nvMachine m0).reg 12 = plat% ramAddr + 0x2040 := rfl
  have hctx : (nvMachine m0).load plat% ramAddr + 0x2020 8 = some 0 := by
    rw [nv_load m0 _ 8 (by decide)]; decide
  have hvt : (nvMachine m0).load (plat% ramAddr + 0x2020 + 8) 8 = some (BitVec.ofNat 64 vtable) := by
    rw [nv_load m0 _ 8 (by decide)]; decide
  have hinp : (nvMachine m0).load plat% ramAddr + 0x2040 8 = some plat% ramAddr + 0x2060 := by
    rw [nv_load m0 _ 8 (by decide)]; decide
  have hlen : (nvMachine m0).load (plat% ramAddr + 0x2040 + 8) 8 = some 1 := by
    rw [nv_load m0 _ 8 (by decide)]; decide
  have winp : wordAt (nvMachine m0) plat% ramAddr + 0x2040 = plat% ramAddr + 0x2060 := by unfold wordAt; rw [hinp]; rfl
  have wlen : wordAt (nvMachine m0) (plat% ramAddr + 0x2040 + 8) = 1 := by unfold wordAt; rw [hlen]; rfl
  have hbyte : (nvMachine m0).mem plat% ramAddr + 0x2060 = some 0xc0 := by
    rw [nv_mem m0 _ (by decide)]; decide
  refine ⟨nvMachine m0, ?_⟩
  simp only [Pre, r2, r10, r11, r12, winp, wlen]
  refine ⟨?_, ⟨by rw [r2]; decide, by rw [r2]; decide, by rw [r2]; decide, ?_⟩,
    by unfold RetAligned; rw [r1]; decide,
    by unfold RamRange; decide, by decide, nv_present m0 _ 24 (by decide),
    by unfold RamRange; decide, by decide, by rw [hctx]; rfl, hvt,
    by unfold RamRange; decide, by decide, by rw [hinp]; rfl, by rw [hlen]; rfl,
    Or.inr (by unfold RamRange; decide), ?_, rfl, domain_c0,
    nv_present m0 _ 8 (by decide), ?_,
    by unfold Apart; decide, by unfold Apart; decide, by unfold Apart; decide,
    by unfold Apart; decide, by unfold Apart; decide, by unfold Apart; decide,
    by unfold Apart; decide, by unfold Apart; decide, by unfold Apart; decide,
    by unfold Apart; decide, by unfold Apart; decide, by unfold Apart; decide,
    by unfold Apart; decide, by unfold Apart; decide, by unfold Apart; decide, ?_⟩
  · intro a b h
    have ha : a < 2 ^ 64 := by
      have := zesu_rodata_range h; unfold Layout.rodataHi at this; omega
    simp [nvMachine, Nat.mod_eq_of_lt ha, h]
  · rw [r2]
    refine nv_present m0 _ stackBytes fun t ht => ?_
    have e : ((plat% ramAddr + 0x1800 : Word) - BitVec.ofNat 64 stackBytes + BitVec.ofNat 64 t).toNat =
        plat% ramAddr + 0x1540 + t := by
      have hs : (plat% ramAddr + 0x1800 : Word).toNat = plat% ramAddr + 0x1800 := by decide
      simp only [stackBytes] at ht ⊢
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hs]
      omega
    rw [e]; simp only [nvByte, stackBytes] at ht ⊢; rw [if_pos (by omega)]; rfl
  · intro i hi
    have : i = 0 := by simpa using hi
    subst this
    simpa using hbyte
  · refine A.heap_frame [] m0 _ h0 (fun a ha => ?_) (by simp)
    obtain ⟨h1, h2⟩ := hP a ha
    have hro : zesuImage.rodataByte? a.toNat = none := by
      cases hq : zesuImage.rodataByte? a.toNat with
      | none => rfl
      | some b => have := zesu_rodata_range hq; unfold Layout.rodataHi at this; omega
    have hnv : nvByte a.toNat = none := by
      simp only [Layout.extraParams] at h2
      simp only [nvByte, Layout.extraParams]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h2]
    simp [nvMachine, hro, hnv]
  · intro a h ha
    obtain ⟨h1, h2⟩ := hP a ha
    have e1 : ((plat% ramAddr + 0x1800 : Word) - BitVec.ofNat 64 stackBytes).toNat = plat% ramAddr + 0x1540 := by decide
    have e2 : (BitVec.ofNat 64 Layout.extraParams).toNat = Layout.extraParams := by decide
    have e3 : (plat% ramAddr + 0x2000 : Word).toNat = plat% ramAddr + 0x2000 := by decide
    have e4 : (plat% ramAddr + 0x2020 : Word).toNat = plat% ramAddr + 0x2020 := by decide
    have e5 : (plat% ramAddr + 0x2040 : Word).toNat = plat% ramAddr + 0x2040 := by decide
    have e6 : (plat% ramAddr + 0x2060 : Word).toNat = plat% ramAddr + 0x2060 := by decide
    have e7 : (1 : Word).toNat = 1 := by decide
    simp only [InRange, scratch, e1, e2, e3, e4, e5, e6, e7] at h
    simp only [Layout.extraParams, stackBytes] at h h2
    omega

/-- Contract rule (a): a concrete machine (the witness over `Alloc.initM`, input `c0`) satisfies
`Pre` of the proved allocator. -/
theorem pre_nonvacuous : ∃ m, Pre Alloc.contract ⟨[0xc0], []⟩ m :=
  pre_of_heap Alloc.contract Alloc.initM Alloc.contract_init fun a ha => by
    have := Alloc.contract_priv_nil ha
    unfold Alloc.Arena Alloc.flBase Alloc.posAddr Alloc.heapTop at this
    unfold Layout.extraParams; omega

end ZesuExec.Fn.TX
