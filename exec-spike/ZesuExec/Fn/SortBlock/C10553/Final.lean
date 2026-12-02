import ZesuExec.Fn.SortBlock.C10553.Proof
import ZesuExec.Fn.SortBlock.Final
import ZesuExec.Sail.Run
import ZesuExec.Platform

/-!
# `sort.block.block__anon_10553` at the global image: `b10553_spec`, `b10553_sail`, non-vacuity

The end theorems under their names and statements since S28: `b10553_spec_of` at `zesuImage`
(`imageC_sub`, `ctx_holds`, `Fn/SortBlock/Final.lean`); `sail_reaches` lifts it to the Sail
model. The precondition is `SortBlock.Pre cfg` (`PreAt cfg zesuImage`, with `KeysDistinct`: the
flag is set); the postcondition is written out (it is `Post cfg`): a return, memory changed only
in the items, the stack and the scratch word, and the items a sorted permutation of the entry's
(`SortedPerm`, the model) by the entries' 20-byte addresses (`BaLessThan.key`).

Non-vacuity (contract rule (a)): a concrete machine satisfying `Pre cfg`: two elements at
`ramAddr+0x20000` whose `address` keys differ (all zero, and `01` then zeros), `sp =
ramAddr+0x10000` (the 55008 stack bytes below it present), `ra = romAddr+0x0`, the image's rodata, the
RAM `[ramAddr+0x0, ramAddr+0x30000)` and the scratch word `[extraParamsAddr, +8)` present (zero),
nothing else.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Machine ZesuExec.Sym ZesuExec.Vc ZesuExec.SailLink

theorem b10553_spec : Spec zesuImage entry bound (SortBlock.Pre cfg)
    (fun m m' => Returns m m' ∧ SameOutside (Writes cfg m) m m' ∧
      SortedPerm cfg.key (elems cfg m (ptr m) (len m)) (elems cfg m' (ptr m) (len m))) :=
  b10553_spec_of zesuImage imageC_sub ctx_holds

theorem b10553_sail {m : Machine} {s : BinaryFv.RiscV.State} (h : Rel zesuImage m s)
    (hpc : m.pc.toNat = entry) (hpre : SortBlock.Pre cfg m) :
    SailReaches zesuImage bound (fun s' => ∃ m', Rel zesuImage m' s' ∧
      (Returns m m' ∧ SameOutside (Writes cfg m) m m' ∧
        SortedPerm cfg.key (elems cfg m (ptr m) (len m)) (elems cfg m' (ptr m) (len m)))) s :=
  sail_reaches h (b10553_spec m hpc hpre)

/-! ## Non-vacuity: a machine satisfying `Pre` -/

/-- The witness RAM: a window and the `memcpy` staging word. -/
def wRam (a : Nat) : Bool :=
  plat% ramAddr ≤ a && a < plat% ramAddr + 0x30000 ||
    plat% extraParamsAddr ≤ a && a < plat% extraParamsAddr + 0x8

/-- The witness RAM's bytes: element 1's key starts with `01`, zero elsewhere. -/
def wByte (n : Nat) : Byte := if n = plat% ramAddr + 0x20000 + 104 + 80 then 1 else 0

/-- `sp = ramAddr+0x10000`, `ra = romAddr+0x0`, `a0 = ramAddr+0x20000`, `a1 = 2`. -/
def witness : Machine where
  regs := fun i =>
    if i.val = 2 then w plat% ramAddr + 0x10000 else if i.val = 1 then w plat% romAddr
    else if i.val = 10 then w plat% ramAddr + 0x20000 else if i.val = 11 then w 2 else 0
  pc := w entry
  mem := fun x =>
    match zesuImage.rodataByte? x.toNat with
    | some b => some (BitVec.ofNat 8 b)
    | none => if wRam x.toNat then some (wByte x.toNat) else none

theorem witness_ram {x : Word} (h : wRam x.toNat = true) : witness.mem x = some (wByte x.toNat) := by
  have hlo : plat% ramAddr ≤ x.toNat := by simp [wRam] at h; omega
  have hro : zesuImage.rodataByte? x.toNat = none := by
    cases h' : zesuImage.rodataByte? x.toNat with
    | none => rfl
    | some b => have := zesu_rodata_range h'; unfold Layout.rodataHi at this; omega
  simp only [witness, hro, h, if_true]

theorem witness_at {base j : Nat} (h1 : plat% ramAddr ≤ base) (h2 : base + j < plat% ramAddr + 0x30000) :
    witness.mem (w base + w j) = some (wByte (base + j)) := by
  have e : (w base + w j).toNat = base + j := by
    rw [toNat_add_ofNat (by simp; omega)]; simp; omega
  rw [witness_ram (by rw [e]; simp [wRam]; omega), e]

theorem witness_some {base j : Nat} (h1 : plat% ramAddr ≤ base) (h2 : base + j < plat% ramAddr + 0x30000) :
    (witness.mem (w base + w j)).isSome := by rw [witness_at h1 h2]; rfl

/-- The witness's two elements. -/
theorem witness_elems : elems cfg witness (ptr witness) (len witness) =
    [(List.range 104).map fun o => wByte (plat% ramAddr + 0x20000 + o),
     (List.range 104).map fun o => wByte (plat% ramAddr + 0x20000 + 104 + o)] := by
  have hl : len witness = 2 := rfl
  have hp : ptr witness = w plat% ramAddr + 0x20000 := rfl
  rw [hl, hp]
  have hE : cfg.E = 104 := rfl
  unfold elems
  rw [show List.range 2 = [0, 1] from rfl]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  unfold elem
  rw [hE]
  refine ⟨List.map_congr_left fun o ho => ?_, List.map_congr_left fun o ho => ?_⟩ <;>
    simp only [List.mem_range] at ho
  · rw [witness_at (by omega) (by omega)]; simp
  · rw [witness_at (by omega) (by omega)]; simp only [Option.getD_some, Nat.mul_one]
    congr 1; omega

theorem witness_scratch {j : Nat} (hj : j < 8) :
    (witness.mem (w Layout.extraParams + w j)).isSome := by
  have e : (w Layout.extraParams + w j).toNat = Layout.extraParams + j := by
    unfold Layout.extraParams; rw [toNat_add_ofNat (by simp; omega)]; simp
  rw [witness_ram (by rw [e]; unfold Layout.extraParams; simp [wRam]; omega)]; rfl

/-- Contract rule (a): `Pre` (with `KeysDistinct`) holds of a concrete machine. -/
theorem pre_nonvacuous : ∃ m, SortBlock.Pre cfg m := by
  refine ⟨witness, ?_⟩
  have r1 : witness.reg 1 = w plat% romAddr := rfl
  have r2 : witness.reg 2 = w plat% ramAddr + 0x10000 := rfl
  have hp : ptr witness = w plat% ramAddr + 0x20000 := rfl
  have hl : len witness = 2 := rfl
  have hE : cfg.E = 104 := rfl
  have hst : cfg.stack = 55008 := rfl
  have hlow : low cfg witness = w plat% ramAddr + 0x2920 := by unfold low; rw [r2, hst]; decide
  refine ⟨fun x b h => ?_, ⟨by rw [r2]; decide, by rw [r2, hst]; decide, by rw [r2]; decide,
    fun j hj => ?_⟩, by unfold RetAligned; rw [r1]; decide, by rw [hE, hl]; decide,
    by rw [hp, hE, hl]; decide, fun j hj => ?_, ?_, ⟨fun j hj => ?_, ?_, ?_⟩, fun _ => ?_⟩
  · have hx : x < 2 ^ 64 := by
      have := zesu_rodata_range h; unfold Layout.rodataHi at this; omega
    simp [witness, Nat.mod_eq_of_lt hx, h]
  · rw [r2, hst]
    have : w plat% ramAddr + 0x10000 - BitVec.ofNat 64 55008 = w plat% ramAddr + 0x2920 := by decide
    rw [this]; exact witness_some (by omega) (by rw [hst] at hj; omega)
  · rw [hp]; rw [hE, hl] at hj; exact witness_some (by omega) (by omega)
  · unfold Disjoint; rw [hp, hlow, hE, hl, hst]; decide
  · unfold scratch; exact witness_scratch hj
  · unfold Disjoint scratch; rw [hp, hE, hl]; decide
  · unfold Disjoint scratch; rw [hlow, hst]; decide
  · unfold KeysDistinct; rw [witness_elems]; decide

end ZesuExec.Fn.SortBlock.C10553
