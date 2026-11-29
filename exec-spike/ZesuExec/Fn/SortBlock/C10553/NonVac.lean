import ZesuExec.Fn.SortBlock.C10553.Runs

/-!
# `sort.block.block__anon_10553`: non-vacuity of `Pre` (contract rule (a))

A concrete machine satisfying `Pre cfg` (with the copy's `KeysDistinct`, the flag is set): two
elements at `0xa0020000` whose `address` keys differ (all zero, and `01` then zeros), `sp =
0xa0010000` (the 55008 stack bytes below it present), `ra = 0x80000000`, the image's rodata and
the RAM `[0xa0000000, 0xa0030000)` (which holds the scratch word `0xa0000f00`) present, nothing
else.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Machine ZesuExec.Sym

/-- The witness RAM. -/
def wRam (a : Nat) : Bool := 0xa0000000 ≤ a && a < 0xa0030000

/-- The witness RAM's bytes: element 1's key starts with `01`, zero elsewhere. -/
def wByte (n : Nat) : Byte := if n = 0xa0020000 + 104 + 80 then 1 else 0

/-- `sp = 0xa0010000`, `ra = 0x80000000`, `a0 = 0xa0020000`, `a1 = 2`. -/
def witness : Machine where
  regs := fun i =>
    if i.val = 2 then w 0xa0010000 else if i.val = 1 then w 0x80000000
    else if i.val = 10 then w 0xa0020000 else if i.val = 11 then w 2 else 0
  pc := w entry
  mem := fun x =>
    match zesuImage.rodataByte? x.toNat with
    | some b => some (BitVec.ofNat 8 b)
    | none => if wRam x.toNat then some (wByte x.toNat) else none

theorem witness_ram {x : Word} (h : wRam x.toNat = true) : witness.mem x = some (wByte x.toNat) := by
  have hlo : 0xa0000000 ≤ x.toNat := by simp [wRam] at h; omega
  have hro : zesuImage.rodataByte? x.toNat = none := by
    cases h' : zesuImage.rodataByte? x.toNat with
    | none => rfl
    | some b => have := zesu_rodata_range h'; unfold Layout.rodataHi at this; omega
  simp only [witness, hro, h, if_true]

theorem witness_at {base j : Nat} (h1 : 0xa0000000 ≤ base) (h2 : base + j < 0xa0030000) :
    witness.mem (w base + w j) = some (wByte (base + j)) := by
  have e : (w base + w j).toNat = base + j := by
    rw [toNat_add_ofNat (by simp; omega)]; simp; omega
  rw [witness_ram (by rw [e]; simp [wRam]; omega), e]

theorem witness_some {base j : Nat} (h1 : 0xa0000000 ≤ base) (h2 : base + j < 0xa0030000) :
    (witness.mem (w base + w j)).isSome := by rw [witness_at h1 h2]; rfl

/-- The witness's two elements. -/
theorem witness_elems : elems cfg witness (ptr witness) (len witness) =
    [(List.range 104).map fun o => wByte (0xa0020000 + o),
     (List.range 104).map fun o => wByte (0xa0020000 + 104 + o)] := by
  have hl : len witness = 2 := rfl
  have hp : ptr witness = w 0xa0020000 := rfl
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

/-- Contract rule (a): `Pre` (with `KeysDistinct`) holds of a concrete machine. -/
theorem pre_nonvacuous : ∃ m, Pre cfg m := by
  refine ⟨witness, ?_⟩
  have r1 : witness.reg 1 = w 0x80000000 := rfl
  have r2 : witness.reg 2 = w 0xa0010000 := rfl
  have hp : ptr witness = w 0xa0020000 := rfl
  have hl : len witness = 2 := rfl
  have hE : cfg.E = 104 := rfl
  have hst : cfg.stack = 55008 := rfl
  have hlow : low cfg witness = w 0xa0002920 := by unfold low; rw [r2, hst]; decide
  refine ⟨fun x b h => ?_, ⟨by rw [r2]; decide, by rw [r2, hst]; decide, by rw [r2]; decide,
    fun j hj => ?_⟩, by unfold RetAligned; rw [r1]; decide, by rw [hE, hl]; decide,
    by rw [hp, hE, hl]; decide, fun j hj => ?_, ?_, ⟨fun j hj => ?_, ?_, ?_⟩, fun _ => ?_⟩
  · have hx : x < 2 ^ 64 := by
      have := zesu_rodata_range h; unfold Layout.rodataHi at this; omega
    simp [witness, Nat.mod_eq_of_lt hx, h]
  · rw [r2, hst]
    have : w 0xa0010000 - BitVec.ofNat 64 55008 = w 0xa0002920 := by decide
    rw [this]; exact witness_some (by omega) (by rw [hst] at hj; omega)
  · rw [hp]; rw [hE, hl] at hj; exact witness_some (by omega) (by omega)
  · unfold Disjoint; rw [hp, hlow, hE, hl, hst]; decide
  · unfold scratch; exact witness_some (by unfold Layout.extraParams; omega)
      (by unfold Layout.extraParams; omega)
  · unfold Disjoint scratch; rw [hp, hE, hl]; decide
  · unfold Disjoint scratch; rw [hlow, hst]; decide
  · unfold KeysDistinct; rw [witness_elems]; decide

end ZesuExec.Fn.SortBlock.C10553
