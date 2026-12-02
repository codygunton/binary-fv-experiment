import ZesuExec.Fn.AeLessThan.ProofOf
import ZesuExec.Fn.Rotate.Spec
import ZesuExec.Image.All
import ZesuExec.Fn.Common
import ZesuExec.Sail.Run
import ZesuExec.Platform

/-!
# `buildAccessedEntries…lt` at the global image: `ae_spec`, `ae_sail`

`Pre`, the precondition of the end theorems at `zesuImage` (`PreAt zesuImage`, written out: the
statements keep their form), and the end theorems under their names and statements:
`ae_spec_of` at `zesuImage` (`image_sub`, `Image/All.lean`); `sail_reaches` lifts it to the Sail
model. The non-vacuity witness of `Pre` (programme plan S38.4).
-/

namespace ZesuExec.Fn.AeLessThan
open ZesuExec ZesuExec.Fn ZesuExec.Sym ZesuExec.SailLink

attribute [local instance high] frame._proof_1 in
/-- The old text of `Pre`. Its register literals (`10 : Fin 32`) take `NeZero 32` from
`frame._proof_1`, the proof `Spec.lean` abstracted first, as the old `Pre` in `Spec.lean` did, so
the elaborated value (and the `pre` hash) is the old one (D-S38.5-Ae g). -/
def Pre (m : Machine) : Prop :=
  RodataLoaded zesuImage m ∧ StackOk m fs ∧ RetAligned m ∧
  FieldOk m (m.reg 10) ∧ FieldOk m (m.reg 11) ∧
  Disjoint (m.reg 10 + w off, klen) (m.reg 11 + w off, klen) ∧
  Disjoint (m.reg 10 + w off, klen) (frame m, fs) ∧
  Disjoint (m.reg 11 + w off, klen) (frame m, fs)

theorem ae_spec : Spec zesuImage entry bound Pre Post := ae_spec_of zesuImage image_sub

theorem ae_sail {m : Machine} {s : BinaryFv.RiscV.State} (h : Rel zesuImage m s)
    (hpc : m.pc.toNat = entry) (hpre : Pre m) :
    SailReaches zesuImage bound (fun s' => ∃ m', Rel zesuImage m' s' ∧ Post m m') s :=
  sail_reaches h (ae_spec m hpc hpre)

/-! ## Contract rule (a): a machine satisfying `Pre` -/

/-- `sp = ramAddr+0x1000`, `ra = romAddr+0x0`, `a0 = ramAddr+0x2000`, `a1 = ramAddr+0x3000`; the image's
rodata and the RAM `[ramAddr+0x0, ramAddr+0x10000)` present (zero), nothing else. -/
def witness : Machine where
  regs := fun i =>
    if i.val = 2 then w plat% ramAddr + 0x1000 else if i.val = 1 then w plat% romAddr
    else if i.val = 10 then w plat% ramAddr + 0x2000 else if i.val = 11 then w plat% ramAddr + 0x3000 else 0
  pc := w entry
  mem := fun x =>
    match zesuImage.rodataByte? x.toNat with
    | some b => some (BitVec.ofNat 8 b)
    | none => if Rotate.witnessRam x.toNat then some 0 else none

theorem witness_some {base j : Nat} (h1 : plat% ramAddr ≤ base) (h2 : base + j < plat% ramAddr + 0x10000) :
    (witness.mem (w base + w j)).isSome := by
  have e : (w base + w j).toNat = base + j := by
    rw [toNat_add_ofNat (by simp; omega)]; simp; omega
  have hro : zesuImage.rodataByte? (w base + w j).toNat = none := by
    cases h' : zesuImage.rodataByte? (w base + w j).toNat with
    | none => rfl
    | some b => have := zesu_rodata_range h'; unfold Layout.rodataHi at this; omega
  have hr : Rotate.witnessRam (w base + w j).toNat = true := by
    rw [e]; simp [Rotate.witnessRam]; omega
  simp only [witness, hro, hr, if_true, Option.isSome_some]

theorem pre_nonvacuous : ∃ m, Pre m := by
  refine ⟨witness, ?_⟩
  have r1 : witness.reg 1 = w plat% romAddr := rfl
  have r2 : witness.reg 2 = w plat% ramAddr + 0x1000 := rfl
  have r10 : witness.reg 10 = w plat% ramAddr + 0x2000 := rfl
  have r11 : witness.reg 11 = w plat% ramAddr + 0x3000 := rfl
  have hfr : frame witness = w plat% ramAddr + 0xf30 := by unfold frame; rw [r2]; decide
  refine ⟨fun x b h => ?_, ⟨by rw [r2]; decide, by rw [r2]; decide, by rw [r2]; decide,
    fun j hj => ?_⟩, by unfold RetAligned; rw [r1]; decide,
    ⟨by rw [r10]; decide, fun j hj => ?_⟩, ⟨by rw [r11]; decide, fun j hj => ?_⟩,
    by unfold Disjoint; rw [r10, r11]; decide, by unfold Disjoint; rw [r10, hfr]; decide,
    by unfold Disjoint; rw [r11, hfr]; decide⟩
  · have hx : x < 2 ^ 64 := by
      have := zesu_rodata_range h; unfold Layout.rodataHi at this; omega
    simp [witness, Nat.mod_eq_of_lt hx, h]
  · rw [r2, show w plat% ramAddr + 0x1000 - BitVec.ofNat 64 fs = w plat% ramAddr + 0xf30 by decide]
    exact witness_some (by omega) (by unfold fs at hj; omega)
  · rw [r10, show w plat% ramAddr + 0x2000 + w off = w plat% ramAddr + 0x2004 by decide]
    exact witness_some (by omega) (by unfold klen at hj; omega)
  · rw [r11, show w plat% ramAddr + 0x3000 + w off = w plat% ramAddr + 0x3004 by decide]
    exact witness_some (by omega) (by unfold klen at hj; omega)

end ZesuExec.Fn.AeLessThan
