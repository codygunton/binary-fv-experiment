import ZesuExec.Fn.Abort.Proof
import ZesuExec.Image.All
import ZesuExec.Fn.Common
import ZesuExec.Sail.Run

/-!
# `zisk_host.zkvm_abort` at the global image (programme plan S38.5)

`Post` and `abort_spec`, the end theorem at `zesuImage` under its name and statement since S31:
`abort_spec_of` at `zesuImage` (`image_sub`, `Image/All.lean`; the `ecall`'s two parcels by kernel
`decide`). `abort_sail` lifts it to the Sail model. The non-vacuity witness of `Pre`.
-/

namespace ZesuExec.Fn.Abort
open ZesuExec ZesuExec.Fn ZesuExec.SailLink

def Post (m m' : Machine) : Prop :=
  m'.pc.toNat = ecallPc ∧ next zesuImage m' = none ∧
    m'.reg 17 = BitVec.ofNat 64 Zisk.causeExit ∧ m'.reg 10 = 1 ∧
    SameOutside (InRange (m.reg 2 - 16) 16) m m' ∧
    ziskExit zesuImage m' = Machine.readBytes m'.mem Zisk.outputAddr 256

theorem abort_spec : Spec zesuImage entry bound Pre Post :=
  abort_spec_of zesuImage image_sub (by decide +kernel) (by decide +kernel)

theorem abort_sail {m : Machine} {s : BinaryFv.RiscV.State} (h : Rel zesuImage m s)
    (hpc : m.pc.toNat = entry) (hpre : Pre m) :
    SailReaches zesuImage bound (fun s' => ∃ m', Rel zesuImage m' s' ∧ Post m m') s :=
  sail_reaches h (abort_spec m hpc hpre)

/-- A machine satisfying `Pre`: `sp = ramAddr+0x1000`, the 16 bytes below it zero, nothing else. -/
def witness : Machine where
  regs := fun i => if i.val = 2 then plat% ramAddr + 0x1000 else 0
  pc := BitVec.ofNat 64 entry
  mem := fun a =>
    if plat% ramAddr + 0xff0 ≤ a.toNat ∧ a.toNat < plat% ramAddr + 0x1000 then some 0 else none

/-- Contract rule (a). -/
theorem pre_nonvacuous : ∃ m, Pre m := by
  refine ⟨witness, by decide, by decide, by decide, fun j hj => ?_⟩
  have hr : witness.reg 2 = plat% ramAddr + 0x1000 := rfl
  have ha : ((plat% ramAddr + 0x1000 : Word) - BitVec.ofNat 64 16 + BitVec.ofNat 64 j).toNat =
      plat% ramAddr + 0xff0 + j := by
    simp [BitVec.toNat_add]; omega
  rw [hr]
  simp only [witness]
  rw [ha]
  simp; omega

end ZesuExec.Fn.Abort
