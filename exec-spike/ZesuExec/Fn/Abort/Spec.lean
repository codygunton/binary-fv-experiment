import ZesuExec.Fn.Common
import ZesuExec.Image.Names
import ZesuExec.Platform

/-!
# `zisk_host.zkvm_abort` (`zisk_host.zkvm_abort+0x0`, 7 instructions): contract

`zkvm_abort` (`guest/zisk/src/zisk_host.zig:32-38`, the abort hook of zesu's panic handler) is
`li a7, 93; li a0, 1; ecall`, the exit `ecall` ZisK's `_start` also uses
(`ziskos/entrypoint/src/lib.rs:398-400`). The compiled code (read from the binary,
`zesuImage`'s `fn_zkvm_abort`) first builds a 16-byte frame: `c.addi sp, -16`,
`c.sdsp ra, 8(sp)`, `c.sdsp s0, 0(sp)`, `c.addi4spn s0, sp, 16`, then `addi a7, x0, 93`,
`c.li a0, 1` and the `ecall` at `+0xe` (`≡ 2 mod 4`). Six steps reach the `ecall`, where the
machine has no transition (`next = none`) and `ziskExit` publishes the output.

`Pre`: the 16 bytes below `sp` are present RAM (`StackOk`).
`Post`: the machine stopped at the exit `ecall` with `a7 = 93` (`CAUSE_EXIT`) and exit code
`a0 = 1`; memory changed only in the frame; the public output is the 256 bytes at
`OUTPUT_ADDR` of that state.
-/

namespace ZesuExec.Fn.Abort
open ZesuExec ZesuExec.Fn

def entry : Nat := addr% zisk_host.zkvm_abort
/-- Six instructions run before the `ecall`. -/
def bound : Nat := 6
/-- The exit `ecall`. -/
def ecallPc : Nat := addr% zisk_host.zkvm_abort + 0xe

def Pre (m : Machine) : Prop := StackOk m 16

def Post (m m' : Machine) : Prop :=
  m'.pc.toNat = ecallPc ∧ next zesuImage m' = none ∧
    m'.reg 17 = BitVec.ofNat 64 Zisk.causeExit ∧ m'.reg 10 = 1 ∧
    SameOutside (InRange (m.reg 2 - 16) 16) m m' ∧
    ziskExit zesuImage m' = Machine.readBytes m'.mem Zisk.outputAddr 256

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
