import ZesuExec.Fn.Abort.Addr
import ZesuExec.Fn.Base
import ZesuExec.Platform

/-!
# `zisk_host.zkvm_abort` (`zkvm_abort+0x0`, 7 instructions): contract

`zkvm_abort` (`guest/zisk/src/zisk_host.zig:32-38`, the abort hook of zesu's panic handler) is
`li a7, 93; li a0, 1; ecall`, the exit `ecall` ZisK's `_start` also uses
(`ziskos/entrypoint/src/lib.rs:398-400`). The compiled code (read from the binary,
`zesuImage`'s `fn_zkvm_abort`) first builds a 16-byte frame: `c.addi sp, -16`,
`c.sdsp ra, 8(sp)`, `c.sdsp s0, 0(sp)`, `c.addi4spn s0, sp, 16`, then `addi a7, x0, 93`,
`c.li a0, 1` and the `ecall` at `+0xe` (`≡ 2 mod 4`). Six steps reach the `ecall`, where the
machine has no transition (`next = none`) and `ziskExit` publishes the output.

`Pre`: the 16 bytes below `sp` are present RAM (`StackOk`).
`PostAt img`: the machine stopped at the exit `ecall` with `a7 = 93` (`CAUSE_EXIT`) and exit code
`a0 = 1`; memory changed only in the frame; the public output is the 256 bytes at
`OUTPUT_ADDR` of that state.

The contract is stated over any image `img` (programme plan S38.5); `Final.lean` states it at
`zesuImage` (`Post`, `abort_spec`).
-/

namespace ZesuExec.Fn.Abort
open ZesuExec ZesuExec.Fn

def entry : Nat := addr% zkvm_abort
/-- Six instructions run before the `ecall`. -/
def bound : Nat := 6
/-- The exit `ecall`. -/
def ecallPc : Nat := addr% zkvm_abort + 0xe

def Pre (m : Machine) : Prop := StackOk m 16

def PostAt (img : Image) (m m' : Machine) : Prop :=
  m'.pc.toNat = ecallPc ∧ next img m' = none ∧
    m'.reg 17 = BitVec.ofNat 64 Zisk.causeExit ∧ m'.reg 10 = 1 ∧
    SameOutside (InRange (m.reg 2 - 16) 16) m m' ∧
    ziskExit img m' = Machine.readBytes m'.mem Zisk.outputAddr 256

/-- `zkvm_abort`'s contract over the image `img`. -/
def Contract (img : Image) : Prop := Spec img entry bound Pre (PostAt img)

end ZesuExec.Fn.Abort
