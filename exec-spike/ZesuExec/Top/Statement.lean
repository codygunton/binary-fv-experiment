import ZesuExec.Fn.GuestMain.Spec
import ZesuExec.Sail.Run

/-!
# The top-level statement (plan S35 step 3)

`ZesuCorrect P`: from the reset state the entry chain uses (S19, `Fn/Entry`), the Sail RISC-V
model (`sail-riscv-lean`, through `SailLink.Rel` and `SailReaches`, the link every `*_sail`
theorem uses) running the pinned ELF reaches, for every input, a state in which the guest has
published what EVM-Sail's block-level semantics says about that input
(`GuestMain.expected`, `Fn/GuestMain/Model.lean`).

* The reset state (`ZiskStart inp`): the entry chain's `StartPre` (ZisK's boot registers and
  `marchid`, RAM present, the ELF's writable sections loaded), the ELF's rodata loaded (ZisK's
  ROM read sections), and the input `inp` at ZisK's input address (`GuestMain.InputAt`, model
  M14), with `pc` at `_start` (`Entry.entry`).
* The end (`Outcome`): `guestMain` has returned into `root.main` (`Entry.mainRet`) with success
  and the output region holds `expected P inp`; or, only when the run does not fit ZisK's memory
  (`¬ P.fits inp`), it has returned an error or stopped at the exit `ecall` with `a0 = 1`.
  `root.main`'s tail and the exit `ecall` that publishes the output (`ziskExit`) are not part of
  the statement (S19).
* `P : GuestMain.Params` holds the models EVM-Sail lacks and that are not written yet, and the
  accelerator oracle with its agreement hypothesis (`MEANING.md`, findings 2 and 4; plan S35
  contingency). The statement is a `Prop` for each such record; it is not proved.

The level is that of `MEANING.md`: the execution side is EVM-Sail's `verify_stateless_payload`
(`sailAccepts`); the envelope (v0.8.4 input decode M1, request root M2, output M3, ZisK I/O M14)
and the EIP-7934 limit (M12) are models.
-/

namespace ZesuExec.Top
open ZesuExec ZesuExec.Machine ZesuExec.SailLink ZesuExec.Fn.Entry ZesuExec.Fn.GuestMain

/-- The reset state with input `inp`: ZisK's start-up state for the ELF, its rodata, the input. -/
def ZiskStart (inp : List Byte) (m : Machine) : Prop :=
  StartPre m ∧ RodataLoaded zesuImage m ∧ InputAt inp m

/-- The end state `m'` of a run from `m0` on input `inp`. -/
def Outcome (P : Params) (inp : List Byte) (m0 m' : Machine) : Prop :=
  (m'.pc = BitVec.ofNat 64 mainRet ∧ OkCode m' ∧ Published (expected P inp) m0 m') ∨
  (¬ P.fits inp ∧ ((m'.pc = BitVec.ofNat 64 mainRet ∧ ¬ OkCode m') ∨ Aborted m'))

/-- Zesu is correct relative to the models `P`: for every input, the Sail model from the reset
state reaches, within some number of instructions, the outcome `expected P inp` prescribes. -/
def ZesuCorrect (P : Params) : Prop :=
  ∀ (inp : List Byte) (m : Machine) (s : BinaryFv.RiscV.State),
    Rel zesuImage m s → m.pc.toNat = entry → ZiskStart inp m →
    ∃ B, SailReaches zesuImage B (fun s' => ∃ m', Rel zesuImage m' s' ∧ Outcome P inp m m') s

end ZesuExec.Top
