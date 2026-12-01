import ZesuExec.Fn.Abort.Spec
import ZesuExec.Fn.Abort.SnapData

/-!
# `zkvm_abort`: `Post` on emulator snapshots (contract rule (b))

`abortOk` on an `ESnap` (`Fn/EmuSnap.lean`) of `tools/svc_test.py --snap-out --check
fn-zkvm_abort`: the real function run by `ziskemu` until its exit `ecall`. The one window is the
256 bytes at `OUTPUT_ADDR`, at entry and as the `ecall` published them; no register and no return
is observed (`regs1 = []`, `pc1 = 0`). Checked: the published output is the entry window except
in the frame `[sp-16, sp)`: the `SameOutside` and `ziskExit` clauses of `Post` on the bytes the
emulator shows. A return would have overwritten the window's first and last 8 bytes
(`RETURNED` in the harness), which a 16-byte frame cannot both cover.
-/

namespace ZesuExec.Fn.Abort
open ZesuExec.Fn.Emu

def abortOk (s : ESnap) : Bool :=
  s.regs1.isEmpty && s.pc1 == 0 && s.wins.length == 1 &&
    s.wins.all (fun w => w.1 == Zisk.outputAddr && w.2.1.length == 256) &&
    keepsB s (inR (s.r0 2 - 16) 16)

/-- Contract rule (b): `Post` holds on the emulator snapshots `test/snapshots/emu/fn-zkvm_abort`
(`tools/svc_test.py --snap-out`), evaluated by `decide`. -/
theorem post_snapshot : snaps.all abortOk = true := by decide +kernel

end ZesuExec.Fn.Abort
