import ZesuExec.Fn.Sha256.Final
import ZesuExec.Sail.Run

/-! # `zkvm_sha256` at the Sail level: `sail_reaches` applied to `sha256_spec` -/

namespace ZesuExec.Fn.Sha256
open ZesuExec ZesuExec.Machine ZesuExec.Fn ZesuExec.SailLink

theorem sha256_sail {m : Machine} {s : BinaryFv.RiscV.State} (h : Rel zesuImage m s)
    (hpc : m.pc.toNat = entry) (hpre : Pre m) :
    SailReaches zesuImage (bound (m.reg 11).toNat)
      (fun s' => ∃ m', Rel zesuImage m' s' ∧ Post m m') s :=
  sail_reaches h (sha256_spec _ m hpc ⟨hpre, rfl⟩)

end ZesuExec.Fn.Sha256
