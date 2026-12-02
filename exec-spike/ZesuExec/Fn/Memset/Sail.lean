import ZesuExec.Fn.Memset.Final
import ZesuExec.Sail.Run

/-! # `memset` at the Sail level -/

namespace ZesuExec.Fn.Memset
open ZesuExec ZesuExec.SailLink

theorem memset_sail {m : Machine} {s : BinaryFv.RiscV.State} (h : Rel zesuImage m s)
    (hpc : m.pc.toNat = entry) (hpre : Pre m) :
    SailReaches zesuImage bound (fun s' => ∃ m', Rel zesuImage m' s' ∧ Post m m') s :=
  sail_reaches h (memset_spec m hpc hpre)

end ZesuExec.Fn.Memset
