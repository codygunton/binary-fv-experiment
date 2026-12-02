import ZesuExec.Fn.DTF.Final
import ZesuExec.Sail.Run

/-! # DTF at the Sail level: `sail_reaches` applied to `dtf_spec` -/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.SailLink

theorem dtf_sail (g : Params)
    {m : Machine} {s : BinaryFv.RiscV.State} (h : Rel zesuImage m s)
    (hpc : m.pc.toNat = entry) (hpre : Pre Alloc.contract g m) :
    SailReaches zesuImage bound
      (fun s' => ∃ m', Rel zesuImage m' s' ∧ Post Alloc.contract g m m') s :=
  sail_reaches h (dtf_spec g m hpc hpre)

end ZesuExec.Fn.DTF
