import ZesuExec.Fn.SortBlock.C10553.Ip1RunDefs

/-! Runs `runI2624` … `runI27cc` of `Ip1Runs.lean`, part 3 of 4; definitions in
`Ip1RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

-- (runs)
/-! ## P2: the pull-out loops -/

sym_run runI2624 := run imageC netStops 400 addr% B10553 + 0x3754 SFk
sym_run runI2658 := run imageC netStops 400 addr% B10553 + 0x3788 (SF cfg)
sym_run runI2668 := run imageC netStops 400 addr% B10553 + 0x3798 SPl
sym_run runI26cc := run imageC netStops 400 addr% B10553 + 0x37fc (SF cfg)
sym_run runI26e8 := run imageC netStops 400 addr% B10553 + 0x3818 (SF cfg)
sym_run runI2700 := run imageC netStops 400 addr% B10553 + 0x3830 (SF cfg)
sym_run runI2734 := run imageC netStops 400 addr% B10553 + 0x3864 (SF cfg)
sym_run runI2750 := run imageC netStops 400 addr% B10553 + 0x3880 (SF cfg)
sym_run runI2764 := run imageC netStops 400 addr% B10553 + 0x3894 (SF cfg)
sym_run runI2784 := run imageC netStops 400 addr% B10553 + 0x38b4 (SF cfg)
sym_run runI27ac := run imageC netStops 400 addr% B10553 + 0x38dc (SF cfg)
sym_run runI27cc := run imageC netStops 400 addr% B10553 + 0x38fc (SF cfg)

end ZesuExec.Fn.SortBlock.C10553
