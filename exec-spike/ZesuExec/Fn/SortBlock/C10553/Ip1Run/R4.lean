import ZesuExec.Fn.SortBlock.C10553.Ip1RunDefs

/-! Runs `runI2828` … `runI2c18` of `Ip1Runs.lean`, part 4 of 4; definitions in
`Ip1RunDefs.lean`.
Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

-- (runs)
sym_run runI2828 := run zesuImage netStops 400 addr% B10553 + 0x3958 (SF cfg)
sym_run runI283c := run zesuImage netStops 400 addr% B10553 + 0x396c (SBK cfg 7 none 6 none)
sym_run runI2868 := run zesuImage netStops 400 addr% B10553 + 0x3998 (SF cfg)
sym_run runI2894 := run zesuImage netStops 400 addr% B10553 + 0x39c4 (SF cfg)
sym_run runI28a8 := run zesuImage netStops 400 addr% B10553 + 0x39d8 (SBK cfg 7 none 6 none)
sym_run runI28d4 := run zesuImage netStops 400 addr% B10553 + 0x3a04 (SF cfg)
sym_run runI28e8 := run zesuImage netStops 400 addr% B10553 + 0x3a18 (SF cfg)
sym_run runI28fc := run zesuImage netStops 400 addr% B10553 + 0x3a2c (SBK cfg 17 none 16 none)
sym_run runI297c := run zesuImage netStops 400 addr% B10553 + 0x3aac (SF cfg)
sym_run runI29a4 := run zesuImage netStops 400 addr% B10553 + 0x3ad4 (SF cfg)
sym_run runI29c8 := run zesuImage netStops 400 addr% B10553 + 0x3af8 (SF cfg)
sym_run runI2a00 := run zesuImage netStops 400 addr% B10553 + 0x3b30 (SF cfg)
sym_run runI2a24 := run zesuImage netStops 400 addr% B10553 + 0x3b54 (SF cfg)
sym_run runI2a5c := run zesuImage netStops 400 addr% B10553 + 0x3b8c (SF cfg)
sym_run runI2a7c := run zesuImage netStops 400 addr% B10553 + 0x3bac (SF cfg)
sym_run runI2aa4 := run zesuImage netStops 400 addr% B10553 + 0x3bd4 (SF cfg)
sym_run runI2ac4 := run zesuImage netStops 400 addr% B10553 + 0x3bf4 (SF cfg)
sym_run runI2ae4 := run zesuImage netStops 400 addr% B10553 + 0x3c14 (SF cfg)
sym_run runI2b24 := run zesuImage netStops 400 addr% B10553 + 0x3c54 (SF cfg)
sym_run runI2b38 := run zesuImage netStops 400 addr% B10553 + 0x3c68 (SBK cfg 6 none 5 none)
sym_run runI2b64 := run zesuImage netStops 400 addr% B10553 + 0x3c94 (SF cfg)
sym_run runI2ba4 := run zesuImage netStops 400 addr% B10553 + 0x3cd4 (SF cfg)
sym_run runI2bb8 := run zesuImage netStops 400 addr% B10553 + 0x3ce8 (SBK cfg 28 none 7 none)
sym_run runI2be4 := run zesuImage netStops 400 addr% B10553 + 0x3d14 (SF cfg)
sym_run runI2c04 := run zesuImage netStops 400 addr% B10553 + 0x3d34 (SF cfg)
sym_run runI2c18 := run zesuImage netStops 400 addr% B10553 + 0x3d48 (SBK cfg 5 none 17 none)

end ZesuExec.Fn.SortBlock.C10553
