import ZesuExec.Fn.SortBlock.C10553.NetRuns

/-!
# `sort.block.block__anon_10553`: runs of the 2-way cache branch (programme plan S28)

From the frame state `SF`: the pair loop's head `0x8007a2b8`, the returns of its two comparisons
(`0x8007a30c`, `0x8007a328`), of the rotation (`0x8007a280`, also the join after a pair), of the
`memcpy` of `A` into the cache (`0x8007a35c`), the merge loop `0x8007a394` and its run of `B`
elements `0x8007a3cc`, the returns in it (`0x8007a3e0` comparator, `0x8007a3fc` `memmove`,
`0x8007a420` `memcpy`), the copy of the rest (`0x8007a4e0`) and its return `0x8007a518`.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

sym_run runPH := run zesuImage netStops 400 0x8007a2b8 (SF cfg)
sym_run runP30c := run zesuImage netStops 400 0x8007a30c (SF cfg)
sym_run runP328 := run zesuImage netStops 400 0x8007a328 (SF cfg)
sym_run runP35c := run zesuImage netStops 400 0x8007a35c (SF cfg)
sym_run runP280 := run zesuImage netStops 400 0x8007a280 (SF cfg)
sym_run runP394 := run zesuImage netStops 400 0x8007a394 (SF cfg)
sym_run runP3cc := run zesuImage netStops 400 0x8007a3cc (SF cfg)
sym_run runP3e0 := run zesuImage netStops 400 0x8007a3e0 (SF cfg)
sym_run runP3fc := run zesuImage netStops 400 0x8007a3fc (SF cfg)
sym_run runP420 := run zesuImage netStops 400 0x8007a420 (SF cfg)
sym_run runP4e0 := run zesuImage netStops 400 0x8007a4e0 (SF cfg)
sym_run runP518 := run zesuImage netStops 400 0x8007a518 (SF cfg)

end ZesuExec.Fn.SortBlock.C10553
