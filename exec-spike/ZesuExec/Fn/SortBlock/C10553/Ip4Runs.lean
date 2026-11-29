import ZesuExec.Fn.SortBlock.C10553.NetRuns
import ZesuExec.Fn.Rotate.Cuts

/-!
# `sort.block.block__anon_10553`: runs of the in-place level's last phase (programme plan S28)

The insertion sort of `buffer2` and the redistribution (`0x8007c5d0` … `0x8007cb9c`). Start states:

* `SF` at call returns and loop heads;
* `SWd cfg 11 0 1` at the insertion sort's byte swap `0x8007c62c` (`a1` the byte of element
  `j - 1`, its partner 104 bytes on);
* `Rotate.SI lo hi` (two one-byte regions, `lo` and `hi` the two bytes exchanged) at the rotation's
  reversal byte loops, whose two elements are a varying distance apart: `0x8007c884` (a6, a7),
  `0x8007c8e4` (a7, t0), `0x8007c934` (a5, a6), and the right case's `0x8007caf4` (t0, t1),
  `0x8007cb4c` (a7, t0), `0x8007cb9c` (a6, a7);
* `SPull` at the `pull` loop's head `0x8007c68c`: `a0` points at `pull[pull_index]` (frame
  `s0 - 0x468` or `s0 - 0x440`), a read-only 40-byte region 1; region 0 the frame below the `pull`
  array (`[0, 53672)`, the flag and the loop's slots), so the two regions are disjoint.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

/-- The `pull` loop's head: region 0 the frame below the `pull` array, region 1 the 40-byte
`pull[pull_index]` at `a0` (read only). -/
def SPull : SState :=
  entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 54800)
    else if i = 10 then some (.ptr 1 0) else none) [⟨some 53672, 16, true⟩, ⟨some 40, 8, false⟩] []

/-! ## Insertion sort of `buffer2` -/

sym_run runI4c5d0 := run zesuImage netStops 400 0x8007c5d0 (SF cfg)
sym_run runI4c5f0 := run zesuImage netStops 400 0x8007c5f0 (SF cfg)
sym_run runI4c610 := run zesuImage netStops 400 0x8007c610 (SF cfg)
sym_run runI4c62c := run zesuImage netStops 400 0x8007c62c (SWd cfg 11 0 1)

/-! ## Redistribution, left case -/

sym_run runI4c654 := run zesuImage netStops 400 0x8007c654 (SF cfg)
sym_run runI4c66c := run zesuImage netStops 400 0x8007c66c (SF cfg)
sym_run runI4c68c := run zesuImage netStops 400 0x8007c68c SPull
sym_run runI4c6d8 := run zesuImage netStops 400 0x8007c6d8 (SF cfg)
sym_run runI4c708 := run zesuImage netStops 400 0x8007c708 (SF cfg)
sym_run runI4c728 := run zesuImage netStops 400 0x8007c728 (SF cfg)
sym_run runI4c76c := run zesuImage netStops 400 0x8007c76c (SF cfg)
sym_run runI4c790 := run zesuImage netStops 400 0x8007c790 (SF cfg)
sym_run runI4c7c8 := run zesuImage netStops 400 0x8007c7c8 (SF cfg)
sym_run runI4c7e8 := run zesuImage netStops 400 0x8007c7e8 (SF cfg)
sym_run runI4c80c := run zesuImage netStops 400 0x8007c80c (SF cfg)
sym_run runI4c82c := run zesuImage netStops 400 0x8007c82c (SF cfg)
sym_run runI4c84c := run zesuImage netStops 400 0x8007c84c (SF cfg)
sym_run runI4c870 := run zesuImage netStops 400 0x8007c870 (SF cfg)
sym_run runI4c884 := run zesuImage netStops 400 0x8007c884 (Rotate.SI 16 17)
sym_run runI4c8b0 := run zesuImage netStops 400 0x8007c8b0 (SF cfg)
sym_run runI4c8d0 := run zesuImage netStops 400 0x8007c8d0 (SF cfg)
sym_run runI4c8e4 := run zesuImage netStops 400 0x8007c8e4 (Rotate.SI 17 5)
sym_run runI4c910 := run zesuImage netStops 400 0x8007c910 (SF cfg)
sym_run runI4c920 := run zesuImage netStops 400 0x8007c920 (SF cfg)
sym_run runI4c934 := run zesuImage netStops 400 0x8007c934 (Rotate.SI 15 16)

/-! ## Redistribution, right case (unreachable: `pull[1]` is empty) -/

sym_run runI4c97c := run zesuImage netStops 400 0x8007c97c (SF cfg)
sym_run runI4c9a8 := run zesuImage netStops 400 0x8007c9a8 (SF cfg)
sym_run runI4c9c4 := run zesuImage netStops 400 0x8007c9c4 (SF cfg)
sym_run runI4c9f0 := run zesuImage netStops 400 0x8007c9f0 (SF cfg)
sym_run runI4ca18 := run zesuImage netStops 400 0x8007ca18 (SF cfg)
sym_run runI4ca2c := run zesuImage netStops 400 0x8007ca2c (SF cfg)
sym_run runI4ca4c := run zesuImage netStops 400 0x8007ca4c (SF cfg)
sym_run runI4ca70 := run zesuImage netStops 400 0x8007ca70 (SF cfg)
sym_run runI4ca90 := run zesuImage netStops 400 0x8007ca90 (SF cfg)
sym_run runI4cae0 := run zesuImage netStops 400 0x8007cae0 (SF cfg)
sym_run runI4caf4 := run zesuImage netStops 400 0x8007caf4 (Rotate.SI 5 6)
sym_run runI4cb20 := run zesuImage netStops 400 0x8007cb20 (SF cfg)
sym_run runI4cb38 := run zesuImage netStops 400 0x8007cb38 (SF cfg)
sym_run runI4cb4c := run zesuImage netStops 400 0x8007cb4c (Rotate.SI 17 5)
sym_run runI4cb78 := run zesuImage netStops 400 0x8007cb78 (SF cfg)
sym_run runI4cb88 := run zesuImage netStops 400 0x8007cb88 (SF cfg)
sym_run runI4cb9c := run zesuImage netStops 400 0x8007cb9c (Rotate.SI 16 17)

end ZesuExec.Fn.SortBlock.C10553
