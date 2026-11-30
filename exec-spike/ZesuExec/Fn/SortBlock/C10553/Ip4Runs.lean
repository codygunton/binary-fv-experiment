import ZesuExec.Fn.SortBlock.C10553.NetRuns
import ZesuExec.Fn.Rotate.Cuts
import ZesuExec.Image.Names

/-!
# `sort.block.block__anon_10553`: runs of the in-place level's last phase (programme plan S28)

The insertion sort of `buffer2` and the redistribution (`B10553+0x5700` … `B10553+0x5ccc`). Start states:

* `SF` at call returns and loop heads;
* `SWd cfg 11 0 1` at the insertion sort's byte swap `B10553+0x575c` (`a1` the byte of element
  `j - 1`, its partner 104 bytes on);
* `Rotate.SI lo hi` (two one-byte regions, `lo` and `hi` the two bytes exchanged) at the rotation's
  reversal byte loops, whose two elements are a varying distance apart: `B10553+0x59b4` (a6, a7),
  `B10553+0x5a14` (a7, t0), `B10553+0x5a64` (a5, a6), and the right case's `B10553+0x5c24` (t0, t1),
  `B10553+0x5c7c` (a7, t0), `B10553+0x5ccc` (a6, a7);
* `SPull` at the `pull` loop's head `B10553+0x57bc`: `a0` points at `pull[pull_index]` (frame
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

sym_run runI4c5d0 := run zesuImage netStops 400 addr% B10553 + 0x5700 (SF cfg)
sym_run runI4c5f0 := run zesuImage netStops 400 addr% B10553 + 0x5720 (SF cfg)
sym_run runI4c610 := run zesuImage netStops 400 addr% B10553 + 0x5740 (SF cfg)
sym_run runI4c62c := run zesuImage netStops 400 addr% B10553 + 0x575c (SWd cfg 11 0 1)

/-! ## Redistribution, left case -/

sym_run runI4c654 := run zesuImage netStops 400 addr% B10553 + 0x5784 (SF cfg)
sym_run runI4c66c := run zesuImage netStops 400 addr% B10553 + 0x579c (SF cfg)
sym_run runI4c68c := run zesuImage netStops 400 addr% B10553 + 0x57bc SPull
sym_run runI4c6d8 := run zesuImage netStops 400 addr% B10553 + 0x5808 (SF cfg)
sym_run runI4c708 := run zesuImage netStops 400 addr% B10553 + 0x5838 (SF cfg)
sym_run runI4c728 := run zesuImage netStops 400 addr% B10553 + 0x5858 (SF cfg)
sym_run runI4c76c := run zesuImage netStops 400 addr% B10553 + 0x589c (SF cfg)
sym_run runI4c790 := run zesuImage netStops 400 addr% B10553 + 0x58c0 (SF cfg)
sym_run runI4c7c8 := run zesuImage netStops 400 addr% B10553 + 0x58f8 (SF cfg)
sym_run runI4c7e8 := run zesuImage netStops 400 addr% B10553 + 0x5918 (SF cfg)
sym_run runI4c80c := run zesuImage netStops 400 addr% B10553 + 0x593c (SF cfg)
sym_run runI4c82c := run zesuImage netStops 400 addr% B10553 + 0x595c (SF cfg)
sym_run runI4c84c := run zesuImage netStops 400 addr% B10553 + 0x597c (SF cfg)
sym_run runI4c870 := run zesuImage netStops 400 addr% B10553 + 0x59a0 (SF cfg)
sym_run runI4c884 := run zesuImage netStops 400 addr% B10553 + 0x59b4 (Rotate.SI 16 17)
sym_run runI4c8b0 := run zesuImage netStops 400 addr% B10553 + 0x59e0 (SF cfg)
sym_run runI4c8d0 := run zesuImage netStops 400 addr% B10553 + 0x5a00 (SF cfg)
sym_run runI4c8e4 := run zesuImage netStops 400 addr% B10553 + 0x5a14 (Rotate.SI 17 5)
sym_run runI4c910 := run zesuImage netStops 400 addr% B10553 + 0x5a40 (SF cfg)
sym_run runI4c920 := run zesuImage netStops 400 addr% B10553 + 0x5a50 (SF cfg)
sym_run runI4c934 := run zesuImage netStops 400 addr% B10553 + 0x5a64 (Rotate.SI 15 16)

/-! ## Redistribution, right case (unreachable: `pull[1]` is empty) -/

sym_run runI4c97c := run zesuImage netStops 400 addr% B10553 + 0x5aac (SF cfg)
sym_run runI4c9a8 := run zesuImage netStops 400 addr% B10553 + 0x5ad8 (SF cfg)
sym_run runI4c9c4 := run zesuImage netStops 400 addr% B10553 + 0x5af4 (SF cfg)
sym_run runI4c9f0 := run zesuImage netStops 400 addr% B10553 + 0x5b20 (SF cfg)
sym_run runI4ca18 := run zesuImage netStops 400 addr% B10553 + 0x5b48 (SF cfg)
sym_run runI4ca2c := run zesuImage netStops 400 addr% B10553 + 0x5b5c (SF cfg)
sym_run runI4ca4c := run zesuImage netStops 400 addr% B10553 + 0x5b7c (SF cfg)
sym_run runI4ca70 := run zesuImage netStops 400 addr% B10553 + 0x5ba0 (SF cfg)
sym_run runI4ca90 := run zesuImage netStops 400 addr% B10553 + 0x5bc0 (SF cfg)
sym_run runI4cae0 := run zesuImage netStops 400 addr% B10553 + 0x5c10 (SF cfg)
sym_run runI4caf4 := run zesuImage netStops 400 addr% B10553 + 0x5c24 (Rotate.SI 5 6)
sym_run runI4cb20 := run zesuImage netStops 400 addr% B10553 + 0x5c50 (SF cfg)
sym_run runI4cb38 := run zesuImage netStops 400 addr% B10553 + 0x5c68 (SF cfg)
sym_run runI4cb4c := run zesuImage netStops 400 addr% B10553 + 0x5c7c (Rotate.SI 17 5)
sym_run runI4cb78 := run zesuImage netStops 400 addr% B10553 + 0x5ca8 (SF cfg)
sym_run runI4cb88 := run zesuImage netStops 400 addr% B10553 + 0x5cb8 (SF cfg)
sym_run runI4cb9c := run zesuImage netStops 400 addr% B10553 + 0x5ccc (Rotate.SI 16 17)

end ZesuExec.Fn.SortBlock.C10553
