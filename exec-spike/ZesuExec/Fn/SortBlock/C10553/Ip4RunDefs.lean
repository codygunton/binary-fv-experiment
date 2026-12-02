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

end ZesuExec.Fn.SortBlock.C10553
