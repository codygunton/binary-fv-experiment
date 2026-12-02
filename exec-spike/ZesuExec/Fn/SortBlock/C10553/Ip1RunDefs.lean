import ZesuExec.Fn.SortBlock.C10553.Ip3States
import ZesuExec.Image.Names

/-!
# `sort.block.block__anon_10553`: runs of the in-place branch's buffer search and pull-out (S28)

Phases P1 (`B10553+0x2c5c` … `B10553+0x3730`, `B10553+0x5d14`: `math.sqrt`, the `memset` of `pull`, the
buffer search) and P2 (`B10553+0x3754` … `B10553+0x3d48`: the two pull-out loops). Start states:

* `SF cfg` (the frame) at every cut but the ones below;
* `SFt` at `B10553+0x2f60`: `SF` with `t0 = 0` (`pull_index`; the run stores into `pull[t0]`);
* `SFp` at `B10553+0x328c`: `SF` with `s5 = &pull[1]` (the run stores through `s5`);
* `SFk` at `B10553+0x3754`: `SF` knowing frame slot 368 = `&pull[0]` (the run stores `pull[0].from`
  through it);
* `SPl` at `B10553+0x3798` (the pull loop's head, `a2 = &pull[p]` for `p = 0, 1`): region 0 the
  40-byte `pull[p]` at `a2`, region 1 the frame below `pull` (53672 bytes: the slots the run
  reads and writes), `sp`, `s0` in it;
* `SBK cfg rA none rB none` (`Ip3States.lean`) at the inlined byte loops of `mem.reverse`
  (`B10553+0x396c`, `B10553+0x39d8`, `B10553+0x3a2c`, `B10553+0x3c68`, `B10553+0x3ce8`, `B10553+0x3d48`): region 0
  the byte at `rA` (the later element), region 1 the byte at `rB` (the earlier one; their distance
  varies with the swap), region 2 the frame.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

/-- `SF` with `t0 = 0`. -/
def SFt : SState :=
  entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 cfg.fs)
    else if i = 5 then some (.lit 0) else none) [frameR cfg] []

/-- `SF` with `s5 = &pull[1]` (frame offset 53712). -/
def SFp : SState :=
  entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 cfg.fs)
    else if i = 21 then some (.ptr 0 53712) else none) [frameR cfg] []

/-- `SF` knowing slot 368 = `&pull[0]` (frame offset 53672). -/
def SFk : SState :=
  entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 cfg.fs)
    else none) [frameR cfg] [⟨0, 368, 8, .ptr 0 53672⟩]

/-- One `Pull` (five words). -/
def pullR : Region := ⟨some 40, 8, true⟩
/-- The frame below the `pull` array. -/
def frameLoR : Region := ⟨some 53672, 16, true⟩

/-- The pull loop's head: `a2 = &pull[p]` (region 0), the frame below `pull` (region 1). -/
def SPl : SState :=
  entryState (fun i => if i = 12 then some (.ptr 0 0) else if i = 2 then some (.ptr 1 0)
    else if i = 8 then some (.ptr 1 cfg.fs) else none) [pullR, frameLoR] []

/-! ## P1: `math.sqrt`, `memset`, the buffer search -/

end ZesuExec.Fn.SortBlock.C10553
