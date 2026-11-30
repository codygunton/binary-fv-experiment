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

sym_run runI1b2c := run zesuImage netStops 400 addr% B10553 + 0x2c5c (SF cfg)
sym_run runI1b40 := run zesuImage netStops 400 addr% B10553 + 0x2c70 (SF cfg)
sym_run runI1bb8 := run zesuImage netStops 400 addr% B10553 + 0x2ce8 (SF cfg)
sym_run runI1c48 := run zesuImage netStops 400 addr% B10553 + 0x2d78 (SF cfg)
sym_run runI1c54 := run zesuImage netStops 400 addr% B10553 + 0x2d84 (SF cfg)
sym_run runI1c70 := run zesuImage netStops 400 addr% B10553 + 0x2da0 (SF cfg)
sym_run runI1cd8 := run zesuImage netStops 400 addr% B10553 + 0x2e08 (SF cfg)
sym_run runI1cf0 := run zesuImage netStops 400 addr% B10553 + 0x2e20 (SF cfg)
sym_run runI1d10 := run zesuImage netStops 400 addr% B10553 + 0x2e40 (SF cfg)
sym_run runI1d34 := run zesuImage netStops 400 addr% B10553 + 0x2e64 (SF cfg)
sym_run runI1d4c := run zesuImage netStops 400 addr% B10553 + 0x2e7c (SF cfg)
sym_run runI1d6c := run zesuImage netStops 400 addr% B10553 + 0x2e9c (SF cfg)
sym_run runI1d94 := run zesuImage netStops 400 addr% B10553 + 0x2ec4 (SF cfg)
sym_run runI1db4 := run zesuImage netStops 400 addr% B10553 + 0x2ee4 (SF cfg)
sym_run runI1dec := run zesuImage netStops 400 addr% B10553 + 0x2f1c (SF cfg)
sym_run runI1e30 := run zesuImage netStops 400 addr% B10553 + 0x2f60 SFt
sym_run runI1f2c := run zesuImage netStops 400 addr% B10553 + 0x305c (SF cfg)
sym_run runI1f48 := run zesuImage netStops 400 addr% B10553 + 0x3078 (SF cfg)
sym_run runI1f88 := run zesuImage netStops 400 addr% B10553 + 0x30b8 (SF cfg)
sym_run runI1fa0 := run zesuImage netStops 400 addr% B10553 + 0x30d0 (SF cfg)
sym_run runI1fc0 := run zesuImage netStops 400 addr% B10553 + 0x30f0 (SF cfg)
sym_run runI1fe8 := run zesuImage netStops 400 addr% B10553 + 0x3118 (SF cfg)
sym_run runI1ffc := run zesuImage netStops 400 addr% B10553 + 0x312c (SF cfg)
sym_run runI201c := run zesuImage netStops 400 addr% B10553 + 0x314c (SF cfg)
sym_run runI2040 := run zesuImage netStops 400 addr% B10553 + 0x3170 (SF cfg)
sym_run runI2060 := run zesuImage netStops 400 addr% B10553 + 0x3190 (SF cfg)
sym_run runI2120 := run zesuImage netStops 400 addr% B10553 + 0x3250 (SF cfg)
sym_run runI215c := run zesuImage netStops 400 addr% B10553 + 0x328c SFp
sym_run runI2250 := run zesuImage netStops 400 addr% B10553 + 0x3380 (SF cfg)
sym_run runI25f4 := run zesuImage netStops 400 addr% B10553 + 0x3724 (SF cfg)
sym_run runI2600 := run zesuImage netStops 400 addr% B10553 + 0x3730 (SF cfg)
sym_run runI4be4 := run zesuImage netStops 400 addr% B10553 + 0x5d14 (SF cfg)

/-! ## P2: the pull-out loops -/

sym_run runI2624 := run zesuImage netStops 400 addr% B10553 + 0x3754 SFk
sym_run runI2658 := run zesuImage netStops 400 addr% B10553 + 0x3788 (SF cfg)
sym_run runI2668 := run zesuImage netStops 400 addr% B10553 + 0x3798 SPl
sym_run runI26cc := run zesuImage netStops 400 addr% B10553 + 0x37fc (SF cfg)
sym_run runI26e8 := run zesuImage netStops 400 addr% B10553 + 0x3818 (SF cfg)
sym_run runI2700 := run zesuImage netStops 400 addr% B10553 + 0x3830 (SF cfg)
sym_run runI2734 := run zesuImage netStops 400 addr% B10553 + 0x3864 (SF cfg)
sym_run runI2750 := run zesuImage netStops 400 addr% B10553 + 0x3880 (SF cfg)
sym_run runI2764 := run zesuImage netStops 400 addr% B10553 + 0x3894 (SF cfg)
sym_run runI2784 := run zesuImage netStops 400 addr% B10553 + 0x38b4 (SF cfg)
sym_run runI27ac := run zesuImage netStops 400 addr% B10553 + 0x38dc (SF cfg)
sym_run runI27cc := run zesuImage netStops 400 addr% B10553 + 0x38fc (SF cfg)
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
