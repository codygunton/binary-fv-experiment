import ZesuExec.Fn.SortBlock.C10553.Ip3States

/-!
# `sort.block.block__anon_10553`: runs of the in-place branch's buffer search and pull-out (S28)

Phases P1 (`0x80079b2c` … `0x8007a600`, `0x8007cbe4`: `math.sqrt`, the `memset` of `pull`, the
buffer search) and P2 (`0x8007a624` … `0x8007ac18`: the two pull-out loops). Start states:

* `SF cfg` (the frame) at every cut but the ones below;
* `SFt` at `0x80079e30`: `SF` with `t0 = 0` (`pull_index`; the run stores into `pull[t0]`);
* `SFp` at `0x8007a15c`: `SF` with `s5 = &pull[1]` (the run stores through `s5`);
* `SFk` at `0x8007a624`: `SF` knowing frame slot 368 = `&pull[0]` (the run stores `pull[0].from`
  through it);
* `SPl` at `0x8007a668` (the pull loop's head, `a2 = &pull[p]` for `p = 0, 1`): region 0 the
  40-byte `pull[p]` at `a2`, region 1 the frame below `pull` (53672 bytes: the slots the run
  reads and writes), `sp`, `s0` in it;
* `SBK cfg rA none rB none` (`Ip3States.lean`) at the inlined byte loops of `mem.reverse`
  (`0x8007a83c`, `0x8007a8a8`, `0x8007a8fc`, `0x8007ab38`, `0x8007abb8`, `0x8007ac18`): region 0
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

sym_run runI1b2c := run zesuImage netStops 400 0x80079b2c (SF cfg)
sym_run runI1b40 := run zesuImage netStops 400 0x80079b40 (SF cfg)
sym_run runI1bb8 := run zesuImage netStops 400 0x80079bb8 (SF cfg)
sym_run runI1c48 := run zesuImage netStops 400 0x80079c48 (SF cfg)
sym_run runI1c54 := run zesuImage netStops 400 0x80079c54 (SF cfg)
sym_run runI1c70 := run zesuImage netStops 400 0x80079c70 (SF cfg)
sym_run runI1cd8 := run zesuImage netStops 400 0x80079cd8 (SF cfg)
sym_run runI1cf0 := run zesuImage netStops 400 0x80079cf0 (SF cfg)
sym_run runI1d10 := run zesuImage netStops 400 0x80079d10 (SF cfg)
sym_run runI1d34 := run zesuImage netStops 400 0x80079d34 (SF cfg)
sym_run runI1d4c := run zesuImage netStops 400 0x80079d4c (SF cfg)
sym_run runI1d6c := run zesuImage netStops 400 0x80079d6c (SF cfg)
sym_run runI1d94 := run zesuImage netStops 400 0x80079d94 (SF cfg)
sym_run runI1db4 := run zesuImage netStops 400 0x80079db4 (SF cfg)
sym_run runI1dec := run zesuImage netStops 400 0x80079dec (SF cfg)
sym_run runI1e30 := run zesuImage netStops 400 0x80079e30 SFt
sym_run runI1f2c := run zesuImage netStops 400 0x80079f2c (SF cfg)
sym_run runI1f48 := run zesuImage netStops 400 0x80079f48 (SF cfg)
sym_run runI1f88 := run zesuImage netStops 400 0x80079f88 (SF cfg)
sym_run runI1fa0 := run zesuImage netStops 400 0x80079fa0 (SF cfg)
sym_run runI1fc0 := run zesuImage netStops 400 0x80079fc0 (SF cfg)
sym_run runI1fe8 := run zesuImage netStops 400 0x80079fe8 (SF cfg)
sym_run runI1ffc := run zesuImage netStops 400 0x80079ffc (SF cfg)
sym_run runI201c := run zesuImage netStops 400 0x8007a01c (SF cfg)
sym_run runI2040 := run zesuImage netStops 400 0x8007a040 (SF cfg)
sym_run runI2060 := run zesuImage netStops 400 0x8007a060 (SF cfg)
sym_run runI2120 := run zesuImage netStops 400 0x8007a120 (SF cfg)
sym_run runI215c := run zesuImage netStops 400 0x8007a15c SFp
sym_run runI2250 := run zesuImage netStops 400 0x8007a250 (SF cfg)
sym_run runI25f4 := run zesuImage netStops 400 0x8007a5f4 (SF cfg)
sym_run runI2600 := run zesuImage netStops 400 0x8007a600 (SF cfg)
sym_run runI4be4 := run zesuImage netStops 400 0x8007cbe4 (SF cfg)

/-! ## P2: the pull-out loops -/

sym_run runI2624 := run zesuImage netStops 400 0x8007a624 SFk
sym_run runI2658 := run zesuImage netStops 400 0x8007a658 (SF cfg)
sym_run runI2668 := run zesuImage netStops 400 0x8007a668 SPl
sym_run runI26cc := run zesuImage netStops 400 0x8007a6cc (SF cfg)
sym_run runI26e8 := run zesuImage netStops 400 0x8007a6e8 (SF cfg)
sym_run runI2700 := run zesuImage netStops 400 0x8007a700 (SF cfg)
sym_run runI2734 := run zesuImage netStops 400 0x8007a734 (SF cfg)
sym_run runI2750 := run zesuImage netStops 400 0x8007a750 (SF cfg)
sym_run runI2764 := run zesuImage netStops 400 0x8007a764 (SF cfg)
sym_run runI2784 := run zesuImage netStops 400 0x8007a784 (SF cfg)
sym_run runI27ac := run zesuImage netStops 400 0x8007a7ac (SF cfg)
sym_run runI27cc := run zesuImage netStops 400 0x8007a7cc (SF cfg)
sym_run runI2828 := run zesuImage netStops 400 0x8007a828 (SF cfg)
sym_run runI283c := run zesuImage netStops 400 0x8007a83c (SBK cfg 7 none 6 none)
sym_run runI2868 := run zesuImage netStops 400 0x8007a868 (SF cfg)
sym_run runI2894 := run zesuImage netStops 400 0x8007a894 (SF cfg)
sym_run runI28a8 := run zesuImage netStops 400 0x8007a8a8 (SBK cfg 7 none 6 none)
sym_run runI28d4 := run zesuImage netStops 400 0x8007a8d4 (SF cfg)
sym_run runI28e8 := run zesuImage netStops 400 0x8007a8e8 (SF cfg)
sym_run runI28fc := run zesuImage netStops 400 0x8007a8fc (SBK cfg 17 none 16 none)
sym_run runI297c := run zesuImage netStops 400 0x8007a97c (SF cfg)
sym_run runI29a4 := run zesuImage netStops 400 0x8007a9a4 (SF cfg)
sym_run runI29c8 := run zesuImage netStops 400 0x8007a9c8 (SF cfg)
sym_run runI2a00 := run zesuImage netStops 400 0x8007aa00 (SF cfg)
sym_run runI2a24 := run zesuImage netStops 400 0x8007aa24 (SF cfg)
sym_run runI2a5c := run zesuImage netStops 400 0x8007aa5c (SF cfg)
sym_run runI2a7c := run zesuImage netStops 400 0x8007aa7c (SF cfg)
sym_run runI2aa4 := run zesuImage netStops 400 0x8007aaa4 (SF cfg)
sym_run runI2ac4 := run zesuImage netStops 400 0x8007aac4 (SF cfg)
sym_run runI2ae4 := run zesuImage netStops 400 0x8007aae4 (SF cfg)
sym_run runI2b24 := run zesuImage netStops 400 0x8007ab24 (SF cfg)
sym_run runI2b38 := run zesuImage netStops 400 0x8007ab38 (SBK cfg 6 none 5 none)
sym_run runI2b64 := run zesuImage netStops 400 0x8007ab64 (SF cfg)
sym_run runI2ba4 := run zesuImage netStops 400 0x8007aba4 (SF cfg)
sym_run runI2bb8 := run zesuImage netStops 400 0x8007abb8 (SBK cfg 28 none 7 none)
sym_run runI2be4 := run zesuImage netStops 400 0x8007abe4 (SF cfg)
sym_run runI2c04 := run zesuImage netStops 400 0x8007ac04 (SF cfg)
sym_run runI2c18 := run zesuImage netStops 400 0x8007ac18 (SBK cfg 5 none 17 none)

end ZesuExec.Fn.SortBlock.C10553
