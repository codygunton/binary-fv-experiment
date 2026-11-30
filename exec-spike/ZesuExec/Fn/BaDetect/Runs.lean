import ZesuExec.Fn.BaDetect.Contracts
import ZesuExec.Fn.MergeInPlace.Cuts

/-!
# `detectAndRecord`: cut points, start states and runs of the multi-entry region

Cut points: the map's 145 (S17's cut set: entry, 17 loop heads, return sites, joins) and seven
hand-placed cuts inside the region `BAD+0x259c`..`BAD+0x28f0` (the inlined second iterator over
`evm_state` and the storage loop of each account), each where the executor needs a pointer the
code computes by a non-power-of-two stride or loads from memory to be the base of a region:

| cut | why |
|---|---|
| `BAD+0x262c` | the account `values + 0xc0 j` and its key `keys + 20 j` |
| `BAD+0x26e8` | the account's storage block (after the null test of its metadata) |
| `BAD+0x275c` | the storage slot `values + 0x70 k` |
| `BAD+0x278c` | `committed_storage.getOrPut` succeeded: its value slot |
| `BAD+0x27e4` | the inner `getOrPutContext` succeeded: its value slot |
| `BAD+0x2884` | `committed_storage.getIndex` found the account: its values array |
| `BAD+0x28a4` | the inner map's block (non-null metadata) |

States (region 0 is always the frame `[fp - 0x820, fp)`, `fp` the entry `sp`; `sp` = `.ptr 0 0`,
`s0` = `.ptr 0 0x820`): see each `S…` below. Variable 40 is an index the cut's `Env` sets.
-/

namespace ZesuExec.Fn.BaDetect
open ZesuExec ZesuExec.Sym
open ZesuExec.Fn.MergeInPlace (ovL)

def frameN : Nat := 0x820

def frameR : Region := ⟨some frameN, 16, true⟩
/-- `evm_state`'s header in the context (`ctx + 0x328`). -/
def ctxR : Region := ⟨some 16, 1, false⟩
/-- A map's block head: the 24-byte block header and the metadata (`24 + capacity`). -/
def headR : Region := ⟨none, 8, false⟩
def acctR : Region := ⟨some 0xc0, 16, false⟩
def keyR : Region := ⟨some 20, 1, false⟩
def slotR : Region := ⟨some 0x70, 16, false⟩
/-- An array (keys or values) of a map. -/
def arrR : Region := ⟨none, 1, false⟩
/-- A `committed_storage` value slot: the inner map's 16-byte header. -/
def cvR : Region := ⟨some 16, 8, true⟩
/-- An inner map's 32-byte value slot. -/
def ivR : Region := ⟨some 32, 16, true⟩
def selfR : Region := ⟨some 0x88, 8, false⟩

def fr : List (Nat × Sym) := [(2, .ptr 0 0), (8, .ptr 0 frameN)]

def SE : SState := entryState (ovL [(2, .ptr 0 frameN), (10, .ptr 1 0)]) [frameR, selfR] []
def S110 : SState :=
  entryState (ovL (fr ++ [(10, .ptr 2 24), (23, .ptr 1 (-0x328))])) [frameR, ctxR, headR] []
def S12c : SState :=
  entryState (ovL (fr ++ [(10, .lit 0), (23, .ptr 1 (-0x328))])) [frameR, ctxR] []
def SF : SState := entryState (ovL fr) [frameR] []
def S16c : SState :=
  entryState (ovL (fr ++ [(10, .ptr 1 24), (11, .bin .add (.ptr 1 24) (.var 40))])) [frameR, headR] []
def S1a0 : SState :=
  entryState (ovL (fr ++ [(10, .ptr 1 0x68), (11, .ptr 2 0), (21, .ptr 0 0x6f8)]))
    [frameR, acctR, keyR] []
def S25c : SState := entryState (ovL (fr ++ [(24, .ptr 1 24)])) [frameR, headR] []
def S2a4 : SState :=
  entryState (ovL (fr ++ [(24, .ptr 1 24), (10, .bin .add (.ptr 1 24) (.var 40))])) [frameR, headR] []
def S2d0 : SState :=
  entryState (ovL (fr ++ [(24, .ptr 1 24), (18, .ptr 2 0)])) [frameR, headR, slotR] []
def S300 : SState :=
  entryState (ovL (fr ++ [(23, .ptr 2 0), (18, .ptr 3 0)])) [frameR, cvR, arrR, slotR]
    [⟨0, 0x730, 8, .ptr 1 0⟩]
def S358 : SState := entryState (ovL fr) [frameR, ivR] [⟨0, 0x798, 8, .ptr 1 0⟩]
def S3cc : SState := entryState (ovL (fr ++ [(19, .ptr 1 0)])) [frameR, selfR] []
def S3f8 : SState :=
  entryState (ovL (fr ++ [(18, .ptr 1 24)])) [frameR, headR, arrR] [⟨1, 0, 8, .ptr 2 0⟩]
def S418 : SState :=
  entryState (ovL (fr ++ [(10, .ptr 1 24), (18, .ptr 2 0)])) [frameR, headR, cvR] []
def S428 : SState :=
  entryState (ovL (fr ++ [(18, .ptr 1 0)])) [frameR, cvR, headR] [⟨1, 0, 8, .ptr 2 24⟩]
def S458 : SState := entryState (ovL (fr ++ [(23, .ptr 1 (-0x328))])) [frameR, ctxR] []

/-! ## Cut points -/

def entry : Nat := addr% BAD

/-- The map's cut set (S17), then the hand-placed cuts. -/
def cutPcs : List Nat :=
  [addr% BAD, addr% BAD + 0x110, addr% BAD + 0x180, addr% BAD + 0x2b0, addr% BAD + 0x318, addr% BAD + 0x368, addr% BAD + 0x3dc, addr% BAD + 0x44c, addr% BAD + 0x4d0, addr% BAD + 0x4d4, addr% BAD + 0x4f0, addr% BAD + 0x504, addr% BAD + 0x558, addr% BAD + 0x578, addr% BAD + 0x598, addr% BAD + 0x68c, addr% BAD + 0x6a4, addr% BAD + 0x6e0, addr% BAD + 0x734, addr% BAD + 0x758, addr% BAD + 0x7a8, addr% BAD + 0x80c, addr% BAD + 0x870, addr% BAD + 0x8b4, addr% BAD + 0x910, addr% BAD + 0x95c, addr% BAD + 0x9b0, addr% BAD + 0xa28, addr% BAD + 0xa64, addr% BAD + 0xad8, addr% BAD + 0xb38, addr% BAD + 0xb7c, addr% BAD + 0xb90, addr% BAD + 0xbf8, addr% BAD + 0xc7c, addr% BAD + 0xc80, addr% BAD + 0xc9c, addr% BAD + 0xcb0, addr% BAD + 0xd14, addr% BAD + 0xd3c, addr% BAD + 0xd8c, addr% BAD + 0xdb0, addr% BAD + 0xdc8, addr% BAD + 0xdfc, addr% BAD + 0xe50, addr% BAD + 0xeb8, addr% BAD + 0xf10, addr% BAD + 0xf3c, addr% BAD + 0xfa4, addr% BAD + 0xfb0, addr% BAD + 0xfe0, addr% BAD + 0x1048, addr% BAD + 0x10cc, addr% BAD + 0x10d0, addr% BAD + 0x10ec, addr% BAD + 0x1100, addr% BAD + 0x1160, addr% BAD + 0x1188, addr% BAD + 0x11e0, addr% BAD + 0x1204, addr% BAD + 0x122c, addr% BAD + 0x1234, addr% BAD + 0x1298, addr% BAD + 0x1334, addr% BAD + 0x1408, addr% BAD + 0x147c, addr% BAD + 0x14ac, addr% BAD + 0x1518, addr% BAD + 0x1568, addr% BAD + 0x15a4, addr% BAD + 0x15b0, addr% BAD + 0x15f4, addr% BAD + 0x1620, addr% BAD + 0x1688, addr% BAD + 0x1710, addr% BAD + 0x1714, addr% BAD + 0x1730, addr% BAD + 0x1744, addr% BAD + 0x1798, addr% BAD + 0x17a8, addr% BAD + 0x17ac, addr% BAD + 0x1858, addr% BAD + 0x18d4, addr% BAD + 0x18f4, addr% BAD + 0x1930, addr% BAD + 0x1974, addr% BAD + 0x19cc, addr% BAD + 0x19f0, addr% BAD + 0x19f4, addr% BAD + 0x1a70, addr% BAD + 0x1a90, addr% BAD + 0x1ad8, addr% BAD + 0x1ae8, addr% BAD + 0x1b64, addr% BAD + 0x1bdc, addr% BAD + 0x1be0, addr% BAD + 0x1bfc, addr% BAD + 0x1c10, addr% BAD + 0x1c64, addr% BAD + 0x1c8c, addr% BAD + 0x1ce0, addr% BAD + 0x1d50, addr% BAD + 0x1d84, addr% BAD + 0x1d90, addr% BAD + 0x1da4, addr% BAD + 0x1e20, addr% BAD + 0x1e44, addr% BAD + 0x1e68, addr% BAD + 0x1e90, addr% BAD + 0x1f2c, addr% BAD + 0x2004, addr% BAD + 0x2068, addr% BAD + 0x2098, addr% BAD + 0x20c8, addr% BAD + 0x2100, addr% BAD + 0x2198, addr% BAD + 0x21d8, addr% BAD + 0x21f4, addr% BAD + 0x2214, addr% BAD + 0x2238, addr% BAD + 0x225c, addr% BAD + 0x2284, addr% BAD + 0x2350, addr% BAD + 0x2368, addr% BAD + 0x23a8, addr% BAD + 0x2420, addr% BAD + 0x24a0, addr% BAD + 0x24b8, addr% BAD + 0x24fc, addr% BAD + 0x2588, addr% BAD + 0x259c, addr% BAD + 0x25b8, addr% BAD + 0x25d0, addr% BAD + 0x25f8, addr% BAD + 0x26d4, addr% BAD + 0x26d8, addr% BAD + 0x26dc, addr% BAD + 0x2730, addr% BAD + 0x2780, addr% BAD + 0x27dc, addr% BAD + 0x2858, addr% BAD + 0x287c, addr% BAD + 0x28b4, addr% BAD + 0x28e4, addr% BAD + 0x28f4,
   addr% BAD + 0x262c, addr% BAD + 0x26e8, addr% BAD + 0x275c, addr% BAD + 0x278c, addr% BAD + 0x27e4,
   addr% BAD + 0x2884, addr% BAD + 0x28a4]

sym_run runE := run zesuImage cutPcs 300 entry SE
sym_run run110 := run zesuImage cutPcs 300 (addr% BAD + 0x259c) S110
sym_run run12c := run zesuImage cutPcs 300 (addr% BAD + 0x25b8) S12c
sym_run run144 := run zesuImage cutPcs 300 (addr% BAD + 0x25d0) SF
sym_run run16c := run zesuImage cutPcs 300 (addr% BAD + 0x25f8) S16c
sym_run run1a0 := run zesuImage cutPcs 300 (addr% BAD + 0x262c) S1a0
sym_run run248 := run zesuImage cutPcs 300 (addr% BAD + 0x26d4) SF
sym_run run24c := run zesuImage cutPcs 300 (addr% BAD + 0x26d8) SF
sym_run run250 := run zesuImage cutPcs 300 (addr% BAD + 0x26dc) SF
sym_run run25c := run zesuImage cutPcs 300 (addr% BAD + 0x26e8) S25c
sym_run run2a4 := run zesuImage cutPcs 300 (addr% BAD + 0x2730) S2a4
sym_run run2d0 := run zesuImage cutPcs 300 (addr% BAD + 0x275c) S2d0
sym_run run2f4 := run zesuImage cutPcs 300 (addr% BAD + 0x2780) SF
sym_run run300 := run zesuImage cutPcs 300 (addr% BAD + 0x278c) S300
sym_run run350 := run zesuImage cutPcs 300 (addr% BAD + 0x27dc) SF
sym_run run358 := run zesuImage cutPcs 300 (addr% BAD + 0x27e4) S358
sym_run run3cc := run zesuImage cutPcs 300 (addr% BAD + 0x2858) S3cc
sym_run run3f0 := run zesuImage cutPcs 300 (addr% BAD + 0x287c) SF
sym_run run3f8 := run zesuImage cutPcs 300 (addr% BAD + 0x2884) S3f8
sym_run run418 := run zesuImage cutPcs 300 (addr% BAD + 0x28a4) S418
sym_run run428 := run zesuImage cutPcs 300 (addr% BAD + 0x28b4) S428
sym_run run458 := run zesuImage cutPcs 300 (addr% BAD + 0x28e4) S458
sym_run run468 := run zesuImage cutPcs 300 (addr% BAD + 0x28f4) SF

end ZesuExec.Fn.BaDetect
