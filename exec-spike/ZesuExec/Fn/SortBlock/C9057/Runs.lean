import ZesuExec.Fn.SortBlock.NetCuts
import ZesuExec.Fn.AeLessThan.Spec
import ZesuExec.Image.Names

/-!
# `sort.block.block__anon_9057` (`B9057+0x0`, 8,773 instructions, 386 cut points): copy data and runs

The second compiled copy of `std.sort.block.block`, called by `main.buildAccessedEntries`
(inlined in `main.executeBlockStateless`): `SortEntry` elements (24 bytes, `idx: u32` at offset 0,
`addr: [20]u8` at offset 4) ordered by `addr` (`AeLessThan.key`; the comparator
`buildAccessedEntries…lt` is called, `Fn/AeLessThan`). Unlike `__anon_10553` it swaps two
elements by calling `mem.swap__anon_9080` (`Fn/MemSwap/C9080`), not by a byte loop, inlines
`mem.rotate`, and calls `sort.block.mergeInPlace__anon_9098` (`Fn/MergeInPlace/C9098`) from the
in-place branch.

The frame is `0x7f0 + 0x2b40 = 0x3330` bytes (the 512-element `cache` is `0x3000`); the deepest
callee frame below it is `mergeInPlace__anon_9098`'s `0xf0` bytes with its comparator's 208 below
(`448`; the comparator alone needs 208, `mem.swap` 80). The prologue saves `ra`, `s0`–`s11` at
`0x3328 … 0x32c8` of the final frame.

`cutPcs` is the map's 386 cut points (`map/map.json`). The short-input arms (`items.len < 4`):
the entry; after the three comparator calls of the insertion sort of three (`B9057+0x80`,
`B9057+0xac`, `B9057+0xd8`) and the two `mem.swap` calls between them (`B9057+0x98`,
`B9057+0xc8`); the two-element arm's call (`B9057+0x8870`); the final `swap(0, 1)` of both arms is
a tail call of `mem.swap` (`B9057+0x88c4`); the epilogue join `B9057+0x88cc`.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym

def cfg : Cfg where
  entry := addr% B9057
  E := 24
  fs := 0x3330
  stack := 0x3330 + 448
  saved := [(0x3328, 1), (0x3320, 8), (0x3318, 9), (0x3310, 18), (0x3308, 19), (0x3300, 20),
    (0x32f8, 21), (0x32f0, 22), (0x32e8, 23), (0x32e0, 24), (0x32d8, 25), (0x32d0, 26),
    (0x32c8, 27)]
  key := AeLessThan.key
  /- Per-copy distinct keys (`STATEMENTS.md` S28): the one caller, `buildAccessedEntries`
  (inlined in `executeBlockStateless`), builds one `SortEntry` per key of the hash map
  `access_log.accounts` (`main.zig:152`) plus the keys of `post_alloc` (`:259`) not already in
  it (`:262`), and sorts them by `addr` (`:308`). An obligation on `buildAccessedEntries`
  (`map/reviews.json` `obligations`, `f_800308b0`). -/
  keysDistinct := true

def entry : Nat := addr% B9057

/-- The map's cut points of `__anon_9057`. -/
def cutPcs : List Nat := [
  addr% B9057, addr% B9057 + 0x80, addr% B9057 + 0x98, addr% B9057 + 0xac, addr% B9057 + 0xc8, addr% B9057 + 0xd8, addr% B9057 + 0x1fc, addr% B9057 + 0x204,
  addr% B9057 + 0x20c, addr% B9057 + 0x24c, addr% B9057 + 0x2c8, addr% B9057 + 0x2e0, addr% B9057 + 0x300, addr% B9057 + 0x318, addr% B9057 + 0x348, addr% B9057 + 0x360,
  addr% B9057 + 0x384, addr% B9057 + 0x39c, addr% B9057 + 0x3bc, addr% B9057 + 0x3e0, addr% B9057 + 0x41c, addr% B9057 + 0x434, addr% B9057 + 0x478, addr% B9057 + 0x4a8,
  addr% B9057 + 0x504, addr% B9057 + 0x51c, addr% B9057 + 0x540, addr% B9057 + 0x594, addr% B9057 + 0x5ac, addr% B9057 + 0x5c8, addr% B9057 + 0x5ec, addr% B9057 + 0x614,
  addr% B9057 + 0x650, addr% B9057 + 0x6a8, addr% B9057 + 0x6c0, addr% B9057 + 0x6dc, addr% B9057 + 0x6f4, addr% B9057 + 0x710, addr% B9057 + 0x734, addr% B9057 + 0x750,
  addr% B9057 + 0x788, addr% B9057 + 0x7c4, addr% B9057 + 0x7f0, addr% B9057 + 0x808, addr% B9057 + 0x850, addr% B9057 + 0x868, addr% B9057 + 0x8ac, addr% B9057 + 0x8c4,
  addr% B9057 + 0x8f0, addr% B9057 + 0x910, addr% B9057 + 0x92c, addr% B9057 + 0x958, addr% B9057 + 0x974, addr% B9057 + 0x990, addr% B9057 + 0x9c8, addr% B9057 + 0x9ec,
  addr% B9057 + 0xa48, addr% B9057 + 0xa60, addr% B9057 + 0xa78, addr% B9057 + 0xa9c, addr% B9057 + 0xad8, addr% B9057 + 0xb08, addr% B9057 + 0xb2c, addr% B9057 + 0xb44,
  addr% B9057 + 0xb64, addr% B9057 + 0xb7c, addr% B9057 + 0xb98, addr% B9057 + 0xbb0, addr% B9057 + 0xbc4, addr% B9057 + 0xbf8, addr% B9057 + 0xc28, addr% B9057 + 0xc5c,
  addr% B9057 + 0xc74, addr% B9057 + 0xc8c, addr% B9057 + 0xcc8, addr% B9057 + 0xce0, addr% B9057 + 0xd04, addr% B9057 + 0xd1c, addr% B9057 + 0xd30, addr% B9057 + 0xd48,
  addr% B9057 + 0xd5c, addr% B9057 + 0xda4, addr% B9057 + 0xdbc, addr% B9057 + 0xdd4, addr% B9057 + 0xdf4, addr% B9057 + 0xe10, addr% B9057 + 0xe34, addr% B9057 + 0xe58,
  addr% B9057 + 0xe80, addr% B9057 + 0xea8, addr% B9057 + 0xeb4, addr% B9057 + 0xec4, addr% B9057 + 0xee0, addr% B9057 + 0xef8, addr% B9057 + 0xf10, addr% B9057 + 0xf20,
  addr% B9057 + 0xf38, addr% B9057 + 0xf6c, addr% B9057 + 0xf84, addr% B9057 + 0xf98, addr% B9057 + 0xfd4, addr% B9057 + 0xfec, addr% B9057 + 0x100c, addr% B9057 + 0x1030,
  addr% B9057 + 0x1060, addr% B9057 + 0x1078, addr% B9057 + 0x10a8, addr% B9057 + 0x10d8, addr% B9057 + 0x10f0, addr% B9057 + 0x1114, addr% B9057 + 0x1130, addr% B9057 + 0x1148,
  addr% B9057 + 0x116c, addr% B9057 + 0x1188, addr% B9057 + 0x11a0, addr% B9057 + 0x11c8, addr% B9057 + 0x11f4, addr% B9057 + 0x1210, addr% B9057 + 0x1230, addr% B9057 + 0x123c,
  addr% B9057 + 0x124c, addr% B9057 + 0x1260, addr% B9057 + 0x1278, addr% B9057 + 0x1290, addr% B9057 + 0x12a0, addr% B9057 + 0x12b8, addr% B9057 + 0x12d0, addr% B9057 + 0x12e8,
  addr% B9057 + 0x1304, addr% B9057 + 0x1330, addr% B9057 + 0x1360, addr% B9057 + 0x137c, addr% B9057 + 0x1394, addr% B9057 + 0x13b8, addr% B9057 + 0x13d4, addr% B9057 + 0x13ec,
  addr% B9057 + 0x1418, addr% B9057 + 0x143c, addr% B9057 + 0x1458, addr% B9057 + 0x1468, addr% B9057 + 0x148c, addr% B9057 + 0x14bc, addr% B9057 + 0x14f0, addr% B9057 + 0x1508,
  addr% B9057 + 0x1524, addr% B9057 + 0x153c, addr% B9057 + 0x1550, addr% B9057 + 0x159c, addr% B9057 + 0x15b4, addr% B9057 + 0x15c8, addr% B9057 + 0x15ec, addr% B9057 + 0x161c,
  addr% B9057 + 0x1634, addr% B9057 + 0x1658, addr% B9057 + 0x1688, addr% B9057 + 0x16a0, addr% B9057 + 0x16c4, addr% B9057 + 0x16e0, addr% B9057 + 0x16f8, addr% B9057 + 0x1728,
  addr% B9057 + 0x1744, addr% B9057 + 0x175c, addr% B9057 + 0x1778, addr% B9057 + 0x178c, addr% B9057 + 0x17b0, addr% B9057 + 0x17cc, addr% B9057 + 0x17e4, addr% B9057 + 0x1804,
  addr% B9057 + 0x182c, addr% B9057 + 0x1848, addr% B9057 + 0x1860, addr% B9057 + 0x1864, addr% B9057 + 0x1874, addr% B9057 + 0x18a4, addr% B9057 + 0x18c0, addr% B9057 + 0x18d8,
  addr% B9057 + 0x18ec, addr% B9057 + 0x18fc, addr% B9057 + 0x19c0, addr% B9057 + 0x19cc, addr% B9057 + 0x1a18, addr% B9057 + 0x1a98, addr% B9057 + 0x1ab8, addr% B9057 + 0x1afc,
  addr% B9057 + 0x1c08, addr% B9057 + 0x1c70, addr% B9057 + 0x1c98, addr% B9057 + 0x1cd4, addr% B9057 + 0x1d2c, addr% B9057 + 0x1d7c, addr% B9057 + 0x1d8c, addr% B9057 + 0x1e14,
  addr% B9057 + 0x1e50, addr% B9057 + 0x1e98, addr% B9057 + 0x1ed0, addr% B9057 + 0x1f00, addr% B9057 + 0x1f74, addr% B9057 + 0x1fcc, addr% B9057 + 0x1fec, addr% B9057 + 0x2030,
  addr% B9057 + 0x20f0, addr% B9057 + 0x2138, addr% B9057 + 0x2148, addr% B9057 + 0x2214, addr% B9057 + 0x2234, addr% B9057 + 0x227c, addr% B9057 + 0x22f0, addr% B9057 + 0x2324,
  addr% B9057 + 0x2390, addr% B9057 + 0x23d4, addr% B9057 + 0x23e4, addr% B9057 + 0x246c, addr% B9057 + 0x24b0, addr% B9057 + 0x24e4, addr% B9057 + 0x24f8, addr% B9057 + 0x2558,
  addr% B9057 + 0x25b8, addr% B9057 + 0x25c4, addr% B9057 + 0x25f8, addr% B9057 + 0x2640, addr% B9057 + 0x2694, addr% B9057 + 0x26c0, addr% B9057 + 0x26e4, addr% B9057 + 0x2714,
  addr% B9057 + 0x2748, addr% B9057 + 0x2778, addr% B9057 + 0x27b0, addr% B9057 + 0x27bc, addr% B9057 + 0x28e8, addr% B9057 + 0x2904, addr% B9057 + 0x2920, addr% B9057 + 0x2974,
  addr% B9057 + 0x29a4, addr% B9057 + 0x29c4, addr% B9057 + 0x29f4, addr% B9057 + 0x2a24, addr% B9057 + 0x2a54, addr% B9057 + 0x2a88, addr% B9057 + 0x2aa8, addr% B9057 + 0x2bd0,
  addr% B9057 + 0x2c68, addr% B9057 + 0x2cb8, addr% B9057 + 0x2cc4, addr% B9057 + 0x2d18, addr% B9057 + 0x2dc4, addr% B9057 + 0x2e3c, addr% B9057 + 0x2ffc, addr% B9057 + 0x31a8,
  addr% B9057 + 0x3314, addr% B9057 + 0x3350, addr% B9057 + 0x3370, addr% B9057 + 0x33c0, addr% B9057 + 0x33d4, addr% B9057 + 0x349c, addr% B9057 + 0x3564, addr% B9057 + 0x3578,
  addr% B9057 + 0x3590, addr% B9057 + 0x35b4, addr% B9057 + 0x35d4, addr% B9057 + 0x362c, addr% B9057 + 0x36a0, addr% B9057 + 0x36f0, addr% B9057 + 0x3714, addr% B9057 + 0x3724,
  addr% B9057 + 0x3754, addr% B9057 + 0x377c, addr% B9057 + 0x37ac, addr% B9057 + 0x38d0, addr% B9057 + 0x3c40, addr% B9057 + 0x3ccc, addr% B9057 + 0x3e18, addr% B9057 + 0x3e80,
  addr% B9057 + 0x401c, addr% B9057 + 0x40d4, addr% B9057 + 0x411c, addr% B9057 + 0x413c, addr% B9057 + 0x4158, addr% B9057 + 0x4188, addr% B9057 + 0x41ac, addr% B9057 + 0x41dc,
  addr% B9057 + 0x4204, addr% B9057 + 0x42b0, addr% B9057 + 0x441c, addr% B9057 + 0x4524, addr% B9057 + 0x4684, addr% B9057 + 0x4704, addr% B9057 + 0x496c, addr% B9057 + 0x49b0,
  addr% B9057 + 0x49bc, addr% B9057 + 0x4a00, addr% B9057 + 0x4ab4, addr% B9057 + 0x4ae8, addr% B9057 + 0x4b38, addr% B9057 + 0x4bc8, addr% B9057 + 0x4d88, addr% B9057 + 0x4f34,
  addr% B9057 + 0x50a0, addr% B9057 + 0x5118, addr% B9057 + 0x52b4, addr% B9057 + 0x52e0, addr% B9057 + 0x5340, addr% B9057 + 0x5490, addr% B9057 + 0x5538, addr% B9057 + 0x5570,
  addr% B9057 + 0x55f8, addr% B9057 + 0x5664, addr% B9057 + 0x56b8, addr% B9057 + 0x56c0, addr% B9057 + 0x56f0, addr% B9057 + 0x5710, addr% B9057 + 0x572c, addr% B9057 + 0x578c,
  addr% B9057 + 0x5a88, addr% B9057 + 0x5ad0, addr% B9057 + 0x5ae4, addr% B9057 + 0x5b5c, addr% B9057 + 0x5b84, addr% B9057 + 0x5bec, addr% B9057 + 0x5c2c, addr% B9057 + 0x5c70,
  addr% B9057 + 0x5c7c, addr% B9057 + 0x5cc4, addr% B9057 + 0x5d3c, addr% B9057 + 0x5eac, addr% B9057 + 0x5ef0, addr% B9057 + 0x6098, addr% B9057 + 0x621c, addr% B9057 + 0x63f0,
  addr% B9057 + 0x65d4, addr% B9057 + 0x662c, addr% B9057 + 0x6648, addr% B9057 + 0x6a0c, addr% B9057 + 0x6bd4, addr% B9057 + 0x6dc8, addr% B9057 + 0x6f28, addr% B9057 + 0x6f78,
  addr% B9057 + 0x70d8, addr% B9057 + 0x7180, addr% B9057 + 0x7390, addr% B9057 + 0x73cc, addr% B9057 + 0x7414, addr% B9057 + 0x7428, addr% B9057 + 0x74bc, addr% B9057 + 0x752c,
  addr% B9057 + 0x7570, addr% B9057 + 0x7584, addr% B9057 + 0x759c, addr% B9057 + 0x75c4, addr% B9057 + 0x75e4, addr% B9057 + 0x7664, addr% B9057 + 0x7804, addr% B9057 + 0x780c,
  addr% B9057 + 0x781c, addr% B9057 + 0x7924, addr% B9057 + 0x7930, addr% B9057 + 0x7950, addr% B9057 + 0x798c, addr% B9057 + 0x79e0, addr% B9057 + 0x7a50, addr% B9057 + 0x7a70,
  addr% B9057 + 0x7a94, addr% B9057 + 0x7ac4, addr% B9057 + 0x7af8, addr% B9057 + 0x7b28, addr% B9057 + 0x7b50, addr% B9057 + 0x7bec, addr% B9057 + 0x7d38, addr% B9057 + 0x7de0,
  addr% B9057 + 0x7f2c, addr% B9057 + 0x7f90, addr% B9057 + 0x80f8, addr% B9057 + 0x8148, addr% B9057 + 0x81a8, addr% B9057 + 0x81d8, addr% B9057 + 0x81ec, addr% B9057 + 0x821c,
  addr% B9057 + 0x8240, addr% B9057 + 0x8270, addr% B9057 + 0x8360, addr% B9057 + 0x84ac, addr% B9057 + 0x8530, addr% B9057 + 0x867c, addr% B9057 + 0x86e0, addr% B9057 + 0x8854,
  addr% B9057 + 0x8870, addr% B9057 + 0x88cc]

/-! ## Short input (`items.len < 4`) -/

sym_run runE := run zesuImage cutPcs 400 entry (S0 cfg)
sym_run runD8 := run zesuImage cutPcs 400 addr% B9057 + 0x80 Rotate.SO
sym_run runF0 := run zesuImage cutPcs 400 addr% B9057 + 0x98 Rotate.SO
sym_run run904 := run zesuImage cutPcs 400 addr% B9057 + 0xac Rotate.SO
sym_run run920 := run zesuImage cutPcs 400 addr% B9057 + 0xc8 Rotate.SO
/-- `cutPcs` and `mem.swap`'s entry: the final `swap(0, 1)` of the short arms jumps there after
the epilogue (a tail call, `Plan.tail`). -/
def tailStops : List Nat := cutPcs ++ [addr% Swap9080]

sym_run run930 := run zesuImage tailStops 400 addr% B9057 + 0xd8 (SE cfg)
sym_run run40c8 := run zesuImage tailStops 400 addr% B9057 + 0x8870 (SE cfg)
sym_run runEp := run zesuImage cutPcs 400 addr% B9057 + 0x88cc (SE cfg)

end ZesuExec.Fn.SortBlock.C9057
