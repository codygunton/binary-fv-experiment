import ZesuExec.Fn.SortBlock.Cuts
import ZesuExec.Fn.BaLessThan.Spec
import ZesuExec.Image.Names

/-!
# `sort.block.block__anon_10553` (`B10553+0x0`, 5,990 instructions, 465 cut points): copy data and runs

`bal.EncodeEntry` elements (104 bytes) ordered by their 20-byte `address` (`BaLessThan.key`; the
comparator `computeHash…lessThan` is called, `Fn/BaLessThan`). The frame is `0x7f0 + 0xce20 =
54800` bytes (the 512-element `cache` is `0xd000`); the deepest callee frame below it is the
comparator's 208 bytes (`mem.rotate__anon_10572` uses 16). The prologue saves `ra`, `s0`–`s11`
at `0xd608 … 0xd5a8` of the final frame.

`cutPcs` is the map's 465 cut points (`map/map.json`, entry, call returns, loop heads, joins), so
every run stops at each of them. The runs below are the short-input arms (`items.len < 4`): the
entry; after each of the three comparator calls of the hard-coded insertion sort of three
(`B10553+0x80`, `B10553+0xb8`, `B10553+0xf0`) and the byte-swap loop after each (`B10553+0x8c`,
`B10553+0xc8`, `B10553+0xfc`); the two-element arm (`B10553+0x5d30` after its call, `B10553+0x5d38` its
swap); the epilogue join `B10553+0x5d50`. States (`Fn/SortBlock/Cuts`): `S0 cfg` at the entry,
`Rotate.SO` after a call (no memory access before the next cut), `SW cfg r off` at a swap loop
(register `r` is the first byte exchanged plus `off`), `SE cfg` at the epilogue.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

def cfg : Cfg where
  entry := addr% B10553
  E := 104
  fs := 54800
  stack := 55008
  saved := [(0xd608, 1), (0xd600, 8), (0xd5f8, 9), (0xd5f0, 18), (0xd5e8, 19), (0xd5e0, 20), (0xd5d8, 21), (0xd5d0, 22), (0xd5c8, 23), (0xd5c0, 24), (0xd5b8, 25), (0xd5b0, 26), (0xd5a8, 27)]
  key := BaLessThan.key
  /- Per-copy distinct keys (`STATEMENTS.md` S28): the one caller, `BaTracker.computeHash`, builds
  the entries one per key of the address set `all_addrs` (`transition.zig:399`
  `all_addrs.keyIterator()`) and sorts them by address (`:474`). An obligation on `computeHash`.
  Not for the shared contract: other copies sort duplicates (`:432`, `:319`). -/
  keysDistinct := true

def entry : Nat := addr% B10553

/-- The map's cut points of `__anon_10553`. -/
def cutPcs : List Nat := [
  addr% B10553, addr% B10553 + 0x80, addr% B10553 + 0x8c, addr% B10553 + 0xb8, addr% B10553 + 0xc8, addr% B10553 + 0xf0, addr% B10553 + 0xfc, addr% B10553 + 0x288,
  addr% B10553 + 0x2c8, addr% B10553 + 0x33c, addr% B10553 + 0x348, addr% B10553 + 0x380, addr% B10553 + 0x38c, addr% B10553 + 0x3dc, addr% B10553 + 0x410, addr% B10553 + 0x44c,
  addr% B10553 + 0x468, addr% B10553 + 0x4a0, addr% B10553 + 0x4ac, addr% B10553 + 0x518, addr% B10553 + 0x534, addr% B10553 + 0x584, addr% B10553 + 0x5ac, addr% B10553 + 0x614,
  addr% B10553 + 0x630, addr% B10553 + 0x690, addr% B10553 + 0x69c, addr% B10553 + 0x6f4, addr% B10553 + 0x730, addr% B10553 + 0x77c, addr% B10553 + 0x788, addr% B10553 + 0x7d4,
  addr% B10553 + 0x7e0, addr% B10553 + 0x838, addr% B10553 + 0x860, addr% B10553 + 0x8c8, addr% B10553 + 0x8d0, addr% B10553 + 0x954, addr% B10553 + 0x9a4, addr% B10553 + 0x9cc,
  addr% B10553 + 0x9fc, addr% B10553 + 0xa28, addr% B10553 + 0xa44, addr% B10553 + 0xa68, addr% B10553 + 0xa74, addr% B10553 + 0xaac, addr% B10553 + 0xad4, addr% B10553 + 0xb04,
  addr% B10553 + 0xb2c, addr% B10553 + 0xb64, addr% B10553 + 0xb74, addr% B10553 + 0xbc0, addr% B10553 + 0xbf8, addr% B10553 + 0xc2c, addr% B10553 + 0xc88, addr% B10553 + 0xcb0,
  addr% B10553 + 0xcec, addr% B10553 + 0xd08, addr% B10553 + 0xd44, addr% B10553 + 0xd50, addr% B10553 + 0xd90, addr% B10553 + 0xd9c, addr% B10553 + 0xdd4, addr% B10553 + 0xe08,
  addr% B10553 + 0xe54, addr% B10553 + 0xe7c, addr% B10553 + 0xea4, addr% B10553 + 0xed0, addr% B10553 + 0xee0, addr% B10553 + 0xf20, addr% B10553 + 0xf4c, addr% B10553 + 0xf6c,
  addr% B10553 + 0xf9c, addr% B10553 + 0xfdc, addr% B10553 + 0x1004, addr% B10553 + 0x1038, addr% B10553 + 0x1054, addr% B10553 + 0x1078, addr% B10553 + 0x1080, addr% B10553 + 0x10ac,
  addr% B10553 + 0x10d4, addr% B10553 + 0x1100, addr% B10553 + 0x1134, addr% B10553 + 0x116c, addr% B10553 + 0x1188, addr% B10553 + 0x11b8, addr% B10553 + 0x11d4, addr% B10553 + 0x11f4,
  addr% B10553 + 0x1204, addr% B10553 + 0x1234, addr% B10553 + 0x1250, addr% B10553 + 0x1284, addr% B10553 + 0x12b8, addr% B10553 + 0x12dc, addr% B10553 + 0x1328, addr% B10553 + 0x1340,
  addr% B10553 + 0x138c, addr% B10553 + 0x13b8, addr% B10553 + 0x13dc, addr% B10553 + 0x13e4, addr% B10553 + 0x1424, addr% B10553 + 0x143c, addr% B10553 + 0x144c, addr% B10553 + 0x149c,
  addr% B10553 + 0x14b8, addr% B10553 + 0x14ec, addr% B10553 + 0x151c, addr% B10553 + 0x1528, addr% B10553 + 0x1574, addr% B10553 + 0x159c, addr% B10553 + 0x15c4, addr% B10553 + 0x15d0,
  addr% B10553 + 0x15f4, addr% B10553 + 0x1604, addr% B10553 + 0x1628, addr% B10553 + 0x1670, addr% B10553 + 0x1688, addr% B10553 + 0x16a0, addr% B10553 + 0x16d4, addr% B10553 + 0x16ec,
  addr% B10553 + 0x1704, addr% B10553 + 0x1738, addr% B10553 + 0x1750, addr% B10553 + 0x1788, addr% B10553 + 0x17bc, addr% B10553 + 0x1808, addr% B10553 + 0x1824, addr% B10553 + 0x1844,
  addr% B10553 + 0x1850, addr% B10553 + 0x1854, addr% B10553 + 0x1884, addr% B10553 + 0x18ac, addr% B10553 + 0x18e0, addr% B10553 + 0x1900, addr% B10553 + 0x1918, addr% B10553 + 0x1920,
  addr% B10553 + 0x1954, addr% B10553 + 0x1984, addr% B10553 + 0x19a0, addr% B10553 + 0x19b8, addr% B10553 + 0x19f0, addr% B10553 + 0x1a18, addr% B10553 + 0x1a24, addr% B10553 + 0x1a48,
  addr% B10553 + 0x1a58, addr% B10553 + 0x1a74, addr% B10553 + 0x1aa8, addr% B10553 + 0x1ac0, addr% B10553 + 0x1aec, addr% B10553 + 0x1b2c, addr% B10553 + 0x1b70, addr% B10553 + 0x1b8c,
  addr% B10553 + 0x1b94, addr% B10553 + 0x1b9c, addr% B10553 + 0x1ba0, addr% B10553 + 0x1bc0, addr% B10553 + 0x1bdc, addr% B10553 + 0x1c04, addr% B10553 + 0x1c44, addr% B10553 + 0x1c50,
  addr% B10553 + 0x1c84, addr% B10553 + 0x1ca8, addr% B10553 + 0x1cd4, addr% B10553 + 0x1ce0, addr% B10553 + 0x1d18, addr% B10553 + 0x1d40, addr% B10553 + 0x1d48, addr% B10553 + 0x1d6c,
  addr% B10553 + 0x1d7c, addr% B10553 + 0x1d94, addr% B10553 + 0x1ddc, addr% B10553 + 0x1df4, addr% B10553 + 0x1e1c, addr% B10553 + 0x1e50, addr% B10553 + 0x1e68, addr% B10553 + 0x1e80,
  addr% B10553 + 0x1ec8, addr% B10553 + 0x1ee0, addr% B10553 + 0x1f10, addr% B10553 + 0x1f44, addr% B10553 + 0x1f80, addr% B10553 + 0x1f98, addr% B10553 + 0x1fb0, addr% B10553 + 0x1fec,
  addr% B10553 + 0x2008, addr% B10553 + 0x2010, addr% B10553 + 0x202c, addr% B10553 + 0x203c, addr% B10553 + 0x2054, addr% B10553 + 0x209c, addr% B10553 + 0x20b4, addr% B10553 + 0x20e0,
  addr% B10553 + 0x2120, addr% B10553 + 0x21d0, addr% B10553 + 0x2204, addr% B10553 + 0x226c, addr% B10553 + 0x235c, addr% B10553 + 0x23a8, addr% B10553 + 0x23c8, addr% B10553 + 0x23fc,
  addr% B10553 + 0x246c, addr% B10553 + 0x24a8, addr% B10553 + 0x24b8, addr% B10553 + 0x24d8, addr% B10553 + 0x24fc, addr% B10553 + 0x2550, addr% B10553 + 0x2580, addr% B10553 + 0x25b4,
  addr% B10553 + 0x25e8, addr% B10553 + 0x2620, addr% B10553 + 0x2674, addr% B10553 + 0x26c8, addr% B10553 + 0x2700, addr% B10553 + 0x27d0, addr% B10553 + 0x27fc, addr% B10553 + 0x280c,
  addr% B10553 + 0x282c, addr% B10553 + 0x2854, addr% B10553 + 0x28dc, addr% B10553 + 0x2900, addr% B10553 + 0x292c, addr% B10553 + 0x2998, addr% B10553 + 0x29d0, addr% B10553 + 0x2a0c,
  addr% B10553 + 0x2a84, addr% B10553 + 0x2ac8, addr% B10553 + 0x2ad8, addr% B10553 + 0x2af8, addr% B10553 + 0x2b1c, addr% B10553 + 0x2b80, addr% B10553 + 0x2b9c, addr% B10553 + 0x2bc8,
  addr% B10553 + 0x2c5c, addr% B10553 + 0x2c70, addr% B10553 + 0x2ce8, addr% B10553 + 0x2d78, addr% B10553 + 0x2d84, addr% B10553 + 0x2da0, addr% B10553 + 0x2e08, addr% B10553 + 0x2e20,
  addr% B10553 + 0x2e40, addr% B10553 + 0x2e64, addr% B10553 + 0x2e7c, addr% B10553 + 0x2e9c, addr% B10553 + 0x2ec4, addr% B10553 + 0x2ee4, addr% B10553 + 0x2f1c, addr% B10553 + 0x2f60,
  addr% B10553 + 0x305c, addr% B10553 + 0x3078, addr% B10553 + 0x30b8, addr% B10553 + 0x30d0, addr% B10553 + 0x30f0, addr% B10553 + 0x3118, addr% B10553 + 0x312c, addr% B10553 + 0x314c,
  addr% B10553 + 0x3170, addr% B10553 + 0x3190, addr% B10553 + 0x3250, addr% B10553 + 0x328c, addr% B10553 + 0x3380, addr% B10553 + 0x33b0, addr% B10553 + 0x33e8, addr% B10553 + 0x343c,
  addr% B10553 + 0x3458, addr% B10553 + 0x348c, addr% B10553 + 0x34c4, addr% B10553 + 0x34fc, addr% B10553 + 0x3510, addr% B10553 + 0x352c, addr% B10553 + 0x3550, addr% B10553 + 0x3610,
  addr% B10553 + 0x3648, addr% B10553 + 0x3724, addr% B10553 + 0x3730, addr% B10553 + 0x3754, addr% B10553 + 0x3788, addr% B10553 + 0x3798, addr% B10553 + 0x37fc, addr% B10553 + 0x3818,
  addr% B10553 + 0x3830, addr% B10553 + 0x3864, addr% B10553 + 0x3880, addr% B10553 + 0x3894, addr% B10553 + 0x38b4, addr% B10553 + 0x38dc, addr% B10553 + 0x38fc, addr% B10553 + 0x3958,
  addr% B10553 + 0x396c, addr% B10553 + 0x3998, addr% B10553 + 0x39c4, addr% B10553 + 0x39d8, addr% B10553 + 0x3a04, addr% B10553 + 0x3a18, addr% B10553 + 0x3a2c, addr% B10553 + 0x3aac,
  addr% B10553 + 0x3ad4, addr% B10553 + 0x3af8, addr% B10553 + 0x3b30, addr% B10553 + 0x3b54, addr% B10553 + 0x3b8c, addr% B10553 + 0x3bac, addr% B10553 + 0x3bd4, addr% B10553 + 0x3bf4,
  addr% B10553 + 0x3c14, addr% B10553 + 0x3c54, addr% B10553 + 0x3c68, addr% B10553 + 0x3c94, addr% B10553 + 0x3cd4, addr% B10553 + 0x3ce8, addr% B10553 + 0x3d14, addr% B10553 + 0x3d34,
  addr% B10553 + 0x3d48, addr% B10553 + 0x3edc, addr% B10553 + 0x3f00, addr% B10553 + 0x3f2c, addr% B10553 + 0x4000, addr% B10553 + 0x405c, addr% B10553 + 0x409c, addr% B10553 + 0x40b8,
  addr% B10553 + 0x4104, addr% B10553 + 0x4114, addr% B10553 + 0x4150, addr% B10553 + 0x4178, addr% B10553 + 0x41ac, addr% B10553 + 0x41cc, addr% B10553 + 0x41f8, addr% B10553 + 0x4220,
  addr% B10553 + 0x4244, addr% B10553 + 0x4264, addr% B10553 + 0x4278, addr% B10553 + 0x4298, addr% B10553 + 0x42cc, addr% B10553 + 0x42fc, addr% B10553 + 0x430c, addr% B10553 + 0x432c,
  addr% B10553 + 0x4388, addr% B10553 + 0x43cc, addr% B10553 + 0x43e4, addr% B10553 + 0x4430, addr% B10553 + 0x446c, addr% B10553 + 0x44b0, addr% B10553 + 0x44d0, addr% B10553 + 0x44f0,
  addr% B10553 + 0x4540, addr% B10553 + 0x456c, addr% B10553 + 0x4580, addr% B10553 + 0x45bc, addr% B10553 + 0x462c, addr% B10553 + 0x4670, addr% B10553 + 0x4684, addr% B10553 + 0x46a0,
  addr% B10553 + 0x46c4, addr% B10553 + 0x475c, addr% B10553 + 0x4774, addr% B10553 + 0x47a8, addr% B10553 + 0x47cc, addr% B10553 + 0x47ec, addr% B10553 + 0x4800, addr% B10553 + 0x4820,
  addr% B10553 + 0x4878, addr% B10553 + 0x488c, addr% B10553 + 0x48d8, addr% B10553 + 0x48ec, addr% B10553 + 0x4918, addr% B10553 + 0x4928, addr% B10553 + 0x493c, addr% B10553 + 0x4968,
  addr% B10553 + 0x498c, addr% B10553 + 0x499c, addr% B10553 + 0x49bc, addr% B10553 + 0x4a5c, addr% B10553 + 0x4a88, addr% B10553 + 0x4a94, addr% B10553 + 0x4ae8, addr% B10553 + 0x4b2c,
  addr% B10553 + 0x4b40, addr% B10553 + 0x4b6c, addr% B10553 + 0x4b84, addr% B10553 + 0x4b9c, addr% B10553 + 0x4bd0, addr% B10553 + 0x4be4, addr% B10553 + 0x4c24, addr% B10553 + 0x4c38,
  addr% B10553 + 0x4c80, addr% B10553 + 0x4c90, addr% B10553 + 0x4d18, addr% B10553 + 0x4d94, addr% B10553 + 0x4db4, addr% B10553 + 0x4ddc, addr% B10553 + 0x4e58, addr% B10553 + 0x4f80,
  addr% B10553 + 0x4f94, addr% B10553 + 0x5028, addr% B10553 + 0x5040, addr% B10553 + 0x5084, addr% B10553 + 0x5094, addr% B10553 + 0x50c0, addr% B10553 + 0x50d0, addr% B10553 + 0x50e0,
  addr% B10553 + 0x510c, addr% B10553 + 0x5180, addr% B10553 + 0x5194, addr% B10553 + 0x5214, addr% B10553 + 0x5250, addr% B10553 + 0x5280, addr% B10553 + 0x5294, addr% B10553 + 0x52b0,
  addr% B10553 + 0x52d4, addr% B10553 + 0x5384, addr% B10553 + 0x53b0, addr% B10553 + 0x5420, addr% B10553 + 0x5490, addr% B10553 + 0x54b0, addr% B10553 + 0x54cc, addr% B10553 + 0x5560,
  addr% B10553 + 0x5630, addr% B10553 + 0x5670, addr% B10553 + 0x5684, addr% B10553 + 0x5700, addr% B10553 + 0x5720, addr% B10553 + 0x5740, addr% B10553 + 0x575c, addr% B10553 + 0x5784,
  addr% B10553 + 0x579c, addr% B10553 + 0x57bc, addr% B10553 + 0x5808, addr% B10553 + 0x5838, addr% B10553 + 0x5858, addr% B10553 + 0x589c, addr% B10553 + 0x58c0, addr% B10553 + 0x58f8,
  addr% B10553 + 0x5918, addr% B10553 + 0x593c, addr% B10553 + 0x595c, addr% B10553 + 0x597c, addr% B10553 + 0x59a0, addr% B10553 + 0x59b4, addr% B10553 + 0x59e0, addr% B10553 + 0x5a00,
  addr% B10553 + 0x5a14, addr% B10553 + 0x5a40, addr% B10553 + 0x5a50, addr% B10553 + 0x5a64, addr% B10553 + 0x5aac, addr% B10553 + 0x5ad8, addr% B10553 + 0x5af4, addr% B10553 + 0x5b20,
  addr% B10553 + 0x5b48, addr% B10553 + 0x5b5c, addr% B10553 + 0x5b7c, addr% B10553 + 0x5ba0, addr% B10553 + 0x5bc0, addr% B10553 + 0x5c10, addr% B10553 + 0x5c24, addr% B10553 + 0x5c50,
  addr% B10553 + 0x5c68, addr% B10553 + 0x5c7c, addr% B10553 + 0x5ca8, addr% B10553 + 0x5cb8, addr% B10553 + 0x5ccc, addr% B10553 + 0x5d14, addr% B10553 + 0x5d30, addr% B10553 + 0x5d38,
  addr% B10553 + 0x5d50]

/-! ## Short input (`items.len < 4`) -/

sym_run runE := run zesuImage cutPcs 400 entry (S0 cfg)
sym_run run50 := run zesuImage cutPcs 400 addr% B10553 + 0x80 Rotate.SO
sym_run run5c := run zesuImage cutPcs 400 addr% B10553 + 0x8c (SW cfg 10 0)
sym_run run88 := run zesuImage cutPcs 400 addr% B10553 + 0xb8 Rotate.SO
sym_run run98 := run zesuImage cutPcs 400 addr% B10553 + 0xc8 (SW cfg 19 104)
sym_run runc0 := run zesuImage cutPcs 400 addr% B10553 + 0xf0 Rotate.SO
sym_run runcc := run zesuImage cutPcs 400 addr% B10553 + 0xfc (SW cfg 9 0)
sym_run runcc00 := run zesuImage cutPcs 400 addr% B10553 + 0x5d30 Rotate.SO
sym_run runcc08 := run zesuImage cutPcs 400 addr% B10553 + 0x5d38 (SW cfg 9 0)
sym_run runEp := run zesuImage cutPcs 400 addr% B10553 + 0x5d50 (SE cfg)

end ZesuExec.Fn.SortBlock.C10553
