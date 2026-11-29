import ZesuExec.Fn.SortBlock.C10553.Ip4Forms

/-!
# `sort.block.block__anon_10553`: the in-place level's last phase, its cuts for the plan (S28)

`ip4_cuts` (42 cuts, address order) with their runs' leaves; the callees' return addresses
(`ip4LtRets`: comparator `0x8007cdbc`; `ip4CpyRets`: `memcpy` `0x800e06c0`). Plan indices 253–294.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc

/-! ## Callees -/

/-- The comparator's return addresses (left and right case). -/
def ip4LtRets : List Nat :=
  [0x8007c610, 0x8007c790, 0x8007c7e8, 0x8007c82c, 0x8007ca18, 0x8007ca4c, 0x8007ca90]
/-- The `memcpy` return addresses (the value `items[buffer.start]` copied to the frame). -/
def ip4CpyRets : List Nat := [0x8007c728, 0x8007c9c4]

/-! ## The cuts -/

/-- The phase's cuts in address order with their leaves. -/
def ip4_cuts : List (Cut Machine × List Leaf) := [
  (ci4c5d0, runI4c5d0_leaves), (ci4c5f0, runI4c5f0_leaves), (ci4c610, runI4c610_leaves),
  (ci4c62c, runI4c62c_leaves), (ci4c654, runI4c654_leaves), (ci4c66c, runI4c66c_leaves),
  (ci4c68c, runI4c68c_leaves), (ci4c6d8, runI4c6d8_leaves), (ci4c708, runI4c708_leaves),
  (ci4c728, runI4c728_leaves), (ci4c76c, runI4c76c_leaves), (ci4c790, runI4c790_leaves),
  (ci4c7c8, runI4c7c8_leaves), (ci4c7e8, runI4c7e8_leaves), (ci4c80c, runI4c80c_leaves),
  (ci4c82c, runI4c82c_leaves), (ci4c84c, runI4c84c_leaves), (ci4c870, runI4c870_leaves),
  (ci4c884, runI4c884_leaves), (ci4c8b0, runI4c8b0_leaves), (ci4c8d0, runI4c8d0_leaves),
  (ci4c8e4, runI4c8e4_leaves), (ci4c910, runI4c910_leaves), (ci4c920, runI4c920_leaves),
  (ci4c934, runI4c934_leaves),
  (ci4X 0x8007c97c, runI4c97c_leaves), (ci4X 0x8007c9a8, runI4c9a8_leaves),
  (ci4X 0x8007c9c4, runI4c9c4_leaves), (ci4X 0x8007c9f0, runI4c9f0_leaves),
  (ci4X 0x8007ca18, runI4ca18_leaves), (ci4X 0x8007ca2c, runI4ca2c_leaves),
  (ci4X 0x8007ca4c, runI4ca4c_leaves), (ci4X 0x8007ca70, runI4ca70_leaves),
  (ci4X 0x8007ca90, runI4ca90_leaves), (ci4X 0x8007cae0, runI4cae0_leaves),
  (ci4XI 0x8007caf4 5 6, runI4caf4_leaves), (ci4X 0x8007cb20, runI4cb20_leaves),
  (ci4X 0x8007cb38, runI4cb38_leaves), (ci4XI 0x8007cb4c 17 5, runI4cb4c_leaves),
  (ci4X 0x8007cb78, runI4cb78_leaves), (ci4X 0x8007cb88, runI4cb88_leaves),
  (ci4XI 0x8007cb9c 16 17, runI4cb9c_leaves)]

end ZesuExec.Fn.SortBlock.C10553
