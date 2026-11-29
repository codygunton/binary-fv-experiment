import ZesuExec.Fn.SortBlock.C9057.LvElem

/-!
# `sort.block.block__anon_9057`: start states of the in-place branch's reachable cuts (S28)

`SEi` (the buffer search's copy of `items[last]` into the frame, `0x8006de98`): region 0 the
frame, region 1 the element `items[s5]` (24 bytes, read only); frame slot 248 (`items.ptr`) is
known as region 1's base less `24·s5` (`ix24 21`, the code's `(s5 << 5) - (s5 << 3)`), so the
address the run computes, `items.ptr + 24·s5`, folds to region 1 (`addFold`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym

/-- `24·r` as the code computes it, `(r << 5) - (r << 3)`. -/
def ix24 (r : Nat) : Sym := .bin .sub (.bin .sll (.var r) (.lit 5)) (.bin .sll (.var r) (.lit 3))

/-- The search's element copy (`0x8006de98`). -/
def SEi : SState :=
  entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 cfg.fs) else none)
    [frameR cfg, elemR] [⟨0, 248, 8, .bin .sub (.ptr 1 0) (ix24 21)⟩]

end ZesuExec.Fn.SortBlock.C9057
