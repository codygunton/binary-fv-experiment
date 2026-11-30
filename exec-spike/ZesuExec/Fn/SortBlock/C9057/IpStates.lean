import ZesuExec.Fn.SortBlock.C9057.LvElem

/-!
# `sort.block.block__anon_9057`: start states of the in-place branch's reachable cuts (S28)

`SEi` (the buffer search's copy of `items[last]` into the frame, `B9057+0x2640`): region 0 the
frame, region 1 the element `items[s5]` (24 bytes, read only); frame slot 248 (`items.ptr`) is
known as region 1's base less `24·s5` (`ix24 21`, the code's `(s5 << 5) - (s5 << 3)`), so the
address the run computes, `items.ptr + 24·s5`, folds to region 1 (`addFold`).

`SPl` (the pull loop's head `B9057+0x35d4`, `a2 = &pull[p]`): region 0 the `Pull` at `a2` (40 bytes),
region 1 the frame below `pull` (12680 bytes; `sp`, `s0` in it), as `C10553/Ip1Runs.lean`.

`SPd` (after a count of the pull loop, `B9057+0x362c`): `SF` with slot 192 (`&pull[0]`) known.
`SEj` (the pull loop's copy of `items[from - count]`, `B9057+0x36a0`): region 1 the element, `s8`
known as its base less `24·a1` (`a1 = from - count + 1`, `s8 = items.ptr - 24`), `a2 = &pull[0]`.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym

/-- `24·r` as the code computes it, `(r << 5) - (r << 3)`. -/
def ix24 (r : Nat) : Sym := .bin .sub (.bin .sll (.var r) (.lit 5)) (.bin .sll (.var r) (.lit 3))

/-- The search's element copy (`B9057+0x2640`). -/
def SEi : SState :=
  entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 cfg.fs) else none)
    [frameR cfg, elemR] [⟨0, 248, 8, .bin .sub (.ptr 1 0) (ix24 21)⟩]

/-- One `Pull` (five words). -/
def pullR : Region := ⟨some 40, 8, true⟩
/-- The frame below the `pull` array. -/
def framePlR : Region := ⟨some 12680, 16, true⟩

/-- The pull loop's head (`B9057+0x35d4`). -/
def SPl : SState :=
  entryState (fun i => if i = 12 then some (.ptr 0 0) else if i = 2 then some (.ptr 1 0)
    else if i = 8 then some (.ptr 1 cfg.fs) else none) [pullR, framePlR] []

/-- After a count of the pull loop (`B9057+0x362c`). -/
def SPd : SState :=
  entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 cfg.fs) else none)
    [frameR cfg] [⟨0, 192, 8, .ptr 0 12680⟩]

/-- The pull loop's element copy (`B9057+0x36a0`). -/
def SEj : SState :=
  entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 cfg.fs)
    else if i = 12 then some (.ptr 0 12680) else if i = 24 then some (.bin .sub (.ptr 1 0) (ix24 11))
    else none) [frameR cfg, elemR] []

end ZesuExec.Fn.SortBlock.C9057
