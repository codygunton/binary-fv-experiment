import ZesuExec.Fn.MergeInPlace.Snap
import ZesuExec.Fn.AeLessThan.Spec

/-!
# `sort.block.mergeInPlace__anon_9098`: `Post` on Unicorn snapshots (contract rule (b))

The shared `MergeInPlace.Snap` values (`tools/snap_post.py --kind merge --elem 24`), read with
24-byte elements: the items bytes are `[0, 24·B.end)` at `a0`. `SnapOk s` is this copy's `Post`
(`Fam.lean`) on these values: the return (`pc` is `ra` with bit 0 clear, callee-saved registers
kept), only bytes of `items[A.start..B.end]` and of the stack the copy and its comparator use
(`stk cfg = 0xf0 + 208 = 448` bytes below `sp`) changed, and `MergeOf`: the output elements
`[A.start, B.end)` a permutation of `A ++ B` and sorted by `AeLessThan.key` (the 20-byte address
at offset 4) under `lexLt`; plus `A.start ≤ A.end = B.start ≤ B.end` of `Pre`.
-/

namespace ZesuExec.Fn.MergeInPlace.C9098
open ZesuExec ZesuExec.Fn.MergeInPlace

/-- Elements `[lo, hi)` of a byte list, 24 bytes each, as `Byte` lists. -/
def snapWin (bs : List Nat) (lo hi : Nat) : List (List Byte) :=
  (List.range' lo (hi - lo)).map fun e => (List.range 24).map fun o => BitVec.ofNat 8 (bs.getD (24 * e + o) 0)

/-- The bytes below `sp` the copy (0xf0) and its comparator (208) may write. -/
def snapStk : Nat := 448

def SnapOk (s : Snap) : Bool :=
  let p := s.r0 10; let sp := s.r0 2; let out := snapWin s.after s.aS s.bE
  decide (s.aS ≤ s.aE) && s.aE == s.bS && decide (s.bS ≤ s.bE) &&
  s.before.length == 24 * s.bE && s.after.length == 24 * s.bE &&
  s.pc1 == s.r0 1 - s.r0 1 % 2 &&
  [2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all (fun i => s.r1 i == s.r0 i) &&
  s.changed.all (fun x => (decide (p + 24 * s.aS ≤ x) && decide (x < p + 24 * s.bE)) ||
    (decide (sp - snapStk ≤ x) && decide (x < sp))) &&
  out.isPerm (snapWin s.before s.aS s.aE ++ snapWin s.before s.bS s.bE) &&
  sortedB (out.map AeLessThan.key)

end ZesuExec.Fn.MergeInPlace.C9098
