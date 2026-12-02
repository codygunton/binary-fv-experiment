import ZesuExec.Fn.BaLessThan.Spec

/-!
# `computeHash…lessThan`: `Post` on Unicorn snapshots (contract rule (b))

A `Snap` holds what `tools/snap_post.py --kind lessthan` reads from a `zesu-snap/1` snapshot: the
registers at entry and exit, the exit `pc`, the two 20-byte `address` fields at `a0 + 80` and
`a1 + 80` in the entry memory, and the addresses of every changed byte. `SnapOk s` is `Post` on
these values: the return (`pc` is `ra` with bit 0 clear, callee-saved registers kept), only frame
bytes `[sp - 208, sp)` changed, and `a0 = res (lexLt ka kb)`. `post_snapshot` evaluates it on the
snapshots by `decide`.
-/

namespace ZesuExec.Fn.BaLessThan
open ZesuExec.Fn.MergeInPlace (lexLt)

structure Snap where
  /-- `x1 … x31` at entry -/
  regs0 : List Nat
  /-- `x1 … x31` at the return -/
  regs1 : List Nat
  pc1 : Nat
  /-- the `address` fields of `a` and `b` at entry -/
  ka : List Nat
  kb : List Nat
  /-- every byte address whose value changed -/
  changed : List Nat

def Snap.r0 (s : Snap) (i : Nat) : Nat := s.regs0.getD (i - 1) 0
def Snap.r1 (s : Snap) (i : Nat) : Nat := s.regs1.getD (i - 1) 0

def SnapOk (s : Snap) : Bool :=
  let sp := s.r0 2
  s.ka.length == klen && s.kb.length == klen &&
  s.pc1 == s.r0 1 - s.r0 1 % 2 &&
  [2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all (fun i => s.r1 i == s.r0 i) &&
  s.changed.all (fun x => decide (sp - fs ≤ x) && decide (x < sp)) &&
  s.r1 10 == (res (lexLt (s.ka.map (BitVec.ofNat 8)) (s.kb.map (BitVec.ofNat 8)))).toNat

end ZesuExec.Fn.BaLessThan
