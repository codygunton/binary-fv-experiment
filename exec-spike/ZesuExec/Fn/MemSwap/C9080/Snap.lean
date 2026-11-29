import ZesuExec.Fn.MemSwap.C9080.Spec

/-!
# `mem.swap__anon_9080`: `Post` on Unicorn snapshots (contract rule (b))

A `Snap` holds what `tools/snap_post.py --kind swap --elem 24` reads from a `zesu-snap/1`
snapshot: the registers at entry and exit, the exit `pc`, the 24 bytes at `a0` and at `a1` at
entry and at exit, and the addresses of every changed byte. `SnapOk s` is `Post` on these values:
the return (`pc` is `ra` with bit 0 clear, callee-saved registers kept), only bytes of the two
elements or of the frame `[sp - 80, sp)` changed, and each element holds the other's entry bytes.
`post_snapshot` evaluates it on the snapshots by `decide`.
-/

namespace ZesuExec.Fn.MemSwap.C9080

structure Snap where
  /-- `x1 … x31` at entry -/
  regs0 : List Nat
  /-- `x1 … x31` at the return -/
  regs1 : List Nat
  pc1 : Nat
  /-- the elements at `a0` and `a1` at entry -/
  ea : List Nat
  eb : List Nat
  /-- the elements at `a0` and `a1` at the return -/
  ea1 : List Nat
  eb1 : List Nat
  /-- every byte address whose value changed -/
  changed : List Nat

def Snap.r0 (s : Snap) (i : Nat) : Nat := s.regs0.getD (i - 1) 0
def Snap.r1 (s : Snap) (i : Nat) : Nat := s.regs1.getD (i - 1) 0

def SnapOk (s : Snap) : Bool :=
  let sp := s.r0 2
  let inR (b n x : Nat) : Bool := decide (b ≤ x) && decide (x < b + n)
  s.ea.length == E && s.eb.length == E &&
  s.pc1 == s.r0 1 - s.r0 1 % 2 &&
  [2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all (fun i => s.r1 i == s.r0 i) &&
  s.changed.all (fun x => inR (s.r0 10) E x || inR (s.r0 11) E x || inR (sp - fs) fs x) &&
  s.ea1 == s.eb && s.eb1 == s.ea

end ZesuExec.Fn.MemSwap.C9080
