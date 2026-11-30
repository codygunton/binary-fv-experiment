import ZesuExec.Fn.EmuSnap

/-!
# Unicorn snapshots as windows (contract rule (b) for F0-F6 and TX)

`tools/snap_post.py --kind win` renders `tools/snap.py` snapshots (schema `zesu-snap/1`) as
`Emu.ESnap` values: the registers at entry and at the return, the exit `pc`, and windows
`(base, bytes at entry, bytes at the return)` covering the ranges the function's `Post` reads and
every run of changed bytes. So `keepsB s W` says that every changed byte lies in `W`, and
`s.read` gives the arguments, the input and the result. The helpers below state the numeric parts
of `Pre` the checks test (presence is not tested: a snapshot lists only the pages the run
touches) and read words.
-/

namespace ZesuExec.Fn.Emu

/-- The little-endian value of bytes. -/
def leNat (l : List Nat) : Nat := l.foldr (fun x acc => x + 256 * acc) 0

/-- The word at `a`, at entry (`after = false`) or after the return. -/
def ESnap.word (s : ESnap) (after : Bool) (a : Nat) : Option Nat := (s.read after a 8).map leNat

/-- `RetAligned`. -/
def retAlignedB (s : ESnap) : Bool := (s.r0 1 - s.r0 1 % 2) % 4 == 0

/-- `StackOk m n` without presence: `sp` 16-aligned, the `n` bytes below it in RAM. -/
def stackB (s : ESnap) (n : Nat) : Bool :=
  s.r0 2 % 16 == 0 && Layout.ramLo + n ≤ s.r0 2 && s.r0 2 ≤ Layout.ramHi

/-- `RamRange a n`. -/
def ramB (a n : Nat) : Bool := Layout.ramLo ≤ a && a + n ≤ Layout.ramHi

/-- `Disjoint (a, n) (b, k)`, `Apart a n b k`. -/
def apartB (a n b k : Nat) : Bool := a + n ≤ b || b + k ≤ a

/-- The `n` bytes at `a` are the same at entry and after the return. -/
def sameB (s : ESnap) (a n : Nat) : Bool :=
  match s.read false a n with
  | some bs => s.read true a n == some bs
  | none => false

end ZesuExec.Fn.Emu
