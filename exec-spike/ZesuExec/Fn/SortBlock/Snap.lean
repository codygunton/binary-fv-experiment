import ZesuExec.Fn.SortBlock.Spec

/-!
# `std.sort.block.block` copies: `Post` on Unicorn snapshots (contract rule (b))

A `Snap` holds what `tools/snap_post.py --kind block` reads from a `zesu-snap/1` snapshot of a
copy: the registers at entry and exit, the exit `pc`, the `len` elements at `a0` at entry and at
the return, each as the number its `E` bytes spell little-endian (`elemBytes` gives the bytes
back), and every changed byte as runs `(base, length)`.

`SnapOk c s` is `Post c` on these values together with `Pre`'s size bound and, for a copy whose
flag `keysDistinct` is set, `Pre`'s `KeysDistinct`:

* the return: `pc` is `ra` with bit 0 clear, the callee-saved registers kept;
* the write set (`Writes`): every changed byte in the items `[a0, a0 + E·len)`, the stack
  `[sp - stack, sp)` or the scratch word;
* `SortedPerm` and `KeysDistinct`: the output elements' keys (`lexLt` on `c.key` of their bytes).
  Flag set: the keys strictly increasing on adjacent pairs (`strictB`; `lexLt` is transitive, so
  pairwise distinct and sorted) and the output equal to the input merge-sorted by key (`msortK`,
  a permutation of its input: `msortK_perm`). With distinct keys the output is a permutation of
  the input, and its keys being distinct are the input's `KeysDistinct` (a snapshot with
  duplicate keys fails).
  Flag off: the keys non-decreasing on adjacent pairs (`sortedB`) and every element occurring as
  often in the output as in the input (`countPermB`).

Each copy's `post_snapshot` evaluates it on its snapshots by `decide +kernel`.
-/

namespace ZesuExec.Fn.SortBlock
open ZesuExec ZesuExec.Fn.MergeInPlace

structure Snap where
  /-- `x1 … x31` at entry -/
  regs0 : List Nat
  /-- `x1 … x31` at the return -/
  regs1 : List Nat
  pc1 : Nat
  /-- the `len` elements at `a0` at entry and at the return (little-endian numbers) -/
  before : List Nat
  after : List Nat
  /-- every changed byte, as runs `(base, length)` -/
  changed : List (Nat × Nat)

def Snap.r0 (s : Snap) (i : Nat) : Nat := s.regs0.getD (i - 1) 0
def Snap.r1 (s : Snap) (i : Nat) : Nat := s.regs1.getD (i - 1) 0

/-- The `E` bytes of an element given as a little-endian number. -/
def elemBytes (E x : Nat) : List Byte := (List.range E).map fun o => BitVec.ofNat 8 (x / 256 ^ o)

/-- Non-decreasing by `lexLt`, checked on adjacent pairs. -/
def sortedB : List (List Byte) → Bool
  | a :: b :: l => !lexLt b a && sortedB (b :: l)
  | _ => true

/-- Strictly increasing by `lexLt`, checked on adjacent pairs. -/
def strictB : List (List Byte) → Bool
  | a :: b :: l => lexLt a b && strictB (b :: l)
  | _ => true

/-- `ys` a permutation of `xs`: every entry of either occurs equally often in both. -/
def countPermB (xs ys : List Nat) : Bool :=
  xs.length == ys.length && (xs ++ ys).all fun x => xs.count x == ys.count x

/-- Merge two key-sorted lists (fuel `f`: the merge stops, appending, when it runs out). -/
def mergeK : Nat → List (List Byte × Nat) → List (List Byte × Nat) → List (List Byte × Nat)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | f + 1, a :: xs, b :: ys =>
    if lexLt b.1 a.1 then b :: mergeK f (a :: xs) ys else a :: mergeK f xs (b :: ys)

/-- Split a list into its even and odd positions. -/
def halve {α : Type} : List α → List α × List α
  | a :: b :: l => let p := halve l; (a :: p.1, b :: p.2)
  | l => (l, [])

/-- Merge sort by key (fuel `f` levels; `mergeK`'s fuel is the length). -/
def msortK : Nat → List (List Byte × Nat) → List (List Byte × Nat)
  | 0, xs => xs
  | f + 1, xs =>
    match xs with
    | [] => []
    | [a] => [a]
    | _ => let p := halve xs; mergeK xs.length (msortK f p.1) (msortK f p.2)

theorem mergeK_perm : ∀ (f : Nat) (xs ys : List (List Byte × Nat)), (mergeK f xs ys).Perm (xs ++ ys)
  | 0, xs, ys => by simp [mergeK]
  | _ + 1, [], ys => by simp [mergeK]
  | _ + 1, _ :: _, [] => by simp [mergeK]
  | f + 1, a :: xs, b :: ys => by
    unfold mergeK
    split
    · have := mergeK_perm f (a :: xs) ys
      exact (this.cons b).trans ((List.Perm.swap a b _).trans (List.perm_middle.symm.cons a))
    · exact (mergeK_perm f xs (b :: ys)).cons a

theorem halve_perm {α : Type} : ∀ l : List α, ((halve l).1 ++ (halve l).2).Perm l
  | a :: b :: l => by
    simp only [halve, List.cons_append]
    have := halve_perm l
    exact ((List.perm_middle).cons a).trans ((this.cons b).cons a)
  | [] => by simp [halve]
  | [a] => by simp [halve]

/-- The merge sort permutes its input. -/
theorem msortK_perm : ∀ (f : Nat) (xs : List (List Byte × Nat)), (msortK f xs).Perm xs
  | 0, xs => by simp [msortK]
  | f + 1, [] => by simp [msortK]
  | f + 1, [a] => by simp [msortK]
  | f + 1, a :: b :: l => by
    unfold msortK
    simp only
    exact (mergeK_perm _ _ _).trans
      (((msortK_perm f _).append (msortK_perm f _)).trans (halve_perm _))

/-- A run of changed bytes `[b, b + l)` inside the items, the stack or the scratch word. -/
def runOk (c : Cfg) (s : Snap) (r : Nat × Nat) : Bool :=
  let p := s.r0 10; let n := s.r0 11; let sp := s.r0 2
  decide (0 < r.2) &&
  ((decide (p ≤ r.1) && decide (r.1 + r.2 ≤ p + c.E * n)) ||
   (decide (sp - c.stack ≤ r.1) && decide (r.1 + r.2 ≤ sp)) ||
   (decide (Layout.extraParams ≤ r.1) && decide (r.1 + r.2 ≤ Layout.extraParams + 8)))

def SnapOk (c : Cfg) (s : Snap) : Bool :=
  let n := s.r0 11
  let keys := s.after.map fun x => c.key (elemBytes c.E x)
  decide (c.E * n < 2 ^ 32) && s.before.length == n && s.after.length == n &&
  (s.before ++ s.after).all (fun x => decide (x < 256 ^ c.E)) &&
  s.pc1 == s.r0 1 - s.r0 1 % 2 &&
  [2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all (fun i => s.r1 i == s.r0 i) &&
  s.changed.all (runOk c s) &&
  if c.keysDistinct then strictB keys &&
    (msortK 64 (s.before.map fun x => (c.key (elemBytes c.E x), x))).map Prod.snd == s.after
  else sortedB keys && countPermB s.before s.after

end ZesuExec.Fn.SortBlock
