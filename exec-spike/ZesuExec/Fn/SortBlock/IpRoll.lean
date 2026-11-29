import ZesuExec.Fn.SortBlock.InPlace

/-!
# `std.sort.block.block`: the in-place pair merge's rolling invariant (programme plan S28, P3)

One pair `A = [a, mA)`, `B = [mA, e)` of the in-place level (`block.zig` 576–751; `RPar`), with
the items `Gp` at the pair's start (`A`, `B` sorted, all keys distinct: `PairOk`),
`block_size = K`, the tags `G1` rows `[0, n)` (`buffer1`, sorted, distinct),
`buffer2 = [b2s, b2e)` and the 512-element cache `Ch`. `f = (mA − a) % K` (the uneven first A
block `firstA = [a, a + f)`), `n = (mA − a) / K` full A blocks, block `k` originally at
`blk k = a + f + k·K`.

Item transformers (the code's element moves, as functions of the items):
`swapE G x y` (`mem.swap`), `bswapG G x y n` (`blockSwap` of two disjoint ranges, or of a range
with itself), `tagG` (the tagging loop after `k` swaps), `revG G x n i` (the first `i`
exchanges of reversing `[x, x+n)`), `xchB` (`NetCuts`: two elements, the first `k` bytes
exchanged).

`RollInv` (the rolling loop's state; `lr` B elements rolled, the last `lbl` of them `lastB`,
`bAe = blockA.end`, `ix = indexA` = A blocks dropped): with `Ac` A elements and
`cb = bAe − mA − lr` B elements in the done prefix `[a, la)`, `lastA = [la, la + ll)` the next A
block (`firstA` while `ix = 0`), the rolled B elements `[la + ll, bAs)` (`bAs = blockA.start`),
then the `n − ix` remaining A blocks in some order (each with its first element replaced by its
tag `G1 k`) up to `bAe`, the untouched B suffix `[bAe, e)`:

* the prefix is a merge prefix (`MergeInPlace.Inv` over `A`, `B`): sorted, a permutation of the
  first `Ac` of `A` and `cb` of `B`, below everything not yet merged;
* `lastA`'s sorted contents in the cache (`ll ≤ 512`; the items there a permutation of them) or in
  `buffer2`'s first `ll` elements (the items at `lastA` and the rest of `buffer2` then a
  permutation of `buffer2`'s contents at the level's start);
* the rolled B elements as in `B`; those before `lastB` below `v` (block `ix`'s first element);
* `buffer1[k]` holds block `k`'s first element for `ix ≤ k < n`, the tag again for `k < ix`.

The drop's sub-states (`Split`, `MinTag`) and the merges' states are stated over the items
before the drop (`DropPre`).
-/

namespace ZesuExec.Fn.SortBlock
open ZesuExec ZesuExec.Fn.MergeInPlace

/-! ## Item transformers -/

section
variable (G : Nat → Nat → Byte)

/-- `mem.swap` of elements `x`, `y`. -/
def swapE (x y : Nat) : Nat → Nat → Byte :=
  fun e o => if e = x then G y o else if e = y then G x o else G e o

/-- `blockSwap(x, y, n)` (`[x, x+n)` and `[y, y+n)` disjoint or equal). -/
def bswapG (x y n : Nat) : Nat → Nat → Byte :=
  fun e o => if x ≤ e ∧ e < x + n then G (e - x + y) o
    else if y ≤ e ∧ e < y + n then G (e - y + x) o else G e o

/-- The tagging loop after `k` swaps: element `q < k` exchanged with `t + q·K`. -/
def tagG (t K k : Nat) : Nat → Nat → Byte :=
  fun e o => if e < k then G (t + e * K) o
    else if t ≤ e ∧ (e - t) % K = 0 ∧ (e - t) / K < k then G ((e - t) / K) o else G e o

/-- Reversing `[x, x+n)`: the first `i` exchanges (`x + q ↔ x + n − 1 − q`, `q < i`). -/
def revG (x n i : Nat) : Nat → Nat → Byte :=
  fun e o => if x ≤ e ∧ e < x + i then G (2 * x + n - 1 - e) o
    else if x + n - i ≤ e ∧ e < x + n then G (2 * x + n - 1 - e) o else G e o

end

/-! ## The pair -/

/-- A pair of the in-place level: `A = [a, mA)`, `B = [mA, e)`, `block_size = K`,
`buffer2 = [b2s, b2e)`. -/
structure RPar where
  a : Nat
  mA : Nat
  e : Nat
  K : Nat
  b2s : Nat
  b2e : Nat

namespace RPar
variable (P : RPar)

/-- `firstA`'s length. -/
abbrev f : Nat := (P.mA - P.a) % P.K
/-- Full A blocks. -/
abbrev n : Nat := (P.mA - P.a) / P.K
/-- A block `k`'s original start. -/
abbrev blk (k : Nat) : Nat := P.a + P.f + k * P.K
/-- A elements in the done prefix after `ix` drops. -/
abbrev Ac (ix : Nat) : Nat := if ix = 0 then 0 else P.f + (ix - 1) * P.K
/-- `lastA`'s length. -/
abbrev ll (ix : Nat) : Nat := if ix = 0 then P.f else P.K
/-- `lastA.start`. -/
abbrev la (lr bAe ix : Nat) : Nat := P.a + P.Ac ix + (bAe - P.mA - lr)
/-- `blockA.start`. -/
abbrev bs (lr bAe ix : Nat) : Nat := P.la lr bAe ix + P.ll ix + lr

end RPar

section
variable (E : Nat) (key : List Byte → List Byte) (Gp G1 : Nat → Nat → Byte) (P : RPar)

/-- The rows of `A` and `B` at the pair's start. -/
abbrev rA : List (List Byte) := rowsAt E Gp P.a (P.mA - P.a)
abbrev rB : List (List Byte) := rowsAt E Gp P.mA (P.e - P.mA)

/-- The pair's start: `A`, `B` sorted, the keys of `A`, `B` and of the tags `G1 [0, n)` pairwise
distinct, the tags sorted and in place, the buffers below the pair, `buffer2` a permutation of its
contents at the level's start, and nonempty when a block exceeds the cache (`K > 512` only when
`s > 512`). -/
def PairOk : Prop :=
  Sorted key (rA E Gp P) ∧ Sorted key (rB E Gp P) ∧ Sorted key (rowsAt E G1 0 P.n) ∧
    ((rA E Gp P ++ rB E Gp P).map key).Nodup ∧ ((rowsAt E G1 0 P.n).map key).Nodup ∧
    0 < P.K ∧ P.a ≤ P.mA ∧ P.mA < P.e ∧ P.n ≤ P.a ∧ P.b2s ≤ P.b2e ∧ P.b2e ≤ P.a ∧
    (P.b2s < P.b2e → P.n ≤ P.b2s ∧ P.K ≤ P.b2e - P.b2s) ∧
    (∀ k < P.n, row E Gp k = row E G1 k) ∧
    (rowsAt E Gp P.b2s (P.b2e - P.b2s)).Perm (rowsAt E G1 P.b2s (P.b2e - P.b2s)) ∧
    (512 < P.K → P.b2s < P.b2e)

/-- The numbers of a rolling state. -/
def RollOk (lr lbl bAe ix : Nat) : Prop :=
  0 < P.K ∧ ix ≤ P.n ∧ lbl ≤ lr ∧ lbl ≤ P.K ∧ P.mA + lr ≤ bAe ∧ bAe ≤ P.e ∧
    P.bs lr bAe ix + (P.n - ix) * P.K = bAe

/-- `lastA`'s contents `L`: in the cache, or in `buffer2`'s first `ll` elements. -/
def LastIs (Ch G : Nat → Nat → Byte) (la ll : Nat) (L : List (List Byte)) : Prop :=
  (ll ≤ 512 → rowsAt E Ch 0 ll = L ∧ (rowsAt E G la ll).Perm L ∧
      (rowsAt E G P.b2s (P.b2e - P.b2s)).Perm (rowsAt E G1 P.b2s (P.b2e - P.b2s))) ∧
    (512 < ll → rowsAt E G P.b2s ll = L ∧ ll ≤ P.b2e - P.b2s ∧
      (rowsAt E G la ll ++ rowsAt E G (P.b2s + ll) (P.b2e - P.b2s - ll)).Perm
        (rowsAt E G1 P.b2s (P.b2e - P.b2s)))

/-- The remaining A blocks in `[bAs, bAs + (n − ix)·K)`: slot `i` holds block `π i ∈ [ix, n)`
(injective), its first element replaced by the tag `G1 (π i)`. -/
def BlocksAt (G : Nat → Nat → Byte) (bAs ix : Nat) : Prop :=
  ∃ π : Nat → Nat, (∀ i < P.n - ix, ix ≤ π i ∧ π i < P.n) ∧
    (∀ i i', i < P.n - ix → i' < P.n - ix → π i = π i' → i = i') ∧
    ∀ i < P.n - ix, row E G (bAs + i * P.K) = row E G1 (π i) ∧
      rowsAt E G (bAs + i * P.K + 1) (P.K - 1) = rowsAt E Gp (P.blk (π i) + 1) (P.K - 1)

/-- The rows the pair loop does not touch: `buffer1` from `n`, between the buffers and the pair,
after the pair. -/
def RestIs (G : Nat → Nat → Byte) : Prop :=
  ∀ x, (P.n ≤ x ∧ x < P.a ∧ ¬(P.b2s ≤ x ∧ x < P.b2e)) ∨ P.e ≤ x → row E G x = row E Gp x

/-- The rolling loop's invariant. The last conjunct: before the first drop (`ix = 0`) no B element
is in the done prefix (merges happen only at drops), so `blockA.end = A.end + lr`. -/
def RollInv (Ch G : Nat → Nat → Byte) (lr lbl bAe ix : Nat) : Prop :=
  RollOk P lr lbl bAe ix ∧
  Inv key (rA E Gp P) (rB E Gp P) (rowsAt E G P.a (P.la lr bAe ix - P.a))
    ((rA E Gp P).drop (P.Ac ix)) ((rB E Gp P).drop (bAe - P.mA - lr)) ∧
  LastIs E G1 P Ch G (P.la lr bAe ix) (P.ll ix) (rowsAt E Gp (P.a + P.Ac ix) (P.ll ix)) ∧
  rowsAt E G (P.la lr bAe ix + P.ll ix) lr = rowsAt E Gp (bAe - lr) lr ∧
  (ix < P.n → ∀ y ∈ rowsAt E Gp (bAe - lr) (lr - lbl), ltBy key y (row E Gp (P.blk ix)) = true) ∧
  BlocksAt E Gp G1 P G (P.bs lr bAe ix) ix ∧
  (∀ k < P.n, row E G k = if ix ≤ k then row E Gp (P.blk k) else row E G1 k) ∧
  (∀ x, bAe ≤ x → x < P.e → row E G x = row E Gp x) ∧
  RestIs E Gp P G ∧
  (ix = 0 → bAe = P.mA + lr)

/-- `blockB = [bBs, bBe)`: the next B block at `blockA.end`, or empty after the uneven last B
block was rotated in front of `blockA` (then `blockA.end = B.end`). -/
def BlkB (bAe bBs bBe : Nat) : Prop :=
  (bBs = bAe ∧ bBe = min (bAe + P.K) P.e) ∨ (bBs = bBe ∧ bAe = P.e)

/-- The drop is taken: `lastB` nonempty with `lastB.last ≥ v`, or `blockB` empty. -/
def DropCond (G : Nat → Nat → Byte) (lr lbl bAe ix bBs bBe : Nat) : Prop :=
  (0 < lbl ∧ ltBy key (row E G (P.bs lr bAe ix - 1)) (row E G ix) = false) ∨ bBs = bBe

/-- `binaryFirst(v, lastB)`'s result `bsp`: the elements of `lastB` before it below `v`, from it
on not. -/
def Split (G : Nat → Nat → Byte) (lr lbl bAe ix bsp : Nat) : Prop :=
  P.bs lr bAe ix - lbl ≤ bsp ∧ bsp ≤ P.bs lr bAe ix ∧
    (∀ y ∈ rowsAt E G (P.bs lr bAe ix - lbl) (bsp - (P.bs lr bAe ix - lbl)),
      ltBy key y (row E G ix) = true) ∧
    ∀ y ∈ rowsAt E G bsp (P.bs lr bAe ix - bsp), ltBy key y (row E G ix) = false

/-- The binary search's state: the split lies in `[cur, cur + sz]`. -/
def Search (G : Nat → Nat → Byte) (lr lbl bAe ix cur sz : Nat) : Prop :=
  P.bs lr bAe ix - lbl ≤ cur ∧ cur + sz ≤ P.bs lr bAe ix ∧
    (∀ y ∈ rowsAt E G (P.bs lr bAe ix - lbl) (cur - (P.bs lr bAe ix - lbl)),
      ltBy key y (row E G ix) = true) ∧
    ∀ y ∈ rowsAt E G (cur + sz) (P.bs lr bAe ix - (cur + sz)), ltBy key y (row E G ix) = false

/-- The `minA` scan over the first `q` blocks of `blockA`: `mn` the slot with the least tag. -/
def MinTag (G : Nat → Nat → Byte) (bAs q mn : Nat) : Prop :=
  ∃ i0 < q, mn = bAs + i0 * P.K ∧ ∀ i < q, leBy key (row E G mn) (row E G (bAs + i * P.K))

/-- Before a drop: the rolling invariant, `blockB`, a remaining A block, the drop's condition. -/
def DropPre (Ch G : Nat → Nat → Byte) (lr lbl bAe ix bBs bBe : Nat) : Prop :=
  RollInv E key Gp G1 P Ch G lr lbl bAe ix ∧ BlkB P bAe bBs bBe ∧ ix < P.n ∧
    DropCond E key P G lr lbl bAe ix bBs bBe

/-- The items after the drop's `blockSwap` and `swap`: block `ix` at `blockA.start`, its first
element back, its tag back in `buffer1[ix]`. -/
abbrev dropG (G : Nat → Nat → Byte) (bAs mn ix K : Nat) : Nat → Nat → Byte :=
  swapE (bswapG G bAs mn K) bAs ix

/-- A merge in progress (`mergeExternal`/`mergeInternal`) of `X` (`lastA`, sorted) with the B
elements `Y` at `[la + ll, la + ll + |Y|)` of `G3` into `[la, …)`: `ai` of `X` and `bi` of `Y`
merged (`Inv`), the B elements from `bi` on still in place. -/
def MergeAt (G3 Gm : Nat → Nat → Byte) (la ll : Nat) (X Y : List (List Byte)) (ai bi : Nat) : Prop :=
  Inv key X Y (rowsAt E Gm la (ai + bi)) (X.drop ai) (Y.drop bi) ∧ ai ≤ ll ∧ bi ≤ Y.length ∧
    X.length = ll ∧ rowsAt E Gm (la + ll + bi) (Y.length - bi) = Y.drop bi ∧
    ∀ x, (x < la ∨ la + ll + Y.length ≤ x) ∧ ¬(P.b2s ≤ x ∧ x < P.b2e) → row E Gm x = row E G3 x

/-- `mergeExternal`'s extra state: the cache holds `X`, `buffer2` untouched. -/
def MergeX (G3 Gm Ch : Nat → Nat → Byte) (ll : Nat) (X : List (List Byte)) : Prop :=
  rowsAt E Ch 0 ll = X ∧ ∀ x, P.b2s ≤ x → x < P.b2e → row E Gm x = row E G3 x

/-- `mergeInternal`'s extra state: `buffer2[ai, ll)` the rest of `X`; `buffer2[0, ai)` and the
items `[la + ai + bi, la + ll + bi)` a permutation of `G3`'s `[la, la + ll)`; the rest of
`buffer2` untouched. -/
def MergeI (G3 Gm : Nat → Nat → Byte) (la ll : Nat) (X : List (List Byte)) (ai bi : Nat) : Prop :=
  rowsAt E Gm (P.b2s + ai) (ll - ai) = X.drop ai ∧
    (rowsAt E Gm P.b2s ai ++ rowsAt E Gm (la + ai + bi) (ll - ai)).Perm (rowsAt E G3 la ll) ∧
    ∀ x, P.b2s + ll ≤ x → x < P.b2e → row E Gm x = row E G3 x

end

end ZesuExec.Fn.SortBlock
