import ZesuExec.Fn.SortBlock.Level

/-!
# `std.sort.block.block`: the in-place merge level, shared definitions (programme plan S28)

A merge level whose `decimal_step` `L = iterator.length()` is at least the cache's 512 elements
runs WikiSort's in-place block merge (`block.zig` 319–751). With distinct keys (the per-copy flag
`keysDistinct`, `STATEMENTS.md` S28) it takes one path through the buffer search:

* `block_size = s` with `IsSqrt L s` (`math.sqrt`), `buffer_size = L / s + 1` (`ipBuf`);
* `find = buffer_size` when `s ≤ 512` (every A block fits the cache), else `2 · buffer_size`
  (`ipFind`); `find > L` never holds for `L ≥ 512` (`two_buf_le`), so `find_separately` is off;
* the first A range (range 0 of the level) holds `find` distinct sorted values at its start, so
  the search stops there: `pull[0] = {from = find - 1, to = 0, count = find, range = [0, B.end)}`,
  `pull[1]` stays zero, `buffer1 = [0, buffer_size)`, `buffer2 = [buffer_size, find)` (empty when
  `s ≤ 512`). The B-side search, the largest-buffer arm and `mergeInPlace` are not reached.
* After the pull-out (rotations by zero: the values are already in place) `buffer_size` is
  `ipBuf L` in both cases and `block_size = L / ipBuf L + 1` (`ipBlk`).

`IpPair` is the items' state at the pair loop's head: pairs before `j` merged (pair 0 without the
`find` buffer elements at its start), the rest still sorted at group size `g`, `buffer1` as at
the level's start and `buffer2` a permutation of it. At the loop's end (`j` the number of pairs)
the second buffer is insertion-sorted and the buffer redistributed into pair 0 (`MInv (2g)`).
-/

namespace ZesuExec.Fn.SortBlock
open ZesuExec ZesuExec.Fn.MergeInPlace

/-! ## Sizes -/

/-- `s` is `⌊√L⌋`. -/
def IsSqrt (L s : Nat) : Prop := s * s ≤ L ∧ L < (s + 1) * (s + 1)

/-- `buffer_size = L / block_size + 1`. -/
def ipBuf (L s : Nat) : Nat := L / s + 1

/-- The number of unique values the level pulls out. -/
def ipFind (L s : Nat) : Nat := if s ≤ 512 then ipBuf L s else 2 * ipBuf L s

/-- `block_size` after the pull-out (`buffer_size` is then `ipBuf L s`). -/
def ipBlk (L s : Nat) : Nat := L / ipBuf L s + 1

theorem sqrt_ge (h : IsSqrt L s) (hL : 512 ≤ L) : 21 < s := by
  obtain ⟨-, h2⟩ := h
  rcases Nat.lt_or_ge 21 s with hc | hc
  · exact hc
  · have : (s + 1) * (s + 1) ≤ 22 * 22 := Nat.mul_le_mul (by omega) (by omega)
    omega

theorem div_sqrt_le (h : IsSqrt L s) (hs : 0 < s) : L / s ≤ s + 2 := by
  obtain ⟨-, h2⟩ := h
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hs]
  simp only [Nat.mul_add, Nat.mul_one, Nat.succ_mul] at h2 ⊢
  omega

/-- Both buffers fit in `L` elements: `find > iterator.length()` is false (`find_separately` off). -/
theorem two_buf_le (h : IsSqrt L s) (hL : 512 ≤ L) : 2 * ipBuf L s ≤ L := by
  have h22 := sqrt_ge h hL
  have hd := div_sqrt_le h (by omega)
  have : 3 * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
  have := h.1
  unfold ipBuf; omega

theorem ipBuf_le (h : IsSqrt L s) (hL : 512 ≤ L) : ipBuf L s ≤ L := by
  have := two_buf_le h hL; omega

theorem ipFind_le (h : IsSqrt L s) (hL : 512 ≤ L) : ipFind L s ≤ L := by
  have := two_buf_le h hL; unfold ipFind; split <;> omega

theorem ipBuf_le_find : ipBuf L s ≤ ipFind L s := by unfold ipFind; split <;> omega

/-! ## Distinct keys -/

/-- A permutation of rows with distinct keys has distinct keys. -/
theorem nodup_keys_perm {key : List Byte → List Byte} {xs ys : List (List Byte)} (h : ys.Perm xs)
    (hd : (xs.map key).Nodup) : (ys.map key).Nodup :=
  (h.map key).nodup_iff.mpr hd

/-! ## The pair loop's invariant -/

section
variable (c : Cfg) (G0 : Nat → Nat → Byte) (S R D : Nat)

/-- At the pair loop's head, after `j` pairs of the level of group size `g`; `F` elements pulled
out (`ipFind`), the first `bs` of them `buffer1` (`ipBuf`), `G1` the items at the level's start. -/
def IpPair (g F bs j : Nat) (G1 Gc : Nat → Nat → Byte) : Prop :=
  (rowsAt c.E Gc 0 (D * S + R)).Perm (rowsAt c.E G0 0 (D * S + R)) ∧
  rowsAt c.E Gc 0 bs = rowsAt c.E G1 0 bs ∧
  (rowsAt c.E Gc bs (F - bs)).Perm (rowsAt c.E G1 bs (F - bs)) ∧
  (0 < j → Sorted c.key (rowsAt c.E Gc F (lv S R D (2 * g) 1 - F))) ∧
  (∀ i, 0 < i → i < j → Sorted c.key (lvRows c.E Gc S R D (2 * g) i)) ∧
  ∀ i, 2 * j ≤ i → (i + 1) * g ≤ D → Sorted c.key (lvRows c.E Gc S R D g i)

end

end ZesuExec.Fn.SortBlock
