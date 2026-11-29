import ZesuExec.Fn.SortBlock.Level

/-!
# `std.sort.block.block` copies: the cache branches' model (programme plan S28)

The merge levels with `decimal_step < 512` (`block.zig` "if every A and B block will fit into the
cache") walk the level's ranges with the level's iterator: `decimal_step = decAt g`,
`numerator_step = numAt g` (group size `g`). `decAt_add`/`numAt_add`: one `nextRange` of the
level from range `i` (base index `i·g`) gives range `i + 1` (base index `(i+1)·g`).

A pair `A = [a, b)`, `B = [b, e)` of sorted runs, as `block.zig` handles it:
* `lt(B.last, A.first)`: the rotation `B ++ A` is a sorted permutation (`pair_rot`);
* not `lt(B.first, A.last)`: `A ++ B` is already sorted (`pair_keep`);
* otherwise `mergeExternal` through the cache (`Fn/MergeInPlace` `Inv`).
-/

namespace ZesuExec.Fn.SortBlock
open ZesuExec ZesuExec.Fn.MergeInPlace

/-! ## The level's iterator -/

section
variable {S R D : Nat}

/-- `k·R` split at `D`, `g·R` more added. -/
theorem add_mul_div_mod (hD : 0 < D) (a g : Nat) :
    (a + g) * R / D = a * R / D + g * R / D + (if numAt R D a + numAt R D g < D then 0 else 1) ∧
    numAt R D (a + g) = if numAt R D a + numAt R D g < D then numAt R D a + numAt R D g
      else numAt R D a + numAt R D g - D := by
  have h1 := Nat.div_add_mod (a * R) D
  have h2 := Nat.div_add_mod (g * R) D
  have r1 : a * R % D < D := Nat.mod_lt _ hD
  have r2 : g * R % D < D := Nat.mod_lt _ hD
  have he : (a + g) * R = (a * R % D + g * R % D) + D * (a * R / D + g * R / D) := by
    rw [Nat.add_mul, Nat.mul_add]; omega
  unfold numAt
  rw [he, Nat.add_mul_div_left _ _ hD, Nat.add_mul_mod_self_left]
  by_cases h : a * R % D + g * R % D < D
  · rw [if_pos h, if_pos h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; omega
  · rw [if_neg h, if_neg h]
    have e1 : (a * R % D + g * R % D) / D = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have e2 : (a * R % D + g * R % D) % D = a * R % D + g * R % D - D := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [e1, e2]; omega

theorem decAt_add (hD : 0 < D) (a g : Nat) :
    decAt S R D (a + g) = decAt S R D a + decAt S R D g +
      (if numAt R D a + numAt R D g < D then 0 else 1) := by
  unfold decAt
  rw [(add_mul_div_mod (R := R) hD a g).1, Nat.add_mul]; omega

theorem numAt_add (hD : 0 < D) (a g : Nat) :
    numAt R D (a + g) = if numAt R D a + numAt R D g < D then numAt R D a + numAt R D g
      else numAt R D a + numAt R D g - D :=
  (add_mul_div_mod hD a g).2

/-- One `nextRange` of the level of group size `g`: range `i` to range `i + 1`. -/
theorem lv_succ (hD : 0 < D) (g i : Nat) :
    lv S R D g (i + 1) = lv S R D g i + decAt S R D g +
      (if numAt R D (i * g) + numAt R D g < D then 0 else 1) ∧
    numAt R D ((i + 1) * g) = if numAt R D (i * g) + numAt R D g < D
      then numAt R D (i * g) + numAt R D g else numAt R D (i * g) + numAt R D g - D := by
  unfold lv
  rw [Nat.add_mul, Nat.one_mul]
  exact ⟨decAt_add hD _ _, numAt_add hD _ _⟩

/-- The ranges of a level are strictly increasing when every base range is nonempty. -/
theorem decAt_strict (hR : R < D) (hS : 0 < S) {k k' : Nat} (h : k < k') :
    decAt S R D k < decAt S R D k' := by
  have h1 := decAt_mono (S := S) hR (show k + 1 ≤ k' from h)
  rw [decAt_succ hR] at h1; omega

end

/-! ## A pair of sorted runs -/

section
variable {α : Type} {key : α → List Byte}

/-- `lt(B.last, A.first)` with both runs sorted: `B ++ A` is a sorted permutation of `A ++ B`. -/
theorem pair_rot {A B : List α} (hA : Sorted key A) (hB : Sorted key B)
    (h : ∀ a ∈ A, ∀ b ∈ B, ltBy key b a = true) : SortedPerm key (A ++ B) (B ++ A) := by
  refine ⟨List.perm_append_comm, ?_⟩
  unfold Sorted
  rw [List.pairwise_append]
  exact ⟨hB, hA, fun b hb a ha => leBy_of_lt (h a ha b hb)⟩

/-- Not `lt(B.first, A.last)` with both runs sorted: `A ++ B` is sorted. -/
theorem pair_keep {A B : List α} (hA : Sorted key A) (hB : Sorted key B)
    (h : ∀ a ∈ A, ∀ b ∈ B, leBy key a b) : Sorted key (A ++ B) := by
  unfold Sorted
  rw [List.pairwise_append]
  exact ⟨hA, hB, h⟩

/-- `≤` then `<` is `<`. -/
theorem lt_of_le_lt' {a b c : α} (h1 : leBy key a b) (h2 : ltBy key b c = true) :
    ltBy key a c = true := by
  cases h : ltBy key a c
  · have : leBy key c b := leBy_trans (h : leBy key c a) h1
    exact absurd h2 (by rw [show ltBy key b c = false from this]; decide)
  · rfl

/-- `lt(B.last, A.first)` for the runs' ends gives it for every pair. -/
theorem pair_rot_all {A B : List α} {a0 bl : α} (hA : Sorted key (a0 :: A)) (hB : Sorted key (B ++ [bl]))
    (h : ltBy key bl a0 = true) : ∀ a ∈ a0 :: A, ∀ b ∈ B ++ [bl], ltBy key b a = true := by
  intro a ha b hb
  have hba : leBy key b bl := by
    rcases List.mem_append.mp hb with hb | hb
    · exact (List.pairwise_append.mp hB).2.2 b hb bl (by simp)
    · simp at hb; subst hb; exact leBy_refl _
  have hab : leBy key a0 a := by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact leBy_refl _
    · exact List.rel_of_pairwise_cons hA ha
  exact lt_of_lt_le (lt_of_le_lt' hba h) hab

/-- Not `lt(B.first, A.last)` for the runs' ends gives `≤` for every pair. -/
theorem pair_keep_all {A B : List α} {al b0 : α} (hA : Sorted key (A ++ [al])) (hB : Sorted key (b0 :: B))
    (h : ltBy key b0 al = false) : ∀ a ∈ A ++ [al], ∀ b ∈ b0 :: B, leBy key a b := by
  intro a ha b hb
  have hal : leBy key a al := by
    rcases List.mem_append.mp ha with ha | ha
    · exact (List.pairwise_append.mp hA).2.2 a ha al (by simp)
    · simp at ha; subst ha; exact leBy_refl _
  have hb0 : leBy key b0 b := by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact leBy_refl _
    · exact List.rel_of_pairwise_cons hB hb
  exact leBy_trans (leBy_trans hal h) hb0

end

end ZesuExec.Fn.SortBlock
