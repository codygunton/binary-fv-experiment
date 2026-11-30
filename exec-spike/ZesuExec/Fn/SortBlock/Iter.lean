import ZesuExec.Fn.SortBlock.Model

/-!
# `std.sort.block.block`: the range iterator of the sorting-network loop (programme plan S28)

`Iterator.init(len, 4)` of `std/sort/block.zig` sets `denominator = floorPowerOfTwo(len) / 4`
(`D`), `decimal_step = len / D` (`S`) and `numerator_step = len % D` (`R`); each `nextRange` adds
`S` to `decimal` and `R` to `numerator`, and moves one from `numerator` to `decimal` when
`numerator ≥ D`. After `k` ranges `decimal` is `decAt S R D k = k·S + ⌊k·R / D⌋` and `numerator`
is `numAt R D k = k·R mod D`; range `k` is `[decAt k, decAt (k+1))`.

The compiled loop at `B10553+0x2c8` of `__anon_10553` keeps `numerator + R` (`s3`) and tests
`numerator + R < D` (`sltu`): `numAt_succ`, `decAt_succ` are those two steps. `decAt_D`: after
`D` ranges `decimal = D·S + R = len`, the loop's end; `decAt_lt_len`: before, `decimal < len`.
-/

namespace ZesuExec.Fn.SortBlock

/-- `decimal` after `k` ranges. -/
def decAt (S R D k : Nat) : Nat := k * S + k * R / D

/-- `numerator` after `k` ranges. -/
def numAt (R D k : Nat) : Nat := k * R % D

section
variable {S R D : Nat}

/-- `k·R` split at `D`, one more `R` added. -/
theorem succ_mul_div_mod (hR : R < D) (k : Nat) :
    (k + 1) * R / D = k * R / D + (if numAt R D k + R < D then 0 else 1) ∧
    numAt R D (k + 1) = if numAt R D k + R < D then numAt R D k + R else numAt R D k + R - D := by
  have hD : 0 < D := by omega
  have hdm := Nat.div_add_mod (k * R) D
  have hr : k * R % D < D := Nat.mod_lt _ hD
  have he : (k + 1) * R = (k * R % D + R) + D * (k * R / D) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  unfold numAt
  rw [he, Nat.add_mul_div_left _ _ hD, Nat.add_mul_mod_self_left]
  by_cases h : k * R % D + R < D
  · rw [if_pos h, if_pos h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; omega
  · rw [if_neg h, if_neg h]
    have h1 : (k * R % D + R) / D = 1 := by
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    have h2 : (k * R % D + R) % D = k * R % D + R - D := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]; omega

theorem numAt_succ (hR : R < D) (k : Nat) :
    numAt R D (k + 1) = if numAt R D k + R < D then numAt R D k + R else numAt R D k + R - D :=
  (succ_mul_div_mod hR k).2

theorem decAt_succ (hR : R < D) (k : Nat) :
    decAt S R D (k + 1) = decAt S R D k + S + (if numAt R D k + R < D then 0 else 1) := by
  unfold decAt
  rw [(succ_mul_div_mod hR k).1, Nat.add_mul, Nat.one_mul]; omega

theorem numAt_lt (hD : 0 < D) (k : Nat) : numAt R D k < D := Nat.mod_lt _ hD

theorem decAt_zero : decAt S R D 0 = 0 := by simp [decAt]

/-- After `D` ranges, `decimal` is `len`. -/
theorem decAt_D (hR : R < D) : decAt S R D D = D * S + R := by
  unfold decAt
  have hD : 0 < D := by omega
  rw [Nat.mul_comm D R, Nat.mul_div_cancel _ hD]

theorem decAt_mono (hR : R < D) {k k' : Nat} (h : k ≤ k') : decAt S R D k ≤ decAt S R D k' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [decAt_succ hR]; omega

/-- Before `D` ranges, `decimal < len`. -/
theorem decAt_lt_len (hR : R < D) (hS : 0 < S) {k : Nat} (hk : k < D) :
    decAt S R D k < D * S + R := by
  have h1 : decAt S R D (k + 1) ≤ decAt S R D D := decAt_mono hR hk
  rw [decAt_succ hR, decAt_D hR] at h1
  omega

/-- The length of range `k` is `S` or `S + 1`. -/
theorem decAt_len (hR : R < D) (k : Nat) :
    decAt S R D (k + 1) - decAt S R D k = S + (if numAt R D k + R < D then 0 else 1) := by
  rw [decAt_succ hR]; omega

end

end ZesuExec.Fn.SortBlock
