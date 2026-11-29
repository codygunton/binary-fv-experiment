import ZesuExec.Fn.SortBlock.InPlace

/-!
# `std.sort.block.block`: the in-place level's buffer search and pull-out, pure steps (S28)

The model steps of phases P1/P2 of the in-place merge level (`block.zig` 329–535):

* `math.sqrt` (`std/math/sqrt.zig` `sqrt_int`, inlined): the first loop lowers `one` from `4^31`
  to the highest power of four `≤ L` (`sqp_*`); the second loop keeps `SqInv L k res op`
  (`res = R·2^(k+1)`, `op = L - R²`, `L < (R + 2^(k+1))²` with `one = 4^k`) and ends with
  `IsSqrt L res` (`sq_start`, `sq_step`, `sq_done`).
* Distinct sorted rows are strictly increasing (`strict_rows`): every comparison of the buffer
  search (`findLastForward`, `binaryLast`) and the pull-out (`findFirstBackward`, `binaryFirst`)
  in range 0 has a known result; `skip ≥ 1` (`skip_pos`).
* The pull-out rotations by zero are two reversals of the same range (`revG1`): `revG_step`
  (one more pair swapped, as the byte loop's `xchB` leaves it), `revG_rev` (the two full
  reversals are the identity).
-/

namespace ZesuExec.Fn.SortBlock
open ZesuExec ZesuExec.Fn.MergeInPlace

/-! ## `math.sqrt` -/

theorem sq_sq_add (a b : Nat) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm b a]; omega

theorem four_pow (k : Nat) : 4 ^ k = 2 ^ k * 2 ^ k := by
  rw [← Nat.mul_pow]

/-- The second loop's invariant at `one = 4^k`: a root `R` so far, `res = R·2^(k+1)`. -/
def SqInv (L k res op : Nat) : Prop :=
  ∃ R, res = R * 2 ^ (k + 1) ∧ op + R * R = L ∧ L < (R + 2 ^ (k + 1)) * (R + 2 ^ (k + 1))

/-- The first loop: `one = 4^j` lowered while `one > L` (`L < 4^(j+1)` throughout). -/
theorem sqp_step {L j : Nat} (h : L < 4 ^ j) (hL : 0 < L) : 0 < j ∧ L < 4 ^ (j - 1 + 1) := by
  rcases j with _ | j
  · simp at h; omega
  · exact ⟨by omega, by simpa using h⟩

/-- `4^(j+1) / 4 = 4^j` (`srli one, 2`). -/
theorem four_div (j : Nat) : 4 ^ (j + 1) / 4 = 4 ^ j := by
  rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]

/-- The first loop ends (`one ≤ L`): the second loop starts with `res = 0`, `op = L`. -/
theorem sq_start {L k : Nat} (h : L < 4 ^ (k + 1)) : SqInv L k 0 L :=
  ⟨0, by simp, by simp, by rw [four_pow] at h; simpa using h⟩

/-- One step of the second loop at `one = 4^(k+1)`: `c = (op ≥ res + one)`. -/
theorem sq_step {L k res op : Nat} (h : SqInv L (k + 1) res op) :
    SqInv L k (res / 2 + if res + 4 ^ (k + 1) ≤ op then 4 ^ (k + 1) else 0)
      (op - if res + 4 ^ (k + 1) ≤ op then res + 4 ^ (k + 1) else 0) := by
  unfold SqInv at *
  obtain ⟨R, hres, hop, hlt⟩ := h
  have ht : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have h4 : 4 ^ (k + 1) = 2 ^ (k + 1) * 2 ^ (k + 1) := four_pow _
  rw [ht] at hres hlt
  rw [h4]
  generalize 2 ^ (k + 1) = t at *
  subst hres
  have hd : R * (2 * t) / 2 = R * t := by
    rw [Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by decide)]
  rw [hd]
  have e1 := sq_sq_add R (2 * t)
  have e2 := sq_sq_add R t
  have e3 := sq_sq_add (R + t) t
  have e4 : R * (2 * t) = 2 * (R * t) := by rw [Nat.mul_left_comm]
  have e5 : 2 * t * (2 * t) = 4 * (t * t) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm t 2 t, ← Nat.mul_assoc]
  have e6 : (R + t) * t = R * t + t * t := Nat.add_mul _ _ _
  split
  · refine ⟨R + t, e6.symm, ?_, ?_⟩
    · rw [e2]; rw [e4] at *; omega
    · rw [show R + t + t = R + 2 * t by omega]; exact hlt
  · refine ⟨R, by simp, by omega, ?_⟩
    rw [e2]; rw [e4] at *; omega

/-- The last step (`one = 1`, then `one = 0`): `res` is `⌊√L⌋`. -/
theorem sq_done {L res op : Nat} (h : SqInv L 0 res op) :
    IsSqrt L (res / 2 + if res + 1 ≤ op then 1 else 0) := by
  unfold IsSqrt
  obtain ⟨R, hres, hop, hlt⟩ := h
  simp only [Nat.zero_add, Nat.pow_one] at hres hlt
  subst hres
  rw [Nat.mul_div_cancel _ (by decide)]
  have e1 := sq_sq_add R 2
  have e2 := sq_sq_add R 1
  have e3 := sq_sq_add (R + 1) 1
  split
  · constructor
    · rw [e2]; omega
    · rw [show R + 1 + 1 = R + 2 by omega]; exact hlt
  · simp only [Nat.add_zero]
    constructor
    · omega
    · rw [e2]; omega

/-! ## Distinct sorted rows -/

/-- Distinct sorted rows: an earlier row is below a later one. -/
theorem strict_rows {key : List Byte → List Byte} {E : Nat} {G : Nat → Nat → Byte} {a n : Nat}
    (hs : Sorted key (rowsAt E G a n)) (hd : ((rowsAt E G a n).map key).Nodup) {x y : Nat}
    (hxy : x < y) (hy : y < n) :
    ltBy key (row E G (a + x)) (row E G (a + y)) = true := by
  have hl : (rowsAt E G a n).length = n := by simp [rowsAt]
  have hx' : x < (rowsAt E G a n).length := by omega
  have hy' : y < (rowsAt E G a n).length := by omega
  have hle : leBy key (rowsAt E G a n)[x] (rowsAt E G a n)[y] :=
    List.pairwise_iff_getElem.mp hs x y hx' hy' hxy
  have hne : key (rowsAt E G a n)[x] ≠ key (rowsAt E G a n)[y] := by
    have := List.pairwise_iff_getElem.mp hd x y (by simpa using hx') (by simpa using hy') hxy
    simpa using this
  simp only [rowsAt, List.getElem_map, List.getElem_range] at hle hne
  unfold leBy ltBy at *
  rcases lexLt_total (key (row E G (a + x))) (key (row E G (a + y))) with h | h | h
  · exact h
  · exact absurd h hne
  · rw [h] at hle; exact absurd hle (by simp)

/-- `skip = max(len / unique, 1) ≥ 1` with `unique ≤ len`. -/
theorem skip_pos {l u : Nat} (hu : 0 < u) (h : u ≤ l) : 0 < l / u :=
  Nat.div_pos h hu

/-! ## Reversals -/

/-- The element at position `e` after `i` pairs of `[lo, lo + n)` reversed (`2i ≤ n`). -/
def rvIx (lo n i e : Nat) : Nat :=
  if lo ≤ e ∧ e < lo + i then lo + n - 1 - (e - lo)
  else if lo + n - i ≤ e ∧ e < lo + n then lo + (lo + n - 1 - e) else e

/-- `G` with the first `i` pairs of `[lo, lo + n)` exchanged. -/
def revG1 (lo n i : Nat) (G : Nat → Nat → Byte) : Nat → Nat → Byte := fun e o => G (rvIx lo n i e) o

theorem revG1_zero (lo n : Nat) (G : Nat → Nat → Byte) : revG1 lo n 0 G = G := by
  funext e o; simp only [revG1, rvIx]
  rw [if_neg (by omega), if_neg (by omega)]

theorem rvIx_step {lo n i : Nat} (hi : 2 * (i + 1) ≤ n) (e : Nat) :
    rvIx lo n (i + 1) e = if e = lo + i then lo + n - 1 - i
      else if e = lo + n - 1 - i then lo + i else rvIx lo n i e := by
  unfold rvIx
  repeat' split
  all_goals omega

theorem rvIx_lo {lo n i : Nat} (hi : 2 * (i + 1) ≤ n) : rvIx lo n i (lo + i) = lo + i := by
  unfold rvIx; repeat' split
  all_goals omega

theorem rvIx_hi {lo n i : Nat} (hi : 2 * (i + 1) ≤ n) :
    rvIx lo n i (lo + n - 1 - i) = lo + n - 1 - i := by
  unfold rvIx; repeat' split
  all_goals omega

/-- The byte loop's pair `i` done: positions `lo + i` and `lo + n - 1 - i` exchanged. -/
theorem revG_step {lo n i : Nat} (hi : 2 * (i + 1) ≤ n) (G : Nat → Nat → Byte) (e o : Nat) :
    revG1 lo n (i + 1) G e o =
      (if e = lo + i then revG1 lo n i G (lo + n - 1 - i) o
       else if e = lo + n - 1 - i then revG1 lo n i G (lo + i) o else revG1 lo n i G e o) := by
  simp only [revG1, rvIx_step hi, rvIx_lo hi, rvIx_hi hi]
  repeat' split
  all_goals rfl

/-- Two full reversals of the same range: the identity (a rotation by zero). -/
theorem revG_rev (lo n : Nat) (G : Nat → Nat → Byte) : revG1 lo n (n / 2) (revG1 lo n (n / 2) G) = G := by
  funext e o; simp only [revG1]
  congr 1
  unfold rvIx; repeat' split
  all_goals omega

end ZesuExec.Fn.SortBlock
