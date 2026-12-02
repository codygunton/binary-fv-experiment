import ZesuExec.Fn.MergeInPlace.Cuts

/-!
# `mergeInPlace` copies: word rewrites for the leaf tactics

The copies' leaf tactics rewrite 64-bit literals at or above `2^63` (`add_big`, `mul_big`,
`add_neg'`), word differences without wrap (`wsub_mod`) and register reads with a bound
discharged by `decide` (`reg_of_lt`). The same lemmas as `Fn/Rotate/Cuts.lean`'s, here so that the
copies import no module of another function but its `Spec.lean` (programme plan S38.5).
-/

namespace ZesuExec.Fn.MergeInPlace
open ZesuExec ZesuExec.Sym ZesuExec.Vc

/-- `reg_at` with the bound as a hypothesis (for `simp` with a discharger). -/
theorem reg_of_lt {env : Env} {S : SState} {m' : Machine} (hm : Match env S m') (r : Nat)
    (hr : r < 32) : m'.reg (Fin.ofNat 32 r) = (S.reg r).eval env := reg_at hm r hr

/-- Adding a literal at or above `2^63` is subtracting its negation (`simp` would otherwise
rewrite the 64-bit literal itself). -/
theorem add_big {x : Word} {n : Nat} (h1 : n < 2 ^ 64) (h2 : 2 ^ 63 ≤ n) :
    x + BitVec.ofNat 64 n = x - BitVec.ofNat 64 (2 ^ 64 - n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Multiplying by a literal at or above `2^63` is multiplying by its negation. -/
theorem mul_big {x : Word} {n : Nat} (h1 : n < 2 ^ 64) (h2 : 2 ^ 63 ≤ n) :
    x * BitVec.ofNat 64 n = - (x * BitVec.ofNat 64 (2 ^ 64 - n)) := by
  rw [← BitVec.mul_neg]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem add_neg' (y z : Word) : y + -z = y - z := (BitVec.sub_eq_add_neg y z).symm

/-- A word difference `n - a` without wrap, as `BitVec.toNat_sub` leaves it. -/
theorem wsub_mod {a n : Nat} (h : a ≤ n) (hn : n < 18446744073709551616) :
    (18446744073709551616 - a + n) % 18446744073709551616 = n - a := by
  omega

end ZesuExec.Fn.MergeInPlace
