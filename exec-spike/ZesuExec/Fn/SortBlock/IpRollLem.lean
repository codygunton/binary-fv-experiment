import ZesuExec.Fn.SortBlock.IpRoll

/-!
# `std.sort.block.block`: the pair merge's item transformers, step lemmas (programme plan S28, P3)

The byte loops' steps: a finished byte loop (`xchB a b E`) is `swapE` on the bytes of an element;
one more element of a `blockSwap` (`bswapG_succ`), of the tagging loop (`tagG_succ`), of a
reversal (`revG_succ`). Everything is stated on the bytes `o < E` of each element (`EqE`), which is
all `SliceIs` and the rows see.
-/

namespace ZesuExec.Fn.SortBlock
open ZesuExec ZesuExec.Fn.MergeInPlace

/-- `G`, `G'` agree on the first `E` bytes of every element. -/
def EqE (E : Nat) (G G' : Nat → Nat → Byte) : Prop := ∀ e o, o < E → G e o = G' e o

section
variable {E : Nat} {G G' : Nat → Nat → Byte}

theorem EqE.row (h : EqE E G G') (e : Nat) : row E G e = row E G' e := by
  unfold SortBlock.row; apply List.map_congr_left; intro o ho; exact h e o (List.mem_range.mp ho)

theorem EqE.rowsAt (h : EqE E G G') (a n : Nat) : rowsAt E G a n = rowsAt E G' a n := by
  unfold SortBlock.rowsAt; apply List.map_congr_left; intro t _; exact h.row _

theorem EqE.symm (h : EqE E G G') : EqE E G' G := fun e o ho => (h e o ho).symm

theorem EqE.trans {G'' : Nat → Nat → Byte} (h : EqE E G G') (h' : EqE E G' G'') : EqE E G G'' :=
  fun e o ho => (h e o ho).trans (h' e o ho)

/-- A finished byte loop exchanging elements `a`, `b` is `swapE`. -/
theorem xchB_full (a b : Nat) (G : Nat → Nat → Byte) : EqE E (xchB a b E G) (swapE G a b) := by
  intro e o ho
  simp only [xchB, swapE, if_pos ho]

/-- Close a goal of nested `if`s over byte functions by cases and arithmetic. -/
macro "ifs_omega" : tactic => `(tactic| (repeat' split) <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega))

/-- One more element of `blockSwap(x, y, ·)` (ranges disjoint, or `x = y`). -/
theorem bswapG_succ {x y i n : Nat} (G : Nat → Nat → Byte) (hi : i < n)
    (hd : x + n ≤ y ∨ y + n ≤ x ∨ x = y) :
    swapE (bswapG G x y i) (x + i) (y + i) = bswapG G x y (i + 1) := by
  funext e o
  simp only [swapE, bswapG]
  rcases hd with hd | hd | rfl <;> ifs_omega

theorem bswapG_zero (G : Nat → Nat → Byte) (x y : Nat) : bswapG G x y 0 = G := by
  funext e o; simp only [bswapG]; ifs_omega

theorem bswapG_self (G : Nat → Nat → Byte) (x n : Nat) : bswapG G x x n = G := by
  funext e o; simp only [bswapG]; ifs_omega

theorem tagG_zero (G : Nat → Nat → Byte) (t K : Nat) : tagG G t K 0 = G := by
  funext e o; simp [tagG]

/-- One more swap of the tagging loop (`k < t`, the blocks `t + q·K` after the tags). -/
theorem tagG_succ {t K k : Nat} (G : Nat → Nat → Byte) (hK : 0 < K) (hk : k < t) :
    swapE (tagG G t K k) k (t + k * K) = tagG G t K (k + 1) := by
  funext e o
  have hm : (t + k * K - t) % K = 0 := by rw [Nat.add_sub_cancel_left]; exact Nat.mul_mod_left _ _
  have hd : (t + k * K - t) / K = k := by rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hK]
  have key : ∀ e, t ≤ e → (e - t) % K = 0 → (e - t) / K = k → e = t + k * K := by
    intro e h1 h2 h3
    have := Nat.div_add_mod (e - t) K
    rw [h2, h3, Nat.add_zero, Nat.mul_comm] at this; omega
  simp only [swapE, tagG]
  repeat' split
  all_goals first
    | rfl
    | (exfalso; omega)
    | (congr 1 <;> omega)
    | (subst_vars; first | rfl | (rw [hd]) | (exfalso; omega) | (congr 1 <;> omega))
    | (exfalso; rename_i hA hB hC hD hE hF; exact hB (key e hF.1 hF.2.1 (by omega)))

theorem revG_zero (G : Nat → Nat → Byte) (x n : Nat) : revG G x n 0 = G := by
  funext e o; simp only [revG]; ifs_omega

/-- One more exchange of a reversal (`2·(i + 1) ≤ n`). -/
theorem revG_succ {x n i : Nat} (G : Nat → Nat → Byte) (hi : 2 * (i + 1) ≤ n) :
    swapE (revG G x n i) (x + i) (x + n - 1 - i) = revG G x n (i + 1) := by
  funext e o
  simp only [swapE, revG]
  ifs_omega

end

end ZesuExec.Fn.SortBlock
