import ZesuExec.Fn.SortBlock.C10553.Runs
import ZesuExec.Fn.SortBlock.Pow2

/-!
# `sort.block.block__anon_10553`: `Iterator.init(len, 4)` at the entry (programme plan S28)

Leaf 0 of `runE` (`items.len ≥ 4`, exit at the loop head `B10553+0x2c8`) holds the iterator in
`s4` (`x20`, the denominator), `a5` (`x15`, the decimal step) and `a4` (`x14`, the numerator
step), computed from `a1` = `items.len` by the count-leading-zeros sequence at
`B10553+0x120 … B10553+0x24c`. `reg20_eq`, `reg15_eq`, `reg14_eq`: these are `denomS`, `stepS`,
`numerS` of `.var 11` (`Fn/SortBlock/Pow2`). `entry_iter`: for `4 ≤ items.len < 2^26` the
denominator `D = 2^(log2 len - 2)` has `4 D ≤ len < 8 D`, and the words are `D`, `len / D`,
`len % D`.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym

theorem reg20_eq : (runE_leaves[0]!).S.reg 20 = denomS (.var 11) := by decide
theorem reg15_eq : (runE_leaves[0]!).S.reg 15 = stepS (.var 11) := by decide
theorem reg14_eq : (runE_leaves[0]!).S.reg 14 = numerS (.var 11) := by decide

theorem entry_iter {m : Machine} (h4 : 4 ≤ len m) (h26 : len m < 2 ^ 26) :
    ∃ D, 0 < D ∧ 4 * D ≤ len m ∧ len m < 8 * D ∧ D = 2 ^ Nat.log2 D ∧
      ((runE_leaves[0]!).S.reg 20).eval (env0 cfg m) = w D ∧
      ((runE_leaves[0]!).S.reg 15).eval (env0 cfg m) = w (len m / D) ∧
      ((runE_leaves[0]!).S.reg 14).eval (env0 cfg m) = w (len m % D) := by
  have hv : (Sym.var 11).eval (env0 cfg m) = m.reg 11 := rfl
  obtain ⟨hd, hs, hn⟩ := iter_words (x := m.reg 11) h4 h26
  have hz : len m ≠ 0 := by omega
  have hb2 : 2 ≤ Nat.log2 (len m) := by
    rcases Nat.lt_or_ge (Nat.log2 (len m)) 2 with hc | hc
    · have := (Nat.log2_lt hz).1 hc; omega
    · exact hc
  have hlo := Nat.log2_self_le hz
  have hhi : len m < 2 ^ (Nat.log2 (len m) + 1) := Nat.lt_log2_self
  have hp : 2 ^ Nat.log2 (len m) = 4 * 2 ^ (Nat.log2 (len m) - 2) := by
    rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_add, Nat.add_sub_cancel' hb2]
  have hp1 : 2 ^ (Nat.log2 (len m) + 1) = 8 * 2 ^ (Nat.log2 (len m) - 2) := by
    rw [Nat.pow_succ, hp]; omega
  refine ⟨2 ^ (Nat.log2 (len m) - 2), Nat.two_pow_pos _, by omega, by omega,
    by rw [Nat.log2_two_pow], ?_, ?_, ?_⟩
  · rw [reg20_eq, denomS_eval, hv]; exact hd
  · rw [reg15_eq, stepS_eval, hv]; exact hs
  · rw [reg14_eq, numerS_eval, hv]; exact hn

end ZesuExec.Fn.SortBlock.C10553
