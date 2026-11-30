import ZesuExec.Fn.SortBlock.C9057.Runs
import ZesuExec.Fn.SortBlock.Pow2

/-!
# `sort.block.block__anon_9057`: `Iterator.init(len, 4)` at the entry (programme plan S28)

Leaf 0 of `runE` (`items.len ≥ 4`, exit at the loop head `B9057+0x24c`) holds the iterator in `s6`
(`x22`, the denominator), `s8` (`x24`, the decimal step) and frame slot `128` (the numerator step)
computed from `a1` = `items.len` by the count-leading-zeros sequence at `B9057+0x100 … B9057+0x1bc`
(the shared `Fn/SortBlock/Pow2.lean`: `reg22_eq`, `reg24_eq`, `slot128_eq` by `decide`).

The shared `iter_words` is stated for `len < 2^26` (`__anon_10553`'s 104-byte elements); this
copy's 24-byte elements allow `len < 2^28`, so `smear_eq28`, `closed_words28`, `iter_words28` restate
its last three lemmas for `b < 28` (a copy of 40 lines: widening the shared lemmas would rebuild
and re-check 10553's leaves).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym

theorem smear_pow28 : ∀ b < 28, smear (w (2 ^ b)) = w (2 ^ (b + 1) - 1) := by decide

theorem smear_eq28 {x : Word} {b : Nat} (hb : b < 28) (h1 : 2 ^ b ≤ x.toNat)
    (h2 : x.toNat < 2 ^ (b + 1)) : smear x = w (2 ^ (b + 1) - 1) := by
  have hr : x.toNat - 2 ^ b < 2 ^ b := by rw [Nat.pow_succ] at h2; omega
  have hx : x = w (2 ^ b) ||| w (x.toNat - 2 ^ b) := by
    have h := Nat.two_pow_add_eq_or_of_lt hr 1
    rw [Nat.mul_one, Nat.add_sub_cancel' h1] at h
    rw [← BitVec.ofNat_or, ← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlt : (w (x.toNat - 2 ^ b)).toNat < 2 ^ b := by
    rw [BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hr
  rw [hx, smear_or, smear_pow28 b hb, fill_or (by omega) (smear_lt hlt)]

theorem closed_words28 : ∀ b < 28, 2 ≤ b →
    denomOf (w (2 ^ (b + 1) - 1)) = w (2 ^ (b - 2)) ∧
    (shamtOf (w (2 ^ (b + 1) - 1))).toNat % 64 = b - 2 := by decide

theorem iter_words28 {x : Word} (h4 : 4 ≤ x.toNat) (h28 : x.toNat < 2 ^ 28) :
    let D := 2 ^ (Nat.log2 x.toNat - 2)
    denomW x = w D ∧ stepW x = w (x.toNat / D) ∧ numerW x = w (x.toNat % D) := by
  intro D
  have hn : x.toNat ≠ 0 := by omega
  have hb28 : Nat.log2 x.toNat < 28 := (Nat.log2_lt hn).2 h28
  have hb2 : 2 ≤ Nat.log2 x.toNat := by
    rcases Nat.lt_or_ge (Nat.log2 x.toNat) 2 with hc | hc
    · have := (Nat.log2_lt hn).1 hc; omega
    · exact hc
  have hs := smear_eq28 hb28 (Nat.log2_self_le hn) Nat.lt_log2_self
  obtain ⟨hd, hk⟩ := closed_words28 _ hb28 hb2
  have hD : denomW x = w D := by rw [denomW, hs, hd]
  have hDlt : D < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega))
    (by decide : 2 ^ 28 < 2 ^ 64)
  refine ⟨hD, ?_, ?_⟩
  · rw [stepW, hs, hk]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]
  · rw [numerW, hD]
    apply BitVec.eq_of_toNat_eq
    have hD1 : 1 ≤ D := Nat.one_le_two_pow
    have hwD : (w D).toNat = D := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDlt]
    have h1 : (1 : Word).toNat = 1 := rfl
    rw [BitVec.toNat_and, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hwD, h1]; exact hD1),
      hwD, h1, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod x.toNat (Nat.log2 x.toNat - 2),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt)]

theorem reg22_eq : (runE_leaves[0]!).S.reg 22 = denomS (.var 11) := by decide
theorem reg24_eq : (runE_leaves[0]!).S.reg 24 = stepS (.var 11) := by decide
theorem mem_eq : (runE_leaves[0]!).S.mem.take 5 =
    [⟨0, 112, 8, stepS (.var 11)⟩, ⟨0, 120, 8, denomS (.var 11)⟩, ⟨0, 128, 8, numerS (.var 11)⟩,
      ⟨0, 104, 8, .var 11⟩, ⟨0, 248, 8, .ptr 1 0⟩] := by decide

theorem entry_iter {m : Machine} (h4 : 4 ≤ len m) (h28 : len m < 2 ^ 28) :
    ∃ D, 0 < D ∧ 4 * D ≤ len m ∧ len m < 8 * D ∧ D = 2 ^ Nat.log2 D ∧
      (denomS (.var 11)).eval (env0 cfg m) = w D ∧
      (stepS (.var 11)).eval (env0 cfg m) = w (len m / D) ∧
      (numerS (.var 11)).eval (env0 cfg m) = w (len m % D) := by
  have hv : (Sym.var 11).eval (env0 cfg m) = m.reg 11 := rfl
  obtain ⟨hd, hs, hn⟩ := iter_words28 (x := m.reg 11) h4 h28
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
  · rw [denomS_eval, hv]; exact hd
  · rw [stepS_eval, hv]; exact hs
  · rw [numerS_eval, hv]; exact hn

end ZesuExec.Fn.SortBlock.C9057
