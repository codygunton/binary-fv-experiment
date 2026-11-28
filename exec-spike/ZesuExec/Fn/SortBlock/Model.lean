import ZesuExec.Fn.MergeInPlace.Model

/-!
# `std.sort.block.block`: the Lean model (programme plan S28, `OPEN/sortblock/STRATEGY.md` §3)

`block(T, items, context, lessThan)` (WikiSort, `std/sort/block.zig`, Zig 0.16) sorts `items`
in place. The order is the copy's key read through `lexLt` (`ltBy key`, the model of
`Fn/MergeInPlace/Model.lean`): for `__anon_10553` the key of a 104-byte `bal.EncodeEntry` is its
20-byte `address` (the comparator `computeHash…lessThan`, `Fn/BaLessThan`).

**The model.** `SortedPerm key xs ys`: `ys` is a permutation of `xs` and sorted (`Sorted key`,
pairwise not-above). Stability (`block` is stable) is not part of it: the one caller of
`__anon_10553` sorts entries whose addresses are distinct (`STATEMENTS.md` S28).

The algorithm lemmas proved here so far are the ones the short-input arms (`items.len < 4`)
use: two elements (`sortedPerm_two`) and the hard-coded insertion sort of three
(`sortedPerm_three`).
-/

namespace ZesuExec.Fn.SortBlock
open ZesuExec ZesuExec.Fn.MergeInPlace

/-- **The model.** `ys` is a sorted permutation of `xs`. -/
def SortedPerm {α : Type} (key : α → List Byte) (xs ys : List α) : Prop :=
  ys.Perm xs ∧ Sorted key ys

section
variable {α : Type} {key : α → List Byte}

theorem sortedPerm_nil : SortedPerm key ([] : List α) [] := ⟨List.Perm.refl _, List.Pairwise.nil⟩

theorem sortedPerm_one (a : α) : SortedPerm key [a] [a] :=
  ⟨List.Perm.refl _, List.pairwise_singleton _ _⟩

/-- `lt b a` is false: `a` is not above `b`. -/
theorem leBy_of_not_lt {a b : α} (h : ltBy key b a = false) : leBy key a b := h

/-- Two elements: swapped exactly when the second is below the first. -/
theorem sortedPerm_two (a b : α) :
    SortedPerm key [a, b] (if ltBy key b a then [b, a] else [a, b]) := by
  by_cases h : ltBy key b a = true
  · rw [if_pos h]
    exact ⟨List.Perm.swap _ _ _, List.pairwise_pair.mpr (leBy_of_lt h)⟩
  · rw [if_neg h]
    exact ⟨List.Perm.refl _, List.pairwise_pair.mpr (by simpa using h)⟩

/-- The hard-coded insertion sort of `block` for three elements:
`if lt x1 x0 swap 0 1; if lt x2 x1 { swap 1 2; if lt x1 x0 swap 0 1 }`. -/
def ins3 (key : α → List Byte) (l : List α) : List α :=
  match l with
  | [a, b, c] =>
    let (a, b) := if ltBy key b a then (b, a) else (a, b)
    if ltBy key c b then
      if ltBy key c a then [c, a, b] else [a, c, b]
    else [a, b, c]
  | l => l

theorem sortedPerm_three (a b c : α) : SortedPerm key [a, b, c] (ins3 key [a, b, c]) := by
  have hle := @leBy_of_lt α key
  have tr := @leBy_trans α key
  have p3 : ∀ x y z : α, leBy key x y → leBy key x z → leBy key y z →
      List.Pairwise (leBy key) [x, y, z] := fun x y z h1 h2 h3 => by
    simp only [List.pairwise_cons, List.mem_cons, List.mem_singleton, forall_eq_or_imp, forall_eq,
      List.not_mem_nil, false_implies, implies_true, and_true, List.Pairwise.nil]
    exact ⟨⟨h1, h2⟩, h3⟩
  unfold ins3 SortedPerm Sorted
  by_cases hba : ltBy key b a = true
  · simp only [hba, if_true]
    by_cases hca : ltBy key c a = true
    · simp only [hca, if_true]
      by_cases hcb : ltBy key c b = true
      · simp only [hcb, if_true]
        exact ⟨by simpa using List.reverse_perm [a, b, c], p3 _ _ _ (hle hcb) (hle hca) (hle hba)⟩
      · simp only [Bool.not_eq_true] at hcb
        simp only [hcb, Bool.false_eq_true, if_false]
        exact ⟨(List.Perm.cons b (List.Perm.swap a c [])).trans (List.Perm.swap a b [c]),
          p3 _ _ _ (hcb) (hle hba) (hle hca)⟩
    · simp only [Bool.not_eq_true] at hca
      simp only [hca, Bool.false_eq_true, if_false]
      exact ⟨List.Perm.swap a b [c],
          p3 _ _ _ (hle hba) (tr (hle hba) hca) (hca)⟩
  · simp only [Bool.not_eq_true] at hba
    simp only [hba, Bool.false_eq_true, if_false]
    by_cases hcb : ltBy key c b = true
    · simp only [hcb, if_true]
      by_cases hca : ltBy key c a = true
      · simp only [hca, if_true]
        exact ⟨(List.Perm.swap a c [b]).trans (List.Perm.cons a (List.Perm.swap b c [])),
          p3 _ _ _ (hle hca) (hle hcb) (hba)⟩
      · simp only [Bool.not_eq_true] at hca
        simp only [hca, Bool.false_eq_true, if_false]
        exact ⟨List.Perm.cons a (List.Perm.swap b c []),
          p3 _ _ _ (hca) (hba) (hle hcb)⟩
    · simp only [Bool.not_eq_true] at hcb
      simp only [hcb, Bool.false_eq_true, if_false]
      exact ⟨List.Perm.refl _,
          p3 _ _ _ (hba) (tr hba hcb) (hcb)⟩

end

end ZesuExec.Fn.SortBlock
