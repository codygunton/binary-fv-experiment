import ZesuExec.Fn.MergeInPlace.Slice

/-!
# `sort.block.mergeInPlace__anon_10916`: the `u256` order as a byte-string key

The elements of this copy are `u256` (32 bytes, little-endian) ordered by `<` on numbers
(`lessThan` of `transition.BaTracker.computeHash`). As a key for the family's `lexLt` order an
element is its bytes most significant first (`u256Key x = x.reverse`): on 32-byte strings
`lexLt` is `<` on the big-endian values (`lexLt_beNat`), and the big-endian value of the reversed
bytes is the little-endian value, `L₀ + 2⁶⁴ L₁ + 2¹²⁸ L₂ + 2¹⁹² L₃` over the four `u64` limbs
(`beNat_key`). The compiled comparison compares the limbs from the top (`cmpW`); `ltBy_u256`
says it computes `ltBy u256Key`.
-/

namespace ZesuExec.Fn.MergeInPlace.C10916
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Fn.MergeInPlace

/-- The key of a `u256` element: its bytes, most significant first. -/
def u256Key (x : List Byte) : List Byte := x.reverse

/-- Big-endian value of a byte string. -/
def beNat : List Byte → Nat
  | [] => 0
  | b :: bs => b.toNat * 256 ^ bs.length + beNat bs

/-- Little-endian value of a byte string. -/
def leN : List Byte → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leN bs

theorem beNat_lt : ∀ l : List Byte, beNat l < 256 ^ l.length
  | [] => by simp [beNat]
  | b :: bs => by
    have ih := beNat_lt bs
    have hb : b.toNat < 256 := b.isLt
    have := Nat.mul_le_mul_right (256 ^ bs.length) (show b.toNat + 1 ≤ 256 by omega)
    rw [Nat.succ_mul] at this
    simp only [beNat, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (256 ^ bs.length) 256]; omega

/-- On strings of one length, `lexLt` is `<` on the big-endian values. -/
theorem lexLt_beNat : ∀ {a b : List Byte}, a.length = b.length →
    lexLt a b = decide (beNat a < beNat b)
  | [], [], _ => by simp [lexLt, beNat]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    have hl : xs.length = ys.length := by simpa using h
    have ih := lexLt_beNat hl
    have h1 := beNat_lt xs
    have h2 := beNat_lt ys
    simp only [lexLt, beNat]
    simp only [hl] at h1 ⊢
    generalize 256 ^ ys.length = P at h1 h2 ⊢
    by_cases hxy : x = y
    · subst hxy; rw [if_pos rfl, ih]; simp
    · rw [if_neg hxy]
      have hne : x.toNat ≠ y.toNat := fun h => hxy (BitVec.eq_of_toNat_eq h)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := Nat.mul_le_mul_right P (show x.toNat + 1 ≤ y.toNat by omega)
        rw [Nat.succ_mul] at this
        simp only [hlt, decide_true]; symm; simp only [decide_eq_true_eq]; omega
      · have := Nat.mul_le_mul_right P (show y.toNat + 1 ≤ x.toNat by omega)
        rw [Nat.succ_mul] at this
        simp only [show ¬ x.toNat < y.toNat by omega, decide_false]
        symm; simp only [decide_eq_false_iff_not]; omega

theorem beNat_append (l : List Byte) (b : Byte) : beNat (l ++ [b]) = beNat l * 256 + b.toNat := by
  induction l with
  | nil => simp [beNat]
  | cons a l ih =>
    simp only [List.cons_append, beNat, List.length_append, List.length_cons, List.length_nil,
      ih, Nat.pow_succ]
    rw [Nat.add_mul, Nat.mul_assoc]; omega

theorem beNat_reverse (l : List Byte) : beNat l.reverse = leN l := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.reverse_cons, beNat_append, ih, leN]; omega

theorem leN_append (a b : List Byte) : leN (a ++ b) = leN a + 256 ^ a.length * leN b := by
  induction a with
  | nil => simp [leN]
  | cons x a ih =>
    simp only [List.cons_append, leN, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ a.length)]; omega

theorem leN_lt : ∀ l : List Byte, leN l < 256 ^ l.length
  | [] => by simp [leN]
  | b :: bs => by
    have := leN_lt bs; have := b.isLt
    simp only [leN, List.length_cons, Nat.pow_succ]; omega

theorem toNat_ofBytesLE : ∀ bs : List Byte, bs.length ≤ 8 → (ofBytesLE bs).toNat = leN bs
  | [] => by simp [ofBytesLE, leN]
  | b :: bs => by
    intro h
    have ih := toNat_ofBytesLE bs (by simp at h; omega)
    have hl := leN_lt bs
    have hb := b.isLt
    have hp : 256 ^ bs.length ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by simp at h; omega)
    simp only [ofBytesLE, leN]
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, ih, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (a := b.toNat) (by omega), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (a := leN bs * 2 ^ 8) (by simp only [Nat.reducePow] at hp ⊢; omega),
      Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega),
      Nat.shiftLeft_eq]
    omega

theorem map_range'_byteList (f : Nat → Byte) : ∀ (k n : Nat), (List.range' k n).map f = byteList f k n
  | _, 0 => rfl
  | k, n + 1 => by simp [List.range'_succ, byteList, map_range'_byteList f (k + 1) n]

theorem length_byteList (f : Nat → Byte) : ∀ (k n : Nat), (byteList f k n).length = n
  | _, 0 => rfl
  | k, n + 1 => by simp [byteList, length_byteList f (k + 1) n]

theorem byteList_add (f : Nat → Byte) : ∀ (k a b : Nat),
    byteList f k (a + b) = byteList f k a ++ byteList f (k + a) b
  | k, 0, b => by simp [byteList]
  | k, a + 1, b => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [byteList, byteList_add f (k + 1) a b, List.cons_append]
    rw [show k + 1 + a = k + (a + 1) by omega]

/-- Limb `j` (bytes `8j … 8j+7`) of an element as a number. -/
abbrev limb (x : List Byte) (j : Nat) : Nat := (leWord x (8 * j)).toNat

/-- The value of an element's key: its four limbs. -/
theorem beNat_key (G : Nat → Nat → Byte) (e : Nat) :
    beNat (u256Key (el G e)) = limb (el G e) 0 + 18446744073709551616 * limb (el G e) 1 +
      340282366920938463463374607431768211456 * limb (el G e) 2 +
      6277101735386680763835789423207666416102355444464034512896 * limb (el G e) 3 := by
  unfold u256Key limb
  rw [beNat_reverse, show leN (el G e) = leN (byteList (G e) 0 32) by
    rw [el_range', map_range'_byteList],
    show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, byteList_add, byteList_add, byteList_add]
  simp only [leN_append, length_byteList, Nat.zero_add, Nat.reduceAdd, Nat.reducePow, Nat.reduceMul]
  rw [leWord_el G e (by omega), leWord_el G e (by omega), leWord_el G e (by omega),
    leWord_el G e (by omega)]
  have h8 : ∀ k, (ofBytesLE (byteList (G e) k 8)).toNat = leN (byteList (G e) k 8) :=
    fun k => toNat_ofBytesLE _ (by rw [length_byteList]; omega)
  simp only [h8]
  omega

/-- The compiled comparison: the limbs from the top, the first that differs decides. -/
def cmpW (x3 v3 x2 v2 x1 v1 x0 v0 : Word) : Bool :=
  if x3 = v3 then (if x2 = v2 then (if x1 = v1 then x0.ult v0 else x1.ult v1) else x2.ult v2)
  else x3.ult v3

theorem length_el (G : Nat → Nat → Byte) (e : Nat) : (el G e).length = 32 := by simp [el]

theorem limb_lt (x : List Byte) (j : Nat) : limb x j < 18446744073709551616 :=
  (leWord x (8 * j)).isLt

/-- **The order of `u256` elements is the limb comparison.** -/
theorem ltBy_u256 (G H : Nat → Nat → Byte) (a b : Nat) :
    ltBy u256Key (el G a) (el H b) =
      cmpW (leWord (el G a) 24) (leWord (el H b) 24) (leWord (el G a) 16) (leWord (el H b) 16)
        (leWord (el G a) 8) (leWord (el H b) 8) (leWord (el G a) 0) (leWord (el H b) 0) := by
  unfold ltBy
  rw [lexLt_beNat (by simp [u256Key, length_el]), beNat_key, beNat_key]
  have a0 := limb_lt (el G a) 0; have a1 := limb_lt (el G a) 1
  have a2 := limb_lt (el G a) 2; have a3 := limb_lt (el G a) 3
  have b0 := limb_lt (el H b) 0; have b1 := limb_lt (el H b) 1
  have b2 := limb_lt (el H b) 2; have b3 := limb_lt (el H b) 3
  unfold limb at *
  simp only [Nat.reduceMul] at *
  unfold cmpW
  simp only [BitVec.ult, BitVec.toNat_eq]
  generalize (leWord (el G a) 0).toNat = x0 at *
  generalize (leWord (el G a) 8).toNat = x1 at *
  generalize (leWord (el G a) 16).toNat = x2 at *
  generalize (leWord (el G a) 24).toNat = x3 at *
  generalize (leWord (el H b) 0).toNat = y0 at *
  generalize (leWord (el H b) 8).toNat = y1 at *
  generalize (leWord (el H b) 16).toNat = y2 at *
  generalize (leWord (el H b) 24).toNat = y3 at *
  by_cases e3 : x3 = y3 <;> by_cases e2 : x2 = y2 <;> by_cases e1 : x1 = y1 <;>
    simp only [e3, e2, e1, if_true, if_false] <;> (apply decide_eq_decide.mpr; omega)

end ZesuExec.Fn.MergeInPlace.C10916
