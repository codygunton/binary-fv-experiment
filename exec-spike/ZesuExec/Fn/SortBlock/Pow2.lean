import ZesuExec.Fn.SortBlock.Spec
import ZesuExec.Sym.Env

/-!
# `Iterator.init(len, 4)` of `std.sort.block.block`: the count-leading-zeros sequence (programme plan S28)

Every compiled copy of `block` computes `power_of_two = floorPowerOfTwo(items.len)` inline at its
entry: smear `x | x >> 1 | … | x >> 32`, `not`, a SWAR popcount (masks `0x5555…`, `0x3333…`,
`0x0f0f…`, multiply by `0x0101…`, `>> 56`) giving `clz(x)`, then `1 << (clz ^ 63)`. From it the
denominator `power_of_two >> 2`, the decimal step `x >> sext32(61 - clz)` and the numerator step
`(denominator - 1) & x`.

`smearS`, `clzS`, `denomS`, `stepS`, `numerS` are the symbolic values the executor builds from an
entry value `s` (a copy proves its leaf's registers equal them by `decide`); `*_eval` turn them into
the word functions `smear`, `clzOf`, `denomW`, `stepW`, `numerW`. `iter_words`: for
`4 ≤ x < 2^26`, with `b = log2 x` and `D = 2^(b-2)`, the three words are `w D`, `w (x / D)` and
`w (x % D)`.
-/

namespace ZesuExec.Fn.SortBlock
open ZesuExec ZesuExec.Sym

/-! ## Word functions -/

/-- One smear step `a | a >> k`. -/
def orShr (k : Nat) (a : Word) : Word := a ||| a >>> k

/-- `x | x >> 1 | x >> 2 | …`: every bit at or below the highest set bit of `x`. -/
def smear (x : Word) : Word := orShr 32 (orShr 16 (orShr 8 (orShr 4 (orShr 2 (orShr 1 x)))))

/-- The three SWAR popcount steps. -/
def swar1 (y : Word) : Word := y - ((y >>> 1) &&& 0x5555555555555555)
def swar2 (y : Word) : Word := (y &&& 0x3333333333333333) + ((y >>> 2) &&& 0x3333333333333333)
def swar3 (y : Word) : Word :=
  (((y + (y >>> 4)) &&& 0x0f0f0f0f0f0f0f0f) * 0x0101010101010101) >>> 56

/-- The popcount of `not s`: `clz(x)` for `s = smear x`. -/
def clzOf (s : Word) : Word := swar3 (swar2 (swar1 (~~~s)))

/-- `(1 << (clz ^ 63)) >> 2` from the smear. -/
def denomOf (s : Word) : Word := ((1 : Word) <<< ((clzOf s ^^^ 63).toNat % 64)) >>> 2

/-- The decimal step's shift amount `sext32(61 - clz)` from the smear. -/
def shamtOf (s : Word) : Word := ((61 - clzOf s).setWidth 32).signExtend 64

/-- The denominator `power_of_two >> 2`. -/
def denomW (x : Word) : Word := denomOf (smear x)
/-- The decimal step `x >> sext32(61 - clz)`. -/
def stepW (x : Word) : Word := x >>> ((shamtOf (smear x)).toNat % 64)
/-- The numerator step `(denominator - 1) & x`. -/
def numerW (x : Word) : Word := (denomW x - 1) &&& x

/-! ## Symbolic values -/

def orShrS (k : Nat) (a : Sym) : Sym := .bin .or a (.bin .srl a (.lit k))
def smearS (s : Sym) : Sym :=
  orShrS 32 (orShrS 16 (orShrS 8 (orShrS 4 (orShrS 2 (orShrS 1 s)))))
def swar1S (y : Sym) : Sym := .bin .sub y (.bin .and (.bin .srl y (.lit 1)) (.lit 0x5555555555555555))
def swar2S (y : Sym) : Sym :=
  .bin .add (.bin .and y (.lit 0x3333333333333333))
    (.bin .and (.bin .srl y (.lit 2)) (.lit 0x3333333333333333))
def swar3S (y : Sym) : Sym :=
  .bin .srl (.bin .mul (.bin .and (.bin .add y (.bin .srl y (.lit 4))) (.lit 0x0f0f0f0f0f0f0f0f))
    (.lit 0x0101010101010101)) (.lit 56)
def clzS (s : Sym) : Sym := swar3S (swar2S (swar1S (.bin .xor (smearS s) (.lit (2 ^ 64 - 1)))))
def denomS (s : Sym) : Sym := .bin .srl (.bin .sll (.lit 1) (.bin .xor (clzS s) (.lit 63))) (.lit 2)
def stepS (s : Sym) : Sym := .bin .srl s (.sext 32 (.bin .sub (.lit 61) (clzS s)))
def numerS (s : Sym) : Sym := .bin .and (.bin .add (denomS s) (.lit (2 ^ 64 - 1))) s

section
variable (env : Env)

theorem orShrS_eval (k : Nat) (hk : k < 64) (a : Sym) :
    (orShrS k a).eval env = orShr k (a.eval env) := by
  simp only [orShrS, orShr, Sym.eval_bin, Sym.eval_lit, BinOp.eval, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk]

theorem smearS_eval (s : Sym) : (smearS s).eval env = smear (s.eval env) := by
  simp only [smearS, smear, orShrS_eval env _ (by decide : (32 : Nat) < 64),
    orShrS_eval env _ (by decide : (16 : Nat) < 64), orShrS_eval env _ (by decide : (8 : Nat) < 64),
    orShrS_eval env _ (by decide : (4 : Nat) < 64), orShrS_eval env _ (by decide : (2 : Nat) < 64),
    orShrS_eval env _ (by decide : (1 : Nat) < 64)]

theorem swar1S_eval (y : Sym) : (swar1S y).eval env = swar1 (y.eval env) := rfl
theorem swar2S_eval (y : Sym) : (swar2S y).eval env = swar2 (y.eval env) := rfl
theorem swar3S_eval (y : Sym) : (swar3S y).eval env = swar3 (y.eval env) := rfl

theorem clzS_eval (s : Sym) : (clzS s).eval env = clzOf (smear (s.eval env)) := by
  have h : (BitVec.ofNat 64 (2 ^ 64 - 1) : Word) = BitVec.allOnes 64 := by decide
  simp only [clzS, clzOf, swar3S_eval, swar2S_eval, swar1S_eval, Sym.eval_bin, Sym.eval_lit,
    BinOp.eval, smearS_eval, h, BitVec.xor_allOnes]

theorem denomS_eval (s : Sym) : (denomS s).eval env = denomW (s.eval env) := by
  simp only [denomS, Sym.eval_bin, Sym.eval_lit, BinOp.eval, clzS_eval, denomW, denomOf]
  rfl

theorem stepS_eval (s : Sym) : (stepS s).eval env = stepW (s.eval env) := by
  simp only [stepS, Sym.eval_bin, Sym.eval_lit, Sym.eval_sext, BinOp.eval, clzS_eval, stepW,
    shamtOf]
  rfl

theorem numerS_eval (s : Sym) : (numerS s).eval env = numerW (s.eval env) := by
  have h : (BitVec.ofNat 64 (2 ^ 64 - 1) : Word) = -1 := by decide
  simp only [numerS, Sym.eval_bin, Sym.eval_lit, BinOp.eval, denomS_eval, numerW, h,
    BitVec.sub_eq_add_neg]

end

/-! ## The smear of `x` with highest bit `b` -/

theorem orShr_or (k : Nat) (a c : Word) : orShr k (a ||| c) = orShr k a ||| orShr k c := by
  simp only [orShr, BitVec.ushiftRight_or_distrib]
  ac_rfl

theorem smear_or (a c : Word) : smear (a ||| c) = smear a ||| smear c := by
  simp only [smear, orShr_or]

theorem orShr_lt {a : Word} {b : Nat} (k : Nat) (h : a.toNat < 2 ^ b) :
    (orShr k a).toNat < 2 ^ b := by
  rw [orShr, BitVec.toNat_or, BitVec.toNat_ushiftRight]
  exact Nat.or_lt_two_pow h (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) h)

theorem smear_lt {a : Word} {b : Nat} (h : a.toNat < 2 ^ b) : (smear a).toNat < 2 ^ b :=
  orShr_lt _ (orShr_lt _ (orShr_lt _ (orShr_lt _ (orShr_lt _ (orShr_lt _ h)))))

/-- The smear of `2^b` for the `b` below `2^26`. -/
theorem smear_pow : ∀ b < 26, smear (w (2 ^ b)) = w (2 ^ (b + 1) - 1) := by decide

theorem fill_or {c : Word} {b : Nat} (hb : b < 63) (h : c.toNat < 2 ^ b) :
    w (2 ^ (b + 1) - 1) ||| c = w (2 ^ (b + 1) - 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : 2 ^ (b + 1) - 1 < 2 ^ 64 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show b + 1 ≤ 64 by omega); omega
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < b + 1
  · simp [hi]
  · have : c.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, this]

theorem smear_eq {x : Word} {b : Nat} (hb : b < 26) (h1 : 2 ^ b ≤ x.toNat)
    (h2 : x.toNat < 2 ^ (b + 1)) : smear x = w (2 ^ (b + 1) - 1) := by
  have hr : x.toNat - 2 ^ b < 2 ^ b := by rw [Nat.pow_succ] at h2; omega
  have hx : x = w (2 ^ b) ||| w (x.toNat - 2 ^ b) := by
    have h := Nat.two_pow_add_eq_or_of_lt hr 1
    rw [Nat.mul_one, Nat.add_sub_cancel' h1] at h
    rw [← BitVec.ofNat_or, ← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlt : (w (x.toNat - 2 ^ b)).toNat < 2 ^ b := by
    rw [BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hr
  rw [hx, smear_or, smear_pow b hb, fill_or (by omega) (smear_lt hlt)]

/-! ## The three words -/

/-- After the smear everything is a closed word. -/
theorem closed_words : ∀ b < 26, 2 ≤ b →
    denomOf (w (2 ^ (b + 1) - 1)) = w (2 ^ (b - 2)) ∧
    (shamtOf (w (2 ^ (b + 1) - 1))).toNat % 64 = b - 2 := by decide

theorem iter_words {x : Word} (h4 : 4 ≤ x.toNat) (h26 : x.toNat < 2 ^ 26) :
    let D := 2 ^ (Nat.log2 x.toNat - 2)
    denomW x = w D ∧ stepW x = w (x.toNat / D) ∧ numerW x = w (x.toNat % D) := by
  intro D
  have hn : x.toNat ≠ 0 := by omega
  have hb26 : Nat.log2 x.toNat < 26 := (Nat.log2_lt hn).2 h26
  have hb2 : 2 ≤ Nat.log2 x.toNat := by
    rcases Nat.lt_or_ge (Nat.log2 x.toNat) 2 with hc | hc
    · have := (Nat.log2_lt hn).1 hc; omega
    · exact hc
  have hs := smear_eq hb26 (Nat.log2_self_le hn) Nat.lt_log2_self
  obtain ⟨hd, hk⟩ := closed_words _ hb26 hb2
  have hD : denomW x = w D := by rw [denomW, hs, hd]
  have hDlt : D < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega))
    (by decide : 2 ^ 26 < 2 ^ 64)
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

end ZesuExec.Fn.SortBlock
