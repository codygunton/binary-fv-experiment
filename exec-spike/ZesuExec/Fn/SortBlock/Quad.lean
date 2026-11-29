import ZesuExec.Fn.SortBlock.Cache

/-!
# `std.sort.block.block` copies: the 4-way cache branch's invariant (programme plan S28)

The level of group size `g` with `(decimal_step + 1)·4 ≤ 512` and `4·decimal_step ≤ len`
(`block.zig`, "if four subarrays fit into the cache") merges the ranges four at a time: quad `j`
is `A1 B1 A2 B2`, ranges `4j … 4j+3` of group size `g`; `A1 ++ B1` and `A2 ++ B2` are merged into
the cache, then the two halves from the cache back into the items. After all quads the level is
done twice over: the invariant at group size `4g` (`MInv (4g)`).

* `QInv g j`: the items a permutation of the entry's, the first `j` ranges of group size `4g`
  sorted, the ranges of group size `g` from `4j` on sorted. `qinv_start`, `qinv_step` (a quad
  replaced by a sorted permutation of itself), `qinv_end` (all quads done: `MInv (4g)`).
* `lv_four`, `lvRows_four`: range `j` of group size `4g` is ranges `4j … 4j+3` of group size `g`.
* `quad_le`: with `D` and `4g ≤ D` powers of two, a quad that starts has all four ranges.
-/

namespace ZesuExec.Fn.SortBlock
open ZesuExec ZesuExec.Fn.MergeInPlace

/-! ## Ranges of group size `4g` -/

theorem lv_four {S R D g j : Nat} : lv S R D (4 * g) j = lv S R D g (4 * j) := by
  unfold lv; rw [Nat.mul_left_comm, ← Nat.mul_assoc]

/-- The rows of range `j` of group size `4g`: ranges `4j … 4j+3` of group size `g`. -/
theorem lvRows_four {E : Nat} (G : Nat → Nat → Byte) {S R D g j : Nat} (hR : R < D) :
    lvRows E G S R D (4 * g) j = lvRows E G S R D g (4 * j) ++ lvRows E G S R D g (4 * j + 1) ++
      lvRows E G S R D g (4 * j + 2) ++ lvRows E G S R D g (4 * j + 3) := by
  have e4 : 4 * g = 2 * (2 * g) := by omega
  rw [e4, lvRows_two G hR, lvRows_two G hR, lvRows_two G hR, List.append_assoc, List.append_assoc,
    List.append_assoc, show 2 * (2 * j) = 4 * j by omega, show 2 * (2 * j + 1) = 4 * j + 2 by omega,
    show 4 * j + 2 + 1 = 4 * j + 3 by omega]

/-! ## The invariant -/

section
variable (c : Cfg) (G0 : Nat → Nat → Byte) (S R D : Nat)

/-- Inside the 4-way level of group size `g`, after `j` quads. -/
def QInv (g j : Nat) (Gc : Nat → Nat → Byte) : Prop :=
  (rowsAt c.E Gc 0 (D * S + R)).Perm (rowsAt c.E G0 0 (D * S + R)) ∧
  (∀ i < j, Sorted c.key (lvRows c.E Gc S R D (4 * g) i)) ∧
  ∀ i, 4 * j ≤ i → (i + 1) * g ≤ D → Sorted c.key (lvRows c.E Gc S R D g i)

end

section
variable {c : Cfg} {G0 Gc : Nat → Nat → Byte} {S R D : Nat}

theorem qinv_start {g : Nat} (h : MInv c G0 S R D g Gc) : QInv c G0 S R D g 0 Gc :=
  ⟨h.1, fun _ hi => absurd hi (Nat.not_lt_zero _), fun i _ hi => h.2 i hi⟩

/-- All quads of the level done: the invariant at group size `4g`. -/
theorem qinv_end {g j : Nat} (hg : 0 < g) (h : QInv c G0 S R D g j Gc) (hj : D ≤ 4 * j * g) :
    MInv c G0 S R D (4 * g) Gc := by
  refine ⟨h.1, fun i hi => h.2.1 i ?_⟩
  rcases Nat.lt_or_ge i j with h' | h'
  · exact h'
  · exfalso
    have h1 : (j + 1) * (4 * g) ≤ (i + 1) * (4 * g) := Nat.mul_le_mul_right _ (by omega)
    have e1 : (j + 1) * (4 * g) = 4 * j * g + 4 * g := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_left_comm j 4 g, ← Nat.mul_assoc]
    omega

/-- A quad (ranges `4j … 4j+3`) replaced by a sorted permutation of itself, every other item
kept. -/
theorem qinv_step {g j : Nat} {Gc' : Nat → Nat → Byte} (hR : R < D) (h : QInv c G0 S R D g j Gc)
    (hj : (4 * j + 4) * g ≤ D)
    (hout : ∀ e o, (e < lv S R D g (4 * j) ∨ lv S R D g (4 * j + 4) ≤ e) → Gc' e o = Gc e o)
    (hq : SortedPerm c.key (lvRows c.E Gc S R D (4 * g) j) (lvRows c.E Gc' S R D (4 * g) j)) :
    QInv c G0 S R D g (j + 1) Gc' := by
  obtain ⟨hp, hlo, hhi⟩ := h
  have hlen : D * S + R = decAt S R D D := (decAt_D hR).symm
  obtain ⟨a, ha⟩ : ∃ a, a = lv S R D g (4 * j) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = lv S R D g (4 * j + 4) := ⟨_, rfl⟩
  rw [← ha, ← hb] at hout
  have hab : a ≤ b := by rw [ha, hb]; exact lv_mono hR (by omega)
  have hbl : b ≤ D * S + R := by rw [hlen, hb]; exact decAt_mono hR hj
  have hpr : ∀ G, lvRows c.E G S R D (4 * g) j = rowsAt c.E G a (b - a) := by
    intro G
    simp only [lvRows, lv_four, ha, hb, show 4 * (j + 1) = 4 * j + 4 by omega]
  have hsplit : ∀ G : Nat → Nat → Byte, rowsAt c.E G 0 (D * S + R) =
      rowsAt c.E G 0 a ++ rowsAt c.E G a (b - a) ++ rowsAt c.E G b (D * S + R - b) := by
    intro G
    have e : D * S + R = a + (b - a) + (D * S + R - b) := by omega
    calc rowsAt c.E G 0 (D * S + R) = rowsAt c.E G 0 (a + (b - a) + (D * S + R - b)) := by rw [← e]
      _ = _ := by rw [rowsAt_add, rowsAt_add, Nat.zero_add, Nat.zero_add, show a + (b - a) = b by omega]
  have hpre : rowsAt c.E Gc' 0 a = rowsAt c.E Gc 0 a :=
    rowsAt_congr' fun e _ he o => hout e o (.inl (by omega))
  have hsuf : rowsAt c.E Gc' b (D * S + R - b) = rowsAt c.E Gc b (D * S + R - b) :=
    rowsAt_congr' fun e he _ o => hout e o (.inr he)
  refine ⟨?_, fun i hi => ?_, fun i hi hi' => ?_⟩
  · rw [hsplit Gc', hpre, hsuf, ← hpr Gc']
    rw [hsplit Gc, ← hpr Gc] at hp
    exact List.Perm.trans ((hq.1.append_left _).append_right _) hp
  · rcases Nat.lt_or_ge i j with h' | h'
    · have hend : lv S R D (4 * g) (i + 1) ≤ a := by
        rw [lv_four, ha]; exact lv_mono hR (by omega)
      have e : lvRows c.E Gc' S R D (4 * g) i = lvRows c.E Gc S R D (4 * g) i := by
        unfold lvRows
        exact rowsAt_congr' fun e _ he o => hout e o (.inl (by omega))
      rw [e]; exact hlo i h'
    · have : i = j := by omega
      subst this; exact hq.2
  · have hst : b ≤ lv S R D g i := by rw [hb]; exact lv_mono hR (by omega)
    have e : lvRows c.E Gc' S R D g i = lvRows c.E Gc S R D g i := by
      unfold lvRows
      exact rowsAt_congr' fun e he _ o => hout e o (.inr (by omega))
    rw [e]; exact hhi i (by omega) hi'

/-- A quad already in order: nothing moves. -/
theorem qinv_keep {g j : Nat} (hR : R < D) (h : QInv c G0 S R D g j Gc) (hj : (4 * j + 4) * g ≤ D)
    (hs : Sorted c.key (lvRows c.E Gc S R D (4 * g) j)) : QInv c G0 S R D g (j + 1) Gc :=
  qinv_step hR h hj (fun _ _ _ => rfl) ⟨List.Perm.refl _, hs⟩

/-- The four ranges of a quad are sorted (the level's invariant). -/
theorem qinv_quad {g j : Nat} (h : QInv c G0 S R D g j Gc) (hj : (4 * j + 4) * g ≤ D) :
    ∀ k < 4, Sorted c.key (lvRows c.E Gc S R D g (4 * j + k)) := by
  intro k hk
  refine h.2.2 _ (by omega) ?_
  have : (4 * j + k + 1) * g ≤ (4 * j + 4) * g := Nat.mul_le_mul_right _ (by omega)
  omega

end

/-! ## Quads exist -/

/-- With `D = 2^p`, `g = 2^q` and `4g ≤ D`, a quad that starts before `D` ends by `D`. -/
theorem quad_le {D g j p q : Nat} (hD : D = 2 ^ p) (hg : g = 2 ^ q) (hgD : 4 * g ≤ D)
    (h : 4 * j * g < D) : (4 * j + 4) * g ≤ D := by
  subst hD hg
  have hq : q + 2 ≤ p := by
    have : 2 ^ (q + 2) ≤ 2 ^ p := by rw [Nat.pow_add]; omega
    exact (Nat.pow_le_pow_iff_right (by decide)).mp this
  obtain ⟨r, rfl⟩ : ∃ r, p = q + 2 + r := ⟨p - (q + 2), by omega⟩
  rw [Nat.pow_add, Nat.pow_add] at h ⊢
  have hp : 0 < 2 ^ q := Nat.two_pow_pos q
  have h' : 4 * j < 4 * 2 ^ r := by
    have : 4 * j * 2 ^ q < 4 * 2 ^ r * 2 ^ q := by
      calc 4 * j * 2 ^ q < 2 ^ q * 2 ^ 2 * 2 ^ r := h
        _ = 4 * 2 ^ r * 2 ^ q := by
          rw [show (2 : Nat) ^ 2 = 4 by rfl]; simp only [Nat.mul_comm, Nat.mul_left_comm]
    exact Nat.lt_of_mul_lt_mul_right this
  have : j + 1 ≤ 2 ^ r := by omega
  calc (4 * j + 4) * 2 ^ q = 4 * (j + 1) * 2 ^ q := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ 4 * 2 ^ r * 2 ^ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
    _ = 2 ^ q * 2 ^ 2 * 2 ^ r := by
      rw [show (2 : Nat) ^ 2 = 4 by rfl]; simp only [Nat.mul_comm, Nat.mul_left_comm]

end ZesuExec.Fn.SortBlock
