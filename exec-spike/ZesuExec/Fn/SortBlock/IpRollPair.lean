import ZesuExec.Fn.SortBlock.IpRollMerge

/-!
# `std.sort.block.block`: a pair of the in-place level done (programme plan S28, P3)

* `inv_fin`: the final merge (`lastA` with the remaining B elements) completes the merge prefix
  into a merge of `A` and `B`.
* `ippair_step`: pair `j` (`[a, pe)` with `a = F` for pair 0, `pa` otherwise) replaced by a sorted
  permutation of itself, `buffer2` (`[bs, F)`) by a permutation of itself, everything else kept:
  `IpPair … j` becomes `IpPair … (j + 1)`.
* `ippair_keep`: a pair already in order (or merged by a rotation that the caller states as a
  sorted permutation) is the same step.
-/

namespace ZesuExec.Fn.SortBlock
open ZesuExec ZesuExec.Fn.MergeInPlace

section
variable {α : Type} {key : α → List Byte}

/-- The final merge: the prefix `P` and a merge of what is left of `A` and `B` are a merge of
`X` and `Y`. -/
theorem inv_fin {X Y P A B Z : List α} (h : Inv key X Y P A B) (hZ : MergeOf key A B Z) :
    MergeOf key X Y (P ++ Z) := by
  have h' : Inv key X Y P (A ++ []) (B ++ []) := by simpa using h
  have := inv_drop h' hZ (by simp) (by simp)
  simpa using inv_done this (.inl rfl)

end

section
variable {c : Cfg} {G0 G1 Gc Gc' : Nat → Nat → Byte} {S R D g F bs j : Nat}

/-- Rows of `[0, N)` cut at `p₁ ≤ p₂ ≤ p₃ ≤ p₄ ≤ N`. -/
theorem rowsAt_cut5 (G : Nat → Nat → Byte) {p₁ p₂ p₃ p₄ N : Nat} (h1 : p₁ ≤ p₂) (h2 : p₂ ≤ p₃)
    (h3 : p₃ ≤ p₄) (h4 : p₄ ≤ N) :
    rowsAt c.E G 0 N = rowsAt c.E G 0 p₁ ++ rowsAt c.E G p₁ (p₂ - p₁) ++ rowsAt c.E G p₂ (p₃ - p₂) ++
      rowsAt c.E G p₃ (p₄ - p₃) ++ rowsAt c.E G p₄ (N - p₄) := by
  have e : N = p₁ + (p₂ - p₁) + (p₃ - p₂) + (p₄ - p₃) + (N - p₄) := by omega
  rw [show rowsAt c.E G 0 N = rowsAt c.E G 0 (p₁ + (p₂ - p₁) + (p₃ - p₂) + (p₄ - p₃) + (N - p₄)) by
    rw [← e]]
  rw [rowsAt_add, rowsAt_add, rowsAt_add, rowsAt_add]
  simp only [Nat.zero_add]
  rw [show p₁ + (p₂ - p₁) = p₂ by omega, show p₂ + (p₃ - p₂) = p₃ by omega,
    show p₃ + (p₄ - p₃) = p₄ by omega]

/-- Pair `j` done. `a`: the pair's start without the buffer (`F` for pair 0). -/
theorem ippair_step {a : Nat} (hR : R < D) (h : IpPair c G0 S R D g F bs j G1 Gc)
    (hj : (2 * j + 2) * g ≤ D) (hbsF : bs ≤ F) (hF1 : F ≤ lv S R D (2 * g) 1)
    (ha : a = if j = 0 then F else lv S R D g (2 * j)) (hFa : F ≤ a)
    (hae : a ≤ lv S R D g (2 * j + 2))
    (hout : ∀ e o, (e < bs ∨ (F ≤ e ∧ e < a) ∨ lv S R D g (2 * j + 2) ≤ e) → Gc' e o = Gc e o)
    (hbuf : (rowsAt c.E Gc' bs (F - bs)).Perm (rowsAt c.E Gc bs (F - bs)))
    (hpair : SortedPerm c.key (rowsAt c.E Gc a (lv S R D g (2 * j + 2) - a))
      (rowsAt c.E Gc' a (lv S R D g (2 * j + 2) - a))) :
    IpPair c G0 S R D g F bs (j + 1) G1 Gc' := by
  obtain ⟨hp, hb1, hb2, h0, hmid, hhi⟩ := h
  obtain ⟨pe, hpe⟩ : ∃ pe, pe = lv S R D g (2 * j + 2) := ⟨_, rfl⟩
  rw [← hpe] at hae hout hpair
  have hN : pe ≤ D * S + R := by rw [hpe, ← decAt_D hR]; exact decAt_mono hR hj
  have hpre : rowsAt c.E Gc' 0 bs = rowsAt c.E Gc 0 bs :=
    rowsAt_congr' fun e _ he o => hout e o (.inl (by omega))
  have hmidF : rowsAt c.E Gc' F (a - F) = rowsAt c.E Gc F (a - F) :=
    rowsAt_congr' fun e he he' o => hout e o (.inr (.inl ⟨he, by omega⟩))
  have hsuf : ∀ p, pe ≤ p → ∀ n, rowsAt c.E Gc' p n = rowsAt c.E Gc p n :=
    fun p hp n => rowsAt_congr' fun e he _ o => hout e o (.inr (.inr (by omega)))
  refine ⟨?_, ?_, ?_, fun _ => ?_, fun i hi hij => ?_, fun i hi hiD => ?_⟩
  · rw [rowsAt_cut5 Gc' hbsF hFa hae hN, hpre, hmidF, hsuf pe (Nat.le_refl _)]
    rw [rowsAt_cut5 Gc hbsF hFa hae hN] at hp
    refine List.Perm.trans ?_ hp
    exact ((((List.Perm.refl _).append hbuf).append (List.Perm.refl _)).append hpair.1).append
      (List.Perm.refl _)
  · rw [hpre]; exact hb1
  · exact hbuf.trans hb2
  · -- pair 0's range without the buffer
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      simp only [if_pos rfl] at ha; subst ha
      have : lv S R D (2 * g) 1 = pe := by rw [hpe, lv_two]
      rw [this]; exact hpair.2
    · have hle : lv S R D (2 * g) 1 ≤ lv S R D g (2 * j) := by rw [lv_two]; exact lv_mono hR (by omega)
      have ha' : a = lv S R D g (2 * j) := by rw [ha, if_neg (by omega)]
      rw [rowsAt_congr' fun e he he' o => hout e o (.inr (.inl ⟨he, by omega⟩))]
      exact h0 hj0
  · rcases Nat.lt_or_ge i j with hl | hl
    · have hend : lv S R D (2 * g) (i + 1) ≤ lv S R D g (2 * j) := by
        rw [lv_two]; exact lv_mono hR (by omega)
      have hst : lv S R D (2 * g) 1 ≤ lv S R D (2 * g) i := lv_mono hR (by omega)
      have e : lvRows c.E Gc' S R D (2 * g) i = lvRows c.E Gc S R D (2 * g) i := by
        unfold lvRows
        refine rowsAt_congr' fun e he he' o => hout e o (.inr (.inl ⟨by omega, ?_⟩))
        rw [ha, if_neg (by omega)]; omega
      rw [e]; exact hmid i hi hl
    · have hij' : i = j := by omega
      subst hij'
      have hi0 : i ≠ 0 := by omega
      have ha' : a = lv S R D g (2 * i) := by rw [ha, if_neg hi0]
      have : lvRows c.E Gc' S R D (2 * g) i = rowsAt c.E Gc' a (pe - a) := by
        simp only [lvRows, lv_two, ha', hpe, show 2 * (i + 1) = 2 * i + 2 by omega]
      rw [this]; exact hpair.2
  · have hst : pe ≤ lv S R D g i := by rw [hpe]; exact lv_mono hR (by omega)
    have e : lvRows c.E Gc' S R D g i = lvRows c.E Gc S R D g i := by
      unfold lvRows; exact hsuf _ hst _
    rw [e]; exact hhi i (by omega) hiD

end


section
variable {E : Nat}

/-- Rows equal row by row. -/
theorem rowsAt_of_row {G G' : Nat → Nat → Byte} {a n : Nat}
    (h : ∀ x, a ≤ x → x < a + n → row E G x = row E G' x) : rowsAt E G a n = rowsAt E G' a n := by
  unfold rowsAt
  exact List.map_congr_left fun t ht => h _ (by omega) (by have := List.mem_range.mp ht; omega)

/-- `drop` of a range's rows. -/
theorem rowsAt_drop (G : Nat → Nat → Byte) (a n k : Nat) :
    (rowsAt E G a n).drop k = rowsAt E G (a + k) (n - k) := by
  rcases Nat.lt_or_ge n k with h | h
  · rw [List.drop_eq_nil_of_le (by simp [rowsAt]; omega), show n - k = 0 by omega]; rfl
  · rw [show rowsAt E G a n = rowsAt E G a (k + (n - k)) by rw [show k + (n - k) = n by omega],
      rowsAt_add, List.drop_left' (by simp [rowsAt])]

/-- `Ac + ll` after all blocks: the whole of `A`. -/
theorem ac_ll_n (P : RPar) (hK : 0 < P.K) : P.Ac P.n + P.ll P.n = P.mA - P.a := by
  have hdiv := Nat.div_add_mod (P.mA - P.a) P.K
  simp only [RPar.Ac, RPar.ll, RPar.n, RPar.f] at *
  by_cases h0 : (P.mA - P.a) / P.K = 0
  · rw [if_pos h0, if_pos h0, Nat.zero_add]
    have hlt : P.mA - P.a < P.K := by
      rcases Nat.lt_or_ge (P.mA - P.a) P.K with h | h
      · exact h
      · have := Nat.div_pos h hK; omega
    exact Nat.mod_eq_of_lt hlt
  · rw [if_neg h0, if_neg h0]
    have h1 : ((P.mA - P.a) / P.K - 1) * P.K + P.K = P.K * ((P.mA - P.a) / P.K) := by
      rw [Nat.mul_comm P.K, Nat.sub_one_mul]
      have : P.K ≤ (P.mA - P.a) / P.K * P.K := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
      omega
    omega

/-- The final merge done: `[a, la)` the merge prefix, `[la, e)` a merge of `lastA` with the rest
of `B`: the pair `[a, e)` is a merge of `A` and `B`. -/
theorem roll_fin {key : List Byte → List Byte} {Gp G1 Ch Gr Gm : Nat → Nat → Byte} {P : RPar}
    {lr lbl bAe ix : Nat} (hI : RollInv E key Gp G1 P Ch Gr lr lbl bAe ix) (hix : ix = P.n)
    (hZ : MergeOf key (rowsAt E Gp (P.a + P.Ac ix) (P.ll ix))
      (rowsAt E Gr (P.la lr bAe ix + P.ll ix) (P.e - (P.la lr bAe ix + P.ll ix)))
      (rowsAt E Gm (P.la lr bAe ix) (P.e - P.la lr bAe ix)))
    (hpre : rowsAt E Gm P.a (P.la lr bAe ix - P.a) = rowsAt E Gr P.a (P.la lr bAe ix - P.a)) :
    MergeOf key (rA E Gp P) (rB E Gp P) (rowsAt E Gm P.a (P.e - P.a)) := by
  obtain ⟨⟨hK, -, -, -, hlr, hbe, hpos⟩, hinv, -, hroll, -, -, -, hsuf, -⟩ := hI
  subst hix
  have hAc := ac_ll_n P hK
  rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hpos
  have hla : P.la lr bAe P.n + P.ll P.n + lr = bAe := hpos
  have hla0 : P.a ≤ P.la lr bAe P.n := by simp only [RPar.la]; omega
  have hA : (rA E Gp P).drop (P.Ac P.n) = rowsAt E Gp (P.a + P.Ac P.n) (P.ll P.n) := by
    rw [rA, rowsAt_drop]; congr 1; omega
  have hB : (rB E Gp P).drop (bAe - P.mA - lr) =
      rowsAt E Gr (P.la lr bAe P.n + P.ll P.n) (P.e - (P.la lr bAe P.n + P.ll P.n)) := by
    rw [rB, rowsAt_drop, show P.mA + (bAe - P.mA - lr) = bAe - lr by omega,
      show P.e - (P.la lr bAe P.n + P.ll P.n) = lr + (P.e - bAe) by omega,
      show P.e - P.mA - (bAe - P.mA - lr) = lr + (P.e - bAe) by omega, rowsAt_add, rowsAt_add,
      hroll, show bAe - lr + lr = bAe by omega, hla]
    congr 1
    exact (rowsAt_of_row fun x hx hx' => hsuf x hx (by omega)).symm
  rw [hA, hB] at hinv
  have hm := inv_fin hinv hZ
  rw [← hpre] at hm
  rw [show P.e - P.a = (P.la lr bAe P.n - P.a) + (P.e - P.la lr bAe P.n) by omega, rowsAt_add,
    show P.a + (P.la lr bAe P.n - P.a) = P.la lr bAe P.n by omega]
  exact hm

end

end ZesuExec.Fn.SortBlock
