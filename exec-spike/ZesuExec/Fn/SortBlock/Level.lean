import ZesuExec.Fn.SortBlock.NetCuts

/-!
# `std.sort.block.block` copies: the merge levels' invariant (programme plan S28)

After the sorting networks, `block` (`std/sort/block.zig`) merges neighbouring ranges level by
level (`while (true)` with `iterator.nextLevel()`). With `D` (the denominator, a power of two)
and the base iterator `(S, R)` of the networks (`S = len / D`, `R = len % D`), the ranges of the
level with group size `g` (`g = 2^j` after `j` levels) are `[decAt (i·g), decAt ((i+1)·g))`
(`lv`, `lvRows`): the iterator after `j` doublings of `decimal_step`/`numerator_step` is the
base iterator taken `g` ranges at a time (`decAt_grp`).

* `MInv g`: the items a permutation of the entry's (over `[0, len)`), each range of group size `g`
  sorted. `minv_of_loop`: the networks' invariant (`LoopInv` after `D` ranges) is `MInv 1`.
  `minv_done`: `MInv D` is a sorted permutation of the whole input.
* `PInv g j`: inside a level, after `j` pairs: the first `j` ranges of group size `2g` sorted, the
  ranges of group size `g` from `2j` on sorted. `pinv_start`, `pinv_step` (a pair replaced by a
  sorted permutation of itself, everything else kept), `pinv_end` (all pairs done: `MInv (2g)`).
* `pair_le`: with `D` and `g < D` powers of two, a range `2j` of the level has its partner
  `2j + 1` (the number of ranges `D / g` is even).
-/

namespace ZesuExec.Fn.SortBlock
open ZesuExec ZesuExec.Fn.MergeInPlace

/-! ## Rows of a range -/

theorem rowsAt_add {E : Nat} (G : Nat → Nat → Byte) (a n k : Nat) :
    rowsAt E G a (n + k) = rowsAt E G a n ++ rowsAt E G (a + n) k := by
  unfold rowsAt
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => by simp [Function.comp, Nat.add_assoc]

/-- Rows of a range `[a, a + n)` depend only on the bytes there. -/
theorem rowsAt_congr' {E a n : Nat} {G G' : Nat → Nat → Byte}
    (h : ∀ e, a ≤ e → e < a + n → ∀ o, G e o = G' e o) : rowsAt E G a n = rowsAt E G' a n :=
  rowsAt_congr fun t ht o => h _ (by omega) (by omega) o

/-! ## Ranges of a level -/

/-- The start of range `i` of the level of group size `g`. -/
def lv (S R D g i : Nat) : Nat := decAt S R D (i * g)

/-- The rows of range `i` of the level of group size `g`. -/
def lvRows (E : Nat) (G : Nat → Nat → Byte) (S R D g i : Nat) : List (List Byte) :=
  rowsAt E G (lv S R D g i) (lv S R D g (i + 1) - lv S R D g i)

theorem lv_mono {S R D g : Nat} (hR : R < D) {i i' : Nat} (h : i ≤ i') : lv S R D g i ≤ lv S R D g i' :=
  decAt_mono hR (Nat.mul_le_mul_right g h)

theorem lv_two {S R D g j : Nat} : lv S R D (2 * g) j = lv S R D g (2 * j) := by
  unfold lv; rw [Nat.mul_left_comm, ← Nat.mul_assoc]

/-- The rows of range `j` of group size `2g`: ranges `2j`, `2j + 1` of group size `g`. -/
theorem lvRows_two {E : Nat} (G : Nat → Nat → Byte) {S R D g j : Nat} (hR : R < D) :
    lvRows E G S R D (2 * g) j = lvRows E G S R D g (2 * j) ++ lvRows E G S R D g (2 * j + 1) := by
  unfold lvRows
  rw [lv_two, lv_two, show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
  have h1 := lv_mono (S := S) (g := g) hR (show 2 * j ≤ 2 * j + 1 by omega)
  have h2 := lv_mono (S := S) (g := g) hR (show 2 * j + 1 ≤ 2 * j + 1 + 1 by omega)
  rw [show lv S R D g (2 * j + 1 + 1) - lv S R D g (2 * j) =
    (lv S R D g (2 * j + 1) - lv S R D g (2 * j)) + (lv S R D g (2 * j + 1 + 1) - lv S R D g (2 * j + 1))
    by omega, rowsAt_add, show lv S R D g (2 * j) + (lv S R D g (2 * j + 1) - lv S R D g (2 * j)) =
    lv S R D g (2 * j + 1) by omega]

/-! ## The invariants -/

section
variable (c : Cfg) (G0 : Nat → Nat → Byte) (S R D : Nat)

/-- The merge levels' invariant at group size `g`. -/
def MInv (g : Nat) (Gc : Nat → Nat → Byte) : Prop :=
  (rowsAt c.E Gc 0 (D * S + R)).Perm (rowsAt c.E G0 0 (D * S + R)) ∧
  ∀ i, (i + 1) * g ≤ D → Sorted c.key (lvRows c.E Gc S R D g i)

/-- Inside the level of group size `g`, after `j` pairs. -/
def PInv (g j : Nat) (Gc : Nat → Nat → Byte) : Prop :=
  (rowsAt c.E Gc 0 (D * S + R)).Perm (rowsAt c.E G0 0 (D * S + R)) ∧
  (∀ i < j, Sorted c.key (lvRows c.E Gc S R D (2 * g) i)) ∧
  ∀ i, 2 * j ≤ i → (i + 1) * g ≤ D → Sorted c.key (lvRows c.E Gc S R D g i)

end

section
variable {c : Cfg} {G0 Gc : Nat → Nat → Byte} {S R D : Nat}

theorem perm_flatMap_congr {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).Perm (g a)) → (l.flatMap f).Perm (l.flatMap g)
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.flatMap_cons]
    exact (h a List.mem_cons_self).append (perm_flatMap_congr fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- The whole input as the ranges `0 … k-1` of group size 1. -/
theorem rowsAt_ranges (G : Nat → Nat → Byte) (hR : R < D) :
    ∀ k, rowsAt c.E G 0 (decAt S R D k) = (List.range k).flatMap fun i => lvRows c.E G S R D 1 i
  | 0 => by simp [decAt_zero, rowsAt]
  | k + 1 => by
    have hm := decAt_mono (S := S) hR (show k ≤ k + 1 by omega)
    rw [List.range_succ, List.flatMap_append, ← rowsAt_ranges G hR k,
      show decAt S R D (k + 1) = decAt S R D k + (decAt S R D (k + 1) - decAt S R D k) by omega,
      rowsAt_add]
    simp [lvRows, lv, Nat.zero_add]

/-- The networks' end: each range of group size 1 a sorted permutation of the entry's. -/
theorem minv_of_loop (hR : R < D) (h : LoopInv c G0 S R D D Gc) : MInv c G0 S R D 1 Gc := by
  obtain ⟨hs, -⟩ := h
  have hD := decAt_D (S := S) hR
  refine ⟨?_, fun i hi => ?_⟩
  · rw [← hD, rowsAt_ranges Gc hR, rowsAt_ranges G0 hR]
    apply perm_flatMap_congr
    intro i hi
    have := (hs i (List.mem_range.mp hi)).1
    simpa [lvRows, lv] using this
  · have := (hs i (by omega)).2
    simpa [lvRows, lv] using this

/-- The last level (`g = D`): the whole input sorted. -/
theorem minv_done (hR : R < D) (h : MInv c G0 S R D D Gc) :
    SortedPerm c.key (rowsAt c.E G0 0 (D * S + R)) (rowsAt c.E Gc 0 (D * S + R)) := by
  obtain ⟨hp, hs⟩ := h
  have := hs 0 (by omega)
  simp only [lvRows, lv, Nat.zero_mul, Nat.zero_add, Nat.one_mul, decAt_zero, Nat.sub_zero,
    decAt_D hR] at this
  exact ⟨hp, this⟩

theorem pinv_start {g : Nat} (h : MInv c G0 S R D g Gc) : PInv c G0 S R D g 0 Gc :=
  ⟨h.1, fun _ hi => absurd hi (Nat.not_lt_zero _), fun i _ hi => h.2 i hi⟩

/-- All pairs of the level done: the invariant at group size `2g`. -/
theorem pinv_end {g j : Nat} (hg : 0 < g) (h : PInv c G0 S R D g j Gc) (hj : D ≤ 2 * j * g) :
    MInv c G0 S R D (2 * g) Gc := by
  refine ⟨h.1, fun i hi => h.2.1 i ?_⟩
  rcases Nat.lt_or_ge i j with h' | h'
  · exact h'
  · exfalso
    have h1 : (j + 1) * (2 * g) ≤ (i + 1) * (2 * g) := Nat.mul_le_mul_right _ (by omega)
    have e1 : (j + 1) * (2 * g) = 2 * j * g + 2 * g := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_left_comm j 2 g, ← Nat.mul_assoc]
    omega

/-- A pair `2j`, `2j + 1` of the level replaced by a sorted permutation of itself, every other
item kept. -/
theorem pinv_step {g j : Nat} {Gc' : Nat → Nat → Byte} (hR : R < D) (h : PInv c G0 S R D g j Gc)
    (hj : (2 * j + 2) * g ≤ D)
    (hout : ∀ e o, (e < lv S R D g (2 * j) ∨ lv S R D g (2 * j + 2) ≤ e) → Gc' e o = Gc e o)
    (hpair : SortedPerm c.key (lvRows c.E Gc S R D (2 * g) j) (lvRows c.E Gc' S R D (2 * g) j)) :
    PInv c G0 S R D g (j + 1) Gc' := by
  obtain ⟨hp, hlo, hhi⟩ := h
  have hlen : D * S + R = decAt S R D D := (decAt_D hR).symm
  obtain ⟨a, ha⟩ : ∃ a, a = lv S R D g (2 * j) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = lv S R D g (2 * j + 2) := ⟨_, rfl⟩
  rw [← ha, ← hb] at hout
  have hab : a ≤ b := by rw [ha, hb]; exact lv_mono hR (by omega)
  have hbl : b ≤ D * S + R := by rw [hlen, hb]; exact decAt_mono hR hj
  have hpr : lvRows c.E Gc S R D (2 * g) j = rowsAt c.E Gc a (b - a) := by
    simp only [lvRows, lv_two, ha, hb, show 2 * (j + 1) = 2 * j + 2 by omega]
  have hpr' : lvRows c.E Gc' S R D (2 * g) j = rowsAt c.E Gc' a (b - a) := by
    simp only [lvRows, lv_two, ha, hb, show 2 * (j + 1) = 2 * j + 2 by omega]
  -- rows before `a` and after `b` kept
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
  · rw [hsplit Gc', hpre, hsuf, ← hpr']
    rw [hsplit Gc, ← hpr] at hp
    exact List.Perm.trans ((hpair.1.append_left _).append_right _) hp
  · rcases Nat.lt_or_ge i j with h' | h'
    · -- range `i` of group size `2g` lies before `a`
      have hend : lv S R D (2 * g) (i + 1) ≤ a := by
        rw [lv_two, ha]; exact lv_mono hR (by omega)
      have e : lvRows c.E Gc' S R D (2 * g) i = lvRows c.E Gc S R D (2 * g) i := by
        unfold lvRows
        exact rowsAt_congr' fun e _ he o => hout e o (.inl (by omega))
      rw [e]; exact hlo i h'
    · have : i = j := by omega
      subst this; exact hpair.2
  · -- range `i ≥ 2j + 2` of group size `g` lies after `b`
    have hst : b ≤ lv S R D g i := by rw [hb]; exact lv_mono hR (by omega)
    have e : lvRows c.E Gc' S R D g i = lvRows c.E Gc S R D g i := by
      unfold lvRows
      exact rowsAt_congr' fun e he _ o => hout e o (.inr (by omega))
    rw [e]; exact hhi i (by omega) hi'

/-- A pair already in order (ranges `2j`, `2j + 1` together sorted): nothing moves. -/
theorem pinv_keep {g j : Nat} (hR : R < D) (h : PInv c G0 S R D g j Gc) (hj : (2 * j + 2) * g ≤ D)
    (hs : Sorted c.key (lvRows c.E Gc S R D (2 * g) j)) : PInv c G0 S R D g (j + 1) Gc :=
  pinv_step hR h hj (fun _ _ _ => rfl) ⟨List.Perm.refl _, hs⟩

/-- The two ranges of a pair are sorted (the level's invariant). -/
theorem pinv_pair {g j : Nat} (h : PInv c G0 S R D g j Gc) (hj : (2 * j + 2) * g ≤ D) :
    Sorted c.key (lvRows c.E Gc S R D g (2 * j)) ∧ Sorted c.key (lvRows c.E Gc S R D g (2 * j + 1)) :=
  ⟨h.2.2 _ (Nat.le_refl _) (by rw [Nat.add_mul] at hj ⊢; omega),
    h.2.2 _ (by omega) (by rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega]; exact hj)⟩

end

/-! ## Pairs exist -/

/-- With `D = 2^p` and `g = 2^q < D`, range `2j` of the level (if it exists) has a partner. -/
theorem pair_le {D g j p q : Nat} (hD : D = 2 ^ p) (hg : g = 2 ^ q) (hgD : g < D) (h : 2 * j * g < D) :
    (2 * j + 2) * g ≤ D := by
  subst hD hg
  have hq : q < p := (Nat.pow_lt_pow_iff_right (by decide)).mp hgD
  obtain ⟨r, rfl⟩ : ∃ r, p = q + 1 + r := ⟨p - (q + 1), by omega⟩
  rw [Nat.pow_add, Nat.pow_succ] at h ⊢
  have hp : 0 < 2 ^ q := Nat.two_pow_pos q
  have h' : 2 * j < 2 * 2 ^ r := by
    have : 2 * j * 2 ^ q < 2 * 2 ^ r * 2 ^ q := by
      calc 2 * j * 2 ^ q < 2 ^ q * 2 * 2 ^ r := h
        _ = 2 * 2 ^ r * 2 ^ q := by simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    exact Nat.lt_of_mul_lt_mul_right this
  have : j + 1 ≤ 2 ^ r := by omega
  calc (2 * j + 2) * 2 ^ q = 2 * (j + 1) * 2 ^ q := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ 2 * 2 ^ r * 2 ^ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
    _ = 2 ^ q * 2 * 2 ^ r := by simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

/-! ## The iterator of a level -/

/-- `nextLevel` (`decimal_step += decimal_step`, `numerator_step += numerator_step`, carry):
the iterator of group size `2g` from that of group size `g`. -/
theorem decAt_grp {S R D g : Nat} (hR : R < D) :
    decAt S R D (2 * g) = 2 * decAt S R D g + (if 2 * numAt R D g < D then 0 else 1) ∧
    numAt R D (2 * g) = if 2 * numAt R D g < D then 2 * numAt R D g else 2 * numAt R D g - D := by
  have hD : 0 < D := by omega
  unfold decAt numAt
  have hdm := Nat.div_add_mod (g * R) D
  have hr : g * R % D < D := Nat.mod_lt _ hD
  have he : 2 * g * R = 2 * (g * R % D) + D * (2 * (g * R / D)) := by
    have h1 : D * (2 * (g * R / D)) = 2 * (D * (g * R / D)) := Nat.mul_left_comm _ _ _
    rw [h1, Nat.mul_assoc]; omega
  rw [he, Nat.add_mul_div_left _ _ hD, Nat.add_mul_mod_self_left]
  by_cases h : 2 * (g * R % D) < D
  · rw [if_pos h, if_pos h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    constructor
    · rw [show 2 * g * S = 2 * (g * S) by rw [Nat.mul_assoc]]; omega
    · rfl
  · rw [if_neg h, if_neg h]
    have h1 : 2 * (g * R % D) / D = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have h2 : 2 * (g * R % D) % D = 2 * (g * R % D) - D := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
    constructor
    · rw [show 2 * g * S = 2 * (g * S) by rw [Nat.mul_assoc]]; omega
    · rfl

end ZesuExec.Fn.SortBlock
