import ZesuExec.Fn.SortBlock.InPlace

/-!
# `std.sort.block.block`: the in-place level's last phase, the model (programme plan S28)

After the pair loop (`IpPair` at `j` = the number of pairs) the in-place level insertion-sorts
`buffer2 = [bs, F)` and redistributes the pulled-out values `[0, F)` into the first pair
(`block.zig` 712–748, `pull[0]` the left case, `pull[1]` empty).

* Insertion sort (`sort.insertion` of `items[bs..F]`): `InsAt Gc Gi a n i` (the outer loop before
  element `i`: rows `[a, a+i)` sorted, `[a, a+n)` a permutation of `Gc`'s, the rest kept) and
  `InsIn Gc Gi a n i j` (the inner loop: element `i` moved down to `j`, `L ++ R` sorted with `L`
  the rows before it and `R` the `i - j` rows after it, every row of `R` above it). Steps
  `insIn_start`, `insIn_swap` (`xchB` of two neighbours), `insAt_next`; end `ins_done`: the
  items `RdBase` (rows `[0, F)` sorted: `buffer1` is `G1`'s, `buffer2` a sorted permutation of
  `G1`'s; no distinct keys needed).
* Redistribution (`findFirstForward` + `mem.rotate`): `RdAt Gs Gi bS cnt` is `Fn/MergeInPlace`'s
  merge invariant `Inv` with prefix `[0, bS)`, run `A = [bS, bS+cnt)` (the buffer left) and run
  `B = [bS+cnt, E)` (`E` the pair's end). `rd_step`: the rows of `B` below `A`'s first value move
  in front of the buffer (`rev3_eq`: the three reversals of the rotation), then that value.
  `rd_done`: the buffer used up, `MInv (2g)`.
* Searches: `lt_mono` (on a sorted range, `lt(row e, v)` holds below any row where it holds),
  `log2_half` (the binary search's budget).
-/

namespace ZesuExec.Fn.SortBlock
open ZesuExec ZesuExec.Fn.MergeInPlace
open ZesuExec.Fn.Rotate (rev)

/-! ## Rows -/

section
variable {E : Nat}

theorem rowsAt_zero (G : Nat → Nat → Byte) (a : Nat) : rowsAt E G a 0 = [] := rfl

theorem rowsAt_succ (G : Nat → Nat → Byte) (a n : Nat) :
    rowsAt E G a (n + 1) = row E G a :: rowsAt E G (a + 1) n := by
  unfold rowsAt
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => by simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 t]

theorem length_rowsAt (G : Nat → Nat → Byte) (a n : Nat) : (rowsAt E G a n).length = n := by
  simp [rowsAt]

theorem getElem_rowsAt (G : Nat → Nat → Byte) (a n t : Nat) (h : t < (rowsAt E G a n).length) :
    (rowsAt E G a n)[t] = row E G (a + t) := by
  simp [rowsAt]

theorem mem_rowsAt {G : Nat → Nat → Byte} {a n : Nat} {r : List Byte} :
    r ∈ rowsAt E G a n ↔ ∃ t < n, r = row E G (a + t) := by
  simp only [rowsAt, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩

/-- `[a, a + j + 1 + m)` as the rows before `a + j`, that row and the rows after it. -/
theorem rowsAt_split (G : Nat → Nat → Byte) (a j m : Nat) :
    rowsAt E G a (j + 1 + m) = rowsAt E G a j ++ row E G (a + j) :: rowsAt E G (a + j + 1) m := by
  rw [Nat.add_assoc, rowsAt_add, Nat.add_comm 1 m, rowsAt_succ]

/-- Two rows agree with their bytes. -/
theorem row_congr {G G' : Nat → Nat → Byte} {e e' : Nat} (h : ∀ o, G e o = G' e' o) :
    row E G e = row E G' e' := by
  unfold row; exact List.map_congr_left fun o _ => h o

/-- Two neighbouring ranges. -/
theorem rowsAt_cat (G : Nat → Nat → Byte) {a n b k l : Nat} (h1 : a + n = b) (h2 : n + k = l) :
    rowsAt E G a n ++ rowsAt E G b k = rowsAt E G a l := by
  subst h1 h2; exact (rowsAt_add G a n k).symm

/-- A sorted range: rows in order are not above each other. -/
theorem sorted_le {key : List Byte → List Byte} {G : Nat → Nat → Byte} {a n : Nat}
    (hs : Sorted key (rowsAt E G a n)) {e e' : Nat} (he : a ≤ e) (hee : e < e') (he' : e' < a + n) :
    leBy key (row E G e) (row E G e') := by
  have hl := length_rowsAt (E := E) G a n
  have := List.pairwise_iff_getElem.mp hs (e - a) (e' - a) (by omega) (by omega) (by omega)
  rwa [getElem_rowsAt, getElem_rowsAt, show a + (e - a) = e by omega,
    show a + (e' - a) = e' by omega] at this

end

/-! ## The order -/

section
variable {α : Type} {key : α → List Byte}

/-- Not above, then below, is below. -/
theorem lt_of_le_lt {x y v : α} (h1 : leBy key x y) (h2 : ltBy key y v = true) :
    ltBy key x v = true := by
  unfold leBy ltBy at *
  rcases lexLt_total (key x) (key v) with h | h | h
  · exact h
  · rw [h] at h1; rw [h1] at h2; exact absurd h2 (by simp)
  · rw [lexLt_trans h2 h] at h1; exact absurd h1 (by simp)

end

/-- On a sorted range, `lt(row e, v)` holds below any row where it holds. -/
theorem lt_mono {E : Nat} {key : List Byte → List Byte} {G : Nat → Nat → Byte} {a n : Nat}
    (hs : Sorted key (rowsAt E G a n)) {e e' : Nat} {v : List Byte} (he : a ≤ e) (hee : e ≤ e')
    (he' : e' < a + n) (h : ltBy key (row E G e') v = true) : ltBy key (row E G e) v = true := by
  rcases Nat.lt_or_ge e e' with hc | hc
  · exact lt_of_le_lt (sorted_le hs he hc he') h
  · rwa [show e = e' by omega]

/-- On a sorted range, `lt(row e, v)` fails above any row where it fails. -/
theorem nlt_mono {E : Nat} {key : List Byte → List Byte} {G : Nat → Nat → Byte} {a n : Nat}
    (hs : Sorted key (rowsAt E G a n)) {e e' : Nat} {v : List Byte} (he : a ≤ e) (hee : e ≤ e')
    (he' : e' < a + n) (h : ltBy key (row E G e) v = false) : ltBy key (row E G e') v = false := by
  cases h' : ltBy key (row E G e') v
  · rfl
  · rw [lt_mono hs he hee he' h'] at h; exact absurd h (by simp)

/-- The binary search halves its range: one bit of `log2` per step. -/
theorem log2_half {x : Nat} (h : 2 ≤ x) : Nat.log2 (x / 2) + 1 = Nat.log2 x := by
  rw [Nat.log2_def x]
  simp [show 2 ≤ x from h]

/-! ## Insertion sort -/

section
variable (E : Nat) (key : List Byte → List Byte) (Gc : Nat → Nat → Byte)

/-- The outer loop of `sort.insertion` on `[a, a+n)` before element `i`. -/
def InsAt (Gi : Nat → Nat → Byte) (a n i : Nat) : Prop :=
  (∀ e o, (e < a ∨ a + n ≤ e) → Gi e o = Gc e o) ∧
  (rowsAt E Gi a n).Perm (rowsAt E Gc a n) ∧ Sorted key (rowsAt E Gi a i) ∧ i ≤ n

/-- The inner loop: element `i` moved down to `j`. -/
def InsIn (Gi : Nat → Nat → Byte) (a n i j : Nat) : Prop :=
  (∀ e o, (e < a ∨ a + n ≤ e) → Gi e o = Gc e o) ∧
  (rowsAt E Gi a n).Perm (rowsAt E Gc a n) ∧
  Sorted key (rowsAt E Gi a j ++ rowsAt E Gi (a + j + 1) (i - j)) ∧
  (∀ r ∈ rowsAt E Gi (a + j + 1) (i - j), ltBy key (row E Gi (a + j)) r = true) ∧ j ≤ i ∧ i < n

end

section
variable {E : Nat} {key : List Byte → List Byte} {Gc Gi : Nat → Nat → Byte} {a n i j : Nat}

theorem sorted_short {l : List (List Byte)} (h : l.length ≤ 1) : Sorted key l := by
  match l, h with
  | [], _ => exact List.Pairwise.nil
  | [_], _ => exact List.pairwise_singleton _ _

/-- The start, or a range of at most one element: nothing to sort. -/
theorem insAt_le_one {i : Nat} (hi : i ≤ 1) (hn : i ≤ n) : InsAt E key Gc Gc a n i :=
  ⟨fun _ _ _ => rfl, List.Perm.refl _, sorted_short (by rw [length_rowsAt]; exact hi), hn⟩

theorem insIn_start (h : InsAt E key Gc Gi a n i) (hi : i < n) : InsIn E key Gc Gi a n i i := by
  obtain ⟨ho, hp, hs, -⟩ := h
  refine ⟨ho, hp, by simpa [rowsAt_zero] using hs, by simp [rowsAt_zero], Nat.le_refl _, hi⟩

/-- Rows of `xchB x y E G` (a full exchange of rows `x` and `y`). -/
theorem row_xchB (G : Nat → Nat → Byte) (x y e : Nat) :
    row E (xchB x y E G) e = if e = x then row E G y else if e = y then row E G x else row E G e := by
  unfold row xchB
  by_cases hx : e = x
  · subst hx; simp only [if_true]
    exact List.map_congr_left fun o ho => by simp [List.mem_range.mp ho]
  · by_cases hy : e = y
    · subst hy; rw [if_neg hx, if_pos rfl]
      exact List.map_congr_left fun o ho => by simp [List.mem_range.mp ho, hx]
    · rw [if_neg hx, if_neg hy]; exact List.map_congr_left fun o _ => by simp [hx, hy]

theorem rowsAt_xchB_out (G : Nat → Nat → Byte) {x y b m : Nat}
    (h : ∀ t < m, b + t ≠ x ∧ b + t ≠ y) : rowsAt E (xchB x y E G) b m = rowsAt E G b m := by
  unfold rowsAt
  exact List.map_congr_left fun t ht => by
    have := h t (List.mem_range.mp ht)
    rw [row_xchB, if_neg this.1, if_neg this.2]

/-- The swap of the inner loop: `items[a+j]` and `items[a+j-1]` exchanged. -/
theorem insIn_swap (h : InsIn E key Gc Gi a n i j) (hj : 0 < j)
    (hlt : ltBy key (row E Gi (a + j)) (row E Gi (a + j - 1)) = true) :
    InsIn E key Gc (xchB (a + j - 1) (a + j) E Gi) a n i (j - 1) := by
  obtain ⟨ho, hp, hs, hR, hji, hin⟩ := h
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  have ex : a + (j' + 1) - 1 = a + j' := by omega
  rw [ex] at hlt ⊢
  obtain ⟨G', hG'⟩ : ∃ G', G' = xchB (a + j') (a + (j' + 1)) E Gi := ⟨_, rfl⟩
  rw [← hG']
  -- rows of `G'`
  have hL : rowsAt E G' a j' = rowsAt E Gi a j' := by
    rw [hG']; exact rowsAt_xchB_out Gi fun t ht => ⟨by omega, by omega⟩
  have hx : row E G' (a + j') = row E Gi (a + (j' + 1)) := by rw [hG', row_xchB, if_pos rfl]
  have hy : row E G' (a + (j' + 1)) = row E Gi (a + j') := by
    rw [hG', row_xchB, if_neg (by omega), if_pos rfl]
  have hRr : rowsAt E G' (a + (j' + 1) + 1) (i - (j' + 1)) = rowsAt E Gi (a + (j' + 1) + 1) (i - (j' + 1)) := by
    rw [hG']; exact rowsAt_xchB_out Gi fun t ht => ⟨by omega, by omega⟩
  have hR' : rowsAt E G' (a + j' + 1) (i - j') =
      row E Gi (a + j') :: rowsAt E Gi (a + (j' + 1) + 1) (i - (j' + 1)) := by
    rw [show i - j' = i - (j' + 1) + 1 by omega, rowsAt_succ, ← hRr,
      show a + j' + 1 = a + (j' + 1) by omega, hy]
  have hLi : rowsAt E Gi a (j' + 1) = rowsAt E Gi a j' ++ [row E Gi (a + j')] := by
    rw [rowsAt_add, show 1 = 0 + 1 from rfl, rowsAt_succ, rowsAt_zero]
  refine ⟨fun e o he => ?_, ?_, ?_, ?_, by omega, hin⟩
  · rw [hG']; unfold xchB
    have h1 : e ≠ a + j' := by omega
    have h2 : e ≠ a + (j' + 1) := by omega
    simp only [h1, h2, if_false, ite_self]; exact ho e o he
  · refine List.Perm.trans ?_ hp
    have hsp : ∀ G : Nat → Nat → Byte, rowsAt E G a n = rowsAt E G a j' ++ row E G (a + j') ::
        row E G (a + (j' + 1)) :: rowsAt E G (a + (j' + 1) + 1) (n - (j' + 2)) := by
      intro G
      have e : n = j' + 1 + (1 + (n - (j' + 2))) := by omega
      conv => lhs; rw [e]
      rw [rowsAt_split, Nat.add_comm 1 (n - (j' + 2)), rowsAt_succ, show a + j' + 1 = a + (j' + 1) by omega]
    have hT : rowsAt E G' (a + (j' + 1) + 1) (n - (j' + 2)) = rowsAt E Gi (a + (j' + 1) + 1) (n - (j' + 2)) := by
      rw [hG']; exact rowsAt_xchB_out Gi fun t ht => ⟨by omega, by omega⟩
    rw [hsp G', hsp Gi, hL, hx, hy, hT]
    exact List.Perm.append_left _ (List.Perm.swap _ _ _)
  · rw [hL, hR']
    have := hs; rw [hLi, List.append_assoc] at this; simpa using this
  · intro r hr
    rw [hR'] at hr
    rw [hx]
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hlt
    · exact hR r hr

/-- The inner loop ends (the element reached the range's start, or the row before it is not
above it): the outer loop's next element. -/
theorem insAt_next (h : InsIn E key Gc Gi a n i j)
    (hend : j = 0 ∨ ltBy key (row E Gi (a + j)) (row E Gi (a + j - 1)) = false) :
    InsAt E key Gc Gi a n (i + 1) := by
  obtain ⟨ho, hp, hs, hR, hji, hin⟩ := h
  refine ⟨ho, hp, ?_, hin⟩
  have hsplit : rowsAt E Gi a (i + 1) =
      rowsAt E Gi a j ++ row E Gi (a + j) :: rowsAt E Gi (a + j + 1) (i - j) := by
    rw [← rowsAt_split, show j + 1 + (i - j) = i + 1 by omega]
  rw [hsplit]
  have hs' := List.pairwise_append.mp hs
  -- the row before position `j` is not above `x`
  have hxL : ∀ l ∈ rowsAt E Gi a j, leBy key l (row E Gi (a + j)) := by
    intro l hl
    rcases hend with h0 | hf
    · subst h0; simp [rowsAt_zero] at hl
    · obtain ⟨t, ht, rfl⟩ := mem_rowsAt.mp hl
      have hlast : leBy key (row E Gi (a + (j - 1))) (row E Gi (a + j)) := by
        rw [show a + (j - 1) = a + j - 1 by omega]; exact hf
      rcases Nat.lt_or_ge t (j - 1) with htc | htc
      · exact leBy_trans (sorted_le hs'.1 (by omega) (by omega) (by omega)) hlast
      · rwa [show t = j - 1 by omega]
  unfold Sorted
  rw [List.pairwise_append]
  refine ⟨hs'.1, List.Pairwise.cons (fun r hr => leBy_of_lt (hR r hr)) hs'.2.1, ?_⟩
  intro l hl r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hxL l hl
  · exact hs'.2.2 l hl r hr

end

/-! ## After the pair loop and the insertion sort -/

section
variable (c : Cfg) (G0 : Nat → Nat → Byte) (S R D : Nat)

/-- The level after its pair loop and the insertion sort of `buffer2`: the items a permutation of
the entry's, the ranges `i ≥ 1` of group size `2g` sorted, the buffer `[0, F)` sorted and the
rest of the first pair `[F, E)` sorted (`E = lv (2g) 1`). -/
def RdBase (g F : Nat) (Gs : Nat → Nat → Byte) : Prop :=
  (rowsAt c.E Gs 0 (D * S + R)).Perm (rowsAt c.E G0 0 (D * S + R)) ∧
  (∀ i, 0 < i → (i + 1) * (2 * g) ≤ D → Sorted c.key (lvRows c.E Gs S R D (2 * g) i)) ∧
  Sorted c.key (rowsAt c.E Gs 0 F) ∧ Sorted c.key (rowsAt c.E Gs F (lv S R D (2 * g) 1 - F)) ∧
  F ≤ lv S R D (2 * g) 1 ∧ 2 * g ≤ D

/-- The redistribution of `[0, F)` into the first pair: `Fn/MergeInPlace`'s `Inv` with the
prefix `[0, bS)`, the buffer left `[bS, bS+cnt)` and the pair's rest `[bS+cnt, E)`; the items
from `E` on as in `Gs`. -/
def RdAt (g F : Nat) (Gs Gi : Nat → Nat → Byte) (bS cnt : Nat) : Prop :=
  (∀ e o, lv S R D (2 * g) 1 ≤ e → Gi e o = Gs e o) ∧
  Inv c.key (rowsAt c.E Gs 0 F) (rowsAt c.E Gs F (lv S R D (2 * g) 1 - F))
    (rowsAt c.E Gi 0 bS) (rowsAt c.E Gi bS cnt)
    (rowsAt c.E Gi (bS + cnt) (lv S R D (2 * g) 1 - (bS + cnt))) ∧
  bS + cnt ≤ lv S R D (2 * g) 1

end

section
variable {c : Cfg} {G0 Gs Gi : Nat → Nat → Byte} {S R D g F : Nat}

theorem rdAt_start (h : RdBase c G0 S R D g F Gs) : RdAt c S R D g F Gs Gs 0 F := by
  obtain ⟨-, -, hX, hY, hF, -⟩ := h
  refine ⟨fun _ _ _ => rfl, ?_, by omega⟩
  simpa [rowsAt_zero] using inv_init (key := c.key) hX hY

/-- The pair's rest is sorted (the search runs on it). -/
theorem rdAt_rest {bS cnt : Nat} (h : RdAt c S R D g F Gs Gi bS cnt) :
    Sorted c.key (rowsAt c.E Gi (bS + cnt) (lv S R D (2 * g) 1 - (bS + cnt))) := h.2.1.2.2.2.1

/-- The pair's end lies in the items. -/
theorem lv_one_le (hR : R < D) (hg : 2 * g ≤ D) : lv S R D (2 * g) 1 ≤ D * S + R := by
  rw [← decAt_D hR]; exact decAt_mono hR (by omega)

/-- The buffer used up: the merge levels' invariant at group size `2g`. -/
theorem rd_done (hR : R < D) (hb : RdBase c G0 S R D g F Gs) {bS : Nat}
    (h : RdAt c S R D g F Gs Gi bS 0) : MInv c G0 S R D (2 * g) Gi := by
  obtain ⟨hp, hhi, -, -, hF, hg⟩ := hb
  obtain ⟨hout, hinv, hle⟩ := h
  have hEn := lv_one_le (S := S) hR hg
  generalize hE : lv S R D (2 * g) 1 = E at hout hinv hle hF hEn
  have hm := inv_done hinv (.inl (rowsAt_zero _ _))
  simp only [rowsAt_zero, List.append_nil, Nat.add_zero] at hm
  have hGi : rowsAt c.E Gi 0 bS ++ rowsAt c.E Gi bS (E - bS) = rowsAt c.E Gi 0 E :=
    rowsAt_cat Gi (Nat.zero_add bS) (show bS + (E - bS) = E by omega)
  have hGs : rowsAt c.E Gs 0 F ++ rowsAt c.E Gs F (E - F) = rowsAt c.E Gs 0 E :=
    rowsAt_cat Gs (Nat.zero_add F) (show F + (E - F) = E by omega)
  unfold MergeOf at hm
  rw [hGi, hGs] at hm
  have hsplit : ∀ G : Nat → Nat → Byte, rowsAt c.E G 0 (D * S + R) =
      rowsAt c.E G 0 E ++ rowsAt c.E G E (D * S + R - E) := by
    intro G; exact (rowsAt_cat G (Nat.zero_add E) (show E + (D * S + R - E) = D * S + R by omega)).symm
  have hrest : rowsAt c.E Gi E (D * S + R - E) = rowsAt c.E Gs E (D * S + R - E) :=
    rowsAt_congr' fun e he _ o => hout e o he
  refine ⟨?_, fun i hi => ?_⟩
  · rw [hsplit Gi, hrest]; rw [hsplit Gs] at hp
    exact (hm.1.append_right _).trans hp
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have h0 : lv S R D (2 * g) 0 = 0 := by simp [lv, decAt_zero]
      have : lvRows c.E Gi S R D (2 * g) 0 = rowsAt c.E Gi 0 E := by
        unfold lvRows; rw [h0, hE, Nat.sub_zero]
      rw [this]; exact hm.2
    · have hst : E ≤ lv S R D (2 * g) i := by rw [← hE]; exact lv_mono hR (by omega)
      have e : lvRows c.E Gi S R D (2 * g) i = lvRows c.E Gs S R D (2 * g) i := by
        unfold lvRows
        exact rowsAt_congr' fun e he _ o => hout e o (by omega)
      rw [e]; exact hhi i hi0 hi

/-- The three reversals of `mem.rotate(items[a..c], b - a)`: `[a, c)` becomes `[b, c) ++ [a, b)`. -/
theorem rev3_eq (Fb : Nat → Nat → Byte) {a b c' : Nat} (hab : a ≤ b) (hbc : b ≤ c') (e o : Nat) :
    rev a (c' - a) (rev b (c' - b) (rev a (b - a) Fb)) e o =
      if a ≤ e ∧ e < a + (c' - b) then Fb (e + (b - a)) o
      else if a + (c' - b) ≤ e ∧ e < c' then Fb (e - (c' - b)) o else Fb e o := by
  unfold rev
  by_cases h1 : a ≤ e ∧ e < a + (c' - a)
  · rw [if_pos h1]
    by_cases h2 : a ≤ e ∧ e < a + (c' - b)
    · rw [if_pos h2, if_pos (show b ≤ a + (c' - a - 1 - (e - a)) ∧ a + (c' - a - 1 - (e - a)) < b + (c' - b) by omega),
        if_neg (show ¬ (a ≤ b + (c' - b - 1 - (a + (c' - a - 1 - (e - a)) - b)) ∧
          b + (c' - b - 1 - (a + (c' - a - 1 - (e - a)) - b)) < a + (b - a)) by omega)]
      congr 1; omega
    · rw [if_neg h2, if_pos (show a + (c' - b) ≤ e ∧ e < c' by omega),
        if_neg (show ¬ (b ≤ a + (c' - a - 1 - (e - a)) ∧ a + (c' - a - 1 - (e - a)) < b + (c' - b)) by omega),
        if_pos (show a ≤ a + (c' - a - 1 - (e - a)) ∧ a + (c' - a - 1 - (e - a)) < a + (b - a) by omega)]
      congr 1; omega
  · rw [if_neg h1, if_neg (show ¬ (b ≤ e ∧ e < b + (c' - b)) by omega),
      if_neg (show ¬ (a ≤ e ∧ e < a + (b - a)) by omega),
      if_neg (show ¬ (a ≤ e ∧ e < a + (c' - b)) by omega),
      if_neg (show ¬ (a + (c' - b) ≤ e ∧ e < c') by omega)]

/-- The rotated items of one redistribution step. -/
def rdRot (bS cnt idx : Nat) (G : Nat → Nat → Byte) : Nat → Nat → Byte :=
  rev bS (idx - bS) (rev (bS + cnt) (idx - (bS + cnt)) (rev bS cnt G))

/-- Take `A`'s first value into the prefix when it is not above anything of `B`. -/
theorem inv_takeHead {α : Type} {key : α → List Byte} {X Y P A B : List α} {a₀ : α}
    (h : Inv key X Y P (a₀ :: A) B) (hb : ∀ b ∈ B, leBy key a₀ b) :
    Inv key X Y (P ++ [a₀]) A B := by
  obtain ⟨hp, hP, hA, hB, hle⟩ := h
  have hA' := List.pairwise_cons.mp hA
  refine ⟨by simpa [List.append_assoc] using hp, ?_, hA'.2, hB, ?_⟩
  · unfold Sorted; rw [List.pairwise_append]
    exact ⟨hP, List.pairwise_singleton _ _, fun p hp a ha => by
      rw [List.mem_singleton.mp ha]; exact hle p hp a₀ (by simp)⟩
  · intro p hp r hr
    rcases List.mem_append.mp hp with hp | hp
    · exact hle p hp r (by
        rcases List.mem_append.mp hr with hr | hr
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ hr)
        · exact List.mem_append_right _ hr)
    · rw [List.mem_singleton.mp hp]
      rcases List.mem_append.mp hr with hr | hr
      · exact hA'.1 r hr
      · exact hb r hr

/-- One redistribution step: `index = findFirstForward(items[bS], [bS+cnt, E))` splits the
pair's rest into the rows below the buffer's first value (`[bS+cnt, idx)`) and the rest; the
rotation of `[bS, idx)` by `cnt` moves the former in front of the buffer, the first value joins
the prefix. -/
theorem rd_step {bS cnt idx : Nat} (h : RdAt c S R D g F Gs Gi bS cnt) (hc : 0 < cnt)
    (h1 : bS + cnt ≤ idx) (h2 : idx ≤ lv S R D (2 * g) 1)
    (hlt : ∀ e, bS + cnt ≤ e → e < idx → ltBy c.key (row c.E Gi e) (row c.E Gi bS) = true)
    (hge : ∀ e, idx ≤ e → e < lv S R D (2 * g) 1 → ltBy c.key (row c.E Gi e) (row c.E Gi bS) = false) :
    RdAt c S R D g F Gs (rdRot bS cnt idx Gi) (bS + (idx - (bS + cnt)) + 1) (cnt - 1) := by
  unfold RdAt at h ⊢
  obtain ⟨hout, hinv, hle⟩ := h
  generalize hE : lv S R D (2 * g) 1 = E at *
  obtain ⟨be, hbe⟩ : ∃ be, be = bS + cnt := ⟨_, rfl⟩
  rw [← hbe] at hinv ⊢
  have hrot : ∀ e o, rdRot bS cnt idx Gi e o =
      if bS ≤ e ∧ e < bS + (idx - be) then Gi (e + cnt) o
      else if bS + (idx - be) ≤ e ∧ e < idx then Gi (e - (idx - be)) o else Gi e o := by
    intro e o
    unfold rdRot
    have := rev3_eq Gi (show bS ≤ be by omega) (show be ≤ idx by omega) e o
    rw [show be - bS = cnt by omega, hbe] at this
    rw [hbe]; exact this
  -- rows of the rotated items
  have hP : rowsAt c.E (rdRot bS cnt idx Gi) 0 bS = rowsAt c.E Gi 0 bS :=
    rowsAt_congr' fun e _ he o => by rw [hrot, if_neg (by omega), if_neg (by omega)]
  have hR1 : rowsAt c.E (rdRot bS cnt idx Gi) bS (idx - be) = rowsAt c.E Gi be (idx - be) := by
    unfold rowsAt
    exact List.map_congr_left fun t ht => by
      have := List.mem_range.mp ht
      exact row_congr fun o => by
        rw [hrot, if_pos (by omega), show bS + t + cnt = be + t by omega]
  have hv : row c.E (rdRot bS cnt idx Gi) (bS + (idx - be)) = row c.E Gi bS :=
    row_congr fun o => by
      rw [hrot, if_neg (by omega), if_pos (by omega), show bS + (idx - be) - (idx - be) = bS by omega]
  have hA : rowsAt c.E (rdRot bS cnt idx Gi) (bS + (idx - be) + 1) (cnt - 1) =
      rowsAt c.E Gi (bS + 1) (cnt - 1) := by
    unfold rowsAt
    exact List.map_congr_left fun t ht => by
      have := List.mem_range.mp ht
      exact row_congr fun o => by
        rw [hrot, if_neg (by omega), if_pos (by omega),
          show bS + (idx - be) + 1 + t - (idx - be) = bS + 1 + t by omega]
  have hR2 : rowsAt c.E (rdRot bS cnt idx Gi) idx (E - idx) = rowsAt c.E Gi idx (E - idx) :=
    rowsAt_congr' fun e he _ o => by rw [hrot, if_neg (by omega), if_neg (by omega)]
  -- the old runs
  have hAold : rowsAt c.E Gi bS cnt = row c.E Gi bS :: rowsAt c.E Gi (bS + 1) (cnt - 1) := by
    rw [show cnt = cnt - 1 + 1 by omega, rowsAt_succ, Nat.add_sub_cancel]
  have hBold : rowsAt c.E Gi be (E - be) = rowsAt c.E Gi be (idx - be) ++ rowsAt c.E Gi idx (E - idx) := by
    exact (rowsAt_cat Gi (show be + (idx - be) = idx by omega) (show idx - be + (E - idx) = E - be by omega)).symm
  rw [hAold, hBold] at hinv
  have hB₁ : ∀ b ∈ rowsAt c.E Gi be (idx - be), ltBy c.key b (row c.E Gi bS) = true := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := mem_rowsAt.mp hb
    exact hlt _ (by omega) (by omega)
  have i1 := inv_first hinv hB₁
  have i2 := inv_takeHead i1 (fun b hb => by
    obtain ⟨t, ht, rfl⟩ := mem_rowsAt.mp hb
    exact hge _ (by omega) (by omega))
  refine ⟨fun e o he => by rw [hrot, if_neg (by omega), if_neg (by omega)]; exact hout e o he, ?_, by omega⟩
  have hPnew : rowsAt c.E (rdRot bS cnt idx Gi) 0 (bS + (idx - be) + 1) =
      rowsAt c.E Gi 0 bS ++ rowsAt c.E Gi be (idx - be) ++ [row c.E Gi bS] := by
    rw [rowsAt_add, rowsAt_add, show 1 = 0 + 1 from rfl, rowsAt_succ, rowsAt_zero, Nat.zero_add,
      Nat.zero_add, hP, hR1, hv]
  rw [hPnew, hA, show bS + (idx - be) + 1 + (cnt - 1) = idx by omega, hR2]
  exact i2

end

/-! ## The insertion sort's end -/

section
variable {c : Cfg} {G0 G1 Gc Gi : Nat → Nat → Byte} {S R D g F bs J : Nat}

/-- After the pair loop (all `J` pairs) and the insertion sort of `buffer2 = [bs, F)`: `RdBase`.
`buffer1` holds `G1`'s rows, `buffer2` a sorted permutation of `G1`'s, and `G1`'s first `F` rows
are sorted (range 0 of the level), so `[0, F)` is sorted. -/
theorem ins_done (hR : R < D) (hg0 : 0 < g) (hg : 2 * g ≤ D) (hG1 : MInv c G0 S R D g G1)
    (hp : IpPair c G0 S R D g F bs J G1 Gc) (hJ : 0 < J) (hJD : D ≤ 2 * J * g)
    (hbF : bs ≤ F) (hF : F ≤ lv S R D g 1)
    (hi : InsAt c.E c.key Gc Gi bs (F - bs) (F - bs)) : RdBase c G0 S R D g F Gi := by
  obtain ⟨hperm, hb1, hb2, hfirst, hpairs, -⟩ := hp
  obtain ⟨hout, hip, his, -⟩ := hi
  have hE1 : lv S R D g 1 ≤ lv S R D (2 * g) 1 := by
    rw [lv_two]; exact lv_mono hR (by omega)
  have hEn := lv_one_le (S := S) hR hg
  unfold RdBase
  generalize hE : lv S R D (2 * g) 1 = E at *
  generalize hN : D * S + R = N at *
  have hout' : ∀ e o, (e < bs ∨ F ≤ e) → Gi e o = Gc e o := fun e o he =>
    hout e o (by omega)
  -- `G1`'s first `F` rows sorted
  have hG1s : Sorted c.key (rowsAt c.E G1 0 F) := by
    have h0 := hG1.2 0 (by omega)
    have hl0 : lv S R D g 0 = 0 := by simp [lv, decAt_zero]
    have e0 : lvRows c.E G1 S R D g 0 = rowsAt c.E G1 0 F ++ rowsAt c.E G1 F (lv S R D g 1 - F) := by
      unfold lvRows; rw [hl0, Nat.sub_zero]
      exact (rowsAt_cat G1 (Nat.zero_add F) (show F + (lv S R D g 1 - F) = lv S R D g 1 by omega)).symm
    rw [e0] at h0
    exact (List.pairwise_append.mp h0).1
  have hsplitF : ∀ G : Nat → Nat → Byte, rowsAt c.E G 0 F = rowsAt c.E G 0 bs ++ rowsAt c.E G bs (F - bs) := by
    intro G; exact (rowsAt_cat G (Nat.zero_add bs) (show bs + (F - bs) = F by omega)).symm
  have hbuf1 : rowsAt c.E Gi 0 bs = rowsAt c.E G1 0 bs := by
    rw [← hb1]; exact rowsAt_congr' fun e _ he o => hout' e o (.inl (by omega))
  refine ⟨?_, fun i hi0 hi => ?_, ?_, ?_, by omega, hg⟩
  · -- permutation
    have hs3 : ∀ G : Nat → Nat → Byte, rowsAt c.E G 0 N =
        rowsAt c.E G 0 bs ++ rowsAt c.E G bs (F - bs) ++ rowsAt c.E G F (N - F) := by
      intro G
      rw [← hsplitF]; exact (rowsAt_cat G (Nat.zero_add F) (show F + (N - F) = N by omega)).symm
    have hr : rowsAt c.E Gi F (N - F) = rowsAt c.E Gc F (N - F) :=
      rowsAt_congr' fun e he _ o => hout' e o (.inr he)
    have hl : rowsAt c.E Gi 0 bs = rowsAt c.E Gc 0 bs :=
      rowsAt_congr' fun e _ he o => hout' e o (.inl (by omega))
    rw [hs3 Gi, hr, hl]; rw [hs3 Gc] at hperm
    exact ((hip.append_left _).append_right _).trans hperm
  · -- ranges `i ≥ 1` of group size `2g`: past the buffer, as after the pair loop
    have hst : E ≤ lv S R D (2 * g) i := by rw [← hE]; exact lv_mono hR (by omega)
    have e : lvRows c.E Gi S R D (2 * g) i = lvRows c.E Gc S R D (2 * g) i := by
      unfold lvRows
      exact rowsAt_congr' fun e he _ o => hout' e o (.inr (by omega))
    rw [e]
    refine hpairs i hi0 ?_
    have : (i + 1) * (2 * g) ≤ 2 * J * g := Nat.le_trans hi hJD
    have e1 : (i + 1) * (2 * g) = 2 * (i + 1) * g := by
      simp only [Nat.mul_comm, Nat.mul_left_comm]
    rw [e1] at this
    have := Nat.le_of_mul_le_mul_right this hg0
    omega
  · -- `[0, F)` sorted
    rw [hsplitF Gi, hbuf1]
    have hG1' := List.pairwise_append.mp (hsplitF G1 ▸ hG1s)
    unfold Sorted; rw [List.pairwise_append]
    refine ⟨hG1'.1, his, fun x hx y hy => hG1'.2.2 x hx y ?_⟩
    have h1 : y ∈ rowsAt c.E Gc bs (F - bs) := hip.subset hy
    exact hb2.subset h1
  · -- `[F, E)` sorted
    have e : rowsAt c.E Gi F (E - F) = rowsAt c.E Gc F (E - F) :=
      rowsAt_congr' fun e he _ o => hout' e o (.inr he)
    rw [e]; exact hfirst hJ

end

/-! ## Sizes -/

theorem two_le_ipBuf {L s : Nat} (h : IsSqrt L s) (hL : 512 ≤ L) : 2 ≤ ipBuf L s := by
  have h22 := sqrt_ge h hL
  have : s ≤ L := Nat.le_trans (Nat.le_mul_of_pos_left s (by omega)) h.1
  have : 1 ≤ L / s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  unfold ipBuf; omega

/-- `buffer_size` is small: `L < 2^26` gives `s < 2^13`. -/
theorem ipBuf_lt {L s : Nat} (h : IsSqrt L s) (hL : 512 ≤ L) (hL' : L < 2 ^ 26) : ipBuf L s < 2 ^ 14 := by
  have h22 := sqrt_ge h hL
  have hd := div_sqrt_le h (by omega)
  have hs : s < 2 ^ 13 := by
    rcases Nat.lt_or_ge s (2 ^ 13) with hc | hc
    · exact hc
    · have : 2 ^ 13 * 2 ^ 13 ≤ s * s := Nat.mul_le_mul hc hc
      have := h.1; omega
  unfold ipBuf; omega

theorem ipFind_lt {L s : Nat} (h : IsSqrt L s) (hL : 512 ≤ L) (hL' : L < 2 ^ 26) : ipFind L s < 2 ^ 15 := by
  have := ipBuf_lt h hL hL'; unfold ipFind; split <;> omega

end ZesuExec.Fn.SortBlock
