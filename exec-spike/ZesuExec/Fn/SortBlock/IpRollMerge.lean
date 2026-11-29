import ZesuExec.Fn.SortBlock.IpRollLem

/-!
# `std.sort.block.block`: the rolling merge's list lemmas (programme plan S28, P3)

The model steps of the in-place pair merge, over lists (no items, no machine):

* `inv_drop`: a drop merges `lastA` (`A₁`, a prefix of what is left of `A`) with the B elements
  `B₁` before the split into the done prefix: the merge prefix grows by a merge of the two when
  `A₁ ≤ B₂` (`lastA ≤ v ≤` the rest of `B`) and `B₁ ≤ A₂` (`B₁ < v ≤` the remaining A blocks).
* `SearchL`, `search_lt`, `search_nlt`, `search_done`: `binaryFirst` on a sorted run.
* `MinL`, `min_lt`, `min_nlt`: the `minA` scan; `min_is_first`: with distinct tags in increasing
  order and the remaining blocks a permutation of `[ix, ix + c)`, the minimum is block `ix`.
* `lt_of_sorted_nodup`: sorted with distinct keys is strictly increasing.
-/

namespace ZesuExec.Fn.SortBlock
open ZesuExec ZesuExec.Fn.MergeInPlace

section
variable {α : Type} {key : α → List Byte}

theorem sorted_append {l₁ l₂ : List α} (h : Sorted key (l₁ ++ l₂)) :
    Sorted key l₁ ∧ Sorted key l₂ ∧ ∀ a ∈ l₁, ∀ b ∈ l₂, leBy key a b :=
  List.pairwise_append.mp h

/-- A drop: the merge prefix `P` grows by `Z`, a merge of `A₁` and `B₁`. -/
theorem inv_drop {X Y P A₁ A₂ B₁ B₂ Z : List α} (h : Inv key X Y P (A₁ ++ A₂) (B₁ ++ B₂))
    (hZ : MergeOf key A₁ B₁ Z) (hAB : ∀ a ∈ A₁, ∀ b ∈ B₂, leBy key a b)
    (hBA : ∀ b ∈ B₁, ∀ a ∈ A₂, leBy key b a) : Inv key X Y (P ++ Z) A₂ B₂ := by
  obtain ⟨hp, hP, hA, hB, hle⟩ := h
  obtain ⟨hA1, hA2, hA12⟩ := sorted_append hA
  obtain ⟨hB1, hB2, hB12⟩ := sorted_append hB
  have hmZ : ∀ z ∈ Z, z ∈ A₁ ∨ z ∈ B₁ := fun z hz => List.mem_append.mp (hZ.1.subset hz)
  refine ⟨?_, ?_, hA2, hB2, ?_⟩
  · refine List.Perm.trans ?_ hp
    simp only [List.append_assoc]
    refine List.Perm.append_left P ?_
    refine List.Perm.trans (List.Perm.append_right _ hZ.1) ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left A₁ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right B₂ List.perm_append_comm
  · unfold Sorted; rw [List.pairwise_append]
    refine ⟨hP, hZ.2, fun p hp z hz => ?_⟩
    rcases hmZ z hz with h' | h'
    · exact hle p hp z (by simp [h'])
    · exact hle p hp z (by simp [h'])
  · intro p hp r hr
    rcases List.mem_append.mp hp with hp | hp
    · exact hle p hp r (by
        rcases List.mem_append.mp hr with hr | hr <;> simp [hr])
    · rcases hmZ p hp with hp | hp <;> rcases List.mem_append.mp hr with hr | hr
      · exact hA12 p hp r hr
      · exact hAB p hp r hr
      · exact hBA p hp r hr
      · exact hB12 p hp r hr

/-! ## `binaryFirst` -/

theorem sorted_get {L : List α} (h : Sorted key L) {i j : Nat} (hij : i ≤ j) (hj : j < L.length) :
    leBy key (L[i]'(by omega)) (L[j]'hj) := by
  rcases Nat.lt_or_ge i j with hl | hl
  · exact (List.pairwise_iff_getElem.mp h) i j (by omega) hj hl
  · have : i = j := by omega
    subst this; exact leBy_refl _

/-- The search's state on the sorted run `L` for `v`: the split lies in `[cur, cur + sz]`. -/
def SearchL (key : α → List Byte) (L : List α) (v : α) (cur sz : Nat) : Prop :=
  cur + sz ≤ L.length ∧ (∀ i (h : i < L.length), i < cur → ltBy key (L[i]'h) v = true) ∧
    ∀ i (h : i < L.length), cur + sz ≤ i → ltBy key (L[i]'h) v = false

theorem search_init (L : List α) (v : α) : SearchL key L v 0 L.length :=
  ⟨by omega, fun _ _ h => absurd h (Nat.not_lt_zero _), fun i h h' => by omega⟩

/-- `lt(L[cur + sz/2], v)`: `cur += sz/2 + sz%2`. -/
theorem search_lt {L : List α} {v : α} {cur sz : Nat} (hL : Sorted key L) (h : SearchL key L v cur sz)
    (hs : 0 < sz) (hlt : ltBy key (L[cur + sz / 2]'(by have := h.1; omega)) v = true) :
    SearchL key L v (cur + sz / 2 + sz % 2) (sz / 2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, fun i hi hic => ?_, fun i hi hic => h3 i hi (by omega)⟩
  rcases Nat.lt_or_ge i cur with hc | hc
  · exact h2 i hi hc
  · have hm : i ≤ cur + sz / 2 := by omega
    exact lt_of_le_lt' (sorted_get hL hm (by omega)) hlt
where
  lt_of_le_lt' {a b c : α} (h1 : leBy key a b) (h2 : ltBy key b c = true) : ltBy key a c = true := by
    unfold leBy ltBy at *
    rcases lexLt_total (key a) (key c) with h | h | h
    · exact h
    · rw [h] at h1; rw [h1] at h2; exact absurd h2 (by simp)
    · rw [lexLt_trans h2 h] at h1; exact absurd h1 (by simp)

/-- `lt(L[cur + sz/2], v)` false: `cur` stays. -/
theorem search_nlt {L : List α} {v : α} {cur sz : Nat} (hL : Sorted key L) (h : SearchL key L v cur sz)
    (hs : 0 < sz) (hlt : ltBy key (L[cur + sz / 2]'(by have := h.1; omega)) v = false) :
    SearchL key L v cur (sz / 2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, h2, fun i hi hic => ?_⟩
  have hm : cur + sz / 2 ≤ i := hic
  have hle := sorted_get hL hm hi
  unfold leBy ltBy at *
  cases hc : lexLt (key (L[i]'hi)) (key v)
  · rfl
  · exfalso
    rcases lexLt_total (key (L[cur + sz / 2]'(by omega))) (key v) with h' | h' | h'
    · rw [h'] at hlt; exact absurd hlt (by simp)
    · rw [h'] at hle; rw [hle] at hc; exact absurd hc (by simp)
    · rw [lexLt_trans hc h'] at hle; exact absurd hle (by simp)

/-! ## The `minA` scan -/

/-- Over the first `q` of `T`: `mn` has the least key. -/
def MinL (key : α → List Byte) (T : Nat → α) (q mn : Nat) : Prop :=
  mn < q ∧ ∀ i < q, leBy key (T mn) (T i)

theorem min_init (T : Nat → α) : MinL key T 1 0 :=
  ⟨by omega, fun i hi => by rw [show i = 0 by omega]; exact leBy_refl _⟩

theorem min_lt {T : Nat → α} {q mn : Nat} (h : MinL key T q mn) (hlt : ltBy key (T q) (T mn) = true) :
    MinL key T (q + 1) q := by
  refine ⟨by omega, fun i hi => ?_⟩
  rcases Nat.lt_or_ge i q with hc | hc
  · exact leBy_trans (leBy_of_lt hlt) (h.2 i hc)
  · rw [show i = q by omega]; exact leBy_refl _

theorem min_nlt {T : Nat → α} {q mn : Nat} (h : MinL key T q mn) (hlt : ltBy key (T q) (T mn) = false) :
    MinL key T (q + 1) mn := by
  refine ⟨by have := h.1; omega, fun i hi => ?_⟩
  rcases Nat.lt_or_ge i q with hc | hc
  · exact h.2 i hc
  · rw [show i = q by omega]; exact hlt

/-- Sorted with distinct keys: strictly increasing. -/
theorem lt_of_sorted_nodup {U : Nat → α} {n i j : Nat}
    (hs : ∀ i j, i ≤ j → j < n → leBy key (U i) (U j))
    (hd : ∀ i j, i < n → j < n → key (U i) = key (U j) → i = j) (hij : i < j) (hj : j < n) :
    ltBy key (U i) (U j) = true := by
  have hle := hs i j (by omega) hj
  unfold leBy ltBy at *
  rcases lexLt_total (key (U i)) (key (U j)) with h | h | h
  · exact h
  · exact absurd (hd i j (by omega) hj h) (by omega)
  · rw [h] at hle; exact absurd hle (by simp)

/-- An injective map from `[0, c)` into `[0, c)` hits every value. -/
theorem inj_surj0 : ∀ {c : Nat} {f : Nat → Nat}, (∀ i < c, f i < c) →
    (∀ i i', i < c → i' < c → f i = f i' → i = i') → ∀ {y : Nat}, y < c → ∃ i < c, f i = y
  | 0, _, _, _, _, hy => absurd hy (Nat.not_lt_zero _)
  | c + 1, f, hr, hi, y, hy => by
    have gr : ∀ i < c, (if f i = c then f c else f i) < c := by
      intro i hic
      split
      · have h1 : f c ≠ c := fun h => by
          have := hi i c (by omega) (by omega) (by omega); omega
        have := hr c (by omega); omega
      · have := hr i (by omega); omega
    have gi : ∀ i i', i < c → i' < c → (if f i = c then f c else f i) = (if f i' = c then f c else f i') →
        i = i' := by
      intro i i' hic hic' he
      by_cases h1 : f i = c <;> by_cases h2 : f i' = c <;> simp only [h1, h2, if_true, if_false] at he
      · exact hi i i' (by omega) (by omega) (by omega)
      · have := hi c i' (by omega) (by omega) he; omega
      · have := hi i c (by omega) (by omega) he; omega
      · exact hi i i' (by omega) (by omega) he
    by_cases hyc : y < c
    · obtain ⟨i, hic, he⟩ := inj_surj0 gr gi hyc
      by_cases h1 : f i = c
      · rw [if_pos h1] at he; exact ⟨c, by omega, he⟩
      · rw [if_neg h1] at he; exact ⟨i, by omega, he⟩
    · have hyc' : y = c := by omega
      subst hyc'
      by_cases h0 : f y = y
      · exact ⟨y, by omega, h0⟩
      · have hfc : f y < y := by have := hr y (by omega); omega
        obtain ⟨i, hic, he⟩ := inj_surj0 gr gi hfc
        by_cases h1 : f i = y
        · exact ⟨i, by omega, h1⟩
        · rw [if_neg h1] at he
          have := hi i y (by omega) (by omega) he; omega

/-- An injective map from `[0, c)` into `[lo, lo + c)` hits every value. -/
theorem inj_surj {f : Nat → Nat} {c lo : Nat} (hr : ∀ i < c, lo ≤ f i ∧ f i < lo + c)
    (hi : ∀ i i', i < c → i' < c → f i = f i' → i = i') {y : Nat} (hy : lo ≤ y ∧ y < lo + c) :
    ∃ i < c, f i = y := by
  obtain ⟨i, hic, he⟩ := inj_surj0 (f := fun i => f i - lo) (c := c)
    (fun i h => by have := hr i h; show f i - lo < c; omega)
    (fun i i' h h' he => hi i i' h h' (by
      have := hr i h; have := hr i' h'; change f i - lo = f i' - lo at he; omega))
    (y := y - lo) (by omega)
  change f i - lo = y - lo at he
  exact ⟨i, hic, by have := hr i hic; omega⟩

/-- The least of the remaining blocks' tags is block `ix`'s: slot `i` holds tag `U (π i)`, `π` a
bijection of `[0, c)` onto `[ix, ix + c)`, the tags strictly increasing. -/
theorem min_is_first {U : Nat → α} {π : Nat → Nat} {n ix c mn : Nat} (hc : ix + c ≤ n)
    (hs : ∀ i j, i ≤ j → j < n → leBy key (U i) (U j))
    (hd : ∀ i j, i < n → j < n → key (U i) = key (U j) → i = j)
    (hr : ∀ i < c, ix ≤ π i ∧ π i < ix + c) (hi : ∀ i i', i < c → i' < c → π i = π i' → i = i')
    (hm : MinL key (fun i => U (π i)) c mn) : π mn = ix := by
  have hc0 : 0 < c := by have := hm.1; omega
  obtain ⟨i0, hi0, he⟩ := inj_surj hr hi (y := ix) ⟨Nat.le_refl _, by omega⟩
  have hle : leBy key (U (π mn)) (U ix) := by have := hm.2 i0 hi0; simp only at this; rwa [he] at this
  have hge := (hr mn hm.1).1
  rcases Nat.lt_or_ge ix (π mn) with h | h
  · have := lt_of_sorted_nodup hs hd h (by have := hr mn hm.1; omega)
    unfold leBy at hle; rw [hle] at this; exact absurd this (by simp)
  · omega


/-- The drop's merge in the rolling invariant's terms: `lastA = Al` (before `v`, the first element
of the minimum remaining block, in `A`), the B elements `Bm` before the split below `v`, the rest
`Bs` not below `v`. -/
theorem inv_drop_v {X Y P Al Ar Bm Bs Z : List α} {v : α} (h : Inv key X Y P (Al ++ v :: Ar) (Bm ++ Bs))
    (hZ : MergeOf key Al Bm Z) (hBm : ∀ b ∈ Bm, ltBy key b v = true)
    (hBs : ∀ b ∈ Bs, ltBy key b v = false) : Inv key X Y (P ++ Z) (v :: Ar) Bs := by
  have hA := h.2.2.1
  obtain ⟨-, hAr, hAl⟩ := sorted_append hA
  refine inv_drop h hZ (fun a ha b hb => leBy_trans (hAl a ha v List.mem_cons_self) (hBs b hb))
    (fun b hb a ha => ?_)
  rcases List.mem_cons.mp ha with rfl | ha
  · exact leBy_of_lt (hBm b hb)
  · exact leBy_of_lt (lt_of_lt_le (hBm b hb) (List.rel_of_pairwise_cons hAr ha))

end

end ZesuExec.Fn.SortBlock
