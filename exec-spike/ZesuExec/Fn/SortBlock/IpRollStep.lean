import ZesuExec.Fn.SortBlock.IpRollPair

/-!
# `std.sort.block.block`: the rolling invariant's steps (programme plan S28, P3)

`roll_step`: rolling the leftmost A block past the next full B block (`blockSwap(blockA.start,
blockB.start, block_size)`) keeps `RollInv`: the B block joins the rolled elements as the new
`lastB`, the A block goes to `blockA`'s end (the block order rotates by one).

Row facts of `bswapG` (`row_bswap_out`, `row_bswap_fst`, `row_bswap_snd`) and of sorted ranges
(`rowsAt_sorted_le`).
-/

namespace ZesuExec.Fn.SortBlock
open ZesuExec ZesuExec.Fn.MergeInPlace

section
variable {E : Nat}

theorem row_bswap_out {G : Nat → Nat → Byte} {p q n x : Nat} (h1 : ¬(p ≤ x ∧ x < p + n))
    (h2 : ¬(q ≤ x ∧ x < q + n)) : row E (bswapG G p q n) x = row E G x := by
  unfold row bswapG; simp only [if_neg h1, if_neg h2]

theorem row_bswap_fst {G : Nat → Nat → Byte} {p q n x : Nat} (h1 : p ≤ x ∧ x < p + n) :
    row E (bswapG G p q n) x = row E G (x - p + q) := by
  unfold row bswapG; simp only [if_pos h1]

theorem row_bswap_snd {G : Nat → Nat → Byte} {p q n x : Nat} (h1 : ¬(p ≤ x ∧ x < p + n))
    (h2 : q ≤ x ∧ x < q + n) : row E (bswapG G p q n) x = row E G (x - q + p) := by
  unfold row bswapG; simp only [if_neg h1, if_pos h2]

theorem roll_mem_rowsAt {G : Nat → Nat → Byte} {a n : Nat} {y : List Byte} :
    y ∈ rowsAt E G a n ↔ ∃ t < n, y = row E G (a + t) := by
  unfold rowsAt; simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩

/-- In a sorted range, an earlier row is not above a later one. -/
theorem rowsAt_sorted_le {key : List Byte → List Byte} {G : Nat → Nat → Byte} {a n x y : Nat}
    (hs : Sorted key (rowsAt E G a n)) (hax : a ≤ x) (hxy : x ≤ y) (hy : y < a + n) :
    leBy key (row E G x) (row E G y) := by
  have := sorted_get hs (i := x - a) (j := y - a) (by omega) (by simp [rowsAt]; omega)
  simp only [rowsAt, List.getElem_map, List.getElem_range] at this
  rwa [show a + (x - a) = x by omega, show a + (y - a) = y by omega] at this

theorem roll_lt_of_le_lt {key : List Byte → List Byte} {a b c : List Byte} (h1 : leBy key a b)
    (h2 : ltBy key b c = true) : ltBy key a c = true :=
  search_lt.lt_of_le_lt' h1 h2

/-- Rows equal at shifted positions. -/
theorem rowsAt_shift {G G' : Nat → Nat → Byte} {a b n : Nat}
    (h : ∀ t < n, row E G (a + t) = row E G' (b + t)) : rowsAt E G a n = rowsAt E G' b n := by
  unfold rowsAt
  exact List.map_congr_left fun t ht => h t (List.mem_range.mp ht)

/-- A row of equal ranges. -/
theorem row_of_rowsAt {G G' : Nat → Nat → Byte} {a b n t : Nat}
    (h : rowsAt E G a n = rowsAt E G' b n) (ht : t < n) : row E G (a + t) = row E G' (b + t) := by
  have := congrArg (fun l => l[t]?) h
  simpa [rowsAt, ht] using this

/-- Rolling the leftmost A block past the next full B block. -/
theorem roll_step {key : List Byte → List Byte} {Gp G1 Ch G : Nat → Nat → Byte} {P : RPar}
    {lr lbl bAe ix : Nat} (hPO : PairOk E key Gp G1 P) (hI : RollInv E key Gp G1 P Ch G lr lbl bAe ix)
    (hix : ix < P.n) (hfull : bAe + P.K ≤ P.e)
    (hno : lbl = 0 ∨ ltBy key (row E G (P.bs lr bAe ix - 1)) (row E G ix) = true) :
    RollInv E key Gp G1 P Ch (bswapG G (P.bs lr bAe ix) bAe P.K) (lr + P.K) P.K (bAe + P.K) ix := by
  obtain ⟨-, hBs, -, -, -, hK, haA, hAe, hna, hb2, hb2a, -, -, -⟩ := hPO
  obtain ⟨⟨-, hixn, hlbl, hlblK, hlr, hbe, hpos⟩, hinv, hlast, hroll, hlt, hblk, hbuf, hsuf, hrest, hb0⟩ := hI
  obtain ⟨bs, hbs⟩ : ∃ bs, bs = P.bs lr bAe ix := ⟨_, rfl⟩
  obtain ⟨la, hla⟩ : ∃ la, la = P.la lr bAe ix := ⟨_, rfl⟩
  obtain ⟨ll, hll⟩ : ∃ ll, ll = P.ll ix := ⟨_, rfl⟩
  have hla' : P.la (lr + P.K) (bAe + P.K) ix = la := by rw [hla]; simp only [RPar.la]; omega
  have hbsl : bs = la + ll + lr := by rw [hbs, hla, hll]
  have hbs' : P.bs (lr + P.K) (bAe + P.K) ix = bs + P.K := by
    show P.la (lr + P.K) (bAe + P.K) ix + P.ll ix + (lr + P.K) = bs + P.K
    rw [hla', ← hll]; omega
  have hAcl : P.a ≤ la := by rw [hla]; simp only [RPar.la]; omega
  rw [← hbs] at hpos hno hblk
  rw [← hla] at hinv
  rw [← hla, ← hll] at hlast hroll
  have hc : 1 ≤ P.n - ix := by omega
  have hbsK : bs + P.K ≤ bAe := by
    have : P.K ≤ (P.n - ix) * P.K := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hout : ∀ x, x < bs → row E (bswapG G bs bAe P.K) x = row E G x :=
    fun x hx => row_bswap_out (by omega) (by omega)
  have hout2 : ∀ x, bAe + P.K ≤ x → row E (bswapG G bs bAe P.K) x = row E G x :=
    fun x hx => row_bswap_out (by omega) (by omega)
  have hmid : ∀ x, bs + P.K ≤ x → x < bAe → row E (bswapG G bs bAe P.K) x = row E G x :=
    fun x hx hx' => row_bswap_out (by omega) (by omega)
  have hfst : ∀ x, bs ≤ x → x < bs + P.K → row E (bswapG G bs bAe P.K) x = row E G (x - bs + bAe) :=
    fun x hx hx' => row_bswap_fst ⟨hx, hx'⟩
  have hsnd : ∀ x, bAe ≤ x → x < bAe + P.K → row E (bswapG G bs bAe P.K) x = row E G (x - bAe + bs) :=
    fun x hx hx' => row_bswap_snd (by omega) ⟨hx, hx'⟩
  have hBe : bAe + P.K - P.mA - (lr + P.K) = bAe - P.mA - lr := by omega
  have hBl : bAe + P.K - (lr + P.K) = bAe - lr := by omega
  unfold RollInv RollOk
  rw [hbs', ← hbs]
  refine ⟨⟨hK, hixn, by omega, Nat.le_refl _, by omega, hfull, by omega⟩, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- the merge prefix
    rw [hla', hBe, rowsAt_of_row fun x _ hx => hout x (by omega)]; exact hinv
  · -- `lastA`
    rw [hla', ← hll]
    have e1 : rowsAt E (bswapG G bs bAe P.K) la ll = rowsAt E G la ll :=
      rowsAt_of_row fun x _ hx => hout x (by omega)
    have e2 : rowsAt E (bswapG G bs bAe P.K) P.b2s (P.b2e - P.b2s) = rowsAt E G P.b2s (P.b2e - P.b2s) :=
      rowsAt_of_row fun x _ hx => hout x (by omega)
    have e3 : rowsAt E (bswapG G bs bAe P.K) P.b2s ll = rowsAt E G P.b2s ll := by
      rcases Nat.lt_or_ge (P.b2e - P.b2s) ll with h | h
      · -- only used when `ll ≤ b2e - b2s`; rows of a range below the block either way
        exact rowsAt_of_row fun x hx hx' => hout x (by
          have : P.b2s + ll ≤ la + ll := by omega
          omega)
      · exact rowsAt_of_row fun x _ hx => hout x (by omega)
    have e4 : rowsAt E (bswapG G bs bAe P.K) (P.b2s + ll) (P.b2e - P.b2s - ll) =
        rowsAt E G (P.b2s + ll) (P.b2e - P.b2s - ll) :=
      rowsAt_of_row fun x hx hx' => hout x (by omega)
    unfold LastIs at hlast ⊢
    rw [e1, e2, e3, e4]; exact hlast
  · -- the rolled elements
    rw [hla', ← hll, hBl, rowsAt_add, rowsAt_add, ← hroll]
    congr 1
    · exact rowsAt_of_row fun x _ hx => hout x (by omega)
    · rw [show la + ll + lr = bs by omega, show bAe - lr + lr = bAe by omega]
      exact rowsAt_shift fun t ht => by
        rw [hfst (bs + t) (by omega) (by omega), show bs + t - bs + bAe = bAe + t by omega]
        exact hsuf _ (by omega) (by omega)
  · -- the rolled elements before `lastB` are below `v`
    intro _ y hy
    rw [hBl, show lr + P.K - P.K = lr by omega] at hy
    obtain ⟨t, ht, rfl⟩ := roll_mem_rowsAt.mp hy
    rcases Nat.lt_or_ge t (lr - lbl) with h | h
    · exact hlt hix _ (roll_mem_rowsAt.mpr ⟨t, h, rfl⟩)
    · rcases hno with h0 | h0
      · omega
      have hl : row E G (bs - 1) = row E Gp (bAe - 1) := by
        have := row_of_rowsAt hroll (t := lr - 1) (by omega)
        rwa [show la + ll + (lr - 1) = bs - 1 by omega, show bAe - lr + (lr - 1) = bAe - 1 by omega]
          at this
      have hv : row E G ix = row E Gp (P.blk ix) := by have := hbuf ix hix; rwa [if_pos (Nat.le_refl _)] at this
      rw [hl, hv] at h0
      exact roll_lt_of_le_lt (rowsAt_sorted_le hBs (by omega) (by omega) (by omega)) h0
  · -- the remaining blocks rotate by one
    obtain ⟨π, hπr, hπi, hπw⟩ := hblk
    refine ⟨fun i => if i + 1 < P.n - ix then π (i + 1) else π 0, fun i hi => ?_, fun i i' hi hi' he => ?_,
      fun i hi => ?_⟩
    · dsimp only
      split
      · exact hπr _ (by omega)
      · exact hπr _ (by omega)
    · simp only at he
      by_cases h1 : i + 1 < P.n - ix <;> by_cases h2 : i' + 1 < P.n - ix <;>
        simp only [h1, h2, if_true, if_false] at he
      · have := hπi _ _ (by omega) (by omega) he; omega
      · have := hπi _ _ (by omega) (by omega) he; omega
      · have := hπi _ _ (by omega) (by omega) he; omega
      · omega
    · simp only
      have hiK : bs + P.K + i * P.K = bs + (i + 1) * P.K := by rw [Nat.succ_mul]; omega
      split
      · next h1 =>
        have hle : (i + 1) * P.K + P.K ≤ (P.n - ix) * P.K := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have hK1 : P.K ≤ (i + 1) * P.K := Nat.le_mul_of_pos_left _ (by omega)
        obtain ⟨hw1, hw2⟩ := hπw (i + 1) h1
        rw [hiK, hmid _ (by omega) (by omega), hw1, ← hw2]
        refine ⟨rfl, rowsAt_of_row fun x hx hx' => hmid x (by omega) (by omega)⟩
      · next h1 =>
        have hi' : i + 1 = P.n - ix := by omega
        have hpos' : bs + (i + 1) * P.K = bAe := by rw [hi']; omega
        obtain ⟨hw1, hw2⟩ := hπw 0 (by omega)
        simp only [Nat.zero_mul, Nat.add_zero] at hw1 hw2
        rw [hiK, hpos', hsnd bAe (Nat.le_refl _) (by omega), show bAe - bAe + bs = bs by omega, hw1,
          ← hw2]
        refine ⟨rfl, rowsAt_shift fun t ht => ?_⟩
        rw [hsnd _ (by omega) (by omega), show bAe + 1 + t - bAe + bs = bs + 1 + t by omega]
  · intro k hk
    rw [hout k (by omega)]; exact hbuf k hk
  · intro x hx hx'
    rw [hout2 x (by omega)]; exact hsuf x (by omega) hx'
  · intro x hx
    have : row E (bswapG G bs bAe P.K) x = row E G x := by
      rcases hx with ⟨_, hx, _⟩ | hx
      · exact hout x (by omega)
      · exact hout2 x (by omega)
    rw [this]; exact hrest x hx
  · intro h0; have := hb0 h0; omega


/-! ## The uneven last B block: three reversals are a rotation -/

/-- The inlined `mem.rotate(items[p .. p+a+u], a)`: reverse `[p, p+a)`, reverse `[p+a, p+a+u)`,
reverse `[p, p+a+u)`. -/
abbrev rot3 (G : Nat → Nat → Byte) (p a u : Nat) : Nat → Nat → Byte :=
  revG (revG (revG G p a (a / 2)) (p + a) u (u / 2)) p (a + u) ((a + u) / 2)

theorem rot3_eq (G : Nat → Nat → Byte) (p a u x o : Nat) :
    rot3 G p a u x o =
      if p ≤ x ∧ x < p + u then G (p + a + (x - p)) o
      else if p + u ≤ x ∧ x < p + a + u then G (x - u) o else G x o := by
  simp only [rot3, revG]
  repeat' split
  all_goals first | rfl | (exfalso; omega) | (congr 1 <;> omega)

/-- The uneven last B block rotated in front of the remaining A blocks. -/
theorem uneven_step {key : List Byte → List Byte} {Gp G1 Ch G : Nat → Nat → Byte} {P : RPar}
    {lr lbl bAe ix : Nat} (hPO : PairOk E key Gp G1 P) (hI : RollInv E key Gp G1 P Ch G lr lbl bAe ix)
    (hix : ix < P.n) (hul : bAe < P.e) (hulK : P.e - bAe < P.K)
    (hno : lbl = 0 ∨ ltBy key (row E G (P.bs lr bAe ix - 1)) (row E G ix) = true) :
    RollInv E key Gp G1 P Ch (rot3 G (P.bs lr bAe ix) (bAe - P.bs lr bAe ix) (P.e - bAe))
      (lr + (P.e - bAe)) (P.e - bAe) P.e ix := by
  obtain ⟨-, hBs, -, -, -, hK, haA, hAe, hna, hb2, hb2a, -, -, -⟩ := hPO
  obtain ⟨⟨-, hixn, hlbl, hlblK, hlr, hbe, hpos⟩, hinv, hlast, hroll, hlt, hblk, hbuf, hsuf, hrest, hb0⟩ := hI
  obtain ⟨bs, hbs⟩ : ∃ bs, bs = P.bs lr bAe ix := ⟨_, rfl⟩
  obtain ⟨la, hla⟩ : ∃ la, la = P.la lr bAe ix := ⟨_, rfl⟩
  obtain ⟨ll, hll⟩ : ∃ ll, ll = P.ll ix := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = P.e - bAe := ⟨_, rfl⟩
  have hla' : P.la (lr + u) P.e ix = la := by rw [hla]; simp only [RPar.la]; omega
  have hbsl : bs = la + ll + lr := by rw [hbs, hla, hll]
  have hbs' : P.bs (lr + u) P.e ix = bs + u := by
    show P.la (lr + u) P.e ix + P.ll ix + (lr + u) = bs + u
    rw [hla', ← hll]; omega
  have hAcl : P.a ≤ la := by rw [hla]; simp only [RPar.la]; omega
  rw [← hbs] at hpos hno hblk
  rw [← hla] at hinv
  rw [← hla, ← hll] at hlast hroll
  have hbsA : bs ≤ bAe := by omega
  -- rows of the rotation
  have hrow : ∀ x, row E (rot3 G bs (bAe - bs) u) x =
      if bs ≤ x ∧ x < bs + u then row E G (bAe + (x - bs))
      else if bs + u ≤ x ∧ x < P.e then row E G (x - u) else row E G x := by
    intro x
    unfold row
    have hpe : bs + (bAe - bs) + u = P.e := by omega
    by_cases h : bs ≤ x ∧ x < bs + u
    · rw [if_pos h]
      exact List.map_congr_left fun o _ => by
        rw [rot3_eq, if_pos h, show bs + (bAe - bs) = bAe by omega]
    · rw [if_neg h]
      by_cases h' : bs + u ≤ x ∧ x < P.e
      · rw [if_pos h']
        exact List.map_congr_left fun o _ => by rw [rot3_eq, if_neg h, if_pos (by omega)]
      · rw [if_neg h']
        exact List.map_congr_left fun o _ => by rw [rot3_eq, if_neg h, if_neg (by omega)]
  have hout : ∀ x, x < bs → row E (rot3 G bs (bAe - bs) u) x = row E G x := fun x hx => by
    rw [hrow, if_neg (by omega), if_neg (by omega)]
  have hout2 : ∀ x, P.e ≤ x → row E (rot3 G bs (bAe - bs) u) x = row E G x := fun x hx => by
    rw [hrow, if_neg (by omega), if_neg (by omega)]
  have hBe : P.e - P.mA - (lr + u) = bAe - P.mA - lr := by omega
  have hBl : P.e - (lr + u) = bAe - lr := by omega
  unfold RollInv RollOk
  rw [← hu, hbs', ← hbs]
  refine ⟨⟨hK, hixn, by omega, by omega, by omega, Nat.le_refl _, by omega⟩, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hla', hBe, rowsAt_of_row fun x _ hx => hout x (by omega)]; exact hinv
  · rw [hla', ← hll]
    have e1 : rowsAt E (rot3 G bs (bAe - bs) u) la ll = rowsAt E G la ll :=
      rowsAt_of_row fun x _ hx => hout x (by omega)
    have e2 : rowsAt E (rot3 G bs (bAe - bs) u) P.b2s (P.b2e - P.b2s) = rowsAt E G P.b2s (P.b2e - P.b2s) :=
      rowsAt_of_row fun x _ hx => hout x (by omega)
    have e3 : rowsAt E (rot3 G bs (bAe - bs) u) P.b2s ll = rowsAt E G P.b2s ll :=
      rowsAt_of_row fun x _ hx => hout x (by omega)
    have e4 : rowsAt E (rot3 G bs (bAe - bs) u) (P.b2s + ll) (P.b2e - P.b2s - ll) =
        rowsAt E G (P.b2s + ll) (P.b2e - P.b2s - ll) :=
      rowsAt_of_row fun x hx hx' => hout x (by omega)
    unfold LastIs at hlast ⊢
    rw [e1, e2, e3, e4]; exact hlast
  · rw [hla', ← hll, hBl, rowsAt_add, rowsAt_add, ← hroll]
    congr 1
    · exact rowsAt_of_row fun x _ hx => hout x (by omega)
    · rw [show la + ll + lr = bs by omega, show bAe - lr + lr = bAe by omega]
      exact rowsAt_shift fun t ht => by
        rw [hrow, if_pos ⟨by omega, by omega⟩, show bs + t - bs = t by omega]
        exact hsuf _ (by omega) (by omega)
  · intro _ y hy
    rw [hBl, show lr + u - u = lr by omega] at hy
    obtain ⟨t, ht, rfl⟩ := roll_mem_rowsAt.mp hy
    rcases Nat.lt_or_ge t (lr - lbl) with h | h
    · exact hlt hix _ (roll_mem_rowsAt.mpr ⟨t, h, rfl⟩)
    · rcases hno with h0 | h0
      · omega
      have hl : row E G (bs - 1) = row E Gp (bAe - 1) := by
        have := row_of_rowsAt hroll (t := lr - 1) (by omega)
        rwa [show la + ll + (lr - 1) = bs - 1 by omega, show bAe - lr + (lr - 1) = bAe - 1 by omega]
          at this
      have hv : row E G ix = row E Gp (P.blk ix) := by have := hbuf ix hix; rwa [if_pos (Nat.le_refl _)] at this
      rw [hl, hv] at h0
      exact roll_lt_of_le_lt (rowsAt_sorted_le hBs (by omega) (by omega) (by omega)) h0
  · obtain ⟨π, hπr, hπi, hπw⟩ := hblk
    refine ⟨π, hπr, hπi, fun i hi => ?_⟩
    obtain ⟨hw1, hw2⟩ := hπw i hi
    have hle : i * P.K + P.K ≤ (P.n - ix) * P.K := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    refine ⟨?_, ?_⟩
    · rw [hrow, if_neg (by omega), if_pos ⟨by omega, by omega⟩, ← hw1]; congr 1; omega
    · rw [← hw2]
      exact rowsAt_shift fun t ht => by
        rw [hrow, if_neg (by omega), if_pos ⟨by omega, by omega⟩]; congr 1; omega
  · intro k hk
    rw [hout k (by omega)]; exact hbuf k hk
  · intro x hx hx'; omega
  · intro x hx
    have : row E (rot3 G bs (bAe - bs) u) x = row E G x := by
      rcases hx with ⟨_, hx, _⟩ | hx
      · exact hout x (by omega)
      · exact hout2 x hx
    rw [this]; exact hrest x hx
  · intro h0; have := hb0 h0; omega

end

end ZesuExec.Fn.SortBlock
