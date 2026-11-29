import ZesuExec.Fn.SortBlock.IpRollStep

/-!
# `std.sort.block.block`: the rolling invariant's drop step (programme plan S28, P3)

A drop (`block.zig` 610–668) from the rolling state `Gr` (`RollInv`, `ix < n`, the drop's
condition, the split `bsp = binaryFirst(v, lastB)`, `mn` the slot of the least tag):

1. `G3 = dropG Gr bs mn ix K`: the minimum block swapped to `blockA.start`, its first element
   swapped back with `buffer1[ix]` (`drop_g3`: block `ix`'s original rows at `bs`, the tag back in
   `buffer1[ix]`, the other blocks in the other slots);
2. `G4`: `lastA` merged with the B elements `[la + ll, bsp)` into `[la, bsp)` (`mergeExternal` or
   `mergeInternal`, as the facts `hM*` state);
3. `G5`: block `ix` copied into the cache (`K ≤ 512`, items unchanged) or block-swapped with
   `buffer2`;
4. `G6 = bswapG G5 bsp (bs + K − Brem) Brem`: `B_remaining` moved behind the new `lastA`.

`drop_step`: `RollInv` at `ix + 1` with `lastA = [bsp, bsp + K)` (block `ix`) and
`lastB = [bsp + K, bs + K)`.
-/

namespace ZesuExec.Fn.SortBlock
open ZesuExec ZesuExec.Fn.MergeInPlace

section
variable {E : Nat}

theorem row_swapE {G : Nat → Nat → Byte} {x y z : Nat} :
    row E (swapE G x y) z = if z = x then row E G y else if z = y then row E G x else row E G z := by
  unfold row swapE
  by_cases h1 : z = x
  · simp only [if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : z = y
    · subst h2; simp only [if_neg h1, if_true]
    · simp only [if_neg h1, if_neg h2]

/-- Distinct keys of a range: equal keys mean equal positions. -/
theorem nodup_row {key : List Byte → List Byte} {G : Nat → Nat → Byte} {n : Nat}
    (h : ((rowsAt E G 0 n).map key).Nodup) {i j : Nat} (hi : i < n) (hj : j < n)
    (he : key (row E G i) = key (row E G j)) : i = j := by
  rcases Nat.lt_trichotomy i j with hl | rfl | hl
  · have := (List.pairwise_iff_getElem.mp h) i j (by simp [rowsAt]; omega) (by simp [rowsAt]; omega) hl
    simp [rowsAt] at this; exact absurd he this
  · rfl
  · have := (List.pairwise_iff_getElem.mp h) j i (by simp [rowsAt]; omega) (by simp [rowsAt]; omega) hl
    simp [rowsAt] at this; exact absurd he.symm this

/-- The least tag's slot holds block `ix`. -/
theorem min_slot {key : List Byte → List Byte} {Gp G1 G : Nat → Nat → Byte} {P : RPar}
    {bAs ix mn : Nat} (hPO : PairOk E key Gp G1 P) (hblk : BlocksAt E Gp G1 P G bAs ix)
    (hix : ix < P.n) (hmt : MinTag E key P G bAs (P.n - ix) mn) :
    ∃ π : Nat → Nat, (∀ i < P.n - ix, ix ≤ π i ∧ π i < P.n) ∧
      (∀ i i', i < P.n - ix → i' < P.n - ix → π i = π i' → i = i') ∧
      (∀ i < P.n - ix, row E G (bAs + i * P.K) = row E G1 (π i) ∧
        rowsAt E G (bAs + i * P.K + 1) (P.K - 1) = rowsAt E Gp (P.blk (π i) + 1) (P.K - 1)) ∧
      ∃ i0 < P.n - ix, mn = bAs + i0 * P.K ∧ π i0 = ix := by
  obtain ⟨-, -, hs1, -, hd1, -⟩ := hPO
  obtain ⟨π, hπr, hπi, hπw⟩ := hblk
  obtain ⟨i0, hi0, hmn, hle⟩ := hmt
  refine ⟨π, hπr, hπi, hπw, i0, hi0, hmn, ?_⟩
  have hm : MinL key (fun i => row E G1 (π i)) (P.n - ix) i0 := by
    refine ⟨hi0, fun i hi => ?_⟩
    have := hle i hi
    rw [hmn, (hπw i0 hi0).1, (hπw i hi).1] at this
    exact this
  exact min_is_first (n := P.n) (by omega)
    (fun i j hij hj => rowsAt_sorted_le (a := 0) (n := P.n) hs1 (by omega) hij (by omega))
    (fun i j hi hj he => nodup_row hd1 hi hj he)
    (fun i hi => ⟨(hπr i hi).1, by have := (hπr i hi).2; omega⟩) hπi hm


/-- `rowsAt` of one more than `n - 1` rows. -/
theorem rowsAt_cons1 (G : Nat → Nat → Byte) {a n : Nat} (hn : 0 < n) :
    rowsAt E G a n = row E G a :: rowsAt E G (a + 1) (n - 1) := by
  rw [show n = 1 + (n - 1) by omega, rowsAt_add, show 1 + (n - 1) - 1 = n - 1 by omega]
  rfl

/-- Multiples of `K` apart are `K` apart. -/
theorem mul_sep {i j K : Nat} (h : i ≠ j) : i * K + K ≤ j * K ∨ j * K + K ≤ i * K := by
  rcases Nat.lt_or_ge i j with hl | hl
  · left; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hl
  · right; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)

/-- The drop's first two moves: the minimum block to `blockA.start`, its first element back. -/
theorem drop_g3 {key : List Byte → List Byte} {Gp G1 Ch Gr : Nat → Nat → Byte} {P : RPar}
    {lr lbl bAe ix mn : Nat} (hPO : PairOk E key Gp G1 P)
    (hI : RollInv E key Gp G1 P Ch Gr lr lbl bAe ix) (hix : ix < P.n)
    (hmt : MinTag E key P Gr (P.bs lr bAe ix) (P.n - ix) mn) :
    let bs := P.bs lr bAe ix
    let G3 := dropG Gr bs mn ix P.K
    rowsAt E G3 bs P.K = rowsAt E Gp (P.blk ix) P.K ∧ row E G3 ix = row E G1 ix ∧
      (∀ x, x < bs → x ≠ ix → row E G3 x = row E Gr x) ∧
      (∀ x, bAe ≤ x → row E G3 x = row E Gr x) ∧
      BlocksAt E Gp G1 P G3 (bs + P.K) (ix + 1) := by
  intro bs G3
  have hPO' := hPO
  obtain ⟨-, -, -, -, -, hK, haA, -, hna, -, -, -, -, -, -⟩ := hPO'
  obtain ⟨⟨-, -, -, -, hlr, -, hpos⟩, -, -, -, -, hblk, hbuf, -, -⟩ := hI
  obtain ⟨π, hπr, hπi, hπw, i0, hi0, hmn, hπ0⟩ := min_slot hPO hblk hix hmt
  have hbs : bs = P.bs lr bAe ix := rfl
  rw [← hbs] at hpos hπw hmn
  have hAbs : P.a ≤ bs := by simp only [hbs, RPar.bs, RPar.la]; omega
  have hmnK : mn + P.K ≤ bAe := by
    have : i0 * P.K + P.K ≤ (P.n - ix) * P.K := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hsep : mn = bs ∨ bs + P.K ≤ mn := by
    rcases Nat.eq_zero_or_pos i0 with h | h
    · left; rw [hmn, h]; simp
    · right; have : P.K ≤ i0 * P.K := Nat.le_mul_of_pos_left _ h
      omega
  -- rows of the block swap
  have hB : ∀ z, row E (bswapG Gr bs mn P.K) z =
      if bs ≤ z ∧ z < bs + P.K then row E Gr (z - bs + mn)
      else if mn ≤ z ∧ z < mn + P.K then row E Gr (z - mn + bs) else row E Gr z := by
    intro z
    by_cases h1 : bs ≤ z ∧ z < bs + P.K
    · rw [if_pos h1]; exact row_bswap_fst h1
    · rw [if_neg h1]
      by_cases h2 : mn ≤ z ∧ z < mn + P.K
      · rw [if_pos h2]; exact row_bswap_snd h1 h2
      · rw [if_neg h2]; exact row_bswap_out h1 h2
  have hG3 : ∀ z, row E G3 z =
      if z = bs then row E (bswapG Gr bs mn P.K) ix
      else if z = ix then row E (bswapG Gr bs mn P.K) bs else row E (bswapG Gr bs mn P.K) z :=
    fun z => row_swapE
  have hBix : row E (bswapG Gr bs mn P.K) ix = row E Gr ix := by
    rw [hB, if_neg (by omega), if_neg (by omega)]
  have hBbs : row E (bswapG Gr bs mn P.K) bs = row E Gr mn := by
    rw [hB, if_pos ⟨Nat.le_refl _, by omega⟩, show bs - bs + mn = mn by omega]
  have hv : row E Gr ix = row E Gp (P.blk ix) := by
    have := hbuf ix hix; rwa [if_pos (Nat.le_refl _)] at this
  obtain ⟨hw1, hw2⟩ := hπw i0 hi0
  rw [← hmn, hπ0] at hw1 hw2
  refine ⟨?_, ?_, fun x hx hx' => ?_, fun x hx => ?_, ?_⟩
  · rw [rowsAt_cons1 _ hK, rowsAt_cons1 _ hK, hG3, if_pos rfl, hBix, hv]
    congr 1
    rw [← hw2]
    exact rowsAt_shift fun t ht => by
      rw [hG3, if_neg (by omega), if_neg (by omega), hB, if_pos ⟨by omega, by omega⟩]
      congr 1; omega
  · rw [hG3, if_neg (by omega), if_pos rfl, hBbs, hw1]
  · rw [hG3, if_neg (by omega), if_neg hx', hB, if_neg (by omega), if_neg (by omega)]
  · rw [hG3, if_neg (by omega), if_neg (by omega), hB, if_neg (by omega), if_neg (by omega)]
  · refine ⟨fun i => if i + 1 = i0 then π 0 else π (i + 1), fun i hi => ?_, fun i i' hi hi' he => ?_,
      fun i hi => ?_⟩
    · dsimp only
      split
      · next h =>
        have h0 : π 0 ≠ ix := fun h' => by
          have := hπi 0 i0 (by omega) hi0 (h'.trans hπ0.symm); omega
        have := hπr 0 (by omega); omega
      · next h =>
        have h0 : π (i + 1) ≠ ix := fun h' => by
          have := hπi (i + 1) i0 (by omega) hi0 (h'.trans hπ0.symm); omega
        have := hπr (i + 1) (by omega); omega
    · simp only at he
      by_cases h1 : i + 1 = i0 <;> by_cases h2 : i' + 1 = i0 <;>
        simp only [h1, h2, if_true, if_false] at he
      · omega
      · have := hπi 0 (i' + 1) (by omega) (by omega) he; omega
      · have := hπi (i + 1) 0 (by omega) (by omega) he; omega
      · have := hπi (i + 1) (i' + 1) (by omega) (by omega) he; omega
    · dsimp only
      have hiK : bs + P.K + i * P.K = bs + (i + 1) * P.K := by rw [Nat.succ_mul]; omega
      have hK1 : P.K ≤ (i + 1) * P.K := Nat.le_mul_of_pos_left _ (by omega)
      have hle : (i + 1) * P.K + P.K ≤ (P.n - ix) * P.K := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      rw [hiK]
      split
      · next h =>
        have hz : bs + (i + 1) * P.K = mn := by rw [hmn, h]
        obtain ⟨hv1, hv2⟩ := hπw 0 (by omega)
        simp only [Nat.zero_mul, Nat.add_zero] at hv1 hv2
        rw [hz]
        refine ⟨?_, ?_⟩
        · rw [hG3, if_neg (by omega), if_neg (by omega), hB, if_neg (by omega),
            if_pos ⟨Nat.le_refl _, by omega⟩, show mn - mn + bs = bs by omega, hv1]
        · rw [← hv2]
          exact rowsAt_shift fun t ht => by
            rw [hG3, if_neg (by omega), if_neg (by omega), hB, if_neg (by omega),
              if_pos ⟨by omega, by omega⟩]
            congr 1; omega
      · next h =>
        obtain ⟨hv1, hv2⟩ := hπw (i + 1) (by omega)
        have hs2 := mul_sep (K := P.K) h
        refine ⟨?_, ?_⟩
        · rw [hG3, if_neg (by omega), if_neg (by omega), hB, if_neg (by omega), if_neg (by omega), hv1]
        · rw [← hv2]
          exact rowsAt_of_row fun z hz hz' => by
            rw [hG3, if_neg (by omega), if_neg (by omega), hB, if_neg (by omega), if_neg (by omega)]


theorem ac_succ (P : RPar) (ix : Nat) : P.Ac (ix + 1) = P.Ac ix + P.ll ix := by
  simp only [RPar.Ac, RPar.ll]
  by_cases h : ix = 0
  · subst h; simp
  · rw [if_neg (by omega), if_neg h, if_neg h, Nat.add_sub_cancel, Nat.add_assoc, ← Nat.succ_mul,
      show (ix - 1).succ = ix by omega]

theorem blk_eq (P : RPar) (ix : Nat) : P.blk ix = P.a + P.Ac ix + P.ll ix := by
  simp only [RPar.blk, RPar.Ac, RPar.ll]
  by_cases h : ix = 0
  · subst h; simp
  · rw [if_neg h, if_neg h, show ix = ix - 1 + 1 by omega, Nat.succ_mul, Nat.add_sub_cancel]; omega

theorem blk_lt (P : RPar) {ix : Nat} (hK : 0 < P.K) (haA : P.a ≤ P.mA) (hix : ix < P.n) :
    P.blk ix + P.K ≤ P.mA := by
  have hdiv := Nat.div_add_mod (P.mA - P.a) P.K
  have : ix * P.K + P.K ≤ P.n * P.K := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hix
  simp only [RPar.blk, RPar.f, RPar.n] at *
  rw [Nat.mul_comm] at hdiv; omega

theorem nlt_of_le {key : List Byte → List Byte} {a b c : List Byte} (h1 : leBy key a b)
    (h2 : ltBy key a c = false) : ltBy key b c = false := by
  cases h : ltBy key b c
  · rfl
  · have := roll_lt_of_le_lt h1 h; rw [this] at h2; exact absurd h2 (by simp)

/-- The drop step: `RollInv` at `ix + 1`. -/
theorem drop_step {key : List Byte → List Byte} {Gp G1 Chr Gr G4 G5 Ch : Nat → Nat → Byte} {P : RPar}
    {lr lbl bAe ix bBs bBe bsp mn : Nat} (hPO : PairOk E key Gp G1 P)
    (hI : RollInv E key Gp G1 P Chr Gr lr lbl bAe ix) (hbb : BlkB P bAe bBs bBe) (hix : ix < P.n)
    (hdc : DropCond E key P Gr lr lbl bAe ix bBs bBe)
    (hsp : Split E key P Gr lr lbl bAe ix bsp)
    (hmt : MinTag E key P Gr (P.bs lr bAe ix) (P.n - ix) mn)
    (hM1 : MergeOf key (rowsAt E Gp (P.a + P.Ac ix) (P.ll ix))
      (rowsAt E (dropG Gr (P.bs lr bAe ix) mn ix P.K) (P.la lr bAe ix + P.ll ix)
        (bsp - (P.la lr bAe ix + P.ll ix)))
      (rowsAt E G4 (P.la lr bAe ix) (bsp - P.la lr bAe ix)))
    (hM2 : ∀ y, (y < P.la lr bAe ix ∨ bsp ≤ y) ∧ ¬(P.b2s ≤ y ∧ y < P.b2e) →
      row E G4 y = row E (dropG Gr (P.bs lr bAe ix) mn ix P.K) y)
    (hM3 : P.ll ix ≤ 512 → ∀ y, P.b2s ≤ y → y < P.b2e →
      row E G4 y = row E (dropG Gr (P.bs lr bAe ix) mn ix P.K) y)
    (hM4 : 512 < P.ll ix →
      (rowsAt E G4 P.b2s (P.ll ix)).Perm
        (rowsAt E (dropG Gr (P.bs lr bAe ix) mn ix P.K) (P.la lr bAe ix) (P.ll ix)) ∧
      ∀ y, P.b2s + P.ll ix ≤ y → y < P.b2e → row E G4 y = row E (dropG Gr (P.bs lr bAe ix) mn ix P.K) y)
    (hC : P.K ≤ 512 ∧ G5 = G4 ∧ rowsAt E Ch 0 P.K = rowsAt E G4 (P.bs lr bAe ix) P.K ∨
      512 < P.K ∧ G5 = bswapG G4 (P.bs lr bAe ix) P.b2s P.K) :
    RollInv E key Gp G1 P Ch
      (bswapG G5 bsp (P.bs lr bAe ix + P.K - (P.bs lr bAe ix - bsp)) (P.bs lr bAe ix - bsp))
      (P.bs lr bAe ix - bsp) (P.bs lr bAe ix - bsp) bAe (ix + 1) := by
  have hg3 := drop_g3 hPO hI hix hmt
  obtain ⟨hg1, hg2, hg3o, hg4, hg5⟩ := hg3
  obtain ⟨hAs, hBs, -, -, -, hK, haA, hAe, hna, hb2, hb2a, hb2n, -, -, hbig⟩ := hPO
  obtain ⟨⟨-, hixn, hlbl, hlblK, hlr, hbe, hpos⟩, hinv, hlast, hroll, hlt, -, hbuf, hsuf, hrest, -⟩ := hI
  obtain ⟨hsp1, hsp2, hspl, hspr⟩ := hsp
  unfold DropCond at hdc
  -- names
  obtain ⟨bs, hbs⟩ : ∃ bs, bs = P.bs lr bAe ix := ⟨_, rfl⟩
  obtain ⟨la, hla⟩ : ∃ la, la = P.la lr bAe ix := ⟨_, rfl⟩
  obtain ⟨ll, hll⟩ : ∃ ll, ll = P.ll ix := ⟨_, rfl⟩
  obtain ⟨G3, hG3⟩ : ∃ G3, G3 = dropG Gr bs mn ix P.K := ⟨_, rfl⟩
  obtain ⟨Br, hBr⟩ : ∃ Br, Br = bs - bsp := ⟨_, rfl⟩
  have hbsl : bs = la + ll + lr := by rw [hbs, hla, hll]
  rw [← hbs] at hpos hsp1 hsp2 hspl hspr hdc hM1 hM2 hM3 hM4 hC hg1 hg2 hg3o hg4 hg5 ⊢
  rw [← hla] at hinv hM1 hM2 hM4 hlast hroll
  rw [← hll] at hlast hroll hM1 hM3 hM4
  rw [← hG3] at hM1 hM2 hM3 hM4 hg1 hg2 hg3o hg4 hg5
  rw [← hBr]
  have hAcl : P.a ≤ la := by rw [hla]; simp only [RPar.la]; omega
  have hixa : ix < P.a := by omega
  have hbsK : bs + P.K ≤ bAe := by
    have : P.K ≤ (P.n - ix) * P.K := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hBrK : Br ≤ P.K := by omega
  have hll1 : P.ll (ix + 1) = P.K := by simp [RPar.ll]
  have hla' : P.la Br bAe (ix + 1) = bsp := by
    show P.a + P.Ac (ix + 1) + (bAe - P.mA - Br) = bsp
    rw [ac_succ, ← hll]
    have : la = P.a + P.Ac ix + (bAe - P.mA - lr) := hla
    omega
  have hbs' : P.bs Br bAe (ix + 1) = bs + P.K := by
    show P.la Br bAe (ix + 1) + P.ll (ix + 1) + Br = bs + P.K
    rw [hla', hll1]; omega
  have hbufd : ∀ y, y < P.a → ¬(P.b2s ≤ y ∧ y < P.b2e) → y < P.n ∨ P.n ≤ y := fun y _ _ => by omega
  -- the buffer below the pair
  have hb2K : 512 < P.K → P.b2s + P.K ≤ P.b2e := fun h => by
    have := (hb2n (hbig h)).2; omega
  -- rows of G6 from G5, of G5 from G4
  obtain ⟨G6, hG6⟩ : ∃ G6, G6 = bswapG G5 bsp (bs + P.K - Br) Br := ⟨_, rfl⟩
  rw [← hG6]
  have h6a : ∀ x, bsp ≤ x → x < bs → row E G6 x = row E G5 (x - bsp + (bs + P.K - Br)) := by
    intro x h1 h2; rw [hG6]; exact row_bswap_fst ⟨h1, by omega⟩
  have h6b : ∀ x, bs + P.K - Br ≤ x → x < bs + P.K → row E G6 x = row E G5 (x - (bs + P.K - Br) + bsp) := by
    intro x h1 h2; rw [hG6]; exact row_bswap_snd (by omega) ⟨h1, by omega⟩
  have h6o : ∀ x, (x < bsp ∨ (bs ≤ x ∧ x < bs + P.K - Br) ∨ bs + P.K ≤ x) → row E G6 x = row E G5 x := by
    intro x h; rw [hG6]; exact row_bswap_out (by omega) (by omega)
  have h5o : ∀ x, ¬(bs ≤ x ∧ x < bs + P.K) → ¬(P.b2s ≤ x ∧ x < P.b2e) → row E G5 x = row E G4 x := by
    intro x h1 h2
    rcases hC with ⟨-, rfl, -⟩ | ⟨hKb, rfl⟩
    · rfl
    · exact row_bswap_out h1 (by have := hb2K hKb; omega)
  -- G6 agrees with G3 away from the merged range, the moved block and the buffer
  have h63 : ∀ x, (x < la ∨ bs + P.K ≤ x) → ¬(P.b2s ≤ x ∧ x < P.b2e) → row E G6 x = row E G3 x := by
    intro x h1 h2
    rw [h6o x (by omega), h5o x (by omega) h2, hM2 x ⟨by omega, h2⟩]
  -- rows of G3 below `bs`, apart from `ix`
  have hroll' : ∀ t, t < lr → row E G3 (la + ll + t) = row E Gp (bAe - lr + t) := by
    intro t ht
    rw [hg3o _ (by omega) (by omega)]
    exact row_of_rowsAt hroll ht
  have hv : row E Gr ix = row E Gp (P.blk ix) := by
    have := hbuf ix hix; rwa [if_pos (Nat.le_refl _)] at this
  -- the buffer's rows of G4
  have hbuf4 : (rowsAt E G4 P.b2s (P.b2e - P.b2s)).Perm (rowsAt E G1 P.b2s (P.b2e - P.b2s)) := by
    unfold LastIs at hlast
    have h3r : ∀ y, y < bs → y ≠ ix → row E G3 y = row E Gr y := hg3o
    rcases Nat.lt_or_ge 512 ll with hl | hl
    · obtain ⟨hp, hr⟩ := hM4 hl
      obtain ⟨-, hlen, hperm⟩ := hlast.2 hl
      have e : rowsAt E G4 P.b2s (P.b2e - P.b2s) =
          rowsAt E G4 P.b2s ll ++ rowsAt E G4 (P.b2s + ll) (P.b2e - P.b2s - ll) := by
        rw [← rowsAt_add]; congr 1; omega
      have e2 : rowsAt E G4 (P.b2s + ll) (P.b2e - P.b2s - ll) =
          rowsAt E Gr (P.b2s + ll) (P.b2e - P.b2s - ll) :=
        rowsAt_of_row fun y hy hy' => by
          rw [hr y hy (by omega), h3r y (by omega) (by
            intro h; subst h; have := (hb2n (by omega)).1; omega)]
      have e3 : rowsAt E G3 la ll = rowsAt E Gr la ll :=
        rowsAt_of_row fun y hy hy' => h3r y (by omega) (by omega)
      rw [e, e2]
      rw [e3] at hp
      exact (hp.append (List.Perm.refl _)).trans hperm
    · obtain ⟨-, -, hperm⟩ := hlast.1 hl
      have e : rowsAt E G4 P.b2s (P.b2e - P.b2s) = rowsAt E Gr P.b2s (P.b2e - P.b2s) :=
        rowsAt_of_row fun y hy hy' => by
          rw [hM3 hl y hy (by omega), h3r y (by omega) (by
            intro h; subst h; have := (hb2n (by omega)).1; omega)]
      rw [e]; exact hperm
  have hBe : bAe - P.mA - Br = (bAe - P.mA - lr) + (bsp - (la + ll)) := by omega
  unfold RollInv RollOk
  rw [hbs', hla', hll1]
  refine ⟨⟨hK, by omega, Nat.le_refl _, hBrK, by omega, hbe, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun h => absurd h (Nat.succ_ne_zero _)⟩
  · have : (P.n - ix) * P.K = (P.n - (ix + 1)) * P.K + P.K := by
      rw [← Nat.succ_mul]; congr 1; omega
    omega
  · -- the merge prefix grows by the merge
    have hpre : rowsAt E G6 P.a (bsp - P.a) = rowsAt E Gr P.a (la - P.a) ++ rowsAt E G4 la (bsp - la) := by
      rw [show bsp - P.a = (la - P.a) + (bsp - la) by omega, rowsAt_add,
        show P.a + (la - P.a) = la by omega]
      congr 1
      · exact rowsAt_of_row fun y hy hy' => by
          rw [h63 y (by omega) (by omega), hg3o y (by omega) (by omega)]
      · exact rowsAt_of_row fun y hy hy' => by
          rw [h6o y (by omega), h5o y (by omega) (by omega)]
    rw [hpre]
    -- `A` from `Ac`: `lastA`, then block `ix`'s first element and the rest
    have hblk : P.blk ix = P.a + P.Ac ix + ll := by rw [blk_eq, hll]
    have hbl := blk_lt P hK haA hix
    have hA : (rA E Gp P).drop (P.Ac ix) = rowsAt E Gp (P.a + P.Ac ix) ll ++
        row E Gp (P.blk ix) :: rowsAt E Gp (P.blk ix + 1) (P.mA - P.a - P.Ac ix - ll - 1) := by
      rw [rA, rowsAt_drop, show P.mA - P.a - P.Ac ix = ll + (P.mA - P.a - P.Ac ix - ll) by omega,
        rowsAt_add, rowsAt_cons1 _ (show 0 < P.mA - P.a - P.Ac ix - ll by omega), ← hblk]
      congr 3; omega
    have hB : (rB E Gp P).drop (bAe - P.mA - lr) = rowsAt E G3 (la + ll) (bsp - (la + ll)) ++
        (rB E Gp P).drop (bAe - P.mA - Br) := by
      rw [rB, rowsAt_drop, rowsAt_drop, hBe,
        show P.e - P.mA - (bAe - P.mA - lr) = (bsp - (la + ll)) + (P.e - P.mA - (bAe - P.mA - lr) -
          (bsp - (la + ll))) by omega, rowsAt_add]
      congr 1
      · exact (rowsAt_shift fun t ht => by
          rw [hroll' t (by omega), show P.mA + (bAe - P.mA - lr) + t = bAe - lr + t by omega]).symm
      · congr 1 <;> omega
    have hA2 : (rA E Gp P).drop (P.Ac (ix + 1)) =
        row E Gp (P.blk ix) :: rowsAt E Gp (P.blk ix + 1) (P.mA - P.a - P.Ac ix - ll - 1) := by
      rw [rA, rowsAt_drop, ac_succ, ← hll,
        rowsAt_cons1 _ (show 0 < P.mA - P.a - (P.Ac ix + ll) by omega), ← Nat.add_assoc, ← hblk]
      congr 2; omega
    rw [hA, hB] at hinv
    rw [hA2]
    refine inv_drop_v hinv hM1 (fun b hb => ?_) (fun b hb => ?_)
    · obtain ⟨t, ht, rfl⟩ := roll_mem_rowsAt.mp hb
      rw [hroll' t (by omega)]
      rcases Nat.lt_or_ge t (lr - lbl) with h | h
      · exact hlt hix _ (roll_mem_rowsAt.mpr ⟨t, h, rfl⟩)
      · have := hspl (row E Gr (la + ll + t)) (roll_mem_rowsAt.mpr ⟨la + ll + t - (bs - lbl), by omega,
          by congr 1; omega⟩)
        rw [hv, show la + ll + t = (la + ll) + t from rfl] at this
        rwa [← row_of_rowsAt hroll (by omega)] 
    · rw [rB, rowsAt_drop] at hb
      obtain ⟨t, ht, rfl⟩ := roll_mem_rowsAt.mp hb
      have hx : P.mA + (bAe - P.mA - Br) + t = bAe - Br + t := by omega
      rw [hx]
      rcases Nat.lt_or_ge t Br with h | h
      · have e1 := row_of_rowsAt hroll (t := lr - Br + t) (by omega)
        rw [show bAe - lr + (lr - Br + t) = bAe - Br + t by omega] at e1
        rw [← e1, ← hv]
        exact hspr _ (roll_mem_rowsAt.mpr ⟨t, by omega, by congr 1; omega⟩)
      · rcases hdc with ⟨h0, hnl⟩ | h0
        · have e1 := row_of_rowsAt hroll (t := lr - 1) (by omega)
          rw [show la + ll + (lr - 1) = bs - 1 by omega, show bAe - lr + (lr - 1) = bAe - 1 by omega] at e1
          rw [e1, hv] at hnl
          exact nlt_of_le (rowsAt_sorted_le hBs (by omega) (by omega) (by omega)) hnl
        · rcases hbb with ⟨h1, h2⟩ | ⟨-, h2⟩
          · have : bAe = P.e := by
              rw [← h0, h1] at h2
              rcases Nat.le_total (bAe + P.K) P.e with hh | hh
              · rw [Nat.min_eq_left hh] at h2; omega
              · rw [Nat.min_eq_right hh] at h2; omega
            omega
          · omega
  · -- `lastA` is block `ix`
    have hrot : rowsAt E G6 bsp P.K = rowsAt E G5 (bs + P.K - Br) Br ++ rowsAt E G5 bs (P.K - Br) := by
      rw [show P.K = Br + (P.K - Br) by omega, rowsAt_add, show bsp + Br = bs by omega,
        show Br + (P.K - Br) - Br = P.K - Br by omega]
      congr 1
      · exact rowsAt_shift fun t ht => by
          rw [h6a _ (by omega) (by omega)]; congr 1; omega
      · exact rowsAt_of_row fun x hx hx' => h6o x (by omega)
    have hrot' : (rowsAt E G6 bsp P.K).Perm (rowsAt E G5 bs P.K) := by
      rw [hrot, show rowsAt E G5 bs P.K = rowsAt E G5 bs (P.K - Br) ++ rowsAt E G5 (bs + P.K - Br) Br by
        rw [show bs + P.K - Br = bs + (P.K - Br) by omega, ← rowsAt_add]; congr 1; omega]
      exact List.perm_append_comm
    have hL : rowsAt E Gp (P.a + P.Ac (ix + 1)) P.K = rowsAt E G3 bs P.K := by
      rw [hg1, ac_succ, ← hll, blk_eq, hll]; congr 1; omega
    have h4bs : rowsAt E G4 bs P.K = rowsAt E G3 bs P.K :=
      rowsAt_of_row fun x hx hx' => hM2 x ⟨by omega, by omega⟩
    unfold LastIs
    rw [hL]
    rcases hC with ⟨hKc, hG54, hch⟩ | ⟨hKb, hG5⟩
    · rw [hG54] at hrot' hG6
      refine ⟨fun _ => ⟨by rw [hch, h4bs], by rw [← h4bs]; exact hrot', ?_⟩, fun h => absurd h (by omega)⟩
      have e : rowsAt E G6 P.b2s (P.b2e - P.b2s) = rowsAt E G4 P.b2s (P.b2e - P.b2s) :=
        rowsAt_of_row fun x hx hx' => by rw [hG6]; exact row_bswap_out (by omega) (by omega)
      rw [e]; exact hbuf4
    · rw [hG5] at hrot' hG6
      refine ⟨fun h => absurd h (by omega), fun _ => ⟨?_, by have := hb2K hKb; omega, ?_⟩⟩
      · rw [← h4bs]
        exact rowsAt_shift fun t ht => by
          rw [hG6, row_bswap_out (by have := hb2K hKb; omega) (by omega),
            row_bswap_snd (by have := hb2K hKb; omega) ⟨by omega, by omega⟩]
          congr 1; omega
      · have hb := hb2K hKb
        have e1 : (rowsAt E G6 bsp P.K).Perm (rowsAt E G4 P.b2s P.K) := by
          refine hrot'.trans (List.Perm.of_eq ?_)
          exact rowsAt_shift fun t ht => by rw [row_bswap_fst ⟨by omega, by omega⟩]; congr 1; omega
        have e2 : rowsAt E G6 (P.b2s + P.K) (P.b2e - P.b2s - P.K) =
            rowsAt E G4 (P.b2s + P.K) (P.b2e - P.b2s - P.K) :=
          rowsAt_of_row fun x hx hx' => by
            rw [hG6, row_bswap_out (by omega) (by omega), row_bswap_out (by omega) (by omega)]
        rw [e2]
        refine (e1.append (List.Perm.refl _)).trans ?_
        rw [← rowsAt_add, show P.K + (P.b2e - P.b2s - P.K) = P.b2e - P.b2s by omega]
        exact hbuf4
  · -- `lastB`: `B_remaining`
    exact rowsAt_shift fun t ht => by
      rw [h6b _ (by omega) (by omega), show bsp + P.K + t - (bs + P.K - Br) + bsp = bsp + t by omega,
        h5o _ (by omega) (by omega), hM2 _ ⟨by omega, by omega⟩,
        show bsp + t = la + ll + (lr - Br + t) by omega, hroll' _ (by omega)]
      congr 1; omega
  · intro _ y hy
    rw [Nat.sub_self] at hy; simp [rowsAt] at hy
  · obtain ⟨π, hπr, hπi, hπw⟩ := hg5
    refine ⟨π, hπr, hπi, fun i hi => ?_⟩
    obtain ⟨hw1, hw2⟩ := hπw i hi
    refine ⟨by rw [← hw1]; exact h63 _ (by omega) (by omega), ?_⟩
    rw [← hw2]; exact rowsAt_of_row fun x hx hx' => h63 x (by omega) (by omega)
  · intro k hk
    have hkb : ¬(P.b2s ≤ k ∧ k < P.b2e) := fun h => by have := (hb2n (by omega)).1; omega
    rw [h63 k (by omega) hkb]
    by_cases hki : k = ix
    · subst hki; rw [hg2, if_neg (by omega)]
    · rw [hg3o k (by omega) hki, hbuf k hk]
      by_cases h1 : ix ≤ k
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
  · intro x hx hx'
    rw [h63 x (by omega) (by omega), hg4 x hx]; exact hsuf x hx hx'
  · intro x hx
    have : row E G6 x = row E Gr x := by
      rcases hx with ⟨h1, h2, h3⟩ | hx
      · rw [h63 x (by omega) h3, hg3o x (by omega) (by omega)]
      · rw [h63 x (by omega) (by omega), hg4 x (by omega)]
    rw [this]; exact hrest x hx


theorem row_tagG {G : Nat → Nat → Byte} {t K k e : Nat} :
    row E (tagG G t K k) e = if e < k then row E G (t + e * K)
      else if t ≤ e ∧ (e - t) % K = 0 ∧ (e - t) / K < k then row E G ((e - t) / K) else row E G e := by
  unfold row tagG
  by_cases h1 : e < k
  · simp only [if_pos h1]
  · by_cases h2 : t ≤ e ∧ (e - t) % K = 0 ∧ (e - t) / K < k
    · simp only [if_neg h1, if_pos h2]
    · simp only [if_neg h1, if_neg h2]

/-- The rolling loop's start: the tags swapped in (`tagG`), `firstA` copied into the cache or
block-swapped into `buffer2`. -/
theorem roll_init {key : List Byte → List Byte} {Gp G1 Ch G' : Nat → Nat → Byte} {P : RPar}
    (hPO : PairOk E key Gp G1 P)
    (hC : P.f ≤ 512 ∧ G' = tagG Gp (P.a + P.f) P.K P.n ∧ rowsAt E Ch 0 P.f = rowsAt E Gp P.a P.f ∨
      512 < P.f ∧ G' = bswapG (tagG Gp (P.a + P.f) P.K P.n) P.a P.b2s P.f) :
    RollInv E key Gp G1 P Ch G' 0 0 P.mA 0 := by
  obtain ⟨hAs, hBs, -, -, -, hK, haA, hAe, hna, hb2, hb2a, hb2n, hg1, hb2p, hbig⟩ := hPO
  have hdiv := Nat.div_add_mod (P.mA - P.a) P.K
  have hf : P.f < P.K := Nat.mod_lt _ hK
  have hnK : P.a + P.f + P.n * P.K = P.mA := by
    simp only [RPar.f, RPar.n] at *; rw [Nat.mul_comm] at hdiv; omega
  obtain ⟨t, ht⟩ : ∃ t, t = P.a + P.f := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = tagG Gp t P.K P.n := ⟨_, rfl⟩
  rw [← ht, ← hG] at hC
  -- rows of the tagged items
  have hT : ∀ e, row E G e = if e < P.n then row E Gp (t + e * P.K)
      else if t ≤ e ∧ (e - t) % P.K = 0 ∧ (e - t) / P.K < P.n then row E Gp ((e - t) / P.K)
      else row E Gp e := fun e => by rw [hG]; exact row_tagG
  have hTo : ∀ e, P.n ≤ e → (e < t ∨ t + P.n * P.K ≤ e) → row E G e = row E Gp e := by
    intro e h1 h2
    rw [hT, if_neg (by omega), if_neg]
    rintro ⟨h3, -, h5⟩
    rcases h2 with h2 | h2
    · omega
    · have : P.n ≤ (e - t) / P.K := (Nat.le_div_iff_mul_le hK).mpr (by omega)
      omega
  have hTs : ∀ i u, i < P.n → u < P.K → row E G (t + i * P.K + u) =
      if u = 0 then row E G1 i else row E Gp (t + i * P.K + u) := by
    intro i u hi hu
    have hm : (t + i * P.K + u - t) % P.K = u := by
      rw [show t + i * P.K + u - t = u + i * P.K by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hu]
    have hd : (t + i * P.K + u - t) / P.K = i := by
      rw [show t + i * P.K + u - t = u + i * P.K by omega, Nat.add_mul_div_right _ _ hK,
        Nat.div_eq_of_lt hu, Nat.zero_add]
    rw [hT, if_neg (by omega)]
    by_cases hu0 : u = 0
    · rw [if_pos ⟨by omega, by rw [hm]; exact hu0, by rw [hd]; exact hi⟩, if_pos hu0, hd, hg1 i hi]
    · rw [if_neg (by rw [hm]; intro h; exact hu0 h.2.1), if_neg hu0]
  -- the copy of `firstA`
  have hb2K : 512 < P.f → P.b2s + P.K ≤ P.b2e := fun h => by
    have := (hb2n (hbig (by omega))).2; omega
  have h'o : ∀ x, ¬(P.a ≤ x ∧ x < t) → ¬(P.b2s ≤ x ∧ x < P.b2e) → row E G' x = row E G x := by
    intro x h1 h2
    rcases hC with ⟨-, rfl, -⟩ | ⟨hf5, rfl⟩
    · rfl
    · exact row_bswap_out (by omega) (by have := hb2K hf5; omega)
  have hbufG : rowsAt E G P.b2s (P.b2e - P.b2s) = rowsAt E Gp P.b2s (P.b2e - P.b2s) :=
    rowsAt_of_row fun x hx hx' => hTo x (by have := (hb2n (by omega)).1; omega) (by omega)
  have hAG : rowsAt E G P.a P.f = rowsAt E Gp P.a P.f :=
    rowsAt_of_row fun x hx hx' => hTo x (by omega) (by omega)
  unfold RollInv RollOk
  have hla : P.la 0 P.mA 0 = P.a := by simp [RPar.la, RPar.Ac]
  have hll : P.ll 0 = P.f := by simp [RPar.ll]
  have hbs : P.bs 0 P.mA 0 = t := by simp only [RPar.bs]; rw [hla, hll, ht]; rfl
  rw [hla, hll, hbs]
  have hAc0 : P.Ac 0 = 0 := by simp [RPar.Ac]
  refine ⟨⟨hK, by omega, Nat.le_refl _, by omega, by omega, by omega, by rw [Nat.sub_zero]; omega⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => by omega⟩
  · simp only [Nat.sub_self, hAc0, List.drop_zero, Nat.sub_zero]
    exact inv_init hAs hBs
  · unfold LastIs
    rw [hAc0, Nat.add_zero]
    rcases hC with ⟨hf5, rfl, hch⟩ | ⟨hf5, rfl⟩
    · exact ⟨fun _ => ⟨hch, by rw [hAG], by rw [hbufG]; exact hb2p⟩, fun h => absurd h (by omega)⟩
    · have hb := hb2K hf5
      refine ⟨fun h => absurd h (by omega), fun _ => ⟨?_, by omega, ?_⟩⟩
      · rw [← hAG]
        exact rowsAt_shift fun u hu => by
          rw [row_bswap_snd (by omega) ⟨by omega, by omega⟩]; congr 1; omega
      · have e1 : rowsAt E (bswapG G P.a P.b2s P.f) P.a P.f = rowsAt E G P.b2s P.f :=
          rowsAt_shift fun u hu => by rw [row_bswap_fst ⟨by omega, by omega⟩]; congr 1; omega
        have e2 : rowsAt E (bswapG G P.a P.b2s P.f) (P.b2s + P.f) (P.b2e - P.b2s - P.f) =
            rowsAt E G (P.b2s + P.f) (P.b2e - P.b2s - P.f) :=
          rowsAt_of_row fun x hx hx' => row_bswap_out (by omega) (by omega)
        rw [e1, e2, ← rowsAt_add, show P.f + (P.b2e - P.b2s - P.f) = P.b2e - P.b2s by omega, hbufG]
        exact hb2p
  · rfl
  · intro _ y hy; simp [rowsAt] at hy
  · refine ⟨fun i => i, fun i hi => ⟨by omega, by omega⟩, fun i i' _ _ h => h, fun i hi => ?_⟩
    have hle : i * P.K + P.K ≤ P.n * P.K := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    refine ⟨?_, ?_⟩
    · rw [h'o _ (by omega) (by omega), show t + i * P.K = t + i * P.K + 0 from rfl,
        hTs i 0 hi hK, if_pos rfl]
    · exact rowsAt_shift fun u hu => by
        rw [h'o _ (by omega) (by omega), show t + i * P.K + 1 + u = t + i * P.K + (1 + u) by omega,
          hTs i (1 + u) hi (by omega), if_neg (by omega)]
        congr 1; simp only [RPar.blk]; omega
  · intro k hk
    rw [h'o k (by omega) (by intro h; have := (hb2n (by omega)).1; omega), hT, if_pos hk,
      if_pos (Nat.zero_le _)]
    congr 1; simp only [RPar.blk]; omega
  · intro x hx hx'
    rw [h'o x (by omega) (by omega), hTo x (by omega) (by omega)]
  · intro x hx
    rw [h'o x (by omega) (by omega)]
    exact hTo x (by omega) (by omega)

end

end ZesuExec.Fn.SortBlock
