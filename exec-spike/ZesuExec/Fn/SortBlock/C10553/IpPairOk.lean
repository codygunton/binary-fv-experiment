import ZesuExec.Fn.SortBlock.C10553.IpLeafLib

/-!
# `sort.block.block__anon_10553`: the pair's start facts at the pair loop's head (S28, P3)

`pairOk_head`: at the pair loop's head (`MInv g G1`, `IpPair j G1 Gc`), pair `j` (`rp`) satisfies
`PairOk`: `A`, `B` sorted (from `IpPair`), the tags (range 0 of `G1`) sorted, the keys distinct
(sub-ranges of a permutation of the entry's), the sizes `n ≤ bs ≤ find ≤ A.start` (from
`block_size · buffer_size > decimal_step`), `buffer1` and `buffer2` from `IpPair`.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (Sorted)

/-! ## Rows -/

/-- A sub-range of a range is a sublist. -/
private theorem rowsAt_sublist {E : Nat} (G : Nat → Nat → Byte) {a N b l : Nat} (h1 : a ≤ b)
    (h2 : b + l ≤ a + N) : (rowsAt E G b l).Sublist (rowsAt E G a N) := by
  rw [show N = (b - a) + (l + (a + N - b - l)) by omega, rowsAt_add, rowsAt_add,
    show a + (b - a) = b by omega]
  exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

private theorem sorted_sub' {E : Nat} {key : List Byte → List Byte} {G : Nat → Nat → Byte}
    {a N b l : Nat} (hs : Sorted key (rowsAt E G a N)) (h1 : a ≤ b) (h2 : b + l ≤ a + N) :
    Sorted key (rowsAt E G b l) :=
  List.Pairwise.sublist (rowsAt_sublist G h1 h2) hs

private theorem nodup_sub {E : Nat} {key : List Byte → List Byte} {G : Nat → Nat → Byte}
    {N b l : Nat} (hs : ((rowsAt E G 0 N).map key).Nodup) (h2 : b + l ≤ N) :
    ((rowsAt E G b l).map key).Nodup :=
  List.Nodup.sublist ((rowsAt_sublist G (Nat.zero_le b) (by omega)).map key) hs

/-- With distinct keys, a permutation of the entry's `[0, len)` has distinct keys. -/
private theorem nodup_perm_G0 {m : Machine} {D : Nat} {G : Nat → Nat → Byte} (hp : Pre cfg m)
    (h : (rowsAt cfg.E G 0 (D * sS m D + sR m D)).Perm (rowsAt cfg.E (G0 cfg m) 0 (D * sS m D + sR m D))) :
    ((rowsAt cfg.E G 0 (len m)).map cfg.key).Nodup := by
  have hd : KeysDistinct cfg m := hp.2.2.2.2.2.2.2.2.1 rfl
  have hlen : D * sS m D + sR m D = len m := Nat.div_add_mod _ _
  rw [hlen] at h
  refine nodup_keys_perm h ?_
  have : elems cfg m (ptr m) (len m) = rowsAt cfg.E (G0 cfg m) 0 (len m) := by
    simp [elems, rowsAt, elem, row, G0, Fn.Rotate.bytesOf]
  rw [← this]; exact hd

/-! ## Sizes -/

/-- `buffer_size · block_size > L`, `block_size ≤ s`, `block_size ≤ buffer_size`. -/
private theorem ipBlk_facts {L s : Nat} (hs : IsSqrt L s) (hL : 512 ≤ L) :
    L + 1 ≤ ipBlk L s * ipBuf L s ∧ ipBlk L s ≤ s ∧ ipBlk L s ≤ ipBuf L s := by
  have h22 := sqrt_ge hs hL
  have hB : 0 < ipBuf L s := Nat.succ_pos _
  have hsB : s * s ≤ L := hs.1
  have hss : s ≤ L / s := (Nat.le_div_iff_mul_le (by omega)).2 hsB
  refine ⟨?_, ?_, ?_⟩
  · have h1 := Nat.div_add_mod L (ipBuf L s)
    have h2 := Nat.mod_lt L hB
    unfold ipBlk
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
  · have h1 := Nat.div_add_mod L s
    have h2 := Nat.mod_lt L (show 0 < s by omega)
    have : L / ipBuf L s < s := by
      rw [Nat.div_lt_iff_lt_mul hB]; unfold ipBuf
      rw [Nat.mul_add, Nat.mul_one]; omega
    unfold ipBlk; omega
  · have : L / ipBuf L s ≤ L / s := Nat.div_le_div_left (by unfold ipBuf; omega) (by omega)
    unfold ipBlk ipBuf at *; omega

/-! ## The pair's start -/

section
variable {m : Machine} {g D s j : Nat} {G1 Gc : Nat → Nat → Byte}

theorem pairOk_head (hpre : Pre cfg m) (hlv : LvOk m g D) (hip : IpOk m g D s j)
    (hG1 : MInv cfg (G0 cfg m) (sS m D) (sR m D) D g G1)
    (hp : IpPair cfg (G0 cfg m) (sS m D) (sR m D) D g (iF m D g s) (iB m D g s) j G1 Gc) :
    PairOk cfg.E cfg.key Gc G1 (rp m D g s j) := by
  obtain ⟨hL, hsq, hj⟩ := hip
  obtain ⟨hpG, hb1, hb2, -, -, hsrt⟩ := hp
  have hD0 := hlv.1
  have hR : sR m D < D := Nat.mod_lt _ hD0
  obtain ⟨hab, hbe, hel, hle⟩ := pair_bounds hlv hj
  obtain ⟨e1, -⟩ := pair_succ (m := m) (g := g) (j := j) hD0
  have hK : lS m D g + 1 ≤ iK m D g s * iB m D g s ∧ iK m D g s ≤ s ∧ iK m D g s ≤ iB m D g s :=
    ipBlk_facts hsq hL
  have eF : iF m D g s = if s ≤ 512 then iB m D g s else 2 * iB m D g s := rfl
  have es : b2s m D g s = if s ≤ 512 then 0 else iB m D g s := rfl
  have ee : b2e m D g s = if s ≤ 512 then 0 else iF m D g s := rfl
  have hBF : iB m D g s ≤ iF m D g s := ipBuf_le_find
  have hFl : iF m D g s ≤ lS m D g := ipFind_le hsq hL
  have hlS := lS_bounds hlv
  have h1 : lv (sS m D) (sR m D) D g 1 = lS m D g := lv_one
  have h0 : lv (sS m D) (sR m D) D g 0 = 0 := lv_zero'
  -- range 0 of `G1` and of `Gc` sorted
  have hs1 : Sorted cfg.key (rowsAt cfg.E G1 0 (lS m D g)) := by
    have := hG1.2 0 (by have := hlv.2.2.2.2.2.1; omega)
    simpa [lvRows, h0, h1] using this
  -- `A`: start, sortedness, length
  have hA : iF m D g s ≤ ia m D g s j ∧ ia m D g s j ≤ pb m D g j ∧
      pb m D g j - ia m D g s j ≤ lS m D g + 1 ∧
      Sorted cfg.key (rowsAt cfg.E Gc (ia m D g s j) (pb m D g j - ia m D g s j)) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have hpb : pb m D g 0 = lS m D g := h1
      have hia : ia m D g s 0 = iF m D g s := rfl
      have hs0 := hsrt 0 (Nat.le_refl _) (by have := hlv.2.2.2.2.2.1; omega)
      simp only [lvRows, h0, h1, Nat.sub_zero] at hs0
      rw [hia, hpb]
      exact ⟨Nat.le_refl _, hFl, by omega, sorted_sub' hs0 (Nat.zero_le _) (by omega)⟩
    · have hpa : lS m D g ≤ pa m D g j := by
        rw [← h1]; exact lv_mono hR (by omega)
      have hs0 := hsrt (2 * j) (Nat.le_refl _) (by rw [Nat.add_mul]; rw [Nat.add_mul] at hle; omega)
      simp only [ia, if_neg (show j ≠ 0 by omega)]
      refine ⟨by omega, by omega, by split at e1 <;> omega, hs0⟩
  obtain ⟨hFa, hamA, hAl, hsA⟩ := hA
  -- `n ≤ buffer_size`
  have hn : (pb m D g j - ia m D g s j) / iK m D g s ≤ iB m D g s :=
    Nat.div_le_of_le_mul (Nat.le_trans hAl hK.1)
  have hnd := nodup_perm_G0 hpre hpG
  have hnd1 := nodup_perm_G0 hpre hG1.1
  have hlSl := lS_le_len hlv
  unfold PairOk
  refine ⟨hsA, ?_, ?_, ?_, ?_, Nat.succ_pos _, hamA, (by show pb m D g j < pe m D g j; omega),
    (by show (pb m D g j - ia m D g s j) / iK m D g s ≤ ia m D g s j; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `B`
    have hs := hsrt (2 * j + 1) (by omega) (by rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega]; exact hle)
    exact hs
  · show Sorted cfg.key (rowsAt cfg.E G1 0 ((pb m D g j - ia m D g s j) / iK m D g s))
    exact sorted_sub' hs1 (Nat.le_refl _) (by omega)
  · show ((rowsAt cfg.E Gc (ia m D g s j) (pb m D g j - ia m D g s j) ++
      rowsAt cfg.E Gc (pb m D g j) (pe m D g j - pb m D g j)).map cfg.key).Nodup
    rw [rowsAt_cat Gc (show ia m D g s j + (pb m D g j - ia m D g s j) = pb m D g j by omega)
      (show (pb m D g j - ia m D g s j) + (pe m D g j - pb m D g j) = pe m D g j - ia m D g s j by omega)]
    exact nodup_sub hnd (by omega)
  · show ((rowsAt cfg.E G1 0 ((pb m D g j - ia m D g s j) / iK m D g s)).map cfg.key).Nodup
    exact nodup_sub hnd1 (by omega)
  · show b2s m D g s ≤ b2e m D g s
    rw [es, ee]; split <;> omega
  · show b2e m D g s ≤ ia m D g s j
    rw [ee]; split <;> omega
  · show b2s m D g s < b2e m D g s → (pb m D g j - ia m D g s j) / iK m D g s ≤ b2s m D g s ∧
      iK m D g s ≤ b2e m D g s - b2s m D g s
    rw [es, ee, eF]; split
    · omega
    · intro _; exact ⟨hn, by omega⟩
  · intro k hk
    have hk' : k < iB m D g s := Nat.lt_of_lt_of_le hk hn
    have := List.getElem_of_eq hb1 (show k < (rowsAt cfg.E Gc 0 (iB m D g s)).length by
      rw [length_rowsAt]; exact hk')
    rw [getElem_rowsAt, getElem_rowsAt, Nat.zero_add] at this
    exact this
  · show (rowsAt cfg.E Gc (b2s m D g s) (b2e m D g s - b2s m D g s)).Perm
      (rowsAt cfg.E G1 (b2s m D g s) (b2e m D g s - b2s m D g s))
    rw [es, ee]; split
    · simp [rowsAt]
    · exact hb2
  · show 512 < iK m D g s → b2s m D g s < b2e m D g s
    intro hK5; rw [es, ee, eF]; split
    · omega
    · have := two_le_ipBuf hsq hL
      show iB m D g s < 2 * iB m D g s; omega

end

end ZesuExec.Fn.SortBlock.C10553
