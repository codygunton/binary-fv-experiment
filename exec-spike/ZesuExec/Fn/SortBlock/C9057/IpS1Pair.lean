import ZesuExec.Fn.SortBlock.C9057.IpS1Leaves4

/-!
# `sort.block.block__anon_9057`: the pair's start facts (S33 segment 1)

`s1_pairOk`: pair `j` of the in-place level (`MInv g G1`, `IpPair j G1 Gc`) satisfies `PairOk`, as
`C10553/IpPairOk.lean`'s `pairOk_head` (restated for this copy's `cfg`, `b2s`/`b2e` and
`block_size = ipBlk`): `A`, `B` sorted, the tags sorted, the keys distinct, the sizes, the buffers.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (Sorted)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe)

private theorem s1_nodup_sub {E : Nat} {key : List Byte → List Byte} {G : Nat → Nat → Byte}
    {N b l : Nat} (hs : ((rowsAt E G 0 N).map key).Nodup) (h2 : b + l ≤ N) :
    ((rowsAt E G b l).map key).Nodup :=
  List.Nodup.sublist ((s1_rowsAt_sublist G (Nat.zero_le b) (by omega)).map key) hs

/-- With distinct keys, a permutation of the entry's `[0, len)` has distinct keys. -/
private theorem s1_nodup_perm_G0 {m : Machine} {D : Nat} {G : Nat → Nat → Byte} (hp : Pre cfg m)
    (h : (rowsAt cfg.E G 0 (D * (len m / D) + len m % D)).Perm
      (rowsAt cfg.E (G0 cfg m) 0 (D * (len m / D) + len m % D))) :
    ((rowsAt cfg.E G 0 (len m)).map cfg.key).Nodup := by
  have hd : KeysDistinct cfg m := hp.2.2.2.2.2.2.2.2.1 rfl
  have hlen : D * (len m / D) + len m % D = len m := Nat.div_add_mod _ _
  rw [hlen] at h
  refine nodup_keys_perm h ?_
  have : elems cfg m (ptr m) (len m) = rowsAt cfg.E (G0 cfg m) 0 (len m) := by
    simp [elems, rowsAt, elem, row, G0, Fn.Rotate.bytesOf]
  rw [← this]; exact hd

/-- `buffer_size · block_size > L`, `block_size ≤ s`, `block_size ≤ buffer_size`. -/
private theorem s1_ipBlk_facts {L s : Nat} (hs : IsSqrt L s) (hL : 512 ≤ L) :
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

/-- Pair `j` as an `RPar`. -/
abbrev s1P (m : Machine) (g D s j : Nat) : RPar :=
  ⟨ia m D g s j, pb m D g j, pe m D g j, ipBlk (lS m D g) s, b2s m g D s, b2e m g D s⟩

section
variable {m : Machine} {g D s j : Nat} {G1 Gc : Nat → Nat → Byte}

theorem s1_pairOk (hpre : Pre cfg m) (hlv : LvOk m g D) (hip : IpOk9 m g D s j)
    (hG1 : MInv cfg (G0 cfg m) (len m / D) (len m % D) D g G1)
    (hp : IpPair cfg (G0 cfg m) (len m / D) (len m % D) D g (iF m D g s) (iB m D g s) j G1 Gc) :
    PairOk cfg.E cfg.key Gc G1 (s1P m g D s j) := by
  obtain ⟨hA, hB⟩ := s1_sorted_AB hpre hlv hip hp
  obtain ⟨hL, hsq, hj⟩ := hip
  obtain ⟨hpG, hb1, hb2, -, -, hsrt⟩ := hp
  have hD0 := hlv.1
  have hR : len m % D < D := Nat.mod_lt _ hD0
  obtain ⟨hab, hbe, hel, hle⟩ := C10553.pair_bounds hlv hj
  obtain ⟨e1, -⟩ := C10553.pair_succ (m := m) (g := g) (j := j) hD0
  have hK : lS m D g + 1 ≤ ipBlk (lS m D g) s * iB m D g s ∧ ipBlk (lS m D g) s ≤ s ∧
      ipBlk (lS m D g) s ≤ iB m D g s := s1_ipBlk_facts hsq hL
  have eF : iF m D g s = if s ≤ 512 then iB m D g s else 2 * iB m D g s := rfl
  have es : b2s m g D s = if s ≤ 512 then 0 else iB m D g s := rfl
  have ee : b2e m g D s = if s ≤ 512 then 0 else iF m D g s := rfl
  have hBF : iB m D g s ≤ iF m D g s := ipBuf_le_find
  have hFl : iF m D g s ≤ lS m D g := ipFind_le hsq hL
  have hlS := C10553.lS_bounds hlv
  have h1 : lv (len m / D) (len m % D) D g 1 = lS m D g := C10553.lv_one
  have h0 : lv (len m / D) (len m % D) D g 0 = 0 := C10553.lv_zero'
  have hs1 : Sorted cfg.key (rowsAt cfg.E G1 0 (lS m D g)) := by
    have := hG1.2 0 (by have := hlv.2.2.2.2.2.1; omega)
    simpa [lvRows, h0, h1] using this
  have hA' : iF m D g s ≤ ia m D g s j ∧ ia m D g s j ≤ pb m D g j ∧
      pb m D g j - ia m D g s j ≤ lS m D g + 1 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have hpb : pb m D g 0 = lS m D g := h1
      rw [show ia m D g s 0 = iF m D g s from if_pos rfl, hpb]
      exact ⟨Nat.le_refl _, hFl, by omega⟩
    · have hpa : lS m D g ≤ pa m D g j := by
        rw [← h1]; exact lv_mono hR (by omega)
      rw [show ia m D g s j = pa m D g j from if_neg (show j ≠ 0 by omega)]
      refine ⟨by omega, by omega, by split at e1 <;> omega⟩
  obtain ⟨hFa, hamA, hAl⟩ := hA'
  have hn : (pb m D g j - ia m D g s j) / ipBlk (lS m D g) s ≤ iB m D g s :=
    Nat.div_le_of_le_mul (Nat.le_trans hAl hK.1)
  have hnd := s1_nodup_perm_G0 hpre hpG
  have hnd1 := s1_nodup_perm_G0 hpre hG1.1
  have hlSl := C10553.lS_le_len hlv
  unfold PairOk
  refine ⟨hA, hB, ?_, ?_, ?_, Nat.succ_pos _, hamA, (by show pb m D g j < pe m D g j; omega),
    (by show (pb m D g j - ia m D g s j) / ipBlk (lS m D g) s ≤ ia m D g s j; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Sorted cfg.key (rowsAt cfg.E G1 0 ((pb m D g j - ia m D g s j) / ipBlk (lS m D g) s))
    exact s1_sorted_sub hs1 (Nat.le_refl _) (by omega)
  · show ((rowsAt cfg.E Gc (ia m D g s j) (pb m D g j - ia m D g s j) ++
      rowsAt cfg.E Gc (pb m D g j) (pe m D g j - pb m D g j)).map cfg.key).Nodup
    rw [rowsAt_cat Gc (show ia m D g s j + (pb m D g j - ia m D g s j) = pb m D g j by omega)
      (show (pb m D g j - ia m D g s j) + (pe m D g j - pb m D g j) = pe m D g j - ia m D g s j by omega)]
    exact s1_nodup_sub hnd (by omega)
  · show ((rowsAt cfg.E G1 0 ((pb m D g j - ia m D g s j) / ipBlk (lS m D g) s)).map cfg.key).Nodup
    exact s1_nodup_sub hnd1 (by omega)
  · show b2s m g D s ≤ b2e m g D s
    rw [es, ee]; split <;> omega
  · show b2e m g D s ≤ ia m D g s j
    rw [ee]; split <;> omega
  · show b2s m g D s < b2e m g D s → (pb m D g j - ia m D g s j) / ipBlk (lS m D g) s ≤ b2s m g D s ∧
      ipBlk (lS m D g) s ≤ b2e m g D s - b2s m g D s
    rw [es, ee, eF]; split
    · omega
    · intro _; exact ⟨hn, by omega⟩
  · intro k hk
    have hk' : k < iB m D g s := Nat.lt_of_lt_of_le hk hn
    have := List.getElem_of_eq hb1 (show k < (rowsAt cfg.E Gc 0 (iB m D g s)).length by
      rw [length_rowsAt]; exact hk')
    rw [getElem_rowsAt, getElem_rowsAt, Nat.zero_add] at this
    exact this
  · show (rowsAt cfg.E Gc (b2s m g D s) (b2e m g D s - b2s m g D s)).Perm
      (rowsAt cfg.E G1 (b2s m g D s) (b2e m g D s - b2s m g D s))
    rw [es, ee]; split
    · simp [rowsAt]
    · exact hb2
  · show 512 < ipBlk (lS m D g) s → b2s m g D s < b2e m g D s
    intro hK5; rw [es, ee, eF]; split
    · omega
    · have := two_le_ipBuf hsq hL
      show iB m D g s < 2 * iB m D g s; omega

end

end ZesuExec.Fn.SortBlock.C9057
