import ZesuExec.Fn.SortBlock.C9057.IpW4Forms
import ZesuExec.Fn.SortBlock.C9057.IpS1Cuts
import ZesuExec.Fn.SortBlock.C10553.IpMergeLib

/-!
# `sort.block.block__anon_9057`: the final merge done (S33 wave 2, W4)

The port of `C10553/IpMergeLib.lean`'s `pair_done_perm`, `fin_pair`, `fin_pair_merged` to this
copy (`S4Ctx`, `s4P`, `IpOk9`, `IpIt9`):

* `pair_done_perm9`: pair `j` replaced by a sorted permutation of itself, `buffer2` by a
  permutation of itself, the rest kept: `IpIt9 (j + 1)` (`s1_pair_done` with `buffer2` permuted);
* `fin_pair9`: the final merge's end (`[la, e)` a merge of `lastA` and the rest of `B`): pair `j`
  finished;
* `fin_pair_merged9`: the same from `MergedP` up to `B.end`.
-/

namespace ZesuExec.Fn.SortBlock.C9057.W4
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (Sorted MergeOf)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe)
open ZesuExec.Fn.SortBlock.C9057.S4

/-- Pair `j` done, `buffer2` (`[iB, iF)`) permuted, the rest outside `[ia, pe)` kept. -/
theorem pair_done_perm9 {m mh : Machine} {g D s j : Nat} {G1 Gp G' : Nat → Nat → Byte}
    (hpre : Pre cfg m) (hlv : LvOk m g D) (hip : IpOk9 m g D s j)
    (hG1 : MInv cfg (G0 cfg m) (len m / D) (len m % D) D g G1)
    (hp : IpPair cfg (G0 cfg m) (len m / D) (len m % D) D g (iF m D g s) (iB m D g s) j G1 Gp)
    (hout : ∀ e o, (e < iB m D g s ∨ (iF m D g s ≤ e ∧ e < ia m D g s j) ∨ pe m D g j ≤ e) →
      G' e o = Gp e o)
    (hbuf : (rowsAt cfg.E G' (iB m D g s) (iF m D g s - iB m D g s)).Perm
      (rowsAt cfg.E Gp (iB m D g s) (iF m D g s - iB m D g s)))
    (hpair : SortedPerm cfg.key (rowsAt cfg.E Gp (ia m D g s j) (pe m D g j - ia m D g s j))
      (rowsAt cfg.E G' (ia m D g s j) (pe m D g j - ia m D g s j)))
    (hs : SliceIs cfg.E (len m) (ptr m) mh G') : IpIt9 m mh g D s (j + 1) := by
  have hR := C10553.lv_sR hlv
  obtain ⟨-, -, -, hj2⟩ := C10553.pair_bounds hlv hip.2.2
  obtain ⟨h21, hB2, h2B, hFdef, hBF, hFL, hLn, -, hss⟩ := i2_sizes hpre hlv hip.1 hip.2.1
  obtain ⟨h1, -, h3, h4, hl28, hpa, -⟩ := ip9_bounds hpre hlv hip
  have hl1 : lv (len m / D) (len m % D) D g 1 = lS m D g := C10553.lv_one
  have h12 : lv (len m / D) (len m % D) D g 1 ≤ lv (len m / D) (len m % D) D g (2 * 1) := lv_mono hR (by omega)
  have epe : pe m D g j = lv (len m / D) (len m % D) D g (2 * j + 2) := rfl
  have hFa : iF m D g s ≤ ia m D g s j := by
    by_cases h0 : j = 0
    · subst h0; exact Nat.le_of_eq (if_pos rfl).symm
    · have := lv_mono (S := len m / D) (R := len m % D) (D := D) (g := g) hR (show 2 * 1 ≤ 2 * j by omega)
      rw [show ia m D g s j = pa m D g j from if_neg h0]
      show iF m D g s ≤ lv (len m / D) (len m % D) D g (2 * j)
      omega
  exact ⟨G1, G', hG1, ippair_step (a := ia m D g s j) hR hp hj2 hBF (by rw [lv_two]; omega) rfl hFa
    (by rw [← epe]; omega) (fun e o he => hout e o (by rw [← epe] at he; omega)) hbuf hpair, hs⟩

/-- The final merge's end: `[la, e)` a merge of `lastA` and the rest of `B`, `[a, la)` and the
rows off the pair and `buffer2` kept, `buffer2` a permutation of its contents at the level's
start: the pair is done. -/
theorem fin_pair9 {m mh : Machine} {g D s j : Nat} {G1 Gp Chr Gr G : Nat → Nat → Byte}
    {lr lbl bAe ix : Nat}
    (hpre : Pre cfg m) (hlv : LvOk m g D) (hip : IpOk9 m g D s j) (hc : S4Ctx m g D s j G1 Gp)
    (hI : RollInv cfg.E cfg.key Gp G1 (s4P m g D s j) Chr Gr lr lbl bAe ix)
    (hn : ix = (s4P m g D s j).n)
    (hM : MergeOf cfg.key
      (rowsAt cfg.E Gp ((s4P m g D s j).a + (s4P m g D s j).Ac ix) ((s4P m g D s j).ll ix))
      (rowsAt cfg.E Gr ((s4P m g D s j).la lr bAe ix + (s4P m g D s j).ll ix)
        ((s4P m g D s j).e - ((s4P m g D s j).la lr bAe ix + (s4P m g D s j).ll ix)))
      (rowsAt cfg.E G ((s4P m g D s j).la lr bAe ix)
        ((s4P m g D s j).e - (s4P m g D s j).la lr bAe ix)))
    (hO : ∀ z, (z < (s4P m g D s j).la lr bAe ix ∨ (s4P m g D s j).e ≤ z) ∧
      ¬((s4P m g D s j).b2s ≤ z ∧ z < (s4P m g D s j).b2e) → row cfg.E G z = row cfg.E Gr z)
    (hB2 : (rowsAt cfg.E G (s4P m g D s j).b2s ((s4P m g D s j).b2e - (s4P m g D s j).b2s)).Perm
      (rowsAt cfg.E G1 (s4P m g D s j).b2s ((s4P m g D s j).b2e - (s4P m g D s j).b2s)))
    (hs : SliceIs cfg.E (len m) (ptr m) mh G) : IpIt9 m mh g D s (j + 1) := by
  have hc' := hc
  obtain ⟨hG1, hp, hok⟩ := hc'
  have hRB := C10553.roll_bounds hI hok
  obtain ⟨-, -, -, -, -, hK, haA, hAe, hna, hb12, hb2a, hb2n, htag, hbp, -⟩ := hok
  have hI' := hI
  obtain ⟨-, -, -, -, -, -, htg, -, hrest, -⟩ := hI'
  have hfin := roll_fin hI hn hM (rowsAt_of_row fun z h1 h2 => hO z ⟨.inl (by omega), by omega⟩)
  obtain ⟨h21, hB2', h2B, hFdef, hBF, hFL, hLn, -, hss⟩ := i2_sizes hpre hlv hip.1 hip.2.1
  have hFa : iF m D g s ≤ ia m D g s j := by
    have hR := C10553.lv_sR hlv
    have hl1 : lv (len m / D) (len m % D) D g 1 = lS m D g := C10553.lv_one
    have h12 : lv (len m / D) (len m % D) D g 1 ≤ lv (len m / D) (len m % D) D g (2 * 1) :=
      lv_mono hR (by omega)
    by_cases h0 : j = 0
    · subst h0; exact Nat.le_of_eq (if_pos rfl).symm
    · have := lv_mono (S := len m / D) (R := len m % D) (D := D) (g := g) hR (show 2 * 1 ≤ 2 * j by omega)
      rw [show ia m D g s j = pa m D g j from if_neg h0]
      show iF m D g s ≤ lv (len m / D) (len m % D) D g (2 * j)
      omega
  have ha : (s4P m g D s j).a = ia m D g s j := rfl
  have he : (s4P m g D s j).e = pe m D g j := rfl
  have hb2 : (s4P m g D s j).b2s = b2s m g D s := rfl
  have hb2' : (s4P m g D s j).b2e = b2e m g D s := rfl
  let G' : Nat → Nat → Byte := fun e o => if o < cfg.E then G e o else Gp e o
  have hrow : ∀ z, row cfg.E G' z = row cfg.E G z := fun z => by
    unfold row; exact List.map_congr_left fun o ho => by simp [G', List.mem_range.mp ho]
  have hrowsA : ∀ a n, rowsAt cfg.E G' a n = rowsAt cfg.E G a n := fun a n =>
    rowsAt_of_row fun z _ _ => hrow z
  have hiB : ∀ z, (z < iB m D g s ∨ (iF m D g s ≤ z ∧ z < ia m D g s j) ∨ pe m D g j ≤ z) →
      ¬((s4P m g D s j).b2s ≤ z ∧ z < (s4P m g D s j).b2e) := by
    intro z hz hb
    rw [hb2, hb2'] at hb
    simp only [b2s, b2e] at hb
    split at hb <;> omega
  have hkeep : ∀ z, (z < (s4P m g D s j).a ∨ (s4P m g D s j).e ≤ z) →
      ¬((s4P m g D s j).b2s ≤ z ∧ z < (s4P m g D s j).b2e) → row cfg.E G z = row cfg.E Gp z := by
    intro z hz hnb
    rw [hO z ⟨by omega, hnb⟩]
    rcases Nat.lt_or_ge z (s4P m g D s j).n with h1 | h1
    · rw [htg z h1, if_neg (by omega), htag z h1]
    · exact hrest z (by omega)
  refine pair_done_perm9 hpre hlv hip hG1 hp (G' := G') (fun e o he' => ?_) ?_ ⟨?_, ?_⟩
    (fun e he' o ho => ?_)
  · by_cases ho : o < cfg.E
    · simp only [G', if_pos ho]
      exact C10553.byte_of_row (hkeep e (by omega) (hiB e he')) ho
    · simp only [G', if_neg ho]
  · rw [hrowsA]
    by_cases hs5 : s ≤ 512
    · rw [rowsAt_of_row (G := G) (G' := Gp) fun z h1 h2 => hkeep z (.inl (by omega))
        (by rw [hb2, hb2']; simp [b2s, b2e, hs5])]
    · have e1 : (s4P m g D s j).b2s = iB m D g s := by rw [hb2]; simp only [b2s, if_neg hs5]
      have e2 : (s4P m g D s j).b2e = iF m D g s := by rw [hb2']; simp only [b2e, if_neg hs5]
      rw [e1, e2] at hB2 hbp
      exact hB2.trans hbp.symm
  · rw [hrowsA, ← ha, ← he]
    refine hfin.1.trans ?_
    rw [show (s4P m g D s j).e - (s4P m g D s j).a =
      ((s4P m g D s j).mA - (s4P m g D s j).a) + ((s4P m g D s j).e - (s4P m g D s j).mA) by omega,
      rowsAt_add, show (s4P m g D s j).a + ((s4P m g D s j).mA - (s4P m g D s j).a) =
        (s4P m g D s j).mA by omega]
  · rw [hrowsA, ← ha, ← he]; exact hfin.2
  · simp only [G', if_pos ho]; exact hs e he' o ho

/-- The final merge done (`MergedP` up to `B.end`): pair `j` finished. -/
theorem fin_pair_merged9 {m mh : Machine} {g D s j : Nat} {G1 Gp Chr Gr G : Nat → Nat → Byte}
    {lr lbl bAe ix : Nat}
    (hpre : Pre cfg m) (hlv : LvOk m g D) (hip : IpOk9 m g D s j) (hc : S4Ctx m g D s j G1 Gp)
    (hI : RollInv cfg.E cfg.key Gp G1 (s4P m g D s j) Chr Gr lr lbl bAe ix)
    (hn : ix = (s4P m g D s j).n)
    (hM : MergedP cfg.E cfg.key (s4P m g D s j) Gr G ((s4P m g D s j).la lr bAe ix)
      ((s4P m g D s j).ll ix)
      (rowsAt cfg.E Gp ((s4P m g D s j).a + (s4P m g D s j).Ac ix) ((s4P m g D s j).ll ix))
      (rowsAt cfg.E Gr ((s4P m g D s j).la lr bAe ix + (s4P m g D s j).ll ix)
        ((s4P m g D s j).e - ((s4P m g D s j).la lr bAe ix + (s4P m g D s j).ll ix)))
      (s4P m g D s j).e)
    (hs : SliceIs cfg.E (len m) (ptr m) mh G) : IpIt9 m mh g D s (j + 1) := by
  refine fin_pair9 hpre hlv hip hc hI hn hM.1 hM.2.1 ?_ hs
  have hL := hI.2.2.1
  by_cases h5 : (s4P m g D s j).ll ix ≤ 512
  · rw [rowsAt_of_row fun z h1 h2 => hM.2.2.1 h5 z h1 (by omega)]
    exact (hL.1 h5).2.2
  · obtain ⟨-, hle, hp⟩ := hL.2 (by omega)
    obtain ⟨hp4, hr4⟩ := hM.2.2.2 (by omega)
    have hsplit : rowsAt cfg.E G (s4P m g D s j).b2s ((s4P m g D s j).b2e - (s4P m g D s j).b2s) =
        rowsAt cfg.E G (s4P m g D s j).b2s ((s4P m g D s j).ll ix) ++
          rowsAt cfg.E G ((s4P m g D s j).b2s + (s4P m g D s j).ll ix)
            ((s4P m g D s j).b2e - (s4P m g D s j).b2s - (s4P m g D s j).ll ix) := by
      rw [← rowsAt_add, show (s4P m g D s j).ll ix + ((s4P m g D s j).b2e - (s4P m g D s j).b2s -
        (s4P m g D s j).ll ix) = (s4P m g D s j).b2e - (s4P m g D s j).b2s by omega]
    rw [hsplit]
    refine List.Perm.trans (List.Perm.append hp4 (List.Perm.of_eq ?_)) hp
    exact rowsAt_of_row fun z h1 h2 => hr4 z h1 (by omega)

end ZesuExec.Fn.SortBlock.C9057.W4
