import ZesuExec.Fn.SortBlock.C10553.IpLeafLib

/-!
# `sort.block.block__anon_10553`: the pair loop's merges, start and end (S28 sitting 12)

The merges of the in-place pair loop (`mergeExternal` with the cache, `mergeInternal` with
`buffer2`), inside a drop (`XDrop`, items `G3 = xG3 Gr`) and as the final merge (`XFin`, items
`Gr`):

* `mergeAt_start`, `mergeX_start`, `mergeI_start`: nothing merged yet (`ai = bi = 0`);
  `drop_start`, `fin_start`: their facts from the rolling state;
* `MergedP`: a merge done (the shape of `Ip3Items.Merged`, `merged_iff`), from the end states:
  `mergedP_doneX` (`lastA` used up), `mergedP_doneY_cpy` (`B` used up, the rest of `lastA`
  copied from the cache), `mergedP_doneY_swap` (`B` used up, the rest block-swapped from
  `buffer2`);
* `fin_pair`/`fin_pair_merged`: the final merge done, pair `j` finished (`IpIt (j + 1)`);
* `xdrop_roll`: the drop done (`Copied`, `B_remaining` moved): the rolling state at `ix + 1`;
* `search_start`, `search_lt'`, `search_nlt'`, `split_of_search`: `binaryFirst` over `lastB`;
* `slots_cpy2`, `cpyIC2`, `cpyCI2`: copies between the items and the cache keeping the frame
  slots below the cache (`< 424`) and from its end (`≥ 53672`, `ipPull`).
-/

namespace ZesuExec.Fn.SortBlock
open ZesuExec ZesuExec.Fn.MergeInPlace

section
variable {E : Nat} {key : List Byte → List Byte} {P : RPar}

/-! ## A merge's start -/

theorem mergeAt_start {G3 : Nat → Nat → Byte} {la ll : Nat} {X Y : List (List Byte)}
    (hX : Sorted key X) (hY : Sorted key Y) (hXl : X.length = ll)
    (hYr : rowsAt E G3 (la + ll) Y.length = Y) : MergeAt E key P G3 G3 la ll X Y 0 0 :=
  ⟨by simpa [rowsAt_zero] using inv_init hX hY, Nat.zero_le _, Nat.zero_le _, hXl,
    by simpa using hYr, fun _ _ => rfl⟩

theorem mergeX_start {G3 Ch : Nat → Nat → Byte} {ll : Nat} {X : List (List Byte)}
    (hX : rowsAt E Ch 0 ll = X) : MergeX E P G3 G3 Ch ll X :=
  ⟨hX, fun _ _ _ => rfl⟩

theorem mergeI_start {G3 : Nat → Nat → Byte} {la ll : Nat} {X : List (List Byte)}
    (hX : rowsAt E G3 P.b2s ll = X) : MergeI E P G3 G3 la ll X 0 0 :=
  ⟨by simpa using hX, by simp [rowsAt_zero], fun _ _ _ => rfl⟩

/-- A prefix of a sorted range is sorted. -/
theorem sorted_rowsAt_pre {G : Nat → Nat → Byte} {a n k : Nat} (hk : k ≤ n)
    (h : Sorted key (rowsAt E G a n)) : Sorted key (rowsAt E G a k) := by
  rw [show n = k + (n - k) by omega, rowsAt_add] at h
  exact (sorted_append h).1

/-- `lastA`'s contents and the B elements `[la + ll, bsp)` of a drop are sorted (`bsp ≤ bs`). -/
theorem drop_sorted {Gp G1 Ch Gr : Nat → Nat → Byte} {lr lbl bAe ix bsp : Nat}
    (hok : PairOk E key Gp G1 P) (hI : RollInv E key Gp G1 P Ch Gr lr lbl bAe ix) (hix : ix < P.n)
    (hsp : bsp ≤ P.bs lr bAe ix) :
    Sorted key (rowsAt E Gp (P.a + P.Ac ix) (P.ll ix)) ∧
      Sorted key (rowsAt E Gr (P.la lr bAe ix + P.ll ix) (bsp - (P.la lr bAe ix + P.ll ix))) := by
  obtain ⟨-, -, -, -, -, hK, haA, -⟩ := hok
  obtain ⟨⟨-, -, -, -, hlr, hbe, hpos⟩, hinv, -, hroll, -⟩ := hI
  have hA := hinv.2.2.1
  have hB := hinv.2.2.2.1
  have hbl := blk_lt P hK haA hix
  have hbe' := blk_eq P ix
  rw [rA, rowsAt_drop] at hA
  rw [rB, rowsAt_drop] at hB
  refine ⟨sorted_rowsAt_pre (by omega) hA, ?_⟩
  have hR : rowsAt E Gr (P.la lr bAe ix + P.ll ix) (bsp - (P.la lr bAe ix + P.ll ix)) =
      rowsAt E Gp (bAe - lr) (bsp - (P.la lr bAe ix + P.ll ix)) := by
    have hle : bsp - (P.la lr bAe ix + P.ll ix) ≤ lr := by simp only [RPar.bs] at hsp; omega
    have h1 := congrArg (List.take (bsp - (P.la lr bAe ix + P.ll ix))) hroll
    have t : ∀ (G : Nat → Nat → Byte) a n k, k ≤ n → (rowsAt E G a n).take k = rowsAt E G a k :=
      fun G a n k hk => by
        rw [show n = k + (n - k) by omega, rowsAt_add, List.take_left' (by simp [length_rowsAt])]
    rwa [t _ _ _ _ hle, t _ _ _ _ hle] at h1
  rw [hR]
  refine sorted_rowsAt_pre ?_ (show Sorted key (rowsAt E Gp (bAe - lr) (P.e - P.mA - (bAe - P.mA - lr))) by
    rwa [show P.mA + (bAe - P.mA - lr) = bAe - lr by omega] at hB)
  simp only [RPar.bs, RPar.la] at hsp ⊢; omega

/-- A drop's merges at their start (`ai = bi = 0`): the items `G3 = dropG …` after the
`blockSwap` and the tag swap-back; `lastA` in the cache (`ll ≤ 512`) or in `buffer2`. -/
theorem drop_start {Gp G1 Chr Gr : Nat → Nat → Byte} {lr lbl bAe ix bBs bBe bsp mn : Nat}
    (hok : PairOk E key Gp G1 P) (hD : DropPre E key Gp G1 P Chr Gr lr lbl bAe ix bBs bBe)
    (hsp : Split E key P Gr lr lbl bAe ix bsp) (hmt : MinTag E key P Gr (P.bs lr bAe ix) (P.n - ix) mn) :
    let G3 := dropG Gr (P.bs lr bAe ix) mn ix P.K
    let X := rowsAt E Gp (P.a + P.Ac ix) (P.ll ix)
    let Y := rowsAt E G3 (P.la lr bAe ix + P.ll ix) (bsp - (P.la lr bAe ix + P.ll ix))
    MergeAt E key P G3 G3 (P.la lr bAe ix) (P.ll ix) X Y 0 0 ∧
      (P.ll ix ≤ 512 → MergeX E P G3 G3 Chr (P.ll ix) X) ∧
      (512 < P.ll ix → MergeI E P G3 G3 (P.la lr bAe ix) (P.ll ix) X 0 0) := by
  intro G3 X Y
  obtain ⟨hI, -, hix, -⟩ := hD
  have hg := drop_g3 hok hI hix hmt
  obtain ⟨-, -, hg3o, -, -⟩ := hg
  have hok' := hok
  obtain ⟨-, -, -, -, -, hK, haA, -, hna, hb2, hb2a, hb2n, -⟩ := hok'
  have hrb := C10553.roll_bounds hI hok
  obtain ⟨hs1, hs2, -⟩ := hsp
  have hlbl : lbl ≤ lr := hI.1.2.2.1
  have hlast := hI.2.2.1
  have hss := drop_sorted hok hI hix hs2
  have hY : Y = rowsAt E Gr (P.la lr bAe ix + P.ll ix) (bsp - (P.la lr bAe ix + P.ll ix)) :=
    rowsAt_of_row fun z h1 h2 => hg3o z (by omega) (by omega)
  refine ⟨mergeAt_start hss.1 (by rw [hY]; exact hss.2) (length_rowsAt _ _ _)
    (by rw [length_rowsAt]), fun h5 => mergeX_start (hlast.1 h5).1, fun h5 => mergeI_start ?_⟩
  have hL := hlast.2 h5
  show rowsAt E G3 P.b2s (P.ll ix) = rowsAt E Gp (P.a + P.Ac ix) (P.ll ix)
  rw [← hL.1]
  have hbn := (hb2n (by omega)).1
  exact rowsAt_of_row fun z h1 h2 => hg3o z (by simp only [RPar.bs] at *; omega) (by omega)

/-! ## A merge's end -/

/-- A merge done (the shape of `Ip3Items.Merged`): `[la, bsp)` of `G4` a merge of `X` and `Y`,
the rows off it and off `buffer2` kept; `buffer2` kept (`ll ≤ 512`) or holding a permutation of
`G3`'s `[la, la + ll)` in its first `ll` elements (`ll > 512`). -/
def MergedP (E : Nat) (key : List Byte → List Byte) (P : RPar) (G3 G4 : Nat → Nat → Byte)
    (la ll : Nat) (X Y : List (List Byte)) (bsp : Nat) : Prop :=
  MergeOf key X Y (rowsAt E G4 la (bsp - la)) ∧
    (∀ y, (y < la ∨ bsp ≤ y) ∧ ¬(P.b2s ≤ y ∧ y < P.b2e) → row E G4 y = row E G3 y) ∧
    (ll ≤ 512 → ∀ y, P.b2s ≤ y → y < P.b2e → row E G4 y = row E G3 y) ∧
    (512 < ll → (rowsAt E G4 P.b2s ll).Perm (rowsAt E G3 la ll) ∧
      ∀ y, P.b2s + ll ≤ y → y < P.b2e → row E G4 y = row E G3 y)

/-- `lastA` used up. -/
theorem mergedP_doneX {G3 Gm Ch : Nat → Nat → Byte} {la ll bi : Nat} {X Y : List (List Byte)}
    (hM : MergeAt E key P G3 Gm la ll X Y ll bi) (hX : ll ≤ 512 → MergeX E P G3 Gm Ch ll X)
    (hI : 512 < ll → MergeI E P G3 Gm la ll X ll bi) :
    MergedP E key P G3 Gm la ll X Y (la + ll + Y.length) := by
  refine ⟨?_, fun y hy => hM.2.2.2.2.2 y hy, fun h5 => (hX h5).2, fun h5 => ?_⟩
  · rw [show la + ll + Y.length - la = ll + Y.length by omega]; exact mergeAt_doneX hM
  · obtain ⟨-, hp, hr⟩ := hI h5
    refine ⟨?_, hr⟩
    simpa [rowsAt_zero] using hp

/-- `B` used up, the rest of `lastA` copied from the cache (`memcpy` of `ll − ai` elements from
cache element `ai` to `la + ai + |Y|`). -/
theorem mergedP_doneY_cpy {G3 Gm Ch : Nat → Nat → Byte} {la ll ai : Nat} {X Y : List (List Byte)}
    (hM : MergeAt E key P G3 Gm la ll X Y ai Y.length) (hX : MergeX E P G3 Gm Ch ll X)
    (hll : ll ≤ 512) (hbl : P.b2e ≤ la) :
    MergedP E key P G3 (C10553.cpyG Gm Ch (la + ai + Y.length) ai (ll - ai)) la ll X Y
      (la + ll + Y.length) := by
  have hai : ai ≤ ll := hM.2.1
  refine ⟨?_, fun y hy => ?_, fun _ y h1 h2 => ?_, fun h5 => absurd h5 (by omega)⟩
  · rw [show la + ll + Y.length - la = ll + Y.length by omega]
    refine mergeAt_doneY hM (fun z h1 h2 => C10553.row_cpyG_out _ _ (by omega)) ?_
    rw [C10553.rowsAt_cpyG_in _ _ (Nat.le_refl _) (by omega), Nat.sub_self, Nat.add_zero, ← hX.1,
      rowsAt_drop, Nat.zero_add]
  · rw [C10553.row_cpyG_out _ _ (by omega)]; exact hM.2.2.2.2.2 y hy
  · rw [C10553.row_cpyG_out _ _ (by omega)]; exact hX.2 y h1 h2

/-- `B` used up, the rest of `lastA` block-swapped from `buffer2[ai, ll)` to `la + ai + |Y|`. -/
theorem mergedP_doneY_swap {G3 Gm : Nat → Nat → Byte} {la ll ai : Nat} {X Y : List (List Byte)}
    (hM : MergeAt E key P G3 Gm la ll X Y ai Y.length) (hI : MergeI E P G3 Gm la ll X ai Y.length)
    (h5 : 512 < ll) (hbl : P.b2e ≤ la) (hbb : P.b2s + ll ≤ P.b2e) :
    MergedP E key P G3 (bswapG Gm (la + ai + Y.length) (P.b2s + ai) (ll - ai)) la ll X Y
      (la + ll + Y.length) := by
  have hai : ai ≤ ll := hM.2.1
  obtain ⟨hXr, hperm, hbuf⟩ := hI
  refine ⟨?_, fun y hy => ?_, fun h => absurd h (by omega), fun _ => ⟨?_, fun y h1 h2 => ?_⟩⟩
  · rw [show la + ll + Y.length - la = ll + Y.length by omega]
    refine mergeAt_doneY hM (fun z h1 h2 => row_bswap_out (by omega) (by omega)) ?_
    rw [← hXr]
    exact rowsAt_shift fun t ht => by
      rw [row_bswap_fst ⟨by omega, by omega⟩]; congr 1; omega
  · rw [row_bswap_out (by omega) (by omega)]; exact hM.2.2.2.2.2 y hy
  · refine List.Perm.trans ?_ hperm
    have hs : rowsAt E (bswapG Gm (la + ai + Y.length) (P.b2s + ai) (ll - ai)) P.b2s ll =
        rowsAt E (bswapG Gm (la + ai + Y.length) (P.b2s + ai) (ll - ai)) P.b2s ai ++
          rowsAt E (bswapG Gm (la + ai + Y.length) (P.b2s + ai) (ll - ai)) (P.b2s + ai) (ll - ai) := by
      rw [← rowsAt_add, show ai + (ll - ai) = ll by omega]
    rw [hs]
    refine List.Perm.of_eq ?_
    congr 1
    · exact rowsAt_of_row fun z h1 h2 => row_bswap_out (by omega) (by omega)
    · exact rowsAt_shift fun t ht => by
        rw [row_bswap_snd (by omega) ⟨by omega, by omega⟩]; congr 1; omega
  · rw [row_bswap_out (by omega) (by omega)]; exact hbuf y h1 h2

end

end ZesuExec.Fn.SortBlock

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy Inv MergeOf Sorted)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

/-! ## The final merge (moved from `Ip3LeavesE`) -/

/-- The final merge's runs: the merge prefix `[a, la)`, `lastA`'s contents and the rest of `B`. -/
theorem fin_inv {key : List Byte → List Byte} {E : Nat} {Gp G1 Ch Gr : Nat → Nat → Byte} {P : RPar}
    {lr lbl bAe ix : Nat} (hI : RollInv E key Gp G1 P Ch Gr lr lbl bAe ix) (hix : ix = P.n) :
    Inv key (rA E Gp P) (rB E Gp P) (rowsAt E Gr P.a (P.la lr bAe ix - P.a))
      (rowsAt E Gp (P.a + P.Ac ix) (P.ll ix))
      (rowsAt E Gr (P.la lr bAe ix + P.ll ix) (P.e - (P.la lr bAe ix + P.ll ix))) := by
  obtain ⟨⟨hK, -, -, -, hlr, hbe, hpos⟩, hinv, -, hroll, -, -, -, hsuf, -⟩ := hI
  subst hix
  have hAc := ac_ll_n P hK
  rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hpos
  have hla : P.la lr bAe P.n + P.ll P.n + lr = bAe := hpos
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
  exact hinv

section
variable {m mh m' : Machine} {x : Vars}

/-- The final merge with the cache: nothing merged yet. -/
theorem fin_start0 (h : XFin m mh x (fun _ Chr Gr Ch G => G = Gr ∧ Ch = Chr ∧ xll m x ≤ 512)) :
    XFin m mh x (fun Gp Chr Gr Ch G => xll m x ≤ 512 ∧
      MergeAt cfg.E cfg.key (xP m x) Gr G (xla m x) (xll m x) (xL m x Gp) (xYf m x Gr) 0 0 ∧
      MergeX cfg.E (xP m x) Gr G Ch (xll m x) (xL m x Gp)) := by
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hc, hG, hC, hI, hn, hGr, hCh, h5⟩ := h
  subst hGr hCh
  have hv := fin_inv hI hn
  refine ⟨G1, Gp, Ch, G, Ch, G, hc, hG, hC, hI, hn, h5, ⟨?_, by omega, by omega,
    length_rowsAt _ _ _, by simp [length_rowsAt], fun _ _ => rfl⟩, ?_, fun _ _ _ => rfl⟩
  · simpa [rowsAt_zero] using MergeInPlace.inv_init hv.2.2.1 hv.2.2.2.1
  · exact (hI.2.2.1.1 h5).1

/-- `XFin` depends on the machine only through the items and the cache. -/
theorem xfin_keep {F : (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) →
    (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop} (h : XFin m mh x F)
    (hk : ∀ e < len m, ∀ o < cfg.E, m'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)))
    (hkc : ∀ e < 512, ∀ o < cfg.E, m'.mem (cbase m + w (cfg.E * e + o)) = mh.mem (cbase m + w (cfg.E * e + o))) :
    XFin m m' x F := by
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hc, hG, hC, hI, hn, hF⟩ := h
  exact ⟨G1, Gp, Chr, Gr, Ch, G, hc, hG.keep hk, hC.keep hkc, hI, hn, hF⟩

end

/-! ## A pair finished by the final merge -/

/-- Bytes below `E` of equal rows. -/
theorem byte_of_row {E : Nat} {G G' : Nat → Nat → Byte} {z o : Nat} (h : row E G z = row E G' z)
    (ho : o < E) : G z o = G' z o := by
  have := congrArg (fun l => l[o]?) h
  simpa [row, ho] using this

/-- `buffer` ≤ `find` ≤ the pair's start (without the buffer). -/
theorem iF_le_ia {m : Machine} {g D s j : Nat} (hpre : Pre cfg m) (hlv : LvOk m g D)
    (hip : IpOk m g D s j) : iB m D g s ≤ iF m D g s ∧ iF m D g s ≤ ia m D g s j := by
  have hR := lv_sR hlv
  have hz := ip_sizes hpre hlv ⟨hip.1, hip.2.1⟩
  have hF1 : iF m D g s ≤ lv (sS m D) (sR m D) D g 1 := by
    simp only [lv, Nat.one_mul]; exact hz.2.2.1
  have h12 : lv (sS m D) (sR m D) D g 1 ≤ lv (sS m D) (sR m D) D g 2 := lv_mono hR (by omega)
  refine ⟨ipBuf_le_find, ?_⟩
  by_cases h0 : j = 0
  · simp [ia, h0]
  · have := lv_mono (S := sS m D) (g := g) hR (show 2 ≤ 2 * j by omega)
    simp only [ia, h0, if_false, pa]; omega

/-- Pair `j` done, `buffer2` (`[iB, iF)`) permuted, the rest outside `[ia, pe)` kept. -/
theorem pair_done_perm {m mh : Machine} {g D s j : Nat} {G1 Gp G' : Nat → Nat → Byte}
    (hpre : Pre cfg m) (hlv : LvOk m g D) (hip : IpOk m g D s j) (hc : PCtx m g D s j G1 Gp)
    (hout : ∀ e o, (e < iB m D g s ∨ (iF m D g s ≤ e ∧ e < ia m D g s j) ∨ pe m D g j ≤ e) → G' e o = Gp e o)
    (hbuf : (rowsAt cfg.E G' (iB m D g s) (iF m D g s - iB m D g s)).Perm
      (rowsAt cfg.E Gp (iB m D g s) (iF m D g s - iB m D g s)))
    (hpair : SortedPerm cfg.key (rowsAt cfg.E Gp (ia m D g s j) (pe m D g j - ia m D g s j))
      (rowsAt cfg.E G' (ia m D g s j) (pe m D g j - ia m D g s j)))
    (hs : SliceIs cfg.E (len m) (ptr m) mh G') : IpIt m mh g D s (j + 1) := by
  obtain ⟨hG1, hp, hok⟩ := hc
  have hR := lv_sR hlv
  obtain ⟨-, -, -, hj2⟩ := pair_bounds hlv hip.2.2
  have hz := ip_sizes hpre hlv ⟨hip.1, hip.2.1⟩
  have hF1 : iF m D g s ≤ lv (sS m D) (sR m D) D g 1 := by
    simp only [lv, Nat.one_mul]; exact hz.2.2.1
  have h12 : lv (sS m D) (sR m D) D g 1 ≤ lv (sS m D) (sR m D) D g 2 := lv_mono hR (by omega)
  obtain ⟨hbF, hFa⟩ := iF_le_ia hpre hlv hip
  have hae : ia m D g s j ≤ pe m D g j := by
    obtain ⟨-, -, -, -, -, -, h1, h2, -⟩ := hok; exact Nat.le_of_lt (Nat.lt_of_le_of_lt h1 h2)
  exact ⟨G1, G', hG1, ippair_step hR hp hj2 hbF
    (Nat.le_trans hF1 (by rw [lv_two]; exact lv_mono hR (by omega))) rfl hFa hae hout hbuf hpair, hs⟩

/-- The final merge's end: `[la, e)` a merge of `lastA` and the rest of `B`, `[a, la)` and the
rows off the pair and `buffer2` kept, `buffer2` a permutation of its contents at the level's
start: the pair is done. -/
theorem fin_pair {m mh : Machine} {g D s j : Nat} {G1 Gp Chr Gr G : Nat → Nat → Byte}
    {lr lbl bAe ix : Nat}
    (hpre : Pre cfg m) (hlv : LvOk m g D) (hip : IpOk m g D s j) (hc : PCtx m g D s j G1 Gp)
    (hI : RollInv cfg.E cfg.key Gp G1 (rp m D g s j) Chr Gr lr lbl bAe ix) (hn : ix = (rp m D g s j).n)
    (hM : MergeOf cfg.key (rowsAt cfg.E Gp ((rp m D g s j).a + (rp m D g s j).Ac ix) ((rp m D g s j).ll ix))
      (rowsAt cfg.E Gr ((rp m D g s j).la lr bAe ix + (rp m D g s j).ll ix)
        ((rp m D g s j).e - ((rp m D g s j).la lr bAe ix + (rp m D g s j).ll ix)))
      (rowsAt cfg.E G ((rp m D g s j).la lr bAe ix) ((rp m D g s j).e - (rp m D g s j).la lr bAe ix)))
    (hO : ∀ z, (z < (rp m D g s j).la lr bAe ix ∨ (rp m D g s j).e ≤ z) ∧
      ¬((rp m D g s j).b2s ≤ z ∧ z < (rp m D g s j).b2e) → row cfg.E G z = row cfg.E Gr z)
    (hB2 : (rowsAt cfg.E G (rp m D g s j).b2s ((rp m D g s j).b2e - (rp m D g s j).b2s)).Perm
      (rowsAt cfg.E G1 (rp m D g s j).b2s ((rp m D g s j).b2e - (rp m D g s j).b2s)))
    (hs : SliceIs cfg.E (len m) (ptr m) mh G) : IpIt m mh g D s (j + 1) := by
  have hc' := hc
  obtain ⟨-, -, hok⟩ := hc'
  have hRB := roll_bounds hI hok
  obtain ⟨-, -, -, -, -, hK, haA, hAe, hna, hb12, hb2a, hb2n, htag, hbp, -⟩ := hok
  have hI' := hI
  obtain ⟨-, -, -, -, -, -, htg, -, hrest, -⟩ := hI'
  have hfin := roll_fin hI hn hM (rowsAt_of_row fun z h1 h2 => hO z ⟨.inl (by omega), by omega⟩)
  obtain ⟨hbF, hFa⟩ := iF_le_ia hpre hlv hip
  have ha : (rp m D g s j).a = ia m D g s j := rfl
  have he : (rp m D g s j).e = pe m D g j := rfl
  have hb2 : (rp m D g s j).b2s = b2s m D g s := rfl
  have hb2' : (rp m D g s j).b2e = b2e m D g s := rfl
  let G' : Nat → Nat → Byte := fun e o => if o < cfg.E then G e o else Gp e o
  have hrow : ∀ z, row cfg.E G' z = row cfg.E G z := fun z => by
    unfold row; exact List.map_congr_left fun o ho => by simp [G', List.mem_range.mp ho]
  have hrowsA : ∀ a n, rowsAt cfg.E G' a n = rowsAt cfg.E G a n := fun a n =>
    rowsAt_of_row fun z _ _ => hrow z
  have hiB : ∀ z, (z < iB m D g s ∨ (iF m D g s ≤ z ∧ z < ia m D g s j) ∨ pe m D g j ≤ z) →
      ¬((rp m D g s j).b2s ≤ z ∧ z < (rp m D g s j).b2e) := by
    intro z hz hb
    rw [hb2, hb2'] at hb
    have : iB m D g s = ipBuf (lS m D g) s := rfl
    have : iF m D g s = ipFind (lS m D g) s := rfl
    simp only [b2s, b2e] at hb
    split at hb <;> omega
  have hkeep : ∀ z, (z < (rp m D g s j).a ∨ (rp m D g s j).e ≤ z) →
      ¬((rp m D g s j).b2s ≤ z ∧ z < (rp m D g s j).b2e) → row cfg.E G z = row cfg.E Gp z := by
    intro z hz hnb
    rw [hO z ⟨by omega, hnb⟩]
    rcases Nat.lt_or_ge z (rp m D g s j).n with h1 | h1
    · rw [htg z h1, if_neg (by omega), htag z h1]
    · exact hrest z (by omega)
  refine pair_done_perm hpre hlv hip hc (G' := G') (fun e o he' => ?_) ?_ ⟨?_, ?_⟩ (fun e he' o ho => ?_)
  · by_cases ho : o < cfg.E
    · simp only [G', if_pos ho]
      exact byte_of_row (hkeep e (by omega) (hiB e he')) ho
    · simp only [G', if_neg ho]
  · rw [hrowsA]
    by_cases hs5 : s ≤ 512
    · rw [rowsAt_of_row (G := G) (G' := Gp) fun z h1 h2 => hkeep z (.inl (by omega))
        (by rw [hb2, hb2']; simp [b2s, b2e, hs5])]
    · have e1 : (rp m D g s j).b2s = iB m D g s := by rw [hb2]; simp only [b2s, if_neg hs5]
      have e2 : (rp m D g s j).b2e = iF m D g s := by rw [hb2']; simp only [b2e, if_neg hs5]
      rw [e1, e2] at hB2 hbp
      exact hB2.trans hbp.symm
  · rw [hrowsA, ← ha, ← he]
    refine hfin.1.trans ?_
    rw [show (rp m D g s j).e - (rp m D g s j).a =
      ((rp m D g s j).mA - (rp m D g s j).a) + ((rp m D g s j).e - (rp m D g s j).mA) by omega, rowsAt_add,
      show (rp m D g s j).a + ((rp m D g s j).mA - (rp m D g s j).a) = (rp m D g s j).mA by omega]
  · rw [hrowsA, ← ha, ← he]; exact hfin.2
  · simp only [G', if_pos ho]; exact hs e he' o ho

section
variable {E : Nat} {key : List Byte → List Byte} {P : RPar}

/-- The final merge at its start (`ai = bi = 0`; items `Gr`). -/
theorem fin_start {Gp G1 Chr Gr : Nat → Nat → Byte} {lr lbl bAe ix : Nat}
    (hI : RollInv E key Gp G1 P Chr Gr lr lbl bAe ix) (hn : ix = P.n) :
    let X := rowsAt E Gp (P.a + P.Ac ix) (P.ll ix)
    let Y := rowsAt E Gr (P.la lr bAe ix + P.ll ix) (P.e - (P.la lr bAe ix + P.ll ix))
    MergeAt E key P Gr Gr (P.la lr bAe ix) (P.ll ix) X Y 0 0 ∧
      (P.ll ix ≤ 512 → MergeX E P Gr Gr Chr (P.ll ix) X) ∧
      (512 < P.ll ix → MergeI E P Gr Gr (P.la lr bAe ix) (P.ll ix) X 0 0) := by
  intro X Y
  have hv := C10553.fin_inv hI hn
  exact ⟨mergeAt_start hv.2.2.1 hv.2.2.2.1 (length_rowsAt _ _ _) (by rw [length_rowsAt]),
    fun h5 => mergeX_start (hI.2.2.1.1 h5).1, fun h5 => mergeI_start (hI.2.2.1.2 h5).1⟩

end

/-- The final merge done (`MergedP` up to `B.end`): pair `j` finished. -/
theorem fin_pair_merged {m mh : Machine} {g D s j : Nat} {G1 Gp Chr Gr G : Nat → Nat → Byte}
    {lr lbl bAe ix : Nat}
    (hpre : Pre cfg m) (hlv : LvOk m g D) (hip : IpOk m g D s j) (hc : PCtx m g D s j G1 Gp)
    (hI : RollInv cfg.E cfg.key Gp G1 (rp m D g s j) Chr Gr lr lbl bAe ix) (hn : ix = (rp m D g s j).n)
    (hM : MergedP cfg.E cfg.key (rp m D g s j) Gr G ((rp m D g s j).la lr bAe ix) ((rp m D g s j).ll ix)
      (rowsAt cfg.E Gp ((rp m D g s j).a + (rp m D g s j).Ac ix) ((rp m D g s j).ll ix))
      (rowsAt cfg.E Gr ((rp m D g s j).la lr bAe ix + (rp m D g s j).ll ix)
        ((rp m D g s j).e - ((rp m D g s j).la lr bAe ix + (rp m D g s j).ll ix)))
      (rp m D g s j).e)
    (hs : SliceIs cfg.E (len m) (ptr m) mh G) : IpIt m mh g D s (j + 1) := by
  refine fin_pair hpre hlv hip hc hI hn hM.1 hM.2.1 ?_ hs
  have hL := hI.2.2.1
  by_cases h5 : (rp m D g s j).ll ix ≤ 512
  · rw [rowsAt_of_row fun z h1 h2 => hM.2.2.1 h5 z h1 (by omega)]
    exact (hL.1 h5).2.2
  · obtain ⟨-, hle, hp⟩ := hL.2 (by omega)
    obtain ⟨hp4, hr4⟩ := hM.2.2.2 (by omega)
    have hsplit : rowsAt cfg.E G (rp m D g s j).b2s ((rp m D g s j).b2e - (rp m D g s j).b2s) =
        rowsAt cfg.E G (rp m D g s j).b2s ((rp m D g s j).ll ix) ++
          rowsAt cfg.E G ((rp m D g s j).b2s + (rp m D g s j).ll ix)
            ((rp m D g s j).b2e - (rp m D g s j).b2s - (rp m D g s j).ll ix) := by
      rw [← rowsAt_add, show (rp m D g s j).ll ix + ((rp m D g s j).b2e - (rp m D g s j).b2s -
        (rp m D g s j).ll ix) = (rp m D g s j).b2e - (rp m D g s j).b2s by omega]
    rw [hsplit]
    refine List.Perm.trans (List.Perm.append hp4 (List.Perm.of_eq ?_)) hp
    exact rowsAt_of_row fun z h1 h2 => hr4 z h1 (by omega)

/-- `Merged` is `MergedP` at the split `x 10`. -/
theorem merged_iff {m : Machine} {x : Vars} {Gp Gr G4 : Nat → Nat → Byte} :
    Merged m x Gp Gr G4 ↔ MergedP cfg.E cfg.key (xP m x) (xG3 m x Gr) G4 (xla m x) (xll m x)
      (xL m x Gp) (xY m x (xG3 m x Gr)) (x 10) := Iff.rfl

/-- `MergedP` at another name for its end. -/
theorem MergedP.of_eq {E : Nat} {key : List Byte → List Byte} {P : RPar} {G3 G4 : Nat → Nat → Byte}
    {la ll b b' : Nat} {X Y : List (List Byte)} (h : MergedP E key P G3 G4 la ll X Y b) (hb : b = b') :
    MergedP E key P G3 G4 la ll X Y b' := hb ▸ h

/-! ## The drop's end -/

/-- The numbers after a drop: `lastA = [bsp, bsp + K)`, `blockA` one block on. -/
theorem la_succ (P : RPar) {lr lbl bAe ix bsp : Nat} (hlbl : lbl ≤ lr) (hlr : P.mA + lr ≤ bAe)
    (h1 : P.bs lr bAe ix - lbl ≤ bsp) (h2 : bsp ≤ P.bs lr bAe ix) :
    P.la (P.bs lr bAe ix - bsp) bAe (ix + 1) = bsp ∧
      P.bs (P.bs lr bAe ix - bsp) bAe (ix + 1) = P.bs lr bAe ix + P.K := by
  have hb : P.bs lr bAe ix = P.a + P.Ac ix + (bAe - P.mA - lr) + P.ll ix + lr := rfl
  have hla : P.la (P.bs lr bAe ix - bsp) bAe (ix + 1) =
      P.a + P.Ac (ix + 1) + (bAe - P.mA - (P.bs lr bAe ix - bsp)) := rfl
  have hll : P.ll (ix + 1) = P.K := by simp [RPar.ll]
  rw [ac_succ] at hla
  refine ⟨by omega, ?_⟩
  show P.la (P.bs lr bAe ix - bsp) bAe (ix + 1) + P.ll (ix + 1) + (P.bs lr bAe ix - bsp) = _
  rw [hla, hll]; omega

/-- The drop done (`Copied`, then `B_remaining = [bsp, bs)` moved behind the new `lastA`): the
rolling state at `ix + 1`, `lastA = [bsp, bsp + K)`, `lastB` the moved elements. -/
theorem xdrop_roll {m mh : Machine} {x : Vars}
    (h : XDrop m mh x (fun Gp Chr Gr Ch G => ∃ G5, Copied m x Gp Gr G5 Ch ∧
      G = bswapG G5 (x 10) (xbs m x + xK m x - (xbs m x - x 10)) (xbs m x - x 10))) :
    ∃ G1 Gp Ch G, PCtx m (x 0) (x 1) (x 3) (x 2) G1 Gp ∧ ItG m mh G ∧ ItC m mh Ch ∧
      RollInv cfg.E cfg.key Gp G1 (xP m x) Ch G (xbs m x - x 10) (xbs m x - x 10) (x 6) (x 9 + 1) ∧
      BlkB (xP m x) (x 6) (x 7) (x 8) ∧
      (xP m x).la (xbs m x - x 10) (x 6) (x 9 + 1) = x 10 ∧
      (xP m x).bs (xbs m x - x 10) (x 6) (x 9 + 1) = xbs m x + xK m x ∧
      (xP m x).ll (x 9 + 1) = xK m x := by
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hc, hG, hC, hD, hsp, hmt, G5, ⟨G4, hm, hC5⟩, rfl⟩ := h
  have hD' := hD
  obtain ⟨hI, hbb, hix, hdc⟩ := hD'
  have hR := drop_step hc.2.2 hI hbb hix hdc hsp hmt hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 hC5
  obtain ⟨⟨-, -, hlbl, -, hlr, -, -⟩, -⟩ := hI
  obtain ⟨hs1, hs2, -⟩ := hsp
  have hn := la_succ (xP m x) hlbl hlr hs1 hs2
  exact ⟨G1, Gp, Ch, _, hc, hG, hC, hR, hbb, hn.1, hn.2, by simp [RPar.ll]⟩

/-! ## `binaryFirst` over `lastB` -/

section
variable {E : Nat} {key : List Byte → List Byte} {P : RPar} {Gp G1 Ch G : Nat → Nat → Byte}
  {lr lbl bAe ix : Nat}

/-- The rolled B elements `[la + ll, bs)` are sorted. -/
theorem roll_sorted (hI : RollInv E key Gp G1 P Ch G lr lbl bAe ix) :
    Sorted key (rowsAt E G (P.la lr bAe ix + P.ll ix) lr) := by
  obtain ⟨⟨-, -, -, -, hlr, hbe, -⟩, hinv, -, hroll, -⟩ := hI
  have hB := hinv.2.2.2.1
  rw [rB, rowsAt_drop, show P.mA + (bAe - P.mA - lr) = bAe - lr by omega] at hB
  rw [hroll]
  exact sorted_rowsAt_pre (by omega) hB

theorem search_start (hI : RollInv E key Gp G1 P Ch G lr lbl bAe ix) :
    Search E key P G lr lbl bAe ix (P.bs lr bAe ix - lbl) lbl := by
  have hlbl : lbl ≤ lr := hI.1.2.2.1
  refine ⟨Nat.le_refl _, by simp only [RPar.bs]; omega, fun y hy => ?_, fun y hy => ?_⟩
  · rw [Nat.sub_self] at hy; simp [rowsAt] at hy
  · rw [show P.bs lr bAe ix - (P.bs lr bAe ix - lbl + lbl) = 0 by simp only [RPar.bs]; omega] at hy
    simp [rowsAt] at hy

/-- `lt(lastB[cur + sz/2], v)`: `cur += sz/2 + sz%2`. -/
theorem search_lt' {cur sz : Nat} (hI : RollInv E key Gp G1 P Ch G lr lbl bAe ix)
    (h : Search E key P G lr lbl bAe ix cur sz) (hs : 0 < sz)
    (hlt : ltBy key (row E G (cur + sz / 2)) (row E G ix) = true) :
    Search E key P G lr lbl bAe ix (cur + sz / 2 + sz % 2) (sz / 2) := by
  have hS := roll_sorted hI
  have hlbl : lbl ≤ lr := hI.1.2.2.1
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hb : P.bs lr bAe ix = P.la lr bAe ix + P.ll ix + lr := rfl
  refine ⟨by omega, by omega, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := roll_mem_rowsAt.mp hy
    by_cases hc : P.bs lr bAe ix - lbl + t < cur
    · exact h3 _ (roll_mem_rowsAt.mpr ⟨t, by omega, rfl⟩)
    · exact roll_lt_of_le_lt (rowsAt_sorted_le hS (by omega) (by omega) (by omega)) hlt
  · rw [show cur + sz / 2 + sz % 2 + sz / 2 = cur + sz by omega] at hy
    exact h4 y hy

/-- `lt(lastB[cur + sz/2], v)` false: `cur` stays. -/
theorem search_nlt' {cur sz : Nat} (hI : RollInv E key Gp G1 P Ch G lr lbl bAe ix)
    (h : Search E key P G lr lbl bAe ix cur sz) (hs : 0 < sz)
    (hlt : ltBy key (row E G (cur + sz / 2)) (row E G ix) = false) :
    Search E key P G lr lbl bAe ix cur (sz / 2) := by
  have hS := roll_sorted hI
  have hlbl : lbl ≤ lr := hI.1.2.2.1
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hb : P.bs lr bAe ix = P.la lr bAe ix + P.ll ix + lr := rfl
  refine ⟨h1, by omega, h3, fun y hy => ?_⟩
  obtain ⟨t, ht, rfl⟩ := roll_mem_rowsAt.mp hy
  exact nlt_of_le (rowsAt_sorted_le hS (by omega) (by omega) (by omega)) hlt

/-- The search done (`sz = 0`): the split. -/
theorem split_of_search {cur : Nat} (h : Search E key P G lr lbl bAe ix cur 0) :
    Split E key P G lr lbl bAe ix cur :=
  ⟨h.1, by have := h.2.1; omega, h.2.2.1, by simpa using h.2.2.2⟩

end

/-! ## Copies between the items and the cache, keeping `ipPull` -/

section
variable {m mh m'' : Machine}

/-- The frame slots outside a `memcpy`'s destination `[lo, hi)` (or the items) are kept. -/
theorem slots_cpy2 {L : List (Nat × Word)} {lo hi : Nat} (h : Pre cfg m) (hp : ziskMemcpy mh = some m'')
    (hd : ∀ x, InRange (mh.reg 10) (mh.reg 12).toNat x →
      InRange (ptr m) (cfg.E * len m) x ∨ ∃ j, lo ≤ j ∧ j < hi ∧ j < cfg.fs ∧ x = frame cfg m + w j)
    (hs : SlotsAre mh (frame cfg m) L)
    (hL : (L.all fun p => decide ((p.1 + 8 ≤ lo ∨ hi ≤ p.1) ∧ p.1 + 8 ≤ 54800)) = true) :
    SlotsAre m'' (frame cfg m) L := by
  have keep : ∀ j < cfg.fs, (j < lo ∨ hi ≤ j) →
      m''.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
    intro j hj hj'
    have hst := frame_in_stack h hj
    refine cpy_keep h hp (.inr hst) fun hx => ?_
    rcases hd _ hx with hi' | ⟨j', h1, h2, h3, he⟩
    · exact items_not_stack h hi' hst
    · have := congrArg BitVec.toNat he
      rw [frame_addr h hj, frame_addr h h3] at this; omega
  induction L with
  | nil => trivial
  | cons p L ih =>
    obtain ⟨o, v⟩ := p
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs hL
    obtain ⟨h1, h2'⟩ := hs
    exact ⟨h1.keep fun t ht => keep _ (by rw [cfg_fs]; omega) (by omega), ih h2' hL.2⟩

/-- `memcpy` into the cache (`n` elements at cache element `d`): every frame slot below the
cache or from its end (`53672`, `ipPull`) is kept. -/
theorem cpyIC_slots (h : Pre cfg m) (hp : ziskMemcpy mh = some m'') {d n : Nat}
    (h10 : mh.reg 10 = cp m d) (h12 : mh.reg 12 = w (104 * n)) (hdn : d + n ≤ 512)
    {L : List (Nat × Word)}
    (hL : (L.all fun p => decide ((p.1 + 8 ≤ 424 ∨ 53672 ≤ p.1) ∧ p.1 + 8 ≤ 54800)) = true)
    (hs : SlotsAre mh (frame cfg m) L) : SlotsAre m'' (frame cfg m) L := by
  have hcf := cache_fit h
  have hcb := cbase_toNat h
  refine slots_cpy2 h hp (fun x hx => .inr ?_) hs hL
  have hin := dst_in hcf.1 hdn h10 h12 hx
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  unfold InRange at hin
  refine ⟨x.toNat - (frame cfg m).toNat, by omega, by omega, by rw [cfg_fs]; omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [frame_addr h (by rw [cfg_fs]; omega)]; omega

/-- `memcpy` into the items: every frame slot is kept. -/
theorem cpyCI_slots (h : Pre cfg m) (hp : ziskMemcpy mh = some m'') {d n : Nat}
    (h10 : mh.reg 10 = ip m d) (h12 : mh.reg 12 = w (104 * n)) (hdn : d + n ≤ len m)
    {L : List (Nat × Word)} (hL : (L.all fun p => decide (p.1 + 8 ≤ 54800)) = true)
    (hs : SlotsAre mh (frame cfg m) L) : SlotsAre m'' (frame cfg m) L := by
  have hfit' : (ptr m).toNat + 104 * len m < 2 ^ 64 := by simpa [cfgE] using pre_hfit h
  refine slots_cpy2 (lo := 0) (hi := 0) h hp (fun x hx => .inl (dst_in hfit' hdn h10 h12 hx)) hs ?_
  simp only [List.all_eq_true, decide_eq_true_eq] at hL ⊢
  exact fun p hp' => ⟨.inr (Nat.zero_le _), hL p hp'⟩

end

end ZesuExec.Fn.SortBlock.C10553
