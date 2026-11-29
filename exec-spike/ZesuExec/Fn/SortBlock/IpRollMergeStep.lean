import ZesuExec.Fn.SortBlock.IpRollDrop

/-!
# `std.sort.block.block`: one step of the pair loop's merges (programme plan S28, P3)

`MergeAt` (`IpRoll.lean`) is a merge of `X` (`lastA`) with the B elements `Y` in place at
`[la + ll, …)` into `[la, …)`, `ai` of `X` and `bi` of `Y` merged. One step writes the next row
`d = la + ai + bi`:

* `mergeExternal` (`MergeX`, `X` in the cache `Ch`): a copy of `Y`'s next row (`mergeAtX_takeY`)
  or of the cache's row `ai` (`mergeAtX_takeX`);
* `mergeInternal` (`MergeI`, `X` in `buffer2` from `b2s + ai`): `d` exchanged with `Y`'s next row
  (`mergeAtI_takeY`) or with `buffer2[ai]` (`mergeAtI_takeX`).

The new items `Gm'` are given row by row (a byte loop's `xchB … E` has the rows of `swapE`,
`xchB_full`; a `memcpy` the rows of `cpyG`).
-/

namespace ZesuExec.Fn.SortBlock
open ZesuExec ZesuExec.Fn.MergeInPlace

section
variable {α : Type} {key : α → List Byte}

/-- The merge takes `Y`'s next element (`lt(y, x)`). -/
theorem inv_takeY {X Y P A B : List α} {x y : α} (h : Inv key X Y P (x :: A) (y :: B))
    (hlt : ltBy key y x = true) : Inv key X Y (P ++ [y]) (x :: A) B :=
  inv_first (B₁ := [y]) (by simpa using h) (by simp [hlt])

/-- The merge takes `X`'s next element (`Y`'s next not below it). -/
theorem inv_takeX {X Y P A B : List α} {x y : α} (h : Inv key X Y P (x :: A) (y :: B))
    (hlt : ltBy key y x = false) : Inv key X Y (P ++ [x]) A (y :: B) := by
  have := inv_last (A₁ := []) (A₂ := A) (by simpa using h) (by simp) hlt
  simpa using this

end

section
variable {E : Nat} {key : List Byte → List Byte} {P : RPar} {G3 Gm Gm' Ch : Nat → Nat → Byte}
  {la ll ai bi : Nat} {X Y : List (List Byte)}

/-- A run's rest after one more element. -/
theorem y_drop_succ {G : Nat → Nat → Byte} {a n k : Nat} {L : List (List Byte)}
    (h : rowsAt E G a n = L.drop k) : rowsAt E G (a + 1) (n - 1) = L.drop (k + 1) := by
  rw [← rowsAt_drop, h, List.drop_drop, Nat.add_comm]

/-- The head of a nonempty rest. -/
theorem drop_head {G : Nat → Nat → Byte} {a n : Nat} {L : List (List Byte)} (hn : 0 < n)
    (h : rowsAt E G a n = L) : L = row E G a :: rowsAt E G (a + 1) (n - 1) := by
  rw [← h, rowsAt_cons1 G hn]

/-- The prefix grows by the row written at `d = la + k`. -/
theorem pre_snoc {G G' : Nat → Nat → Byte} {k : Nat} {r : List Byte}
    (hd : row E G' (la + k) = r) (hlo : ∀ z, la ≤ z → z < la + k → row E G' z = row E G z) :
    rowsAt E G' la (k + 1) = rowsAt E G la k ++ [r] := by
  rw [rowsAt_add, show rowsAt E G' (la + k) 1 = [row E G' (la + k)] by simp [rowsAt], hd]
  congr 1
  exact rowsAt_of_row fun z h1 h2 => hlo z h1 h2

/-- `mergeExternal` takes `Y`'s next element (`lt(y, x)`): a copy of row `la + ll + bi` to `d`. -/
theorem mergeAtX_takeY (hM : MergeAt E key P G3 Gm la ll X Y ai bi) (hX : MergeX E P G3 Gm Ch ll X)
    (hai : ai < ll) (hbi : bi < Y.length) (hbl : P.b2e ≤ la)
    (hlt : ltBy key (row E Gm (la + ll + bi)) (row E Ch ai) = true)
    (hG' : ∀ z, row E Gm' z = if z = la + ai + bi then row E Gm (la + ll + bi) else row E Gm z) :
    MergeAt E key P G3 Gm' la ll X Y ai (bi + 1) ∧ MergeX E P G3 Gm' Ch ll X := by
  obtain ⟨hInv, -, -, hXl, hYr, hout⟩ := hM
  obtain ⟨hXc, hbuf⟩ := hX
  have hXd : X.drop ai = row E Ch ai :: rowsAt E Ch (ai + 1) (ll - ai - 1) := by
    rw [← hXc, rowsAt_drop, Nat.zero_add]; exact rowsAt_cons1 Ch (by omega)
  have hYd := drop_head (by omega) hYr
  rw [hXd, hYd] at hInv
  have hI := inv_takeY hInv hlt
  have hP : rowsAt E Gm' la (ai + (bi + 1)) = rowsAt E Gm la (ai + bi) ++ [row E Gm (la + ll + bi)] :=
    pre_snoc (k := ai + bi) (by rw [hG', if_pos (by omega)])
      (fun z h1 h2 => by rw [hG', if_neg (by omega)])
  have hYs : rowsAt E Gm' (la + ll + (bi + 1)) (Y.length - (bi + 1)) = Y.drop (bi + 1) := by
    rw [← y_drop_succ hYr, ← Nat.add_assoc, Nat.sub_sub]
    exact rowsAt_of_row fun z h1 h2 => by rw [hG', if_neg (by omega)]
  refine ⟨⟨?_, by omega, by omega, hXl, hYs, fun z hz => ?_⟩, hXc, fun z h1 h2 => ?_⟩
  · rw [hP, hXd, ← y_drop_succ hYr]; exact hI
  · rw [hG', if_neg (by omega)]; exact hout z hz
  · rw [hG', if_neg (by omega)]; exact hbuf z h1 h2

/-- `mergeExternal` takes `X`'s next element (`lt(y, x)` false): a copy of the cache's row `ai`. -/
theorem mergeAtX_takeX (hM : MergeAt E key P G3 Gm la ll X Y ai bi) (hX : MergeX E P G3 Gm Ch ll X)
    (hai : ai < ll) (hbi : bi < Y.length) (hbl : P.b2e ≤ la)
    (hlt : ltBy key (row E Gm (la + ll + bi)) (row E Ch ai) = false)
    (hG' : ∀ z, row E Gm' z = if z = la + ai + bi then row E Ch ai else row E Gm z) :
    MergeAt E key P G3 Gm' la ll X Y (ai + 1) bi ∧ MergeX E P G3 Gm' Ch ll X := by
  obtain ⟨hInv, -, -, hXl, hYr, hout⟩ := hM
  obtain ⟨hXc, hbuf⟩ := hX
  have hXd : X.drop ai = row E Ch ai :: rowsAt E Ch (ai + 1) (ll - ai - 1) := by
    rw [← hXc, rowsAt_drop, Nat.zero_add]; exact rowsAt_cons1 Ch (by omega)
  have hXd' : X.drop (ai + 1) = rowsAt E Ch (ai + 1) (ll - ai - 1) := by
    rw [← hXc, rowsAt_drop, Nat.zero_add, Nat.sub_sub]
  have hYd := drop_head (by omega) hYr
  rw [hXd, hYd] at hInv
  have hI := inv_takeX hInv hlt
  have hP : rowsAt E Gm' la (ai + 1 + bi) = rowsAt E Gm la (ai + bi) ++ [row E Ch ai] := by
    rw [show ai + 1 + bi = ai + bi + 1 by omega]
    exact pre_snoc (by rw [hG', if_pos (by omega)]) (fun z h1 h2 => by rw [hG', if_neg (by omega)])
  have hYs : rowsAt E Gm' (la + ll + bi) (Y.length - bi) = Y.drop bi := by
    rw [← hYr]
    exact rowsAt_of_row fun z h1 h2 => by rw [hG', if_neg (by omega)]
  refine ⟨⟨?_, by omega, by omega, hXl, hYs, fun z hz => ?_⟩, hXc, fun z h1 h2 => ?_⟩
  · rw [hP, hXd', hYd]; exact hI
  · rw [hG', if_neg (by omega)]; exact hout z hz
  · rw [hG', if_neg (by omega)]; exact hbuf z h1 h2

/-- `mergeInternal` takes `Y`'s next element (`lt(y, buffer2[ai])`): `d` exchanged with row
`la + ll + bi`. -/
theorem mergeAtI_takeY (hM : MergeAt E key P G3 Gm la ll X Y ai bi) (hI : MergeI E P G3 Gm la ll X ai bi)
    (hai : ai < ll) (hbi : bi < Y.length) (hbl : P.b2e ≤ la) (hbb : P.b2s + ll ≤ P.b2e)
    (hlt : ltBy key (row E Gm (la + ll + bi)) (row E Gm (P.b2s + ai)) = true)
    (hG' : ∀ z, row E Gm' z = if z = la + ai + bi then row E Gm (la + ll + bi)
      else if z = la + ll + bi then row E Gm (la + ai + bi) else row E Gm z) :
    MergeAt E key P G3 Gm' la ll X Y ai (bi + 1) ∧ MergeI E P G3 Gm' la ll X ai (bi + 1) := by
  obtain ⟨hInv, -, -, hXl, hYr, hout⟩ := hM
  obtain ⟨hXr, hperm, hbuf⟩ := hI
  have hXd := drop_head (show 0 < ll - ai by omega) hXr
  have hYd := drop_head (by omega) hYr
  rw [hXd, hYd] at hInv
  have hInv' := inv_takeY hInv hlt
  have hP : rowsAt E Gm' la (ai + (bi + 1)) = rowsAt E Gm la (ai + bi) ++ [row E Gm (la + ll + bi)] :=
    pre_snoc (k := ai + bi) (by rw [hG', if_pos (by omega)])
      (fun z h1 h2 => by rw [hG', if_neg (by omega), if_neg (by omega)])
  have hYs : rowsAt E Gm' (la + ll + (bi + 1)) (Y.length - (bi + 1)) = Y.drop (bi + 1) := by
    rw [← y_drop_succ hYr, ← Nat.add_assoc, Nat.sub_sub]
    exact rowsAt_of_row fun z h1 h2 => by rw [hG', if_neg (by omega), if_neg (by omega)]
  have hbufE : ∀ z, z < la → row E Gm' z = row E Gm z := fun z hz => by
    rw [hG', if_neg (by omega), if_neg (by omega)]
  have hXr' : rowsAt E Gm' (P.b2s + ai) (ll - ai) = X.drop ai := by
    rw [← hXr]; exact rowsAt_of_row fun z h1 h2 => hbufE z (by omega)
  have hB0 : rowsAt E Gm' P.b2s ai = rowsAt E Gm P.b2s ai :=
    rowsAt_of_row fun z h1 h2 => hbufE z (by omega)
  have hR : rowsAt E Gm' (la + ai + (bi + 1)) (ll - ai) =
      rowsAt E Gm (la + ai + bi + 1) (ll - ai - 1) ++ [row E Gm (la + ai + bi)] := by
    rw [show ll - ai = (ll - ai - 1) + 1 by omega, rowsAt_add,
      show rowsAt E Gm' (la + ai + (bi + 1) + (ll - ai - 1)) 1 =
        [row E Gm' (la + ai + (bi + 1) + (ll - ai - 1))] by simp [rowsAt],
      hG', if_neg (by omega), if_pos (by omega), show ll - ai - 1 + 1 - 1 = ll - ai - 1 by omega]
    congr 1
    rw [show la + ai + (bi + 1) = la + ai + bi + 1 by omega]
    exact rowsAt_of_row fun z h1 h2 => by rw [hG', if_neg (by omega), if_neg (by omega)]
  have hOld : rowsAt E Gm (la + ai + bi) (ll - ai) =
      row E Gm (la + ai + bi) :: rowsAt E Gm (la + ai + bi + 1) (ll - ai - 1) :=
    rowsAt_cons1 Gm (by omega)
  refine ⟨⟨?_, by omega, by omega, hXl, hYs, fun z hz => ?_⟩, hXr', ?_, fun z h1 h2 => ?_⟩
  · rw [hP, hXd, ← y_drop_succ hYr]; exact hInv'
  · rw [hG', if_neg (by omega), if_neg (by omega)]; exact hout z hz
  · rw [hB0, hR]
    refine List.Perm.trans ?_ hperm
    rw [hOld]
    exact List.Perm.append_left _ (List.perm_append_singleton _ _)
  · rw [hbufE z (by omega)]; exact hbuf z h1 h2

/-- `mergeInternal` takes `X`'s next element (`lt(y, buffer2[ai])` false, or `Y` used up): `d`
exchanged with `buffer2[ai]`. -/
theorem mergeAtI_takeX (hM : MergeAt E key P G3 Gm la ll X Y ai bi) (hI : MergeI E P G3 Gm la ll X ai bi)
    (hai : ai < ll) (hbi : bi < Y.length) (hbl : P.b2e ≤ la) (hbb : P.b2s + ll ≤ P.b2e)
    (hlt : ltBy key (row E Gm (la + ll + bi)) (row E Gm (P.b2s + ai)) = false)
    (hG' : ∀ z, row E Gm' z = if z = la + ai + bi then row E Gm (P.b2s + ai)
      else if z = P.b2s + ai then row E Gm (la + ai + bi) else row E Gm z) :
    MergeAt E key P G3 Gm' la ll X Y (ai + 1) bi ∧ MergeI E P G3 Gm' la ll X (ai + 1) bi := by
  obtain ⟨hInv, -, -, hXl, hYr, hout⟩ := hM
  obtain ⟨hXr, hperm, hbuf⟩ := hI
  have hXd := drop_head (show 0 < ll - ai by omega) hXr
  have hYd := drop_head (by omega) hYr
  rw [hXd, hYd] at hInv
  have hInv' := inv_takeX hInv hlt
  have hP : rowsAt E Gm' la (ai + 1 + bi) = rowsAt E Gm la (ai + bi) ++ [row E Gm (P.b2s + ai)] := by
    rw [show ai + 1 + bi = ai + bi + 1 by omega]
    exact pre_snoc (by rw [hG', if_pos (by omega)])
      (fun z h1 h2 => by rw [hG', if_neg (by omega), if_neg (by omega)])
  have hYs : rowsAt E Gm' (la + ll + bi) (Y.length - bi) = Y.drop bi := by
    rw [← hYr]
    exact rowsAt_of_row fun z h1 h2 => by rw [hG', if_neg (by omega), if_neg (by omega)]
  have hXr' : rowsAt E Gm' (P.b2s + (ai + 1)) (ll - (ai + 1)) = X.drop (ai + 1) := by
    rw [← y_drop_succ hXr, show P.b2s + (ai + 1) = P.b2s + ai + 1 by omega, Nat.sub_sub]
    exact rowsAt_of_row fun z h1 h2 => by rw [hG', if_neg (by omega), if_neg (by omega)]
  have hB0 : rowsAt E Gm' P.b2s (ai + 1) = rowsAt E Gm P.b2s ai ++ [row E Gm (la + ai + bi)] :=
    pre_snoc (la := P.b2s) (by rw [hG', if_neg (by omega), if_pos rfl])
      (fun z h1 h2 => by rw [hG', if_neg (by omega), if_neg (by omega)])
  have hR : rowsAt E Gm' (la + (ai + 1) + bi) (ll - (ai + 1)) =
      rowsAt E Gm (la + ai + bi + 1) (ll - ai - 1) := by
    rw [show la + (ai + 1) + bi = la + ai + bi + 1 by omega, Nat.sub_sub]
    exact rowsAt_of_row fun z h1 h2 => by rw [hG', if_neg (by omega), if_neg (by omega)]
  have hOld : rowsAt E Gm (la + ai + bi) (ll - ai) =
      row E Gm (la + ai + bi) :: rowsAt E Gm (la + ai + bi + 1) (ll - ai - 1) :=
    rowsAt_cons1 Gm (by omega)
  refine ⟨⟨?_, by omega, by omega, hXl, hYs, fun z hz => ?_⟩, hXr', ?_, fun z h1 h2 => ?_⟩
  · rw [hP, ← y_drop_succ hXr, hYd]; exact hInv'
  · rw [hG', if_neg (by omega), if_neg (by omega)]; exact hout z hz
  · rw [hB0, hR]
    refine List.Perm.trans ?_ hperm
    rw [hOld, List.append_assoc]
    exact List.Perm.append_left _ List.perm_middle.symm
  · rw [hG', if_neg (by omega), if_neg (by omega)]; exact hbuf z h1 h2

/-- `X` used up (`ai = ll`): the B elements left are in place, `[la, la + ll + |Y|)` is a merge. -/
theorem mergeAt_doneX (hM : MergeAt E key P G3 Gm la ll X Y ll bi) :
    MergeOf key X Y (rowsAt E Gm la (ll + Y.length)) := by
  obtain ⟨hInv, -, hbi, hXl, hYr, -⟩ := hM
  have hX0 : X.drop ll = [] := List.drop_eq_nil_of_le (by omega)
  rw [hX0] at hInv
  have hB := hInv.2.2.2.1
  have := inv_fin hInv (Z := Y.drop bi) ⟨by simp, hB⟩
  rw [← hYr, show la + ll + bi = la + (ll + bi) by omega, ← rowsAt_add,
    show ll + bi + (Y.length - bi) = ll + Y.length by omega] at this
  exact this

/-- `Y` used up (`bi = |Y|`): with `X`'s rest written at `d = la + ai + |Y|` (rows below `d`
kept), `[la, la + ll + |Y|)` of the new items `G'` is a merge. -/
theorem mergeAt_doneY {G' : Nat → Nat → Byte} (hM : MergeAt E key P G3 Gm la ll X Y ai Y.length)
    (hlo : ∀ z, la ≤ z → z < la + ai + Y.length → row E G' z = row E Gm z)
    (hX : rowsAt E G' (la + ai + Y.length) (ll - ai) = X.drop ai) :
    MergeOf key X Y (rowsAt E G' la (ll + Y.length)) := by
  obtain ⟨hInv, hai, -, hXl, -, -⟩ := hM
  have hY0 : Y.drop Y.length = [] := List.drop_eq_nil_of_le (by omega)
  rw [hY0] at hInv
  have hA := hInv.2.2.1
  have := inv_fin hInv (Z := X.drop ai) ⟨by simp, hA⟩
  rw [← hX, show rowsAt E Gm la (ai + Y.length) = rowsAt E G' la (ai + Y.length) from
    (rowsAt_of_row fun z h1 h2 => (hlo z h1 (by omega)).symm),
    show la + ai + Y.length = la + (ai + Y.length) by omega, ← rowsAt_add,
    show ai + Y.length + (ll - ai) = ll + Y.length by omega] at this
  exact this

end

end ZesuExec.Fn.SortBlock
