import ZesuExec.Fn.SortBlock.C10553.QwLib

/-!
# `sort.block.block__anon_10553`: the 4-way cache branch's model steps (programme plan S28)

* Two sorted runs `X`, `Y` merged by copies: reversed (`merge_rot`: `lt(Y.last, X.first)`), in
  order (`merge_keep`: not `lt(Y.first, X.last)`).
* `mergeInto` one element at a time (`inv_takeB`, `inv_takeA`) and its last copy (`inv_done`).
* Rows: of a quad's ranges (`qr_split`, `quad_rows`), of a copy into a slice (`rowsAt_cpy_snoc`,
  `rowsAt_cpy_app`).
* The quad: merged (`quad_done`), already in order (`quad_keep`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy Sorted Inv MergeOf inv_first inv_last inv_done inv_init)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

/-! ## Two sorted runs -/

section
variable {α : Type} {key : α → List Byte}

/-- `lt(Y.last, X.first)`: `Y ++ X` merges `X` and `Y`. -/
theorem merge_rot {X Y : List α} {x0 yl : α} (hX : Sorted key (x0 :: X)) (hY : Sorted key (Y ++ [yl]))
    (h : ltBy key yl x0 = true) : MergeOf key (x0 :: X) (Y ++ [yl]) ((Y ++ [yl]) ++ x0 :: X) :=
  ⟨List.perm_append_comm, (pair_rot hX hY (pair_rot_all hX hY h)).2⟩

/-- Not `lt(Y.first, X.last)`: `X ++ Y` merges `X` and `Y`. -/
theorem merge_keep {X Y : List α} {xl y0 : α} (hX : Sorted key (X ++ [xl])) (hY : Sorted key (y0 :: Y))
    (h : ltBy key y0 xl = false) : MergeOf key (X ++ [xl]) (y0 :: Y) ((X ++ [xl]) ++ y0 :: Y) :=
  ⟨List.Perm.refl _, pair_keep hX hY (pair_keep_all hX hY h)⟩

/-- `mergeInto` takes `Y`'s next element (below `X`'s next). -/
theorem inv_takeB {X Y P A B : List α} {x y : α} (h : Inv key X Y P (x :: A) (y :: B))
    (hlt : ltBy key y x = true) : Inv key X Y (P ++ [y]) (x :: A) B :=
  inv_first (B₁ := [y]) (by simpa using h) (by simp [hlt])

/-- `mergeInto` takes `X`'s next element (`Y`'s next not below it). -/
theorem inv_takeA {X Y P A B : List α} {x y : α} (h : Inv key X Y P (x :: A) (y :: B))
    (hlt : ltBy key y x = false) : Inv key X Y (P ++ [x]) A (y :: B) := by
  have := inv_last (A₁ := []) (A₂ := A) (by simpa using h) (by simp) hlt
  simpa using this

end

/-! ## Rows -/

theorem rowsAt_zero {E : Nat} (G : Nat → Nat → Byte) (a : Nat) : rowsAt E G a 0 = [] := rfl

/-- A copy of one element at `d + k` after `k` rows at `d`. -/
theorem rowsAt_cpy_snoc {E : Nat} (Gd Gs : Nat → Nat → Byte) (d k s : Nat) :
    rowsAt E (cpyG Gd Gs (d + k) s 1) d (k + 1) = rowsAt E Gd d k ++ [row E Gs s] := by
  rw [rowsAt_snoc, rowsAt_cpyG_out _ _ (.inl (Nat.le_refl _)),
    row_cpyG_in _ _ (Nat.le_refl _) (by omega), Nat.sub_self, Nat.add_zero]

/-- A copy of `n` elements at `d + k` after `k` rows at `d`. -/
theorem rowsAt_cpy_app {E : Nat} (Gd Gs : Nat → Nat → Byte) (d k s n : Nat) :
    rowsAt E (cpyG Gd Gs (d + k) s n) d (k + n) = rowsAt E Gd d k ++ rowsAt E Gs s n := by
  rw [rowsAt_add, rowsAt_cpyG_out _ _ (.inl (Nat.le_refl _)),
    rowsAt_cpyG_in _ _ (Nat.le_refl _) (Nat.le_refl _), Nat.sub_self, Nat.add_zero]

/-- The first row and the rest. -/
theorem rowsAt_head {E : Nat} (G : Nat → Nat → Byte) {a n : Nat} (hn : 0 < n) :
    rowsAt E G a n = row E G a :: rowsAt E G (a + 1) (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [rowsAt_cons, Nat.add_sub_cancel]

/-- The last row and the rest. -/
theorem rowsAt_last {E : Nat} (G : Nat → Nat → Byte) {a n : Nat} (hn : 0 < n) :
    rowsAt E G a n = rowsAt E G a (n - 1) ++ [row E G (a + n - 1)] := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [rowsAt_snoc, Nat.add_sub_cancel, show a + (k + 1) - 1 = a + k by omega]

section
variable {m : Machine} {g D j : Nat}

/-- The quad's rows: its four ranges. -/
theorem quad_rows (G : Nat → Nat → Byte) (hR : sR m D < D) :
    lvRows cfg.E G (sS m D) (sR m D) D (4 * g) j =
      qr m D g j G 0 ++ qr m D g j G 1 ++ qr m D g j G 2 ++ qr m D g j G 3 := by
  rw [lvRows_four G hR]; rfl

/-- Rows `[a, c)`: `A1 ++ B1`; `[c, e)`: `A2 ++ B2`; `[a, e)`: all four. -/
theorem qr_split (G : Nat → Nat → Byte) (hlv : LvOk m g D) (hq : QwOk m g D) (hj : 4 * j * g < D) :
    rowsAt cfg.E G (qv m D g j 0) (qv m D g j 2 - qv m D g j 0) = qr m D g j G 0 ++ qr m D g j G 1 ∧
    rowsAt cfg.E G (qv m D g j 2) (qv m D g j 4 - qv m D g j 2) = qr m D g j G 2 ++ qr m D g j G 3 ∧
    rowsAt cfg.E G (qv m D g j 0) (qv m D g j 4 - qv m D g j 0) =
      qr m D g j G 0 ++ qr m D g j G 1 ++ (qr m D g j G 2 ++ qr m D g j G 3) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have s1 : ∀ x y z, x ≤ y → y ≤ z →
      rowsAt cfg.E G x (z - x) = rowsAt cfg.E G x (y - x) ++ rowsAt cfg.E G y (z - y) := by
    intro x y z hxy hyz
    rw [show z - x = (y - x) + (z - y) by omega, rowsAt_add, show x + (y - x) = y by omega]
  rw [show qr m D g j G 0 = rowsAt cfg.E G (qv m D g j 0) (qv m D g j 1 - qv m D g j 0) from rfl,
    show qr m D g j G 1 = rowsAt cfg.E G (qv m D g j 1) (qv m D g j 2 - qv m D g j 1) from rfl,
    show qr m D g j G 2 = rowsAt cfg.E G (qv m D g j 2) (qv m D g j 3 - qv m D g j 2) from rfl,
    show qr m D g j G 3 = rowsAt cfg.E G (qv m D g j 3) (qv m D g j 4 - qv m D g j 3) from rfl]
  refine ⟨s1 _ _ _ (by omega) (by omega), s1 _ _ _ (by omega) (by omega), ?_⟩
  rw [s1 _ (qv m D g j 2) _ (by omega) (by omega), s1 (qv m D g j 0) (qv m D g j 1) (qv m D g j 2) (by omega) (by omega),
    s1 (qv m D g j 2) (qv m D g j 3) (qv m D g j 4) (by omega) (by omega)]

/-- The four ranges of the quad are sorted. -/
theorem qr_sorted {Gc : Nat → Nat → Byte} (hinv : QInv cfg (G0 cfg m) (sS m D) (sR m D) D g j Gc)
    (hj4 : (4 * j + 4) * g ≤ D) (k : Nat) (hk : k < 4) : Sorted cfg.key (qr m D g j Gc k) :=
  qinv_quad hinv hj4 k hk

end

/-! ## The quad done -/

section
variable {m : Machine} {g D j : Nat}

/-- Stage 3 merged the halves of the cache into `items[a, e)`: the quad is a sorted permutation of
itself. -/
theorem quad_done {Gc Gm Ch : Nat → Nat → Byte} (hlv : LvOk m g D) (hq : QwOk m g D) (hj : 4 * j * g < D)
    (hinv : QInv cfg (G0 cfg m) (sS m D) (sR m D) D g j Gc)
    (hout : ∀ x o, (x < qv m D g j 0 ∨ qv m D g j 4 ≤ x) → Gm x o = Gc x o)
    (h1 : St1 m D g j Gc Ch) (h2 : St2 m D g j Gc Ch)
    (h3 : MergeOf cfg.key (qC1 m D g j Ch) (qC2 m D g j Ch)
      (rowsAt cfg.E Gm (qv m D g j 0) (qv m D g j 4 - qv m D g j 0))) :
    QInv cfg (G0 cfg m) (sS m D) (sR m D) D g (j + 1) Gm := by
  have hR : sR m D < D := Nat.mod_lt _ hlv.1
  obtain ⟨-, -, -, -, -, -, -, -, -, hj4⟩ := quad_bounds hlv hq hj
  have e4 : ∀ G : Nat → Nat → Byte, lvRows cfg.E G (sS m D) (sR m D) D (4 * g) j =
      rowsAt cfg.E G (qv m D g j 0) (qv m D g j 4 - qv m D g j 0) := fun G => by
    unfold lvRows; rw [lv_four, lv_four, show 4 * (j + 1) = 4 * j + 4 by omega]; rfl
  refine qinv_step hR hinv hj4 (fun x o hx => hout x o (by simpa [qv] using hx)) ⟨?_, ?_⟩
  · rw [e4, e4, (qr_split Gc hlv hq hj).2.2]
    exact h3.1.trans (h1.1.append h2.1)
  · rw [e4]; exact h3.2

/-- `B1 ≤ A2`, `A1 ≤ B1`, `A2 ≤ B2` at their ends: the quad is already sorted. -/
theorem quad_keep {Gc : Nat → Nat → Byte} (hlv : LvOk m g D) (hq : QwOk m g D) (hj : 4 * j * g < D)
    (hinv : QInv cfg (G0 cfg m) (sS m D) (sR m D) D g j Gc)
    (hb : ltR Gc (qv m D g j 1) (qv m D g j 1 - 1) = false)
    (hc : ltR Gc (qv m D g j 2) (qv m D g j 2 - 1) = false)
    (hd : ltR Gc (qv m D g j 3) (qv m D g j 3 - 1) = false) :
    QInv cfg (G0 cfg m) (sS m D) (sR m D) D g (j + 1) Gc := by
  have hR : sR m D < D := Nat.mod_lt _ hlv.1
  obtain ⟨h01, h12, h23, h34, -, -, -, -, -, hj4⟩ := quad_bounds hlv hq hj
  refine qinv_keep hR hinv hj4 ?_
  rw [quad_rows Gc hR]
  have s := qr_sorted hinv hj4
  have q1 : qr m D g j Gc 1 = rowsAt cfg.E Gc (qv m D g j 1) (qv m D g j 2 - qv m D g j 1) := rfl
  have q2 : qr m D g j Gc 2 = rowsAt cfg.E Gc (qv m D g j 2) (qv m D g j 3 - qv m D g j 2) := rfl
  have q3 : qr m D g j Gc 3 = rowsAt cfg.E Gc (qv m D g j 3) (qv m D g j 4 - qv m D g j 3) := rfl
  have q0 : qr m D g j Gc 0 = rowsAt cfg.E Gc (qv m D g j 0) (qv m D g j 1 - qv m D g j 0) := rfl
  -- each junction: a run ending in `items[x-1]`, then the run from `x`
  have join : ∀ (L : List (List Byte)) (x n : Nat), 0 < n →
      Sorted cfg.key (L ++ [row cfg.E Gc (x - 1)]) → Sorted cfg.key (rowsAt cfg.E Gc x n) →
      ltR Gc x (x - 1) = false → Sorted cfg.key (L ++ [row cfg.E Gc (x - 1)] ++ rowsAt cfg.E Gc x n) := by
    intro L x n hn hL hK hlt
    rw [rowsAt_head Gc hn] at hK ⊢
    exact pair_keep hL hK (pair_keep_all hL hK hlt)
  have last : ∀ x y, x < y → rowsAt cfg.E Gc x (y - x) = rowsAt cfg.E Gc x (y - x - 1) ++ [row cfg.E Gc (y - 1)] :=
    fun x y hxy => by rw [rowsAt_last Gc (by omega), show x + (y - x) - 1 = y - 1 by omega]
  have s0 := s 0 (by omega); have s1 := s 1 (by omega); have s2 := s 2 (by omega); have s3 := s 3 (by omega)
  rw [q0] at s0; rw [q1] at s1; rw [q2] at s2; rw [q3] at s3
  rw [q0, q1, q2, q3]
  have a1 := join (rowsAt cfg.E Gc (qv m D g j 0) (qv m D g j 1 - qv m D g j 0 - 1)) (qv m D g j 1)
    (qv m D g j 2 - qv m D g j 1) (by omega)
    (by rw [← last (qv m D g j 0) (qv m D g j 1) (by omega)]; exact s0) s1 hb
  rw [← last (qv m D g j 0) (qv m D g j 1) (by omega)] at a1
  have a2 := join (rowsAt cfg.E Gc (qv m D g j 0) (qv m D g j 1 - qv m D g j 0) ++
    rowsAt cfg.E Gc (qv m D g j 1) (qv m D g j 2 - qv m D g j 1 - 1)) (qv m D g j 2)
    (qv m D g j 3 - qv m D g j 2) (by omega)
    (by rw [List.append_assoc, ← last (qv m D g j 1) (qv m D g j 2) (by omega)]; exact a1) s2 hc
  rw [List.append_assoc _ _ [_], ← last (qv m D g j 1) (qv m D g j 2) (by omega)] at a2
  have a3 := join (rowsAt cfg.E Gc (qv m D g j 0) (qv m D g j 1 - qv m D g j 0) ++
    rowsAt cfg.E Gc (qv m D g j 1) (qv m D g j 2 - qv m D g j 1) ++
    rowsAt cfg.E Gc (qv m D g j 2) (qv m D g j 3 - qv m D g j 2 - 1)) (qv m D g j 3)
    (qv m D g j 4 - qv m D g j 3) (by omega)
    (by rw [List.append_assoc _ _ [_], ← last (qv m D g j 2) (qv m D g j 3) (by omega)]; exact a2) s3 hd
  rw [List.append_assoc _ _ [_], ← last (qv m D g j 2) (qv m D g j 3) (by omega)] at a3
  exact a3

end

end ZesuExec.Fn.SortBlock.C10553
