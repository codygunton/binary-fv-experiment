import ZesuExec.Fn.SortBlock.Model

/-!
# `std.sort.block.block`: the sorting networks of 4–8 items (programme plan S28)

For a range of 4 to 8 items, `block` (`std/sort/block.zig`, Zig 0.16, `switch (range.length())`)
runs a fixed list of `swap(T, items, &order, x, y, …)` calls. `swap` (block.zig, `fn swap`)
exchanges `items[x]` and `items[y]` (and `order[x]`, `order[y]`) when `items[y]` is below
`items[x]`, or the two are equal by `lessThan` and `order[x] > order[y]`. `order[i]` starts as
`i`, so the test reads on the original index of each element as `ltc` below: key first, index on
ties.

The model of one `swap` is `cx` (the values as a function `Nat → α` of the position), of the
whole list of calls `runNet`, and the five lists `network n`. The machine proof follows the
items through a run of `runNet (ltc kf) (network n) id`: the value at a position is the original
index of the element there.

Proved here:
- `runNet_take_succ`, `runNet_out`: one step of the list, positions no pair touches.
- `reach`, `runNet_mem_reach`: a list, computed by `decide`, of the original indices a position
  can hold after a prefix of a network.
- `runNet_perm`, `runNet_lt_n`, `runNet_inj`: the output is a permutation of the input.
- `network_sorts`: for a strict total order `lt` (`LinOn`) the output of `network n` is sorted.
  The proof is the 0-1 principle: a `swap` commutes with the map `a ↦ !lt a c` to `Bool`
  (`cx_map`), and each `network n` sorts all `2^n` inputs of `Bool`s (`netChk`, by `decide`).
- `network_sorted_keys`: the corollary for `ltc kf` and the keys `kf`.
-/

namespace ZesuExec.Fn.SortBlock
open ZesuExec ZesuExec.Fn.MergeInPlace

/-- Exchange positions `x` and `y` of `v`. -/
def xch {α : Type} (x y : Nat) (v : Nat → α) : Nat → α :=
  fun p => if p = x then v y else if p = y then v x else v p
/-- `swap(x, y)` of block.zig: exchange when `v y` is below `v x`. -/
def cx {α : Type} (lt : α → α → Bool) (v : Nat → α) (p : Nat × Nat) : Nat → α :=
  if lt (v p.2) (v p.1) then xch p.1 p.2 v else v
/-- The `swap` calls `ps` in order. -/
def runNet {α : Type} (lt : α → α → Bool) (ps : List (Nat × Nat)) (v : Nat → α) : Nat → α :=
  ps.foldl (cx lt) v
/-- The sorting networks of `block` (block.zig, `switch (range.length())`), pairs in source order. -/
def network : Nat → List (Nat × Nat)
  | 4 => [(0,1),(2,3),(0,2),(1,3),(1,2)]
  | 5 => [(0,1),(3,4),(2,4),(2,3),(1,4),(0,3),(0,2),(1,3),(1,2)]
  | 6 => [(1,2),(4,5),(0,2),(3,5),(0,1),(3,4),(2,5),(0,3),(1,4),(2,4),(1,3),(2,3)]
  | 7 => [(1,2),(3,4),(5,6),(0,2),(3,5),(4,6),(0,1),(4,5),(2,6),(0,4),(1,5),(0,3),(2,5),(1,3),(2,4),(2,3)]
  | 8 => [(0,1),(2,3),(4,5),(6,7),(0,2),(1,3),(4,6),(5,7),(1,2),(5,6),(0,4),(3,7),(1,5),(2,6),(1,4),(3,6),(2,4),(3,5),(3,4)]
  | _ => []
/-- A strict total order on the values satisfying `s`. -/
structure LinOn {α : Type} (lt : α → α → Bool) (s : α → Prop) : Prop where
  irrefl : ∀ a, s a → lt a a = false
  trans : ∀ a b c, s a → s b → s c → lt a b = true → lt b c = true → lt a c = true
  total : ∀ a b, s a → s b → a ≠ b → lt a b = true ∨ lt b a = true
/-- The test of `swap` on original indices: `kf i` is the key of the element that started at
position `i`; ties broken by the index (the `order` array of block.zig). -/
def ltc (kf : Nat → List Byte) (a b : Nat) : Bool :=
  MergeInPlace.lexLt (kf a) (kf b) || (decide (a < b) && !MergeInPlace.lexLt (kf b) (kf a))

/-! ## One `swap` and a run of them -/

section
variable {α : Type}

theorem runNet_cons (lt : α → α → Bool) (q : Nat × Nat) (ps : List (Nat × Nat)) (v : Nat → α) :
    runNet lt (q :: ps) v = runNet lt ps (cx lt v q) := rfl

theorem runNet_append (lt : α → α → Bool) (ps qs : List (Nat × Nat)) (v : Nat → α) :
    runNet lt (ps ++ qs) v = runNet lt qs (runNet lt ps v) := List.foldl_append

theorem runNet_take_succ (lt : α → α → Bool) (ps : List (Nat × Nat)) (v : Nat → α) {j : Nat}
    (hj : j < ps.length) : runNet lt (ps.take (j+1)) v = cx lt (runNet lt (ps.take j) v) ps[j] := by
  rw [List.take_add_one, runNet_append, List.getElem?_eq_getElem hj]; rfl

/-- `xch` moves values: position `p` gets the value of position `xch x y id p`. -/
theorem xch_eq (x y : Nat) (v : Nat → α) (p : Nat) : xch x y v p = v (xch x y id p) := by
  unfold xch
  by_cases h1 : p = x
  · simp [h1]
  · by_cases h2 : p = y
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem xch_id_invol (x y p : Nat) : xch x y id (xch x y id p) = p := by
  unfold xch; by_cases h1 : p = x <;> by_cases h2 : p = y <;> simp [h1, h2] <;> omega

theorem xch_id_lt {x y n p : Nat} (hx : x < n) (hy : y < n) (hp : p < n) : xch x y id p < n := by
  simp only [xch, id]
  split
  · exact hy
  · split
    · exact hx
    · exact hp

theorem cx_cases (lt : α → α → Bool) (v : Nat → α) (q : Nat × Nat) :
    cx lt v q = v ∨ cx lt v q = xch q.1 q.2 v := by
  unfold cx; split <;> simp

theorem runNet_out (lt : α → α → Bool) (ps : List (Nat × Nat)) (v : Nat → α) {p : Nat}
    (hp : ∀ q ∈ ps, q.1 ≠ p ∧ q.2 ≠ p) : runNet lt ps v p = v p := by
  induction ps generalizing v with
  | nil => rfl
  | cons q ps ih =>
    rw [runNet_cons, ih _ (fun r hr => hp r (List.mem_cons_of_mem _ hr))]
    have h := hp q List.mem_cons_self
    rcases cx_cases lt v q with e | e <;> rw [e]
    simp [xch, Ne.symm h.1, Ne.symm h.2]

/-- A property of the values at the positions below `n` survives a run of pairs below `n`. -/
theorem runNet_pres (lt : α → α → Bool) (P : α → Prop) {n : Nat} (ps : List (Nat × Nat))
    (hps : ∀ q ∈ ps, q.1 < n ∧ q.2 < n) (v : Nat → α) (hv : ∀ p < n, P (v p)) :
    ∀ p < n, P (runNet lt ps v p) := by
  induction ps generalizing v with
  | nil => exact hv
  | cons q ps ih =>
    rw [runNet_cons]
    refine ih (fun r hr => hps r (List.mem_cons_of_mem _ hr)) _ ?_
    intro p hp
    have hq := hps q List.mem_cons_self
    rcases cx_cases lt v q with e | e <;> rw [e]
    · exact hv p hp
    · rw [xch_eq]; exact hv _ (xch_id_lt hq.1 hq.2 hp)

/-- The values at positions below `n` depend only on the input below `n`. -/
theorem runNet_congr (lt : α → α → Bool) {n : Nat} (ps : List (Nat × Nat))
    (hps : ∀ q ∈ ps, q.1 < n ∧ q.2 < n) (v v' : Nat → α) (hv : ∀ p < n, v p = v' p) :
    ∀ p < n, runNet lt ps v p = runNet lt ps v' p := by
  induction ps generalizing v v' with
  | nil => exact hv
  | cons q ps ih =>
    rw [runNet_cons, runNet_cons]
    refine ih (fun r hr => hps r (List.mem_cons_of_mem _ hr)) _ _ ?_
    intro p hp
    have hq := hps q List.mem_cons_self
    unfold cx
    rw [hv _ hq.1, hv _ hq.2]
    split
    · rw [xch_eq _ _ v, xch_eq _ _ v']; exact hv _ (xch_id_lt hq.1 hq.2 hp)
    · exact hv p hp

end

/-! ## `reach`: where a value can come from -/

/-- One pair, processed backwards: if `x` or `y` is among the positions that can reach the target,
both are. -/
def reachStep (q : Nat × Nat) (S : List Nat) : List Nat :=
  if q.1 ∈ S ∨ q.2 ∈ S then (S.insert q.2).insert q.1 else S

/-- The original positions whose value can be at position `p` after the pairs `ps`: the pairs
are processed from the last one back; each pair touching the set adds both of its positions. -/
def reach (ps : List (Nat × Nat)) (p : Nat) : List Nat :=
  ps.foldr reachStep [p]

theorem mem_reachStep {q : Nat × Nat} {S : List Nat} {a : Nat} (h : a ∈ S) : a ∈ reachStep q S := by
  unfold reachStep; split <;> simp [List.mem_insert_iff, h]

theorem mem_reachStep_pair {q : Nat × Nat} {S : List Nat} (h : q.1 ∈ S ∨ q.2 ∈ S) :
    q.1 ∈ reachStep q S ∧ q.2 ∈ reachStep q S := by
  unfold reachStep; rw [if_pos h]; simp [List.mem_insert_iff]

theorem runNet_reach {α : Type} (lt : α → α → Bool) (ps : List (Nat × Nat)) (p : Nat) :
    ∀ v : Nat → α, ∃ j ∈ reach ps p, runNet lt ps v p = v j := by
  induction ps with
  | nil => intro v; exact ⟨p, by simp [reach], rfl⟩
  | cons q ps ih =>
    intro v
    obtain ⟨j, hj, e⟩ := ih (cx lt v q)
    have hr : reach (q :: ps) p = reachStep q (reach ps p) := rfl
    rw [runNet_cons, e, hr]
    rcases cx_cases lt v q with c | c <;> rw [c]
    · exact ⟨j, mem_reachStep hj, rfl⟩
    · unfold xch
      by_cases h1 : j = q.1
      · subst h1; exact ⟨q.2, (mem_reachStep_pair (.inl hj)).2, by simp⟩
      · by_cases h2 : j = q.2
        · subst h2; exact ⟨q.1, (mem_reachStep_pair (.inr hj)).1, by simp [h1]⟩
        · exact ⟨j, mem_reachStep hj, by simp [h1, h2]⟩

theorem runNet_mem_reach (lt : Nat → Nat → Bool) (ps : List (Nat × Nat)) (p : Nat) :
    runNet lt ps id p ∈ reach ps p := by
  obtain ⟨j, hj, e⟩ := runNet_reach lt ps p id
  rw [e]; exact hj

example : reach (network 8 |>.take 10) 3 = [0, 2, 1, 3] := by decide

/-! ## The output is a permutation of the input -/

theorem perm_range_map_invol {n : Nat} (σ : Nat → Nat) (hlt : ∀ p < n, σ p < n)
    (hinv : ∀ p < n, σ (σ p) = p) : ((List.range n).map σ).Perm (List.range n) := by
  have hnd : ((List.range n).map σ).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro a b ha hb hab e
    apply hab
    rw [List.mem_range] at ha hb
    rw [← hinv a ha, ← hinv b hb, e]
  rw [List.perm_iff_count]
  intro a
  rw [hnd.count, List.nodup_range.count]
  congr 1
  simp only [List.mem_map, List.mem_range, eq_iff_iff]
  constructor
  · rintro ⟨b, hb, rfl⟩; exact hlt b hb
  · intro ha; exact ⟨σ a, hlt a ha, hinv a ha⟩

theorem runNet_perm {α : Type} (lt : α → α → Bool) (ps : List (Nat × Nat)) (n : Nat)
    (hps : ∀ q ∈ ps, q.1 < n ∧ q.2 < n) (v : Nat → α) :
    ((List.range n).map (runNet lt ps v)).Perm ((List.range n).map v) := by
  induction ps generalizing v with
  | nil => exact List.Perm.refl _
  | cons q ps ih =>
    rw [runNet_cons]
    refine (ih (fun r hr => hps r (List.mem_cons_of_mem _ hr)) _).trans ?_
    have hq := hps q List.mem_cons_self
    rcases cx_cases lt v q with e | e <;> rw [e]
    have : (List.range n).map (xch q.1 q.2 v)
        = ((List.range n).map (xch q.1 q.2 id)).map v := by
      rw [List.map_map]; congr 1; funext p; exact xch_eq _ _ _ _
    rw [this]
    exact (perm_range_map_invol _ (fun p hp => xch_id_lt hq.1 hq.2 hp)
      (fun p _ => xch_id_invol _ _ p)).map v

/-- For `v = id`: the positions below `n` hold indices below `n`, pairwise distinct. -/
theorem runNet_bij (lt : Nat → Nat → Bool) (ps : List (Nat × Nat)) (n : Nat)
    (hps : ∀ q ∈ ps, q.1 < n ∧ q.2 < n) (v : Nat → Nat) (hlt : ∀ p < n, v p < n)
    (hinj : ∀ p q, p < n → q < n → v p = v q → p = q) :
    (∀ p < n, runNet lt ps v p < n) ∧
      ∀ p q, p < n → q < n → runNet lt ps v p = runNet lt ps v q → p = q := by
  induction ps generalizing v with
  | nil => exact ⟨hlt, hinj⟩
  | cons q ps ih =>
    rw [runNet_cons]
    have hq := hps q List.mem_cons_self
    refine ih (fun r hr => hps r (List.mem_cons_of_mem _ hr)) _ ?_ ?_ <;>
      rcases cx_cases lt v q with e | e <;> rw [e]
    · exact hlt
    · intro p hp; rw [xch_eq]; exact hlt _ (xch_id_lt hq.1 hq.2 hp)
    · exact hinj
    · intro a b ha hb h
      rw [xch_eq _ _ v a, xch_eq _ _ v b] at h
      have := hinj _ _ (xch_id_lt hq.1 hq.2 ha) (xch_id_lt hq.1 hq.2 hb) h
      rw [← xch_id_invol q.1 q.2 a, ← xch_id_invol q.1 q.2 b, this]

theorem runNet_lt_n (lt : Nat → Nat → Bool) (ps : List (Nat × Nat)) (n : Nat)
    (hps : ∀ q ∈ ps, q.1 < n ∧ q.2 < n) : ∀ p < n, runNet lt ps id p < n :=
  (runNet_bij lt ps n hps id (fun _ h => h) (fun _ _ _ _ h => h)).1

theorem runNet_inj (lt : Nat → Nat → Bool) (ps : List (Nat × Nat)) (n : Nat)
    (hps : ∀ q ∈ ps, q.1 < n ∧ q.2 < n) :
    ∀ p q, p < n → q < n → runNet lt ps id p = runNet lt ps id q → p = q :=
  (runNet_bij lt ps n hps id (fun _ h => h) (fun _ _ _ _ h => h)).2

theorem network_bounds (n : Nat) : ∀ q ∈ network n, q.1 < n ∧ q.2 < n := by
  match n with
  | 4 | 5 | 6 | 7 | 8 => decide
  | 0 | 1 | 2 | 3 => simp [network]
  | _ + 9 => simp [network]

/-- Each pair of a network is in increasing order. -/
theorem network_lt (n : Nat) : ∀ q ∈ network n, q.1 < q.2 := by
  match n with
  | 4 | 5 | 6 | 7 | 8 => decide
  | 0 | 1 | 2 | 3 => simp [network]
  | _ + 9 => simp [network]

/-! ## `ltc` is a strict total order -/

theorem ltc_iff (kf : Nat → List Byte) (a b : Nat) :
    ltc kf a b = true ↔ lexLt (kf a) (kf b) = true ∨ (kf a = kf b ∧ a < b) := by
  unfold ltc
  constructor
  · intro h
    cases h1 : lexLt (kf a) (kf b)
    · rw [h1] at h
      simp only [Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      rcases lexLt_total (kf a) (kf b) with h2 | h2 | h2
      · rw [h1] at h2; exact absurd h2 (by simp)
      · exact .inr ⟨h2, h.1⟩
      · rw [h.2] at h2; exact absurd h2 (by simp)
    · exact .inl rfl
  · rintro (h | ⟨h1, h2⟩)
    · rw [h]; rfl
    · rw [h1, lexLt_irrefl]; simp [h2]

theorem ltc_lin (kf : Nat → List Byte) : LinOn (ltc kf) (fun _ => True) where
  irrefl a _ := by simp [ltc, lexLt_irrefl]
  trans a b c _ _ _ h1 h2 := by
    rw [ltc_iff] at *
    rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
    · exact .inl (lexLt_trans h1 h2)
    · rw [← e2]; exact .inl h1
    · rw [e1]; exact .inl h2
    · exact .inr ⟨e1.trans e2, by omega⟩
  total a b _ _ hab := by
    rw [ltc_iff, ltc_iff]
    rcases lexLt_total (kf a) (kf b) with h | h | h
    · exact .inl (.inl h)
    · rcases Nat.lt_or_gt_of_ne hab with h' | h'
      · exact .inl (.inr ⟨h, h'⟩)
      · exact .inr (.inr ⟨h.symm, h'⟩)
    · exact .inr (.inl h)

/-! ## The networks sort (the 0-1 principle) -/

/-- The order of `Bool`: `false` below `true`. -/
def ltB (a b : Bool) : Bool := !a && b

/-- All lists of `n` `Bool`s. -/
def allBools : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBools n).flatMap fun l => [l ++ [false], l ++ [true]]

/-- No `true` before a `false` among the positions below `n`. -/
def boolSorted (n : Nat) (w : Nat → Bool) : Bool :=
  (List.range n).all fun p => (List.range n).all fun q => !(decide (p < q) && w p && !w q)

/-- `network n` sorts every input of `n` `Bool`s. -/
def netChk (n : Nat) : Bool :=
  (allBools n).all fun l => boolSorted n (runNet ltB (network n) fun i => l.getD i false)

theorem netChk_all : ∀ n ∈ [4, 5, 6, 7, 8], netChk n = true := by decide +kernel

theorem mem_allBools (b : Nat → Bool) : ∀ n, (List.range n).map b ∈ allBools n
  | 0 => by simp [allBools]
  | n + 1 => by
    rw [List.range_succ, List.map_append, allBools, List.mem_flatMap]
    refine ⟨_, mem_allBools b n, ?_⟩
    cases b n <;> simp

theorem boolSorted_spec {n : Nat} {w : Nat → Bool} (h : boolSorted n w = true) {p q : Nat}
    (hpq : p < q) (hq : q < n) : ¬(w p = true ∧ w q = false) := by
  unfold boolSorted at h
  rw [List.all_eq_true] at h
  have := h p (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at this
  have := this q (List.mem_range.mpr hq)
  intro ⟨h1, h2⟩
  simp [h1, h2, hpq] at this

theorem network_sorts_bool {n : Nat} (hn4 : 4 ≤ n) (hn8 : n ≤ 8) (b : Nat → Bool) {p q : Nat}
    (hpq : p < q) (hq : q < n) :
    ¬(runNet ltB (network n) b p = true ∧ runNet ltB (network n) b q = false) := by
  have hc : netChk n = true := netChk_all n (by simp; omega)
  unfold netChk at hc
  rw [List.all_eq_true] at hc
  have hs := hc _ (mem_allBools b n)
  have hg : ∀ i < n, ((List.range n).map b).getD i false = b i := by
    intro i hi; simp [List.getD_eq_getElem?_getD, List.getElem?_range hi]
  have e := runNet_congr ltB (network n) (network_bounds n) _ _ hg
  rw [← e p (by omega), ← e q hq]
  exact boolSorted_spec hs hpq hq

section
variable {α : Type} {lt : α → α → Bool} {s : α → Prop}

/-- A `swap` commutes with a map `f` to `Bool` that keeps the order of `lt` on `s`. -/
theorem cx_map (hlin : LinOn lt s) (f : α → Bool)
    (hf : ∀ a b, s a → s b → lt a b = true → ¬(f a = true ∧ f b = false))
    (w : Nat → α) (q : Nat × Nat) (h1 : s (w q.1)) (h2 : s (w q.2)) :
    (fun i => f (cx lt w q i)) = cx ltB (fun i => f (w i)) q := by
  funext i
  unfold cx
  by_cases hl : lt (w q.2) (w q.1) = true
  · rw [if_pos hl]
    have hm := hf _ _ h2 h1 hl
    by_cases hb : ltB (f (w q.2)) (f (w q.1)) = true
    · rw [if_pos hb]; unfold xch
      by_cases a : i = q.1 <;> by_cases b : i = q.2 <;> simp [a, b, apply_ite f]
    · rw [if_neg hb]
      have he : f (w q.2) = f (w q.1) := by
        revert hm hb; unfold ltB; cases f (w q.2) <;> cases f (w q.1) <;> simp
      unfold xch; split
      · subst i; exact he
      · split
        · subst i; exact he.symm
        · rfl
  · rw [if_neg hl]
    have hb : ltB (f (w q.2)) (f (w q.1)) = false := by
      by_cases he : w q.1 = w q.2
      · rw [he]; unfold ltB; cases f (w q.2) <;> rfl
      · rcases hlin.total _ _ h1 h2 he with h | h
        · have hm := hf _ _ h1 h2 h
          revert hm; unfold ltB; cases f (w q.2) <;> cases f (w q.1) <;> simp
        · exact absurd h hl
    rw [if_neg (by rw [hb]; simp)]

theorem runNet_map (hlin : LinOn lt s) (f : α → Bool)
    (hf : ∀ a b, s a → s b → lt a b = true → ¬(f a = true ∧ f b = false)) {n : Nat}
    (ps : List (Nat × Nat)) (hps : ∀ q ∈ ps, q.1 < n ∧ q.2 < n)
    (w : Nat → α) (hw : ∀ p < n, s (w p)) :
    (fun i => f (runNet lt ps w i)) = runNet ltB ps (fun i => f (w i)) := by
  induction ps generalizing w with
  | nil => rfl
  | cons q ps ih =>
    have hq := hps q List.mem_cons_self
    have hps' : ∀ r ∈ ps, r.1 < n ∧ r.2 < n := fun r hr => hps r (List.mem_cons_of_mem _ hr)
    rw [runNet_cons, runNet_cons,
      ih hps' (cx lt w q) (runNet_pres lt s [q] (by simpa using hq) w hw),
      cx_map hlin f hf w q (hw _ hq.1) (hw _ hq.2)]

set_option linter.unusedVariables false in
/-- **The networks sort**: no output position above a later one. The injectivity hypothesis
`hinj` is not needed by this proof (equal values are handled in `cx_map`). -/
theorem network_sorts (hlin : LinOn lt s) {n : Nat} (hn4 : 4 ≤ n) (hn8 : n ≤ 8) (v : Nat → α)
    (hs : ∀ p < n, s (v p)) (hinj : ∀ p q, p < n → q < n → v p = v q → p = q) :
    ∀ p q, p < q → q < n →
      lt (runNet lt (network n) v q) (runNet lt (network n) v p) = false := by
  intro p q hpq hqn
  have hout := runNet_pres lt s (network n) (network_bounds n) v hs
  cases hl : lt (runNet lt (network n) v q) (runNet lt (network n) v p)
  · rfl
  exfalso
  let c := runNet lt (network n) v p
  have hc : s c := hout p (by omega)
  let f : α → Bool := fun a => !lt a c
  have hf : ∀ a b, s a → s b → lt a b = true → ¬(f a = true ∧ f b = false) := by
    intro a b ha hb hab ⟨h1, h2⟩
    simp only [f, Bool.not_eq_true', Bool.not_eq_false'] at h1 h2
    rw [hlin.trans a b c ha hb hc hab h2] at h1
    exact absurd h1 (by simp)
  have hm := congrFun (runNet_map hlin f hf (network n) (network_bounds n) v hs)
  apply network_sorts_bool hn4 hn8 (fun i => f (v i)) hpq hqn
  rw [← hm p, ← hm q]
  simp only [f]
  refine ⟨?_, ?_⟩
  · rw [hlin.irrefl c hc]; rfl
  · rw [hl]; rfl

end

/-- **The corollary for the machine proof**: after `network n` with the `swap` test `ltc kf`
on original indices, no later position has a key below an earlier one. -/
theorem network_sorted_keys (kf : Nat → List Byte) {n : Nat} (hn4 : 4 ≤ n) (hn8 : n ≤ 8) :
    ∀ p q, p < q → q < n →
      MergeInPlace.lexLt (kf (runNet (ltc kf) (network n) id q))
        (kf (runNet (ltc kf) (network n) id p)) = false := by
  intro p q hpq hqn
  have h := network_sorts (ltc_lin kf) hn4 hn8 id (fun _ _ => trivial)
    (fun _ _ _ _ h => h) p q hpq hqn
  unfold ltc at h
  rw [Bool.or_eq_false_iff] at h
  exact h.1

end ZesuExec.Fn.SortBlock
