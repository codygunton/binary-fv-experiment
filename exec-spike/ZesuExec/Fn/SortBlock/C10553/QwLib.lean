import ZesuExec.Fn.SortBlock.C10553.PwLeaves6

/-!
# `sort.block.block__anon_10553`: the 4-way cache branch's library (programme plan S28)

* The quad's geometry: `q4_le` (`4g ≤ D` on a 4-way level), `quad_succ` (one `nextRange`),
  `quad_bounds` (four ranges of `4 … decimal_step + 1` elements inside the items), `quad_next` /
  `quad_last` (the loop's test), `quad_shift` (the next quad starts at this one's end).
* `memcpy` between the items and the frame's cache (`cpy_slices`: the destination slice becomes
  `cpyG`, the source is kept): `cpyIC` (items → cache), `cpyCI` (cache → items), their `Pre`.
* The cache across runs (`cacheQ_keep`) and comparator calls (`cacheQ_call`).
* Rows of a copy (`rowsAt_cpyG_in`, `rowsAt_cpyG_out`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy Sorted Inv MergeOf)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 4000

/-! ## The quad's geometry -/

section
variable {m : Machine} {g D j : Nat}

/-- On a 4-way level the group size is at most a quarter of `D`. -/
theorem q4_le (hlv : LvOk m g D) (hq : QwOk m g D) : 4 * g ≤ D := by
  obtain ⟨hD0, hD4, hD8, hDp, hg0, hgD, hgp⟩ := hlv
  obtain ⟨-, h4⟩ := hq
  have hS : 4 ≤ sS m D := (Nat.le_div_iff_mul_le hD0).2 (by omega)
  have hl : len m = D * sS m D + sR m D := (Nat.div_add_mod _ _).symm
  have hR : sR m D < D := Nat.mod_lt _ hD0
  have hlS : g * sS m D ≤ lS m D g := by
    show g * sS m D ≤ g * sS m D + g * sR m D / D; exact Nat.le_add_right _ _
  rcases Nat.lt_or_ge D (4 * g) with h | h
  · exfalso
    have h2 : 2 * D ≤ 4 * g := by
      rw [hDp, hgp] at h ⊢
      rw [show 4 * 2 ^ Nat.log2 g = 2 ^ (Nat.log2 g + 2) by rw [Nat.pow_add]; omega] at h ⊢
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
      calc 2 * 2 ^ Nat.log2 D = 2 ^ (Nat.log2 D + 1) := by rw [Nat.pow_succ]; omega
        _ ≤ 2 ^ (Nat.log2 g + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 * D * sS m D ≤ 4 * g * sS m D := Nat.mul_le_mul_right _ h2
    have h4' : 4 * g * sS m D = 4 * (g * sS m D) := Nat.mul_assoc _ _ _
    have h5 : 2 * D * sS m D = D * sS m D + D * sS m D := by rw [Nat.mul_assoc]; omega
    have h6 : D * 4 ≤ D * sS m D := Nat.mul_le_mul_left _ hS
    omega
  · exact h

/-- One `nextRange` of the quad: range `4j + k` to `4j + k + 1`. -/
theorem quad_succ (hD : 0 < D) (k : Nat) :
    qv m D g j (k + 1) = qv m D g j k + lS m D g + qf m D g j k ∧
    qn m D g j (k + 1) = (if qn m D g j k + lR m D g < D then qn m D g j k + lR m D g
      else qn m D g j k + lR m D g - D) := by
  have h := lv_succ (S := sS m D) (R := sR m D) hD g (4 * j + k)
  simp only [qv, qn, qf, lS, lR]
  rw [show 4 * j + (k + 1) = 4 * j + k + 1 by omega]
  refine ⟨?_, h.2⟩
  exact h.1

/-- The four ranges of a quad: each `decimal_step` or one more (at least 4), inside the items. -/
theorem quad_bounds (hlv : LvOk m g D) (hq : QwOk m g D) (hj : 4 * j * g < D) :
    qv m D g j 0 + 4 ≤ qv m D g j 1 ∧ qv m D g j 1 + 4 ≤ qv m D g j 2 ∧
    qv m D g j 2 + 4 ≤ qv m D g j 3 ∧ qv m D g j 3 + 4 ≤ qv m D g j 4 ∧ qv m D g j 4 ≤ len m ∧
    qv m D g j 1 ≤ qv m D g j 0 + lS m D g + 1 ∧ qv m D g j 2 ≤ qv m D g j 1 + lS m D g + 1 ∧
    qv m D g j 3 ≤ qv m D g j 2 + lS m D g + 1 ∧ qv m D g j 4 ≤ qv m D g j 3 + lS m D g + 1 ∧
    (4 * j + 4) * g ≤ D := by
  have hD := hlv.1
  have hR : sR m D < D := Nat.mod_lt _ hD
  have hb := lS_bounds hlv
  have hle : (4 * j + 4) * g ≤ D := quad_le hlv.2.2.2.1 hlv.2.2.2.2.2.2 (q4_le hlv hq) hj
  have e0 := (quad_succ (m := m) (g := g) (j := j) hD 0).1
  have e1 := (quad_succ (m := m) (g := g) (j := j) hD 1).1
  have e2 := (quad_succ (m := m) (g := g) (j := j) hD 2).1
  have e3 := (quad_succ (m := m) (g := g) (j := j) hD 3).1
  have f : ∀ k, qf m D g j k ≤ 1 := fun k => by simp only [qf]; split <;> omega
  have f0 := f 0; have f1 := f 1; have f2 := f 2; have f3 := f 3
  have hend : qv m D g j 4 ≤ len m := by
    have := decAt_mono (S := sS m D) hR hle
    rw [decAt_D hR] at this
    have hl : len m = D * sS m D + sR m D := (Nat.div_add_mod _ _).symm
    simp only [qv, lv]; omega
  simp only [show (0 : Nat) + 1 = 1 from rfl, show (1 : Nat) + 1 = 2 from rfl,
    show (2 : Nat) + 1 = 3 from rfl, show (3 : Nat) + 1 = 4 from rfl] at e0 e1 e2 e3
  refine ⟨by omega, by omega, by omega, by omega, hend, by omega, by omega, by omega, by omega, hle⟩

end

/-! ## `memcpy` between two slices -/

/-- Elements `[d, d+n)` of `Gd` replaced by elements `[s, s+n)` of `Gs`. -/
def cpyG (Gd Gs : Nat → Nat → Byte) (d s n : Nat) (e o : Nat) : Byte :=
  if d ≤ e ∧ e < d + n then Gs (s + (e - d)) o else Gd e o

section
variable {mh m'' : Machine}

/-- `memcpy` of `n` elements from slice `(ps, ns)` at `s` into the disjoint slice `(pd, nd)` at
`d`: the destination slice is `cpyG`, the source slice is kept. -/
theorem cpy_slices (hp : ziskMemcpy mh = some m'')
    {pd ps : Word} {nd ns d s n : Nat} {Gd Gs : Nat → Nat → Byte}
    (hd : SliceIs 104 nd pd mh Gd) (hs : SliceIs 104 ns ps mh Gs)
    (h10 : mh.reg 10 = pd + w (104 * d)) (h11 : mh.reg 11 = ps + w (104 * s))
    (h12 : mh.reg 12 = w (104 * n)) (hdn : d + n ≤ nd) (hsn : s + n ≤ ns)
    (hfd : pd.toNat + 104 * nd < 2 ^ 64) (hfs : ps.toNat + 104 * ns < 2 ^ 64)
    (hdisj : pd.toNat + 104 * nd ≤ ps.toNat ∨ ps.toNat + 104 * ns ≤ pd.toNat)
    (hxd : ∀ x, InRange pd (104 * nd) x → ¬ InRange scratch 8 x)
    (hxs : ∀ x, InRange ps (104 * ns) x → ¬ InRange scratch 8 x) :
    SliceIs 104 nd pd m'' (cpyG Gd Gs d s n) ∧ SliceIs 104 ns ps m'' Gs := by
  have h12' : (mh.reg 12).toNat = 104 * n := by rw [h12]; simp only [w, BitVec.toNat_ofNat]; omega
  have hd0 : (mh.reg 10).toNat = pd.toNat + 104 * d := by rw [h10]; exact toNat_add_ofNat (by omega)
  have hs0 : (mh.reg 11).toNat = ps.toNat + 104 * s := by rw [h11]; exact toNat_add_ofNat (by omega)
  have haddr : ∀ {p : Word} {N e o : Nat}, p.toNat + 104 * N < 2 ^ 64 → e < N → o < 104 →
      (p + w (104 * e + o)).toNat = p.toNat + (104 * e + o) := fun {p N e o} hf he ho =>
    toNat_add_ofNat (by have : 104 * (e + 1) ≤ 104 * _ := Nat.mul_le_mul_left 104 he; omega)
  have hinR : ∀ {p : Word} {N e o : Nat}, p.toNat + 104 * N < 2 ^ 64 → e < N → o < 104 →
      InRange p (104 * N) (p + w (104 * e + o)) := fun {p N e o} hf he ho => by
    unfold InRange; rw [haddr hf he ho]
    have : 104 * (e + 1) ≤ 104 * _ := Nat.mul_le_mul_left 104 he; omega
  constructor
  · intro e he o ho
    unfold cpyG
    by_cases hin : d ≤ e ∧ e < d + n
    · rw [if_pos hin]
      have hi : 104 * (e - d) + o < 104 * n := by
        have : 104 * (e - d + 1) ≤ 104 * n := Nat.mul_le_mul_left 104 (by omega)
        omega
      have ha : pd + w (104 * e + o) = mh.reg 10 + w (104 * (e - d) + o) := by
        rw [h10, add_w_add, show 104 * d + (104 * (e - d) + o) = 104 * e + o by
          rw [← Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' hin.1]]
      have hb : mh.reg 11 + w (104 * (e - d) + o) = ps + w (104 * (s + (e - d)) + o) := by
        rw [h11, add_w_add, Nat.mul_add, Nat.add_assoc]
      have hse : s + (e - d) < ns := by omega
      have hne : mh.reg 10 ≠ mh.reg 11 := fun heq => by
        have := congrArg BitVec.toNat heq
        rw [hd0, hs0] at this
        have : 104 * (d + 1) ≤ 104 * nd := Nat.mul_le_mul_left 104 (by omega)
        have : 104 * (s + 1) ≤ 104 * ns := Nat.mul_le_mul_left 104 (by omega)
        omega
      rw [ha, memcpy_dst hp (by rw [h12']; exact hi) hne
        (by rw [hd0, h12']; have : 104 * (d + n) ≤ 104 * nd := Nat.mul_le_mul_left 104 hdn; omega)
        (by rw [hs0, h12']; have : 104 * (s + n) ≤ 104 * ns := Nat.mul_le_mul_left 104 hsn; omega)
        (by rw [hb]; exact hxs _ (hinR hfs hse ho)), hb]
      exact hs _ hse o ho
    · rw [if_neg hin]
      rw [memcpy_out hp (fun hx => by
          unfold InRange at hx
          rw [h12', hd0, haddr hfd he ho] at hx
          apply hin
          constructor
          · rcases Nat.lt_or_ge e d with h1 | h1
            · have : 104 * (e + 1) ≤ 104 * d := Nat.mul_le_mul_left 104 h1
              omega
            · exact h1
          · rcases Nat.lt_or_ge e (d + n) with h1 | h1
            · exact h1
            · have : 104 * (d + n) ≤ 104 * e := Nat.mul_le_mul_left 104 h1
              omega)
        (hxd _ (hinR hfd he ho))]
      exact hd e he o ho
  · intro e he o ho
    rw [memcpy_out hp (fun hx => by
        unfold InRange at hx
        rw [h12', hd0, haddr hfs he ho] at hx
        have : 104 * (d + n) ≤ 104 * nd := Nat.mul_le_mul_left 104 hdn
        have : 104 * (e + 1) ≤ 104 * ns := Nat.mul_le_mul_left 104 he
        omega)
      (hxs _ (hinR hfs he ho))]
    exact hs e he o ho

end

/-! ## Rows of a copy -/

theorem rowsAt_cpyG_in {E : Nat} (Gd Gs : Nat → Nat → Byte) {d s n k l : Nat} (hk : d ≤ k)
    (hl : k + l ≤ d + n) : rowsAt E (cpyG Gd Gs d s n) k l = rowsAt E Gs (s + (k - d)) l := by
  unfold rowsAt row cpyG
  exact List.map_congr_left fun t ht => List.map_congr_left fun o _ => by
    have := List.mem_range.mp ht
    rw [if_pos ⟨by omega, by omega⟩, show s + (k + t - d) = s + (k - d) + t by omega]

theorem rowsAt_cpyG_out {E : Nat} (Gd Gs : Nat → Nat → Byte) {d s n k l : Nat}
    (h : k + l ≤ d ∨ d + n ≤ k) : rowsAt E (cpyG Gd Gs d s n) k l = rowsAt E Gd k l := by
  unfold rowsAt row cpyG
  exact List.map_congr_left fun t ht => List.map_congr_left fun o _ => by
    have := List.mem_range.mp ht
    rw [if_neg (by omega)]

theorem row_cpyG_in {E : Nat} (Gd Gs : Nat → Nat → Byte) {d s n k : Nat} (hk : d ≤ k)
    (hl : k < d + n) : row E (cpyG Gd Gs d s n) k = row E Gs (s + (k - d)) := by
  unfold row cpyG
  exact List.map_congr_left fun o _ => by rw [if_pos ⟨hk, hl⟩]

theorem row_cpyG_out {E : Nat} (Gd Gs : Nat → Nat → Byte) {d s n k : Nat}
    (h : k < d ∨ d + n ≤ k) : row E (cpyG Gd Gs d s n) k = row E Gd k := by
  unfold row cpyG
  exact List.map_congr_left fun o _ => by rw [if_neg (by omega)]

/-! ## The items and the cache -/

section
variable {m mh m'' : Machine}

theorem cbase_toNat (h : Pre cfg m) : (cbase m).toNat = (frame cfg m).toNat + 424 := by
  unfold cbase; exact frame_addr h (by decide)

/-- The cache lies in the frame below the saved registers, in the stack and in RAM. -/
theorem cache_fit (h : Pre cfg m) :
    (cbase m).toNat + 104 * 512 < 2 ^ 64 ∧ (low cfg m).toNat ≤ (cbase m).toNat ∧
    (cbase m).toNat + 104 * 512 ≤ (low cfg m).toNat + cfg.stack ∧
    Layout.ramLo ≤ (cbase m).toNat ∧ (cbase m).toNat + 104 * 512 ≤ Layout.ramHi := by
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  have := cbase_toNat h
  simp only [cfg_fs, cfg_stack] at *; unfold Layout.ramLo Layout.ramHi at *; omega

theorem cache_nscr (h : Pre cfg m) : ∀ x, InRange (cbase m) (104 * 512) x → ¬ InRange scratch 8 x :=
  fun x hx => stack_not_scratch h (by
    have := cache_fit h; unfold InRange at *; omega)

theorem items_nscr (h : Pre cfg m) : ∀ x, InRange (ptr m) (104 * len m) x → ¬ InRange scratch 8 x :=
  fun _ hx => items_not_scratch h hx

theorem ic_disj (h : Pre cfg m) :
    (cbase m).toNat + 104 * 512 ≤ (ptr m).toNat ∨ (ptr m).toNat + 104 * len m ≤ (cbase m).toNat := by
  have hd := h.2.2.2.2.2.2.1
  unfold Disjoint at hd; simp only at hd
  have := cache_fit h
  simp only [cfgE, cfg_stack] at *; omega

/-- A cache byte as a frame byte below the saved registers. -/
theorem cache_frame (h : Pre cfg m) {x : Word} (hx : InRange (cbase m) (104 * 512) x) :
    ∃ j, 424 ≤ j ∧ j < cfg.fs ∧ x = frame cfg m + w j ∧ j < 0xd5a8 := by
  have hc := cbase_toNat h
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  refine ⟨x.toNat - (frame cfg m).toNat, ?_, ?_, ?_, ?_⟩
  · unfold InRange at hx; omega
  · unfold InRange at hx; simp only [cfg_fs] at *; omega
  · apply BitVec.eq_of_toNat_eq
    unfold InRange at hx
    rw [frame_addr h (by simp only [cfg_fs] at *; omega)]; omega
  · unfold InRange at hx; omega

theorem cache_frameR (h : Pre cfg m) {x : Word} (hx : InRange (cbase m) (104 * 512) x) :
    InRange (frame cfg m) 0xd5a8 x := by
  obtain ⟨j, h1, h2, rfl, h3⟩ := cache_frame h hx
  unfold InRange; rw [frame_addr h h2]; omega

/-- The destination of a `memcpy` into a slice lies in the slice. -/
theorem dst_in {p : Word} {N d n : Nat} (hf : p.toNat + 104 * N < 2 ^ 64) (hdn : d + n ≤ N)
    {x : Word} (h10 : mh.reg 10 = p + w (104 * d)) (h12 : mh.reg 12 = w (104 * n))
    (hx : InRange (mh.reg 10) (mh.reg 12).toNat x) : InRange p (104 * N) x := by
  have : 104 * (d + n) ≤ 104 * N := Nat.mul_le_mul_left 104 hdn
  have h12' : (mh.reg 12).toNat = 104 * n := by rw [h12]; simp only [w, BitVec.toNat_ofNat]; omega
  have hd0 : (mh.reg 10).toNat = p.toNat + 104 * d := by rw [h10]; exact toNat_add_ofNat (by omega)
  unfold InRange at *; rw [h12', hd0] at hx; omega

/-- `memcpy` of `n` items from `s` into the cache at `d`. -/
theorem cpyIC (h : Pre cfg m) (hc : Common cfg m mh) (hp : ziskMemcpy mh = some m'')
    {Gc Ch : Nat → Nat → Byte} (hI : SliceIs cfg.E (len m) (ptr m) mh Gc)
    (hC : SliceIs cfg.E 512 (cbase m) mh Ch) {d s n : Nat}
    (h10 : mh.reg 10 = cp m d) (h11 : mh.reg 11 = ip m s) (h12 : mh.reg 12 = w (104 * n))
    (hdn : d + n ≤ 512) (hsn : s + n ≤ len m) :
    Common cfg m m'' ∧ SliceIs cfg.E (len m) (ptr m) m'' Gc ∧
      SliceIs cfg.E 512 (cbase m) m'' (cpyG Ch Gc d s n) ∧
      (∀ {L : List (Nat × Word)}, (L.all fun p => decide (p.1 + 8 ≤ 424)) = true →
        SlotsAre mh (frame cfg m) L → SlotsAre m'' (frame cfg m) L) ∧
      (∀ r, m''.reg r = mh.reg r) := by
  have hfit := pre_hfit h
  have hcf := cache_fit h
  have hdst : ∀ x, InRange (mh.reg 10) (mh.reg 12).toNat x → InRange (cbase m) (104 * 512) x :=
    fun x hx => dst_in hcf.1 hdn h10 h12 hx
  obtain ⟨hC', hI'⟩ := cpy_slices hp hC hI h10 h11 h12 hdn hsn hcf.1 (by simpa [cfgE] using hfit)
    (by have := ic_disj h; omega) (cache_nscr h) (items_nscr h)
  refine ⟨common_cpy h hc hp fun x hx => .inr (cache_frameR h (hdst x hx)), hI', hC',
    fun hL hs => slots_cpy (lo := 424) h hp (fun x hx => .inr (by
      obtain ⟨j, h1, h2, h3, -⟩ := cache_frame h (hdst x hx); exact ⟨j, h1, h2, h3⟩)) hs hL (by decide),
    memcpy_reg hp⟩

/-- `memcpy` of `n` cache elements from `s` into the items at `d`. -/
theorem cpyCI (h : Pre cfg m) (hc : Common cfg m mh) (hp : ziskMemcpy mh = some m'')
    {Gm Ch : Nat → Nat → Byte} (hI : SliceIs cfg.E (len m) (ptr m) mh Gm)
    (hC : SliceIs cfg.E 512 (cbase m) mh Ch) {d s n : Nat}
    (h10 : mh.reg 10 = ip m d) (h11 : mh.reg 11 = cp m s) (h12 : mh.reg 12 = w (104 * n))
    (hdn : d + n ≤ len m) (hsn : s + n ≤ 512) :
    Common cfg m m'' ∧ SliceIs cfg.E (len m) (ptr m) m'' (cpyG Gm Ch d s n) ∧
      SliceIs cfg.E 512 (cbase m) m'' Ch ∧
      (∀ {L : List (Nat × Word)}, (L.all fun p => decide (p.1 + 8 ≤ 424)) = true →
        SlotsAre mh (frame cfg m) L → SlotsAre m'' (frame cfg m) L) ∧
      (∀ r, m''.reg r = mh.reg r) := by
  have hfit := pre_hfit h
  have hcf := cache_fit h
  have hfit' : (ptr m).toNat + 104 * len m < 2 ^ 64 := by simpa [cfgE] using hfit
  have hdst : ∀ x, InRange (mh.reg 10) (mh.reg 12).toNat x → InRange (ptr m) (cfg.E * len m) x :=
    fun x hx => dst_in hfit' hdn h10 h12 hx
  obtain ⟨hI', hC'⟩ := cpy_slices hp hI hC h10 h11 h12 hdn hsn hfit' hcf.1
    (by have := ic_disj h; omega) (items_nscr h) (cache_nscr h)
  refine ⟨common_cpy h hc hp fun x hx => .inl (hdst x hx), hI', hC',
    fun hL hs => slots_cpy (lo := 424) h hp (fun x hx => .inl (hdst x hx)) hs hL (by decide),
    memcpy_reg hp⟩

/-- `memcpy`'s `Pre` for a copy between the items and the cache (`dir`: into the cache). -/
theorem cpyQ_pre (h : Pre cfg m) (hc : Common cfg m mh) {Gm Ch : Nat → Nat → Byte}
    (hI : SliceIs cfg.E (len m) (ptr m) mh Gm) (hC : SliceIs cfg.E 512 (cbase m) mh Ch)
    {d s n : Nat} (dir : Bool)
    (h10 : mh.reg 10 = if dir then cp m d else ip m d) (h11 : mh.reg 11 = if dir then ip m s else cp m s)
    (h12 : mh.reg 12 = w (104 * n))
    (hdn : d + n ≤ if dir then 512 else len m) (hsn : s + n ≤ if dir then len m else 512)
    (hra : RetAligned mh) : MemcpyPre mh := by
  have hfit := pre_hfit h
  have hram := pre_ram h
  have hcf := cache_fit h
  have hl26 := len_lt h
  simp only [cfgE] at hfit hram
  have hn : n ≤ 2 ^ 26 := by cases dir <;> simp only [Bool.false_eq_true, if_false, if_true] at hdn <;> omega
  have h12' : (mh.reg 12).toNat = 104 * n := by
    rw [h12]; simp only [w, BitVec.toNat_ofNat]; omega
  refine cpy_pre hra hc.2.2.2.2.2.2 fun h0 => ?_
  rw [h12']
  cases dir <;> simp only [Bool.false_eq_true, if_false, if_true] at h10 h11 hdn hsn
  · have hs := Nat.mul_le_mul_left 104 hsn
    have hd := Nat.mul_le_mul_left 104 hdn
    have t10 : (mh.reg 10).toNat = (ptr m).toNat + 104 * d := by rw [h10]; exact toNat_add_ofNat (by omega)
    have t11 : (mh.reg 11).toNat = (cbase m).toNat + 104 * s := by rw [h11]; exact toNat_add_ofNat (by omega)
    refine ⟨⟨by omega, by omega⟩, fun i hi => ?_, ⟨by omega, by omega⟩, fun i hi => ?_⟩
    · rw [h11, add_w_add]; exact slice_some hC (by rw [cfgE]; omega)
    · rw [h10, add_w_add]; exact slice_some hI (by rw [cfgE]; omega)
  · have hs := Nat.mul_le_mul_left 104 hsn
    have hd := Nat.mul_le_mul_left 104 hdn
    have t10 : (mh.reg 10).toNat = (cbase m).toNat + 104 * d := by rw [h10]; exact toNat_add_ofNat (by omega)
    have t11 : (mh.reg 11).toNat = (ptr m).toNat + 104 * s := by rw [h11]; exact toNat_add_ofNat (by omega)
    refine ⟨⟨by omega, by omega⟩, fun i hi => ?_, ⟨by omega, by omega⟩, fun i hi => ?_⟩
    · rw [h11, add_w_add]; exact slice_some hI (by rw [cfgE]; omega)
    · rw [h10, add_w_add]; exact slice_some hC (by rw [cfgE]; omega)

/-- The cache, kept by a run that writes the frame below it. -/
theorem cacheQ_keep {ss : SState} {m' : Machine} {Ch : Nat → Nat → Byte}
    (hm : Match (envF cfg m mh) ss m') (hr : 0 < ss.regions.length)
    (hw : (ss.mem.all fun x => x.r != 0 || decide (x.off + x.n ≤ 424)) = true)
    (hc : Common cfg m mh) (h : Pre cfg m) (hC : SliceIs cfg.E 512 (cbase m) mh Ch) :
    SliceIs cfg.E 512 (cbase m) m' Ch :=
  hC.keep (cache_keep hm hr hw hc h (Nat.le_refl _))

/-- The cache, kept by a comparator call (its frame lies below ours). -/
theorem cacheQ_call {Ch : Nat → Nat → Byte} (h : Pre cfg m)
    (hk : ∀ x, ¬ InRange (low cfg m) 208 x → m''.mem x = mh.mem x)
    (hC : SliceIs cfg.E 512 (cbase m) mh Ch) : SliceIs cfg.E 512 (cbase m) m'' Ch :=
  hC.keep fun e he o ho => by
    rw [cbase_add]
    exact hk _ (frame_off_call h (by simp only [cfg_fs, cfgE] at *; omega))

/-- Some contents of the cache (its bytes are present: `Common`). -/
theorem cache_any (h : Pre cfg m) (hc : Common cfg m mh) :
    ∃ Ch, SliceIs cfg.E 512 (cbase m) mh Ch := by
  refine ⟨fun e o => (mh.mem (cbase m + w (cfg.E * e + o))).getD 0, fun e he o ho => ?_⟩
  have hp : (mh.mem (cbase m + w (cfg.E * e + o))).isSome := by
    rw [cbase_add, frame_eq_low h (by simp only [cfg_fs, cfgE] at *; omega)]
    exact hc.2.2.2.2.1 _ (by simp only [cfg_fs, cfg_stack, cfgE] at *; omega)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hp
  simp only [hb, Option.getD_some]

end

/-! ## The quad head's words -/

/-- The quad head's symbolic words (`B10553+0x226c`): `numerator` plus `numerator_step` after each
range (`sqN*`), the no-carry flags (`sqC*`), the starts `b … e` (`sqB … sqE`). -/
def sqN1 : Sym := .bin .add (.var 10) (.var 14)
def sqC1 : Sym := .bin .sltu sqN1 (.var 20)
def sqB : Sym := .bin .add (.bin .add (.var 24) (.var 15)) (.bin .xor sqC1 (.lit 1))
def sqN2 : Sym := .bin .sub (.bin .add sqN1 (.var 14)) (.bin .and (.bin .add sqC1 (.lit 18446744073709551615)) (.var 20))
def sqC2 : Sym := .bin .sltu sqN2 (.var 20)
def sqC : Sym := .bin .add (.bin .add sqB (.var 15)) (.bin .xor sqC2 (.lit 1))
def sqN3 : Sym := .bin .sub (.bin .add sqN2 (.var 14)) (.bin .and (.bin .add sqC2 (.lit 18446744073709551615)) (.var 20))
def sqC3 : Sym := .bin .sltu sqN3 (.var 20)
def sqD : Sym := .bin .add (.bin .add sqC (.var 15)) (.bin .xor sqC3 (.lit 1))
def sqN4 : Sym := .bin .sub (.bin .add sqN3 (.var 14)) (.bin .and (.bin .add sqC3 (.lit 18446744073709551615)) (.var 20))
def sqC4 : Sym := .bin .sltu sqN4 (.var 20)
def sqE : Sym := .bin .add (.bin .add sqD (.var 15)) (.bin .xor sqC4 (.lit 1))

theorem w_ite01 (c : Prop) [Decidable c] : (if c then (1 : Word) else 0) = w (if c then 1 else 0) := by
  by_cases h : c <;> simp [h]

/-- One range: the flag, and `numerator` of the next range plus `numerator_step`. -/
theorem carry_step {x y D : Nat} (hx : x < D) (hy : y < D) (hD : D < 2 ^ 26) :
    (if (w (x + y)).ult (w D) then (1 : Word) else 0) = w (if x + y < D then 1 else 0) ∧
    w (x + y) + w y - (w (if x + y < D then 1 else 0) + BitVec.ofNat 64 18446744073709551615 &&& w D) =
      w ((if x + y < D then x + y else x + y - D) + y) := by
  refine ⟨w_sltu (by omega) (by omega), ?_⟩
  rw [w_add, w_add, w_subcarry _ (by omega) (by omega) (fun h => by omega)]
  by_cases h : x + y < D <;> simp only [h, if_true, if_false] <;> congr 1 <;> omega

section
variable {m mh : Machine} {g D j : Nat}

/-- The words of the quad head. -/
theorem quad_words (hpre : Pre cfg m) (hlv : LvOk m g D) (hq : QwOk m g D) (hj : 4 * j * g < D)
    (hh : RegsAre mh (Qw.regs m g D j 0 0 0 .head)) :
    sqC1.eval (envF cfg m mh) = w (if qn m D g j 0 + lR m D g < D then 1 else 0) ∧
    sqB.eval (envF cfg m mh) = w (qv m D g j 1) ∧
    sqC2.eval (envF cfg m mh) = w (if qn m D g j 1 + lR m D g < D then 1 else 0) ∧
    sqC.eval (envF cfg m mh) = w (qv m D g j 2) ∧
    sqC3.eval (envF cfg m mh) = w (if qn m D g j 2 + lR m D g < D then 1 else 0) ∧
    sqD.eval (envF cfg m mh) = w (qv m D g j 3) ∧
    sqN4.eval (envF cfg m mh) = w (qs7 m D g j) ∧
    sqC4.eval (envF cfg m mh) = qfl m D g j ∧
    sqE.eval (envF cfg m mh) = w (qv m D g j 4) := by
  simp only [Qw.regs, RegsAre] at hh
  obtain ⟨r10, r14, r15, r20, r24, -⟩ := hh
  have hD := hlv.1
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; have := len_lt hpre; omega
  have hlR : lR m D g < D := numAt_lt hD _
  have hn : ∀ k, qn m D g j k < D := fun k => numAt_lt hD _
  have s0 := quad_succ (m := m) (g := g) (j := j) hD 0
  have s1 := quad_succ (m := m) (g := g) (j := j) hD 1
  have s2 := quad_succ (m := m) (g := g) (j := j) hD 2
  have s3 := quad_succ (m := m) (g := g) (j := j) hD 3
  simp only [show (0 : Nat) + 1 = 1 from rfl, show (1 : Nat) + 1 = 2 from rfl,
    show (2 : Nat) + 1 = 3 from rfl, show (3 : Nat) + 1 = 4 from rfl] at s0 s1 s2 s3
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have k0 := carry_step (hn 0) hlR hD26
  have k1 := carry_step (hn 1) hlR hD26
  have k2 := carry_step (hn 2) hlR hD26
  have fl : ∀ c : Prop, ∀ [Decidable c], w (if c then 1 else 0) ^^^ 1#64 = w (if c then 0 else 1) :=
    fun c _ => w_flip c
  have n1 : sqN1.eval (envF cfg m mh) = w (qn m D g j 0 + lR m D g) := by
    simp only [sqN1, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 10 (by decide), v 14 (by decide), r10, r14, w_add]
  have c1 : sqC1.eval (envF cfg m mh) = w (if qn m D g j 0 + lR m D g < D then 1 else 0) := by
    simp only [sqC1, Sym.eval_bin, Sym.eval_var, BinOp.eval, n1, v 20 (by decide), r20]; exact k0.1
  have n2 : sqN2.eval (envF cfg m mh) = w (qn m D g j 1 + lR m D g) := by
    simp only [sqN2, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, n1, c1, v 14 (by decide),
      v 20 (by decide), r14, r20]
    rw [k0.2, s0.2]
  have c2 : sqC2.eval (envF cfg m mh) = w (if qn m D g j 1 + lR m D g < D then 1 else 0) := by
    simp only [sqC2, Sym.eval_bin, Sym.eval_var, BinOp.eval, n2, v 20 (by decide), r20]; exact k1.1
  have n3 : sqN3.eval (envF cfg m mh) = w (qn m D g j 2 + lR m D g) := by
    simp only [sqN3, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, n2, c2, v 14 (by decide),
      v 20 (by decide), r14, r20]
    rw [k1.2, s1.2]
  have c3 : sqC3.eval (envF cfg m mh) = w (if qn m D g j 2 + lR m D g < D then 1 else 0) := by
    simp only [sqC3, Sym.eval_bin, Sym.eval_var, BinOp.eval, n3, v 20 (by decide), r20]; exact k2.1
  have n4 : sqN4.eval (envF cfg m mh) = w (qs7 m D g j) := by
    simp only [sqN4, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, n3, c3, v 14 (by decide),
      v 20 (by decide), r14, r20]
    rw [k2.2]; show _ = w (qn m D g j 3 + lR m D g); rw [s2.2]
  have c4 : sqC4.eval (envF cfg m mh) = qfl m D g j := by
    simp only [sqC4, Sym.eval_bin, Sym.eval_var, BinOp.eval, n4, v 20 (by decide), r20, qfl, qs7]
    have h3 := hn 3
    rw [w_ult (by omega) (by omega)]
    by_cases h : qn m D g j 3 + lR m D g < D <;> simp [h]
  have b : sqB.eval (envF cfg m mh) = w (qv m D g j 1) := by
    simp only [sqB, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, c1, v 24 (by decide),
      v 15 (by decide), r24, r15, fl, w_add, s0.1]
  have cc : sqC.eval (envF cfg m mh) = w (qv m D g j 2) := by
    simp only [sqC, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, b, c2, v 15 (by decide), r15, fl,
      w_add, s1.1]
  have dd : sqD.eval (envF cfg m mh) = w (qv m D g j 3) := by
    simp only [sqD, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, cc, c3, v 15 (by decide), r15, fl,
      w_add, s2.1]
  have ee : sqE.eval (envF cfg m mh) = w (qv m D g j 4) := by
    simp only [sqE, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, dd, c4, v 15 (by decide), r15,
      qfl, qs7]
    rw [w_ite01, fl, w_add, w_add, s3.1]
  exact ⟨c1, b, c2, cc, c3, dd, n4, c4, ee⟩

end

/-! ## Pointers and budgets -/

/-- `items.ptr - 104 + 104·c` is `&items[c-1]`. -/
theorem pm_mul (p : Word) {c : Nat} (hc : 1 ≤ c) : p + w (2 ^ 64 - 104) + w c * w 104 = p + w (104 * (c - 1)) := by
  rw [w_mul, BitVec.add_assoc, w_add]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [w, BitVec.toNat_ofNat]; omega

section
variable {m mh : Machine} {g D : Nat}

/-- `bQ` read off slots 280 and 408. -/
theorem bQ_eq {L : List (Nat × Word)} {W K e : Nat} {pr : Machine → Machine → Nat}
    (hs : SlotsAre mh (frame cfg m) L) (h280 : (280, w (lS m D g)) ∈ L) (h408 : (408, w e) ∈ L)
    (hlv : LvOk m g D) (hl : len m < 2 ^ 26) (he : e ≤ len m) :
    bQ W pr K m mh = 2 ^ 56 * (31 - Nat.log2 (lS m D g)) + 2 ^ 20 + 2 ^ 30 * (len m - e) + 2 ^ 28 * W +
      2 ^ 12 * (512 - pr m mh) + K := by
  unfold bQ; rw [slS_eq hs h280 hlv hl, MergeInPlace.u64_frame (SlotsAre.get hs h408), w_toNat (by omega)]

/-- `bQh` read off slot 280 and register 24. -/
theorem bQh_eq {L : List (Nat × Word)} {K a : Nat}
    (hs : SlotsAre mh (frame cfg m) L) (h280 : (280, w (lS m D g)) ∈ L)
    (hlv : LvOk m g D) (hl : len m < 2 ^ 26) (h24 : mh.reg (Fin.ofNat 32 24) = w a) (ha : a ≤ len m) :
    bQh K m mh = 2 ^ 56 * (31 - Nat.log2 (lS m D g)) + 2 ^ 20 + 2 ^ 30 * (len m - a) + K := by
  unfold bQh; rw [slS_eq hs h280 hlv hl, show mh.reg 24 = mh.reg (Fin.ofNat 32 24) from rfl, h24,
    w_toNat (by omega)]

end

/-! ## Slots and registers of a target form from what is known -/

theorem slots_sub {m : Machine} {f : Word} {L : List (Nat × Word)} (h : SlotsAre m f L) :
    ∀ {L' : List (Nat × Word)}, (∀ p ∈ L', p ∈ L) → SlotsAre m f L'
  | [], _ => trivial
  | _ :: _, hs => ⟨SlotsAre.get h (hs _ List.mem_cons_self),
      slots_sub h fun p hp => hs p (List.mem_cons_of_mem _ hp)⟩

theorem regs_sub {m : Machine} {L : List (Nat × Word)} (h : RegsAre m L) :
    ∀ {L' : List (Nat × Word)}, (∀ p ∈ L', p ∈ L) → RegsAre m L'
  | [], _ => trivial
  | _ :: _, hs => ⟨regsAre_get h (hs _ List.mem_cons_self),
      regs_sub h fun p hp => hs p (List.mem_cons_of_mem _ hp)⟩

/-- `∀ p ∈ L', p ∈ L` for lists of slots or registers written out by `Qw.slots`/`Qw.regs`. -/
macro "mem_sub" : tactic => `(tactic| simp [Qw.slots, Qw.regs, qBase, qGeo, lvSlots, pwBase, List.forall_mem_append, List.forall_mem_cons, List.mem_append, List.mem_cons])

end ZesuExec.Fn.SortBlock.C10553
