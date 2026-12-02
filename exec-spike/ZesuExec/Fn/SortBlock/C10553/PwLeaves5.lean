import ZesuExec.Fn.SortBlock.C10553.PwLeaves4

/-!
# `sort.block.block__anon_10553`: the 2-way cache branch's merge loop (programme plan S28)

`mergeExternal` of `A` (in the cache) and `B` (in the items) into `[A.start, B.end)`, the state
`MS ai bi` (`ai` elements of `A` and `bi` of `B` merged, the step `Fn/MergeInPlace` `inv_first`
for a `B` element, `inv_last` with no run of `A` for an `A` element):

* `B10553+0x348c` → `B10553+0x34c4` (`MS 0 0`, `inv_init`); its two exits to `B10553+0x3610` need an empty
  run and are infeasible;
* `B10553+0x34c4` → `B10553+0x34fc` (the run of `B` elements starts, `t = 0`);
* `B10553+0x352c` (after the `memmove` of a `B` element) → `B10553+0x34fc` (`t + 1`) or → `B10553+0x3610`
  (`B` used up);
* `B10553+0x3550` (after the `memcpy` of a cache element) → `B10553+0x34c4` or → `B10553+0x3610` (`A` used
  up).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy Sorted Inv inv_init)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 4000

/-! ## Words and budgets -/

theorem neg_eq {x : Nat} (hx : x < 2 ^ 64) : 0 - w x = neg x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, show (0 : Word).toNat = 0 from rfl]; simp only [neg, w, BitVec.toNat_ofNat]; omega

theorem neg_toNat {t : Nat} (ht : t < 2 ^ 64) : (0 - neg t).toNat = t := by
  rw [BitVec.toNat_sub, show (0 : Word).toNat = 0 from rfl]; simp only [neg, w, BitVec.toNat_ofNat]; omega

theorem w_toNat {x : Nat} (hx : x < 2 ^ 64) : (w x).toNat = x := by
  simp only [w, BitVec.toNat_ofNat]; omega

section
variable {m mh : Machine} {g D : Nat}

/-- `bM` read off its registers and slot 280 (no run of `B` taken). -/
theorem bM_none {L : List (Nat × Word)} {ri K e x : Nat} (hs : SlotsAre mh (frame cfg m) L)
    (hm : (280, w (lS m D g)) ∈ L) (hlv : LvOk m g D) (hl : len m < 2 ^ 26)
    (h22 : mh.reg (Fin.ofNat 32 22) = w e) (he : e ≤ len m) (hri : mh.reg (Fin.ofNat 32 ri) = w x)
    (hx : x ≤ e) :
    bM ri none K m mh = 2 ^ 56 * (31 - Nat.log2 (lS m D g)) + 2 ^ 20 + 2 ^ 30 * (len m - e) +
      2 ^ 12 * (e - x) + K := by
  unfold bM; rw [slS_eq hs hm hlv hl, show mh.reg 22 = mh.reg (Fin.ofNat 32 22) from rfl, h22, hri,
    w_toNat (by omega), w_toNat (by omega)]
  simp

/-- `bM` read off its registers and slot 280 (`t` elements of `B` taken, register `rt = -t`). -/
theorem bM_some {L : List (Nat × Word)} {ri rt K e x t : Nat} (hs : SlotsAre mh (frame cfg m) L)
    (hm : (280, w (lS m D g)) ∈ L) (hlv : LvOk m g D) (hl : len m < 2 ^ 26)
    (h22 : mh.reg (Fin.ofNat 32 22) = w e) (he : e ≤ len m) (hri : mh.reg (Fin.ofNat 32 ri) = w x)
    (hx : x ≤ e) (hrt : mh.reg (Fin.ofNat 32 rt) = neg t) (ht : t ≤ e) :
    bM ri (some rt) K m mh = 2 ^ 56 * (31 - Nat.log2 (lS m D g)) + 2 ^ 20 + 2 ^ 30 * (len m - e) +
      2 ^ 12 * (e - (x + t)) + K := by
  unfold bM; dsimp only
  rw [slS_eq hs hm hlv hl, show mh.reg 22 = mh.reg (Fin.ofNat 32 22) from rfl, h22, hri, hrt,
    w_toNat (by omega), w_toNat (by omega), neg_toNat (by omega)]

end

/-! ## Rows -/

theorem drop_rowsAt {E : Nat} (G : Nat → Nat → Byte) (a n k : Nat) :
    (rowsAt E G a n).drop k = rowsAt E G (a + k) (n - k) := by
  apply List.ext_getElem
  · simp [rowsAt]
  · intro t h1 h2
    simp only [rowsAt, List.getElem_drop, List.getElem_map, List.getElem_range]
    congr 1; omega

/-- The rows of a run from its `k`-th: the `k`-th row, then the rest. -/
theorem drop_rowsAt_cons {E : Nat} (G : Nat → Nat → Byte) {a n k : Nat} (hk : k < n) :
    (rowsAt E G a n).drop k = row E G (a + k) :: (rowsAt E G a n).drop (k + 1) := by
  rw [drop_rowsAt, drop_rowsAt, show n - k = (n - (k + 1)) + 1 by omega, rowsAt_cons,
    show a + k + 1 = a + (k + 1) by omega]

/-! ## The merge's first state -/

section
variable {m mh : Machine} {g D j : Nat}

/-- `MS 0 0`: nothing merged, both runs sorted. -/
theorem ms_start (hj2 : (2 * j + 2) * g ≤ D)
    (h : PIc m mh D g j) : MS m mh D g j 0 0 := by
  obtain ⟨Gc, hinv, hs, hc⟩ := h
  obtain ⟨hA, hB⟩ := pinv_pair hinv hj2
  refine ⟨Gc, Gc, hinv, hs, hc, fun _ _ _ => rfl, ?_, Nat.zero_le _, Nat.zero_le _⟩
  simpa [rowsAt] using inv_init hA hB

/-- `MS` depends on the items only through `SliceIs`, the cache through its slice. -/
theorem ms_keep {mh' : Machine} {ai bi : Nat}
    (hk : ∀ e < len m, ∀ o < cfg.E,
      mh'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)))
    (hkc : ∀ e < pb m D g j - pa m D g j, ∀ o < cfg.E,
      mh'.mem (cbase m + w (cfg.E * e + o)) = mh.mem (cbase m + w (cfg.E * e + o)))
    (h : MS m mh D g j ai bi) : MS m mh' D g j ai bi := by
  obtain ⟨Gc, Gm, hinv, hs, hc, hout, hI, h1, h2⟩ := h
  exact ⟨Gc, Gm, hinv, hs.keep hk, hc.keep hkc, hout, hI, h1, h2⟩

end

/-! ## Runs that write the frame below the cache -/

section
variable {m mh m' : Machine} {ss : SState}

/-- A frame byte at or above `lo`, which no write of the run reaches, is kept. -/
theorem frame_keep_hi {lo : Nat} (hm : Match (envF cfg m mh) ss m') (hr : 0 < ss.regions.length)
    (hw : (ss.mem.all fun x => x.r != 0 || decide (x.off + x.n ≤ lo)) = true)
    (hc : Common cfg m mh) (h : Pre cfg m) {j : Nat} (hj : lo ≤ j) (hjf : j < cfg.fs) :
    m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
  have hb : (envF cfg m mh).base 0 = frame cfg m := by simp [envF, entryEnv, Env.base]
  have hp : (mh.mem (frame cfg m + w j)).isSome := by
    rw [frame_eq_low h hjf]; exact hc.2.2.2.2.1 _ (by simp only [cfg_fs, cfg_stack] at hjf ⊢; omega)
  obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp hp
  rw [← hb, hm.mem 0 j hr (by simp [envF, entryEnv, Env.size, cfg_fs] at hjf ⊢; omega)]
  unfold memByte
  rw [List.find?_eq_none.mpr fun x hx => by
    have := List.all_eq_true.mp hw x hx
    simp only [Write.covers, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at this
    omega]
  show some ((mh.mem ((envF cfg m mh).base 0 + w j)).getD 0) = _
  rw [hb, hb']; rfl

/-- The cache, kept by a run that writes the frame below it. -/
theorem cache_keep (hm : Match (envF cfg m mh) ss m') (hr : 0 < ss.regions.length)
    (hw : (ss.mem.all fun x => x.r != 0 || decide (x.off + x.n ≤ 424)) = true)
    (hc : Common cfg m mh) (h : Pre cfg m) {n : Nat} (hn : n ≤ 512) :
    ∀ e < n, ∀ o < cfg.E, m'.mem (cbase m + w (cfg.E * e + o)) = mh.mem (cbase m + w (cfg.E * e + o)) := by
  intro e he o ho
  unfold cbase; rw [add_w_add]
  exact frame_keep_hi hm hr hw hc h (by omega) (by simp only [cfg_fs, cfgE] at ho ⊢; omega)

end

/-- The pair has at most 512 elements in `A`. -/
theorem pairA_le {m : Machine} {g D j : Nat} (hlv : LvOk m g D) (h512 : lS m D g < 512) :
    pb m D g j - pa m D g j ≤ 512 := by
  have := (pair_succ (m := m) (g := g) (j := j) hlv.1).1
  split at this <;> omega

/-! ## `B10553+0x348c`: the merge's start -/

theorem B10553.leaf_348c_0 : LeafGoal B10553.plan B10553.plan.cuts[207]! (B10553.plan.leaves addr% B10553 + 0x348c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨-, hj⟩, hb, hr⟩ := pwF_iff.mp hA
  exfalso
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, -⟩ := pair_bounds hlv hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨-, -, -, -, r24, -, r26, -⟩ := hr
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, envF_vars cfg m mh 26 (by decide), envF_vars cfg m mh 24 (by decide),
    r24, r26] at hc0
  have := congrArg BitVec.toNat (of_decide_eq_true hc0)
  rw [w_toNat (by omega), w_toNat (by omega)] at this; omega

theorem B10553.leaf_348c_1 : LeafGoal B10553.plan B10553.plan.cuts[207]! (B10553.plan.leaves addr% B10553 + 0x348c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨-, hj⟩, hb, hr⟩ := pwF_iff.mp hA
  exfalso
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, -⟩ := pair_bounds hlv hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨-, -, r22, -, -, -, r26, -⟩ := hr
  have hc0 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_var, envF_vars cfg m mh 26 (by decide), envF_vars cfg m mh 22 (by decide),
    r22, r26] at hc0
  have := congrArg BitVec.toNat (of_decide_eq_true hc0)
  rw [w_toNat (by omega), w_toNat (by omega)] at this; omega

theorem B10553.leaf_348c_2 : LeafGoal B10553.plan B10553.plan.cuts[207]! (B10553.plan.leaves addr% B10553 + 0x348c)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨hit, hj⟩, hb, hr⟩ := pwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, hj2⟩ := pair_bounds hlv hj
  have hlA := pairA_le (j := j) hlv h512
  have hr' := hr
  simp only [Pw.regs, RegsAre] at hr'
  obtain ⟨r20, r21, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb0 := bM_none (ri := 24) (K := 5200) hsl (by simp [Pw.slots]) hlv hl26 r22 hel r24 (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hkr : ∀ r ∈ [9, 18, 20, 21, 22, 23, 24, 25, 26, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have s368 : FrameU64 m' (frame cfg m) 368 (neg (pe m D g j)) :=
    frameU64_val hm' (by decide) (sv := .bin .sub (.lit 0) (.var 22)) rfl (by decide) (by
      simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 22 (by decide), r22]
      exact neg_eq (by omega))
  have s392 : FrameU64 m' (frame cfg m) 392 (w (pnn m D g j)) :=
    frameU64_val hm' (by decide) (sv := .var 21) rfl (by decide) (by rw [Sym.eval_var, v 21 (by decide), r21])
  have s376 : FrameU64 m' (frame cfg m) 376 (pfl m D g j) :=
    frameU64_val hm' (by decide) (sv := .var 23) rfl (by decide) (by rw [Sym.eval_var, v 23 (by decide), r23])
  have hsl'' : SlotsAre m' (frame cfg m) (Pw.slots m g D j 0 .oh) := by
    simp only [Pw.slots] at hsl' ⊢
    exact SlotsAre.append (SlotsAre.left hsl') ⟨SlotsAre.get hsl' (by simp), SlotsAre.get hsl' (by simp),
      s368, s376, s392, SlotsAre.get hsl' (by simp), trivial⟩
  have hms : MS m m' D g j 0 0 :=
    ms_keep hst.2 (cache_keep hm' (by decide) (by rfl) hcom hpre hlA) (ms_start hj2 hit)
  have g22 : m'.reg (Fin.ofNat 32 22) = w (pe m D g j) := (hkr 22 (by simp)).trans r22
  have g24 : m'.reg (Fin.ofNat 32 24) = w (pa m D g j) := (hkr 24 (by simp)).trans r24
  exit_intro
  all_goals dsimp only
  · exact he
  · refine pwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, he, hst.1, hlv, h512, hsl'',
      ⟨hms, hj, by omega, by omega⟩, ?_, ?_⟩
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨r9, r18, r27, -⟩ := hb'
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [Pw.regs, RegsAre, Nat.add_zero]
      refine ⟨?_, ?_, g22, g24, (hkr 26 (by simp)).trans r26, trivial⟩
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 12]; rfl
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 13]
        show (Sym.bin .sub (.lit 0) (.var 22)).eval _ = _
        simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 22 (by decide), r22]
        exact neg_eq (by omega)
  · have hb1 := bM_none (ri := 24) (K := 5100) hsl'' (by simp [Pw.slots]) hlv hl26 g22 hel g24 (by omega)
    rw [hb0, hb1]; omega

/-! ## `B10553+0x34c4` → `B10553+0x34fc`: the run of `B` elements starts -/

theorem neg_add_w {e x : Nat} (he : e < 2 ^ 64) : neg e + w x = w x - w e := by
  apply BitVec.eq_of_toNat_eq
  simp only [neg, w, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem ptr_mul (p : Word) (x : Nat) : p + w x * w 104 = p + w (104 * x) := by
  rw [w_mul, Nat.mul_comm]

theorem B10553.leaf_34c4_0 : LeafGoal B10553.plan B10553.plan.cuts[209]! (B10553.plan.leaves addr% B10553 + 0x34c4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨hms, hj, hai, hbi⟩, hb, hr⟩ := pwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, hj2⟩ := pair_bounds hlv hj
  have hlA := pairA_le (j := j) hlv h512
  have hr' := hr
  simp only [Pw.regs, RegsAre] at hr'
  obtain ⟨r12, r13, r22, r24, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bM_none (ri := 24) (K := 5100) hsl (by simp [Pw.slots]) hlv hl26 r22 hel r24 (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hkr : ∀ r ∈ [9, 18, 22, 24, 26, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have s400 : FrameU64 m' (frame cfg m) 400 (w ai) :=
    frameU64_val hm' (by decide) (sv := .var 12) rfl (by decide) (by rw [Sym.eval_var, v 12 (by decide), r12])
  have hsl'' : SlotsAre m' (frame cfg m) (Pw.slots m g D j ai .ih) := by
    simp only [Pw.slots] at hsl' ⊢
    exact SlotsAre.append (SlotsAre.left hsl') ⟨SlotsAre.get hsl' (by simp), SlotsAre.get hsl' (by simp),
      SlotsAre.get hsl' (by simp), SlotsAre.get hsl' (by simp), SlotsAre.get hsl' (by simp), s400,
      SlotsAre.get hsl' (by simp), trivial⟩
  have hms' : MS m m' D g j ai (bi + 0) :=
    ms_keep hst.2 (cache_keep hm' (by decide) (by rfl) hcom hpre hlA) hms
  have g22 : m'.reg (Fin.ofNat 32 22) = w (pe m D g j) := (hkr 22 (by simp)).trans r22
  have g24 : m'.reg (Fin.ofNat 32 24) = w (pa m D g j + ai + bi) := (hkr 24 (by simp)).trans r24
  have g10 : m'.reg (Fin.ofNat 32 10) = neg 0 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 10]; show (Sym.lit 0).eval _ = _; rw [Sym.eval_lit]; decide
  exit_intro
  all_goals dsimp only
  · exact he
  · refine pwF_iff.mpr ⟨g, D, j, ai, bi, 0, hpre, he, hst.1, hlv, h512, hsl'',
      ⟨hms', hj, hai, by omega⟩, ?_, ?_⟩
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [Pw.regs, RegsAre, Nat.add_zero]
      refine ⟨g10, ?_, ?_, ?_, g22, ?_, g24, (hkr 26 (by simp)).trans r26, trivial⟩
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 19]
        show (Sym.bin .add (.ptr 0 424) (.bin .mul (.var 12) (.var 27))).eval _ = _
        simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 12 (by decide), v 27 (by decide), r12, r27,
          cbase_eq, ptr_mul]
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 20]
        show (Sym.bin .add (.var 9) (.bin .mul (.var 24) (.var 27))).eval _ = _
        simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 24 (by decide), v 27 (by decide),
          r9, r24, r27, ptr_mul, BitVec.add_assoc, w_add, Nat.zero_add]
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 21]
        show (Sym.bin .add (.var 9) (.bin .mul (.var 26) (.var 27))).eval _ = _
        simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 26 (by decide), v 27 (by decide),
          r9, r26, r27, ptr_mul, BitVec.add_assoc, w_add, Nat.zero_add]
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 23]
        show (Sym.bin .add (.var 13) (.var 26)).eval _ = _
        simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 13 (by decide), v 26 (by decide), r13, r26]
        exact neg_add_w (by omega)
  · have hb1 := bM_some (ri := 24) (rt := 10) (K := 5000) hsl'' (by simp [Pw.slots]) hlv hl26 g22 hel g24
      (by omega) g10 (by omega)
    rw [hb0, hb1]; omega

/-! ## Words of the merge loop's counters -/

theorem w_sub_neg {x t : Nat} (ht : t < 2 ^ 64) : w x - neg t = w (x + t) := by
  apply BitVec.eq_of_toNat_eq
  simp only [neg, w, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-- The literal `-1`. -/
theorem lit_m1 : BitVec.ofNat 64 18446744073709551615 = 0 - w 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, show (0 : Word).toNat = 0 from rfl]; simp only [w, BitVec.toNat_ofNat]

theorem neg_add_neg (a b : Word) : 0 - a + (0 - b) = 0 - (a + b) := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  rw [show (0 : Word).toNat = 0 from rfl]; omega

theorem neg_succ {t : Nat} (ht : t + 1 < 2 ^ 64) :
    neg t + BitVec.ofNat 64 18446744073709551615 = neg (t + 1) := by
  rw [lit_m1, ← neg_eq (x := t) (by omega), ← neg_eq (x := t + 1) ht, neg_add_neg, w_add]

theorem w_add_one (x : Nat) : w x + BitVec.ofNat 64 1 = w (x + 1) := w_add x 1

/-- `w (pb + bi) - w pe = -(t + 1)` exactly when `bi + t + 1 = pe - pb`. -/
theorem end_iff {b e t : Nat} (hbe : b ≤ e) (he : e < 2 ^ 64) (ht : t + 1 < 2 ^ 64) :
    w b - w e = neg t + BitVec.ofNat 64 18446744073709551615 ↔ e - b = t + 1 := by
  rw [neg_succ ht, ← neg_eq ht]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [w, BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    rw [show (0 : Word).toNat = 0 from rfl] at this; omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [w, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [show (0 : Word).toNat = 0 from rfl]; omega

/-! ## `B10553+0x352c`: after the `memmove` of a `B` element -/

theorem B10553.leaf_352c_0 : LeafGoal B10553.plan B10553.plan.cuts[212]! (B10553.plan.leaves addr% B10553 + 0x352c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨hms, hj, hai⟩, hb, hr⟩ := pwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, hj2⟩ := pair_bounds hlv hj
  have hlA := pairA_le (j := j) hlv h512
  have hbt : bi + t + 1 ≤ pe m D g j - pb m D g j := by obtain ⟨_, _, _, _, _, _, _, _, h⟩ := hms; exact h
  have hr' := hr
  simp only [Pw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh 23 (by decide),
    envF_vars cfg m mh 25 (by decide), r23, r25, bne_iff_ne, ne_eq] at hc0
  have hlt : bi + t + 1 < pe m D g j - pb m D g j := by
    have := mt (end_iff (b := pb m D g j + bi) (e := pe m D g j) (t := t) (by omega) (by omega) (by omega)).2 hc0
    omega
  have hb0 := bM_some (ri := 24) (rt := 25) (K := 1000) hsl (by simp [Pw.slots]) hlv hl26 r22 hel r24
    (by omega) r25 (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hkr : ∀ r ∈ [9, 18, 19, 22, 23, 24, 26, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hms' : MS m m' D g j ai (bi + (t + 1)) := by
    rw [← Nat.add_assoc]; exact ms_keep hst.2 (cache_keep hm' (by decide) (by rfl) hcom hpre hlA) hms
  have g22 : m'.reg (Fin.ofNat 32 22) = w (pe m D g j) := (hkr 22 (by simp)).trans r22
  have g24 : m'.reg (Fin.ofNat 32 24) = w (pa m D g j + ai + bi) := (hkr 24 (by simp)).trans r24
  have g10 : m'.reg (Fin.ofNat 32 10) = neg (t + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .add (.var 25) (.lit 18446744073709551615)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 25 (by decide), r25]
    exact neg_succ (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine pwF_iff.mpr ⟨g, D, j, ai, bi, t + 1, hpre, he, hst.1, hlv, h512, hsl',
      ⟨hms', hj, hai, by omega⟩, ?_, ?_⟩
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [Pw.regs, RegsAre]
      refine ⟨g10, (hkr 19 (by simp)).trans r19, ?_, ?_, g22, (hkr 23 (by simp)).trans r23, g24,
        (hkr 26 (by simp)).trans r26, trivial⟩
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 20]
        show (Sym.bin .add (.var 20) (.lit 104)).eval _ = _
        simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 20 (by decide), r20]
        rw [add_w_add]; congr 2
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 21]
        show (Sym.bin .add (.var 21) (.lit 104)).eval _ = _
        simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 21 (by decide), r21]
        rw [add_w_add]; congr 2
  · have hb1 := bM_some (ri := 24) (rt := 10) (K := 5000) hsl' (by simp [Pw.slots]) hlv hl26 g22 hel g24
      (by omega) g10 (by omega)
    rw [hb0, hb1]; omega

theorem B10553.leaf_352c_1 : LeafGoal B10553.plan B10553.plan.cuts[212]! (B10553.plan.leaves addr% B10553 + 0x352c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨hms, hj, hai⟩, hb, hr⟩ := pwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, hj2⟩ := pair_bounds hlv hj
  have hlA := pairA_le (j := j) hlv h512
  have hbt : bi + t + 1 ≤ pe m D g j - pb m D g j := by obtain ⟨_, _, _, _, _, _, _, _, h⟩ := hms; exact h
  have hr' := hr
  simp only [Pw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh 23 (by decide),
    envF_vars cfg m mh 25 (by decide), r23, r25, beq_iff_eq] at hc0
  have hend : bi + t + 1 = pe m D g j - pb m D g j := by
    have := (end_iff (b := pb m D g j + bi) (e := pe m D g j) (t := t) (by omega) (by omega) (by omega)).1 hc0
    omega
  have hb0 := bM_some (ri := 24) (rt := 25) (K := 1000) hsl (by simp [Pw.slots]) hlv hl26 r22 hel r24
    (by omega) r25 (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hkr : ∀ r ∈ [9, 18, 22, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl <;> rfl
  have hms' : MS m m' D g j ai (bi + t + 1) :=
    ms_keep hst.2 (cache_keep hm' (by decide) (by rfl) hcom hpre hlA) hms
  have hsl'' : SlotsAre m' (frame cfg m) (Pw.slots m g D j ai .fin) := by
    simp only [Pw.slots] at hsl' ⊢
    exact SlotsAre.append (SlotsAre.left hsl') ⟨SlotsAre.get hsl' (by simp), SlotsAre.get hsl' (by simp),
      SlotsAre.get hsl' (by simp), trivial⟩
  have g22 : m'.reg (Fin.ofNat 32 22) = w (pe m D g j) := (hkr 22 (by simp)).trans r22
  have g24 : m'.reg (Fin.ofNat 32 24) = w (pa m D g j + ai + (bi + t + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 24]
    show (Sym.bin .add (.bin .sub (.var 24) (.var 25)) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 24 (by decide), v 25 (by decide), r24, r25]
    rw [w_sub_neg (t := t) (by omega), w_add_one]; congr 1; omega
  exit_intro
  all_goals dsimp only
  · exact he
  · refine pwF_iff.mpr ⟨g, D, j, ai, bi + t + 1, 0, hpre, he, hst.1, hlv, h512, hsl'',
      ⟨hms', hj, .inr hend⟩, ?_, ?_⟩
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [Pw.regs, RegsAre]
      refine ⟨?_, ?_, ?_, g22, ?_, g24, ?_, trivial⟩
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 12]; exact slot_init hsl (by simp [Pw.slots])
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 20]; exact slot_init hsl (by simp [Pw.slots, lvSlots])
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 21]; exact slot_init hsl (by simp [Pw.slots])
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 23]; exact slot_init hsl (by simp [Pw.slots])
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 25]; exact slot_init hsl (by simp [Pw.slots, lvSlots])
  · have hb1 := bM_none (ri := 24) (K := 4000) hsl'' (by simp [Pw.slots]) hlv hl26 g22 hel g24 (by omega)
    rw [hb0, hb1]; omega

/-! ## `B10553+0x3550`: after the `memcpy` of a cache element -/

theorem B10553.leaf_3550_0 : LeafGoal B10553.plan B10553.plan.cuts[213]! (B10553.plan.leaves addr% B10553 + 0x3550)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨hms, hj, hbt⟩, hb, hr⟩ := pwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, hj2⟩ := pair_bounds hlv hj
  have hlA := pairA_le (j := j) hlv h512
  have hai : ai + 1 ≤ pb m D g j - pa m D g j := by obtain ⟨_, _, _, _, _, _, _, h, _⟩ := hms; exact h
  have hr' := hr
  simp only [Pw.regs, RegsAre] at hr'
  obtain ⟨r22, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have s400 := slot_init hsl (off := 400) (v := w ai) (by simp [Pw.slots])
  have s408 := slot_init hsl (off := 408) (v := w (pb m D g j - pa m D g j)) (by simp [Pw.slots])
  have s368 := slot_init hsl (off := 368) (v := neg (pe m D g j)) (by simp [Pw.slots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s400, s408, w_add_one, bne_iff_ne, ne_eq] at hc0
  have hlt : ai + 1 < pb m D g j - pa m D g j := by
    rcases Nat.lt_or_ge (ai + 1) (pb m D g j - pa m D g j) with h | h
    · exact h
    · exact absurd (by rw [show ai + 1 = pb m D g j - pa m D g j by omega]) hc0
  have hb0 := bM_some (ri := 24) (rt := 25) (K := 1100) hsl (by simp [Pw.slots]) hlv hl26 r22 hel r24
    (by omega) r25 (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hkr : ∀ r ∈ [9, 18, 22, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl <;> rfl
  have hms' : MS m m' D g j (ai + 1) (bi + t) :=
    ms_keep hst.2 (cache_keep hm' (by decide) (by rfl) hcom hpre hlA) hms
  have hsl'' : SlotsAre m' (frame cfg m) (Pw.slots m g D j (ai + 1) .oh) := by
    simp only [Pw.slots] at hsl' ⊢
    exact SlotsAre.append (SlotsAre.left hsl') ⟨SlotsAre.get hsl' (by simp), SlotsAre.get hsl' (by simp),
      SlotsAre.get hsl' (by simp), SlotsAre.get hsl' (by simp), SlotsAre.get hsl' (by simp),
      SlotsAre.get hsl' (by simp), trivial⟩
  have g22 : m'.reg (Fin.ofNat 32 22) = w (pe m D g j) := (hkr 22 (by simp)).trans r22
  have g24 : m'.reg (Fin.ofNat 32 24) = w (pa m D g j + (ai + 1) + (bi + t)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 24]
    show (Sym.bin .add (.bin .sub (.var 24) (.var 25)) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 24 (by decide), v 25 (by decide), r24, r25]
    rw [w_sub_neg (t := t) (by omega), w_add_one]; congr 1; omega
  exit_intro
  all_goals dsimp only
  · exact he
  · refine pwF_iff.mpr ⟨g, D, j, ai + 1, bi + t, 0, hpre, he, hst.1, hlv, h512, hsl'',
      ⟨hms', hj, hlt, hbt⟩, ?_, ?_⟩
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [Pw.regs, RegsAre]
      refine ⟨?_, ?_, g22, g24, ?_, trivial⟩
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 12]
        show (Sym.bin .add (.init 0 400 8) (.lit 1)).eval _ = _
        simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s400, w_add_one]
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 13]; exact s368
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 26]
        show (Sym.bin .sub (.var 26) (.var 25)).eval _ = _
        simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 26 (by decide), v 25 (by decide), r26, r25]
        rw [w_sub_neg (t := t) (by omega), Nat.add_assoc]
  · have hb1 := bM_none (ri := 24) (K := 5100) hsl'' (by simp [Pw.slots]) hlv hl26 g22 hel g24 (by omega)
    rw [hb0, hb1]; omega

theorem B10553.leaf_3550_1 : LeafGoal B10553.plan B10553.plan.cuts[213]! (B10553.plan.leaves addr% B10553 + 0x3550)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨hms, hj, hbt⟩, hb, hr⟩ := pwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, hj2⟩ := pair_bounds hlv hj
  have hlA := pairA_le (j := j) hlv h512
  have hai : ai + 1 ≤ pb m D g j - pa m D g j := by obtain ⟨_, _, _, _, _, _, _, h, _⟩ := hms; exact h
  have hr' := hr
  simp only [Pw.regs, RegsAre] at hr'
  obtain ⟨r22, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have s400 := slot_init hsl (off := 400) (v := w ai) (by simp [Pw.slots])
  have s408 := slot_init hsl (off := 408) (v := w (pb m D g j - pa m D g j)) (by simp [Pw.slots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s400, s408, w_add_one, beq_iff_eq] at hc0
  have hend : ai + 1 = pb m D g j - pa m D g j := by
    have := congrArg BitVec.toNat hc0
    rw [w_toNat (by omega), w_toNat (by omega)] at this; exact this
  have hb0 := bM_some (ri := 24) (rt := 25) (K := 1100) hsl (by simp [Pw.slots]) hlv hl26 r22 hel r24
    (by omega) r25 (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hkr : ∀ r ∈ [9, 18, 22, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl <;> rfl
  have hms' : MS m m' D g j (ai + 1) (bi + t) :=
    ms_keep hst.2 (cache_keep hm' (by decide) (by rfl) hcom hpre hlA) hms
  have hsl'' : SlotsAre m' (frame cfg m) (Pw.slots m g D j (ai + 1) .fin) := by
    simp only [Pw.slots] at hsl' ⊢
    exact SlotsAre.append (SlotsAre.left hsl') ⟨SlotsAre.get hsl' (by simp), SlotsAre.get hsl' (by simp),
      SlotsAre.get hsl' (by simp), trivial⟩
  have g22 : m'.reg (Fin.ofNat 32 22) = w (pe m D g j) := (hkr 22 (by simp)).trans r22
  have g24 : m'.reg (Fin.ofNat 32 24) = w (pa m D g j + (ai + 1) + (bi + t)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 24]
    show (Sym.bin .add (.bin .sub (.var 24) (.var 25)) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 24 (by decide), v 25 (by decide), r24, r25]
    rw [w_sub_neg (t := t) (by omega), w_add_one]; congr 1; omega
  exit_intro
  all_goals dsimp only
  · exact he
  · refine pwF_iff.mpr ⟨g, D, j, ai + 1, bi + t, 0, hpre, he, hst.1, hlv, h512, hsl'',
      ⟨hms', hj, .inl hend⟩, ?_, ?_⟩
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [Pw.regs, RegsAre]
      refine ⟨?_, ?_, ?_, g22, ?_, g24, ?_, trivial⟩
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 12, hend]; exact s408
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 20]; exact slot_init hsl (by simp [Pw.slots, lvSlots])
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 21]; exact slot_init hsl (by simp [Pw.slots])
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 23]; exact slot_init hsl (by simp [Pw.slots])
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 25]; exact slot_init hsl (by simp [Pw.slots, lvSlots])
  · have hb1 := bM_none (ri := 24) (K := 4000) hsl'' (by simp [Pw.slots]) hlv hl26 g22 hel g24 (by omega)
    rw [hb0, hb1]; omega

end ZesuExec.Fn.SortBlock.C10553
