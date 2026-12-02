import ZesuExec.Fn.SortBlock.C10553.QwModel

/-!
# `sort.block.block__anon_10553`: the 4-way cache branch's stage 1 `mergeInto` (programme plan S28)

`A1` and `B1` (items) merged into `cache[0, c-a)`:

* `B10553+0x246c` (outer loop head) → `B10553+0x24a8` (`t = 0`, slot 304 := `ai + bi`);
* `B10553+0x24a8` → the comparator `lt(items[b+bi+t], items[a+ai])` → `B10553+0x24b8`;
* `B10553+0x24b8`: true → `memcpy` of `B1`'s element (`B10553+0x24d8`), false → of `A1`'s (`B10553+0x24fc`);
* `B10553+0x24d8` → `B10553+0x24a8` (`t + 1`) or, `B1` used up, `memcpy` of the rest of `A1` → `B10553+0x2620`;
* `B10553+0x24fc` → `B10553+0x246c` or, `A1` used up, `memcpy` of the rest of `B1` → `B10553+0x2620`;
* `B10553+0x2620` (stage 1 done) → the comparator `lt(items[e-1], items[c])` → `B10553+0x2674`.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Inv MergeOf inv_done)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

/-! ## Helpers -/

/-- Registers across a `memcpy` (which keeps them all). -/
theorem qwB_regs {m' m'' : Machine} (hrk : ∀ r, m''.reg r = m'.reg r) :
    ∀ {l : List (Nat × Word)}, RegsAre m' l → RegsAre m'' l
  | [], _ => trivial
  | _ :: _, ⟨h, hs⟩ => ⟨(hrk _).trans h, qwB_regs hrk hs⟩

/-- The merge progress `prSR 304 24 k`: slot 304 plus register 24 plus `k`. -/
theorem qwB_pr {m mh : Machine} {L : List (Nat × Word)} {x t k : Nat} (hs : SlotsAre mh (frame cfg m) L)
    (h304 : (304, w x) ∈ L) (h24 : mh.reg (Fin.ofNat 32 24) = w t) (hx : x < 2 ^ 64) (ht : t < 2 ^ 64) :
    prSR 304 24 k m mh = x + t + k := by
  simp only [prSR]; rw [MergeInPlace.u64_frame (SlotsAre.get hs h304), h24, w_toNat hx, w_toNat ht]

section
variable {m : Machine} {D g j : Nat} {Gc Ch : Nat → Nat → Byte} {ai bi : Nat}

/-- `mergeInto` copies `B1`'s next element `items[b+bi]` to `cache[ai+bi]`. -/
theorem qwB_takeB (hM : M1 m D g j Gc Ch ai bi) (hai : ai < qv m D g j 1 - qv m D g j 0)
    (hbi : bi < qv m D g j 2 - qv m D g j 1)
    (hlt : ltR Gc (qv m D g j 1 + bi) (qv m D g j 0 + ai) = true) {d s : Nat} (hd : d = ai + bi)
    (hs : s = qv m D g j 1 + bi) :
    M1 m D g j Gc (cpyG Ch Gc d s 1) ai (bi + 1) := by
  subst hd hs
  obtain ⟨hI, h1, h2⟩ := hM
  refine ⟨?_, h1, by omega⟩
  have eA := drop_rowsAt_cons (E := cfg.E) Gc (a := qv m D g j 0) hai
  have eB := drop_rowsAt_cons (E := cfg.E) Gc (a := qv m D g j 1) hbi
  have hc := rowsAt_cpy_snoc (E := cfg.E) Ch Gc 0 (ai + bi) (qv m D g j 1 + bi)
  rw [Nat.zero_add] at hc
  have hI' : Inv cfg.key (qr m D g j Gc 0) (qr m D g j Gc 1) (rowsAt cfg.E Ch 0 (ai + bi))
      (row cfg.E Gc (qv m D g j 0 + ai) :: (qr m D g j Gc 0).drop (ai + 1))
      (row cfg.E Gc (qv m D g j 1 + bi) :: (qr m D g j Gc 1).drop (bi + 1)) := by
    rw [← eA, ← eB]; exact hI
  have := inv_takeB hI' hlt
  rw [← eA, ← hc] at this
  rw [show ai + (bi + 1) = ai + bi + 1 by omega]; exact this

/-- `mergeInto` copies `A1`'s next element `items[a+ai]` to `cache[ai+bi]`. -/
theorem qwB_takeA (hM : M1 m D g j Gc Ch ai bi) (hai : ai < qv m D g j 1 - qv m D g j 0)
    (hbi : bi < qv m D g j 2 - qv m D g j 1)
    (hlt : ltR Gc (qv m D g j 1 + bi) (qv m D g j 0 + ai) = false) {d s : Nat} (hd : d = ai + bi)
    (hs : s = qv m D g j 0 + ai) :
    M1 m D g j Gc (cpyG Ch Gc d s 1) (ai + 1) bi := by
  subst hd hs
  obtain ⟨hI, h1, h2⟩ := hM
  refine ⟨?_, by omega, h2⟩
  have eA := drop_rowsAt_cons (E := cfg.E) Gc (a := qv m D g j 0) hai
  have eB := drop_rowsAt_cons (E := cfg.E) Gc (a := qv m D g j 1) hbi
  have hc := rowsAt_cpy_snoc (E := cfg.E) Ch Gc 0 (ai + bi) (qv m D g j 0 + ai)
  rw [Nat.zero_add] at hc
  have hI' : Inv cfg.key (qr m D g j Gc 0) (qr m D g j Gc 1) (rowsAt cfg.E Ch 0 (ai + bi))
      (row cfg.E Gc (qv m D g j 0 + ai) :: (qr m D g j Gc 0).drop (ai + 1))
      (row cfg.E Gc (qv m D g j 1 + bi) :: (qr m D g j Gc 1).drop (bi + 1)) := by
    rw [← eA, ← eB]; exact hI
  have := inv_takeA hI' hlt
  rw [← eB, ← hc] at this
  rw [show ai + 1 + bi = ai + bi + 1 by omega]; exact this

/-- `B1` used up: the rest of `A1` copied after the merged prefix finishes stage 1. -/
theorem qwB_doneB (hM : M1 m D g j Gc Ch ai bi) (hbi : bi = qv m D g j 2 - qv m D g j 1)
    (hab : qv m D g j 0 ≤ qv m D g j 1) (hbc : qv m D g j 1 ≤ qv m D g j 2) {d s n : Nat}
    (hd : d = ai + bi) (hs : s = qv m D g j 0 + ai) (hn : n = qv m D g j 1 - qv m D g j 0 - ai) :
    St1 m D g j Gc (cpyG Ch Gc d s n) := by
  subst hd hs hn
  obtain ⟨hI, h1, h2⟩ := hM
  have e := rowsAt_cpy_app (E := cfg.E) Ch Gc 0 (ai + bi) (qv m D g j 0 + ai)
    (qv m D g j 1 - qv m D g j 0 - ai)
  rw [Nat.zero_add, show ai + bi + (qv m D g j 1 - qv m D g j 0 - ai) = qv m D g j 2 - qv m D g j 0 by omega] at e
  have hA : (qr m D g j Gc 0).drop ai =
      rowsAt cfg.E Gc (qv m D g j 0 + ai) (qv m D g j 1 - qv m D g j 0 - ai) := drop_rowsAt _ _ _ _
  have hB : (qr m D g j Gc 1).drop bi = [] := by
    show (rowsAt cfg.E Gc (qv m D g j 1) (qv m D g j 2 - qv m D g j 1)).drop bi = []
    rw [drop_rowsAt, show qv m D g j 2 - qv m D g j 1 - bi = 0 by omega]; rfl
  have := inv_done hI (.inr hB)
  rw [hA, hB, List.append_nil] at this
  show MergeOf _ _ _ (rowsAt cfg.E _ 0 (qv m D g j 2 - qv m D g j 0))
  rw [e]; exact this

/-- `A1` used up: the rest of `B1` copied after the merged prefix finishes stage 1. -/
theorem qwB_doneA (hM : M1 m D g j Gc Ch ai bi) (hai : ai = qv m D g j 1 - qv m D g j 0)
    (hab : qv m D g j 0 ≤ qv m D g j 1) (hbc : qv m D g j 1 ≤ qv m D g j 2) {d s n : Nat}
    (hd : d = ai + bi) (hs : s = qv m D g j 1 + bi) (hn : n = qv m D g j 2 - qv m D g j 1 - bi) :
    St1 m D g j Gc (cpyG Ch Gc d s n) := by
  subst hd hs hn
  obtain ⟨hI, h1, h2⟩ := hM
  have e := rowsAt_cpy_app (E := cfg.E) Ch Gc 0 (ai + bi) (qv m D g j 1 + bi)
    (qv m D g j 2 - qv m D g j 1 - bi)
  rw [Nat.zero_add, show ai + bi + (qv m D g j 2 - qv m D g j 1 - bi) = qv m D g j 2 - qv m D g j 0 by omega] at e
  have hA : (qr m D g j Gc 0).drop ai = [] := by
    show (rowsAt cfg.E Gc (qv m D g j 0) (qv m D g j 1 - qv m D g j 0)).drop ai = []
    rw [drop_rowsAt, show qv m D g j 1 - qv m D g j 0 - ai = 0 by omega]; rfl
  have hB : (qr m D g j Gc 1).drop bi =
      rowsAt cfg.E Gc (qv m D g j 1 + bi) (qv m D g j 2 - qv m D g j 1 - bi) := drop_rowsAt _ _ _ _
  have := inv_done hI (.inl hA)
  rw [hA, hB, List.append_nil] at this
  show MergeOf _ _ _ (rowsAt cfg.E _ 0 (qv m D g j 2 - qv m D g j 0))
  rw [e]; exact this

end

/-! ## `B10553+0x246c` → `B10553+0x24a8` -/

theorem B10553.leaf_246c_0 : LeafGoal B10553.plan B10553.plan.cuts[221]! (B10553.plan.leaves addr% B10553 + 0x246c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hM, hai, hbi⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r10, r12, r19, r22, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 3) (K := 3400) (pr := prR 12) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have hp0 : prR 12 m mh = ai + bi := by simp only [prR]; rw [r12, w_toNat (by omega)]
  refine ⟨by simp, by dsimp only; rw [hb0, hp0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hsl'' : SlotsAre m' (frame cfg m) (Qw.slots m g D j ai bi .m1i) := by
    refine slots_sub (SlotsAre.append (slotsAre_keep hm' (by decide) (by rfl) hsl)
      (L' := [(304, w (ai + bi))]) ⟨?_, trivial⟩) (by mem_sub)
    exact frameU64_val hm' (by decide) (sv := .var 12) rfl (by decide) (by rw [Sym.eval_var, v 12 (by decide), r12])
  have g24 : m'.reg (Fin.ofNat 32 24) = w 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 24]; rfl
  exit_intro
  all_goals dsimp only
  · exact he
  · refine qwF_iff.mpr ⟨g, D, j, ai, bi, 0, hpre, he, hst.1, hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, Ch, ⟨⟨hinv, hs'⟩, hC'⟩, hM, hai, hbi⟩, ?_, ?_⟩
    · simp only [pwBase, RegsAre]
      exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
        (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, trivial⟩
    · simp only [Qw.regs, RegsAre, Nat.add_zero]
      refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19, ?_, ?_, ?_, g24, ?_, ?_, trivial⟩
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 20]
        show (Sym.bin .add (.var 9) (.bin .mul (.var 19) (.var 27))).eval _ = _
        simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 19 (by decide), v 27 (by decide),
          r9, r19, r27, ptr_mul, BitVec.add_zero]
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 22]
        show (Sym.bin .add (.var 9) (.bin .mul (.var 22) (.var 27))).eval _ = _
        simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 22 (by decide), v 27 (by decide),
          r9, r22, r27, ptr_mul, BitVec.add_zero]
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 23]
        show (Sym.bin .add (.ptr 0 424) (.bin .mul (.var 12) (.var 27))).eval _ = _
        simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 12 (by decide), v 27 (by decide), r12, r27,
          cbase_eq, ptr_mul]
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 25]
        show (Sym.bin .sub (.var 10) (.var 19)).eval _ = _
        simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 10 (by decide), v 19 (by decide), r10, r19]
        exact w_sub (by omega) (by omega)
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 26]
        show (Sym.var 22).eval _ = _
        rw [Sym.eval_var, v 22 (by decide), r22]
  · have hb1 := bQ_eq (W := 3) (K := 2900) (pr := prSR 304 24 0) (e := qv m D g j 4) hsl''
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    have h304 : (304, w (ai + bi)) ∈ Qw.slots m g D j ai bi .m1i := by simp [Qw.slots]
    have hp1 : prSR 304 24 0 m m' = ai + bi := by
      simp only [prSR]
      rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' h304), g24, w_toNat (by omega), w_toNat (by omega)]
      omega
    rw [hb0, hb1, hp0, hp1]; omega

/-! ## `B10553+0x24a8` → the comparator → `B10553+0x24b8` -/

theorem B10553.leaf_24a8_0 : LeafGoal B10553.plan B10553.plan.cuts[222]! (B10553.plan.leaves addr% B10553 + 0x24a8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hM, hai, hbi⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb0 := bQ_eq (W := 3) (K := 2900) (pr := prSR 304 24 0) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have hp0 := qwB_pr (k := 0) (x := ai + bi) (t := t) hsl (by simp [Qw.slots]) r24 (by omega) (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0, hp0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x24b8 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (qv m D g j 1 + bi + t)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 20).eval _ = _
    rw [Sym.eval_var, v 20 (by decide), r20, cfgE]
  have g11 : m'.reg 11 = ptr m + w (cfg.E * (qv m D g j 0 + ai)) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 22).eval _ = _
    rw [Sym.eval_var, v 22 (by decide), r22, cfgE]
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j ai bi t .m1r) := by
    have hb' := hb
    simp only [pwBase, RegsAre] at hb'
    obtain ⟨r9, r18, r27, -⟩ := hb'
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19,
      (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20, (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22,
      (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23, (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hs' (by omega) (by omega) (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := call_post hpre hst.1 hs' (by omega) (by omega) g10 g11 hpost
  all_goals have hS'' := slotsW_call hpre hst.1 hpost hsl' rfl
  all_goals have hR'' := regsW_call hq'.2.2.2.2 rfl hR
  all_goals rw [regsAre_append] at hR''
  · rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre,
      by rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hq'.1, hlv, ⟨hq, hj⟩, hS'',
      ⟨Gc, Ch, ⟨⟨hinv, hq'.2.1⟩, cacheQ_call hpre (call_post_gen hpre hst.1 hpost).2.1 hC'⟩, hM, hai, hbi,
        hq'.2.2.1⟩, hR''.1, hR''.2⟩
  · have hb1 := bQ_eq (W := 3) (K := 2400) (pr := prSR 304 24 0) (e := qv m D g j 4) hS''
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    have hp1 := qwB_pr (k := 0) (x := ai + bi) (t := t) hS'' (by simp [Qw.slots]) (regsAre_get hR''.2 (by simp [Qw.regs])) (by omega)
      (by omega)
    rw [hb0, hb1, hp0, hp1]; simp only [ltC, BaLessThan.bound]; omega

/-! ## `B10553+0x24b8`: the comparator's result → one element copied into the cache -/

theorem B10553.leaf_24b8_1 : LeafGoal B10553.plan B10553.plan.cuts[223]! (B10553.plan.leaves addr% B10553 + 0x24b8)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hM, hai, hbi, h10⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb0 := bQ_eq (W := 3) (K := 2400) (pr := prSR 304 24 0) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have hp0 := qwB_pr (k := 0) (x := ai + bi) (t := t) hsl (by simp [Qw.slots]) r24 (by omega) (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0, hp0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x24d8 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = cp m (ai + bi + t) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 23).eval _ = _
    rw [Sym.eval_var, v 23 (by decide), r23]
  have g11 : m'.reg 11 = ip m (qv m D g j 1 + bi + t) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 20).eval _ = _
    rw [Sym.eval_var, v 20 (by decide), r20]
  have g12 : m'.reg 12 = w (104 * 1) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]; rfl
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j ai bi t .m1b) := by
    have hb' := hb
    simp only [pwBase, RegsAre] at hb'
    obtain ⟨r9, r18, r27, -⟩ := hb'
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19,
      (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20, ?_, (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22,
      (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26, trivial⟩
    rw [ZesuExec.Fn.Rotate.reg_at hm' 21]
    show (Sym.bin .add (.var 23) (.lit 104)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 23 (by decide), r23]
    rw [add_w_add]; congr 2
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega)
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hsk, hrk⟩ := cpyIC hpre hst.1 hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x24d8 := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' := hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl'
  all_goals have hR'' := qwB_regs hrk hR
  all_goals rw [regsAre_append] at hR''
  · exact hpc''
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hS'',
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩,
        qwB_takeB (bi := bi + t) hM hai hbi (by rw [← Nat.add_assoc]; exact hlt) (by omega) (by omega), hai⟩,
      hR''.1, hR''.2⟩
  · have hb1 := bQ_eq (W := 3) (K := 3000) (pr := prSR 304 24 1) (e := qv m D g j 4) hS''
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    have hp1 := qwB_pr (k := 1) (x := ai + bi) (t := t) hS'' (by simp [Qw.slots]) (regsAre_get hR''.2 (by simp [Qw.regs])) (by omega)
      (by omega)
    rw [hb0, hb1, hp0, hp1]; simp only [Callee.memcpy]; omega

theorem B10553.leaf_24b8_0 : LeafGoal B10553.plan B10553.plan.cuts[223]! (B10553.plan.leaves addr% B10553 + 0x24b8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hM, hai, hbi, h10⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb0 := bQ_eq (W := 3) (K := 2400) (pr := prSR 304 24 0) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have hp0 := qwB_pr (k := 0) (x := ai + bi) (t := t) hsl (by simp [Qw.slots]) r24 (by omega) (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0, hp0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x24fc := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = cp m (ai + bi + t) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 23).eval _ = _
    rw [Sym.eval_var, v 23 (by decide), r23]
  have g11 : m'.reg 11 = ip m (qv m D g j 0 + ai) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 22).eval _ = _
    rw [Sym.eval_var, v 22 (by decide), r22]
  have g12 : m'.reg 12 = w (104 * 1) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]; rfl
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j ai bi t .m1a) := by
    have hb' := hb
    simp only [pwBase, RegsAre] at hb'
    obtain ⟨r9, r18, r27, -⟩ := hb'
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19,
      (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20, ?_, (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22,
      (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26, trivial⟩
    rw [ZesuExec.Fn.Rotate.reg_at hm' 21]
    show (Sym.bin .add (.var 23) (.lit 104)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 23 (by decide), r23]
    rw [add_w_add]; congr 2
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega)
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hsk, hrk⟩ := cpyIC hpre hst.1 hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x24fc := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' := hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl'
  all_goals have hR'' := qwB_regs hrk hR
  all_goals rw [regsAre_append] at hR''
  · exact hpc''
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hS'',
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩,
        qwB_takeA (bi := bi + t) hM hai hbi (by rw [← Nat.add_assoc]; exact hlt) (by omega) (by omega), hbi⟩,
      hR''.1, hR''.2⟩
  · have hb1 := bQ_eq (W := 3) (K := 3500) (pr := prSR 304 24 1) (e := qv m D g j 4) hS''
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    have hp1 := qwB_pr (k := 1) (x := ai + bi) (t := t) hS'' (by simp [Qw.slots]) (regsAre_get hR''.2 (by simp [Qw.regs])) (by omega)
      (by omega)
    rw [hb0, hb1, hp0, hp1]; simp only [Callee.memcpy]; omega

/-! ## `B10553+0x24d8`: after `B1`'s element -/

theorem B10553.leaf_24d8_0 : LeafGoal B10553.plan B10553.plan.cuts[224]! (B10553.plan.leaves addr% B10553 + 0x24d8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hM, hai⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hbt : bi + t + 1 ≤ qv m D g j 2 - qv m D g j 1 := hM.2.2
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r24, r25, r26, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh 24 (by decide),
    envF_vars cfg m mh 25 (by decide), r24, r25, w_add_one, bne_iff_ne, ne_eq] at hc0
  have hlt : bi + t + 1 < qv m D g j 2 - qv m D g j 1 := by
    rcases Nat.lt_or_ge (bi + t + 1) (qv m D g j 2 - qv m D g j 1) with h | h
    · exact h
    · exact absurd (by rw [show qv m D g j 2 - (qv m D g j 1 + bi) = t + 1 by omega]) hc0
  have hb0 := bQ_eq (W := 3) (K := 3000) (pr := prSR 304 24 1) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have hp0 := qwB_pr (k := 1) (x := ai + bi) (t := t) hsl (by simp [Qw.slots]) r24 (by omega) (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0, hp0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have g24 : m'.reg (Fin.ofNat 32 24) = w (t + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 24]
    show (Sym.bin .add (.var 24) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 24 (by decide), r24, w_add_one]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine qwF_iff.mpr ⟨g, D, j, ai, bi, t + 1, hpre, he, hst.1, hlv, ⟨hq, hj⟩, hsl',
      ⟨Gc, Ch, ⟨⟨hinv, hs'⟩, hC'⟩, hM, hai, by omega⟩, ?_, ?_⟩
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨r9, r18, r27, -⟩ := hb'
      exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
        (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, trivial⟩
    · simp only [Qw.regs, RegsAre]
      refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19, ?_, (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22, ?_,
        g24, (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26, trivial⟩
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 20]
        show (Sym.bin .add (.var 20) (.lit 104)).eval _ = _
        simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 20 (by decide), r20]
        rw [add_w_add]; congr 2
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 23]
        show (Sym.var 21).eval _ = _
        rw [Sym.eval_var, v 21 (by decide), r21]; simp only [Nat.add_assoc]
  · have hb1 := bQ_eq (W := 3) (K := 2900) (pr := prSR 304 24 0) (e := qv m D g j 4) hsl'
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    have hp1 := qwB_pr (k := 0) (x := ai + bi) (t := t + 1) hsl' (by simp [Qw.slots]) g24 (by omega) (by omega)
    rw [hb0, hb1, hp0, hp1]; omega

theorem B10553.leaf_24d8_1 : LeafGoal B10553.plan B10553.plan.cuts[224]! (B10553.plan.leaves addr% B10553 + 0x24d8)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hM, hai⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hbt : bi + t + 1 ≤ qv m D g j 2 - qv m D g j 1 := hM.2.2
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh 24 (by decide),
    envF_vars cfg m mh 25 (by decide), r24, r25, w_add_one, beq_iff_eq] at hc0
  have hend : bi + t + 1 = qv m D g j 2 - qv m D g j 1 := by
    have := congrArg BitVec.toNat hc0
    rw [w_toNat (by omega), w_toNat (by omega)] at this; omega
  have hb0 := bQ_eq (W := 3) (K := 3000) (pr := prSR 304 24 1) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have hp0 := qwB_pr (k := 1) (x := ai + bi) (t := t) hsl (by simp [Qw.slots]) r24 (by omega) (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0, hp0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j 0 0 .s1m) :=
    slots_sub (slotsAre_keep hm' (by decide) (by rfl) hsl) (by mem_sub)
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2620 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = cp m (ai + bi + t + 1) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 21).eval _ = _
    rw [Sym.eval_var, v 21 (by decide), r21]
  have g11 : m'.reg 11 = ip m (qv m D g j 0 + ai) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 22).eval _ = _
    rw [Sym.eval_var, v 22 (by decide), r22]
  have g12 : m'.reg 12 = w (104 * (qv m D g j 1 - (qv m D g j 0 + ai))) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .mul (.bin .sub (.init 0 288 8) (.var 26)) (.var 27)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 26 (by decide), v 27 (by decide), r26, r27,
      slot_init hsl (off := 288) (v := w (qv m D g j 1)) (by simp [Qw.slots])]
    rw [w_sub (by omega) (by omega), w_mul, Nat.mul_comm]
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .s1m) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, ?_, trivial⟩
    rw [ZesuExec.Fn.Rotate.reg_at hm' 25]
    exact slot_init hsl (by simp [Qw.slots, qBase, lvSlots])
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega)
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hsk, hrk⟩ := cpyIC hpre hst.1 hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x2620 := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' := hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl'
  all_goals have hR'' := qwB_regs hrk hR
  all_goals rw [regsAre_append] at hR''
  · exact hpc''
  · exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hS'',
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩,
        qwB_doneB (bi := bi + t + 1) hM (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩,
      hR''.1, hR''.2⟩
  · have hb1 := bQ_eq (W := 2) (K := 5000) (pr := prZ) (e := qv m D g j 4) hS''
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1, hp0]; simp only [Callee.memcpy, prZ]; omega

/-! ## `B10553+0x24fc`: after `A1`'s element -/

theorem B10553.leaf_24fc_0 : LeafGoal B10553.plan B10553.plan.cuts[225]! (B10553.plan.leaves addr% B10553 + 0x24fc)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hM, hbi⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hai : ai + 1 ≤ qv m D g j 1 - qv m D g j 0 := hM.2.1
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r24, r25, r26, -⟩ := hr'
  have s288 := slot_init hsl (off := 288) (v := w (qv m D g j 1)) (by simp [Qw.slots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh 26 (by decide),
    r26, s288, w_add_one, bne_iff_ne, ne_eq] at hc0
  have hlt : ai + 1 < qv m D g j 1 - qv m D g j 0 := by
    rcases Nat.lt_or_ge (ai + 1) (qv m D g j 1 - qv m D g j 0) with h | h
    · exact h
    · exact absurd (by rw [show qv m D g j 0 + ai + 1 = qv m D g j 1 by omega]) hc0
  have hb0 := bQ_eq (W := 3) (K := 3500) (pr := prSR 304 24 1) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have hp0 := qwB_pr (k := 1) (x := ai + bi) (t := t) hsl (by simp [Qw.slots]) r24 (by omega) (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0, hp0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j (ai + 1) (bi + t) .m1o) :=
    slots_sub (slotsAre_keep hm' (by decide) (by rfl) hsl) (by mem_sub)
  have g12 : m'.reg (Fin.ofNat 32 12) = w (ai + 1 + (bi + t)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .add (.bin .add (.init 0 304 8) (.var 24)) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 24 (by decide), r24,
      slot_init hsl (off := 304) (v := w (ai + bi)) (by simp [Qw.slots]), w_add]
    congr 1; omega
  exit_intro
  all_goals dsimp only
  · exact he
  · refine qwF_iff.mpr ⟨g, D, j, ai + 1, bi + t, 0, hpre, he, hst.1, hlv, ⟨hq, hj⟩, hsl',
      ⟨Gc, Ch, ⟨⟨hinv, hs'⟩, hC'⟩, hM, hlt, hbi⟩, ?_, ?_⟩
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨r9, r18, r27, -⟩ := hb'
      exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
        (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, trivial⟩
    · simp only [Qw.regs, RegsAre]
      refine ⟨?_, g12, ?_, ?_, trivial⟩
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 10]; exact slot_init hsl (by simp [Qw.slots])
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 19]
        show (Sym.bin .add (.var 19) (.var 24)).eval _ = _
        simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 19 (by decide), v 24 (by decide), r19, r24, w_add,
          Nat.add_assoc]
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 22]
        show (Sym.bin .add (.var 26) (.lit 1)).eval _ = _
        simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 26 (by decide), r26, w_add_one,
          Nat.add_assoc]
  · have hb1 := bQ_eq (W := 3) (K := 3400) (pr := prR 12) (e := qv m D g j 4) hsl'
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    have hp1 : prR 12 m m' = ai + 1 + (bi + t) := by simp only [prR]; rw [g12, w_toNat (by omega)]
    rw [hb0, hb1, hp0, hp1]; omega

theorem B10553.leaf_24fc_1 : LeafGoal B10553.plan B10553.plan.cuts[225]! (B10553.plan.leaves addr% B10553 + 0x24fc)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hM, hbi⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hai : ai + 1 ≤ qv m D g j 1 - qv m D g j 0 := hM.2.1
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have s288 := slot_init hsl (off := 288) (v := w (qv m D g j 1)) (by simp [Qw.slots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh 26 (by decide),
    r26, s288, w_add_one, beq_iff_eq] at hc0
  have hend : ai + 1 = qv m D g j 1 - qv m D g j 0 := by
    have := congrArg BitVec.toNat hc0
    rw [w_toNat (by omega), w_toNat (by omega)] at this; omega
  have hb0 := bQ_eq (W := 3) (K := 3500) (pr := prSR 304 24 1) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have hp0 := qwB_pr (k := 1) (x := ai + bi) (t := t) hsl (by simp [Qw.slots]) r24 (by omega) (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0, hp0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j 0 0 .s1m) :=
    slots_sub (slotsAre_keep hm' (by decide) (by rfl) hsl) (by mem_sub)
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2620 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = cp m (ai + bi + t + 1) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 21).eval _ = _
    rw [Sym.eval_var, v 21 (by decide), r21]
  have g11 : m'.reg 11 = ip m (qv m D g j 1 + bi + t) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 20).eval _ = _
    rw [Sym.eval_var, v 20 (by decide), r20]
  have g12 : m'.reg 12 = w (104 * (qv m D g j 2 - (qv m D g j 1 + bi) - t)) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .mul (.bin .sub (.var 25) (.var 24)) (.var 27)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 24 (by decide), v 25 (by decide), v 27 (by decide),
      r24, r25, r27]
    rw [w_sub (by omega) (by omega), w_mul, Nat.mul_comm]
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .s1m) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, ?_, trivial⟩
    rw [ZesuExec.Fn.Rotate.reg_at hm' 25]
    exact slot_init hsl (by simp [Qw.slots, qBase, lvSlots])
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega)
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hsk, hrk⟩ := cpyIC hpre hst.1 hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x2620 := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' := hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl'
  all_goals have hR'' := qwB_regs hrk hR
  all_goals rw [regsAre_append] at hR''
  · exact hpc''
  · exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hS'',
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩,
        qwB_doneA (ai := ai + 1) (bi := bi + t) hM (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)⟩,
      hR''.1, hR''.2⟩
  · have hb1 := bQ_eq (W := 2) (K := 5000) (pr := prZ) (e := qv m D g j 4) hS''
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1, hp0]; simp only [Callee.memcpy, prZ]; omega

/-! ## `B10553+0x2620` (stage 1 done) → the comparator `lt(items[e-1], items[c])` → `B10553+0x2674` -/

theorem B10553.leaf_2620_0 : LeafGoal B10553.plan B10553.plan.cuts[230]! (B10553.plan.leaves addr% B10553 + 0x2620)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hS1⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r25, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 2) (K := 5000) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j 0 0 .r5) :=
    slots_sub (slotsAre_keep hm' (by decide) (by rfl) hsl) (by mem_sub)
  have s408 := slot_init hsl (off := 408) (v := w (qv m D g j 4)) (by simp [Qw.slots, qGeo])
  have s392 := slot_init hsl (off := 392) (v := w (104 * qv m D g j 2)) (by simp [Qw.slots])
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2674 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have eC : (Sym.bin .add (.var 9) (.init 0 392 8)).eval (envF cfg m mh) = ptr m + w (cfg.E * qv m D g j 2) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), r9, s392, BitVec.add_zero, cfgE]
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (qv m D g j 4 - 1)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .add (.var 25) (.bin .mul (.init 0 408 8) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 25 (by decide), v 27 (by decide), r25, r27, s408, pm]
    rw [pm_mul _ (by omega), cfgE]
  have g11 : m'.reg 11 = ptr m + w (cfg.E * qv m D g j 2) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]; exact eC
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .r5) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, ?_, ?_, ?_, ?_, ?_,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 19]; exact slot_init hsl (by simp [Qw.slots])
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 20]; exact eC
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 21]; exact slot_init hsl (by simp [Qw.slots])
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 22]; exact slot_init hsl (by simp [Qw.slots])
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 24]; exact s408
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hs' (by omega) (by omega) (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := call_post hpre hst.1 hs' (by omega) (by omega) g10 g11 hpost
  all_goals have hS'' := slotsW_call hpre hst.1 hpost hsl' rfl
  all_goals have hR'' := regsW_call hq'.2.2.2.2 rfl hR
  all_goals rw [regsAre_append] at hR''
  · rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre,
      by rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hq'.1, hlv, ⟨hq, hj⟩, hS'',
      ⟨Gc, Ch, ⟨⟨hinv, hq'.2.1⟩, cacheQ_call hpre (call_post_gen hpre hst.1 hpost).2.1 hC'⟩, hS1,
        hq'.2.2.1⟩, hR''.1, hR''.2⟩
  · have hb1 := bQ_eq (W := 2) (K := 4500) (pr := prZ) (e := qv m D g j 4) hS''
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1]; simp only [ltC, BaLessThan.bound, prZ]; omega

end ZesuExec.Fn.SortBlock.C10553
