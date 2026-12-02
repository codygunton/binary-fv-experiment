import ZesuExec.Fn.SortBlock.C10553.QwModel

/-!
# `sort.block.block__anon_10553`: the 4-way cache branch's stage 3 `mergeInto` (programme plan S28)

The cache's halves `qC1 = cache[0, c-a)`, `qC2 = cache[c-a, e-a)` merged back into `items[a, e)`:

* `B10553+0x2a84` (outer head) → `B10553+0x2ac8` (`t = 0`, slot 392 := `ai + bi`);
* `B10553+0x2ac8` → the comparator on `cache[c-a+bi+t]`, `cache[ai]` → `B10553+0x2ad8`;
* `B10553+0x2ad8`: `memcpy` of the smaller element into `items[a+ai+bi+t]` (`inv_takeB`/`inv_takeA`);
* `B10553+0x2af8` (after a `C2` element): next inner step, or `C2` exhausted: the rest of `C1` copied;
* `B10553+0x2b1c` (after a `C1` element): next outer step, or `C1` exhausted: the rest of `C2` copied;
  the quad done (`quad_done`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Inv MergeOf inv_done)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

/-- Merge progress `prSR 392 26 k` read off slot 392 and register 26. -/
theorem qwF_prSR {m mh : Machine} {L : List (Nat × Word)} {x t k : Nat} (hs : SlotsAre mh (frame cfg m) L)
    (h : (392, w x) ∈ L) (hx : x < 2 ^ 64) (h26 : mh.reg (Fin.ofNat 32 26) = w t) (ht : t < 2 ^ 64) :
    prSR 392 26 k m mh = x + t + k := by
  unfold prSR; rw [MergeInPlace.u64_frame (SlotsAre.get hs h), h26, w_toNat hx, w_toNat ht]

/-- The quad's ends: `e - a ≤ 512` on a 4-way level. -/
theorem qwF_span {m : Machine} {g D j : Nat} (hlv : LvOk m g D) (hq : QwOk m g D) (hj : 4 * j * g < D) :
    qv m D g j 4 - qv m D g j 0 ≤ 512 := by
  obtain ⟨-, -, -, -, -, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have := hq.1; omega

/-! ## `B10553+0x2a84`: the outer head → the inner head -/

theorem B10553.leaf_2a84_0 : LeafGoal B10553.plan B10553.plan.cuts[245]! (B10553.plan.leaves addr% B10553 + 0x2a84)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl,
    ⟨Gc, Ch, Gm, ⟨hinv, hs, hC, h1, h2⟩, hM, hai, hbi⟩, hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r11, r12, r19, r25, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 1) (K := 3400) (pr := prR 12) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have p0 : prR 12 m mh = ai + bi := by
    simp only [prR]; rw [r12, w_toNat (by omega)]
  refine ⟨by simp, by dsimp only; rw [hb0, p0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gm := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j ai bi .m3i) := by
    refine slots_sub (SlotsAre.append (slotsAre_keep hm' (by decide) (by rfl) hsl)
      (L' := [(392, w (ai + bi))]) ⟨?_, trivial⟩) (by mem_sub)
    exact frameU64_val hm' (by decide) (sv := .var 12) rfl (by decide) (by rw [Sym.eval_var, v 12 (by decide), r12])
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j ai bi 0 .m3i) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19,
      ?_, ?_, ?_, ?_, (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, ?_, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 20]
      show (Sym.bin .add (.ptr 0 424) (.bin .mul (.var 25) (.var 27))).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 25 (by decide), v 27 (by decide), r25, r27,
        cbase_eq, ptr_mul, Nat.add_zero]
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 22]
      show (Sym.bin .add (.ptr 0 424) (.bin .mul (.var 19) (.var 27))).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 19 (by decide), v 27 (by decide), r19, r27,
        cbase_eq, ptr_mul]
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 23]
      show (Sym.bin .add (.init 0 400 8) (.bin .mul (.var 12) (.var 27))).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 12 (by decide), v 27 (by decide), r12, r27,
        slot_init hsl (off := 400) (v := ip m (qv m D g j 0)) (by simp [Qw.slots]), ptr_mul, add_w_add,
        Nat.add_zero, ip, Nat.mul_add]
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 24]
      show (Sym.bin .sub (.var 11) (.var 25)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 11 (by decide), v 25 (by decide), r11, r25]
      rw [w_sub (by omega) (by omega)]; congr 1; omega
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 26]; rfl
  rw [regsAre_append] at hR
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, 0, hpre, he, hst.1, hlv, ⟨hq, hj⟩, hsl',
      ⟨Gc, Ch, Gm, ⟨hinv, hs', hC', h1, h2⟩, hM, hai, hbi⟩, hR.1, hR.2⟩
  · have hb1 := bQ_eq (W := 1) (K := 2900) (pr := prSR 392 26 0) (e := qv m D g j 4) hsl'
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    have hR2 := hR.2
    simp only [Qw.regs, RegsAre] at hR2
    rw [hb0, hb1, p0]
    simp only [prSR, MergeInPlace.u64_frame (SlotsAre.get hsl' (show (392, w (ai + bi)) ∈ _ by simp [Qw.slots])),
      hR2.2.2.2.2.2.2.1, w_toNat (show ai + bi < 2 ^ 64 by omega), show (w 0).toNat = 0 from rfl]
    omega

/-! ## `B10553+0x2ac8`: the comparator on two cache elements -/

theorem B10553.leaf_2ac8_0 : LeafGoal B10553.plan B10553.plan.cuts[246]! (B10553.plan.leaves addr% B10553 + 0x2ac8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl,
    ⟨Gc, Ch, Gm, ⟨hinv, hs, hC, h1, h2⟩, hM, hai, hbi⟩, hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have h512 := qwF_span hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 1) (K := 2900) (pr := prSR 392 26 0) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have p0 := qwF_prSR (k := 0) hsl (x := ai + bi) (by simp [Qw.slots]) (by omega) r26 (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0, p0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gm := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2ad8 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = cbase m + w (cfg.E * (qv m D g j 2 - qv m D g j 0 + (bi + t))) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 20).eval _ = _
    rw [Sym.eval_var, v 20 (by decide), r20, cfgE, Nat.add_assoc]
  have g11 : m'.reg 11 = cbase m + w (cfg.E * ai) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 22).eval _ = _
    rw [Sym.eval_var, v 22 (by decide), r22, cfgE]
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j ai bi t .m3r) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19,
      (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20, (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22,
      (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23, (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26, trivial⟩
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack hpre
  have t0 : (cbase m + w (cfg.E * (qv m D g j 2 - qv m D g j 0 + (bi + t))) + w 80).toNat =
      (frame cfg m).toNat + 424 + 104 * (qv m D g j 2 - qv m D g j 0 + (bi + t)) + 80 := by
    rw [cbase_add, add_w_add, frame_addr hpre (by simp only [cfg_fs, cfgE]; omega), cfgE]; omega
  have t1 : (cbase m + w (cfg.E * ai) + w 80).toNat = (frame cfg m).toNat + 424 + 104 * ai + 80 := by
    rw [cbase_add, add_w_add, frame_addr hpre (by simp only [cfg_fs, cfgE]; omega), cfgE]; omega
  exit_intro
  all_goals dsimp only
  · exact he
  · refine call_pre_gen hpre hst.1 g10 g11 t0 t1
      (by rw [cbase_add, cfgE]; exact field_ok_frame hpre hst.1 (by simp only [cfg_fs]; omega))
      (by rw [cbase_add, cfgE]; exact field_ok_frame hpre hst.1 (by simp only [cfg_fs]; omega)) ?_ ?_ ?_
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
    all_goals simp only [cfg_fs, cfg_stack, cfgE] at *; omega
  all_goals rename_i m'' hpost
  all_goals have hq' := call_post_gen hpre hst.1 hpost
  · rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hR'' := regsW_call hq'.2.2.2.2 rfl hR
    rw [regsAre_append] at hR''
    have hkI : ∀ e < len m, ∀ o < cfg.E,
        m''.mem (ptr m + w (cfg.E * e + o)) = m'.mem (ptr m + w (cfg.E * e + o)) := fun e he o ho =>
      hq'.2.1 _ (fun hx => items_not_stack hpre (in_items hpre he ho)
        (by unfold InRange at hx ⊢; simp only [cfg_stack]; omega))
    refine qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre,
      by rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hq'.1, hlv, ⟨hq, hj⟩, slotsW_call hpre hst.1 hpost hsl' rfl,
      ⟨Gc, Ch, Gm, ⟨hinv, hs'.keep hkI, cacheQ_call hpre hq'.2.1 hC', h1, h2⟩, hM, hai, hbi, ?_⟩, hR''.1, hR''.2⟩
    rw [hq'.2.2.1, g10, g11, key_at hC' (by omega), key_at hC' (by omega)]; rfl
  · have hS'' := slotsW_call (L := Qw.slots m g D j ai bi .m3r) hpre hst.1 hpost hsl' rfl
    have hR'' := regsW_call hq'.2.2.2.2 rfl hR
    rw [regsAre_append] at hR''
    have hb1 := bQ_eq (W := 1) (K := 2400) (pr := prSR 392 26 0) (e := qv m D g j 4) hS''
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    have p1 := qwF_prSR (k := 0) hS'' (x := ai + bi) (by simp [Qw.slots]) (by omega)
      (regsAre_get hR''.2 (by simp [Qw.regs])) (show t < 2 ^ 64 by omega)
    rw [hb0, hb1, p0, p1]; simp only [ltC, BaLessThan.bound]; omega

/-! ## `B10553+0x2ad8`: one element copied from the cache -/

/-- The next elements of the cache's halves. -/
theorem qwF_drop1 {m : Machine} {g D j ai : Nat} (Ch : Nat → Nat → Byte)
    (h : ai < qv m D g j 2 - qv m D g j 0) :
    (qC1 m D g j Ch).drop ai = row cfg.E Ch ai :: (qC1 m D g j Ch).drop (ai + 1) := by
  show (rowsAt cfg.E Ch 0 _).drop ai = row cfg.E Ch ai :: (rowsAt cfg.E Ch 0 _).drop (ai + 1)
  rw [drop_rowsAt_cons _ h, Nat.zero_add]

theorem qwF_drop2 {m : Machine} {g D j b : Nat} (Ch : Nat → Nat → Byte)
    (h : b < qv m D g j 4 - qv m D g j 2) :
    (qC2 m D g j Ch).drop b = row cfg.E Ch (qv m D g j 2 - qv m D g j 0 + b) :: (qC2 m D g j Ch).drop (b + 1) :=
  drop_rowsAt_cons _ h

theorem B10553.leaf_2ad8_1 : LeafGoal B10553.plan B10553.plan.cuts[247]! (B10553.plan.leaves addr% B10553 + 0x2ad8)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl,
    ⟨Gc, Ch, Gm, ⟨hinv, hs, hC, h1, h2⟩, hM, hai, hbi, h10⟩, hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have h512 := qwF_span hlv hq hj
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 1) (K := 2400) (pr := prSR 392 26 0) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have p0 := qwF_prSR (k := 0) hsl (x := ai + bi) (by simp [Qw.slots]) (by omega) r26 (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0, p0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gm := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2af8 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ip m (qv m D g j 0 + (ai + (bi + t))) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 23).eval _ = _
    rw [Sym.eval_var, v 23 (by decide), r23, Nat.add_assoc ai]
  have g11 : m'.reg 11 = cp m (qv m D g j 2 - qv m D g j 0 + (bi + t)) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 20).eval _ = _
    rw [Sym.eval_var, v 20 (by decide), r20, Nat.add_assoc]
  have g12 : m'.reg 12 = w (104 * 1) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]; rfl
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j ai bi t .m3b) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19,
      (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20, ?_, (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22,
      (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26, trivial⟩
    rw [ZesuExec.Fn.Rotate.reg_at hm' 21]
    show (Sym.bin .add (.var 23) (.lit 104)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 23 (by decide), r23]
    rw [add_w_add]; exact congrArg (fun z => ptr m + w z) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hs' hC' false g10 g11 g12 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hsk, hrk⟩ := cpyCI hpre hst.1 hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x2af8 := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hsl3 := hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl'
  · exact hpc''
  · have hI := hM.2.1
    rw [qwF_drop1 Ch hai, qwF_drop2 Ch hbi] at hI
    have hI' := inv_takeB hI hlt
    rw [← qwF_drop1 Ch hai] at hI'
    refine qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl3,
      ⟨Gc, Ch, _, ⟨hinv, hI'', hC'', h1, h2⟩, ⟨fun x o hx => ?_, ?_, hM.2.2.1, by omega⟩, hai⟩, ?_, ?_⟩
    · simp only [cpyG, if_neg (show ¬ (qv m D g j 0 + (ai + (bi + t)) ≤ x ∧ x < qv m D g j 0 + (ai + (bi + t)) + 1) by omega)]
      exact hM.1 x o (by omega)
    · rw [show ai + (bi + t + 1) = ai + (bi + t) + 1 by omega, rowsAt_cpy_snoc]; exact hI'
    · have hR'' := hR; rw [regsAre_append] at hR''
      exact regs_sub (L := pwBase m) (by
        simp only [pwBase, RegsAre] at hR'' ⊢
        exact ⟨(hrk _).trans hR''.1.1, (hrk _).trans hR''.1.2.1, (hrk _).trans hR''.1.2.2.1, trivial⟩) (fun _ h => h)
    · have hR'' := hR; rw [regsAre_append] at hR''
      have h2 := hR''.2
      simp only [Qw.regs, RegsAre] at h2 ⊢
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := h2
      exact ⟨(hrk _).trans a1, (hrk _).trans a2, (hrk _).trans a3, (hrk _).trans a4, (hrk _).trans a5,
        (hrk _).trans a6, (hrk _).trans a7, trivial⟩
  · have hb1 := bQ_eq (W := 1) (K := 3000) (pr := prSR 392 26 1) (e := qv m D g j 4) hsl3
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    have p1 := qwF_prSR (k := 1) hsl3 (x := ai + bi) (by simp [Qw.slots]) (by omega)
      ((hrk _).trans ((ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26)) (show t < 2 ^ 64 by omega)
    rw [hb0, hb1, p0, p1]; simp only [Callee.memcpy]; omega

theorem B10553.leaf_2ad8_0 : LeafGoal B10553.plan B10553.plan.cuts[247]! (B10553.plan.leaves addr% B10553 + 0x2ad8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl,
    ⟨Gc, Ch, Gm, ⟨hinv, hs, hC, h1, h2⟩, hM, hai, hbi, h10⟩, hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have h512 := qwF_span hlv hq hj
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 1) (K := 2400) (pr := prSR 392 26 0) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have p0 := qwF_prSR (k := 0) hsl (x := ai + bi) (by simp [Qw.slots]) (by omega) r26 (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0, p0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gm := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2b1c := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ip m (qv m D g j 0 + (ai + (bi + t))) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 23).eval _ = _
    rw [Sym.eval_var, v 23 (by decide), r23, Nat.add_assoc ai]
  have g11 : m'.reg 11 = cp m ai := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 22).eval _ = _
    rw [Sym.eval_var, v 22 (by decide), r22]
  have g12 : m'.reg 12 = w (104 * 1) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]; rfl
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j ai bi t .m3a) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19,
      (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20, ?_, (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22,
      (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26, trivial⟩
    rw [ZesuExec.Fn.Rotate.reg_at hm' 21]
    show (Sym.bin .add (.var 23) (.lit 104)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 23 (by decide), r23]
    rw [add_w_add]; exact congrArg (fun z => ptr m + w z) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hs' hC' false g10 g11 g12 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hsk, hrk⟩ := cpyCI hpre hst.1 hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x2b1c := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hsl3 := hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl'
  · exact hpc''
  · have hI := hM.2.1
    rw [qwF_drop1 Ch hai, qwF_drop2 Ch hbi] at hI
    have hI' := inv_takeA hI hlt
    rw [← qwF_drop2 Ch hbi] at hI'
    refine qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl3,
      ⟨Gc, Ch, _, ⟨hinv, hI'', hC'', h1, h2⟩, ⟨fun x o hx => ?_, ?_, by omega, hM.2.2.2⟩, hbi⟩, ?_, ?_⟩
    · simp only [cpyG, if_neg (show ¬ (qv m D g j 0 + (ai + (bi + t)) ≤ x ∧ x < qv m D g j 0 + (ai + (bi + t)) + 1) by omega)]
      exact hM.1 x o (by omega)
    · rw [show ai + 1 + (bi + t) = ai + (bi + t) + 1 by omega, rowsAt_cpy_snoc]; exact hI'
    · have hR'' := hR; rw [regsAre_append] at hR''
      exact regs_sub (L := pwBase m) (by
        simp only [pwBase, RegsAre] at hR'' ⊢
        exact ⟨(hrk _).trans hR''.1.1, (hrk _).trans hR''.1.2.1, (hrk _).trans hR''.1.2.2.1, trivial⟩) (fun _ h => h)
    · have hR'' := hR; rw [regsAre_append] at hR''
      have h2 := hR''.2
      simp only [Qw.regs, RegsAre] at h2 ⊢
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := h2
      exact ⟨(hrk _).trans a1, (hrk _).trans a2, (hrk _).trans a3, (hrk _).trans a4, (hrk _).trans a5,
        (hrk _).trans a6, (hrk _).trans a7, trivial⟩
  · have hb1 := bQ_eq (W := 1) (K := 3500) (pr := prSR 392 26 1) (e := qv m D g j 4) hsl3
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    have p1 := qwF_prSR (k := 1) hsl3 (x := ai + bi) (by simp [Qw.slots]) (by omega)
      ((hrk _).trans ((ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26)) (show t < 2 ^ 64 by omega)
    rw [hb0, hb1, p0, p1]; simp only [Callee.memcpy]; omega

/-! ## `B10553+0x2af8`: after a `C2` element -/

theorem B10553.leaf_2af8_0 : LeafGoal B10553.plan B10553.plan.cuts[248]! (B10553.plan.leaves addr% B10553 + 0x2af8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl,
    ⟨Gc, Ch, Gm, ⟨hinv, hs, hC, h1, h2⟩, hM, hai⟩, hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have h512 := qwF_span hlv hq hj
  have hbt := hM.2.2.2
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh 24 (by decide),
    envF_vars cfg m mh 26 (by decide), r24, r26, w_add_one, bne_iff_ne, ne_eq] at hc0
  have hlt : bi + (t + 1) < qv m D g j 4 - qv m D g j 2 := by
    rcases Nat.lt_or_ge (bi + (t + 1)) (qv m D g j 4 - qv m D g j 2) with h | h
    · exact h
    · exact absurd (by rw [show qv m D g j 4 - qv m D g j 2 - bi = t + 1 by omega]) hc0
  have hb0 := bQ_eq (W := 1) (K := 3000) (pr := prSR 392 26 1) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have p0 := qwF_prSR (k := 1) hsl (x := ai + bi) (by simp [Qw.slots]) (by omega) r26 (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0, p0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gm := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g26 : m'.reg (Fin.ofNat 32 26) = w (t + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 26]
    show (Sym.bin .add (.var 26) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 26 (by decide), r26, w_add_one]
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j ai bi (t + 1) .m3i) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19,
      ?_, (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22, ?_, (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, g26, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 20]
      show (Sym.bin .add (.var 20) (.lit 104)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 20 (by decide), r20]
      rw [add_w_add]; exact congrArg (fun z => cbase m + w z) (by omega)
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 23]
      show (Sym.var 21).eval _ = _
      rw [Sym.eval_var, v 21 (by decide), r21]
      exact congrArg (fun z => ip m z) (by omega)
  rw [regsAre_append] at hR
  have hM' : M3 m D g j Gc Ch Gm ai (bi + (t + 1)) := by rw [← Nat.add_assoc]; exact hM
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, t + 1, hpre, he, hst.1, hlv, ⟨hq, hj⟩, hsl',
      ⟨Gc, Ch, Gm, ⟨hinv, hs', hC', h1, h2⟩, hM', hai, hlt⟩, hR.1, hR.2⟩
  · have hb1 := bQ_eq (W := 1) (K := 2900) (pr := prSR 392 26 0) (e := qv m D g j 4) hsl'
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    have p1 := qwF_prSR (k := 0) hsl' (x := ai + bi) (by simp [Qw.slots]) (by omega) g26 (by omega)
    rw [hb0, hb1, p0, p1]; omega

theorem B10553.leaf_2af8_1 : LeafGoal B10553.plan B10553.plan.cuts[248]! (B10553.plan.leaves addr% B10553 + 0x2af8)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl,
    ⟨Gc, Ch, Gm, ⟨hinv, hs, hC, h1, h2⟩, hM, hai⟩, hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have h512 := qwF_span hlv hq hj
  have hbt := hM.2.2.2
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh 24 (by decide),
    envF_vars cfg m mh 26 (by decide), r24, r26, w_add_one, beq_iff_eq] at hc0
  have hend : qv m D g j 4 - qv m D g j 2 - bi = t + 1 := by
    have := congrArg BitVec.toNat hc0
    rw [w_toNat (by omega), w_toNat (by omega)] at this; exact this
  have hb0 := bQ_eq (W := 1) (K := 3000) (pr := prSR 392 26 1) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have p0 := qwF_prSR (k := 1) hsl (x := ai + bi) (by simp [Qw.slots]) (by omega) r26 (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0, p0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gm := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2bc8 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ip m (qv m D g j 0 + (ai + (bi + t + 1))) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 21).eval _ = _
    rw [Sym.eval_var, v 21 (by decide), r21]
    exact congrArg (fun z => ip m z) (by omega)
  have g11 : m'.reg 11 = cp m ai := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 22).eval _ = _
    rw [Sym.eval_var, v 22 (by decide), r22]
  have g12 : m'.reg 12 = w (104 * (qv m D g j 2 - qv m D g j 0 - ai)) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .mul (.bin .sub (.init 0 304 8) (.var 19)) (.var 27)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 19 (by decide), v 27 (by decide), r19, r27,
      slot_init hsl (off := 304) (v := w (qv m D g j 2 - qv m D g j 0)) (by simp [Qw.slots])]
    rw [w_sub (by omega) (by omega), w_mul, Nat.mul_comm]
  have hsq : SlotsAre m' (frame cfg m) (Qw.slots m g D j 0 0 .qdm) := slots_sub hsl' (by mem_sub)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hs' hC' false g10 g11 g12 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hsk, hrk⟩ := cpyCI hpre hst.1 hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x2bc8 := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hsl3 := hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsq
  · exact hpc''
  · have hA1 : (qC1 m D g j Ch).drop ai = rowsAt cfg.E Ch ai (qv m D g j 2 - qv m D g j 0 - ai) := by
      show (rowsAt cfg.E Ch 0 _).drop ai = _
      rw [drop_rowsAt, Nat.zero_add]
    have hB2 : (qC2 m D g j Ch).drop (bi + t + 1) = [] := by
      show (rowsAt cfg.E Ch _ _).drop _ = []
      rw [drop_rowsAt, show qv m D g j 4 - qv m D g j 2 - (bi + t + 1) = 0 by omega]; rfl
    have h3 := inv_done hM.2.1 (.inr hB2)
    rw [hA1, hB2, List.append_nil] at h3
    have hQ := quad_done (Gm := cpyG Gm Ch (qv m D g j 0 + (ai + (bi + t + 1))) ai (qv m D g j 2 - qv m D g j 0 - ai))
      hlv hq hj hinv (fun x o hx => ?_) h1 h2 ?_
    · refine qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl3, ⟨_, hQ, hI''⟩, ?_, trivial⟩
      have hR' : RegsAre m' (pwBase m) := by
        simp only [pwBase, RegsAre]
        exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
          (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, trivial⟩
      simp only [pwBase, RegsAre] at hR' ⊢
      exact ⟨(hrk _).trans hR'.1, (hrk _).trans hR'.2.1, (hrk _).trans hR'.2.2.1, trivial⟩
    · simp only [cpyG, if_neg (show ¬ (qv m D g j 0 + (ai + (bi + t + 1)) ≤ x ∧
        x < qv m D g j 0 + (ai + (bi + t + 1)) + (qv m D g j 2 - qv m D g j 0 - ai)) by omega)]
      exact hM.1 x o (by omega)
    · rw [show qv m D g j 4 - qv m D g j 0 = ai + (bi + t + 1) + (qv m D g j 2 - qv m D g j 0 - ai) by omega,
        rowsAt_cpy_app]
      exact h3
  · have hb1 := bQ_eq (W := 0) (K := 5000) (pr := prZ) (e := qv m D g j 4) hsl3
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1, p0]; simp only [Callee.memcpy, prZ]; omega

/-! ## `B10553+0x2b1c`: after a `C1` element -/

theorem B10553.leaf_2b1c_0 : LeafGoal B10553.plan B10553.plan.cuts[249]! (B10553.plan.leaves addr% B10553 + 0x2b1c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl,
    ⟨Gc, Ch, Gm, ⟨hinv, hs, hC, h1, h2⟩, hM, hbi⟩, hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have h512 := qwF_span hlv hq hj
  have hai := hM.2.2.1
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have s304 := slot_init hsl (off := 304) (v := w (qv m D g j 2 - qv m D g j 0)) (by simp [Qw.slots])
  have s352 := slot_init hsl (off := 352) (v := w (qv m D g j 4 - qv m D g j 0)) (by simp [Qw.slots])
  have s392 := slot_init hsl (off := 392) (v := w (ai + bi)) (by simp [Qw.slots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh 19 (by decide),
    r19, s304, w_add_one, bne_iff_ne, ne_eq] at hc0
  have hlt : ai + 1 < qv m D g j 2 - qv m D g j 0 := by
    rcases Nat.lt_or_ge (ai + 1) (qv m D g j 2 - qv m D g j 0) with h | h
    · exact h
    · exact absurd (by rw [show ai + 1 = qv m D g j 2 - qv m D g j 0 by omega]) hc0
  have hb0 := bQ_eq (W := 1) (K := 3500) (pr := prSR 392 26 1) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have p0 := qwF_prSR (k := 1) hsl (x := ai + bi) (by simp [Qw.slots]) (by omega) r26 (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0, p0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gm := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j (ai + 1) (bi + t) .m3o) :=
    slots_sub (slotsAre_keep hm' (by decide) (by rfl) hsl) (by mem_sub)
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g12 : m'.reg (Fin.ofNat 32 12) = w (ai + 1 + (bi + t)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .add (.bin .add (.init 0 392 8) (.var 26)) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 26 (by decide), r26, s392, w_add]
    exact congrArg w (by omega)
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j (ai + 1) (bi + t) 0 .m3o) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, ?_, g12, ?_, ?_, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; exact s352
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 19]
      show (Sym.bin .add (.var 19) (.lit 1)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 19 (by decide), r19, w_add_one]
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 25]
      show (Sym.bin .add (.var 25) (.var 26)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 25 (by decide), v 26 (by decide), r25, r26, w_add]
      exact congrArg w (by omega)
  rw [regsAre_append] at hR
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwF_iff.mpr ⟨g, D, j, ai + 1, bi + t, 0, hpre, he, hst.1, hlv, ⟨hq, hj⟩, hsl',
      ⟨Gc, Ch, Gm, ⟨hinv, hs', hC', h1, h2⟩, hM, hlt, hbi⟩, hR.1, hR.2⟩
  · have hb1 := bQ_eq (W := 1) (K := 3400) (pr := prR 12) (e := qv m D g j 4) hsl'
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    have p1 : prR 12 m m' = ai + 1 + (bi + t) := by
      simp only [prR]; rw [g12, w_toNat (by omega)]
    rw [hb0, hb1, p0, p1]; omega

theorem B10553.leaf_2b1c_1 : LeafGoal B10553.plan B10553.plan.cuts[249]! (B10553.plan.leaves addr% B10553 + 0x2b1c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl,
    ⟨Gc, Ch, Gm, ⟨hinv, hs, hC, h1, h2⟩, hM, hbi⟩, hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have h512 := qwF_span hlv hq hj
  have hai := hM.2.2.1
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have s304 := slot_init hsl (off := 304) (v := w (qv m D g j 2 - qv m D g j 0)) (by simp [Qw.slots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh 19 (by decide),
    r19, s304, w_add_one, beq_iff_eq] at hc0
  have hend : ai + 1 = qv m D g j 2 - qv m D g j 0 := by
    have := congrArg BitVec.toNat hc0
    rw [w_toNat (by omega), w_toNat (by omega)] at this; exact this
  have hb0 := bQ_eq (W := 1) (K := 3500) (pr := prSR 392 26 1) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have p0 := qwF_prSR (k := 1) hsl (x := ai + bi) (by simp [Qw.slots]) (by omega) r26 (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0, p0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gm := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2bc8 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ip m (qv m D g j 0 + (ai + 1 + (bi + t))) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 21).eval _ = _
    rw [Sym.eval_var, v 21 (by decide), r21]
    exact congrArg (fun z => ip m z) (by omega)
  have g11 : m'.reg 11 = cp m (qv m D g j 2 - qv m D g j 0 + (bi + t)) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 20).eval _ = _
    rw [Sym.eval_var, v 20 (by decide), r20, Nat.add_assoc]
  have g12 : m'.reg 12 = w (104 * (qv m D g j 4 - qv m D g j 2 - (bi + t))) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .mul (.bin .sub (.var 24) (.var 26)) (.var 27)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 24 (by decide), v 26 (by decide), v 27 (by decide),
      r24, r26, r27]
    rw [w_sub (by omega) (by omega), w_mul]
    exact congrArg w (by rw [Nat.mul_comm, Nat.sub_sub])
  have hsq : SlotsAre m' (frame cfg m) (Qw.slots m g D j 0 0 .qdm) := slots_sub hsl' (by mem_sub)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hs' hC' false g10 g11 g12 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hsk, hrk⟩ := cpyCI hpre hst.1 hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x2bc8 := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hsl3 := hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsq
  · exact hpc''
  · have hA1 : (qC1 m D g j Ch).drop (ai + 1) = [] := by
      show (rowsAt cfg.E Ch 0 _).drop _ = []
      rw [drop_rowsAt, show qv m D g j 2 - qv m D g j 0 - (ai + 1) = 0 by omega]; rfl
    have hB2 : (qC2 m D g j Ch).drop (bi + t) =
        rowsAt cfg.E Ch (qv m D g j 2 - qv m D g j 0 + (bi + t)) (qv m D g j 4 - qv m D g j 2 - (bi + t)) :=
      drop_rowsAt _ _ _ _
    have h3 := inv_done hM.2.1 (.inl hA1)
    rw [hA1, hB2, List.append_nil] at h3
    have hQ := quad_done (Gm := cpyG Gm Ch (qv m D g j 0 + (ai + 1 + (bi + t)))
        (qv m D g j 2 - qv m D g j 0 + (bi + t)) (qv m D g j 4 - qv m D g j 2 - (bi + t)))
      hlv hq hj hinv (fun x o hx => ?_) h1 h2 ?_
    · refine qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl3, ⟨_, hQ, hI''⟩, ?_, trivial⟩
      have hR' : RegsAre m' (pwBase m) := by
        simp only [pwBase, RegsAre]
        exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
          (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, trivial⟩
      simp only [pwBase, RegsAre] at hR' ⊢
      exact ⟨(hrk _).trans hR'.1, (hrk _).trans hR'.2.1, (hrk _).trans hR'.2.2.1, trivial⟩
    · simp only [cpyG, if_neg (show ¬ (qv m D g j 0 + (ai + 1 + (bi + t)) ≤ x ∧
        x < qv m D g j 0 + (ai + 1 + (bi + t)) + (qv m D g j 4 - qv m D g j 2 - (bi + t))) by omega)]
      exact hM.1 x o (by omega)
    · rw [show qv m D g j 4 - qv m D g j 0 = ai + 1 + (bi + t) + (qv m D g j 4 - qv m D g j 2 - (bi + t)) by omega,
        rowsAt_cpy_app]
      exact h3
  · have hb1 := bQ_eq (W := 0) (K := 5000) (pr := prZ) (e := qv m D g j 4) hsl3
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1, p0]; simp only [Callee.memcpy, prZ]; omega

end ZesuExec.Fn.SortBlock.C10553
