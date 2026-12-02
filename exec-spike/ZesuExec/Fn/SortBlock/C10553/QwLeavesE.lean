import ZesuExec.Fn.SortBlock.C10553.QwModel

/-!
# `sort.block.block__anon_10553`: the 4-way cache branch's stage 3 entry and copies (programme plan S28)

Stage 3 moves the cache's halves `C1 = cache[0, c-a)` and `C2 = cache[c-a, e-a)` back into
`items[a, e)`:

* `B10553+0x2998` (`lt(C2.last, C1.first)`): false → `lt(cache[c-a], cache[c-a-1])` (`B10553+0x2a0c`);
  true → `memcpy(items[a+(e-c)..], C1)` (`B10553+0x29d0`).
* `B10553+0x29d0` → `memcpy(items[a..], C2)` (`B10553+0x2b9c`): the quad merged reversed (`merge_rot`).
* `B10553+0x2a0c`: false → `memcpy(items[a..], C1)` (`B10553+0x2b80`); true → `mergeInto`'s start
  (`B10553+0x2a84`, `inv_init`).
* `B10553+0x2b80` → `memcpy(items[c..], C2)` (`B10553+0x2b9c`): the quad merged in order (`merge_keep`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Sorted Inv MergeOf inv_init)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

/-- Registers kept by a step that keeps every register. -/
theorem qwE_regs_keep {m' m'' : Machine} (h : ∀ r, m''.reg r = m'.reg r) :
    ∀ {L : List (Nat × Word)}, RegsAre m' L → RegsAre m'' L
  | [], _ => trivial
  | (_, _) :: _, hL => ⟨(h _).trans hL.1, qwE_regs_keep h hL.2⟩

/-! ## `B10553+0x2998`: `lt(C2.last, C1.first)` -/

theorem B10553.leaf_2998_0 : LeafGoal B10553.plan B10553.plan.cuts[242]! (B10553.plan.leaves addr% B10553 + 0x2998)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hS1, hS2, h10⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 1) (K := 4500) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' : SliceIs cfg.E 512 (cbase m) m' Ch := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j 0 0 .r8) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2a0c := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have e21 : (Sym.bin .mul (.var 23) (.var 27)).eval (envF cfg m mh) =
      w (104 * (qv m D g j 2 - qv m D g j 0)) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 23 (by decide), v 27 (by decide), r23, r27, w_mul,
      Nat.mul_comm]
  have e22 : (Sym.bin .add (.ptr 0 424) (.bin .mul (.var 23) (.var 27))).eval (envF cfg m mh) =
      cbase m + w (cfg.E * (qv m D g j 2 - qv m D g j 0)) := by
    rw [Sym.eval_bin, e21, cbase_eq]; rfl
  have g10 : m'.reg 10 = cbase m + w (cfg.E * (qv m D g j 2 - qv m D g j 0)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]; exact e22
  have g11 : m'.reg 11 = cbase m + w (cfg.E * (qv m D g j 2 - qv m D g j 0 - 1)) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.bin .add (.ptr 0 320) (.bin .mul (.var 23) (.var 27))).eval _ = _
    rw [Sym.eval_bin, e21, cbase_add]
    show frame cfg m + w 320 + _ = _
    rw [add_w_add, cfgE]; congr 2; omega
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack hpre
  have t0 : (cbase m + w (cfg.E * (qv m D g j 2 - qv m D g j 0)) + w 80).toNat =
      (frame cfg m).toNat + 424 + 104 * (qv m D g j 2 - qv m D g j 0) + 80 := by
    rw [cbase_add, add_w_add, frame_addr hpre (by simp only [cfg_fs, cfgE]; omega), cfgE]; omega
  have t1 : (cbase m + w (cfg.E * (qv m D g j 2 - qv m D g j 0 - 1)) + w 80).toNat =
      (frame cfg m).toNat + 424 + 104 * (qv m D g j 2 - qv m D g j 0 - 1) + 80 := by
    rw [cbase_add, add_w_add, frame_addr hpre (by simp only [cfg_fs, cfgE]; omega), cfgE]; omega
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .r8) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19, ?_, ?_,
      (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23, (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 21]; exact e21
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 22]; exact e22.trans (by rw [cfgE])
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
    refine qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre,
      by rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hq'.1, hlv, ⟨hq, hj⟩, slotsW_call hpre hst.1 hpost hsl' rfl,
      ⟨Gc, Ch, ⟨⟨hinv, hs'.keep hkI⟩, cacheQ_call hpre hq'.2.1 hC'⟩, hS1, hS2, hlt, ?_⟩, hR''.1, hR''.2⟩
    rw [hq'.2.2.1, g10, g11, key_at hC' (by omega), key_at hC' (by omega)]; rfl
  · have hb1 := bQ_eq (W := 1) (K := 4000) (pr := prZ) (e := qv m D g j 4)
      (slotsW_call hpre hst.1 hpost hsl' rfl) (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1]; simp only [ltC, BaLessThan.bound, prZ]; omega

theorem B10553.leaf_2998_1 : LeafGoal B10553.plan B10553.plan.cuts[242]! (B10553.plan.leaves addr% B10553 + 0x2998)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hS1, hS2, h10⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 1) (K := 4500) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' : SliceIs cfg.E 512 (cbase m) m' Ch := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j 0 0 .rv3) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s400 : (Sym.init 0 400 8).eval (envF cfg m mh) = ip m (qv m D g j 0) := slot_init hsl (by simp [Qw.slots])
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x29d0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have e20 : (Sym.bin .mul (.var 19) (.var 27)).eval (envF cfg m mh) =
      w (104 * (qv m D g j 4 - qv m D g j 2)) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 19 (by decide), v 27 (by decide), r19, r27, w_mul,
      Nat.mul_comm]
  have e21 : (Sym.bin .mul (.var 23) (.var 27)).eval (envF cfg m mh) =
      w (104 * (qv m D g j 2 - qv m D g j 0)) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 23 (by decide), v 27 (by decide), r23, r27, w_mul,
      Nat.mul_comm]
  have g10 : m'.reg 10 = ip m (qv m D g j 0 + (qv m D g j 4 - qv m D g j 2)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .add (.init 0 400 8) (.bin .mul (.var 19) (.var 27))).eval _ = _
    rw [Sym.eval_bin, s400, e20]
    show ptr m + w (104 * _) + w (104 * _) = _
    rw [add_w_add]; show _ = ptr m + w (104 * (_ + _)); rw [Nat.mul_add]
  have g11 : m'.reg 11 = cp m 0 := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.ptr 0 424).eval _ = _
    rw [cbase_eq]; simp
  have g12 : m'.reg 12 = w (104 * (qv m D g j 2 - qv m D g j 0)) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]; exact e21
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .rv3) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, ?_, ?_, ?_,
      (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24, (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 19]; exact s400
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 20]; exact e20
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 21]; exact e21
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hs' hC' false g10 g11 g12 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hsk, hrk⟩ := cpyCI hpre hst.1 hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x29d0 := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · exact hpc''
  · have hR'' := qwE_regs_keep hrk hR
    rw [regsAre_append] at hR''
    refine qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩,
      hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl',
      ⟨Gc, Ch, _, ⟨hinv, hI'', hC'', hS1, hS2⟩, hlt, fun x o hx => ?_, ?_⟩, hR''.1, hR''.2⟩
    · unfold cpyG; rw [if_neg (by omega)]
    · rw [rowsAt_cpyG_in _ _ (Nat.le_refl _) (Nat.le_refl _), Nat.sub_self, Nat.add_zero]
  · have hb1 := bQ_eq (W := 1) (K := 4000) (pr := prZ) (e := qv m D g j 4)
      (hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl') (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo])
      hlv hl26 hel
    rw [hb0, hb1]; simp only [Callee.memcpy, prZ]; omega

/-! ## `B10553+0x29d0`: `C2` before `C1` -/

theorem B10553.leaf_29d0_0 : LeafGoal B10553.plan B10553.plan.cuts[243]! (B10553.plan.leaves addr% B10553 + 0x29d0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl,
    ⟨Gc, Ch, Gm, ⟨hinv, hs, hC, hS1, hS2⟩, hlt, hout, hrows⟩, hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r24, r25, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 1) (K := 4000) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gm := hs.keep hst.2
  have hC' : SliceIs cfg.E 512 (cbase m) m' Ch := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j 0 0 .qd) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2b9c := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ip m (qv m D g j 0) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 19).eval _ = _
    rw [Sym.eval_var, v 19 (by decide), r19]
  have g11 : m'.reg 11 = cp m (qv m D g j 2 - qv m D g j 0) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.bin .add (.ptr 0 424) (.var 21)).eval _ = _
    rw [Sym.eval_bin, Sym.eval_var, v 21 (by decide), r21, cbase_eq]; rfl
  have g12 : m'.reg 12 = w (104 * (qv m D g j 4 - qv m D g j 2)) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.var 20).eval _ = _
    rw [Sym.eval_var, v 20 (by decide), r20]
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .qd) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27,
      (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24, (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hs' hC' false g10 g11 g12 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hsk, hrk⟩ := cpyCI hpre hst.1 hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x2b9c := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · exact hpc''
  · have hR'' := qwE_regs_keep hrk hR
    rw [regsAre_append] at hR''
    have hout' : ∀ x o, (x < qv m D g j 0 ∨ qv m D g j 4 ≤ x) →
        cpyG Gm Ch (qv m D g j 0) (qv m D g j 2 - qv m D g j 0) (qv m D g j 4 - qv m D g j 2) x o = Gc x o := by
      intro x o hx
      unfold cpyG; rw [if_neg (by omega)]; exact hout x o (by omega)
    have hrw : rowsAt cfg.E (cpyG Gm Ch (qv m D g j 0) (qv m D g j 2 - qv m D g j 0) (qv m D g j 4 - qv m D g j 2))
        (qv m D g j 0) (qv m D g j 4 - qv m D g j 0) = qC2 m D g j Ch ++ qC1 m D g j Ch := by
      rw [show qv m D g j 4 - qv m D g j 0 = (qv m D g j 4 - qv m D g j 2) + (qv m D g j 2 - qv m D g j 0) by omega,
        rowsAt_add,
        rowsAt_cpyG_out (d := qv m D g j 0) (n := qv m D g j 4 - qv m D g j 2)
          (k := qv m D g j 0 + (qv m D g j 4 - qv m D g j 2)) (l := qv m D g j 2 - qv m D g j 0) _ _
          (.inr (Nat.le_refl _)), hrows,
        rowsAt_cpyG_in _ _ (Nat.le_refl _) (Nat.le_refl _), Nat.sub_self, Nat.add_zero]
    have hX : Sorted cfg.key (qC1 m D g j Ch) := hS1.2
    have hY : Sorted cfg.key (qC2 m D g j Ch) := hS2.2
    have e1 : qC1 m D g j Ch = row cfg.E Ch 0 :: rowsAt cfg.E Ch (0 + 1) (qv m D g j 2 - qv m D g j 0 - 1) :=
      rowsAt_head Ch (by omega)
    have e2 : qC2 m D g j Ch = rowsAt cfg.E Ch (qv m D g j 2 - qv m D g j 0) (qv m D g j 4 - qv m D g j 2 - 1) ++
        [row cfg.E Ch (qv m D g j 4 - qv m D g j 0 - 1)] :=
      (rowsAt_last Ch (by omega)).trans (by
        rw [show qv m D g j 2 - qv m D g j 0 + (qv m D g j 4 - qv m D g j 2) - 1 = qv m D g j 4 - qv m D g j 0 - 1 by
          omega])
    have hM : MergeOf cfg.key (qC1 m D g j Ch) (qC2 m D g j Ch)
        (rowsAt cfg.E (cpyG Gm Ch (qv m D g j 0) (qv m D g j 2 - qv m D g j 0) (qv m D g j 4 - qv m D g j 2))
          (qv m D g j 0) (qv m D g j 4 - qv m D g j 0)) := by
      rw [hrw]; rw [e1] at hX; rw [e2] at hY; rw [e1, e2]
      exact merge_rot hX hY hlt
    exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩,
      hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl',
      ⟨_, quad_done hlv hq hj hinv hout' hS1 hS2 hM, hI''⟩, hR''.1, hR''.2⟩
  · have hb1 := bQ_eq (W := 0) (K := 5000) (pr := prZ) (e := qv m D g j 4)
      (hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl') (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo])
      hlv hl26 hel
    rw [hb0, hb1]; simp only [Callee.memcpy, prZ]; omega

/-! ## `B10553+0x2a0c`: `lt(cache[c-a], cache[c-a-1])` -/

theorem B10553.leaf_2a0c_0 : LeafGoal B10553.plan B10553.plan.cuts[244]! (B10553.plan.leaves addr% B10553 + 0x2a0c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl,
    ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hS1, hS2, hlt1, h10⟩, hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r21, r22, r23, r24, r25, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 1) (K := 4000) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' : SliceIs cfg.E 512 (cbase m) m' Ch := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j 0 0 .k3) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s400 : (Sym.init 0 400 8).eval (envF cfg m mh) = ip m (qv m D g j 0) := slot_init hsl (by simp [Qw.slots])
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2b80 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ip m (qv m D g j 0) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]; exact s400
  have g11 : m'.reg 11 = cp m 0 := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.ptr 0 424).eval _ = _
    rw [cbase_eq]; simp
  have g12 : m'.reg 12 = w (104 * (qv m D g j 2 - qv m D g j 0)) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.var 21).eval _ = _
    rw [Sym.eval_var, v 21 (by decide), r21]
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .k3) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19,
      (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22,
      (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24, (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hs' hC' false g10 g11 g12 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hsk, hrk⟩ := cpyCI hpre hst.1 hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x2b80 := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · exact hpc''
  · have hR'' := qwE_regs_keep hrk hR
    rw [regsAre_append] at hR''
    refine qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩,
      hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl',
      ⟨Gc, Ch, _, ⟨hinv, hI'', hC'', hS1, hS2⟩, hlt1, hlt, fun x o hx => ?_, ?_⟩, hR''.1, hR''.2⟩
    · unfold cpyG; rw [if_neg (by omega)]
    · rw [rowsAt_cpyG_in _ _ (Nat.le_refl _) (Nat.le_refl _), Nat.sub_self, Nat.add_zero]
  · have hb1 := bQ_eq (W := 1) (K := 3000) (pr := prZ) (e := qv m D g j 4)
      (hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl') (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo])
      hlv hl26 hel
    rw [hb0, hb1]; simp only [Callee.memcpy, prZ]; omega

theorem B10553.leaf_2a0c_1 : LeafGoal B10553.plan B10553.plan.cuts[244]! (B10553.plan.leaves addr% B10553 + 0x2a0c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl,
    ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hS1, hS2, hlt1, h10⟩, hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r21, r22, r23, r24, r25, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 1) (K := 4000) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' : SliceIs cfg.E 512 (cbase m) m' Ch := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have e0 := (quad_succ (m := m) (g := g) (j := j) hlv.1 0).1
  have e1 := (quad_succ (m := m) (g := g) (j := j) hlv.1 1).1
  have e2 := (quad_succ (m := m) (g := g) (j := j) hlv.1 2).1
  have e3 := (quad_succ (m := m) (g := g) (j := j) hlv.1 3).1
  simp only [show (0 : Nat) + 1 = 1 from rfl, show (1 : Nat) + 1 = 2 from rfl,
    show (2 : Nat) + 1 = 3 from rfl, show (3 : Nat) + 1 = 4 from rfl] at e0 e1 e2 e3
  have s248 : (Sym.init 0 248 8).eval (envF cfg m mh) = w (4 * lS m D g) := slot_init hsl (by simp [Qw.slots, qBase])
  have s344 : (Sym.init 0 344 8).eval (envF cfg m mh) = w (qf m D g j 1) := slot_init hsl (by simp [Qw.slots, qGeo])
  have s328 : (Sym.init 0 328 8).eval (envF cfg m mh) = w (qf m D g j 2) := slot_init hsl (by simp [Qw.slots, qGeo])
  have s320 : (Sym.init 0 320 8).eval (envF cfg m mh) = w (qf m D g j 3) := slot_init hsl (by simp [Qw.slots, qGeo])
  have s352 : (Sym.init 0 352 8).eval (envF cfg m mh) = w (qf m D g j 0) := slot_init hsl (by simp [Qw.slots])
  have eEA : (Sym.bin .add (.bin .add (.bin .add (.bin .add (.init 0 248 8) (.init 0 344 8)) (.init 0 328 8))
      (.init 0 320 8)) (.init 0 352 8)).eval (envF cfg m mh) = w (qv m D g j 4 - qv m D g j 0) := by
    simp only [Sym.eval_bin, BinOp.eval, s248, s344, s328, s320, s352, w_add]
    congr 1; omega
  have hsl0 : SlotsAre mh (frame cfg m)
      (qBase m g D ++ qGeo m g D j ++ [(400, ip m (qv m D g j 0)), (368, w (qs7 m D g j))]) :=
    slots_sub hsl (by mem_sub)
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j 0 0 .m3o) := by
    refine slots_sub (SlotsAre.append (slotsAre_keep hm' (by decide) (by rfl) hsl0)
      (L' := [(352, w (qv m D g j 4 - qv m D g j 0)), (304, w (qv m D g j 2 - qv m D g j 0))])
      ⟨?_, ?_, trivial⟩) (by mem_sub)
    · exact frameU64_val hm' (by decide) (sv := .bin .add (.bin .add (.bin .add (.bin .add (.init 0 248 8)
        (.init 0 344 8)) (.init 0 328 8)) (.init 0 320 8)) (.init 0 352 8)) rfl (by decide) eEA
    · exact frameU64_val hm' (by decide) (sv := .var 23) rfl (by decide) (by rw [Sym.eval_var, v 23 (by decide), r23])
  have g12 : m'.reg (Fin.ofNat 32 12) = 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 12]; rfl
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .m3o) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, ?_, g12, ?_, ?_, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; exact eEA
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 19]; rfl
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 25]; exact (Sym.eval_var _ _).trans ((v 23 (by decide)).trans r23)
  rw [regsAre_append] at hR
  have hX : Sorted cfg.key (qC1 m D g j Ch) := hS1.2
  have hY : Sorted cfg.key (qC2 m D g j Ch) := hS2.2
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, he, hst.1, hlv, ⟨hq, hj⟩, hsl',
      ⟨Gc, Ch, Gc, ⟨hinv, hs', hC', hS1, hS2⟩, ⟨fun _ _ _ => rfl, inv_init hX hY, Nat.zero_le _, Nat.zero_le _⟩,
        by omega, by omega⟩, hR.1, hR.2⟩
  · have hb1 := bQ_eq (W := 1) (K := 3400) (pr := prR 12) (e := qv m D g j 4) hsl'
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1]; simp only [prR, prZ, g12]; omega

/-! ## `B10553+0x2b80`: `C2` after `C1` -/

theorem B10553.leaf_2b80_0 : LeafGoal B10553.plan B10553.plan.cuts[250]! (B10553.plan.leaves addr% B10553 + 0x2b80)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl,
    ⟨Gc, Ch, Gm, ⟨hinv, hs, hC, hS1, hS2⟩, hlt1, hlt2, hout, hrows⟩, hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r22, r24, r25, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 1) (K := 3000) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gm := hs.keep hst.2
  have hC' : SliceIs cfg.E 512 (cbase m) m' Ch := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j 0 0 .qd) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s392 : (Sym.init 0 392 8).eval (envF cfg m mh) = ip m (qv m D g j 2) := slot_init hsl (by simp [Qw.slots])
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2b9c := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ip m (qv m D g j 2) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]; exact s392
  have g11 : m'.reg 11 = cp m (qv m D g j 2 - qv m D g j 0) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 22).eval _ = _
    rw [Sym.eval_var, v 22 (by decide), r22]
  have g12 : m'.reg 12 = w (104 * (qv m D g j 4 - qv m D g j 2)) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .mul (.var 19) (.var 27)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 19 (by decide), v 27 (by decide), r19, r27, w_mul,
      Nat.mul_comm]
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .qd) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27,
      (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24, (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hs' hC' false g10 g11 g12 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hsk, hrk⟩ := cpyCI hpre hst.1 hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x2b9c := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · exact hpc''
  · have hR'' := qwE_regs_keep hrk hR
    rw [regsAre_append] at hR''
    have hout' : ∀ x o, (x < qv m D g j 0 ∨ qv m D g j 4 ≤ x) →
        cpyG Gm Ch (qv m D g j 2) (qv m D g j 2 - qv m D g j 0) (qv m D g j 4 - qv m D g j 2) x o = Gc x o := by
      intro x o hx
      unfold cpyG; rw [if_neg (by omega)]; exact hout x o (by omega)
    have hrw : rowsAt cfg.E (cpyG Gm Ch (qv m D g j 2) (qv m D g j 2 - qv m D g j 0) (qv m D g j 4 - qv m D g j 2))
        (qv m D g j 0) (qv m D g j 4 - qv m D g j 0) = qC1 m D g j Ch ++ qC2 m D g j Ch := by
      rw [show qv m D g j 4 - qv m D g j 0 = (qv m D g j 2 - qv m D g j 0) + (qv m D g j 4 - qv m D g j 2) by omega,
        rowsAt_add,
        rowsAt_cpyG_out (d := qv m D g j 2) (n := qv m D g j 4 - qv m D g j 2)
          (k := qv m D g j 0) (l := qv m D g j 2 - qv m D g j 0) _ _ (.inl (by omega)), hrows,
        show qv m D g j 0 + (qv m D g j 2 - qv m D g j 0) = qv m D g j 2 by omega,
        rowsAt_cpyG_in _ _ (Nat.le_refl _) (Nat.le_refl _), Nat.sub_self, Nat.add_zero]
    have hX : Sorted cfg.key (qC1 m D g j Ch) := hS1.2
    have hY : Sorted cfg.key (qC2 m D g j Ch) := hS2.2
    have e1 : qC1 m D g j Ch = rowsAt cfg.E Ch 0 (qv m D g j 2 - qv m D g j 0 - 1) ++
        [row cfg.E Ch (qv m D g j 2 - qv m D g j 0 - 1)] :=
      (rowsAt_last Ch (by omega)).trans (by rw [Nat.zero_add])
    have e2 : qC2 m D g j Ch = row cfg.E Ch (qv m D g j 2 - qv m D g j 0) ::
        rowsAt cfg.E Ch (qv m D g j 2 - qv m D g j 0 + 1) (qv m D g j 4 - qv m D g j 2 - 1) :=
      rowsAt_head Ch (by omega)
    have hM : MergeOf cfg.key (qC1 m D g j Ch) (qC2 m D g j Ch)
        (rowsAt cfg.E (cpyG Gm Ch (qv m D g j 2) (qv m D g j 2 - qv m D g j 0) (qv m D g j 4 - qv m D g j 2))
          (qv m D g j 0) (qv m D g j 4 - qv m D g j 0)) := by
      rw [hrw]; rw [e1] at hX; rw [e2] at hY; rw [e1, e2]
      exact merge_keep hX hY hlt2
    exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩,
      hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl',
      ⟨_, quad_done hlv hq hj hinv hout' hS1 hS2 hM, hI''⟩, hR''.1, hR''.2⟩
  · have hb1 := bQ_eq (W := 0) (K := 5000) (pr := prZ) (e := qv m D g j 4)
      (hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl') (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo])
      hlv hl26 hel
    rw [hb0, hb1]; simp only [Callee.memcpy, prZ]; omega

end ZesuExec.Fn.SortBlock.C10553
