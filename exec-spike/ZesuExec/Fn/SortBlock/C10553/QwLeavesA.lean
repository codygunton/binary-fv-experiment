import ZesuExec.Fn.SortBlock.C10553.QwModel

/-!
# `sort.block.block__anon_10553`: the 4-way cache branch's stage 1 copies (programme plan S28)

* `B10553+0x23a8` → `memcpy(cache[0..], B1)`: stage 1 done reversed (`merge_rot`).
* `B10553+0x23c8`, `B10553+0x25e8` → `lt(items[e-1], items[c])` (`B10553+0x2674`).
* `B10553+0x23fc`: false → `lt(items[d], items[d-1])` (`B10553+0x2550`); true → `mergeInto` (`B10553+0x246c`).
* `B10553+0x2550`: true → `memcpy(cache[0..], A1)` (`B10553+0x25b4`); false → `lt(items[c], items[c-1])`.
* `B10553+0x2580` leaf 3: true → `memcpy(cache[0..], A1)`.
* `B10553+0x25b4` → `memcpy(cache[b-a..], B1)`: stage 1 done in order (`merge_keep`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Inv MergeOf)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

/-- Registers kept by a callee that keeps all of them. -/
theorem qwA_regs_eq {m' m'' : Machine} (hk : ∀ r, m''.reg r = m'.reg r) :
    ∀ {L : List (Nat × Word)}, RegsAre m' L → RegsAre m'' L
  | [], _ => trivial
  | (_, _) :: _, ⟨h1, h2⟩ => ⟨(hk _).trans h1, qwA_regs_eq hk h2⟩

theorem B10553.leaf_23a8_0 : LeafGoal B10553.plan B10553.plan.cuts[218]! (B10553.plan.leaves addr% B10553 + 0x23a8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hlt, hrows⟩, hb, hr⟩ :=
    qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, hj4⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hb0 := bQ_eq (W := 3) (K := 4000) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hk := regs_run_keep hm' (by rfl) (regsAre_append.mpr ⟨hb, hr⟩)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x23c8 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = cp m 0 := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.ptr 0 424).eval _ = _
    rw [cbase_eq]; simp [cp]
  have g11 : m'.reg 11 = ip m (qv m D g j 1) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.bin .add (.var 9) (.bin .mul (.var 26) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 26 (by decide), v 27 (by decide),
      r9, r26, r27, ptr_mul, BitVec.add_zero]
  have g12 : m'.reg 12 = w (104 * (qv m D g j 2 - qv m D g j 1)) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.var 20).eval _ = _
    rw [Sym.eval_var, v 20 (by decide), r20]
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega)
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hsk, hrk⟩ := cpyIC hpre hst.1 hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x23c8 := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hsl3 := hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl'
  · exact hpc''
  · have hk'' := regsAre_append.mp (qwA_regs_eq hrk hk)
    refine qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl3,
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, ?_⟩, hk''.1, regs_sub hk''.2 (by mem_sub)⟩
    have s0 := qr_sorted hinv hj4 0 (by omega)
    have s1 := qr_sorted hinv hj4 1 (by omega)
    have q0 : qr m D g j Gc 0 = row cfg.E Gc (qv m D g j 0) ::
        rowsAt cfg.E Gc (qv m D g j 0 + 1) (qv m D g j 1 - qv m D g j 0 - 1) := by
      show rowsAt cfg.E Gc (qv m D g j 0) (qv m D g j 1 - qv m D g j 0) = _
      exact rowsAt_head Gc (a := qv m D g j 0) (n := qv m D g j 1 - qv m D g j 0) (by omega)
    have q1 : qr m D g j Gc 1 = rowsAt cfg.E Gc (qv m D g j 1) (qv m D g j 2 - qv m D g j 1 - 1) ++
        [row cfg.E Gc (qv m D g j 2 - 1)] := by
      rw [show qr m D g j Gc 1 = rowsAt cfg.E Gc (qv m D g j 1) (qv m D g j 2 - qv m D g j 1) from rfl,
        rowsAt_last Gc (by omega), show qv m D g j 1 + (qv m D g j 2 - qv m D g j 1) - 1 = qv m D g j 2 - 1 by omega]
    have e1 : rowsAt cfg.E (cpyG Ch Gc 0 (qv m D g j 1) (qv m D g j 2 - qv m D g j 1)) 0
        (qv m D g j 2 - qv m D g j 0) = qr m D g j Gc 1 ++ qr m D g j Gc 0 := by
      rw [show qv m D g j 2 - qv m D g j 0 = (qv m D g j 2 - qv m D g j 1) + (qv m D g j 1 - qv m D g j 0) by omega,
        rowsAt_add, rowsAt_cpyG_in _ _ (Nat.le_refl _) (by omega), rowsAt_cpyG_out _ _ (.inr (by omega)),
        Nat.zero_add, ← hrows, Nat.sub_self, Nat.add_zero]
    show MergeOf cfg.key _ _ _
    rw [e1, q0, q1]; rw [q0] at s0; rw [q1] at s1
    exact merge_rot s0 s1 hlt
  · have hb1 := bQ_eq (W := 2) (K := 5000) (pr := prZ) (e := qv m D g j 4)
      hsl3 (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1]; simp only [Callee.memcpy, prZ]; omega

/-! ## Stage 1 done → `lt(items[e-1], items[c])` -/

theorem B10553.leaf_23c8_0 : LeafGoal B10553.plan B10553.plan.cuts[219]! (B10553.plan.leaves addr% B10553 + 0x23c8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, h1s⟩, hb, hr⟩ :=
    qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r21, r22, r25, -⟩ := hr'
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
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s408 : (Sym.init 0 408 8).eval (envF cfg m mh) = w (qv m D g j 4) := slot_init hsl (by simp [Qw.slots, qGeo])
  have s392 : (Sym.init 0 392 8).eval (envF cfg m mh) = w (104 * qv m D g j 2) := slot_init hsl (by simp [Qw.slots])
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2674 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have eE : (Sym.bin .add (.var 25) (.bin .mul (.init 0 408 8) (.var 27))).eval (envF cfg m mh) =
      ptr m + w (cfg.E * (qv m D g j 4 - 1)) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 25 (by decide), v 27 (by decide), r25, r27, s408, pm]
    exact pm_mul _ (by omega)
  have eC : (Sym.bin .add (.var 9) (.init 0 392 8)).eval (envF cfg m mh) = ptr m + w (cfg.E * qv m D g j 2) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), r9, s392, cfgE, BitVec.add_zero]
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (qv m D g j 4 - 1)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]; exact eE
  have g11 : m'.reg 11 = ptr m + w (cfg.E * qv m D g j 2) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]; exact eC
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .r5) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19, ?_,
      (ZesuExec.Fn.Rotate.reg_at hm' 21).trans r21, (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22, ?_,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 20]; exact eC
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 24]; exact s408
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hs' (by omega) (by omega) (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := call_post hpre hst.1 hs' (e1 := qv m D g j 4 - 1) (e0 := qv m D g j 2) (by omega) (by omega) g10 g11 hpost
  · rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hR'' := regsW_call hq'.2.2.2.2 rfl hR
    rw [regsAre_append] at hR''
    exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre,
      by rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hq'.1, hlv, ⟨hq, hj⟩, slotsW_call hpre hst.1 hpost hsl' rfl,
      ⟨Gc, Ch, ⟨⟨hinv, hq'.2.1⟩, cacheQ_call hpre (call_post_gen hpre hst.1 hpost).2.1 hC'⟩, h1s, hq'.2.2.1⟩,
      hR''.1, hR''.2⟩
  · have hb1 := bQ_eq (W := 2) (K := 4500) (pr := prZ) (e := qv m D g j 4)
      (slotsW_call hpre hst.1 hpost hsl' rfl) (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1]; simp only [ltC, BaLessThan.bound, prZ]; omega

theorem B10553.leaf_25e8_0 : LeafGoal B10553.plan B10553.plan.cuts[229]! (B10553.plan.leaves addr% B10553 + 0x25e8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, h1s⟩, hb, hr⟩ :=
    qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r21, r22, r24, r25, -⟩ := hr'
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
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s392 : (Sym.init 0 392 8).eval (envF cfg m mh) = w (104 * qv m D g j 2) := slot_init hsl (by simp [Qw.slots])
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2674 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have eE : (Sym.bin .add (.var 25) (.bin .mul (.var 24) (.var 27))).eval (envF cfg m mh) =
      ptr m + w (cfg.E * (qv m D g j 4 - 1)) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 25 (by decide), v 24 (by decide), v 27 (by decide),
      r25, r24, r27, pm]
    exact pm_mul _ (by omega)
  have eC : (Sym.bin .add (.var 9) (.init 0 392 8)).eval (envF cfg m mh) = ptr m + w (cfg.E * qv m D g j 2) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), r9, s392, cfgE, BitVec.add_zero]
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (qv m D g j 4 - 1)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]; exact eE
  have g11 : m'.reg 11 = ptr m + w (cfg.E * qv m D g j 2) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]; exact eC
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .r5) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19, ?_,
      (ZesuExec.Fn.Rotate.reg_at hm' 21).trans r21, (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22,
      (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24, (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, trivial⟩
    rw [ZesuExec.Fn.Rotate.reg_at hm' 20]; exact eC
  have hsl'' : SlotsAre m' (frame cfg m) (Qw.slots m g D j 0 0 .r5) := slots_sub hsl' (by mem_sub)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hs' (by omega) (by omega) (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := call_post hpre hst.1 hs' (e1 := qv m D g j 4 - 1) (e0 := qv m D g j 2) (by omega) (by omega) g10 g11 hpost
  · rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hR'' := regsW_call hq'.2.2.2.2 rfl hR
    rw [regsAre_append] at hR''
    exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre,
      by rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hq'.1, hlv, ⟨hq, hj⟩, slotsW_call hpre hst.1 hpost hsl'' rfl,
      ⟨Gc, Ch, ⟨⟨hinv, hq'.2.1⟩, cacheQ_call hpre (call_post_gen hpre hst.1 hpost).2.1 hC'⟩, h1s, hq'.2.2.1⟩,
      hR''.1, hR''.2⟩
  · have hb1 := bQ_eq (W := 2) (K := 4500) (pr := prZ) (e := qv m D g j 4)
      (slotsW_call hpre hst.1 hpost hsl'' rfl) (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1]; simp only [ltC, BaLessThan.bound, prZ]; omega

/-! ## `lt(B1.first, A1.last)` false → `lt(A2.first … )` -/

theorem B10553.leaf_23fc_0 : LeafGoal B10553.plan B10553.plan.cuts[220]! (B10553.plan.leaves addr% B10553 + 0x23fc)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, ⟨hinv, hs⟩, hlt1, h10⟩, hb, hr⟩ :=
    qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 3) (K := 4500) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hk := regs_run_keep hm' (by rfl) (regsAre_append.mpr ⟨hb, hr⟩)
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2550 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ptr m + w (cfg.E * qv m D g j 3) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .add (.var 9) (.bin .mul (.var 19) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 19 (by decide), v 27 (by decide),
      r9, r19, r27, cfgE, ptr_mul, BitVec.add_zero]
  have g11 : m'.reg 11 = ptr m + w (cfg.E * (qv m D g j 3 - 1)) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.bin .add (.var 25) (.bin .mul (.var 19) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 25 (by decide), v 19 (by decide), v 27 (by decide),
      r25, r19, r27, cfgE, pm]
    exact pm_mul _ (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hs' (by omega) (by omega) (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := call_post hpre hst.1 hs' (e1 := qv m D g j 3) (e0 := qv m D g j 3 - 1) (by omega) (by omega) g10 g11 hpost
  · rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hR'' := regsW_call hq'.2.2.2.2 rfl hk
    rw [regsAre_append] at hR''
    exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre,
      by rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hq'.1, hlv, ⟨hq, hj⟩, slotsW_call hpre hst.1 hpost hsl' rfl, ⟨Gc, ⟨hinv, hq'.2.1⟩, hlt1, hlt, hq'.2.2.1⟩,
      hR''.1, hR''.2⟩
  · have hb1 := bQ_eq (W := 3) (K := 4000) (pr := prZ) (e := qv m D g j 4)
      (slotsW_call hpre hst.1 hpost hsl' rfl) (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1]; simp only [ltC, BaLessThan.bound, prZ]; omega

theorem B10553.leaf_2550_1 : LeafGoal B10553.plan B10553.plan.cuts[226]! (B10553.plan.leaves addr% B10553 + 0x2550)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, ⟨hinv, hs⟩, hlt1, hlt2, h10⟩, hb, hr⟩ :=
    qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 3) (K := 4000) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s408 : (Sym.init 0 408 8).eval (envF cfg m mh) = w (qv m D g j 4) := slot_init hsl (by simp [Qw.slots, qGeo])
  have s392 : (Sym.init 0 392 8).eval (envF cfg m mh) = w (104 * qv m D g j 2) := slot_init hsl (by simp [Qw.slots])
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2580 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ptr m + w (cfg.E * qv m D g j 2) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .add (.var 9) (.init 0 392 8)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), r9, s392, cfgE, BitVec.add_zero]
  have g11 : m'.reg 11 = ptr m + w (cfg.E * (qv m D g j 2 - 1)) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 20).eval _ = _
    rw [Sym.eval_var, v 20 (by decide), r20]; rfl
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .r4) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19,
      (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20, (ZesuExec.Fn.Rotate.reg_at hm' 21).trans r21,
      (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22, (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23, ?_,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26, trivial⟩
    rw [ZesuExec.Fn.Rotate.reg_at hm' 24]; exact s408
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hs' (by omega) (by omega) (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := call_post hpre hst.1 hs' (e1 := qv m D g j 2) (e0 := qv m D g j 2 - 1) (by omega) (by omega) g10 g11 hpost
  · rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hR'' := regsW_call hq'.2.2.2.2 rfl hR
    rw [regsAre_append] at hR''
    exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre,
      by rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hq'.1, hlv, ⟨hq, hj⟩, slotsW_call hpre hst.1 hpost hsl' rfl, ⟨Gc, ⟨hinv, hq'.2.1⟩, hlt1, hlt2, hlt, hq'.2.2.1⟩,
      hR''.1, hR''.2⟩
  · have hb1 := bQ_eq (W := 3) (K := 3500) (pr := prZ) (e := qv m D g j 4)
      (slotsW_call hpre hst.1 hpost hsl' rfl) (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1]; simp only [ltC, BaLessThan.bound, prZ]; omega

/-! ## `lt(B1.first, A1.last)` true → `mergeInto` -/

theorem B10553.leaf_23fc_1 : LeafGoal B10553.plan B10553.plan.cuts[220]! (B10553.plan.leaves addr% B10553 + 0x23fc)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, ⟨hinv, hs⟩, hlt1, h10⟩, hb, hr⟩ :=
    qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, hj4⟩ := quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 3) (K := 4500) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  obtain ⟨Ch, hC⟩ := cache_any hpre hst.1
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s256 : (Sym.init 0 256 8).eval (envF cfg m mh) = w (2 * lS m D g) := slot_init hsl (by simp [Qw.slots, qBase])
  have s352 : (Sym.init 0 352 8).eval (envF cfg m mh) = w (qf m D g j 0) := slot_init hsl (by simp [Qw.slots])
  have s344 : (Sym.init 0 344 8).eval (envF cfg m mh) = w (qf m D g j 1) := slot_init hsl (by simp [Qw.slots, qGeo])
  have q0 := (quad_succ (m := m) (g := g) (j := j) hlv.1 0).1
  have q1 := (quad_succ (m := m) (g := g) (j := j) hlv.1 1).1
  simp only [show (0 : Nat) + 1 = 1 from rfl, show (1 : Nat) + 1 = 2 from rfl] at q0 q1
  have eC : (Sym.bin .add (.bin .add (.bin .add (.init 0 256 8) (.var 22)) (.init 0 352 8)) (.init 0 344 8)).eval
      (envF cfg m mh) = w (qv m D g j 2) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), r22, s256, s352, s344, w_add]
    congr 1; omega
  have hsl'' : SlotsAre m' (frame cfg m) (Qw.slots m g D j 0 0 .m1o) := by
    refine slots_sub (SlotsAre.append (slotsAre_keep hm' (by decide) (by rfl) hsl)
      (L' := [(288, w (qv m D g j 1)), (240, w (qv m D g j 2)), (296, w (qv m D g j 0)), (336, w (qv m D g j 3))])
      ⟨?_, ?_, ?_, ?_, trivial⟩) (by mem_sub)
    · exact frameU64_val hm' (by decide) (sv := .var 26) rfl (by decide) (by rw [Sym.eval_var, v 26 (by decide), r26])
    · exact frameU64_val hm' (by decide)
        (sv := .bin .add (.bin .add (.bin .add (.init 0 256 8) (.var 22)) (.init 0 352 8)) (.init 0 344 8)) rfl
        (by decide) eC
    · exact frameU64_val hm' (by decide) (sv := .var 22) rfl (by decide) (by rw [Sym.eval_var, v 22 (by decide), r22])
    · exact frameU64_val hm' (by decide) (sv := .var 19) rfl (by decide) (by rw [Sym.eval_var, v 19 (by decide), r19])
  have g12 : m'.reg (Fin.ofNat 32 12) = w 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 12]; rfl
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .m1o) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, ?_, g12, ?_,
      (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 10]; exact eC
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 19]
      show (Sym.var 26).eval _ = _
      rw [Sym.eval_var, v 26 (by decide), r26]; rfl
  have s0 := qr_sorted hinv hj4 0 (by omega)
  have s1 := qr_sorted hinv hj4 1 (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · have hR' := hR; rw [regsAre_append] at hR'
    exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, he, hst.1, hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, Ch, ⟨⟨hinv, hs'⟩, hC⟩, ⟨ZesuExec.Fn.MergeInPlace.inv_init s0 s1, Nat.zero_le _, Nat.zero_le _⟩,
        by omega, by omega⟩, hR'.1, hR'.2⟩
  · have hb1 := bQ_eq (W := 3) (K := 3400) (pr := prR 12) (e := qv m D g j 4)
      hsl'' (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1]; simp only [prR, prZ, g12, w_toNat (x := 0) (by decide)]; omega

/-! ## `memcpy(cache[0..], A1)` (`B10553+0x2550` true, `B10553+0x2580` true) -/

theorem B10553.leaf_2550_0 : LeafGoal B10553.plan B10553.plan.cuts[226]! (B10553.plan.leaves addr% B10553 + 0x2550)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, ⟨hinv, hs⟩, hlt1, hlt2, h10⟩, hb, hr⟩ :=
    qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 3) (K := 4000) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  obtain ⟨Ch, hC⟩ := cache_any hpre hst.1
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s408 : (Sym.init 0 408 8).eval (envF cfg m mh) = w (qv m D g j 4) := slot_init hsl (by simp [Qw.slots, qGeo])
  have s400 : (Sym.init 0 400 8).eval (envF cfg m mh) = ip m (qv m D g j 0) := slot_init hsl (by simp [Qw.slots])
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x25b4 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have eBA : (Sym.bin .mul (.bin .sub (.var 26) (.var 22)) (.var 27)).eval (envF cfg m mh) =
      w (104 * (qv m D g j 1 - qv m D g j 0)) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), v 26 (by decide), v 27 (by decide),
      r22, r26, r27]
    rw [w_sub (by omega) (by omega), w_mul, Nat.mul_comm]
  have g10 : m'.reg 10 = cp m 0 := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.ptr 0 424).eval _ = _
    rw [cbase_eq]; simp [cp]
  have g11 : m'.reg 11 = ip m (qv m D g j 0) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]; exact s400
  have g12 : m'.reg 12 = w (104 * (qv m D g j 1 - qv m D g j 0)) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]; exact eBA
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .k1) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19, ?_,
      (ZesuExec.Fn.Rotate.reg_at hm' 21).trans r21, (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22, ?_,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 20]; exact eBA
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 24]; exact s408
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hs' hC true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega)
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hsk, hrk⟩ := cpyIC hpre hst.1 hpost hs' hC g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x25b4 := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hsl3 := hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl'
  · exact hpc''
  · have hk'' := regsAre_append.mp (qwA_regs_eq hrk hR)
    refine qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl3,
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, hlt1, hlt2, ?_⟩, hk''.1, hk''.2⟩
    rw [rowsAt_cpyG_in _ _ (Nat.le_refl _) (Nat.le_refl _), Nat.sub_self, Nat.add_zero]
  · have hb1 := bQ_eq (W := 3) (K := 3000) (pr := prZ) (e := qv m D g j 4)
      hsl3 (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1]; simp only [Callee.memcpy, prZ]; omega

theorem B10553.leaf_2580_3 : LeafGoal B10553.plan B10553.plan.cuts[227]! (B10553.plan.leaves addr% B10553 + 0x2580)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, ⟨hinv, hs⟩, hlt1, hlt2, hlt3, h10⟩, hb, hr⟩ :=
    qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 3) (K := 3500) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  obtain ⟨Ch, hC⟩ := cache_any hpre hst.1
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s400 : (Sym.init 0 400 8).eval (envF cfg m mh) = ip m (qv m D g j 0) := slot_init hsl (by simp [Qw.slots])
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x25b4 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have eBA : (Sym.bin .mul (.bin .sub (.var 26) (.var 22)) (.var 27)).eval (envF cfg m mh) =
      w (104 * (qv m D g j 1 - qv m D g j 0)) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), v 26 (by decide), v 27 (by decide),
      r22, r26, r27]
    rw [w_sub (by omega) (by omega), w_mul, Nat.mul_comm]
  have g10 : m'.reg 10 = cp m 0 := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.ptr 0 424).eval _ = _
    rw [cbase_eq]; simp [cp]
  have g11 : m'.reg 11 = ip m (qv m D g j 0) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]; exact s400
  have g12 : m'.reg 12 = w (104 * (qv m D g j 1 - qv m D g j 0)) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]; exact eBA
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .k1) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19, ?_,
      (ZesuExec.Fn.Rotate.reg_at hm' 21).trans r21, (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22,
      (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26, trivial⟩
    rw [ZesuExec.Fn.Rotate.reg_at hm' 20]; exact eBA
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hs' hC true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega)
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hsk, hrk⟩ := cpyIC hpre hst.1 hpost hs' hC g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x25b4 := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hsl3 := hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl'
  · exact hpc''
  · have hk'' := regsAre_append.mp (qwA_regs_eq hrk hR)
    refine qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl3,
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, hlt1, hlt2, ?_⟩, hk''.1, hk''.2⟩
    rw [rowsAt_cpyG_in _ _ (Nat.le_refl _) (Nat.le_refl _), Nat.sub_self, Nat.add_zero]
  · have hb1 := bQ_eq (W := 3) (K := 3000) (pr := prZ) (e := qv m D g j 4)
      hsl3 (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1]; simp only [Callee.memcpy, prZ]; omega

/-! ## `memcpy(cache[b-a..], B1)`: stage 1 done in order -/

theorem B10553.leaf_25b4_0 : LeafGoal B10553.plan B10553.plan.cuts[228]! (B10553.plan.leaves addr% B10553 + 0x25b4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hlt1, hlt2, hrows⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, hj4⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 3) (K := 3000) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s312 : (Sym.init 0 312 8).eval (envF cfg m mh) = w (qv m D g j 2) := slot_init hsl (by simp [Qw.slots])
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x25e8 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = cp m (qv m D g j 1 - qv m D g j 0) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .add (.ptr 0 424) (.var 20)).eval _ = _
    rw [Sym.eval_bin, cbase_eq, Sym.eval_var, v 20 (by decide), r20]; rfl
  have g11 : m'.reg 11 = ip m (qv m D g j 1) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 21).eval _ = _
    rw [Sym.eval_var, v 21 (by decide), r21]
  have g12 : m'.reg 12 = w (104 * (qv m D g j 2 - qv m D g j 1)) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .mul (.bin .sub (.init 0 312 8) (.var 26)) (.var 27)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, s312, v 26 (by decide), v 27 (by decide), r26, r27]
    rw [w_sub (by omega) (by omega), w_mul, Nat.mul_comm]
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .s1k) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19, ?_,
      (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22, (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, trivial⟩
    rw [ZesuExec.Fn.Rotate.reg_at hm' 21]; exact s312
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega)
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hsk, hrk⟩ := cpyIC hpre hst.1 hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x25e8 := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hsl3 := hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl'
  · exact hpc''
  · have hk'' := regsAre_append.mp (qwA_regs_eq hrk hR)
    refine qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl3,
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, ?_⟩, hk''.1, hk''.2⟩
    have s0 := qr_sorted hinv hj4 0 (by omega)
    have s1 := qr_sorted hinv hj4 1 (by omega)
    have q0 : qr m D g j Gc 0 = rowsAt cfg.E Gc (qv m D g j 0) (qv m D g j 1 - qv m D g j 0 - 1) ++
        [row cfg.E Gc (qv m D g j 1 - 1)] := by
      rw [show qr m D g j Gc 0 = rowsAt cfg.E Gc (qv m D g j 0) (qv m D g j 1 - qv m D g j 0) from rfl,
        rowsAt_last Gc (by omega), show qv m D g j 0 + (qv m D g j 1 - qv m D g j 0) - 1 = qv m D g j 1 - 1 by omega]
    have q1 : qr m D g j Gc 1 = row cfg.E Gc (qv m D g j 1) ::
        rowsAt cfg.E Gc (qv m D g j 1 + 1) (qv m D g j 2 - qv m D g j 1 - 1) := by
      show rowsAt cfg.E Gc (qv m D g j 1) (qv m D g j 2 - qv m D g j 1) = _
      exact rowsAt_head Gc (a := qv m D g j 1) (n := qv m D g j 2 - qv m D g j 1) (by omega)
    have e1 : rowsAt cfg.E (cpyG Ch Gc (qv m D g j 1 - qv m D g j 0) (qv m D g j 1) (qv m D g j 2 - qv m D g j 1)) 0
        (qv m D g j 2 - qv m D g j 0) = qr m D g j Gc 0 ++ qr m D g j Gc 1 := by
      have h := rowsAt_cpy_app (E := cfg.E) Ch Gc 0 (qv m D g j 1 - qv m D g j 0) (qv m D g j 1)
        (qv m D g j 2 - qv m D g j 1)
      rw [Nat.zero_add, show qv m D g j 1 - qv m D g j 0 + (qv m D g j 2 - qv m D g j 1) =
        qv m D g j 2 - qv m D g j 0 by omega, hrows] at h
      exact h
    show MergeOf cfg.key _ _ _
    rw [e1, q0, q1]; rw [q0] at s0; rw [q1] at s1
    exact merge_keep s0 s1 hlt2
  · have hb1 := bQ_eq (W := 2) (K := 5000) (pr := prZ) (e := qv m D g j 4)
      hsl3 (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1]; simp only [Callee.memcpy, prZ]; omega

end ZesuExec.Fn.SortBlock.C10553
