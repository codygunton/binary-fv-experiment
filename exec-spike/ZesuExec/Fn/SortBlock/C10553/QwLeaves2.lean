import ZesuExec.Fn.SortBlock.C10553.QwLeaves1

/-!
# `sort.block.block__anon_10553`: the 4-way cache branch's stage 1 entry (programme plan S28)

* `B10553+0x235c` (`lt(B1.last, A1.first)`): false → `lt(B1.first, A1.last)` (`B10553+0x23fc`); true →
  `memcpy(cache[c-b..], A1)` (`B10553+0x23a8`).
* `B10553+0x23a8` → `memcpy(cache[0..], B1)` (`B10553+0x23c8`): stage 1 done reversed (`pair_rot`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Inv MergeOf)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

theorem B10553.leaf_235c_0 : LeafGoal B10553.plan B10553.plan.cuts[217]! (B10553.plan.leaves addr% B10553 + 0x235c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, ⟨hinv, hs⟩, h10⟩, hb, hr⟩ :=
    qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 3) (K := 5000) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hsl'' : SlotsAre m' (frame cfg m) (Qw.slots m g D j 0 0 .r2) := by
    refine slots_sub (SlotsAre.append (slotsAre_keep hm' (by decide) (by rfl) hsl)
      (L' := [(312, w (qv m D g j 2)), (400, ip m (qv m D g j 0)), (368, w (qs7 m D g j))])
      ⟨?_, ?_, ?_, trivial⟩) (by mem_sub)
    · exact frameU64_val hm' (by decide) (sv := .var 21) rfl (by decide) (by rw [Sym.eval_var, v 21 (by decide), r21])
    · exact frameU64_val hm' (by decide) (sv := .var 24) rfl (by decide) (by rw [Sym.eval_var, v 24 (by decide), r24])
    · exact frameU64_val hm' (by decide) (sv := .var 23) rfl (by decide) (by rw [Sym.eval_var, v 23 (by decide), r23])
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x23fc := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have eB : (Sym.bin .add (.var 9) (.bin .mul (.var 26) (.var 27))).eval (envF cfg m mh) =
      ptr m + w (cfg.E * qv m D g j 1) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 26 (by decide), v 27 (by decide),
      r9, r26, r27, cfgE, ptr_mul, BitVec.add_zero]
  have eB1 : (Sym.bin .add (.var 25) (.bin .mul (.var 26) (.var 27))).eval (envF cfg m mh) =
      ptr m + w (cfg.E * (qv m D g j 1 - 1)) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 25 (by decide), v 26 (by decide), v 27 (by decide),
      r25, r26, r27, cfgE, pm]
    exact pm_mul _ (by omega)
  have g10 : m'.reg 10 = ptr m + w (cfg.E * qv m D g j 1) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]; exact eB
  have g11 : m'.reg 11 = ptr m + w (cfg.E * (qv m D g j 1 - 1)) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]; exact eB1
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .r2) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19,
      (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20, ?_, (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22,
      (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23, (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25,
      (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26, trivial⟩
    rw [ZesuExec.Fn.Rotate.reg_at hm' 21]; exact eB
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hs' (by omega) (by omega) (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := call_post hpre hst.1 hs' (e1 := qv m D g j 1) (e0 := qv m D g j 1 - 1) (by omega) (by omega) g10 g11 hpost
  · rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hR'' := regsW_call hq'.2.2.2.2 rfl hR
    rw [regsAre_append] at hR''
    exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre,
      by rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hq'.1, hlv, ⟨hq, hj⟩, slotsW_call hpre hst.1 hpost hsl'' rfl, ⟨Gc, ⟨hinv, hq'.2.1⟩, hlt, hq'.2.2.1⟩,
      hR''.1, hR''.2⟩
  · have hb1 := bQ_eq (W := 3) (K := 4500) (pr := prZ) (e := qv m D g j 4)
      (slotsW_call hpre hst.1 hpost hsl'' rfl) (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1]; simp only [ltC, BaLessThan.bound, prZ]; omega

theorem B10553.leaf_235c_1 : LeafGoal B10553.plan B10553.plan.cuts[217]! (B10553.plan.leaves addr% B10553 + 0x235c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, ⟨hinv, hs⟩, h10⟩, hb, hr⟩ :=
    qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 3) (K := 5000) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  obtain ⟨Ch, hC⟩ := cache_any hpre hst.1
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hsl'' : SlotsAre m' (frame cfg m) (Qw.slots m g D j 0 0 .rv1) := by
    refine slots_sub (SlotsAre.append (slotsAre_keep hm' (by decide) (by rfl) hsl)
      (L' := [(400, ip m (qv m D g j 0)), (368, w (qs7 m D g j))])
      ⟨?_, ?_, trivial⟩) (by mem_sub)
    · exact frameU64_val hm' (by decide) (sv := .var 24) rfl (by decide) (by rw [Sym.eval_var, v 24 (by decide), r24])
    · exact frameU64_val hm' (by decide) (sv := .var 23) rfl (by decide) (by rw [Sym.eval_var, v 23 (by decide), r23])
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x23a8 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have eCB : (Sym.bin .mul (.bin .sub (.var 21) (.var 26)) (.var 27)).eval (envF cfg m mh) =
      w (104 * (qv m D g j 2 - qv m D g j 1)) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 21 (by decide), v 26 (by decide), v 27 (by decide),
      r21, r26, r27]
    rw [w_sub (by omega) (by omega), w_mul, Nat.mul_comm]
  have g10 : m'.reg 10 = cp m (qv m D g j 2 - qv m D g j 1) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .add (.ptr 0 424) (.bin .mul (.bin .sub (.var 21) (.var 26)) (.var 27))).eval _ = _
    rw [Sym.eval_bin, eCB, cbase_eq]; rfl
  have g11 : m'.reg 11 = ip m (qv m D g j 0) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 24).eval _ = _
    rw [Sym.eval_var, v 24 (by decide), r24]
  have g12 : m'.reg 12 = w (104 * (qv m D g j 1 - qv m D g j 0)) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .mul (.bin .sub (.var 26) (.var 22)) (.var 27)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), v 26 (by decide), v 27 (by decide),
      r22, r26, r27]
    rw [w_sub (by omega) (by omega), w_mul, Nat.mul_comm]
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .rv1) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19,
      ?_, (ZesuExec.Fn.Rotate.reg_at hm' 21).trans r21, (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26, trivial⟩
    rw [ZesuExec.Fn.Rotate.reg_at hm' 20]; exact eCB
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hs' hC true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega)
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hsk, hrk⟩ := cpyIC hpre hst.1 hpost hs' hC g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x23a8 := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · exact hpc''
  · have hsl3 := hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl''
    refine qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl3,
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, hlt, ?_⟩, ?_, ?_⟩
    · rw [rowsAt_cpyG_in _ _ (Nat.le_refl _) (Nat.le_refl _), Nat.sub_self, Nat.add_zero]
    · have hR'' := hR; rw [regsAre_append] at hR''
      exact regs_sub (L := pwBase m) (by
        simp only [pwBase, RegsAre] at hR'' ⊢
        exact ⟨(hrk _).trans hR''.1.1, (hrk _).trans hR''.1.2.1, (hrk _).trans hR''.1.2.2.1, trivial⟩) (fun _ h => h)
    · have hR'' := hR; rw [regsAre_append] at hR''
      have h2 := hR''.2
      simp only [Qw.regs, RegsAre] at h2 ⊢
      obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := h2
      exact ⟨(hrk _).trans a1, (hrk _).trans a2, (hrk _).trans a3, (hrk _).trans a4, (hrk _).trans a5,
        (hrk _).trans a6, trivial⟩
  · have hb1 := bQ_eq (W := 3) (K := 4000) (pr := prZ) (e := qv m D g j 4)
      (hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl'') (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo])
      hlv hl26 hel
    rw [hb0, hb1]; simp only [Callee.memcpy, prZ]; omega

end ZesuExec.Fn.SortBlock.C10553
