import ZesuExec.Fn.SortBlock.C10553.QwModel

/-!
# `sort.block.block__anon_10553`: the 4-way cache branch's stage 2 entry and copies (programme plan S28)

* `B10553+0x2674` (`lt(B2.last, A2.first)`): false → `lt(B2.first, A2.last)` (`B10553+0x2700`); true →
  `memcpy(cache[c-a+(e-d)..], A2)` (`B10553+0x26c8`).
* `B10553+0x26c8` → `memcpy(cache[c-a..], B2)` (`B10553+0x2900`): stage 2 done reversed (`merge_rot`).
* `B10553+0x2700`: false → `memcpy(cache[c-a..], A2)` (`B10553+0x28dc`); true → `mergeInto` (`B10553+0x27d0`).
* `B10553+0x28dc` → `memcpy(cache[c-a+(d-c)..], B2)` (`B10553+0x2900`): stage 2 done in order (`merge_keep`).
* `B10553+0x2900`, `B10553+0x292c` → `lt(cache[e-a-1], cache[0])` (`B10553+0x2998`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Inv MergeOf inv_init)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

/-! ## `B10553+0x2674`: `lt(B2.last, A2.first)` -/

theorem B10553.leaf_2674_0 : LeafGoal B10553.plan B10553.plan.cuts[231]! (B10553.plan.leaves addr% B10553 + 0x2674)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hS1, h10⟩, hb, hr⟩ :=
    qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r24, r25, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 2) (K := 4500) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hsl'' : SlotsAre m' (frame cfg m) (Qw.slots m g D j 0 0 .r6) := by
    refine slots_sub (SlotsAre.append (slotsAre_keep hm' (by decide) (by rfl)
      (slots_sub hsl (L' := qBase m g D ++ qGeo m g D j ++
        [(352, w (qf m D g j 0)), (400, ip m (qv m D g j 0)), (368, w (qs7 m D g j))]) (by mem_sub)))
      (L' := [(392, ip m (qv m D g j 2))]) ⟨?_, trivial⟩) (by mem_sub)
    exact frameU64_val hm' (by decide) (sv := .var 20) rfl (by decide) (by rw [Sym.eval_var, v 20 (by decide), r20])
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2700 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have eD : (Sym.bin .add (.var 9) (.bin .mul (.var 19) (.var 27))).eval (envF cfg m mh) =
      ptr m + w (cfg.E * qv m D g j 3) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 19 (by decide), v 27 (by decide),
      r9, r19, r27, cfgE, ptr_mul, BitVec.add_zero]
  have eD1 : (Sym.bin .add (.var 25) (.bin .mul (.var 19) (.var 27))).eval (envF cfg m mh) =
      ptr m + w (cfg.E * (qv m D g j 3 - 1)) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 25 (by decide), v 19 (by decide), v 27 (by decide),
      r25, r19, r27, cfgE, pm]
    exact pm_mul _ (by omega)
  have g10 : m'.reg 10 = ptr m + w (cfg.E * qv m D g j 3) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]; exact eD
  have g11 : m'.reg 11 = ptr m + w (cfg.E * (qv m D g j 3 - 1)) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]; exact eD1
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .r6) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19,
      ?_, ?_, (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22, ?_, (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, ?_, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 20]; exact (Sym.eval_var _ _).trans ((v 19 (by decide)).trans r19)
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 21]; exact eD
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 23]
      show (Sym.bin .sub (.var 21) (.var 22)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 21 (by decide), v 22 (by decide), r21, r22]
      rw [w_sub (by omega) (by omega)]
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 26]; exact (Sym.eval_var _ _).trans ((v 21 (by decide)).trans r21)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hs' (by omega) (by omega) (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := call_post hpre hst.1 hs' (e1 := qv m D g j 3) (e0 := qv m D g j 3 - 1) (by omega) (by omega) g10 g11 hpost
  · rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hR'' := regsW_call hq'.2.2.2.2 rfl hR
    rw [regsAre_append] at hR''
    exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre,
      by rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hq'.1, hlv, ⟨hq, hj⟩, slotsW_call hpre hst.1 hpost hsl'' rfl,
      ⟨Gc, Ch, ⟨⟨hinv, hq'.2.1⟩, cacheQ_call hpre (call_post_gen hpre hst.1 hpost).2.1 hC'⟩, hS1, hlt,
        hq'.2.2.1⟩,
      hR''.1, hR''.2⟩
  · have hb1 := bQ_eq (W := 2) (K := 4000) (pr := prZ) (e := qv m D g j 4)
      (slotsW_call hpre hst.1 hpost hsl'' rfl) (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1]; simp only [ltC, BaLessThan.bound, prZ]; omega

/-! ## Helpers -/

theorem qwC_regs_eq {m' m'' : Machine} (hrk : ∀ r, m''.reg r = m'.reg r) :
    ∀ {L : List (Nat × Word)}, RegsAre m' L → RegsAre m'' L
  | [], _ => trivial
  | (_, _) :: _, ⟨h1, h2⟩ => ⟨(hrk _).trans h1, qwC_regs_eq hrk h2⟩

/-- Stage 1 kept by a copy into the cache at or above `c - a`. -/
theorem qwC_st1_cpy {m : Machine} {D g j : Nat} {Gc Ch Gs : Nat → Nat → Byte} {d s n : Nat}
    (h : St1 m D g j Gc Ch) (hd : qv m D g j 2 - qv m D g j 0 ≤ d) :
    St1 m D g j Gc (cpyG Ch Gs d s n) := by
  unfold St1; rw [rowsAt_cpyG_out _ _ (.inl (by omega))]; exact h

theorem B10553.leaf_2674_1 : LeafGoal B10553.plan B10553.plan.cuts[231]! (B10553.plan.leaves addr% B10553 + 0x2674)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hS1, h10⟩, hb, hr⟩ :=
    qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r24, r25, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 2) (K := 4500) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hsl'' : SlotsAre m' (frame cfg m) (Qw.slots m g D j 0 0 .rv2) := by
    refine slots_sub (SlotsAre.append (slotsAre_keep hm' (by decide) (by rfl)
      (slots_sub hsl (L' := qBase m g D ++ qGeo m g D j ++
        [(352, w (qf m D g j 0)), (400, ip m (qv m D g j 0)), (368, w (qs7 m D g j))]) (by mem_sub)))
      (L' := [(392, ip m (qv m D g j 2))]) ⟨?_, trivial⟩) (by mem_sub)
    exact frameU64_val hm' (by decide) (sv := .var 20) rfl (by decide) (by rw [Sym.eval_var, v 20 (by decide), r20])
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x26c8 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have e22 : (Sym.bin .add (.ptr 0 424) (.bin .mul (.bin .sub (.var 21) (.var 22)) (.var 27))).eval (envF cfg m mh) =
      cp m (qv m D g j 2 - qv m D g j 0) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 21 (by decide), v 22 (by decide), v 27 (by decide),
      r21, r22, r27, cbase_eq]
    rw [w_sub (by omega) (by omega), ptr_mul]
  have e21 : (Sym.bin .mul (.bin .sub (.var 24) (.var 19)) (.var 27)).eval (envF cfg m mh) =
      w (104 * (qv m D g j 4 - qv m D g j 3)) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 24 (by decide), v 19 (by decide), v 27 (by decide),
      r24, r19, r27]
    rw [w_sub (by omega) (by omega), w_mul, Nat.mul_comm]
  have g10 : m'.reg 10 = cp m (qv m D g j 2 - qv m D g j 0 + (qv m D g j 4 - qv m D g j 3)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .add (Sym.bin .add (.ptr 0 424) (.bin .mul (.bin .sub (.var 21) (.var 22)) (.var 27)))
      (.bin .mul (.bin .sub (.var 24) (.var 19)) (.var 27))).eval _ = _
    rw [Sym.eval_bin, e22, e21]
    show cbase m + w (104 * _) + w (104 * _) = _
    rw [add_w_add, ← Nat.mul_add]
  have g11 : m'.reg 11 = ip m (qv m D g j 2) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 20).eval _ = _
    rw [Sym.eval_var, v 20 (by decide), r20]
  have g12 : m'.reg 12 = w (104 * (qv m D g j 3 - qv m D g j 2)) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .mul (.bin .sub (.var 19) (.var 21)) (.var 27)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 19 (by decide), v 21 (by decide), v 27 (by decide),
      r19, r21, r27]
    rw [w_sub (by omega) (by omega), w_mul, Nat.mul_comm]
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .rv2) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19,
      ?_, ?_, ?_, ?_, (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, ?_, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 20]; exact (Sym.eval_var _ _).trans ((v 22 (by decide)).trans r22)
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 21]; exact e21
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 22]; exact e22
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 23]
      show (Sym.bin .sub (.var 21) (.var 22)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 21 (by decide), v 22 (by decide), r21, r22]
      rw [w_sub (by omega) (by omega)]
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 26]; exact (Sym.eval_var _ _).trans ((v 21 (by decide)).trans r21)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega)
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hsk, hrk⟩ := cpyIC hpre hst.1 hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x26c8 := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · exact hpc''
  · have hsl3 := hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl''
    have hR'' := qwC_regs_eq hrk hR
    rw [regsAre_append] at hR''
    refine qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl3,
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, qwC_st1_cpy hS1 (by omega), hlt, ?_⟩, hR''.1, hR''.2⟩
    rw [rowsAt_cpyG_in _ _ (Nat.le_refl _) (Nat.le_refl _), Nat.sub_self, Nat.add_zero]
  · have hb1 := bQ_eq (W := 2) (K := 4000) (pr := prZ) (e := qv m D g j 4)
      (hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl'') (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo])
      hlv hl26 hel
    rw [hb0, hb1]; simp only [Callee.memcpy, prZ]; omega

/-! ## Stage 2 done by two copies -/

section
variable {m : Machine} {g D j : Nat}

/-- `lt(B2.last, A2.first)`: the cache's second half `B2 ++ A2` merges stage 2. -/
theorem qwC_st2_rot {Gc Ch : Nat → Nat → Byte} (hlv : LvOk m g D) (hq : QwOk m g D) (hj : 4 * j * g < D)
    (hinv : QInv cfg (G0 cfg m) (sS m D) (sR m D) D g j Gc)
    (hlt : ltR Gc (qv m D g j 4 - 1) (qv m D g j 2) = true)
    (hrows : rowsAt cfg.E Ch (qv m D g j 2 - qv m D g j 0) (qv m D g j 4 - qv m D g j 2) =
      qr m D g j Gc 3 ++ qr m D g j Gc 2) :
    St2 m D g j Gc Ch := by
  obtain ⟨-, -, hcd, hde, -, -, -, -, -, hj4⟩ := quad_bounds hlv hq hj
  have s2 := qr_sorted hinv hj4 2 (by omega)
  have s3 := qr_sorted hinv hj4 3 (by omega)
  have e2 : qr m D g j Gc 2 = row cfg.E Gc (qv m D g j 2) ::
      rowsAt cfg.E Gc (qv m D g j 2 + 1) (qv m D g j 3 - qv m D g j 2 - 1) :=
    rowsAt_head (n := qv m D g j 3 - qv m D g j 2) Gc (by omega)
  have e3 : qr m D g j Gc 3 = rowsAt cfg.E Gc (qv m D g j 3) (qv m D g j 4 - qv m D g j 3 - 1) ++
      [row cfg.E Gc (qv m D g j 4 - 1)] := by
    rw [show qr m D g j Gc 3 = rowsAt cfg.E Gc (qv m D g j 3) (qv m D g j 4 - qv m D g j 3) from rfl,
      rowsAt_last Gc (by omega), show qv m D g j 3 + (qv m D g j 4 - qv m D g j 3) - 1 = qv m D g j 4 - 1 by omega]
  rw [e2] at s2; rw [e3] at s3
  have hM := merge_rot s2 s3 hlt
  unfold St2; rw [hrows, e2, e3]; exact hM

/-- Not `lt(B2.first, A2.last)`: the cache's second half `A2 ++ B2` merges stage 2. -/
theorem qwC_st2_keep {Gc Ch : Nat → Nat → Byte} (hlv : LvOk m g D) (hq : QwOk m g D) (hj : 4 * j * g < D)
    (hinv : QInv cfg (G0 cfg m) (sS m D) (sR m D) D g j Gc)
    (hlt : ltR Gc (qv m D g j 3) (qv m D g j 3 - 1) = false)
    (hrows : rowsAt cfg.E Ch (qv m D g j 2 - qv m D g j 0) (qv m D g j 4 - qv m D g j 2) =
      qr m D g j Gc 2 ++ qr m D g j Gc 3) :
    St2 m D g j Gc Ch := by
  obtain ⟨-, -, hcd, hde, -, -, -, -, -, hj4⟩ := quad_bounds hlv hq hj
  have s2 := qr_sorted hinv hj4 2 (by omega)
  have s3 := qr_sorted hinv hj4 3 (by omega)
  have e2 : qr m D g j Gc 2 = rowsAt cfg.E Gc (qv m D g j 2) (qv m D g j 3 - qv m D g j 2 - 1) ++
      [row cfg.E Gc (qv m D g j 3 - 1)] := by
    rw [show qr m D g j Gc 2 = rowsAt cfg.E Gc (qv m D g j 2) (qv m D g j 3 - qv m D g j 2) from rfl,
      rowsAt_last Gc (by omega), show qv m D g j 2 + (qv m D g j 3 - qv m D g j 2) - 1 = qv m D g j 3 - 1 by omega]
  have e3 : qr m D g j Gc 3 = row cfg.E Gc (qv m D g j 3) ::
      rowsAt cfg.E Gc (qv m D g j 3 + 1) (qv m D g j 4 - qv m D g j 3 - 1) :=
    rowsAt_head (n := qv m D g j 4 - qv m D g j 3) Gc (by omega)
  rw [e2] at s2; rw [e3] at s3
  have hM := merge_keep s2 s3 hlt
  unfold St2; rw [hrows, e2, e3]; exact hM

end

/-! ## `B10553+0x26c8`: `memcpy(cache[c-a..], B2)` -/

theorem B10553.leaf_26c8_0 : LeafGoal B10553.plan B10553.plan.cuts[232]! (B10553.plan.leaves addr% B10553 + 0x26c8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hS1, hlt, hsrc⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 2) (K := 4000) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hsl'' : SlotsAre m' (frame cfg m) (Qw.slots m g D j 0 0 .s2) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2900 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = cp m (qv m D g j 2 - qv m D g j 0) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 22).eval _ = _
    rw [Sym.eval_var, v 22 (by decide), r22]
  have g11 : m'.reg 11 = ip m (qv m D g j 3) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.bin .add (.var 9) (.bin .mul (.var 19) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 19 (by decide), v 27 (by decide),
      r9, r19, r27, ptr_mul, BitVec.add_zero]
  have g12 : m'.reg 12 = w (104 * (qv m D g j 4 - qv m D g j 3)) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.var 21).eval _ = _
    rw [Sym.eval_var, v 21 (by decide), r21]
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .rv2) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19,
      (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20, (ZesuExec.Fn.Rotate.reg_at hm' 21).trans r21,
      (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22, (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23,
      (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24, (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25,
      (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega)
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hsk, hrk⟩ := cpyIC hpre hst.1 hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x2900 := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · exact hpc''
  · have hsl3 := hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl''
    have hR'' := qwC_regs_eq hrk hR
    rw [regsAre_append] at hR''
    have hrows : rowsAt cfg.E (cpyG Ch Gc (qv m D g j 2 - qv m D g j 0) (qv m D g j 3) (qv m D g j 4 - qv m D g j 3))
        (qv m D g j 2 - qv m D g j 0) (qv m D g j 4 - qv m D g j 2) = qr m D g j Gc 3 ++ qr m D g j Gc 2 := by
      rw [show qv m D g j 4 - qv m D g j 2 = (qv m D g j 4 - qv m D g j 3) + (qv m D g j 3 - qv m D g j 2) by omega,
        rowsAt_add, rowsAt_cpyG_in _ _ (Nat.le_refl _) (Nat.le_refl _), Nat.sub_self, Nat.add_zero,
        rowsAt_cpyG_out _ _ (.inr (Nat.le_refl _)), hsrc]
    exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl3,
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, qwC_st1_cpy hS1 (Nat.le_refl _), qwC_st2_rot hlv hq hj hinv hlt hrows⟩,
      hR''.1, regs_sub hR''.2 (by mem_sub)⟩
  · have hb1 := bQ_eq (W := 1) (K := 5000) (pr := prZ) (e := qv m D g j 4)
      (hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl'') (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo])
      hlv hl26 hel
    rw [hb0, hb1]; simp only [Callee.memcpy, prZ]; omega

/-! ## `B10553+0x2700`: `lt(B2.first, A2.last)` -/

theorem B10553.leaf_2700_0 : LeafGoal B10553.plan B10553.plan.cuts[233]! (B10553.plan.leaves addr% B10553 + 0x2700)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hS1, hlt5, h10⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 2) (K := 4000) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hsl'' : SlotsAre m' (frame cfg m) (Qw.slots m g D j 0 0 .k2) := by
    refine slots_sub (SlotsAre.append (slotsAre_keep hm' (by decide) (by rfl) hsl)
      (L' := [(336, w (qv m D g j 3))]) ⟨?_, trivial⟩) (by mem_sub)
    exact frameU64_val hm' (by decide) (sv := .var 19) rfl (by decide) (by rw [Sym.eval_var, v 19 (by decide), r19])
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x28dc := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have e22 : (Sym.bin .add (.ptr 0 424) (.bin .mul (.var 23) (.var 27))).eval (envF cfg m mh) =
      cp m (qv m D g j 2 - qv m D g j 0) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 23 (by decide), v 27 (by decide), r23, r27, cbase_eq,
      ptr_mul]
  have e12 : (Sym.bin .mul (.bin .sub (.var 20) (.var 26)) (.var 27)).eval (envF cfg m mh) =
      w (104 * (qv m D g j 3 - qv m D g j 2)) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 20 (by decide), v 26 (by decide), v 27 (by decide),
      r20, r26, r27]
    rw [w_sub (by omega) (by omega), w_mul, Nat.mul_comm]
  have g10 : m'.reg 10 = cp m (qv m D g j 2 - qv m D g j 0) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]; exact e22
  have g11 : m'.reg 11 = ip m (qv m D g j 2) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    exact slot_init hsl (by simp [Qw.slots])
  have g12 : m'.reg 12 = w (104 * (qv m D g j 3 - qv m D g j 2)) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]; exact e12
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .k2) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, ?_, ?_, (ZesuExec.Fn.Rotate.reg_at hm' 21).trans r21, ?_,
      (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23, (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 19]; exact e12
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 20]; exact (Sym.eval_var _ _).trans ((v 22 (by decide)).trans r22)
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 22]; exact e22
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega)
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hsk, hrk⟩ := cpyIC hpre hst.1 hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x28dc := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · exact hpc''
  · have hsl3 := hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl''
    have hR'' := qwC_regs_eq hrk hR
    rw [regsAre_append] at hR''
    refine qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl3,
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, qwC_st1_cpy hS1 (Nat.le_refl _), hlt5, hlt, ?_⟩, hR''.1, hR''.2⟩
    rw [rowsAt_cpyG_in _ _ (Nat.le_refl _) (Nat.le_refl _), Nat.sub_self, Nat.add_zero]
  · have hb1 := bQ_eq (W := 2) (K := 3000) (pr := prZ) (e := qv m D g j 4)
      (hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl'') (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo])
      hlv hl26 hel
    rw [hb0, hb1]; simp only [Callee.memcpy, prZ]; omega

theorem B10553.leaf_2700_1 : LeafGoal B10553.plan B10553.plan.cuts[233]! (B10553.plan.leaves addr% B10553 + 0x2700)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hS1, hlt5, h10⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, hj4⟩ := quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 2) (K := 4000) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hD := hlv.1
  have q0 := (quad_succ (m := m) (g := g) (j := j) hD 0).1
  have q1 := (quad_succ (m := m) (g := g) (j := j) hD 1).1
  have q2 := (quad_succ (m := m) (g := g) (j := j) hD 2).1
  have q3 := (quad_succ (m := m) (g := g) (j := j) hD 3).1
  simp only [show (0 : Nat) + 1 = 1 from rfl, show (1 : Nat) + 1 = 2 from rfl,
    show (2 : Nat) + 1 = 3 from rfl, show (3 : Nat) + 1 = 4 from rfl] at q0 q1 q2 q3
  have i248 : (Sym.init 0 248 8).eval (envF cfg m mh) = w (4 * lS m D g) := slot_init hsl (by simp [Qw.slots, qBase])
  have i256 : (Sym.init 0 256 8).eval (envF cfg m mh) = w (2 * lS m D g) := slot_init hsl (by simp [Qw.slots, qBase])
  have i352 : (Sym.init 0 352 8).eval (envF cfg m mh) = w (qf m D g j 0) := slot_init hsl (by simp [Qw.slots])
  have i344 : (Sym.init 0 344 8).eval (envF cfg m mh) = w (qf m D g j 1) := slot_init hsl (by simp [Qw.slots, qGeo])
  have i328 : (Sym.init 0 328 8).eval (envF cfg m mh) = w (qf m D g j 2) := slot_init hsl (by simp [Qw.slots, qGeo])
  have i320 : (Sym.init 0 320 8).eval (envF cfg m mh) = w (qf m D g j 3) := slot_init hsl (by simp [Qw.slots, qGeo])
  have e11 : (Sym.bin .add (.ptr 0 424) (.bin .mul (.bin .add (.bin .add (.init 0 256 8) (.init 0 352 8))
      (.init 0 344 8)) (.var 27))).eval (envF cfg m mh) = cp m (qv m D g j 2 - qv m D g j 0) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 27 (by decide), r27, i256, i352, i344, cbase_eq,
      w_add, ptr_mul]
    rw [show 2 * lS m D g + qf m D g j 0 + qf m D g j 1 = qv m D g j 2 - qv m D g j 0 by omega]
  have e12 : (Sym.bin .add (.bin .add (.bin .add (.bin .add (.bin .add (.init 0 248 8) (.var 22))
      (.init 0 352 8)) (.init 0 344 8)) (.init 0 328 8)) (.init 0 320 8)).eval (envF cfg m mh) =
      w (qv m D g j 4) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), r22, i248, i352, i344, i328, i320, w_add]
    congr 1; omega
  have hsl'' : SlotsAre m' (frame cfg m) (Qw.slots m g D j 0 0 .m2o) := by
    refine slots_sub (SlotsAre.append (slotsAre_keep hm' (by decide) (by rfl) hsl)
      (L' := [(224, cp m (qv m D g j 2 - qv m D g j 0)), (240, w (qv m D g j 4)), (312, w (qv m D g j 2)),
        (296, w (qv m D g j 0)), (304, w (qv m D g j 2 - qv m D g j 0)), (336, w (qv m D g j 3))])
      ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩) (by mem_sub)
    · exact frameU64_val hm' (by decide) rfl (by decide) e11
    · exact frameU64_val hm' (by decide) rfl (by decide) e12
    · exact frameU64_val hm' (by decide) (sv := .var 26) rfl (by decide) (by rw [Sym.eval_var, v 26 (by decide), r26])
    · exact frameU64_val hm' (by decide) (sv := .var 22) rfl (by decide) (by rw [Sym.eval_var, v 22 (by decide), r22])
    · exact frameU64_val hm' (by decide) (sv := .var 23) rfl (by decide) (by rw [Sym.eval_var, v 23 (by decide), r23])
    · exact frameU64_val hm' (by decide) (sv := .var 19) rfl (by decide) (by rw [Sym.eval_var, v 19 (by decide), r19])
  have g13 : m'.reg (Fin.ofNat 32 13) = 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 13]; rfl
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .m2o) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre, Nat.add_zero]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, ?_, ?_, g13, ?_, (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20,
      trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; exact e11
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 12]; exact e12
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 19]; exact (Sym.eval_var _ _).trans ((v 26 (by decide)).trans r26)
  have s2 := qr_sorted hinv hj4 2 (by omega)
  have s3 := qr_sorted hinv hj4 3 (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · rw [regsAre_append] at hR
    exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, he, hst.1, hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, Ch, ⟨⟨hinv, hs'⟩, hC'⟩, hS1, ⟨inv_init s2 s3, Nat.zero_le _, Nat.zero_le _⟩, by omega, by omega⟩,
      hR.1, hR.2⟩
  · have hb1 := bQ_eq (W := 2) (K := 3400) (pr := prR 13) (e := qv m D g j 4) hsl'' (by simp [Qw.slots, qBase])
      (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1]; simp only [prZ, prR, g13, show (0 : Word).toNat = 0 from rfl]; omega

/-! ## `B10553+0x28dc`: `memcpy(cache[c-a+(d-c)..], B2)` -/

theorem B10553.leaf_28dc_0 : LeafGoal B10553.plan B10553.plan.cuts[239]! (B10553.plan.leaves addr% B10553 + 0x28dc)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hS1, hlt5, hlt, hsrc⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 2) (K := 3000) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hsl'' : SlotsAre m' (frame cfg m) (Qw.slots m g D j 0 0 .s2) :=
    slots_sub (slotsAre_keep hm' (by decide) (by rfl) hsl) (by mem_sub)
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2900 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have i336 : (Sym.init 0 336 8).eval (envF cfg m mh) = w (qv m D g j 3) := slot_init hsl (by simp [Qw.slots])
  have g10 : m'.reg 10 = cp m (qv m D g j 2 - qv m D g j 0 + (qv m D g j 3 - qv m D g j 2)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .add (.var 22) (.var 19)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), v 19 (by decide), r22, r19]
    show cbase m + w (104 * _) + w (104 * _) = _
    rw [add_w_add, ← Nat.mul_add]
  have g11 : m'.reg 11 = ip m (qv m D g j 3) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 21).eval _ = _
    rw [Sym.eval_var, v 21 (by decide), r21]
  have g12 : m'.reg 12 = w (104 * (qv m D g j 4 - qv m D g j 3)) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .mul (.bin .sub (.var 24) (.init 0 336 8)) (.var 27)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 24 (by decide), v 27 (by decide), r24, r27, i336]
    rw [w_sub (by omega) (by omega), w_mul, Nat.mul_comm]
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .k2) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19,
      (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20, (ZesuExec.Fn.Rotate.reg_at hm' 21).trans r21,
      (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22, (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23,
      (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24, (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25,
      (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega)
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hsk, hrk⟩ := cpyIC hpre hst.1 hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x2900 := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · exact hpc''
  · have hsl3 := hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl''
    have hR'' := qwC_regs_eq hrk hR
    rw [regsAre_append] at hR''
    have hrows : rowsAt cfg.E (cpyG Ch Gc (qv m D g j 2 - qv m D g j 0 + (qv m D g j 3 - qv m D g j 2)) (qv m D g j 3)
        (qv m D g j 4 - qv m D g j 3))
        (qv m D g j 2 - qv m D g j 0) (qv m D g j 4 - qv m D g j 2) = qr m D g j Gc 2 ++ qr m D g j Gc 3 := by
      rw [show qv m D g j 4 - qv m D g j 2 = (qv m D g j 3 - qv m D g j 2) + (qv m D g j 4 - qv m D g j 3) by omega,
        rowsAt_add, rowsAt_cpyG_out _ _ (.inl (Nat.le_refl _)), hsrc,
        rowsAt_cpyG_in _ _ (Nat.le_refl _) (Nat.le_refl _), Nat.sub_self, Nat.add_zero]
    exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl3,
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, qwC_st1_cpy hS1 (Nat.le_add_right _ _), qwC_st2_keep hlv hq hj hinv hlt hrows⟩,
      hR''.1, regs_sub hR''.2 (by mem_sub)⟩
  · have hb1 := bQ_eq (W := 1) (K := 5000) (pr := prZ) (e := qv m D g j 4)
      (hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl'') (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo])
      hlv hl26 hel
    rw [hb0, hb1]; simp only [Callee.memcpy, prZ]; omega

/-! ## `B10553+0x2900`, `B10553+0x292c`: `lt(cache[e-a-1], cache[0])` -/

section
variable {m mh m' m'' : Machine}

/-- `frame + 320 + 104·k` is `&cache[k-1]`. -/
theorem qwC_c320 {k : Nat} (hk : 1 ≤ k) :
    (Sym.ptr 0 320).eval (envF cfg m mh) + w (104 * k) = cbase m + w (cfg.E * (k - 1)) := by
  show frame cfg m + w 320 + w (104 * k) = frame cfg m + w 424 + w (104 * (k - 1))
  rw [add_w_add, add_w_add, show 320 + 104 * k = 424 + 104 * (k - 1) by omega]

/-- The comparator's `Pre` on `cache[k]` and `cache[0]`. -/
theorem qwC_cmp_pre (hpre : Pre cfg m) (hc : Common cfg m m') {k : Nat} (hk : k < 512) (hk1 : 1 ≤ k)
    (g10 : m'.reg 10 = cbase m + w (cfg.E * k)) (g11 : m'.reg 11 = cbase m + w (cfg.E * 0))
    (hra : RetAligned m') : BaLessThan.PreAt imageC m' ∧ Ctx := by
  refine ⟨?_, hpre.ctx⟩
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack hpre
  have t0 : (cbase m + w (cfg.E * k) + w 80).toNat = (frame cfg m).toNat + 424 + 104 * k + 80 := by
    rw [cbase_add, add_w_add, frame_addr hpre (by simp only [cfg_fs, cfgE]; omega), cfgE]; omega
  have t1 : (cbase m + w (cfg.E * 0) + w 80).toNat = (frame cfg m).toNat + 424 + 104 * 0 + 80 := by
    rw [cbase_add, add_w_add, frame_addr hpre (by simp only [cfg_fs, cfgE]; omega), cfgE]
  refine call_pre_gen hpre hc g10 g11 t0 t1
    (by rw [cbase_add, cfgE]; exact field_ok_frame hpre hc (by simp only [cfg_fs]; omega))
    (by rw [cbase_add, cfgE]; exact field_ok_frame hpre hc (by simp only [cfg_fs]; omega)) ?_ ?_ ?_ hra
  all_goals simp only [cfg_fs, cfg_stack, cfgE] at *; omega

/-- After the comparator on `cache[k]` and `cache[0]`. -/
theorem qwC_cmp_post (hpre : Pre cfg m) (hc : Common cfg m m') {Gc Ch : Nat → Nat → Byte}
    (hs : SliceIs cfg.E (len m) (ptr m) m' Gc) (hC : CacheIs m m' Ch) {k : Nat} (hk : k < 512)
    (g10 : m'.reg 10 = cbase m + w (cfg.E * k)) (g11 : m'.reg 11 = cbase m + w (cfg.E * 0))
    (hp : BaLessThan.Post m' m'' ∧ Fn.Preserved m' m'') :
    Common cfg m m'' ∧ SliceIs cfg.E (len m) (ptr m) m'' Gc ∧ CacheIs m m'' Ch ∧
      m''.reg 10 = BaLessThan.res (ltR Ch k 0) ∧
      m''.pc = (m'.reg 1 &&& ~~~(1 : Word)) ∧ ∀ i ∈ calleeSaved, m''.reg i = m'.reg i := by
  have hq := call_post_gen hpre hc hp
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack hpre
  refine ⟨hq.1, hs.keep fun e he o ho => hq.2.1 _ (fun hx => items_not_stack hpre (in_items hpre he ho)
      (by unfold InRange at hx ⊢; simp only [cfg_stack]; exact ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (by omega)⟩)),
    cacheQ_call hpre hq.2.1 hC, ?_, hq.2.2.2.1, hq.2.2.2.2⟩
  rw [hq.2.2.1, g10, g11, key_at hC hk, key_at hC (by decide)]; rfl

end

theorem B10553.leaf_2900_0 : LeafGoal B10553.plan B10553.plan.cuts[240]! (B10553.plan.leaves addr% B10553 + 0x2900)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hS1, hS2⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r20, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 1) (K := 5000) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hsl'' : SlotsAre m' (frame cfg m) (Qw.slots m g D j 0 0 .r7) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2998 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = cbase m + w (cfg.E * (qv m D g j 4 - qv m D g j 0 - 1)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .add (.ptr 0 320) (.bin .mul (.bin .sub (.var 24) (.var 20)) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 24 (by decide), v 20 (by decide), v 27 (by decide),
      r24, r20, r27]
    rw [w_sub (by omega) (by omega), ptr_mul, qwC_c320 (by omega)]
  have g11 : m'.reg 11 = cbase m + w (cfg.E * 0) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.ptr 0 424).eval _ = _
    rw [cbase_eq, Nat.mul_zero]; exact (BitVec.add_zero _).symm
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .r7) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, ?_, (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20,
      (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23, (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26, trivial⟩
    rw [ZesuExec.Fn.Rotate.reg_at hm' 19]
    show (Sym.bin .sub (.var 24) (.var 26)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 24 (by decide), v 26 (by decide), r24, r26]
    rw [w_sub (by omega) (by omega)]
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwC_cmp_pre hpre hst.1 (by omega) (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hP := qwC_cmp_post hpre hst.1 hs' hC' (by omega) g10 g11 hpost
  · rw [hP.2.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hR'' := regsW_call hP.2.2.2.2.2 rfl hR
    rw [regsAre_append] at hR''
    exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre,
      by rw [hP.2.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hP.1, hlv, ⟨hq, hj⟩, slotsW_call hpre hst.1 hpost hsl'' rfl,
      ⟨Gc, Ch, ⟨⟨hinv, hP.2.1⟩, hP.2.2.1⟩, hS1, hS2, hP.2.2.2.1⟩, hR''.1, hR''.2⟩
  · have hb1 := bQ_eq (W := 1) (K := 4500) (pr := prZ) (e := qv m D g j 4)
      (slotsW_call hpre hst.1 hpost hsl'' rfl) (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1]; simp only [ltC, BaLessThan.bound, prZ]; omega

theorem B10553.leaf_292c_0 : LeafGoal B10553.plan B10553.plan.cuts[241]! (B10553.plan.leaves addr% B10553 + 0x292c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hS1, hS2⟩,
    hb, -⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have h128 := hq.1
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 1) (K := 5000) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hsl'' : SlotsAre m' (frame cfg m) (Qw.slots m g D j 0 0 .r7) :=
    slots_sub (slotsAre_keep hm' (by decide) (by rfl) hsl) (by mem_sub)
  have i408 : (Sym.init 0 408 8).eval (envF cfg m mh) = w (qv m D g j 4) :=
    slot_init hsl (by simp [Qw.slots, qBase, qGeo, lvSlots])
  have i296 : (Sym.init 0 296 8).eval (envF cfg m mh) = w (qv m D g j 0) :=
    slot_init hsl (by simp [Qw.slots, qBase, qGeo, lvSlots])
  have i312 : (Sym.init 0 312 8).eval (envF cfg m mh) = w (qv m D g j 2) :=
    slot_init hsl (by simp [Qw.slots, qBase, qGeo, lvSlots])
  have i304 : (Sym.init 0 304 8).eval (envF cfg m mh) = w (qv m D g j 2 - qv m D g j 0) :=
    slot_init hsl (by simp [Qw.slots, qBase, qGeo, lvSlots])
  have i416 : (Sym.init 0 416 8).eval (envF cfg m mh) = pm m :=
    slot_init hsl (by simp [Qw.slots, qBase, qGeo, lvSlots])
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2998 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = cbase m + w (cfg.E * (qv m D g j 4 - qv m D g j 0 - 1)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .add (.ptr 0 320) (.bin .mul (.bin .sub (.init 0 408 8) (.init 0 296 8)) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 27 (by decide), r27, i408, i296]
    rw [w_sub (by omega) (by omega), ptr_mul, qwC_c320 (by omega)]
  have g11 : m'.reg 11 = cbase m + w (cfg.E * 0) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.ptr 0 424).eval _ = _
    rw [cbase_eq, Nat.mul_zero]; exact (BitVec.add_zero _).symm
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .r7) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 19]
      show (Sym.bin .sub (.init 0 408 8) (.init 0 312 8)).eval _ = _
      simp only [Sym.eval_bin, BinOp.eval, i408, i312]
      rw [w_sub (by omega) (by omega)]
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 20]; exact i296
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 23]; exact i304
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 24]; exact i408
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 25]; exact i416
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 26]; exact i312
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwC_cmp_pre hpre hst.1 (by omega) (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hP := qwC_cmp_post hpre hst.1 hs' hC' (by omega) g10 g11 hpost
  · rw [hP.2.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hR'' := regsW_call hP.2.2.2.2.2 rfl hR
    rw [regsAre_append] at hR''
    exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre,
      by rw [hP.2.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hP.1, hlv, ⟨hq, hj⟩, slotsW_call hpre hst.1 hpost hsl'' rfl,
      ⟨Gc, Ch, ⟨⟨hinv, hP.2.1⟩, hP.2.2.1⟩, hS1, hS2, hP.2.2.2.1⟩, hR''.1, hR''.2⟩
  · have hb1 := bQ_eq (W := 1) (K := 4500) (pr := prZ) (e := qv m D g j 4)
      (slotsW_call hpre hst.1 hpost hsl'' rfl) (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1]; simp only [ltC, BaLessThan.bound, prZ]; omega

end ZesuExec.Fn.SortBlock.C10553
