import ZesuExec.Fn.SortBlock.C10553.QwModel

/-!
# `sort.block.block__anon_10553`: the 4-way cache branch's stage 2 `mergeInto` (programme plan S28)

`A2 = items[c, d)` and `B2 = items[d, e)` merged into `cache[c-a, e-a)` (`M2 ai bi`; register 26
holds `-t`, counting down):

* `B10553+0x27d0` (outer head) → `B10553+0x27fc` (`t = 0`);
* `B10553+0x27fc` → the comparator `lt(items[d+bi+t], items[c+ai])` → `B10553+0x280c`;
* `B10553+0x280c`: true → `memcpy` of the `B2` element (`inv_takeB`) → `B10553+0x282c`; false → `memcpy`
  of the `A2` element (`inv_takeA`) → `B10553+0x2854`;
* `B10553+0x282c` → `B10553+0x27fc` (`t + 1`) or, `B2` used up, `memcpy` of the rest of `A2` → `B10553+0x292c`;
* `B10553+0x2854` → `B10553+0x27d0` (`ai + 1`, `bi + t`) or, `A2` used up, `memcpy` of the rest of `B2`
  → `B10553+0x292c` (`inv_done`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Inv MergeOf inv_done)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

/-! ## Helpers -/

/-- Registers kept by a callee that keeps all registers. -/
theorem qwD_regs_keep {m' m'' : Machine} (hrk : ∀ r, m''.reg r = m'.reg r) :
    ∀ {L : List (Nat × Word)}, RegsAre m' L → RegsAre m'' L
  | [], _ => trivial
  | _ :: _, ⟨h, hs⟩ => ⟨(hrk _).trans h, qwD_regs_keep hrk hs⟩

/-- Stage 2's merge progress: slot 288 (`ai + bi`) plus `t` (register 26 holds `-t`). -/
theorem qwD_prSN {m mh : Machine} {L : List (Nat × Word)} {x t : Nat} (k : Nat)
    (hs : SlotsAre mh (frame cfg m) L) (h288 : (288, w x) ∈ L) (h26 : mh.reg (Fin.ofNat 32 26) = neg t)
    (hx : x < 2 ^ 64) (ht : t < 2 ^ 64) : prSN 288 26 k m mh = x + t + k := by
  unfold prSN; rw [MergeInPlace.u64_frame (SlotsAre.get hs h288), h26, w_toNat hx, neg_toNat ht]

/-- A quad has at most 512 elements on a 4-way level. -/
theorem qwD_le512 {m : Machine} {g D j : Nat} (hlv : LvOk m g D) (hq : QwOk m g D) (hj : 4 * j * g < D) :
    qv m D g j 4 - qv m D g j 0 ≤ 512 := by
  obtain ⟨-, -, -, -, -, h1, h2, h3, h4, -⟩ := quad_bounds hlv hq hj
  have := hq.1; omega

/-- `w x + (-t - 1)` is zero exactly when `x = t + 1`. -/
theorem qwD_end_iff {x t : Nat} (hx : x < 2 ^ 64) (ht : t + 1 < 2 ^ 64) :
    w x + (neg t + BitVec.ofNat 64 18446744073709551615) = 0 ↔ x = t + 1 := by
  rw [neg_succ ht]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [neg, w, BitVec.toNat_add, BitVec.toNat_ofNat] at this
    rw [show (0 : Word).toNat = 0 from rfl] at this; omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [neg, w, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [show (0 : Word).toNat = 0 from rfl]; omega

/-! ## `B10553+0x27d0` → `B10553+0x27fc` -/
theorem B10553.leaf_27d0_0 : LeafGoal B10553.plan B10553.plan.cuts[234]! (B10553.plan.leaves addr% B10553 + 0x27d0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, h1, hM, hai, hbi⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r11, r12, r13, r19, r20, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 2) (K := 3400) (pr := prR 13) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hsl'' : SlotsAre m' (frame cfg m) (Qw.slots m g D j ai bi .m2i) := by
    refine slots_sub (SlotsAre.append (slotsAre_keep hm' (by decide) (by rfl) hsl)
      (L' := [(288, w (ai + bi))]) ⟨?_, trivial⟩) (by mem_sub)
    exact frameU64_val hm' (by decide) (sv := .var 13) rfl (by decide) (by rw [Sym.eval_var, v 13 (by decide), r13])
  have g26 : m'.reg (Fin.ofNat 32 26) = neg 0 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 26]; show (Sym.lit 0).eval _ = _; rw [Sym.eval_lit]; decide
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j ai bi 0 .m2i) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19,
      (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20, ?_, ?_, ?_, ?_, g26, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 21]
      show (Sym.bin .add (.var 9) (.bin .mul (.var 20) (.var 27))).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 20 (by decide), v 27 (by decide),
        r9, r20, r27, ptr_mul, BitVec.add_zero, Nat.add_zero]
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 23]
      show (Sym.bin .add (.var 9) (.bin .mul (.var 19) (.var 27))).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 19 (by decide), v 27 (by decide),
        r9, r19, r27, ptr_mul, BitVec.add_zero]
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 24]
      show (Sym.bin .add (.var 11) (.bin .mul (.var 13) (.var 27))).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 11 (by decide), v 13 (by decide), v 27 (by decide),
        r11, r13, r27, ptr_mul, add_w_add, Nat.add_zero]
      congr 2; omega
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 25]
      show (Sym.bin .sub (.var 12) (.var 20)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 12 (by decide), v 20 (by decide), r12, r20]
      exact w_sub (by omega) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · rw [regsAre_append] at hR
    exact qwF_iff.mpr ⟨g, D, j, ai, bi, 0, hpre, he, hst.1, hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, Ch, ⟨⟨hinv, hs'⟩, hC'⟩, h1, by simpa using hM, hai, by omega⟩, hR.1, hR.2⟩
  · have hb1 := bQ_eq (W := 2) (K := 2900) (pr := prSN 288 26 0) (e := qv m D g j 4) hsl''
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1]
    simp only [prR, prSN, r13, g26,
      MergeInPlace.u64_frame (SlotsAre.get hsl'' (by simp [Qw.slots] : (288, w (ai + bi)) ∈ _)),
      w_toNat (show ai + bi < 2 ^ 64 by omega), neg_toNat (show 0 < 2 ^ 64 by omega)]
    omega

/-! ## `B10553+0x27fc` → the comparator → `B10553+0x280c` -/

theorem B10553.leaf_27fc_0 : LeafGoal B10553.plan B10553.plan.cuts[235]! (B10553.plan.leaves addr% B10553 + 0x27fc)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, h1, hM, hai, hbi⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 2) (K := 2900) (pr := prSN 288 26 0) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have hp0 := qwD_prSN (x := ai + bi) (t := t) 0 hsl (by simp [Qw.slots]) r26 (by omega) (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0, hp0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x280c := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (qv m D g j 3 + bi + t)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 21).eval _ = _
    rw [Sym.eval_var, v 21 (by decide), r21]; rfl
  have g11 : m'.reg 11 = ptr m + w (cfg.E * (qv m D g j 2 + ai)) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 23).eval _ = _
    rw [Sym.eval_var, v 23 (by decide), r23]; rfl
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j ai bi t .m2r) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19,
      (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20, (ZesuExec.Fn.Rotate.reg_at hm' 21).trans r21,
      (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23, (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hs' (by omega) (by omega) (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := call_post hpre hst.1 hs' (e1 := qv m D g j 3 + bi + t) (e0 := qv m D g j 2 + ai) (by omega) (by omega) g10 g11 hpost
  all_goals have hS'' := slotsW_call (L := Qw.slots m g D j ai bi .m2r) hpre hst.1 hpost hsl' rfl
  all_goals have hR'' := regsW_call hq'.2.2.2.2 rfl hR
  all_goals rw [regsAre_append] at hR''
  · rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre,
      by rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hq'.1, hlv, ⟨hq, hj⟩, hS'',
      ⟨Gc, Ch, ⟨⟨hinv, hq'.2.1⟩, cacheQ_call hpre (call_post_gen hpre hst.1 hpost).2.1 hC'⟩, h1, hM, hai, hbi,
        hq'.2.2.1⟩, hR''.1, hR''.2⟩
  · have hb1 := bQ_eq (W := 2) (K := 2400) (pr := prSN 288 26 0) (e := qv m D g j 4) hS''
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    have hp1 := qwD_prSN (x := ai + bi) (t := t) 0 hS'' (by simp [Qw.slots]) (regsAre_get hR''.2 (by simp [Qw.regs])) (by omega)
      (by omega)
    rw [hb0, hb1, hp0, hp1]; simp only [ltC, BaLessThan.bound]; omega

/-! ## `B10553+0x280c`: one element into the cache -/

theorem B10553.leaf_280c_1 : LeafGoal B10553.plan B10553.plan.cuts[236]! (B10553.plan.leaves addr% B10553 + 0x280c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, h1, hM, hai, hbi, h10⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have h512 := qwD_le512 hlv hq hj
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 2) (K := 2400) (pr := prSN 288 26 0) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have hp0 := qwD_prSN (x := ai + bi) (t := t) 0 hsl (by simp [Qw.slots]) r26 (by omega) (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0, hp0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x282c := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = cp m (qv m D g j 2 - qv m D g j 0 + (ai + (bi + t))) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 24).eval _ = _
    rw [Sym.eval_var, v 24 (by decide), r24, Nat.add_assoc ai]
  have g11 : m'.reg 11 = ip m (qv m D g j 3 + bi + t) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 21).eval _ = _
    rw [Sym.eval_var, v 21 (by decide), r21]
  have g12 : m'.reg 12 = w (104 * 1) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]; rfl
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j ai bi t .m2b) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19,
      (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20, (ZesuExec.Fn.Rotate.reg_at hm' 21).trans r21, ?_,
      (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26, trivial⟩
    rw [ZesuExec.Fn.Rotate.reg_at hm' 22]
    show (Sym.bin .add (.var 24) (.lit 104)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 24 (by decide), r24]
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
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x282c := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' := hsk (L := Qw.slots m g D j ai bi .m2b) (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl'
  all_goals have hR'' := qwD_regs_keep hrk hR
  all_goals rw [regsAre_append] at hR''
  · exact hpc''
  · have eA : (qr m D g j Gc 2).drop ai = row cfg.E Gc (qv m D g j 2 + ai) :: (qr m D g j Gc 2).drop (ai + 1) :=
      drop_rowsAt_cons Gc hai
    have eB : (qr m D g j Gc 3).drop (bi + t) =
        row cfg.E Gc (qv m D g j 3 + bi + t) :: (qr m D g j Gc 3).drop (bi + t + 1) := by
      rw [Nat.add_assoc (qv m D g j 3)]; exact drop_rowsAt_cons Gc hbi
    have hI := hM.1
    rw [eA, eB] at hI
    have hI' := inv_takeB hI hlt
    refine qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hS'',
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, ?_, ⟨?_, by omega, by omega⟩, hai⟩, hR''.1, hR''.2⟩
    · show MergeOf _ _ _ (rowsAt cfg.E (cpyG _ _ _ _ _) 0 _)
      rw [rowsAt_cpyG_out _ _ (.inl (by omega))]; exact h1
    · rw [eA, show ai + (bi + t + 1) = ai + (bi + t) + 1 by omega, rowsAt_cpy_snoc]; exact hI'
  · have hb1 := bQ_eq (W := 2) (K := 3000) (pr := prSN 288 26 1) (e := qv m D g j 4) hS''
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    have hp1 := qwD_prSN (x := ai + bi) (t := t) 1 hS'' (by simp [Qw.slots]) (regsAre_get hR''.2 (by simp [Qw.regs])) (by omega)
      (by omega)
    rw [hb0, hb1, hp0, hp1]; simp only [Callee.memcpy]; omega

theorem B10553.leaf_280c_0 : LeafGoal B10553.plan B10553.plan.cuts[236]! (B10553.plan.leaves addr% B10553 + 0x280c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, h1, hM, hai, hbi, h10⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have h512 := qwD_le512 hlv hq hj
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQ_eq (W := 2) (K := 2400) (pr := prSN 288 26 0) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have hp0 := qwD_prSN (x := ai + bi) (t := t) 0 hsl (by simp [Qw.slots]) r26 (by omega) (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0, hp0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2854 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = cp m (qv m D g j 2 - qv m D g j 0 + (ai + (bi + t))) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 24).eval _ = _
    rw [Sym.eval_var, v 24 (by decide), r24, Nat.add_assoc ai]
  have g11 : m'.reg 11 = ip m (qv m D g j 2 + ai) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 23).eval _ = _
    rw [Sym.eval_var, v 23 (by decide), r23]
  have g12 : m'.reg 12 = w (104 * 1) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]; rfl
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j ai bi t .m2a) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19,
      (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20, (ZesuExec.Fn.Rotate.reg_at hm' 21).trans r21, ?_,
      (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26, trivial⟩
    rw [ZesuExec.Fn.Rotate.reg_at hm' 22]
    show (Sym.bin .add (.var 24) (.lit 104)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 24 (by decide), r24]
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
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x2854 := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' := hsk (L := Qw.slots m g D j ai bi .m2a) (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl'
  all_goals have hR'' := qwD_regs_keep hrk hR
  all_goals rw [regsAre_append] at hR''
  · exact hpc''
  · have eA : (qr m D g j Gc 2).drop ai = row cfg.E Gc (qv m D g j 2 + ai) :: (qr m D g j Gc 2).drop (ai + 1) :=
      drop_rowsAt_cons Gc hai
    have eB : (qr m D g j Gc 3).drop (bi + t) =
        row cfg.E Gc (qv m D g j 3 + bi + t) :: (qr m D g j Gc 3).drop (bi + t + 1) := by
      rw [Nat.add_assoc (qv m D g j 3)]; exact drop_rowsAt_cons Gc hbi
    have hI := hM.1
    rw [eA, eB] at hI
    have hI' := inv_takeA hI hlt
    refine qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hS'',
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, ?_, ⟨?_, by omega, by omega⟩, hbi⟩, hR''.1, hR''.2⟩
    · show MergeOf _ _ _ (rowsAt cfg.E (cpyG _ _ _ _ _) 0 _)
      rw [rowsAt_cpyG_out _ _ (.inl (by omega))]; exact h1
    · rw [eB, show ai + 1 + (bi + t) = ai + (bi + t) + 1 by omega, rowsAt_cpy_snoc]; exact hI'
  · have hb1 := bQ_eq (W := 2) (K := 3500) (pr := prSN 288 26 1) (e := qv m D g j 4) hS''
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    have hp1 := qwD_prSN (x := ai + bi) (t := t) 1 hS'' (by simp [Qw.slots]) (regsAre_get hR''.2 (by simp [Qw.regs])) (by omega)
      (by omega)
    rw [hb0, hb1, hp0, hp1]; simp only [Callee.memcpy]; omega

/-! ## `B10553+0x282c`: after a `B2` element -/

theorem B10553.leaf_282c_0 : LeafGoal B10553.plan B10553.plan.cuts[237]! (B10553.plan.leaves addr% B10553 + 0x282c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, h1, hM, hai⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have hbt : bi + t + 1 ≤ qv m D g j 4 - qv m D g j 3 := hM.2.2
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh 25 (by decide),
    envF_vars cfg m mh 26 (by decide), r25, r26, bne_iff_ne, ne_eq] at hc0
  have hlt : bi + t + 1 < qv m D g j 4 - qv m D g j 3 := by
    have := mt (qwD_end_iff (x := qv m D g j 4 - (qv m D g j 3 + bi)) (t := t) (by omega) (by omega)).2 hc0
    omega
  have hb0 := bQ_eq (W := 2) (K := 3000) (pr := prSN 288 26 1) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have hp0 := qwD_prSN (x := ai + bi) (t := t) 1 hsl (by simp [Qw.slots]) r26 (by omega) (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0, hp0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j ai bi .m2i) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g26 : m'.reg (Fin.ofNat 32 26) = neg (t + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 26]
    show (Sym.bin .add (.var 26) (.lit 18446744073709551615)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 26 (by decide), r26]
    exact neg_succ (by omega)
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j ai bi (t + 1) .m2i) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19,
      (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20, ?_, (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23, ?_,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, g26, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 21]
      show (Sym.bin .add (.var 21) (.lit 104)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 21 (by decide), r21]
      rw [add_w_add]; congr 2
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 24]
      show (Sym.var 22).eval _ = _
      rw [Sym.eval_var, v 22 (by decide), r22, Nat.add_assoc (ai + bi) t 1]
  exit_intro
  all_goals dsimp only
  · exact he
  · rw [regsAre_append] at hR
    exact qwF_iff.mpr ⟨g, D, j, ai, bi, t + 1, hpre, he, hst.1, hlv, ⟨hq, hj⟩, hsl',
      ⟨Gc, Ch, ⟨⟨hinv, hs'⟩, hC'⟩, h1, by rw [← Nat.add_assoc]; exact hM, hai, by omega⟩, hR.1, hR.2⟩
  · have hb1 := bQ_eq (W := 2) (K := 2900) (pr := prSN 288 26 0) (e := qv m D g j 4) hsl'
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    have hp1 := qwD_prSN (x := ai + bi) (t := t + 1) 0 hsl' (by simp [Qw.slots]) g26 (by omega) (by omega)
    rw [hb0, hb1, hp0, hp1]; omega

theorem B10553.leaf_282c_1 : LeafGoal B10553.plan B10553.plan.cuts[237]! (B10553.plan.leaves addr% B10553 + 0x282c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, h1, hM, hai⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have h512 := qwD_le512 hlv hq hj
  have hbt : bi + t + 1 ≤ qv m D g j 4 - qv m D g j 3 := hM.2.2
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh 25 (by decide),
    envF_vars cfg m mh 26 (by decide), r25, r26, beq_iff_eq] at hc0
  have hend : bi + t + 1 = qv m D g j 4 - qv m D g j 3 := by
    have := (qwD_end_iff (x := qv m D g j 4 - (qv m D g j 3 + bi)) (t := t) (by omega) (by omega)).1 hc0
    omega
  have s336 := slot_init hsl (off := 336) (v := w (qv m D g j 3)) (by simp [Qw.slots])
  have hb0 := bQ_eq (W := 2) (K := 3000) (pr := prSN 288 26 1) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have hp0 := qwD_prSN (x := ai + bi) (t := t) 1 hsl (by simp [Qw.slots]) r26 (by omega) (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0, hp0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j ai bi .s2m) :=
    slots_sub (slotsAre_keep hm' (by decide) (by rfl) hsl) (by mem_sub)
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x292c := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = cp m (qv m D g j 2 - qv m D g j 0 + (ai + (bi + t + 1))) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 22).eval _ = _
    rw [Sym.eval_var, v 22 (by decide), r22, show ai + bi + t + 1 = ai + (bi + t + 1) by omega]
  have g11 : m'.reg 11 = ip m (qv m D g j 2 + ai) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 23).eval _ = _
    rw [Sym.eval_var, v 23 (by decide), r23]
  have g12 : m'.reg 12 = w (104 * (qv m D g j 3 - (qv m D g j 2 + ai))) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .mul (.bin .sub (.init 0 336 8) (.var 19)) (.var 27)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, s336, v 19 (by decide), v 27 (by decide), r19, r27]
    rw [w_sub (by omega) (by omega), w_mul, Nat.mul_comm]
  have hR : RegsAre m' (pwBase m) := by
    simp only [pwBase, RegsAre]
    exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega)
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hsk, hrk⟩ := cpyIC hpre hst.1 hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x292c := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' := hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl'
  · exact hpc''
  · have eA : (qr m D g j Gc 2).drop ai =
        rowsAt cfg.E Gc (qv m D g j 2 + ai) (qv m D g j 3 - (qv m D g j 2 + ai)) := by
      show (rowsAt cfg.E Gc (qv m D g j 2) (qv m D g j 3 - qv m D g j 2)).drop ai = _
      rw [drop_rowsAt, show qv m D g j 3 - qv m D g j 2 - ai = qv m D g j 3 - (qv m D g j 2 + ai) by omega]
    have eB : (qr m D g j Gc 3).drop (bi + t + 1) = [] := by
      show (rowsAt cfg.E Gc (qv m D g j 3) (qv m D g j 4 - qv m D g j 3)).drop _ = []
      rw [drop_rowsAt, show qv m D g j 4 - qv m D g j 3 - (bi + t + 1) = 0 by omega]; rfl
    have hI := hM.1
    rw [eA, eB] at hI
    have hD := inv_done hI (.inr rfl)
    rw [List.append_nil, ← rowsAt_cpy_app,
      show ai + (bi + t + 1) + (qv m D g j 3 - (qv m D g j 2 + ai)) = qv m D g j 4 - qv m D g j 2 by omega] at hD
    refine qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hS'',
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, ?_, hD⟩, qwD_regs_keep hrk hR, trivial⟩
    show MergeOf _ _ _ (rowsAt cfg.E (cpyG _ _ _ _ _) 0 _)
    rw [rowsAt_cpyG_out _ _ (.inl (by omega))]; exact h1
  · have hb1 := bQ_eq (W := 1) (K := 5000) (pr := prZ) (e := qv m D g j 4) hS''
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1, hp0]; simp only [Callee.memcpy, prZ]; omega

/-! ## `B10553+0x2854`: after an `A2` element -/

theorem B10553.leaf_2854_0 : LeafGoal B10553.plan B10553.plan.cuts[238]! (B10553.plan.leaves addr% B10553 + 0x2854)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, h1, hM, hbi⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have hai : ai + 1 ≤ qv m D g j 3 - qv m D g j 2 := hM.2.1
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have s336 := slot_init hsl (off := 336) (v := w (qv m D g j 3)) (by simp [Qw.slots])
  have s224 := slot_init hsl (off := 224) (v := cp m (qv m D g j 2 - qv m D g j 0)) (by simp [Qw.slots])
  have s240 := slot_init hsl (off := 240) (v := w (qv m D g j 4)) (by simp [Qw.slots])
  have s288 := slot_init hsl (off := 288) (v := w (ai + bi)) (by simp [Qw.slots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh 19 (by decide),
    r19, s336, w_add_one, bne_iff_ne, ne_eq] at hc0
  have hlt : ai + 1 < qv m D g j 3 - qv m D g j 2 := by
    rcases Nat.lt_or_ge (ai + 1) (qv m D g j 3 - qv m D g j 2) with h | h
    · exact h
    · exact absurd (by rw [show qv m D g j 2 + ai + 1 = qv m D g j 3 by omega]) hc0
  have hb0 := bQ_eq (W := 2) (K := 3500) (pr := prSN 288 26 1) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have hp0 := qwD_prSN (x := ai + bi) (t := t) 1 hsl (by simp [Qw.slots]) r26 (by omega) (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0, hp0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j (ai + 1) (bi + t) .m2o) :=
    slots_sub (slotsAre_keep hm' (by decide) (by rfl) hsl) (by mem_sub)
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g13 : m'.reg (Fin.ofNat 32 13) = w (ai + 1 + (bi + t)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 13]
    show (Sym.bin .add (.bin .sub (.init 0 288 8) (.var 26)) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, s288, v 26 (by decide), r26]
    rw [w_sub_neg (by omega), w_add_one]; congr 1; omega
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j (ai + 1) (bi + t) 0 .m2o) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, ?_, ?_, g13, ?_, ?_, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; exact s224
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 12]; exact s240
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 19]
      show (Sym.bin .add (.var 19) (.lit 1)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 19 (by decide), r19, w_add_one,
        Nat.add_assoc]
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 20]
      show (Sym.bin .sub (.var 20) (.var 26)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 20 (by decide), v 26 (by decide), r20, r26]
      rw [w_sub_neg (by omega), Nat.add_assoc]
  exit_intro
  all_goals dsimp only
  · exact he
  · rw [regsAre_append] at hR
    exact qwF_iff.mpr ⟨g, D, j, ai + 1, bi + t, 0, hpre, he, hst.1, hlv, ⟨hq, hj⟩, hsl',
      ⟨Gc, Ch, ⟨⟨hinv, hs'⟩, hC'⟩, h1, hM, hlt, hbi⟩, hR.1, hR.2⟩
  · have hb1 := bQ_eq (W := 2) (K := 3400) (pr := prR 13) (e := qv m D g j 4) hsl'
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1, hp0]
    simp only [prR, g13, w_toNat (show ai + 1 + (bi + t) < 2 ^ 64 by omega)]
    omega

theorem B10553.leaf_2854_1 : LeafGoal B10553.plan B10553.plan.cuts[238]! (B10553.plan.leaves addr% B10553 + 0x2854)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, h1, hM, hbi⟩,
    hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have h512 := qwD_le512 hlv hq hj
  have hai : ai + 1 ≤ qv m D g j 3 - qv m D g j 2 := hM.2.1
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have s336 := slot_init hsl (off := 336) (v := w (qv m D g j 3)) (by simp [Qw.slots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh 19 (by decide),
    r19, s336, w_add_one, beq_iff_eq] at hc0
  have hend : ai + 1 = qv m D g j 3 - qv m D g j 2 := by
    have := congrArg BitVec.toNat hc0
    rw [w_toNat (by omega), w_toNat (by omega)] at this; omega
  have hb0 := bQ_eq (W := 2) (K := 3500) (pr := prSN 288 26 1) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have hp0 := qwD_prSN (x := ai + bi) (t := t) 1 hsl (by simp [Qw.slots]) r26 (by omega) (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0, hp0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' := cacheQ_keep hm' (by decide) (by rfl) hcom hpre hC
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j ai bi .s2m) :=
    slots_sub (slotsAre_keep hm' (by decide) (by rfl) hsl) (by mem_sub)
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x292c := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = cp m (qv m D g j 2 - qv m D g j 0 + (ai + 1 + (bi + t))) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 22).eval _ = _
    rw [Sym.eval_var, v 22 (by decide), r22, show ai + bi + t + 1 = ai + 1 + (bi + t) by omega]
  have g11 : m'.reg 11 = ip m (qv m D g j 3 + bi + t) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 21).eval _ = _
    rw [Sym.eval_var, v 21 (by decide), r21]
  have g12 : m'.reg 12 = w (104 * (qv m D g j 4 - (qv m D g j 3 + bi + t))) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .mul (.bin .add (.var 25) (.var 26)) (.var 27)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 25 (by decide), v 26 (by decide), v 27 (by decide),
      r25, r26, r27]
    rw [BitVec.add_comm, neg_add_w (by omega), w_sub (by omega) (by omega), w_mul, Nat.mul_comm]
    congr 2; omega
  have hR : RegsAre m' (pwBase m) := by
    simp only [pwBase, RegsAre]
    exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega)
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hsk, hrk⟩ := cpyIC hpre hst.1 hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x292c := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' := hsk (by simp [Qw.slots, qBase, qGeo, lvSlots]) hsl'
  · exact hpc''
  · have eA : (qr m D g j Gc 2).drop (ai + 1) = [] := by
      show (rowsAt cfg.E Gc (qv m D g j 2) (qv m D g j 3 - qv m D g j 2)).drop _ = []
      rw [drop_rowsAt, show qv m D g j 3 - qv m D g j 2 - (ai + 1) = 0 by omega]; rfl
    have eB : (qr m D g j Gc 3).drop (bi + t) =
        rowsAt cfg.E Gc (qv m D g j 3 + bi + t) (qv m D g j 4 - (qv m D g j 3 + bi + t)) := by
      show (rowsAt cfg.E Gc (qv m D g j 3) (qv m D g j 4 - qv m D g j 3)).drop _ = _
      rw [drop_rowsAt, Nat.add_assoc (qv m D g j 3),
        show qv m D g j 4 - qv m D g j 3 - (bi + t) = qv m D g j 4 - (qv m D g j 3 + (bi + t)) by omega]
    have hI := hM.1
    rw [eA, eB] at hI
    have hD := inv_done hI (.inl rfl)
    rw [List.append_nil, ← rowsAt_cpy_app,
      show ai + 1 + (bi + t) + (qv m D g j 4 - (qv m D g j 3 + bi + t)) = qv m D g j 4 - qv m D g j 2 by omega] at hD
    refine qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hS'',
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, ?_, hD⟩, qwD_regs_keep hrk hR, trivial⟩
    show MergeOf _ _ _ (rowsAt cfg.E (cpyG _ _ _ _ _) 0 _)
    rw [rowsAt_cpyG_out _ _ (.inl (by omega))]; exact h1
  · have hb1 := bQ_eq (W := 1) (K := 5000) (pr := prZ) (e := qv m D g j 4) hS''
      (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1, hp0]; simp only [Callee.memcpy, prZ]; omega

end ZesuExec.Fn.SortBlock.C10553
