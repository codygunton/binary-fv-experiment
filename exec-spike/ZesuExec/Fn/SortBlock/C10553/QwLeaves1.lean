import ZesuExec.Fn.SortBlock.C10553.QwLib

/-!
# `sort.block.block__anon_10553`: the 4-way cache branch's entry and quad head (programme plan S28)

* The level head `B10553+0x2204` → the quad loop's head `B10553+0x226c` (`decimal_step ≤ 127`,
  `4·decimal_step ≤ len`; `j = 0`, `qinv_start`).
* The quad head → the first comparison `lt(items[c-1], items[a])` (`B10553+0x235c`): the run computes
  the quad's starts `b … e` and carries (`quad_words`) and stores them in the frame.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Inv)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

theorem shl2 (x : Nat) : (w x <<< ((BitVec.ofNat 64 2).toNat % 64)) = w (4 * x) := by
  rw [show (BitVec.ofNat 64 2).toNat % 64 = 2 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, w, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-! ## The level head → the quad head -/

theorem B10553.leaf_2204_1 : LeafGoal B10553.plan B10553.plan.cuts[202]! (B10553.plan.leaves addr% B10553 + 0x2204)[1]! := by
  leaf_intro
  intro m mh hA hc
  have hbl := bLv_ge hA
  obtain ⟨g, D, hpre, -, hcom, hlv, hsl, hit, hr⟩ := lvF_iff.mp hA
  simp only [Bool.false_eq_true, if_false] at hit
  have hR0 := hr
  simp only [lvRegs, RegsAre] at hR0
  obtain ⟨g9, g14, g15, g18, g20, g25, g27, -⟩ := hR0
  have hl26 := len_lt hpre
  have hb := lS_bounds hlv
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s232 : (Sym.init 0 232 8).eval (envF cfg m mh) = w (len m) := slot_init hsl (by simp [lvSlots])
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hc2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 15 (by decide), g15,
    s232, shl2] at hc1 hc2
  have h128 : lS m D g < 128 := by
    rw [w_ult (by omega) (by omega)] at hc1; simp at hc1; omega
  have h4 : 4 * lS m D g ≤ len m := by
    rw [w_ult (by omega) (by omega)] at hc2; simp at hc2; omega
  refine ⟨by simp, by dsimp only; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hrl : 0 < 1 := by decide
  have rv : ∀ r ∈ [9, 14, 15, 18, 20, 25, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr'; omega)]
    simp at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have s248 : FrameU64 m' (frame cfg m) 248 (w (4 * lS m D g)) :=
    frameU64_val hm' (by decide) (sv := .bin .sll (.var 15) (.lit 2)) rfl (by decide) (by
      simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 15 (by decide), g15, shl2])
  have s256 : FrameU64 m' (frame cfg m) 256 (w (2 * lS m D g)) :=
    frameU64_val hm' (by decide) (sv := .bin .sll (.var 15) (.lit 1)) rfl (by decide) (by
      simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 15 (by decide), g15, shl1])
  have s264 : FrameU64 m' (frame cfg m) 264 (w (lR m D g)) :=
    frameU64_val hm' (by decide) (sv := .var 14) rfl (by decide) (by rw [Sym.eval_var, v 14 (by decide), g14])
  have s280 : FrameU64 m' (frame cfg m) 280 (w (lS m D g)) :=
    frameU64_val hm' (by decide) (sv := .var 15) rfl (by decide) (by rw [Sym.eval_var, v 15 (by decide), g15])
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D 0 0 0 .head) := by
    simp only [Qw.slots, qBase]
    exact SlotsAre.append (slotsAre_keep hm' (by decide) (by rfl) hsl) ⟨s248, s256, s264, s280, trivial⟩
  have hS : slS m m' = lS m D g := slS_eq hsl' (by simp [Qw.slots, qBase]) hlv hl26
  have h24 : m'.reg (Fin.ofNat 32 24) = 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 24]; rfl
  exit_intro
  all_goals dsimp only
  · exact he
  · refine qwF_iff.mpr ⟨g, D, 0, 0, 0, 0, hpre, he, hst.1, hlv, ⟨⟨h128, h4⟩, by have := hlv.1; simp; omega⟩,
      hsl', ?_, ?_, ?_⟩
    · obtain ⟨Gc, hi, hs⟩ := hit
      exact ⟨Gc, qinv_start hi, hs.keep hst.2⟩
    · simp only [pwBase, RegsAre]
      exact ⟨(rv 9 (by simp)).trans g9, (rv 18 (by simp)).trans g18, (rv 27 (by simp)).trans g27, trivial⟩
    · simp only [Qw.regs, RegsAre]
      refine ⟨?_, (rv 14 (by simp)).trans g14, (rv 15 (by simp)).trans g15, (rv 20 (by simp)).trans g20,
        ?_, (rv 25 (by simp)).trans g25, trivial⟩
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 10]; show (Sym.lit 0).eval _ = _; simp [qn, numAt, Sym.eval_lit]
      · rw [h24]; simp [qv, lv, decAt]
  · unfold bQh
    rw [hS, show m'.reg 24 = m'.reg (Fin.ofNat 32 24) from rfl, h24]
    have := log2_lS_lt hlv hl26
    unfold bLv at hbl ⊢
    rw [show mh.reg 15 = mh.reg (Fin.ofNat 32 15) from rfl, g15, lv_reg15 hlv hl26] at hbl ⊢
    rw [show (0 : Word).toNat = 0 from rfl, Nat.sub_zero]
    have : 2 ^ 30 * len m < 2 ^ 56 - 2 ^ 22 := by omega
    omega

/-! ## The quad head → `lt(items[c-1], items[a])` -/

theorem B10553.leaf_226c_0 : LeafGoal B10553.plan B10553.plan.cuts[216]! (B10553.plan.leaves addr% B10553 + 0x226c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, hinv, hs⟩, hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  obtain ⟨w1, wb, w2, wc, w3, wd, wn4, wc4, we⟩ := quad_words hpre hlv hq hj hr
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r10, r14, r15, r20, r24, r25, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bQh_eq (K := 2 ^ 20) hsl (by simp [Qw.slots, qBase]) hlv hl26 r24 (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have fl : ∀ c : Prop, ∀ [Decidable c], w (if c then 1 else 0) ^^^ 1#64 = w (if c then 0 else 1) :=
    fun c _ => w_flip c
  have x1 : (Sym.bin .xor sqC1 (.lit 1)).eval (envF cfg m mh) = w (qf m D g j 0) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, w1, qf]; exact fl _
  have x2 : (Sym.bin .xor sqC2 (.lit 1)).eval (envF cfg m mh) = w (qf m D g j 1) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, w2, qf]; exact fl _
  have x3 : (Sym.bin .xor sqC3 (.lit 1)).eval (envF cfg m mh) = w (qf m D g j 2) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, w3, qf]; exact fl _
  have x4 : (Sym.bin .xor sqC4 (.lit 1)).eval (envF cfg m mh) = w (qf m D g j 3) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, wc4, qf, qfl, qs7]; rw [w_ite01]; exact fl _
  have hsl'' : SlotsAre m' (frame cfg m) (Qw.slots m g D j 0 0 .r1) := by
    simp only [Qw.slots, qGeo]
    refine SlotsAre.append (SlotsAre.append (SlotsAre.append (slotsAre_keep hm' (by decide) (by rfl) hsl)
      ⟨?_, ?_, ?_, ?_, ?_, trivial⟩) ⟨?_, trivial⟩) ⟨?_, trivial⟩
    · exact frameU64_val hm' (by decide) (sv := .bin .xor sqC4 (.lit 1)) rfl (by decide) x4
    · exact frameU64_val hm' (by decide) (sv := .bin .xor sqC3 (.lit 1)) rfl (by decide) x3
    · exact frameU64_val hm' (by decide) (sv := .bin .xor sqC2 (.lit 1)) rfl (by decide) x2
    · exact frameU64_val hm' (by decide) (sv := sqC4) rfl (by decide) wc4
    · exact frameU64_val hm' (by decide) (sv := sqE) rfl (by decide) we
    · exact frameU64_val hm' (by decide) (sv := .bin .xor sqC1 (.lit 1)) rfl (by decide) x1
    · exact frameU64_val hm' (by decide) (sv := .bin .mul sqC (.var 27)) rfl (by decide) (by
        simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, wc, v 27 (by decide), r27, w_mul, Nat.mul_comm])
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x235c := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have e20 : (Sym.bin .add (.var 25) (.bin .mul sqC (.var 27))).eval (envF cfg m mh) =
      ptr m + w (cfg.E * (qv m D g j 2 - 1)) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, wc, v 25 (by decide), v 27 (by decide), r25, r27, pm,
      cfgE]
    exact pm_mul _ (by omega)
  have e24 : (Sym.bin .add (.var 9) (.bin .mul (.var 24) (.var 27))).eval (envF cfg m mh) =
      ptr m + w (cfg.E * qv m D g j 0) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 24 (by decide), v 27 (by decide),
      r9, r24, r27, cfgE, ptr_mul, BitVec.add_zero]
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (qv m D g j 2 - 1)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]; exact e20
  have g11 : m'.reg 11 = ptr m + w (cfg.E * qv m D g j 0) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]; exact e24
  have hR : RegsAre m' (pwBase m ++ Qw.regs m g D j 0 0 0 .r1) := by
    simp only [pwBase, Qw.regs, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, ?_, ?_, ?_, ?_, ?_, ?_,
      (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, ?_, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 19]; exact wd
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 20]; exact e20
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 21]; exact wc
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 22]; exact (Sym.eval_var _ _).trans ((v 24 (by decide)).trans r24)
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 23]; exact wn4
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 24]; exact e24
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 26]; exact wb
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hs' (by omega) (by omega) (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := call_post hpre hst.1 hs' (e1 := qv m D g j 2 - 1) (e0 := qv m D g j 0) (by omega) (by omega) g10 g11 hpost
  · rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hR'' := regsW_call hq'.2.2.2.2 rfl hR
    rw [regsAre_append] at hR''
    exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre,
      by rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hq'.1, hlv, ⟨hq, hj⟩, slotsW_call hpre hst.1 hpost hsl'' rfl, ⟨Gc, ⟨hinv, hq'.2.1⟩, hq'.2.2.1⟩,
      hR''.1, hR''.2⟩
  · have hb1 := bQ_eq (W := 3) (K := 5000) (pr := prZ) (e := qv m D g j 4)
      (slotsW_call hpre hst.1 hpost hsl'' rfl) (by simp [Qw.slots, qBase]) (by simp [Qw.slots, qGeo]) hlv hl26 hel
    rw [hb0, hb1]; simp only [ltC, BaLessThan.bound, prZ]; omega

end ZesuExec.Fn.SortBlock.C10553
