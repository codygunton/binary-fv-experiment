import ZesuExec.Fn.SortBlock.C9057.Ip2Lib

/-!
# `sort.block.block__anon_9057`: the buffer search's leaves (S28, P1; plan 292–297)

`findLastForward` from the frame copy of `items[a - 1]` (`B9057+0x2694`, `B9057+0x26c0`), its
`binaryLast` (`B9057+0x2748`, `B9057+0x2778`) and the search's end (`B9057+0x27b0`), as
`C10553/Ip1LeavesA.lean` with this copy's registers.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR w_ult w_add)

set_option maxRecDepth 8000

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

/-- `items.ptr - 24 + 24·n` is `&items[n - 1]`. -/
theorem ip_pmk {m : Machine} {n : Nat} (h1 : 1 ≤ n) (hn : n < 2 ^ 58) :
    pmk m 24 + w (24 * n) = ptr m + w (cfg.E * (n - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have e : w (2 ^ 64 - 24) + w (24 * (k + 1)) = w (24 * k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat]
    omega
  rw [pmk, BitVec.add_assoc, e, Nat.add_sub_cancel, cfgE]

theorem w24n {n : Nat} (hn : n < 2 ^ 58) : w (24 * (w n).toNat) = w (24 * n) := by
  rw [show (w n).toNat = n by simp only [w, BitVec.toNat_ofNat]; omega]


/-! ## The frame copy of `items[a - 1]` (`B9057+0x2640` → `B9057+0x2694`) -/

theorem envEi_vars {m mh : Machine} (i : Nat) : (envEi m mh).vars i = mh.reg (Fin.ofNat 32 i) := rfl

/-- The saved registers' slots lie above the frame copy. -/
theorem cp_not_saved {j : Nat} (hj : j < 12784) : j ∉ savedOffs cfg := by
  simp only [savedOffs, cfg, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, not_exists, not_and]
  intro s hs t ht
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem slots_lo12760 {m mh m' : Machine} {L : List (Nat × Word)}
    (hk : ∀ j < 12760, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j))
    (hL : (L.all fun p => decide (p.1 + 8 ≤ 12760)) = true) (hs : SlotsAre mh (frame cfg m) L) :
    SlotsAre m' (frame cfg m) L := by
  induction L with
  | nil => trivial
  | cons p L ih =>
    obtain ⟨o, v⟩ := p
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hL
    exact ⟨hs.1.keep fun t ht => hk _ (by omega), ih hL.2 hs.2⟩

theorem B9057.leaf_2640_1 : LeafGoal B9057.plan B9057.plan.cuts[292]! (B9057.plan.leaves addr% B9057 + 0x2640)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hz := i2_sizes hpre hlv hL5 hsq
  have hk := iSk_bounds haF hz.2.2.2.2.2.1
  have hl28 := hz.2.2.2.2.2.2.2.1
  have hB := bI1_fc hsl hlv hl28
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g18, g19, g21, g22, g23, g25, g26, -⟩ := hr'
  have v := envEi_vars (m := m) (mh := mh)
  have e1 : w (a - 1) + BitVec.ofNat 64 1 = w a := by
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]; congr 1; omega
  have s1 : w (lS m D g) - w a = w (lS m D g - a) := w_sub' (by omega) (by omega)
  have s2 : w (iF m D g s) - w a = w (iF m D g s - a) := w_sub' (by omega) (by omega)
  have nz : w (iF m D g s - a) ≠ 0 := w_ne0 (by omega) (by omega)
  have dv : w (lS m D g - a) / w (iF m D g s - a) = w (iSk m D g s a) := wdivN (by omega) (by omega)
  have e0 : (if (w (iSk m D g s a)).ult (BitVec.ofNat 64 1) then (1 : Word) else 0) = 0 := by
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_ult (by omega) (by omega)]
    simp only [decide_eq_true_eq, show ¬ iSk m D g s a < 1 by omega, if_false]
  have h19 := rN1_w g19 (by omega)
  have h22 := rN1_w g22 (by omega)
  refine ⟨by simp, by dsimp only; unfold bSr; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨Gc, hi, hs⟩ := hP
  have t21 : (mh.reg (Fin.ofNat 32 21)).toNat = a - 1 := by
    rw [g21]; simp only [w, BitVec.toNat_ofNat]; omega
  obtain ⟨hcp, hfr, hout⟩ := eiStep hpre hcom hm' hso rfl rfl
  have hb0 : (envEi m mh).base 0 = frame cfg m := by simp [envEi, entryEnv, Env.base]
  have hsp2 : m'.reg 2 = mh.reg 2 := by
    rw [← hm'.regs 2]; show Sym.eval _ (Sym.ptr 0 0) = _
    simp [Sym.eval, hb0, hcom.2.1]
  have hsp8 : m'.reg 8 = mh.reg 8 := by
    rw [← hm'.regs 8]; show Sym.eval _ (Sym.ptr 0 13104) = _
    rw [hcom.2.2.1]; simp only [Sym.eval, hb0]; unfold frame; exact ofInt_cancel _ _
  have hitems : ∀ e < len m, ∀ o < cfg.E,
      m'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)) :=
    fun e he o ho => hout _ fun ⟨j, hj, hq⟩ => items_not_frame hpre he ho hj hq
  have hcom' : Common cfg m m' := by
    refine common_frame hpre hcom (fun x hx => ?_) (fun j hj => ?_) hsp2 hsp8
    · by_cases hxf : ∃ j < cfg.fs, x = frame cfg m + w j
      · obtain ⟨j, hj, rfl⟩ := hxf
        by_cases hjc : 12760 ≤ j ∧ j < 12784
        · exact .inl ⟨j, hj, rfl, cp_not_saved hjc.2⟩
        · exact absurd (hfr j hj (by omega)) hx
      · exact absurd (hout x hxf) hx
    · by_cases hjc : 12760 ≤ j ∧ j < 12784
      · rw [show j = 12760 + (j - 12760) by omega, hcp _ (by omega)]; rfl
      · rw [hfr j hj (by omega)]; exact el_frame hpre hcom hj
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .fc) :=
    slots_lo12760 (fun j hj => hfr j (by rw [cfg_fs]; omega) (by omega)) (by rfl) hsl
  have hv' : VCp m m' Gc (a - 1) := by
    intro e he o ho
    obtain rfl : e = 0 := by omega
    simp only [cfgE] at ho
    rw [add_w_add, show 12760 + (cfg.E * 0 + o) = 12760 + o by simp [cfgE], hcp o ho, t21, add_w_add]
    have := hs (a - 1) (by omega) o (by simp only [cfgE]; omega)
    simp only [cfgE] at this
    rw [this]; rfl
  have g9' : m'.reg (Fin.ofNat 32 9) = w (iSk m D g s a) := by
    rd hm' 9
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, g25, g21, g19, g22, e1, s1, s2, nz,
      if_false, dv, e0]
    exact BitVec.add_zero _
  have g20' : m'.reg (Fin.ofNat 32 20) = w (lS m D g - iSk m D g s a) := by
    rd hm' 20
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, g25, g21, g19, g22, e1, s1, s2, nz,
      if_false, dv, e0]
    rw [show w (iSk m D g s a) + 0 = w (iSk m D g s a) from BitVec.add_zero _]
    exact w_sub' (by omega) (by omega)
  have g24' : m'.reg (Fin.ofNat 32 24) = w a := by
    rd hm' 24; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, g21, e1]
  have k18 : m'.reg (Fin.ofNat 32 18) = w s := by rd hm' 18; simp only [Sym.eval_var, v, g18]
  have k19 : m'.reg (Fin.ofNat 32 19) = w (iF m D g s) := by rd hm' 19; simp only [Sym.eval_var, v, g19]
  have k21 : m'.reg (Fin.ofNat 32 21) = w (a - 1) := by rd hm' 21; simp only [Sym.eval_var, v, g21]
  have k22 : m'.reg (Fin.ofNat 32 22) = w a := by rd hm' 22; simp only [Sym.eval_var, v, g22]
  have k23 : m'.reg (Fin.ofNat 32 23) = w (lR m D g) := by rd hm' 23; simp only [Sym.eval_var, v, g23]
  have k25 : m'.reg (Fin.ofNat 32 25) = w (lS m D g) := by rd hm' 25; simp only [Sym.eval_var, v, g25]
  have k26 : m'.reg (Fin.ofNat 32 26) = w 1 := by rd hm' 26; simp only [Sym.eval_var, v, g26]
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i2F_iff.mpr ⟨g, D, s, a, b, hpre, he, hcom', hlv, ⟨hL5, hsq, ha1, haF⟩, hsl',
      ⟨Gc, hi, hs.keep hitems, hv'⟩, ⟨g9', k18, k19, g20', k21, k22, k23, g24', k25, k26, trivial⟩⟩
  · have hlg := log2_lt28 (x := iSk m D g s a) (by omega)
    unfold bSr; dsimp only
    rw [bI1_fc hsl' hlv hl28, hB, rN1_w k19 (by omega), rN1_w k22 (by omega), rN1_w g9' (by omega), h19, h22]
    omega
/-! ## `findLastForward`: the linear step -/

theorem B9057.leaf_2694_0 : LeafGoal B9057.plan B9057.plan.cuts[293]! (B9057.plan.leaves addr% B9057 + 0x2694)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i2F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hz := i2_sizes hpre hlv hL5 hsq
  have hk := iSk_bounds haF hz.2.2.2.2.2.1
  have hl28 := hz.2.2.2.2.2.2.2.1
  have hB := bI1_fc hsl hlv hl28
  have hr' := hr
  simp only [I2.regs, RegsAre] at hr'
  obtain ⟨g9, g18, g19, g20, g21, g22, g23, g24, g25, g26, -⟩ := hr'
  have v := envF_vars cfg m mh
  obtain ⟨G1, hi, hs, hv⟩ := hP
  refine ⟨by simp, by dsimp only; unfold bSr; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs' : SliceIs cfg.E (len m) (ptr m) m' G1 := hs.keep fun _ _ _ _ => hall _
  have hv' : VCp m m' G1 (a - 1) := hv.keep fun _ _ _ _ => hall _
  have hsl' := SlotsAre.same hall hsl
  have s256 : (Sym.init 0 256 8).eval (envF cfg m mh) = pmk m 24 :=
    lvSlot hsl (by simp [I1.slots, i1B, Lv.slots, lvBase])
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B9057 + 0x26c0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = frame cfg m + w 12760 := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl]
    rd hm' 10; simp [Sym.eval, envF, entryEnv, Env.base]
  have g11 : m'.reg 11 = ptr m + w (cfg.E * (a + iSk m D g s a - 1)) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl]
    rd hm' 11
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, s256, v 24 (by decide),
      v 9 (by decide), g24, g9, w_add]
    rw [ix24_eval, w24n (by omega), ip_pmk (by omega) (by omega)]
  have g27 : m'.reg (Fin.ofNat 32 27) = w (a + iSk m D g s a) := by
    rd hm' 27
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 24 (by decide), v 9 (by decide), g24, g9, w_add]
  have hkr := ip_regs_keep hm' (l := [(9, w (iSk m D g s a)), (18, w s), (19, w (iF m D g s)),
    (20, w (lS m D g - iSk m D g s a)), (21, w (a - 1)), (22, w a), (23, w (lR m D g)), (24, w a),
    (25, w (lS m D g)), (26, w 1)]) (by rfl) ⟨g9, g18, g19, g20, g21, g22, g23, g24, g25, g26, trivial⟩
  have hR' : RegsAre m' (I2.regs m g D s a b .fr) := by
    obtain ⟨k9, k18, k19, k20, k21, k22, k23, k24, k25, k26, -⟩ := hkr
    exact ⟨k9, k18, k19, k20, k21, k22, k23, k24, k25, k26, g27, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callV_pre hpre hst.1 hs' (by omega) hv' g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := callV_post hpre hst.1 hs' (by omega) hv' g10 g11 hpost
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x26c0 := by rw [hq'.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' := slots_keepF hq'.2.2.2.2.1 (by rfl) hsl'
  all_goals have hR'' : RegsAre m'' (I2.regs m g D s a b .fr) := regs_saved hq'.2.2.2.1 (by rfl) hR'
  · exact hpc''
  · exact i2F_iff.mpr ⟨g, D, s, a, b, hpre, hpc'', hq'.1, hlv, ⟨hL5, hsq, ha1, haF⟩, hS'',
      ⟨G1, hi, hs'.keep hq'.2.2.2.2.2, vcp_keep hq'.2.2.2.2.1 hv', hq'.2.1⟩, hR''⟩
  · obtain ⟨q9, -, q19, -, -, q22, -⟩ := hR''
    unfold bSr; simp only [ltC, AeLessThan.bound]
    rw [bI1_fc hS'' hlv hl28, hB, rN1_w q19 (by omega), rN1_w q22 (by omega), rN1_w q9 (by omega),
      rN1_w g19 (by omega), rN1_w g22 (by omega), rN1_w g9 (by omega)]
    omega

/-! ## `findLastForward`'s comparison (true) -/

theorem B9057.leaf_26c0_0 : LeafGoal B9057.plan B9057.plan.cuts[294]! (B9057.plan.leaves addr% B9057 + 0x26c0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i2F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hz := i2_sizes hpre hlv hL5 hsq
  have hk := iSk_bounds haF hz.2.2.2.2.2.1
  have hl28 := hz.2.2.2.2.2.2.2.1
  have hB := bI1_fc hsl hlv hl28
  have hr' := hr
  simp only [I2.regs, RegsAre] at hr'
  obtain ⟨g9, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, -⟩ := hr'
  have v := envF_vars cfg m mh
  refine ⟨by simp, by dsimp only; unfold bSr; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hsl' := SlotsAre.same hall hsl
  have s248 : (Sym.init 0 248 8).eval (envF cfg m mh) = ptr m :=
    lvSlot hsl (by simp [I1.slots, i1B, Lv.slots, lvBase])
  have hkr := ip_regs_keep hm' (l := [(9, w (iSk m D g s a)), (18, w s), (19, w (iF m D g s)),
    (21, w (a - 1)), (22, w a), (23, w (lR m D g)), (25, w (lS m D g)), (26, w 1)]) (by rfl)
    ⟨g9, g18, g19, g21, g22, g23, g25, g26, trivial⟩
  have g24' : m'.reg (Fin.ofNat 32 24) = ptr m := by rd hm' 24; exact s248
  have g27' : m'.reg (Fin.ofNat 32 27) = w a := by rd hm' 27; simp only [Sym.eval_var, v 24 (by decide), g24]
  obtain ⟨G1, hi, hs, hv, -⟩ := hP
  exit_intro
  all_goals dsimp only
  · exact he
  · obtain ⟨k9, k18, k19, k21, k22, k23, k25, k26, -⟩ := hkr
    exact i2F_iff.mpr ⟨g, D, s, a, iSk m D g s a, hpre, he, hst.1, hlv,
      ⟨hL5, hsq, ha1, haF, hk.1, Nat.le_refl _⟩, hsl',
      ⟨G1, hi, hs.keep fun _ _ _ _ => hall _, hv.keep fun _ _ _ _ => hall _⟩,
      ⟨k9, k18, k19, k21, k22, k23, g24', k25, k26, g27', trivial⟩⟩
  · unfold bSr; dsimp only
    rw [bI1_fc hsl' hlv hl28, hB, rN1_w hkr.2.2.1 (by omega), rN1_w hkr.2.2.2.2.1 (by omega),
      rN1_w hkr.1 (by omega), rN1_w g19 (by omega), rN1_w g22 (by omega), rN1_w g9 (by omega)]
    omega

theorem B9057.leaf_26c0_1 : LeafGoal B9057.plan B9057.plan.cuts[294]! (B9057.plan.leaves addr% B9057 + 0x26c0)[1]! := by
  -- infeasible (distinct keys)
  leaf_intro
  intro m mh hA hc
  have h10 := fr_res hA
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, Sym.eval_bin, BinOp.eval,
    envF_vars cfg m mh 10 (by decide)] at hc0
  rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10] at hc0
  exact absurd hc0 (by decide)

theorem B9057.leaf_26c0_2 : LeafGoal B9057.plan B9057.plan.cuts[294]! (B9057.plan.leaves addr% B9057 + 0x26c0)[2]! := by
  -- infeasible (distinct keys)
  leaf_intro
  intro m mh hA hc
  have h10 := fr_res hA
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, Sym.eval_bin, BinOp.eval,
    envF_vars cfg m mh 10 (by decide)] at hc0
  rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10] at hc0
  exact absurd hc0 (by decide)

theorem B9057.leaf_26c0_3 : LeafGoal B9057.plan B9057.plan.cuts[294]! (B9057.plan.leaves addr% B9057 + 0x26c0)[3]! := by
  -- infeasible (distinct keys)
  leaf_intro
  intro m mh hA hc
  have h10 := fr_res hA
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, Sym.eval_bin, BinOp.eval,
    envF_vars cfg m mh 10 (by decide)] at hc0
  rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10] at hc0
  exact absurd hc0 (by decide)

/-! ## `binaryLast` over `[a, a + skip)` -/

theorem B9057.leaf_2748_0 : LeafGoal B9057.plan B9057.plan.cuts[295]! (B9057.plan.leaves addr% B9057 + 0x2748)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i2F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, hb1, hbk⟩ := hL
  have hz := i2_sizes hpre hlv hL5 hsq
  have hk := iSk_bounds haF hz.2.2.2.2.2.1
  have hl28 := hz.2.2.2.2.2.2.2.1
  have hB := bI1_fc hsl hlv hl28
  have hr' := hr
  simp only [I2.regs, RegsAre] at hr'
  obtain ⟨g9, g18, g19, g21, g22, g23, g24, g25, g26, g27, -⟩ := hr'
  have v := envF_vars cfg m mh
  obtain ⟨G1, hi, hs, hv⟩ := hP
  refine ⟨by simp, by dsimp only; unfold bSr; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs' : SliceIs cfg.E (len m) (ptr m) m' G1 := hs.keep fun _ _ _ _ => hall _
  have hv' : VCp m m' G1 (a - 1) := hv.keep fun _ _ _ _ => hall _
  have hsl' := SlotsAre.same hall hsl
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B9057 + 0x2778 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = frame cfg m + w 12760 := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl]
    rd hm' 10; simp [Sym.eval, envF, entryEnv, Env.base]
  have g20 : m'.reg (Fin.ofNat 32 20) = w (b / 2) := by
    rd hm' 20
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 9 (by decide), g9]
    exact w_srl1 (by omega)
  have g11 : m'.reg 11 = ptr m + w (cfg.E * (a + b / 2)) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl]
    rd hm' 11
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 24 (by decide), v 27 (by decide),
      v 9 (by decide), g24, g27, g9, w_srl1 (show b < 2 ^ 64 by omega), ix24_eval]
    rw [w24n (by omega), w24n (by omega), BitVec.add_assoc, w_add, cfgE]; congr 2; omega
  have hkr := ip_regs_keep hm' (l := [(9, w b), (18, w s), (19, w (iF m D g s)), (21, w (a - 1)),
    (22, w a), (23, w (lR m D g)), (24, ptr m), (25, w (lS m D g)), (26, w 1), (27, w a)]) (by rfl)
    ⟨g9, g18, g19, g21, g22, g23, g24, g25, g26, g27, trivial⟩
  have hR' : RegsAre m' (I2.regs m g D s a b .br) := by
    obtain ⟨k9, k18, k19, k21, k22, k23, k24, k25, k26, k27, -⟩ := hkr
    exact ⟨k9, k18, k19, g20, k21, k22, k23, k24, k25, k26, k27, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callV_pre hpre hst.1 hs' (by omega) hv' g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := callV_post hpre hst.1 hs' (by omega) hv' g10 g11 hpost
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x2778 := by rw [hq'.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' := slots_keepF hq'.2.2.2.2.1 (by rfl) hsl'
  all_goals have hR'' : RegsAre m'' (I2.regs m g D s a b .br) := regs_saved hq'.2.2.2.1 (by rfl) hR'
  · exact hpc''
  · exact i2F_iff.mpr ⟨g, D, s, a, b, hpre, hpc'', hq'.1, hlv, ⟨hL5, hsq, ha1, haF, hb1, hbk⟩, hS'',
      ⟨G1, hi, hs'.keep hq'.2.2.2.2.2, vcp_keep hq'.2.2.2.2.1 hv', hq'.2.1⟩, hR''⟩
  · obtain ⟨q9, -, q19, -, -, q22, -⟩ := hR''
    unfold bSr; simp only [ltC, AeLessThan.bound]
    rw [bI1_fc hS'' hlv hl28, hB, rN1_w q19 (by omega), rN1_w q22 (by omega), rN1_w q9 (by omega),
      rN1_w g19 (by omega), rN1_w g22 (by omega), rN1_w g9 (by omega)]
    omega

/-! ## `binaryLast`'s comparison (true) -/

theorem B9057.leaf_2778_0 : LeafGoal B9057.plan B9057.plan.cuts[296]! (B9057.plan.leaves addr% B9057 + 0x2778)[0]! := by
  leaf_intro
  intro m mh hA hc
  have h10 := br_res hA
  obtain ⟨g, D, s, a, b, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i2F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, hb1, hbk⟩ := hL
  have hz := i2_sizes hpre hlv hL5 hsq
  have hk := iSk_bounds haF hz.2.2.2.2.2.1
  have hl28 := hz.2.2.2.2.2.2.2.1
  have hB := bI1_fc hsl hlv hl28
  have hr' := hr
  simp only [I2.regs, RegsAre] at hr'
  obtain ⟨g9, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, -⟩ := hr'
  have v := envF_vars cfg m mh
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, v 20 (by decide), g20] at hc0
  rw [show BitVec.ofNat 64 0 = w 0 from rfl, w_bne (by omega) (by decide)] at hc0
  have hb2 : 1 ≤ b / 2 := by simp at hc0; omega
  refine ⟨by simp, by dsimp only; unfold bSr; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hsl' := SlotsAre.same hall hsl
  have hkr := ip_regs_keep hm' (l := [(18, w s), (19, w (iF m D g s)), (21, w (a - 1)),
    (22, w a), (23, w (lR m D g)), (24, ptr m), (25, w (lS m D g)), (26, w 1)]) (by rfl)
    ⟨g18, g19, g21, g22, g23, g24, g25, g26, trivial⟩
  have g9' : m'.reg (Fin.ofNat 32 9) = w (b / 2) := by
    rd hm' 9; simp only [Sym.eval_var, v 20 (by decide), g20]
  have g27' : m'.reg (Fin.ofNat 32 27) = w a := by
    rd hm' 27
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 27 (by decide), g27]
    rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10, w_cmp1, BitVec.zero_add]
  obtain ⟨G1, hi, hs, hv, -⟩ := hP
  exit_intro
  all_goals dsimp only
  · exact he
  · obtain ⟨k18, k19, k21, k22, k23, k24, k25, k26, -⟩ := hkr
    exact i2F_iff.mpr ⟨g, D, s, a, b / 2, hpre, he, hst.1, hlv,
      ⟨hL5, hsq, ha1, haF, hb2, by omega⟩, hsl',
      ⟨G1, hi, hs.keep fun _ _ _ _ => hall _, hv.keep fun _ _ _ _ => hall _⟩,
      ⟨g9', k18, k19, k21, k22, k23, k24, k25, k26, g27', trivial⟩⟩
  · have hlh := log2_half (x := b) (by omega)
    unfold bSr; dsimp only
    rw [bI1_fc hsl' hlv hl28, hB, rN1_w hkr.2.1 (by omega), rN1_w hkr.2.2.2.1 (by omega),
      rN1_w g9' (by omega), rN1_w g19 (by omega), rN1_w g22 (by omega), rN1_w g9 (by omega)]
    omega

theorem B9057.leaf_2778_1 : LeafGoal B9057.plan B9057.plan.cuts[296]! (B9057.plan.leaves addr% B9057 + 0x2778)[1]! := by
  -- infeasible (arithmetic): `index = a < find ≤ L = end`
  leaf_intro
  intro m mh hA hc
  have h10 := br_res hA
  obtain ⟨g, D, s, a, b, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i2F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, hb1, hbk⟩ := hL
  have hz := i2_sizes hpre hlv hL5 hsq
  simp only [I2.regs, RegsAre] at hr
  obtain ⟨g9, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, -⟩ := hr
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, Sym.eval_bin, BinOp.eval,
    envF_vars cfg m mh 10 (by decide), envF_vars cfg m mh 27 (by decide),
    envF_vars cfg m mh 25 (by decide), g27, g25] at hc1
  rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10, w_cmp1, BitVec.zero_add,
    w_beq (by omega) (by omega)] at hc1
  simp at hc1; omega

theorem B9057.leaf_2778_2 : LeafGoal B9057.plan B9057.plan.cuts[296]! (B9057.plan.leaves addr% B9057 + 0x2778)[2]! := by
  leaf_intro
  intro m mh hA hc
  have h10 := br_res hA
  obtain ⟨g, D, s, a, b, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i2F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, hb1, hbk⟩ := hL
  have hz := i2_sizes hpre hlv hL5 hsq
  have hl28 := hz.2.2.2.2.2.2.2.1
  have hB := bI1_fc hsl hlv hl28
  have hr' := hr
  simp only [I2.regs, RegsAre] at hr'
  obtain ⟨g9, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, -⟩ := hr'
  have v := envF_vars cfg m mh
  have e1 : w a + BitVec.ofNat 64 1 = w (a + 1) := by rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]
  have hc2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 22 (by decide), g22,
    v 19 (by decide), g19, e1] at hc2
  rw [w_bne (by omega) (by omega)] at hc2
  have haF' : a + 1 < iF m D g s := by simp at hc2; omega
  refine ⟨by simp, by dsimp only; unfold bSr; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hsl' := SlotsAre.same hall hsl
  have hkr := ip_regs_keep hm' (l := [(18, w s), (19, w (iF m D g s)), (23, w (lR m D g)),
    (25, w (lS m D g)), (26, w 1)]) (by rfl) ⟨g18, g19, g23, g25, g26, trivial⟩
  have g21' : m'.reg (Fin.ofNat 32 21) = w (a + 1 - 1) := by
    rd hm' 21
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 27 (by decide), g27]
    rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10, w_cmp1, BitVec.zero_add, Nat.add_sub_cancel]
  have g22' : m'.reg (Fin.ofNat 32 22) = w (a + 1) := by
    rd hm' 22; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 22 (by decide), g22, e1]
  obtain ⟨G1, hi, hs, -, -⟩ := hP
  exit_intro
  all_goals dsimp only
  · exact he
  · obtain ⟨k18, k19, k23, k25, k26, -⟩ := hkr
    exact i1F_iff.mpr ⟨g, D, s, a + 1, b, hpre, he, hst.1, hlv, ⟨hL5, hsq, by omega, haF'⟩, hsl',
      ⟨G1, hi, hs.keep fun _ _ _ _ => hall _⟩, ⟨k18, k19, g21', g22', k23, k25, k26, trivial⟩⟩
  · unfold bSr; dsimp only
    rw [bI1_fc hsl' hlv hl28, hB, rN1_w hkr.2.1 (by omega), rN1_w g22' (by omega), rN1_w g19 (by omega),
      rN1_w g22 (by omega)]
    have hk := iSk_bounds haF hz.2.2.2.2.2.1
    have hlg := log2_lt28 (x := b) (by omega)
    omega

theorem B9057.leaf_2778_3 : LeafGoal B9057.plan B9057.plan.cuts[296]! (B9057.plan.leaves addr% B9057 + 0x2778)[3]! := by
  leaf_intro
  intro m mh hA hc
  have h10 := br_res hA
  obtain ⟨g, D, s, a, b, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i2F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, hb1, hbk⟩ := hL
  have hz := i2_sizes hpre hlv hL5 hsq
  have hl28 := hz.2.2.2.2.2.2.2.1
  have hB := bI1_fc hsl hlv hl28
  have hr' := hr
  simp only [I2.regs, RegsAre] at hr'
  obtain ⟨g9, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, -⟩ := hr'
  have v := envF_vars cfg m mh
  have e1 : w a + BitVec.ofNat 64 1 = w (a + 1) := by rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]
  have hc2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 22 (by decide), g22,
    v 19 (by decide), g19, e1] at hc2
  rw [w_beq (by omega) (by omega)] at hc2
  have haF' : a + 1 = iF m D g s := by simpa using hc2
  refine ⟨by simp, by dsimp only; unfold bSr; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hsl' := SlotsAre.same hall hsl
  have hkr := ip_regs_keep hm' (l := [(18, w s), (19, w (iF m D g s)), (23, w (lR m D g)),
    (25, w (lS m D g)), (26, w 1)]) (by rfl) ⟨g18, g19, g23, g25, g26, trivial⟩
  have g21' : m'.reg (Fin.ofNat 32 21) = w (iF m D g s - 1) := by
    rd hm' 21
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 27 (by decide), g27]
    rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10, w_cmp1, BitVec.zero_add, ← haF',
      Nat.add_sub_cancel]
  have g22' : m'.reg (Fin.ofNat 32 22) = w (iF m D g s) := by
    rd hm' 22; simp only [Sym.eval_var, v 19 (by decide), g19]
  obtain ⟨G1, hi, hs, -, -⟩ := hP
  exit_intro
  all_goals dsimp only
  · exact he
  · obtain ⟨k18, k19, k23, k25, k26, -⟩ := hkr
    exact i2F_iff.mpr ⟨g, D, s, a, b, hpre, he, hst.1, hlv, ⟨hL5, hsq⟩, hsl',
      ⟨G1, hi, hs.keep fun _ _ _ _ => hall _⟩, ⟨k18, k19, g21', g22', k23, k25, k26, trivial⟩⟩
  · unfold bSr; dsimp only
    rw [bI1_fc hsl' hlv hl28, hB, rN1_w hkr.2.1 (by omega), rN1_w g22' (by omega), rN1_w g19 (by omega),
      rN1_w g22 (by omega)]
    have hk := iSk_bounds haF hz.2.2.2.2.2.1
    have hlg := log2_lt28 (x := b) (by omega)
    omega

/-! ## The search's end -/

theorem B9057.leaf_27b0_0 : LeafGoal B9057.plan B9057.plan.cuts[297]! (B9057.plan.leaves addr% B9057 + 0x27b0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i2F_iff.mp hA
  obtain ⟨hL5, hsq⟩ := hL
  have hz := i2_sizes hpre hlv hL5 hsq
  have hl28 := hz.2.2.2.2.2.2.2.1
  have hB := bI1_fc hsl hlv hl28
  have hr' := hr
  simp only [I2.regs, RegsAre] at hr'
  obtain ⟨g18, g19, g21, g22, g23, g25, g26, -⟩ := hr'
  refine ⟨by simp, by dsimp only; unfold bSr; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hsl' := SlotsAre.same hall hsl
  have hkr := ip_regs_keep hm' (l := [(18, w s), (19, w (iF m D g s)), (21, w (iF m D g s - 1)),
    (22, w (iF m D g s)), (23, w (lR m D g)), (25, w (lS m D g)), (26, w 1)]) (by rfl)
    ⟨g18, g19, g21, g22, g23, g25, g26, trivial⟩
  have g24' : m'.reg (Fin.ofNat 32 24) = w (lS m D g) := by
    rd hm' 24; exact lvSlot hsl (by simp [I1.slots, i1B])
  exit_intro
  all_goals dsimp only
  · exact he
  · obtain ⟨k18, k19, k21, k22, k23, k25, k26, -⟩ := hkr
    exact i2F_iff.mpr ⟨g, D, s, a, b, hpre, he, hst.1, hlv, ⟨hL5, hsq⟩, hsl', lvItems_same hall hP,
      ⟨k18, k19, k21, k22, k23, g24', k25, k26, trivial⟩⟩
  · unfold bSr; dsimp only
    rw [bI1_fc hsl' hlv hl28, hB, rN1_w hkr.2.1 (by omega), rN1_w hkr.2.2.2.1 (by omega),
      rN1_w g19 (by omega), rN1_w g22 (by omega)]
    omega

/-! ## After the search (`B9057+0x27bc`): the infeasible arms -/

/-- The facts the infeasible leaves of `B9057+0x27bc` read. -/
theorem fe_facts {pc : Nat} {m mh : Machine} (hA : (i2F pc .fe).A m mh) :
    ∃ g D s, (Sym.init 0 384 8).eval (envF cfg m mh) = w (lS m D g / s) ∧
      (Sym.init 0 360 8).eval (envF cfg m mh) = w (2 * iB m D g s) ∧
      mh.reg (Fin.ofNat 32 18) = w s ∧ mh.reg (Fin.ofNat 32 19) = w (iF m D g s) ∧
      mh.reg (Fin.ofNat 32 22) = w (iF m D g s) ∧ 21 < s ∧ s ≤ lS m D g ∧ lS m D g < 2 ^ 28 ∧
      iF m D g s = (if s ≤ 512 then iB m D g s else 2 * iB m D g s) ∧ iB m D g s = lS m D g / s + 1 ∧
      2 * iB m D g s ≤ lS m D g := by
  obtain ⟨g, D, s, a, b, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i2F_iff.mp hA
  obtain ⟨hL5, hsq⟩ := hL
  have hz := i2_sizes hpre hlv hL5 hsq
  simp only [I2.regs, RegsAre] at hr
  obtain ⟨g18, g19, g21, g22, -⟩ := hr
  exact ⟨g, D, s, lvSlot hsl (by simp [I1.slots]), lvSlot hsl (by simp [I1.slots]), g18, g19, g22,
    hz.1, hz.2.2.2.2.2.2.2.2, by omega, hz.2.2.2.1, rfl, hz.2.2.1⟩

theorem B9057.leaf_27bc_0 : LeafGoal B9057.plan B9057.plan.cuts[298]! (B9057.plan.leaves addr% B9057 + 0x27bc)[0]! := by
  -- infeasible (arithmetic): `L / s < bs ≤ find = count`
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, s384, s360, g18, g19, g22, h21, hsL, hL28, hF, hB, h2B⟩ := fe_facts hA
  have hc0 := hc _ List.mem_cons_self
  exfalso
  simp only [SBool.eval, Sym.eval_var, envF_vars cfg m mh 22 (by decide), g22, s384] at hc0
  rw [w_ult (by omega) (by split at hF <;> omega)] at hc0
  simp at hc0; split at hF <;> omega

theorem B9057.leaf_27bc_1 : LeafGoal B9057.plan B9057.plan.cuts[298]! (B9057.plan.leaves addr% B9057 + 0x27bc)[1]! := by
  -- infeasible (arithmetic): `L / s < bs ≤ find = count`
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, s384, s360, g18, g19, g22, h21, hsL, hL28, hF, hB, h2B⟩ := fe_facts hA
  have hc0 := hc _ List.mem_cons_self
  exfalso
  simp only [SBool.eval, Sym.eval_var, envF_vars cfg m mh 22 (by decide), g22, s384] at hc0
  rw [w_ult (by omega) (by split at hF <;> omega)] at hc0
  simp at hc0; split at hF <;> omega

theorem B9057.leaf_27bc_4 : LeafGoal B9057.plan B9057.plan.cuts[298]! (B9057.plan.leaves addr% B9057 + 0x27bc)[4]! := by
  -- infeasible (arithmetic): `s > 512` gives `find = 2·bs`
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, s384, s360, g18, g19, g22, h21, hsL, hL28, hF, hB, h2B⟩ := fe_facts hA
  have c1 := hc (.ne (.var 22) (.init 0 360 8)) (by decide)
  have c3 := hc (.geu (.var 18) (.lit 513)) (by decide)
  exfalso
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, envF_vars cfg m mh 22 (by decide),
    envF_vars cfg m mh 18 (by decide), g22, g18, s360] at c1 c3
  rw [w_bne (by split at hF <;> omega) (by omega)] at c1
  rw [show (BitVec.ofNat 64 513 : Word) = w 513 from rfl, w_ult (by omega) (by omega)] at c3
  simp at c1 c3; rw [if_neg (by omega)] at hF; omega

theorem B9057.leaf_27bc_5 : LeafGoal B9057.plan B9057.plan.cuts[298]! (B9057.plan.leaves addr% B9057 + 0x27bc)[5]! := by
  -- infeasible (arithmetic): `s > 512` gives `find = 2·bs`
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, s384, s360, g18, g19, g22, h21, hsL, hL28, hF, hB, h2B⟩ := fe_facts hA
  have c1 := hc (.ne (.var 22) (.init 0 360 8)) (by decide)
  have c3 := hc (.geu (.var 18) (.lit 513)) (by decide)
  exfalso
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, envF_vars cfg m mh 22 (by decide),
    envF_vars cfg m mh 18 (by decide), g22, g18, s360] at c1 c3
  rw [w_bne (by split at hF <;> omega) (by omega)] at c1
  rw [show (BitVec.ofNat 64 513 : Word) = w 513 from rfl, w_ult (by omega) (by omega)] at c3
  simp at c1 c3; rw [if_neg (by omega)] at hF; omega

theorem B9057.leaf_27bc_6 : LeafGoal B9057.plan B9057.plan.cuts[298]! (B9057.plan.leaves addr% B9057 + 0x27bc)[6]! := by
  -- infeasible (arithmetic): `count = find` (`s6 = s3`)
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, s384, s360, g18, g19, g22, h21, hsL, hL28, hF, hB, h2B⟩ := fe_facts hA
  have c1 := hc (.ne (.var 22) (.init 0 360 8)) (by decide)
  have c2 := hc (.eq (.var 19) (.init 0 360 8)) (by decide)
  exfalso
  simp only [SBool.eval, Sym.eval_var, envF_vars cfg m mh 22 (by decide),
    envF_vars cfg m mh 19 (by decide), g22, g19] at c1 c2
  simp only [bne, c2, Bool.not_true] at c1
  exact Bool.false_ne_true c1

end ZesuExec.Fn.SortBlock.C9057
