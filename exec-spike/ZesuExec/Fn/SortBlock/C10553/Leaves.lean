import ZesuExec.Fn.SortBlock.C10553.Plan
import ZesuExec.Fn.SortBlock.C10553.NetLeafLib
import ZesuExec.Vc.Tactics
import ZesuExec.Image.Names

/-!
# `sort.block.block__anon_10553`: cut lemmas and leaves

The assertions are forms (`C10553/Forms.lean`); the proofs go through the `_iff` lemmas to the
propositions and use the shared step lemmas of `Fn/SortBlock/Cuts.lean` (`entry_step`,
`plain_step`, `swap_step`, `epi_post`, the cut facts) and this copy's comparator lemmas
(`call_pre`, `call_post`) and model lemmas (`sp_*`) of `C10553/Lemmas.lean`.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy)
open ZesuExec.Fn.Rotate (SliceIs RegsAre revAt rev)

-- `exit_intro` walks the plan's cut list (150 cuts)
set_option maxRecDepth 4000

/-! ## Cut points (tier 1: `sonic` provers on `zmap pack`; `cut_c8`, `cut_f0`,
`cut_5d38` finished at tier 2) -/

theorem B10553.cut_0 : CutOK B10553.plan B10553.plan.cuts[0]! := by
  cut_intro
  rintro g m hA
  have h : fE.A g m := hA
  rw [fE_iff] at h
  obtain ⟨rfl, hpc, hpre⟩ := h
  exact ⟨(cut0_facts hpre).1, (cut0_facts hpre).2, hpre.1, hpc⟩

theorem B10553.cut_80 : CutOK B10553.plan B10553.plan.cuts[1]! := by
  cut_intro
  intro m mh h
  have h1 := (retF_iff (m := m) (mh := mh)).1 h
  unfold RetA at h1
  have hf := Rotate.cutO_facts (mh := mh)
  exact ⟨hf.1, hf.2, by conj_assumption, by conj_assumption⟩

theorem B10553.cut_8c : CutOK B10553.plan B10553.plan.cuts[2]! := by
  cut_intro
  rintro m mh hA
  have hS := swapF_iff.1 hA
  unfold SwapA at hS
  obtain ⟨hpre, hpc, hlen, hcom, -, k, hk, hsl, hb, -⟩ := hS
  have h0 : w 0 = 0#64 := rfl
  have hb' : mh.reg (Fin.ofNat 32 10) - w 0 = ptr m + w (cfg.E * 0 + k) := by
    rw [hb, h0, BitVec.sub_zero, Nat.add_zero]
  have hW := cutW_facts (c := cfg) (r := 10) (off := 0) (i := 0) (k := k) hpre (by decide)
    (by rw [hlen]; decide) hk hsl hb'
  exact ⟨hW.1, hW.2, hcom.1, hpc⟩

theorem B10553.cut_b8 : CutOK B10553.plan B10553.plan.cuts[3]! := by
  cut_intro
  rintro m mh hA
  have h := retF_iff.1 hA
  unfold RetA at h
  exact ⟨Rotate.cutO_facts.1, Rotate.cutO_facts.2, by conj_assumption, hA.1⟩

theorem B10553.cut_c8 : CutOK B10553.plan B10553.plan.cuts[4]! := by
  cut_intro
  intro g mh hA
  have h := (swapF_iff (m := g) (mh := mh)).1 hA
  unfold SwapA at h
  obtain ⟨hP, hpc, hL, hC, -, k, hS, hSl, hreg, -⟩ := h
  have hb : mh.reg (Fin.ofNat 32 19) - w 104 = ptr g + w (cfg.E * 1 + k) := by
    rw [hreg]
    exact sub_off _ _ _ _
  have hW := cutW_facts (c := cfg) (r := 19) (off := 104) (i := 1) (k := k) hP (by decide)
    (by omega) hS hSl hb
  exact ⟨hW.1, hW.2, hC.1, hpc⟩

theorem B10553.cut_f0 : CutOK B10553.plan B10553.plan.cuts[5]! := by
  cut_intro
  intro m mh h
  dsimp only at h ⊢
  unfold fc0 at h
  rw [retF_iff] at h
  unfold RetA at h
  obtain ⟨-, hpc, -, hcom, -, -, -⟩ := h
  exact ⟨Rotate.cutO_facts.1, Rotate.cutO_facts.2, hcom.1, hpc⟩

theorem B10553.cut_fc : CutOK B10553.plan B10553.plan.cuts[6]! := by
  cut_intro
  rintro g mh hA
  dsimp only at hA
  unfold fcc at hA
  rw [swapF_iff] at hA
  unfold SwapA at hA
  obtain ⟨hpre, hpc, hlen, hcom, -, k, hk, hs, hreg, -⟩ := hA
  have hb : mh.reg (Fin.ofNat 32 9) - w 0 = ptr g + w (cfg.E * 0 + k) := by
    rw [hreg]
    simp [w, cfgE]
  have hi : 0 + 2 ≤ len g := by omega
  obtain ⟨hWF, hM⟩ := cutW_facts hpre (by decide) hi hk hs hb
  exact ⟨hWF, hM, hcom.1, hpc⟩

theorem B10553.cut_5d30 : CutOK B10553.plan B10553.plan.cuts[7]! := by
  cut_intro
  rintro m mh hA
  have hR := retF_iff.1 hA
  unfold RetA at hR
  obtain ⟨-, hpc, -, hcom, -, -, -⟩ := hR
  exact ⟨Rotate.cutO_facts.1, Rotate.cutO_facts.2, hcom.1, hpc⟩

theorem B10553.cut_5d38 : CutOK B10553.plan B10553.plan.cuts[8]! := by
  cut_intro
  intro g mh hA
  have h := (swapF_iff (m := g) (mh := mh)).1 hA
  unfold SwapA at h
  obtain ⟨hP, hpc, hL, hC, -, k, hS, hSl, hreg, -⟩ := h
  have hb : mh.reg (Fin.ofNat 32 9) - w 0 = ptr g + w (cfg.E * 0 + k) := by
    rw [hreg]
    exact sub_off _ _ _ _
  have hW := cutW_facts (c := cfg) (r := 9) (off := 0) (i := 0) (k := k) hP (by decide)
    (by omega) hS hSl hb
  exact ⟨hW.1, hW.2, hC.1, hpc⟩

theorem B10553.cut_5d50 : CutOK B10553.plan B10553.plan.cuts[9]! := by
  cut_intro
  intro g mh h
  have hE := epiF_iff.1 h
  unfold EpiA at hE
  obtain ⟨hpre, hpc, hcom, -⟩ := hE
  exact ⟨(cutE_facts hpre hcom).1, (cutE_facts hpre hcom).2, hcom.1, hpc⟩

/-! ## Entry (`len = 3`, `len ≤ 1`, `len = 2`; the leaf to `B10553+0x2c8`, `len ≥ 4`, is in
`C10553/LoopLeaves.lean`) -/

theorem B10553.leaf_0_1 : LeafGoal B10553.plan B10553.plan.cuts[0]! (B10553.plan.leaves addr% B10553)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨rfl, hpc, hpre⟩ := fE_iff.mp hA
  simp [SBool.eval, Sym.eval, env0, entryEnv] at hc
  have hlen : len mh = 3 := by unfold len; rw [hc.2.2]; rfl
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := entry_step hpre hm' hso rfl rfl rfl rfl
  have r1 : m'.reg 1 = w addr% B10553 + 0x80 := (Rotate.reg_at hm' 1).trans rfl
  have r10 : m'.reg 10 = ptr mh + w (cfg.E * 1) := (Rotate.reg_at hm' 10).trans (by
    simp [SState.reg, Sym.eval, env0, entryEnv, Env.base, cfgE])
  have r11 : m'.reg 11 = ptr mh + w (cfg.E * 0) := (Rotate.reg_at hm' 11).trans (by
    simp [SState.reg, Sym.eval, env0, entryEnv, Env.base, cfgE])
  have r9 : m'.reg (Fin.ofNat 32 9) = ptr mh := by
    rw [Rotate.reg_at hm' 9]; simp [SState.reg, Sym.eval, env0, entryEnv, Env.base]
  have r18 : m'.reg (Fin.ofNat 32 18) = ptr mh + w 104 := by
    rw [Rotate.reg_at hm' 18]; simp [SState.reg, Sym.eval, env0, entryEnv, Env.base]
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hst.2 (e1 := 1) (e0 := 0) (by omega) (by omega) (by decide) r10 r11
      (by unfold RetAligned; rw [r1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq := call_post hpre hst.1 hst.2 (by omega) (by omega) r10 r11 hpost
  · rw [hq.2.2.2.1, r1]; decide
  · refine retF_iff.mpr ⟨hpre, by rw [hq.2.2.2.1, r1]; decide, hlen, hq.1, hq.2.1, hq.2.2.1, ?_⟩
    simp only [RegsAre]
    exact ⟨(hq.2.2.2.2 9 (by decide)).trans r9, (hq.2.2.2.2 18 (by decide)).trans r18, trivial⟩
  · simp [ltC, BaLessThan.bound, bound]

theorem B10553.leaf_0_2 : LeafGoal B10553.plan B10553.plan.cuts[0]! (B10553.plan.leaves addr% B10553)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨rfl, hpc, hpre⟩ := fE_iff.mp hA
  simp [SBool.eval, Sym.eval, env0, entryEnv] at hc
  have hlen : len mh ≤ 1 := by
    unfold len
    obtain ⟨h1, h2, h3⟩ := hc
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h1
    have e2 : (mh.reg 11).toNat ≠ 2 := fun e => h2 (BitVec.eq_of_toNat_eq (by simp [e]))
    have e3 : (mh.reg 11).toNat ≠ 3 := fun e => h3 (BitVec.eq_of_toNat_eq (by simp [e]))
    omega
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := entry_step hpre hm' hso rfl rfl rfl rfl
  exit_intro
  all_goals dsimp only
  · exact he
  · exact epiF_iff.mpr ⟨hpre, he, hst.1, G0 cfg mh, hst.2, sp_short hlen⟩
  · simp [bound]

theorem B10553.leaf_0_3 : LeafGoal B10553.plan B10553.plan.cuts[0]! (B10553.plan.leaves addr% B10553)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨rfl, hpc, hpre⟩ := fE_iff.mp hA
  simp [SBool.eval, Sym.eval, env0, entryEnv] at hc
  have hlen : len mh = 2 := by unfold len; rw [hc.2]; rfl
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := entry_step hpre hm' hso rfl rfl rfl rfl
  have r1 : m'.reg 1 = w addr% B10553 + 0x5d30 := (Rotate.reg_at hm' 1).trans rfl
  have r10 : m'.reg 10 = ptr mh + w (cfg.E * 1) := (Rotate.reg_at hm' 10).trans (by
    simp [SState.reg, Sym.eval, env0, entryEnv, Env.base, cfgE])
  have r11 : m'.reg 11 = ptr mh + w (cfg.E * 0) := (Rotate.reg_at hm' 11).trans (by
    simp [SState.reg, Sym.eval, env0, entryEnv, Env.base, cfgE])
  have r9 : m'.reg (Fin.ofNat 32 9) = ptr mh := by
    rw [Rotate.reg_at hm' 9]; simp [SState.reg, Sym.eval, env0, entryEnv, Env.base]
  have r18 : m'.reg (Fin.ofNat 32 18) = ptr mh + w 104 := by
    rw [Rotate.reg_at hm' 18]; simp [SState.reg, Sym.eval, env0, entryEnv, Env.base]
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hst.2 (e1 := 1) (e0 := 0) (by omega) (by omega) (by decide) r10 r11
      (by unfold RetAligned; rw [r1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq := call_post hpre hst.1 hst.2 (by omega) (by omega) r10 r11 hpost
  · rw [hq.2.2.2.1, r1]; decide
  · refine retF_iff.mpr ⟨hpre, by rw [hq.2.2.2.1, r1]; decide, hlen, hq.1, hq.2.1, hq.2.2.1, ?_⟩
    simp only [RegsAre]
    exact ⟨(hq.2.2.2.2 9 (by decide)).trans r9, (hq.2.2.2.2 18 (by decide)).trans r18, trivial⟩
  · simp [ltC, BaLessThan.bound, bound]

/-! ## Three elements: after the first comparison -/

theorem B10553.leaf_80_0 : LeafGoal B10553.plan B10553.plan.cuts[1]! (B10553.plan.leaves addr% B10553 + 0x80)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hlen, hcom, hs, h10, hR⟩ := retF_iff.mp hA
  simp only [RegsAre] at hR
  have hlt : lt (G0 cfg m) 0 = false :=
    res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, Rotate.envO, entryEnv] using hc)
  have hG1 : G1 m = G0 cfg m := by unfold G1; rw [hlt]; rfl
  refine ⟨by simp, by simp, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hk := Rotate.keeps_of hm' (Rotate.entryEnv_vars_lt _ _) (l := [2, 8, 9, 18]) (by decide)
  have hst := plain_step hpre hcom hs hso (hk 2 (by decide)) (hk 8 (by decide))
  have r1 : m'.reg 1 = w addr% B10553 + 0xb8 := (Rotate.reg_at hm' 1).trans rfl
  have r9 : m'.reg (Fin.ofNat 32 9) = ptr m := (hk 9 (by decide)).trans hR.1
  have r18 : m'.reg (Fin.ofNat 32 18) = ptr m + w 104 := (hk 18 (by decide)).trans hR.2.1
  have r10 : m'.reg 10 = ptr m + w (cfg.E * 2) := (Rotate.reg_at hm' 10).trans (by
    simp [SState.reg, Sym.eval, BinOp.eval, Rotate.envO, entryEnv, cfgE]; exact hR.1)
  have r11 : m'.reg 11 = ptr m + w (cfg.E * 1) := (Rotate.reg_at hm' 11).trans (by
    simp [SState.reg, Sym.eval, Rotate.envO, entryEnv, cfgE]; exact hR.2.1)
  have r19 : m'.reg (Fin.ofNat 32 19) = ptr m + w 208 := (Rotate.reg_at hm' 19).trans (by
    simp [SState.reg, Sym.eval, BinOp.eval, Rotate.envO, entryEnv]; exact hR.1)
  have hs1 : SliceIs cfg.E (len m) (ptr m) m' (G1 m) := by rw [hG1]; exact hst.2
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hs1 (e1 := 2) (e0 := 1) (by omega) (by omega) (by decide) r10 r11
      (by unfold RetAligned; rw [r1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq := call_post hpre hst.1 hs1 (by omega) (by omega) r10 r11 hpost
  · rw [hq.2.2.2.1, r1]; decide
  · refine retF_iff.mpr ⟨hpre, by rw [hq.2.2.2.1, r1]; decide, hlen, hq.1, hq.2.1, hq.2.2.1, ?_⟩
    simp only [RegsAre]
    exact ⟨(hq.2.2.2.2 9 (by decide)).trans r9, (hq.2.2.2.2 18 (by decide)).trans r18,
      (hq.2.2.2.2 19 (by decide)).trans r19, trivial⟩
  · simp [ltC, BaLessThan.bound]

theorem B10553.leaf_80_1 : LeafGoal B10553.plan B10553.plan.cuts[1]! (B10553.plan.leaves addr% B10553 + 0x80)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hlen, hcom, hs, h10, hR⟩ := retF_iff.mp hA
  simp only [RegsAre] at hR
  have hlt : lt (G0 cfg m) 0 = true :=
    res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, Rotate.envO, entryEnv] using hc)
  refine ⟨by simp, by simp, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hk := Rotate.keeps_of hm' (Rotate.entryEnv_vars_lt _ _) (l := [2, 8, 9, 18]) (by decide)
  have hst := plain_step hpre hcom hs hso (hk 2 (by decide)) (hk 8 (by decide))
  have h10' : m'.reg (Fin.ofNat 32 10) = ptr m + w (cfg.E * 0 + 0 + 0) := by
    rw [Rotate.reg_at hm' 10]; simp [SState.reg, Sym.eval, Rotate.envO, entryEnv]; exact hR.1
  exit_intro
  all_goals dsimp only
  · exact he
  · refine swapF_iff.mpr ⟨hpre, he, hlen, hst.1, hlt, 0, by decide, ?_, h10', ?_⟩
    · rw [Rotate.revAt_zero]; exact hst.2
    · simp only [RegsAre]
      exact ⟨(hk 9 (by decide)).trans hR.1, (hk 18 (by decide)).trans hR.2.1, trivial⟩
  · rw [show bW 10 0 2095 m m' = 6 * (cfg.E - 0) + 2095 by
      unfold bW; rw [kOf_eq (a := 0) (k := 0) (by simpa using h10') (by decide)]]
    decide

/-! ## Three elements: `swap(0, 1)` -/

theorem B10553.leaf_8c_0 : LeafGoal B10553.plan B10553.plan.cuts[2]! (B10553.plan.leaves addr% B10553 + 0x8c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hlen, hcom, hlt, k, hk, hs, hlo, hR⟩ := swapF_iff.mp hA
  simp only [RegsAre] at hR
  simp [SBool.eval, Sym.eval, envW, entryEnv, Env.base] at hc
  have hb : mh.reg (Fin.ofNat 32 10) - w 0 = ptr m + w (cfg.E * 0 + k) := by
    rw [hlo]; exact sub_off _ _ _ _
  have hne := step_ne (d := 1) (t := 104) hlo (by rw [← hR.2.1]; exact hc)
  have hkE : k + 1 < cfg.E := by simp only [cfgE] at *; omega
  have hkO : kOf 10 0 m mh = k := kOf_eq (by rw [hlo]; simp) (by simp only [cfgE] at *; omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · show 6 - 0 ≤ bW 10 0 2095 m mh
    unfold bW; rw [hkO]; simp only [cfgE] at *; omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hkp := Rotate.keeps_of hm' (Rotate.entryEnv_vars_lt _ _) (l := [2, 8, 9, 18]) (by decide)
  have hst := swap_step hpre hcom (i := 0) (by omega) hk hs hb hm' rfl rfl hso (hkp 2 (by decide))
    (hkp 8 (by decide))
  have h10' : m'.reg (Fin.ofNat 32 10) = ptr m + w (cfg.E * 0 + 0 + (k + 1)) := by
    have : m'.reg (Fin.ofNat 32 10) = (mh.reg (Fin.ofNat 32 10) - w 0) + BitVec.ofInt 64 1 :=
      Rotate.reg_at hm' 10
    rw [this, hb, show BitVec.ofInt 64 1 = w 1 from rfl, add_w_add,
      show cfg.E * 0 + k + 1 = cfg.E * 0 + 0 + (k + 1) by omega]
  have hkO' : kOf 10 0 m m' = k + 1 := kOf_eq (by rw [h10']; simp) (by simp only [cfgE] at *; omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact swapF_iff.mpr ⟨hpre, he, hlen, hst.1, hlt, k + 1, hkE, hst.2, h10', by
      simp only [RegsAre]
      exact ⟨(hkp 9 (by decide)).trans hR.1, (hkp 18 (by decide)).trans hR.2.1, trivial⟩⟩
  · show bW 10 0 2095 m m' ≤ bW 10 0 2095 m mh - (6 - 0)
    unfold bW; rw [hkO, hkO']; simp only [cfgE] at *; omega

theorem B10553.leaf_8c_1 : LeafGoal B10553.plan B10553.plan.cuts[2]! (B10553.plan.leaves addr% B10553 + 0x8c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hlen, hcom, hlt, k, hk, hs, hlo, hR⟩ := swapF_iff.mp hA
  simp only [RegsAre] at hR
  simp [SBool.eval, Sym.eval, envW, entryEnv, Env.base] at hc
  have hb : mh.reg (Fin.ofNat 32 10) - w 0 = ptr m + w (cfg.E * 0 + k) := by
    rw [hlo]; exact sub_off _ _ _ _
  have heq := step_eq (d := 1) (t := 104) hlo (by rw [← hR.2.1]; exact hc)
    (by simp only [cfgE] at *; omega) (by decide)
  have hkE : k + 1 = cfg.E := by simp only [cfgE] at *; omega
  have hkO : kOf 10 0 m mh = k := kOf_eq (by rw [hlo]; simp) (by simp only [cfgE] at *; omega)
  have hG1 : G1 m = rev 0 2 (G0 cfg m) := by unfold G1; rw [if_pos hlt]
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · show 11 - 0 ≤ bW 10 0 2095 m mh
    unfold bW; rw [hkO]; simp only [cfgE] at *; omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hkp := Rotate.keeps_of hm' (Rotate.entryEnv_vars_lt _ _) (l := [2, 8, 9, 18]) (by decide)
  have hst := swap_step hpre hcom (i := 0) (by omega) hk hs hb hm' rfl rfl hso (hkp 2 (by decide))
    (hkp 8 (by decide))
  rw [hkE] at hst
  have hs1 : SliceIs cfg.E (len m) (ptr m) m' (G1 m) := by
    rw [hG1]; exact hst.2.congr fun e he o ho => revAt_last _ e (by omega) o ho
  have r1 : m'.reg 1 = w addr% B10553 + 0xb8 := (Rotate.reg_at hm' 1).trans rfl
  have r9 : m'.reg (Fin.ofNat 32 9) = ptr m := (hkp 9 (by decide)).trans hR.1
  have r18 : m'.reg (Fin.ofNat 32 18) = ptr m + w 104 := (hkp 18 (by decide)).trans hR.2.1
  have r10 : m'.reg 10 = ptr m + w (cfg.E * 2) := (Rotate.reg_at hm' 10).trans (by
    simp [SState.reg, Sym.eval, BinOp.eval, envW, entryEnv, cfgE]; exact hR.1)
  have r11 : m'.reg 11 = ptr m + w (cfg.E * 1) := (Rotate.reg_at hm' 11).trans (by
    simp [SState.reg, Sym.eval, envW, entryEnv, cfgE]; exact hR.2.1)
  have r19 : m'.reg (Fin.ofNat 32 19) = ptr m + w 208 := (Rotate.reg_at hm' 19).trans (by
    simp [SState.reg, Sym.eval, BinOp.eval, envW, entryEnv]; exact hR.1)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hs1 (e1 := 2) (e0 := 1) (by omega) (by omega) (by decide) r10 r11
      (by unfold RetAligned; rw [r1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq := call_post hpre hst.1 hs1 (by omega) (by omega) r10 r11 hpost
  · rw [hq.2.2.2.1, r1]; decide
  · refine retF_iff.mpr ⟨hpre, by rw [hq.2.2.2.1, r1]; decide, hlen, hq.1, hq.2.1, hq.2.2.1, ?_⟩
    simp only [RegsAre]
    exact ⟨(hq.2.2.2.2 9 (by decide)).trans r9, (hq.2.2.2.2 18 (by decide)).trans r18,
      (hq.2.2.2.2 19 (by decide)).trans r19, trivial⟩
  · show ltC.bound + 1690 ≤ bW 10 0 2095 m mh - (11 - 0)
    unfold bW; rw [hkO]; simp only [cfgE, ltC, BaLessThan.bound] at *; omega

/-! ## Three elements: after the second comparison -/

theorem B10553.leaf_b8_0 : LeafGoal B10553.plan B10553.plan.cuts[3]! (B10553.plan.leaves addr% B10553 + 0xb8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hlen, hcom, hs, h10, hR⟩ := retF_iff.mp hA
  simp only [RegsAre] at hR
  have hlt : lt (G1 m) 1 = true :=
    res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, Rotate.envO, entryEnv] using hc)
  refine ⟨by simp, by simp, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hk := Rotate.keeps_of hm' (Rotate.entryEnv_vars_lt _ _) (l := [2, 8, 9, 18, 19]) (by decide)
  have hst := plain_step hpre hcom hs hso (hk 2 (by decide)) (hk 8 (by decide))
  have r19 : m'.reg (Fin.ofNat 32 19) = ptr m + w (cfg.E * 1 + 104 + 0) :=
    (hk 19 (by decide)).trans hR.2.2.1
  have r10 : m'.reg (Fin.ofNat 32 10) = ptr m + w 312 := (Rotate.reg_at hm' 10).trans (by
    simp [SState.reg, Sym.eval, BinOp.eval, Rotate.envO, entryEnv]; exact hR.1)
  have hkO' : kOf 19 208 m m' = 0 := kOf_eq (by rw [r19]; rfl) (by decide)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine swapF_iff.mpr ⟨hpre, he, hlen, hst.1, hlt, 0, by decide, ?_, r19, ?_⟩
    · rw [Rotate.revAt_zero]; exact hst.2
    · simp only [RegsAre]
      exact ⟨(hk 9 (by decide)).trans hR.1, (hk 18 (by decide)).trans hR.2.1, r10, trivial⟩
  · show bW 19 208 1054 m m' ≤ 1690 - (3 - 0)
    unfold bW; rw [hkO']; decide

theorem B10553.leaf_b8_1 : LeafGoal B10553.plan B10553.plan.cuts[3]! (B10553.plan.leaves addr% B10553 + 0xb8)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hlen, hcom, hs, h10, hR⟩ := retF_iff.mp hA
  have hlt : lt (G1 m) 1 = false :=
    res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, Rotate.envO, entryEnv] using hc)
  refine ⟨by simp, by simp, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hk := Rotate.keeps_of hm' (Rotate.entryEnv_vars_lt _ _) (l := [2, 8]) (by decide)
  have hst := plain_step hpre hcom hs hso (hk 2 (by decide)) (hk 8 (by decide))
  exit_intro
  all_goals dsimp only
  · exact he
  · exact epiF_iff.mpr ⟨hpre, he, hst.1, G1 m, hst.2, by rw [hlen]; exact sp3_a hlt⟩
  · decide

/-! ## Three elements: `swap(1, 2)` -/

theorem B10553.leaf_c8_0 : LeafGoal B10553.plan B10553.plan.cuts[4]! (B10553.plan.leaves addr% B10553 + 0xc8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hlen, hcom, hlt, k, hk, hs, hlo, hR⟩ := swapF_iff.mp hA
  simp only [RegsAre] at hR
  simp [SBool.eval, Sym.eval, envW, entryEnv, Env.base] at hc
  have hb : mh.reg (Fin.ofNat 32 19) - w 104 = ptr m + w (cfg.E * 1 + k) := by
    rw [hlo]; exact sub_off _ _ _ _
  have hne := step_ne (d := 105) (t := 312) hb (by rw [← hR.2.2.1]; exact hc)
  have hkE : k + 1 < cfg.E := by simp only [cfgE] at *; omega
  have hkO : kOf 19 208 m mh = k :=
    kOf_eq (by rw [hlo]; simp only [cfgE]) (by simp only [cfgE] at *; omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · show 6 - 0 ≤ bW 19 208 1054 m mh
    unfold bW; rw [hkO]; simp only [cfgE] at *; omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hkp := Rotate.keeps_of hm' (Rotate.entryEnv_vars_lt _ _) (l := [2, 8, 9, 10, 18]) (by decide)
  have hst := swap_step hpre hcom (i := 1) (by omega) hk hs hb hm' rfl rfl hso (hkp 2 (by decide))
    (hkp 8 (by decide))
  have h19' : m'.reg (Fin.ofNat 32 19) = ptr m + w (cfg.E * 1 + 104 + (k + 1)) := by
    have : m'.reg (Fin.ofNat 32 19) = (mh.reg (Fin.ofNat 32 19) - w 104) + BitVec.ofInt 64 105 :=
      Rotate.reg_at hm' 19
    rw [this, hb, show BitVec.ofInt 64 105 = w 105 from rfl, add_w_add,
      show cfg.E * 1 + k + 105 = cfg.E * 1 + 104 + (k + 1) by simp only [cfgE]; omega]
  have hkO' : kOf 19 208 m m' = k + 1 :=
    kOf_eq (by rw [h19']; simp only [cfgE]) (by simp only [cfgE] at *; omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact swapF_iff.mpr ⟨hpre, he, hlen, hst.1, hlt, k + 1, hkE, hst.2, h19', by
      simp only [RegsAre]
      exact ⟨(hkp 9 (by decide)).trans hR.1, (hkp 18 (by decide)).trans hR.2.1,
        (hkp 10 (by decide)).trans hR.2.2.1, trivial⟩⟩
  · show bW 19 208 1054 m m' ≤ bW 19 208 1054 m mh - (6 - 0)
    unfold bW; rw [hkO, hkO']; simp only [cfgE] at *; omega

theorem B10553.leaf_c8_1 : LeafGoal B10553.plan B10553.plan.cuts[4]! (B10553.plan.leaves addr% B10553 + 0xc8)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hlen, hcom, hlt, k, hk, hs, hlo, hR⟩ := swapF_iff.mp hA
  simp only [RegsAre] at hR
  simp [SBool.eval, Sym.eval, envW, entryEnv, Env.base] at hc
  have hb : mh.reg (Fin.ofNat 32 19) - w 104 = ptr m + w (cfg.E * 1 + k) := by
    rw [hlo]; exact sub_off _ _ _ _
  have heq := step_eq (d := 105) (t := 312) hb (by rw [← hR.2.2.1]; exact hc)
    (by simp only [cfgE] at *; omega) (by decide)
  have hkE : k + 1 = cfg.E := by simp only [cfgE] at *; omega
  have hkO : kOf 19 208 m mh = k :=
    kOf_eq (by rw [hlo]; simp only [cfgE]) (by simp only [cfgE] at *; omega)
  have hG2 : G2 m = rev 1 2 (G1 m) := by unfold G2; rw [if_pos hlt]
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · show 10 - 0 ≤ bW 19 208 1054 m mh
    unfold bW; rw [hkO]; simp only [cfgE] at *; omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hkp := Rotate.keeps_of hm' (Rotate.entryEnv_vars_lt _ _) (l := [2, 8, 9, 18]) (by decide)
  have hst := swap_step hpre hcom (i := 1) (by omega) hk hs hb hm' rfl rfl hso (hkp 2 (by decide))
    (hkp 8 (by decide))
  rw [hkE] at hst
  have hs2 : SliceIs cfg.E (len m) (ptr m) m' (G2 m) := by
    rw [hG2]; exact hst.2.congr fun e he o ho => revAt_last _ e (by omega) o ho
  have r1 : m'.reg 1 = w addr% B10553 + 0xf0 := (Rotate.reg_at hm' 1).trans rfl
  have r9 : m'.reg (Fin.ofNat 32 9) = ptr m := (hkp 9 (by decide)).trans hR.1
  have r18 : m'.reg (Fin.ofNat 32 18) = ptr m + w 104 := (hkp 18 (by decide)).trans hR.2.1
  have r10 : m'.reg 10 = ptr m + w (cfg.E * 1) := (Rotate.reg_at hm' 10).trans (by
    simp [SState.reg, Sym.eval, envW, entryEnv, cfgE]; exact hR.2.1)
  have r11 : m'.reg 11 = ptr m + w (cfg.E * 0) := (Rotate.reg_at hm' 11).trans (by
    simp [SState.reg, Sym.eval, envW, entryEnv, cfgE]; exact hR.1)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hs2 (e1 := 1) (e0 := 0) (by omega) (by omega) (by decide) r10 r11
      (by unfold RetAligned; rw [r1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq := call_post hpre hst.1 hs2 (by omega) (by omega) r10 r11 hpost
  · rw [hq.2.2.2.1, r1]; decide
  · refine retF_iff.mpr ⟨hpre, by rw [hq.2.2.2.1, r1]; decide, hlen, hq.1, hq.2.1, hq.2.2.1, ?_⟩
    simp only [RegsAre]
    exact ⟨(hq.2.2.2.2 9 (by decide)).trans r9, (hq.2.2.2.2 18 (by decide)).trans r18, trivial⟩
  · show ltC.bound + 650 ≤ bW 19 208 1054 m mh - (10 - 0)
    unfold bW; rw [hkO]; simp only [cfgE, ltC, BaLessThan.bound] at *; omega

/-! ## Three elements: after the third comparison, and the last `swap(0, 1)` -/

theorem B10553.leaf_f0_0 : LeafGoal B10553.plan B10553.plan.cuts[5]! (B10553.plan.leaves addr% B10553 + 0xf0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hlen, hcom, hs, h10, hR⟩ := retF_iff.mp hA
  simp only [RegsAre] at hR
  have hlt : lt (G2 m) 0 = true :=
    res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, Rotate.envO, entryEnv] using hc)
  refine ⟨by simp, by simp, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hk := Rotate.keeps_of hm' (Rotate.entryEnv_vars_lt _ _) (l := [2, 8, 9, 18]) (by decide)
  have hst := plain_step hpre hcom hs hso (hk 2 (by decide)) (hk 8 (by decide))
  have r9 : m'.reg (Fin.ofNat 32 9) = ptr m + w (cfg.E * 0 + 0 + 0) :=
    (hk 9 (by decide)).trans (by rw [hR.1]; simp)
  have hkO' : kOf 9 0 m m' = 0 := kOf_eq (by rw [r9]; simp) (by decide)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine swapF_iff.mpr ⟨hpre, he, hlen, hst.1, hlt, 0, by decide, ?_, r9, ?_⟩
    · rw [Rotate.revAt_zero]; exact hst.2
    · simp only [RegsAre]; exact ⟨(hk 18 (by decide)).trans hR.2.1, trivial⟩
  · show bW 9 0 21 m m' ≤ 650 - (2 - 0)
    unfold bW; rw [hkO']; decide

theorem B10553.leaf_f0_1 : LeafGoal B10553.plan B10553.plan.cuts[5]! (B10553.plan.leaves addr% B10553 + 0xf0)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hlen, hcom, hs, h10, hR⟩ := retF_iff.mp hA
  have hlt : lt (G2 m) 0 = false :=
    res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, Rotate.envO, entryEnv] using hc)
  refine ⟨by simp, by simp, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hk := Rotate.keeps_of hm' (Rotate.entryEnv_vars_lt _ _) (l := [2, 8]) (by decide)
  have hst := plain_step hpre hcom hs hso (hk 2 (by decide)) (hk 8 (by decide))
  exit_intro
  all_goals dsimp only
  · exact he
  · exact epiF_iff.mpr ⟨hpre, he, hst.1, G2 m, hst.2, by rw [hlen]; exact sp3_keep2 hlt⟩
  · decide

theorem B10553.leaf_fc_0 : LeafGoal B10553.plan B10553.plan.cuts[6]! (B10553.plan.leaves addr% B10553 + 0xfc)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hlen, hcom, hlt, k, hk, hs, hlo, hR⟩ := swapF_iff.mp hA
  simp only [RegsAre] at hR
  simp [SBool.eval, Sym.eval, envW, entryEnv, Env.base] at hc
  have hb : mh.reg (Fin.ofNat 32 9) - w 0 = ptr m + w (cfg.E * 0 + k) := by
    rw [hlo]; exact sub_off _ _ _ _
  have hne := step_ne (d := 1) (t := 104) hlo (by rw [← hR.1]; exact hc)
  have hkE : k + 1 < cfg.E := by simp only [cfgE] at *; omega
  have hkO : kOf 9 0 m mh = k := kOf_eq (by rw [hlo]; simp) (by simp only [cfgE] at *; omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · show 6 - 0 ≤ bW 9 0 21 m mh
    unfold bW; rw [hkO]; simp only [cfgE] at *; omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hkp := Rotate.keeps_of hm' (Rotate.entryEnv_vars_lt _ _) (l := [2, 8, 18]) (by decide)
  have hst := swap_step hpre hcom (i := 0) (by omega) hk hs hb hm' rfl rfl hso (hkp 2 (by decide))
    (hkp 8 (by decide))
  have h9' : m'.reg (Fin.ofNat 32 9) = ptr m + w (cfg.E * 0 + 0 + (k + 1)) := by
    have : m'.reg (Fin.ofNat 32 9) = (mh.reg (Fin.ofNat 32 9) - w 0) + BitVec.ofInt 64 1 :=
      Rotate.reg_at hm' 9
    rw [this, hb, show BitVec.ofInt 64 1 = w 1 from rfl, add_w_add,
      show cfg.E * 0 + k + 1 = cfg.E * 0 + 0 + (k + 1) by omega]
  have hkO' : kOf 9 0 m m' = k + 1 := kOf_eq (by rw [h9']; simp) (by simp only [cfgE] at *; omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact swapF_iff.mpr ⟨hpre, he, hlen, hst.1, hlt, k + 1, hkE, hst.2, h9', by
      simp only [RegsAre]; exact ⟨(hkp 18 (by decide)).trans hR.1, trivial⟩⟩
  · show bW 9 0 21 m m' ≤ bW 9 0 21 m mh - (6 - 0)
    unfold bW; rw [hkO, hkO']; simp only [cfgE] at *; omega

theorem B10553.leaf_fc_1 : LeafGoal B10553.plan B10553.plan.cuts[6]! (B10553.plan.leaves addr% B10553 + 0xfc)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hlen, hcom, hlt, k, hk, hs, hlo, hR⟩ := swapF_iff.mp hA
  simp only [RegsAre] at hR
  simp [SBool.eval, Sym.eval, envW, entryEnv, Env.base] at hc
  have hb : mh.reg (Fin.ofNat 32 9) - w 0 = ptr m + w (cfg.E * 0 + k) := by
    rw [hlo]; exact sub_off _ _ _ _
  have heq := step_eq (d := 1) (t := 104) hlo (by rw [← hR.1]; exact hc)
    (by simp only [cfgE] at *; omega) (by decide)
  have hkE : k + 1 = cfg.E := by simp only [cfgE] at *; omega
  have hkO : kOf 9 0 m mh = k := kOf_eq (by rw [hlo]; simp) (by simp only [cfgE] at *; omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · show 7 - 0 ≤ bW 9 0 21 m mh
    unfold bW; rw [hkO]; simp only [cfgE] at *; omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hkp := Rotate.keeps_of hm' (Rotate.entryEnv_vars_lt _ _) (l := [2, 8]) (by decide)
  have hst := swap_step hpre hcom (i := 0) (by omega) hk hs hb hm' rfl rfl hso (hkp 2 (by decide))
    (hkp 8 (by decide))
  rw [hkE] at hst
  have hs3 : SliceIs cfg.E (len m) (ptr m) m' (rev 0 2 (G2 m)) :=
    hst.2.congr fun e he o ho => revAt_last _ e (by omega) o ho
  exit_intro
  all_goals dsimp only
  · exact he
  · exact epiF_iff.mpr ⟨hpre, he, hst.1, rev 0 2 (G2 m), hs3, by rw [hlen]; exact sp3_swap2 hlt⟩
  · show 20 ≤ bW 9 0 21 m mh - (7 - 0)
    unfold bW; rw [hkO]; simp only [cfgE] at *; omega

/-! ## Two elements -/

theorem B10553.leaf_5d30_0 : LeafGoal B10553.plan B10553.plan.cuts[7]! (B10553.plan.leaves addr% B10553 + 0x5d30)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hlen, hcom, hs, h10, hR⟩ := retF_iff.mp hA
  have hlt : lt (G0 cfg m) 0 = false :=
    res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, Rotate.envO, entryEnv] using hc)
  refine ⟨by simp, by simp, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hk := Rotate.keeps_of hm' (Rotate.entryEnv_vars_lt _ _) (l := [2, 8]) (by decide)
  have hst := plain_step hpre hcom hs hso (hk 2 (by decide)) (hk 8 (by decide))
  exit_intro
  all_goals dsimp only
  · exact he
  · exact epiF_iff.mpr ⟨hpre, he, hst.1, G0 cfg m, hst.2, by rw [hlen]; exact sp2_keep hlt⟩
  · decide

theorem B10553.leaf_5d30_1 : LeafGoal B10553.plan B10553.plan.cuts[7]! (B10553.plan.leaves addr% B10553 + 0x5d30)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hlen, hcom, hs, h10, hR⟩ := retF_iff.mp hA
  simp only [RegsAre] at hR
  have hlt : lt (G0 cfg m) 0 = true :=
    res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, Rotate.envO, entryEnv] using hc)
  refine ⟨by simp, by simp, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hk := Rotate.keeps_of hm' (Rotate.entryEnv_vars_lt _ _) (l := [2, 8, 9, 18]) (by decide)
  have hst := plain_step hpre hcom hs hso (hk 2 (by decide)) (hk 8 (by decide))
  have r9 : m'.reg (Fin.ofNat 32 9) = ptr m + w (cfg.E * 0 + 0 + 0) :=
    (hk 9 (by decide)).trans (by rw [hR.1]; simp)
  have hkO' : kOf 9 0 m m' = 0 := kOf_eq (by rw [r9]; simp) (by decide)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine swapF_iff.mpr ⟨hpre, he, hlen, hst.1, hlt, 0, by decide, ?_, r9, ?_⟩
    · rw [Rotate.revAt_zero]; exact hst.2
    · simp only [RegsAre]; exact ⟨(hk 18 (by decide)).trans hR.2.1, trivial⟩
  · show bW 9 0 20 m m' ≤ 650 - (2 - 0)
    unfold bW; rw [hkO']; decide

theorem B10553.leaf_5d38_0 : LeafGoal B10553.plan B10553.plan.cuts[8]! (B10553.plan.leaves addr% B10553 + 0x5d38)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hlen, hcom, hlt, k, hk, hs, hlo, hR⟩ := swapF_iff.mp hA
  simp only [RegsAre] at hR
  simp [SBool.eval, Sym.eval, envW, entryEnv, Env.base] at hc
  have hb : mh.reg (Fin.ofNat 32 9) - w 0 = ptr m + w (cfg.E * 0 + k) := by
    rw [hlo]; exact sub_off _ _ _ _
  have hne := step_ne (d := 1) (t := 104) hlo (by rw [← hR.1]; exact hc)
  have hkE : k + 1 < cfg.E := by simp only [cfgE] at *; omega
  have hkO : kOf 9 0 m mh = k := kOf_eq (by rw [hlo]; simp) (by simp only [cfgE] at *; omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · show 6 - 0 ≤ bW 9 0 20 m mh
    unfold bW; rw [hkO]; simp only [cfgE] at *; omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hkp := Rotate.keeps_of hm' (Rotate.entryEnv_vars_lt _ _) (l := [2, 8, 18]) (by decide)
  have hst := swap_step hpre hcom (i := 0) (by omega) hk hs hb hm' rfl rfl hso (hkp 2 (by decide))
    (hkp 8 (by decide))
  have h9' : m'.reg (Fin.ofNat 32 9) = ptr m + w (cfg.E * 0 + 0 + (k + 1)) := by
    have : m'.reg (Fin.ofNat 32 9) = (mh.reg (Fin.ofNat 32 9) - w 0) + BitVec.ofInt 64 1 :=
      Rotate.reg_at hm' 9
    rw [this, hb, show BitVec.ofInt 64 1 = w 1 from rfl, add_w_add,
      show cfg.E * 0 + k + 1 = cfg.E * 0 + 0 + (k + 1) by omega]
  have hkO' : kOf 9 0 m m' = k + 1 := kOf_eq (by rw [h9']; simp) (by simp only [cfgE] at *; omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact swapF_iff.mpr ⟨hpre, he, hlen, hst.1, hlt, k + 1, hkE, hst.2, h9', by
      simp only [RegsAre]; exact ⟨(hkp 18 (by decide)).trans hR.1, trivial⟩⟩
  · show bW 9 0 20 m m' ≤ bW 9 0 20 m mh - (6 - 0)
    unfold bW; rw [hkO, hkO']; simp only [cfgE] at *; omega

theorem B10553.leaf_5d38_1 : LeafGoal B10553.plan B10553.plan.cuts[8]! (B10553.plan.leaves addr% B10553 + 0x5d38)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hlen, hcom, hlt, k, hk, hs, hlo, hR⟩ := swapF_iff.mp hA
  simp only [RegsAre] at hR
  simp [SBool.eval, Sym.eval, envW, entryEnv, Env.base] at hc
  have hb : mh.reg (Fin.ofNat 32 9) - w 0 = ptr m + w (cfg.E * 0 + k) := by
    rw [hlo]; exact sub_off _ _ _ _
  have heq := step_eq (d := 1) (t := 104) hlo (by rw [← hR.1]; exact hc)
    (by simp only [cfgE] at *; omega) (by decide)
  have hkE : k + 1 = cfg.E := by simp only [cfgE] at *; omega
  have hkO : kOf 9 0 m mh = k := kOf_eq (by rw [hlo]; simp) (by simp only [cfgE] at *; omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · show 6 - 0 ≤ bW 9 0 20 m mh
    unfold bW; rw [hkO]; simp only [cfgE] at *; omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hkp := Rotate.keeps_of hm' (Rotate.entryEnv_vars_lt _ _) (l := [2, 8]) (by decide)
  have hst := swap_step hpre hcom (i := 0) (by omega) hk hs hb hm' rfl rfl hso (hkp 2 (by decide))
    (hkp 8 (by decide))
  rw [hkE] at hst
  have hs3 : SliceIs cfg.E (len m) (ptr m) m' (rev 0 2 (G0 cfg m)) :=
    hst.2.congr fun e he o ho => revAt_last _ e (by omega) o ho
  exit_intro
  all_goals dsimp only
  · exact he
  · exact epiF_iff.mpr ⟨hpre, he, hst.1, rev 0 2 (G0 cfg m), hs3, by rw [hlen]; exact sp2_swap hlt⟩
  · show 20 ≤ bW 9 0 20 m mh - (6 - 0)
    unfold bW; rw [hkO]; simp only [cfgE] at *; omega

/-! ## The epilogue -/

theorem B10553.leaf_5d50_0 : LeafGoal B10553.plan B10553.plan.cuts[9]! (B10553.plan.leaves addr% B10553 + 0x5d50)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hcom, G, hs, hsp⟩ := epiF_iff.mp hA
  refine ⟨?_, by simp, fun m' hm' he hso => ?_⟩
  · intro o ho; simp at ho; subst ho
    simp [Oblig.holds, Sym.eval, BinOp.eval, envE, Env.setVars, entryEnv]
    exact hpre.2.2.1
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  exact epi_post hpre hcom hs hsp hm' hso he (by decide)

zesu_auto B10553

end ZesuExec.Fn.SortBlock.C10553
