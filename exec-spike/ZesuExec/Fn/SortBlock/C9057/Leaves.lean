import ZesuExec.Fn.SortBlock.C9057.Plan
import ZesuExec.Fn.SortBlock.C9057.Lemmas
import ZesuExec.Vc.Tactics

/-!
# `sort.block.block__anon_9057`: the short input's cut lemmas and leaves

The assertions are forms (`C9057/Forms.lean`); the proofs go through the `_iff` lemmas to the
propositions and use the shared step lemmas of `Fn/SortBlock/Cuts.lean` (`entry_step`,
`plain_step`, `epi_post`, the cut facts) and this copy's lemmas (`C9057/Lemmas.lean`: the
comparator `call_pre`/`call_post`, `mem.swap` `swap_pre_body`/`swap_post`, the epilogue state
`stepE_mem`, the tail call `tail_post`, the model `sp_*`). The entry's leaf 0 (`len ≥ 4`, to the
network loop head `B9057+0x24c`) belongs to the network loop's proof.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy)
open ZesuExec.Fn.Rotate (SliceIs rev)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 4000

/-! ## Cut points -/

theorem B9057.cut_0 : CutOK B9057.plan B9057.plan.cuts[0]! := by
  cut_intro
  rintro g m hA
  have h : fE.A g m := hA
  rw [fE_iff] at h
  obtain ⟨rfl, hpc, hpre⟩ := h
  exact ⟨(cut0_facts hpre).1, (cut0_facts hpre).2, hpre.1, hpc⟩

theorem B9057.cut_80 : CutOK B9057.plan B9057.plan.cuts[1]! := by
  cut_intro
  intro m mh h
  obtain ⟨-, hpc, -, hcom, -, -, -⟩ := retF_iff.1 h
  exact ⟨Rotate.cutO_facts.1, Rotate.cutO_facts.2, hcom.1, hpc⟩

theorem B9057.cut_98 : CutOK B9057.plan B9057.plan.cuts[2]! := by
  cut_intro
  intro m mh h
  obtain ⟨-, hpc, -, hcom, -, -⟩ := itF_iff.1 h
  exact ⟨Rotate.cutO_facts.1, Rotate.cutO_facts.2, hcom.1, hpc⟩

theorem B9057.cut_ac : CutOK B9057.plan B9057.plan.cuts[3]! := by
  cut_intro
  intro m mh h
  obtain ⟨-, hpc, -, hcom, -, -, -⟩ := retF_iff.1 h
  exact ⟨Rotate.cutO_facts.1, Rotate.cutO_facts.2, hcom.1, hpc⟩

theorem B9057.cut_c8 : CutOK B9057.plan B9057.plan.cuts[4]! := by
  cut_intro
  intro m mh h
  obtain ⟨-, hpc, -, hcom, -, -⟩ := itF_iff.1 h
  exact ⟨Rotate.cutO_facts.1, Rotate.cutO_facts.2, hcom.1, hpc⟩

theorem B9057.cut_d8 : CutOK B9057.plan B9057.plan.cuts[5]! := by
  cut_intro
  intro m mh h
  obtain ⟨hpre, hpc, -, hcom, -, -, -⟩ := retF_iff.1 h
  exact ⟨(cutE_facts hpre hcom).1, (cutE_facts hpre hcom).2, hcom.1, hpc⟩

theorem B9057.cut_8870 : CutOK B9057.plan B9057.plan.cuts[6]! := by
  cut_intro
  intro m mh h
  obtain ⟨hpre, hpc, -, hcom, -, -, -⟩ := retF_iff.1 h
  exact ⟨(cutE_facts hpre hcom).1, (cutE_facts hpre hcom).2, hcom.1, hpc⟩

theorem B9057.cut_88cc : CutOK B9057.plan B9057.plan.cuts[7]! := by
  cut_intro
  intro g mh h
  obtain ⟨hpre, hpc, hcom, -⟩ := epiF_iff.1 h
  exact ⟨(cutE_facts hpre hcom).1, (cutE_facts hpre hcom).2, hcom.1, hpc⟩

/-! ## Entry (`len = 3`, `len ≤ 1`, `len = 2`) -/

theorem B9057.leaf_0_1 : LeafGoal B9057.plan B9057.plan.cuts[0]! (B9057.plan.leaves addr% B9057)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨rfl, hpc, hpre⟩ := fE_iff.mp hA
  simp [SBool.eval, Sym.eval, env0, entryEnv] at hc
  have hlen : len mh = 3 := by unfold len; rw [hc.2.2]; rfl
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := entry_step hpre hm' hso rfl rfl rfl rfl
  have r1 : m'.reg 1 = w addr% B9057 + 0x80 := (Rotate.reg_at hm' 1).trans rfl
  have r10 : m'.reg 10 = ptr mh + w (cfg.E * 1) := (Rotate.reg_at hm' 10).trans (by
    simp [SState.reg, Sym.eval, env0, entryEnv, Env.base, cfgE])
  have r11 : m'.reg 11 = ptr mh + w (cfg.E * 0) := (Rotate.reg_at hm' 11).trans (by
    simp [SState.reg, Sym.eval, env0, entryEnv, Env.base, cfgE])
  have r9 : m'.reg (Fin.ofNat 32 9) = ptr mh := by
    rw [Rotate.reg_at hm' 9]; simp [SState.reg, Sym.eval, env0, entryEnv, Env.base]
  have r18 : m'.reg (Fin.ofNat 32 18) = ptr mh + w 24 := by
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
  · simp [ltC, AeLessThan.bound, bound]

theorem B9057.leaf_0_2 : LeafGoal B9057.plan B9057.plan.cuts[0]! (B9057.plan.leaves addr% B9057)[2]! := by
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

theorem B9057.leaf_0_3 : LeafGoal B9057.plan B9057.plan.cuts[0]! (B9057.plan.leaves addr% B9057)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨rfl, hpc, hpre⟩ := fE_iff.mp hA
  simp [SBool.eval, Sym.eval, env0, entryEnv] at hc
  have hlen : len mh = 2 := by unfold len; rw [hc.2]; rfl
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := entry_step hpre hm' hso rfl rfl rfl rfl
  have r1 : m'.reg 1 = w addr% B9057 + 0x8870 := (Rotate.reg_at hm' 1).trans rfl
  have r10 : m'.reg 10 = ptr mh + w (cfg.E * 1) := (Rotate.reg_at hm' 10).trans (by
    simp [SState.reg, Sym.eval, env0, entryEnv, Env.base, cfgE])
  have r11 : m'.reg 11 = ptr mh + w (cfg.E * 0) := (Rotate.reg_at hm' 11).trans (by
    simp [SState.reg, Sym.eval, env0, entryEnv, Env.base, cfgE])
  have r9 : m'.reg (Fin.ofNat 32 9) = ptr mh := by
    rw [Rotate.reg_at hm' 9]; simp [SState.reg, Sym.eval, env0, entryEnv, Env.base]
  have r18 : m'.reg (Fin.ofNat 32 18) = ptr mh + w 24 := by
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
  · simp [ltC, AeLessThan.bound, bound]

/-! ## Three elements: after the first comparison (`if lt(x1, x0) swap(0, 1)`) -/

theorem B9057.leaf_80_0 : LeafGoal B9057.plan B9057.plan.cuts[1]! (B9057.plan.leaves addr% B9057 + 0x80)[0]! := by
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
  exit_intro
  all_goals dsimp only
  · exact he
  · refine itF_iff.mpr ⟨hpre, he, hlen, hst.1, by rw [hG1]; exact hst.2, ?_⟩
    simp only [RegsAre]
    exact ⟨(hk 9 (by decide)).trans hR.1, (hk 18 (by decide)).trans hR.2.1, trivial⟩
  · decide

theorem B9057.leaf_80_1 : LeafGoal B9057.plan B9057.plan.cuts[1]! (B9057.plan.leaves addr% B9057 + 0x80)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hlen, hcom, hs, h10, hR⟩ := retF_iff.mp hA
  simp only [RegsAre] at hR
  have hlt : lt (G0 cfg m) 0 = true :=
    res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, Rotate.envO, entryEnv] using hc)
  have hG1 : G1 m = rev 0 2 (G0 cfg m) := by unfold G1; rw [if_pos hlt]
  refine ⟨by simp, by simp, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hk := Rotate.keeps_of hm' (Rotate.entryEnv_vars_lt _ _) (l := [2, 8, 9, 18]) (by decide)
  have hst := plain_step hpre hcom hs hso (hk 2 (by decide)) (hk 8 (by decide))
  have r1 : m'.reg 1 = w addr% B9057 + 0x98 := (Rotate.reg_at hm' 1).trans rfl
  have r9 : m'.reg (Fin.ofNat 32 9) = ptr m := (hk 9 (by decide)).trans hR.1
  have r18 : m'.reg (Fin.ofNat 32 18) = ptr m + w 24 := (hk 18 (by decide)).trans hR.2.1
  have r10 : m'.reg 10 = ptr m + w (cfg.E * 0) := (Rotate.reg_at hm' 10).trans (by
    simp [SState.reg, Sym.eval, Rotate.envO, entryEnv]; exact hR.1)
  have r11 : m'.reg 11 = ptr m + w (cfg.E * (0 + 1)) := (Rotate.reg_at hm' 11).trans (by
    simp [SState.reg, Sym.eval, Rotate.envO, entryEnv, cfgE]; exact hR.2.1)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact swap_pre_body hpre hst.1 hst.2 (by omega) r10 r11 (by unfold RetAligned; rw [r1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq := swap_post hpre hst.1 hst.2 (by omega) r10 r11 hpost
  · rw [hq.2.2.1, r1]; decide
  · refine itF_iff.mpr ⟨hpre, by rw [hq.2.2.1, r1]; decide, hlen, hq.1, by rw [hG1]; exact hq.2.1, ?_⟩
    simp only [RegsAre]
    exact ⟨(hq.2.2.2 9 (by decide)).trans r9, (hq.2.2.2 18 (by decide)).trans r18, trivial⟩
  · simp [swapC, MemSwap.C9080.bound]

/-! ## Three elements: the second comparison `lt(x2, x1)` -/

theorem B9057.leaf_98_0 : LeafGoal B9057.plan B9057.plan.cuts[2]! (B9057.plan.leaves addr% B9057 + 0x98)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hlen, hcom, hs, hR⟩ := itF_iff.mp hA
  simp only [RegsAre] at hR
  refine ⟨by simp, by simp, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hk := Rotate.keeps_of hm' (Rotate.entryEnv_vars_lt _ _) (l := [2, 8, 9, 18]) (by decide)
  have hst := plain_step hpre hcom hs hso (hk 2 (by decide)) (hk 8 (by decide))
  have r1 : m'.reg 1 = w addr% B9057 + 0xac := (Rotate.reg_at hm' 1).trans rfl
  have r9 : m'.reg (Fin.ofNat 32 9) = ptr m := (hk 9 (by decide)).trans hR.1
  have r18 : m'.reg (Fin.ofNat 32 18) = ptr m + w 24 := (hk 18 (by decide)).trans hR.2.1
  have r10 : m'.reg 10 = ptr m + w (cfg.E * 2) := (Rotate.reg_at hm' 10).trans (by
    simp [SState.reg, Sym.eval, BinOp.eval, Rotate.envO, entryEnv, cfgE]; exact hR.1)
  have r11 : m'.reg 11 = ptr m + w (cfg.E * 1) := (Rotate.reg_at hm' 11).trans (by
    simp [SState.reg, Sym.eval, Rotate.envO, entryEnv, cfgE]; exact hR.2.1)
  have r19 : m'.reg (Fin.ofNat 32 19) = ptr m + w 48 := (Rotate.reg_at hm' 19).trans (by
    simp [SState.reg, Sym.eval, BinOp.eval, Rotate.envO, entryEnv]; exact hR.1)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hst.2 (e1 := 2) (e0 := 1) (by omega) (by omega) (by decide) r10 r11
      (by unfold RetAligned; rw [r1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq := call_post hpre hst.1 hst.2 (by omega) (by omega) r10 r11 hpost
  · rw [hq.2.2.2.1, r1]; decide
  · refine retF_iff.mpr ⟨hpre, by rw [hq.2.2.2.1, r1]; decide, hlen, hq.1, hq.2.1, hq.2.2.1, ?_⟩
    simp only [RegsAre]
    exact ⟨(hq.2.2.2.2 9 (by decide)).trans r9, (hq.2.2.2.2 18 (by decide)).trans r18,
      (hq.2.2.2.2 19 (by decide)).trans r19, trivial⟩
  · simp [ltC, AeLessThan.bound]

/-! ## Three elements: after the second comparison (`if lt(x2, x1) swap(1, 2)`) -/

theorem B9057.leaf_ac_0 : LeafGoal B9057.plan B9057.plan.cuts[3]! (B9057.plan.leaves addr% B9057 + 0xac)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hlen, hcom, hs, h10, hR⟩ := retF_iff.mp hA
  simp only [RegsAre] at hR
  have hlt : lt (G1 m) 1 = true :=
    res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, Rotate.envO, entryEnv] using hc)
  have hG2 : G2 m = rev 1 2 (G1 m) := by unfold G2; rw [if_pos hlt]
  refine ⟨by simp, by simp, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hk := Rotate.keeps_of hm' (Rotate.entryEnv_vars_lt _ _) (l := [2, 8, 9, 18]) (by decide)
  have hst := plain_step hpre hcom hs hso (hk 2 (by decide)) (hk 8 (by decide))
  have r1 : m'.reg 1 = w addr% B9057 + 0xc8 := (Rotate.reg_at hm' 1).trans rfl
  have r9 : m'.reg (Fin.ofNat 32 9) = ptr m := (hk 9 (by decide)).trans hR.1
  have r18 : m'.reg (Fin.ofNat 32 18) = ptr m + w 24 := (hk 18 (by decide)).trans hR.2.1
  have r10 : m'.reg 10 = ptr m + w (cfg.E * 1) := (Rotate.reg_at hm' 10).trans (by
    simp [SState.reg, Sym.eval, Rotate.envO, entryEnv, cfgE]; exact hR.2.1)
  have r11 : m'.reg 11 = ptr m + w (cfg.E * (1 + 1)) := (Rotate.reg_at hm' 11).trans (by
    simp [SState.reg, Sym.eval, Rotate.envO, entryEnv, cfgE]; exact hR.2.2.1)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact swap_pre_body hpre hst.1 hst.2 (by omega) r10 r11 (by unfold RetAligned; rw [r1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq := swap_post hpre hst.1 hst.2 (by omega) r10 r11 hpost
  · rw [hq.2.2.1, r1]; decide
  · refine itF_iff.mpr ⟨hpre, by rw [hq.2.2.1, r1]; decide, hlen, hq.1, by rw [hG2]; exact hq.2.1, ?_⟩
    simp only [RegsAre]
    exact ⟨(hq.2.2.2 9 (by decide)).trans r9, (hq.2.2.2 18 (by decide)).trans r18, trivial⟩
  · simp [swapC, MemSwap.C9080.bound]

theorem B9057.leaf_ac_1 : LeafGoal B9057.plan B9057.plan.cuts[3]! (B9057.plan.leaves addr% B9057 + 0xac)[1]! := by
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

/-! ## Three elements: the third comparison `lt(x1, x0)` -/

theorem B9057.leaf_c8_0 : LeafGoal B9057.plan B9057.plan.cuts[4]! (B9057.plan.leaves addr% B9057 + 0xc8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hlen, hcom, hs, hR⟩ := itF_iff.mp hA
  simp only [RegsAre] at hR
  refine ⟨by simp, by simp, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hk := Rotate.keeps_of hm' (Rotate.entryEnv_vars_lt _ _) (l := [2, 8, 9, 18]) (by decide)
  have hst := plain_step hpre hcom hs hso (hk 2 (by decide)) (hk 8 (by decide))
  have r1 : m'.reg 1 = w addr% B9057 + 0xd8 := (Rotate.reg_at hm' 1).trans rfl
  have r9 : m'.reg (Fin.ofNat 32 9) = ptr m := (hk 9 (by decide)).trans hR.1
  have r18 : m'.reg (Fin.ofNat 32 18) = ptr m + w 24 := (hk 18 (by decide)).trans hR.2.1
  have r10 : m'.reg 10 = ptr m + w (cfg.E * 1) := (Rotate.reg_at hm' 10).trans (by
    simp [SState.reg, Sym.eval, Rotate.envO, entryEnv, cfgE]; exact hR.2.1)
  have r11 : m'.reg 11 = ptr m + w (cfg.E * 0) := (Rotate.reg_at hm' 11).trans (by
    simp [SState.reg, Sym.eval, Rotate.envO, entryEnv]; exact hR.1)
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
  · simp [ltC, AeLessThan.bound]

/-! ## After the last comparison (three elements: `B9057+0xd8`; two: `B9057+0x8870`): the epilogue,
or `swap(0, 1)` as a tail call after it -/

theorem B9057.leaf_d8_0 : LeafGoal B9057.plan B9057.plan.cuts[5]! (B9057.plan.leaves addr% B9057 + 0xd8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hlen, hcom, hs, h10, hR⟩ := retF_iff.mp hA
  have hlt : lt (G2 m) 0 = false :=
    res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envE, Env.setVars, entryEnv] using hc)
  refine ⟨by simp, by simp, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hk := Rotate.keeps_of hm' (envE_vars cfg m mh) (l := [8]) (by decide)
  have hmem := stepE_mem hpre hcom hm' hso rfl rfl
  have h2 : m'.reg 2 = mh.reg 2 := by
    refine (Rotate.reg_at hm' 2).trans ?_; rw [hcom.2.1]
    simp [SState.reg, Sym.eval, envE, Env.setVars, entryEnv, Env.base]
  have hcom' := common_keep hpre hcom hmem h2 (hk 8 (by decide))
  exit_intro
  all_goals dsimp only
  · exact he
  · exact epiF_iff.mpr ⟨hpre, he, hcom', G2 m, hs.keep fun _ _ _ _ => hmem _,
      by rw [hlen]; exact sp3_keep2 hlt⟩
  · decide

theorem B9057.leaf_d8_1 : LeafGoal B9057.plan B9057.plan.cuts[5]! (B9057.plan.leaves addr% B9057 + 0xd8)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hlen, hcom, hs, h10, hR⟩ := retF_iff.mp hA
  simp only [RegsAre] at hR
  have hlt : lt (G2 m) 0 = true :=
    res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envE, Env.setVars, entryEnv] using hc)
  refine ⟨by simp, by simp, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hmem := stepE_mem hpre hcom hm' hso rfl rfl
  have r1 : m'.reg 1 = m.reg 1 := by
    refine (Rotate.reg_at hm' 1).trans ?_; simp [SState.reg, Sym.eval, envE, Env.setVars, entryEnv]
  have r10 : m'.reg 10 = ptr m + w (cfg.E * 0) := (Rotate.reg_at hm' 10).trans (by
    simp [SState.reg, Sym.eval, envE, Env.setVars, entryEnv]; exact hR.1)
  have r11 : m'.reg 11 = ptr m + w (cfg.E * (0 + 1)) := (Rotate.reg_at hm' 11).trans (by
    simp [SState.reg, Sym.eval, envE, Env.setVars, entryEnv, cfgE]; exact hR.2.1)
  have ht := tail_post hpre hcom hs (by omega) hm' hmem (by decide) r1 r10 r11
    (by rw [hlen]; exact sp3_swap2 hlt)
  exit_intro
  all_goals try dsimp only
  · exact he
  · exact ht.1
  · simp [swapC, MemSwap.C9080.bound]
  · rename_i m'' hpost; exact ht.2 m'' hpost

theorem B9057.leaf_8870_0 : LeafGoal B9057.plan B9057.plan.cuts[6]! (B9057.plan.leaves addr% B9057 + 0x8870)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hlen, hcom, hs, h10, hR⟩ := retF_iff.mp hA
  have hlt : lt (G0 cfg m) 0 = false :=
    res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envE, Env.setVars, entryEnv] using hc)
  refine ⟨by simp, by simp, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hk := Rotate.keeps_of hm' (envE_vars cfg m mh) (l := [8]) (by decide)
  have hmem := stepE_mem hpre hcom hm' hso rfl rfl
  have h2 : m'.reg 2 = mh.reg 2 := by
    refine (Rotate.reg_at hm' 2).trans ?_; rw [hcom.2.1]
    simp [SState.reg, Sym.eval, envE, Env.setVars, entryEnv, Env.base]
  have hcom' := common_keep hpre hcom hmem h2 (hk 8 (by decide))
  exit_intro
  all_goals dsimp only
  · exact he
  · exact epiF_iff.mpr ⟨hpre, he, hcom', G0 cfg m, hs.keep fun _ _ _ _ => hmem _,
      by rw [hlen]; exact sp2_keep hlt⟩
  · decide

theorem B9057.leaf_8870_1 : LeafGoal B9057.plan B9057.plan.cuts[6]! (B9057.plan.leaves addr% B9057 + 0x8870)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨hpre, hpc, hlen, hcom, hs, h10, hR⟩ := retF_iff.mp hA
  simp only [RegsAre] at hR
  have hlt : lt (G0 cfg m) 0 = true :=
    res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envE, Env.setVars, entryEnv] using hc)
  refine ⟨by simp, by simp, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hmem := stepE_mem hpre hcom hm' hso rfl rfl
  have r1 : m'.reg 1 = m.reg 1 := by
    refine (Rotate.reg_at hm' 1).trans ?_; simp [SState.reg, Sym.eval, envE, Env.setVars, entryEnv]
  have r10 : m'.reg 10 = ptr m + w (cfg.E * 0) := (Rotate.reg_at hm' 10).trans (by
    simp [SState.reg, Sym.eval, envE, Env.setVars, entryEnv]; exact hR.1)
  have r11 : m'.reg 11 = ptr m + w (cfg.E * (0 + 1)) := (Rotate.reg_at hm' 11).trans (by
    simp [SState.reg, Sym.eval, envE, Env.setVars, entryEnv, cfgE]; exact hR.2.1)
  have ht := tail_post hpre hcom hs (by omega) hm' hmem (by decide) r1 r10 r11
    (by rw [hlen]; exact sp2_swap hlt)
  exit_intro
  all_goals try dsimp only
  · exact he
  · exact ht.1
  · simp [swapC, MemSwap.C9080.bound]
  · rename_i m'' hpost; exact ht.2 m'' hpost

/-! ## The epilogue -/

theorem B9057.leaf_88cc_0 : LeafGoal B9057.plan B9057.plan.cuts[7]! (B9057.plan.leaves addr% B9057 + 0x88cc)[0]! := by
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

end ZesuExec.Fn.SortBlock.C9057
