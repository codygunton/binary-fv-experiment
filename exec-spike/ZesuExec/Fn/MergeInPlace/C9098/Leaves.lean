import ZesuExec.Fn.MergeInPlace.C9098.LeavesS
import ZesuExec.Fn.MergeInPlace.C9098.LeavesR
import ZesuExec.Fn.MergeInPlace.C9098.Auto

/-!
# `sort.block.mergeInPlace__anon_9098`: the entry and the epilogue; the plan assembled

The cut lemmas are in `Lib.lean`, the searches' leaves in `LeavesS.lean`, the rotation's in
`LeavesR.lean`; `leaf_614_1` (a `binaryLast` value leaf with a contradictory condition) is
closed by `zesu_auto` (a query on `Vc.lean`, the generated `Auto1.lean`).
-/

namespace ZesuExec.Fn.MergeInPlace.C9098

set_option maxRecDepth 8000
open ZesuExec ZesuExec.Sym ZesuExec.Vc

/-! ## Epilogue (`R9098+0x690`) -/

theorem R9098.leaf_690_0 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[12]! ((R9098.plan img).leaves addr% R9098 + 0x690)[0]! := by
  intro img
  leaf_intro
  rintro m mh ⟨hpre, hpc, hcom, G, hs, hmg⟩ -
  refine ⟨?_, by simp, fun m' hm' he hso => ?_⟩
  · have := hpre.2.2.1
    simp [Oblig.holds, Sym.eval, BinOp.eval, envE, Env.setVars, entryEnv]
    simpa [RetAligned] using this
  · dsimp only at hm' he hso
    exit_intro
    exact epi_post hpre hcom hs hmg hm' hso he (by decide)

/-! ## Entry (`R9098+0x0`): `A` empty, `B` empty, the first round -/

/-- The rounds' budget at the entry is far below `bound`. -/
theorem entry_qf {img : Image} {m : Machine} (h : PreAt cfg img m) :
    Qf (bE m) (aS m) (Rb m) ≤ 2 ^ 90 := by
  have hbe := pre_bE h
  have hN : N m ≤ 2 ^ 25 := by unfold N; omega
  have hR : Rb m ≤ 2 ^ 40 := by unfold Rb ROT LST K; omega
  unfold Qf
  have := Nat.mul_le_mul (show bE m - aS m - 1 ≤ 2 ^ 25 by omega) hR
  omega

theorem R9098.leaf_0_0 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[0]! ((R9098.plan img).leaves addr% R9098)[0]! := by
  intro img
  leaf_intro
  rintro m mh ⟨rfl, hpc, hpre, hae, hro⟩ hc
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq, SBool.eval, env0_aS, env0_aE,
    beq_iff_eq] at hc
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := entry_step_ex (ex := []) hpre hae hro hm' hso rfl (by decide) rfl rfl rfl (by decide)
  simp only [ExitOk] at he
  exit_at xEp img
  · exact he
  · exact ⟨hpre, he, hst.1, items mh (ptr mh), hst.2,
      round_done (round_init hpre) (.inl (w_inj (u64_lt _ _) (u64_lt _ _) hc).symm)⟩
  · simp [bound]

theorem R9098.leaf_0_1 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[0]! ((R9098.plan img).leaves addr% R9098)[1]! := by
  intro img
  leaf_intro
  rintro m mh ⟨rfl, hpc, hpre, hae, hro⟩ hc
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq, forall_eq_or_imp, SBool.eval,
    env0_aS, env0_aE, env0_bS, env0_bE, beq_iff_eq] at hc
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := entry_step_ex (ex := []) hpre hae hro hm' hso rfl (by decide) rfl rfl rfl (by decide)
  have hbb := w_inj (u64_lt _ _) (u64_lt _ _) hc.2
  obtain ⟨-, hr2, -⟩ := pre_runs hpre
  simp only [bS, bE] at hr2 hbb
  simp only [ExitOk] at he
  exit_at xEp img
  · exact he
  · exact ⟨hpre, he, hst.1, items mh (ptr mh), hst.2, round_done (round_init hpre)
      (.inr (by simp only [bE]; omega))⟩
  · simp [bound]

theorem R9098.leaf_0_2 : ∀ img : Image,
    LeafGoal (R9098.plan img) (R9098.plan img).cuts[0]! ((R9098.plan img).leaves addr% R9098)[2]! := by
  intro img
  leaf_intro
  rintro m mh ⟨rfl, hpc, hpre, hae, hro⟩ hc
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq, forall_eq_or_imp, SBool.eval,
    env0_aS, env0_aE, env0_bS, env0_bE, bne_iff_ne, ne_eq] at hc
  obtain ⟨hr1, hr2, hr3⟩ := pre_runs hpre
  have hne : aS mh ≠ aE mh := fun h => hc.1 (congrArg w h).symm
  have hne2 : bS mh ≠ bE mh := fun h => hc.2 (congrArg w h).symm
  have has : aS mh < aE mh := by omega
  have hfit := pre_hfit hpre
  have hbe := pre_bE hpre
  have hram := pre_items hpre
  have hR : mh.reg 10 = ptr mh := rfl
  have hI := And.intro (env0_aS (c := cfg) (m := mh)) (And.intro (env0_aE (c := cfg) (m := mh))
    (And.intro (env0_bS (c := cfg) (m := mh)) (env0_bE (c := cfg) (m := mh))))
  have hl1 := u64_lt (m := mh) (mh.reg 11) 0
  have hl2 := u64_lt (m := mh) (mh.reg 11) 8
  have hl3 := u64_lt (m := mh) (mh.reg 12) 0
  have hl4 := u64_lt (m := mh) (mh.reg 12) 8
  simp only [Layout.ramLo, Layout.ramHi] at hram
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := entry_step_ex (ex := [⟨2, 80, 8, .bin .sub (.bin .sll (.init 0 0 8) (.lit 5))
      (.bin .sll (.init 0 0 8) (.lit 3))⟩, ⟨2, 0, 8, .init 1 8 8⟩, ⟨2, 8, 8, .var 10⟩,
      ⟨2, 16, 8, .bin .add (.var 10) (.lit 18446744073709551604)⟩, ⟨2, 24, 8, .bin .add (.var 10) (.lit 11)⟩])
    hpre hae hro hm' hso rfl (by decide) rfl rfl rfl (by decide)
  have hb2 : (env0 cfg mh).base 2 = f mh := by simp [env0, entryEnv, Env.base, frame]
  have hsz : ∀ off, off + 8 ≤ 0xf0 → off + 8 ≤ (env0 cfg mh).size 2 := fun off h => by
    simp [env0, entryEnv, Env.size, cfg_fs]; omega
  have h18 : FrameU64 m' (f mh) 0x18 (ptr mh + w 11) :=
    slot_at hm' (r := 2) (v := .bin .add (.var 10) (.lit 11)) (by decide) (hsz _ (by omega))
      (by decide) hb2 (by sevl <;> wgoal)
  have h10 : FrameU64 m' (f mh) 0x10 (ptr mh - w 12) :=
    slot_at hm' (r := 2) (v := .bin .add (.var 10) (.lit 18446744073709551604)) (by decide)
      (hsz _ (by omega)) (by decide) hb2 (by sevl <;> wgoal)
  have h08 : FrameU64 m' (f mh) 8 (ptr mh) :=
    slot_at hm' (r := 2) (v := .var 10) (by decide) (hsz _ (by omega)) (by decide) hb2 (by sevl)
  have h00 : FrameU64 m' (f mh) 0 (w (bE mh)) :=
    slot_at hm' (r := 2) (v := .init 1 8 8) (by decide) (hsz _ (by omega)) (by decide) hb2 (by sevl)
  have h50 : FrameU64 m' (f mh) 0x50 (w (24 * aS mh)) :=
    slot_at hm' (r := 2) (v := .bin .sub (.bin .sll (.init 0 0 8) (.lit 5)) (.bin .sll (.init 0 0 8) (.lit 3)))
      (by decide) (hsz _ (by omega)) (by decide) hb2 (by sevl <;> wgoal)
  have g21 : m'.reg (Fin.ofNat 32 21) = w (aS mh) := by rgoal
  simp only [ExitOk] at he
  exit_at xFv img
  · exact he
  · refine ⟨⟨hpre, he, hst.1, ⟨h18, h10, h08, h00, trivial⟩⟩, items mh (ptr mh), aS mh, aE mh, hst.2,
      round_init hpre, has, by omega, ⟨h50, trivial⟩, ?_⟩
    simp only [eqO, List.cons_append, List.nil_append, RegsAre]
    and_intros <;> first | exact True.intro | (rgoal <;> wgoal)
  · simp only [bFv, bound, K]
    rw [Q_of (m := mh) g21 (u64_lt _ _)]
    have h1 := entry_qf hpre
    have h2 : ROT mh + LST mh ≤ 2 ^ 40 := by unfold ROT LST N K; omega
    have h3 : ix m' 19 < 2 ^ 64 := BitVec.isLt _
    omega

/-! The `sym_run` theorems under the names `zesu_assemble` takes (`F.run_<off>`), so the kernel
compares each run equation's arguments instead of re-evaluating every run in `F.reach_from`. -/
theorem R9098.run_0 : run image cutPcs 400 entry (S0 cfg) = some runE_leaves := runE
theorem R9098.run_94 : run image cutPcs 400 cFv (SP cfg 11) = some runFv_leaves := runFv
theorem R9098.run_bc : run image cutPcs 400 cF SN = some runF_leaves := runF
theorem R9098.run_ec : run image cutPcs 400 cFr (SF cfg) = some runFr_leaves := runFr
theorem R9098.run_164 : run image cutPcs 400 cR1 (SR cfg 13 14) = some runR1_leaves := runR1
theorem R9098.run_314 : run image cutPcs 400 cS1 (SR cfg 10 11) = some runS1_leaves := runS1
theorem R9098.run_460 : run image cutPcs 400 cJ0 (SF cfg) = some runJ0_leaves := runJ0
theorem R9098.run_4a0 : run image cutPcs 400 cT1 (SR cfg 10 11) = some runT1_leaves := runT1
theorem R9098.run_5ec : run image cutPcs 400 cJ (SF cfg) = some runJ_leaves := runJ
theorem R9098.run_614 : run image cutPcs 400 cLv (SP cfg 12) = some runLv_leaves := runLv
theorem R9098.run_63c : run image cutPcs 400 cL SN = some runL_leaves := runL
theorem R9098.run_66c : run image cutPcs 400 cLr (SF cfg) = some runLr_leaves := runLr
theorem R9098.run_690 : run image cutPcs 400 cEp (SE cfg) = some runEp_leaves := runEp

zesu_assemble R9098

end ZesuExec.Fn.MergeInPlace.C9098
