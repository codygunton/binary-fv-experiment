import ZesuExec.Fn.BaLessThan.Lemmas
import ZesuExec.Vc.Tactics
import ZesuExec.Image.Names

/-!
# `computeHash…lessThan`: cut lemmas and leaves

`bleaf` closes every leaf of a byte cut: the leaf's conditions become facts about the two bytes
(`bvals`), then the exit is the next byte cut (`B_next`, bytes equal), the epilogue with the
comparison's result (`B_epi`, by `lex_k`, or `lex_19` for the last byte), or the path is
infeasible (`sltu` neither `0` nor `1`).
-/

namespace ZesuExec.Fn.BaLessThan
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Machine
open ZesuExec.Fn.MergeInPlace (lexLt keepsB reg_at)

set_option hygiene false in
macro "bleaf" : tactic => `(tactic| (
  leaf_intro
  intro m mh hA hc
  have hv := bvals hA (by decide)
  simp only [xloc, yloc, Loc.sym, Sym.eval] at hv
  simp [SBool.eval, Sym.eval, BinOp.eval, hv, zx_eq, zx_ult] at hc
  try (exfalso; omega)
  all_goals (
  refine ⟨by simp, by simp, fun m' hm' he hso => ?_⟩
  dsimp only at hA hm' he hso
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · first
    | exact B_next hA hc hm' hso rfl rfl rfl rfl (by decide) he
    | exact B_epi hA (lex_k hA.2.2.2.1 (by decide) hc.1) hm' hso rfl rfl rfl rfl (by decide) he
        (by show m'.reg (Fin.ofNat 32 10) = _; rw [reg_at hm' 10]
            simp [SState.reg, Sym.eval, envF, entryEnv, res, hA.2.2.2.2.1]
            try omega)
    | exact B_epi hA (lex_19 hA.2.2.2.1) hm' hso rfl rfl rfl rfl (by decide) he
        (by show m'.reg (Fin.ofNat 32 10) = _; rw [reg_at hm' 10]
            simp [SState.reg, Sym.eval, envF, entryEnv, res, hA.2.2.2.2.1]
            try omega)
  · omega)))

set_option hygiene false in
/-- A byte cut's `CutOK`. -/
macro "bcut" : tactic => `(tactic| (
  cut_intro; intro m mh hA
  exact ⟨(cutF_facts hA.1 hA.2.2.1).1, (cutF_facts hA.1 hA.2.2.1).2, hA.2.2.1.1, hA.2.1⟩))

/-! ## Cut points -/

theorem L5392.cut_0 : CutOK L5392.plan L5392.plan.cuts[0]! := by
  cut_intro; intro m mh hA; obtain ⟨rfl, hpc, hpre⟩ := hA
  exact ⟨(cut0_facts hpre).1, (cut0_facts hpre).2, hpre.1, hpc⟩

theorem L5392.cut_158 : CutOK L5392.plan L5392.plan.cuts[1]! := by bcut
theorem L5392.cut_178 : CutOK L5392.plan L5392.plan.cuts[2]! := by bcut
theorem L5392.cut_194 : CutOK L5392.plan L5392.plan.cuts[3]! := by bcut
theorem L5392.cut_1b0 : CutOK L5392.plan L5392.plan.cuts[4]! := by bcut
theorem L5392.cut_1cc : CutOK L5392.plan L5392.plan.cuts[5]! := by bcut
theorem L5392.cut_1e8 : CutOK L5392.plan L5392.plan.cuts[6]! := by bcut
theorem L5392.cut_204 : CutOK L5392.plan L5392.plan.cuts[7]! := by bcut
theorem L5392.cut_220 : CutOK L5392.plan L5392.plan.cuts[8]! := by bcut
theorem L5392.cut_23c : CutOK L5392.plan L5392.plan.cuts[9]! := by bcut
theorem L5392.cut_258 : CutOK L5392.plan L5392.plan.cuts[10]! := by bcut
theorem L5392.cut_274 : CutOK L5392.plan L5392.plan.cuts[11]! := by bcut
theorem L5392.cut_290 : CutOK L5392.plan L5392.plan.cuts[12]! := by bcut
theorem L5392.cut_2b4 : CutOK L5392.plan L5392.plan.cuts[13]! := by bcut
theorem L5392.cut_2e0 : CutOK L5392.plan L5392.plan.cuts[14]! := by bcut
theorem L5392.cut_30c : CutOK L5392.plan L5392.plan.cuts[15]! := by bcut
theorem L5392.cut_338 : CutOK L5392.plan L5392.plan.cuts[16]! := by bcut
theorem L5392.cut_364 : CutOK L5392.plan L5392.plan.cuts[17]! := by bcut
theorem L5392.cut_390 : CutOK L5392.plan L5392.plan.cuts[18]! := by bcut

theorem L5392.cut_3a0 : CutOK L5392.plan L5392.plan.cuts[19]! := by
  cut_intro; intro m mh hA
  exact ⟨(cutE_facts hA.1 hA.2.2.1).1, (cutE_facts hA.1 hA.2.2.1).2, hA.2.2.1.1, hA.2.1⟩

/-! ## Byte cuts -/

theorem L5392.leaf_158_0 : LeafGoal L5392.plan L5392.plan.cuts[1]! (L5392.plan.leaves addr% L5392 + 0x158)[0]! := by bleaf
theorem L5392.leaf_158_1 : LeafGoal L5392.plan L5392.plan.cuts[1]! (L5392.plan.leaves addr% L5392 + 0x158)[1]! := by bleaf
theorem L5392.leaf_158_2 : LeafGoal L5392.plan L5392.plan.cuts[1]! (L5392.plan.leaves addr% L5392 + 0x158)[2]! := by bleaf
theorem L5392.leaf_158_3 : LeafGoal L5392.plan L5392.plan.cuts[1]! (L5392.plan.leaves addr% L5392 + 0x158)[3]! := by bleaf
theorem L5392.leaf_178_0 : LeafGoal L5392.plan L5392.plan.cuts[2]! (L5392.plan.leaves addr% L5392 + 0x178)[0]! := by bleaf
theorem L5392.leaf_178_1 : LeafGoal L5392.plan L5392.plan.cuts[2]! (L5392.plan.leaves addr% L5392 + 0x178)[1]! := by bleaf
theorem L5392.leaf_178_2 : LeafGoal L5392.plan L5392.plan.cuts[2]! (L5392.plan.leaves addr% L5392 + 0x178)[2]! := by bleaf
theorem L5392.leaf_178_3 : LeafGoal L5392.plan L5392.plan.cuts[2]! (L5392.plan.leaves addr% L5392 + 0x178)[3]! := by bleaf
theorem L5392.leaf_194_0 : LeafGoal L5392.plan L5392.plan.cuts[3]! (L5392.plan.leaves addr% L5392 + 0x194)[0]! := by bleaf
theorem L5392.leaf_194_1 : LeafGoal L5392.plan L5392.plan.cuts[3]! (L5392.plan.leaves addr% L5392 + 0x194)[1]! := by bleaf
theorem L5392.leaf_194_2 : LeafGoal L5392.plan L5392.plan.cuts[3]! (L5392.plan.leaves addr% L5392 + 0x194)[2]! := by bleaf
theorem L5392.leaf_194_3 : LeafGoal L5392.plan L5392.plan.cuts[3]! (L5392.plan.leaves addr% L5392 + 0x194)[3]! := by bleaf
theorem L5392.leaf_1b0_0 : LeafGoal L5392.plan L5392.plan.cuts[4]! (L5392.plan.leaves addr% L5392 + 0x1b0)[0]! := by bleaf
theorem L5392.leaf_1b0_1 : LeafGoal L5392.plan L5392.plan.cuts[4]! (L5392.plan.leaves addr% L5392 + 0x1b0)[1]! := by bleaf
theorem L5392.leaf_1b0_2 : LeafGoal L5392.plan L5392.plan.cuts[4]! (L5392.plan.leaves addr% L5392 + 0x1b0)[2]! := by bleaf
theorem L5392.leaf_1b0_3 : LeafGoal L5392.plan L5392.plan.cuts[4]! (L5392.plan.leaves addr% L5392 + 0x1b0)[3]! := by bleaf
theorem L5392.leaf_1cc_0 : LeafGoal L5392.plan L5392.plan.cuts[5]! (L5392.plan.leaves addr% L5392 + 0x1cc)[0]! := by bleaf
theorem L5392.leaf_1cc_1 : LeafGoal L5392.plan L5392.plan.cuts[5]! (L5392.plan.leaves addr% L5392 + 0x1cc)[1]! := by bleaf
theorem L5392.leaf_1cc_2 : LeafGoal L5392.plan L5392.plan.cuts[5]! (L5392.plan.leaves addr% L5392 + 0x1cc)[2]! := by bleaf
theorem L5392.leaf_1cc_3 : LeafGoal L5392.plan L5392.plan.cuts[5]! (L5392.plan.leaves addr% L5392 + 0x1cc)[3]! := by bleaf
theorem L5392.leaf_1e8_0 : LeafGoal L5392.plan L5392.plan.cuts[6]! (L5392.plan.leaves addr% L5392 + 0x1e8)[0]! := by bleaf
theorem L5392.leaf_1e8_1 : LeafGoal L5392.plan L5392.plan.cuts[6]! (L5392.plan.leaves addr% L5392 + 0x1e8)[1]! := by bleaf
theorem L5392.leaf_1e8_2 : LeafGoal L5392.plan L5392.plan.cuts[6]! (L5392.plan.leaves addr% L5392 + 0x1e8)[2]! := by bleaf
theorem L5392.leaf_1e8_3 : LeafGoal L5392.plan L5392.plan.cuts[6]! (L5392.plan.leaves addr% L5392 + 0x1e8)[3]! := by bleaf
theorem L5392.leaf_204_0 : LeafGoal L5392.plan L5392.plan.cuts[7]! (L5392.plan.leaves addr% L5392 + 0x204)[0]! := by bleaf
theorem L5392.leaf_204_1 : LeafGoal L5392.plan L5392.plan.cuts[7]! (L5392.plan.leaves addr% L5392 + 0x204)[1]! := by bleaf
theorem L5392.leaf_204_2 : LeafGoal L5392.plan L5392.plan.cuts[7]! (L5392.plan.leaves addr% L5392 + 0x204)[2]! := by bleaf
theorem L5392.leaf_204_3 : LeafGoal L5392.plan L5392.plan.cuts[7]! (L5392.plan.leaves addr% L5392 + 0x204)[3]! := by bleaf
theorem L5392.leaf_220_0 : LeafGoal L5392.plan L5392.plan.cuts[8]! (L5392.plan.leaves addr% L5392 + 0x220)[0]! := by bleaf
theorem L5392.leaf_220_1 : LeafGoal L5392.plan L5392.plan.cuts[8]! (L5392.plan.leaves addr% L5392 + 0x220)[1]! := by bleaf
theorem L5392.leaf_220_2 : LeafGoal L5392.plan L5392.plan.cuts[8]! (L5392.plan.leaves addr% L5392 + 0x220)[2]! := by bleaf
theorem L5392.leaf_220_3 : LeafGoal L5392.plan L5392.plan.cuts[8]! (L5392.plan.leaves addr% L5392 + 0x220)[3]! := by bleaf
theorem L5392.leaf_23c_0 : LeafGoal L5392.plan L5392.plan.cuts[9]! (L5392.plan.leaves addr% L5392 + 0x23c)[0]! := by bleaf
theorem L5392.leaf_23c_1 : LeafGoal L5392.plan L5392.plan.cuts[9]! (L5392.plan.leaves addr% L5392 + 0x23c)[1]! := by bleaf
theorem L5392.leaf_23c_2 : LeafGoal L5392.plan L5392.plan.cuts[9]! (L5392.plan.leaves addr% L5392 + 0x23c)[2]! := by bleaf
theorem L5392.leaf_23c_3 : LeafGoal L5392.plan L5392.plan.cuts[9]! (L5392.plan.leaves addr% L5392 + 0x23c)[3]! := by bleaf
theorem L5392.leaf_258_0 : LeafGoal L5392.plan L5392.plan.cuts[10]! (L5392.plan.leaves addr% L5392 + 0x258)[0]! := by bleaf
theorem L5392.leaf_258_1 : LeafGoal L5392.plan L5392.plan.cuts[10]! (L5392.plan.leaves addr% L5392 + 0x258)[1]! := by bleaf
theorem L5392.leaf_258_2 : LeafGoal L5392.plan L5392.plan.cuts[10]! (L5392.plan.leaves addr% L5392 + 0x258)[2]! := by bleaf
theorem L5392.leaf_258_3 : LeafGoal L5392.plan L5392.plan.cuts[10]! (L5392.plan.leaves addr% L5392 + 0x258)[3]! := by bleaf
theorem L5392.leaf_274_0 : LeafGoal L5392.plan L5392.plan.cuts[11]! (L5392.plan.leaves addr% L5392 + 0x274)[0]! := by bleaf
theorem L5392.leaf_274_1 : LeafGoal L5392.plan L5392.plan.cuts[11]! (L5392.plan.leaves addr% L5392 + 0x274)[1]! := by bleaf
theorem L5392.leaf_274_2 : LeafGoal L5392.plan L5392.plan.cuts[11]! (L5392.plan.leaves addr% L5392 + 0x274)[2]! := by bleaf
theorem L5392.leaf_274_3 : LeafGoal L5392.plan L5392.plan.cuts[11]! (L5392.plan.leaves addr% L5392 + 0x274)[3]! := by bleaf
theorem L5392.leaf_290_0 : LeafGoal L5392.plan L5392.plan.cuts[12]! (L5392.plan.leaves addr% L5392 + 0x290)[0]! := by bleaf
theorem L5392.leaf_290_1 : LeafGoal L5392.plan L5392.plan.cuts[12]! (L5392.plan.leaves addr% L5392 + 0x290)[1]! := by bleaf
theorem L5392.leaf_290_2 : LeafGoal L5392.plan L5392.plan.cuts[12]! (L5392.plan.leaves addr% L5392 + 0x290)[2]! := by bleaf
theorem L5392.leaf_290_3 : LeafGoal L5392.plan L5392.plan.cuts[12]! (L5392.plan.leaves addr% L5392 + 0x290)[3]! := by bleaf
theorem L5392.leaf_2b4_0 : LeafGoal L5392.plan L5392.plan.cuts[13]! (L5392.plan.leaves addr% L5392 + 0x2b4)[0]! := by bleaf
theorem L5392.leaf_2b4_1 : LeafGoal L5392.plan L5392.plan.cuts[13]! (L5392.plan.leaves addr% L5392 + 0x2b4)[1]! := by bleaf
theorem L5392.leaf_2b4_2 : LeafGoal L5392.plan L5392.plan.cuts[13]! (L5392.plan.leaves addr% L5392 + 0x2b4)[2]! := by bleaf
theorem L5392.leaf_2b4_3 : LeafGoal L5392.plan L5392.plan.cuts[13]! (L5392.plan.leaves addr% L5392 + 0x2b4)[3]! := by bleaf
theorem L5392.leaf_2e0_0 : LeafGoal L5392.plan L5392.plan.cuts[14]! (L5392.plan.leaves addr% L5392 + 0x2e0)[0]! := by bleaf
theorem L5392.leaf_2e0_1 : LeafGoal L5392.plan L5392.plan.cuts[14]! (L5392.plan.leaves addr% L5392 + 0x2e0)[1]! := by bleaf
theorem L5392.leaf_2e0_2 : LeafGoal L5392.plan L5392.plan.cuts[14]! (L5392.plan.leaves addr% L5392 + 0x2e0)[2]! := by bleaf
theorem L5392.leaf_2e0_3 : LeafGoal L5392.plan L5392.plan.cuts[14]! (L5392.plan.leaves addr% L5392 + 0x2e0)[3]! := by bleaf
theorem L5392.leaf_30c_0 : LeafGoal L5392.plan L5392.plan.cuts[15]! (L5392.plan.leaves addr% L5392 + 0x30c)[0]! := by bleaf
theorem L5392.leaf_30c_1 : LeafGoal L5392.plan L5392.plan.cuts[15]! (L5392.plan.leaves addr% L5392 + 0x30c)[1]! := by bleaf
theorem L5392.leaf_30c_2 : LeafGoal L5392.plan L5392.plan.cuts[15]! (L5392.plan.leaves addr% L5392 + 0x30c)[2]! := by bleaf
theorem L5392.leaf_30c_3 : LeafGoal L5392.plan L5392.plan.cuts[15]! (L5392.plan.leaves addr% L5392 + 0x30c)[3]! := by bleaf
theorem L5392.leaf_338_0 : LeafGoal L5392.plan L5392.plan.cuts[16]! (L5392.plan.leaves addr% L5392 + 0x338)[0]! := by bleaf
theorem L5392.leaf_338_1 : LeafGoal L5392.plan L5392.plan.cuts[16]! (L5392.plan.leaves addr% L5392 + 0x338)[1]! := by bleaf
theorem L5392.leaf_338_2 : LeafGoal L5392.plan L5392.plan.cuts[16]! (L5392.plan.leaves addr% L5392 + 0x338)[2]! := by bleaf
theorem L5392.leaf_338_3 : LeafGoal L5392.plan L5392.plan.cuts[16]! (L5392.plan.leaves addr% L5392 + 0x338)[3]! := by bleaf
theorem L5392.leaf_364_0 : LeafGoal L5392.plan L5392.plan.cuts[17]! (L5392.plan.leaves addr% L5392 + 0x364)[0]! := by bleaf
theorem L5392.leaf_364_1 : LeafGoal L5392.plan L5392.plan.cuts[17]! (L5392.plan.leaves addr% L5392 + 0x364)[1]! := by bleaf
theorem L5392.leaf_364_2 : LeafGoal L5392.plan L5392.plan.cuts[17]! (L5392.plan.leaves addr% L5392 + 0x364)[2]! := by bleaf
theorem L5392.leaf_364_3 : LeafGoal L5392.plan L5392.plan.cuts[17]! (L5392.plan.leaves addr% L5392 + 0x364)[3]! := by bleaf
theorem L5392.leaf_390_0 : LeafGoal L5392.plan L5392.plan.cuts[18]! (L5392.plan.leaves addr% L5392 + 0x390)[0]! := by bleaf
theorem L5392.leaf_390_1 : LeafGoal L5392.plan L5392.plan.cuts[18]! (L5392.plan.leaves addr% L5392 + 0x390)[1]! := by bleaf


/-! ## The entry and the epilogue -/

set_option hygiene false in
macro "eprep" : tactic => `(tactic| (
  leaf_intro
  intro m mh hA hc
  obtain ⟨rfl, hpc0, hpre⟩ := hA
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, SBool.eval,
    Sym.eval_bin, Sym.eval_lit, init_x, init_y, BinOp.eval] at hc
  simp [zx_eq, zx_ult] at hc
  try (exfalso; omega)))

theorem ret_al {m : Machine} (h : Pre m) :
    ((m.reg 1 &&& BitVec.ofNat 64 18446744073709551614).toNat % 4 = 0) := h.2.2.1

theorem L5392.leaf_0_0 : LeafGoal L5392.plan L5392.plan.cuts[0]! (L5392.plan.leaves addr% L5392)[0]! := by
  eprep
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso; simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · exact E_EA hpre hm' hso rfl rfl rfl (by decide) he (by
      show m'.reg (Fin.ofNat 32 10) = _
      rw [reg_at hm' 10, lex_k (k := 0) (fun j hj => absurd hj (Nat.not_lt_zero j)) (by decide) hc.1]
      simp [SState.reg, Sym.eval, res, hc.2])
  · simp [bound]

theorem L5392.leaf_0_1 : LeafGoal L5392.plan L5392.plan.cuts[0]! (L5392.plan.leaves addr% L5392)[1]! := by eprep
theorem L5392.leaf_0_2 : LeafGoal L5392.plan L5392.plan.cuts[0]! (L5392.plan.leaves addr% L5392)[2]! := by eprep
theorem L5392.leaf_0_3 : LeafGoal L5392.plan L5392.plan.cuts[0]! (L5392.plan.leaves addr% L5392)[3]! := by eprep
theorem L5392.leaf_0_4 : LeafGoal L5392.plan L5392.plan.cuts[0]! (L5392.plan.leaves addr% L5392)[4]! := by eprep
theorem L5392.leaf_0_8 : LeafGoal L5392.plan L5392.plan.cuts[0]! (L5392.plan.leaves addr% L5392)[8]! := by eprep

theorem L5392.leaf_0_5 : LeafGoal L5392.plan L5392.plan.cuts[0]! (L5392.plan.leaves addr% L5392)[5]! := by
  eprep
  refine ⟨?_, by simp [bound], fun m' hm' he hso => ?_⟩
  · intro o ho; simp at ho; subst ho
    simp [Oblig.holds, Sym.eval, BinOp.eval, env0, entryEnv]
    exact ret_al hpre
  dsimp only at hm' he hso; simp only [ExitOk] at he
  exact E_ret hpre hm' hso he rfl (by decide) (by
      show m'.reg (Fin.ofNat 32 10) = _
      rw [reg_at hm' 10, lex_k (k := 0) (fun j hj => absurd hj (Nat.not_lt_zero j)) (by decide) hc.1]
      simp [SState.reg, Sym.eval, res]; omega)

theorem L5392.leaf_0_6 : LeafGoal L5392.plan L5392.plan.cuts[0]! (L5392.plan.leaves addr% L5392)[6]! := by
  eprep
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso; simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · exact E_EA hpre hm' hso rfl rfl rfl (by decide) he (by
      show m'.reg (Fin.ofNat 32 10) = _
      rw [reg_at hm' 10, lex_k (k := 1) (fun j hj => by rw [show j = 0 by omega]; exact hc.1) (by decide) hc.2.1]
      simp [SState.reg, Sym.eval, res]; omega)
  · simp [bound]

theorem L5392.leaf_0_7 : LeafGoal L5392.plan L5392.plan.cuts[0]! (L5392.plan.leaves addr% L5392)[7]! := by
  eprep
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso; simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · exact E_EA hpre hm' hso rfl rfl rfl (by decide) he (by
      show m'.reg (Fin.ofNat 32 10) = _
      rw [reg_at hm' 10, lex_k (k := 1) (fun j hj => by rw [show j = 0 by omega]; exact hc.1) (by decide) hc.2.1]
      simp [SState.reg, Sym.eval, res, hc.2.2])
  · simp [bound]

theorem L5392.leaf_0_9 : LeafGoal L5392.plan L5392.plan.cuts[0]! (L5392.plan.leaves addr% L5392)[9]! := by
  eprep
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso; simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · exact E_BA2 hpre hm' hso rfl rfl rfl (by decide) (by decide) rfl hc.1 hc.2 he
  · simp [bound]

theorem L5392.leaf_3a0_0 : LeafGoal L5392.plan L5392.plan.cuts[19]! (L5392.plan.leaves addr% L5392 + 0x3a0)[0]! := by
  leaf_intro
  intro m mh hA hc
  refine ⟨?_, by simp, fun m' hm' he hso => ?_⟩
  · intro o ho; simp at ho; subst ho
    simp [Oblig.holds, Sym.eval, BinOp.eval, envE, Env.setVars, entryEnv]
    exact ret_al hA.1
  dsimp only at hA hm' he hso; simp only [ExitOk] at he
  exact E_post hA hm' hso he (by decide)

end ZesuExec.Fn.BaLessThan
