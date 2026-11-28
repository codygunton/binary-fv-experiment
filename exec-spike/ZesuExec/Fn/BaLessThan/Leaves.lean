import ZesuExec.Fn.BaLessThan.Lemmas
import ZesuExec.Vc.Tactics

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

theorem L5392.cut_8007cdbc : CutOK L5392.plan L5392.plan.cuts[0]! := by
  cut_intro; intro m mh hA; obtain ⟨rfl, hpc, hpre⟩ := hA
  exact ⟨(cut0_facts hpre).1, (cut0_facts hpre).2, hpre.1, hpc⟩

theorem L5392.cut_8007cf14 : CutOK L5392.plan L5392.plan.cuts[1]! := by bcut
theorem L5392.cut_8007cf34 : CutOK L5392.plan L5392.plan.cuts[2]! := by bcut
theorem L5392.cut_8007cf50 : CutOK L5392.plan L5392.plan.cuts[3]! := by bcut
theorem L5392.cut_8007cf6c : CutOK L5392.plan L5392.plan.cuts[4]! := by bcut
theorem L5392.cut_8007cf88 : CutOK L5392.plan L5392.plan.cuts[5]! := by bcut
theorem L5392.cut_8007cfa4 : CutOK L5392.plan L5392.plan.cuts[6]! := by bcut
theorem L5392.cut_8007cfc0 : CutOK L5392.plan L5392.plan.cuts[7]! := by bcut
theorem L5392.cut_8007cfdc : CutOK L5392.plan L5392.plan.cuts[8]! := by bcut
theorem L5392.cut_8007cff8 : CutOK L5392.plan L5392.plan.cuts[9]! := by bcut
theorem L5392.cut_8007d014 : CutOK L5392.plan L5392.plan.cuts[10]! := by bcut
theorem L5392.cut_8007d030 : CutOK L5392.plan L5392.plan.cuts[11]! := by bcut
theorem L5392.cut_8007d04c : CutOK L5392.plan L5392.plan.cuts[12]! := by bcut
theorem L5392.cut_8007d070 : CutOK L5392.plan L5392.plan.cuts[13]! := by bcut
theorem L5392.cut_8007d09c : CutOK L5392.plan L5392.plan.cuts[14]! := by bcut
theorem L5392.cut_8007d0c8 : CutOK L5392.plan L5392.plan.cuts[15]! := by bcut
theorem L5392.cut_8007d0f4 : CutOK L5392.plan L5392.plan.cuts[16]! := by bcut
theorem L5392.cut_8007d120 : CutOK L5392.plan L5392.plan.cuts[17]! := by bcut
theorem L5392.cut_8007d14c : CutOK L5392.plan L5392.plan.cuts[18]! := by bcut

theorem L5392.cut_8007d15c : CutOK L5392.plan L5392.plan.cuts[19]! := by
  cut_intro; intro m mh hA
  exact ⟨(cutE_facts hA.1 hA.2.2.1).1, (cutE_facts hA.1 hA.2.2.1).2, hA.2.2.1.1, hA.2.1⟩

/-! ## Byte cuts -/

theorem L5392.leaf_8007cf14_0 : LeafGoal L5392.plan L5392.plan.cuts[1]! (L5392.plan.leaves 0x8007cf14)[0]! := by bleaf
theorem L5392.leaf_8007cf14_1 : LeafGoal L5392.plan L5392.plan.cuts[1]! (L5392.plan.leaves 0x8007cf14)[1]! := by bleaf
theorem L5392.leaf_8007cf14_2 : LeafGoal L5392.plan L5392.plan.cuts[1]! (L5392.plan.leaves 0x8007cf14)[2]! := by bleaf
theorem L5392.leaf_8007cf14_3 : LeafGoal L5392.plan L5392.plan.cuts[1]! (L5392.plan.leaves 0x8007cf14)[3]! := by bleaf
theorem L5392.leaf_8007cf34_0 : LeafGoal L5392.plan L5392.plan.cuts[2]! (L5392.plan.leaves 0x8007cf34)[0]! := by bleaf
theorem L5392.leaf_8007cf34_1 : LeafGoal L5392.plan L5392.plan.cuts[2]! (L5392.plan.leaves 0x8007cf34)[1]! := by bleaf
theorem L5392.leaf_8007cf34_2 : LeafGoal L5392.plan L5392.plan.cuts[2]! (L5392.plan.leaves 0x8007cf34)[2]! := by bleaf
theorem L5392.leaf_8007cf34_3 : LeafGoal L5392.plan L5392.plan.cuts[2]! (L5392.plan.leaves 0x8007cf34)[3]! := by bleaf
theorem L5392.leaf_8007cf50_0 : LeafGoal L5392.plan L5392.plan.cuts[3]! (L5392.plan.leaves 0x8007cf50)[0]! := by bleaf
theorem L5392.leaf_8007cf50_1 : LeafGoal L5392.plan L5392.plan.cuts[3]! (L5392.plan.leaves 0x8007cf50)[1]! := by bleaf
theorem L5392.leaf_8007cf50_2 : LeafGoal L5392.plan L5392.plan.cuts[3]! (L5392.plan.leaves 0x8007cf50)[2]! := by bleaf
theorem L5392.leaf_8007cf50_3 : LeafGoal L5392.plan L5392.plan.cuts[3]! (L5392.plan.leaves 0x8007cf50)[3]! := by bleaf
theorem L5392.leaf_8007cf6c_0 : LeafGoal L5392.plan L5392.plan.cuts[4]! (L5392.plan.leaves 0x8007cf6c)[0]! := by bleaf
theorem L5392.leaf_8007cf6c_1 : LeafGoal L5392.plan L5392.plan.cuts[4]! (L5392.plan.leaves 0x8007cf6c)[1]! := by bleaf
theorem L5392.leaf_8007cf6c_2 : LeafGoal L5392.plan L5392.plan.cuts[4]! (L5392.plan.leaves 0x8007cf6c)[2]! := by bleaf
theorem L5392.leaf_8007cf6c_3 : LeafGoal L5392.plan L5392.plan.cuts[4]! (L5392.plan.leaves 0x8007cf6c)[3]! := by bleaf
theorem L5392.leaf_8007cf88_0 : LeafGoal L5392.plan L5392.plan.cuts[5]! (L5392.plan.leaves 0x8007cf88)[0]! := by bleaf
theorem L5392.leaf_8007cf88_1 : LeafGoal L5392.plan L5392.plan.cuts[5]! (L5392.plan.leaves 0x8007cf88)[1]! := by bleaf
theorem L5392.leaf_8007cf88_2 : LeafGoal L5392.plan L5392.plan.cuts[5]! (L5392.plan.leaves 0x8007cf88)[2]! := by bleaf
theorem L5392.leaf_8007cf88_3 : LeafGoal L5392.plan L5392.plan.cuts[5]! (L5392.plan.leaves 0x8007cf88)[3]! := by bleaf
theorem L5392.leaf_8007cfa4_0 : LeafGoal L5392.plan L5392.plan.cuts[6]! (L5392.plan.leaves 0x8007cfa4)[0]! := by bleaf
theorem L5392.leaf_8007cfa4_1 : LeafGoal L5392.plan L5392.plan.cuts[6]! (L5392.plan.leaves 0x8007cfa4)[1]! := by bleaf
theorem L5392.leaf_8007cfa4_2 : LeafGoal L5392.plan L5392.plan.cuts[6]! (L5392.plan.leaves 0x8007cfa4)[2]! := by bleaf
theorem L5392.leaf_8007cfa4_3 : LeafGoal L5392.plan L5392.plan.cuts[6]! (L5392.plan.leaves 0x8007cfa4)[3]! := by bleaf
theorem L5392.leaf_8007cfc0_0 : LeafGoal L5392.plan L5392.plan.cuts[7]! (L5392.plan.leaves 0x8007cfc0)[0]! := by bleaf
theorem L5392.leaf_8007cfc0_1 : LeafGoal L5392.plan L5392.plan.cuts[7]! (L5392.plan.leaves 0x8007cfc0)[1]! := by bleaf
theorem L5392.leaf_8007cfc0_2 : LeafGoal L5392.plan L5392.plan.cuts[7]! (L5392.plan.leaves 0x8007cfc0)[2]! := by bleaf
theorem L5392.leaf_8007cfc0_3 : LeafGoal L5392.plan L5392.plan.cuts[7]! (L5392.plan.leaves 0x8007cfc0)[3]! := by bleaf
theorem L5392.leaf_8007cfdc_0 : LeafGoal L5392.plan L5392.plan.cuts[8]! (L5392.plan.leaves 0x8007cfdc)[0]! := by bleaf
theorem L5392.leaf_8007cfdc_1 : LeafGoal L5392.plan L5392.plan.cuts[8]! (L5392.plan.leaves 0x8007cfdc)[1]! := by bleaf
theorem L5392.leaf_8007cfdc_2 : LeafGoal L5392.plan L5392.plan.cuts[8]! (L5392.plan.leaves 0x8007cfdc)[2]! := by bleaf
theorem L5392.leaf_8007cfdc_3 : LeafGoal L5392.plan L5392.plan.cuts[8]! (L5392.plan.leaves 0x8007cfdc)[3]! := by bleaf
theorem L5392.leaf_8007cff8_0 : LeafGoal L5392.plan L5392.plan.cuts[9]! (L5392.plan.leaves 0x8007cff8)[0]! := by bleaf
theorem L5392.leaf_8007cff8_1 : LeafGoal L5392.plan L5392.plan.cuts[9]! (L5392.plan.leaves 0x8007cff8)[1]! := by bleaf
theorem L5392.leaf_8007cff8_2 : LeafGoal L5392.plan L5392.plan.cuts[9]! (L5392.plan.leaves 0x8007cff8)[2]! := by bleaf
theorem L5392.leaf_8007cff8_3 : LeafGoal L5392.plan L5392.plan.cuts[9]! (L5392.plan.leaves 0x8007cff8)[3]! := by bleaf
theorem L5392.leaf_8007d014_0 : LeafGoal L5392.plan L5392.plan.cuts[10]! (L5392.plan.leaves 0x8007d014)[0]! := by bleaf
theorem L5392.leaf_8007d014_1 : LeafGoal L5392.plan L5392.plan.cuts[10]! (L5392.plan.leaves 0x8007d014)[1]! := by bleaf
theorem L5392.leaf_8007d014_2 : LeafGoal L5392.plan L5392.plan.cuts[10]! (L5392.plan.leaves 0x8007d014)[2]! := by bleaf
theorem L5392.leaf_8007d014_3 : LeafGoal L5392.plan L5392.plan.cuts[10]! (L5392.plan.leaves 0x8007d014)[3]! := by bleaf
theorem L5392.leaf_8007d030_0 : LeafGoal L5392.plan L5392.plan.cuts[11]! (L5392.plan.leaves 0x8007d030)[0]! := by bleaf
theorem L5392.leaf_8007d030_1 : LeafGoal L5392.plan L5392.plan.cuts[11]! (L5392.plan.leaves 0x8007d030)[1]! := by bleaf
theorem L5392.leaf_8007d030_2 : LeafGoal L5392.plan L5392.plan.cuts[11]! (L5392.plan.leaves 0x8007d030)[2]! := by bleaf
theorem L5392.leaf_8007d030_3 : LeafGoal L5392.plan L5392.plan.cuts[11]! (L5392.plan.leaves 0x8007d030)[3]! := by bleaf
theorem L5392.leaf_8007d04c_0 : LeafGoal L5392.plan L5392.plan.cuts[12]! (L5392.plan.leaves 0x8007d04c)[0]! := by bleaf
theorem L5392.leaf_8007d04c_1 : LeafGoal L5392.plan L5392.plan.cuts[12]! (L5392.plan.leaves 0x8007d04c)[1]! := by bleaf
theorem L5392.leaf_8007d04c_2 : LeafGoal L5392.plan L5392.plan.cuts[12]! (L5392.plan.leaves 0x8007d04c)[2]! := by bleaf
theorem L5392.leaf_8007d04c_3 : LeafGoal L5392.plan L5392.plan.cuts[12]! (L5392.plan.leaves 0x8007d04c)[3]! := by bleaf
theorem L5392.leaf_8007d070_0 : LeafGoal L5392.plan L5392.plan.cuts[13]! (L5392.plan.leaves 0x8007d070)[0]! := by bleaf
theorem L5392.leaf_8007d070_1 : LeafGoal L5392.plan L5392.plan.cuts[13]! (L5392.plan.leaves 0x8007d070)[1]! := by bleaf
theorem L5392.leaf_8007d070_2 : LeafGoal L5392.plan L5392.plan.cuts[13]! (L5392.plan.leaves 0x8007d070)[2]! := by bleaf
theorem L5392.leaf_8007d070_3 : LeafGoal L5392.plan L5392.plan.cuts[13]! (L5392.plan.leaves 0x8007d070)[3]! := by bleaf
theorem L5392.leaf_8007d09c_0 : LeafGoal L5392.plan L5392.plan.cuts[14]! (L5392.plan.leaves 0x8007d09c)[0]! := by bleaf
theorem L5392.leaf_8007d09c_1 : LeafGoal L5392.plan L5392.plan.cuts[14]! (L5392.plan.leaves 0x8007d09c)[1]! := by bleaf
theorem L5392.leaf_8007d09c_2 : LeafGoal L5392.plan L5392.plan.cuts[14]! (L5392.plan.leaves 0x8007d09c)[2]! := by bleaf
theorem L5392.leaf_8007d09c_3 : LeafGoal L5392.plan L5392.plan.cuts[14]! (L5392.plan.leaves 0x8007d09c)[3]! := by bleaf
theorem L5392.leaf_8007d0c8_0 : LeafGoal L5392.plan L5392.plan.cuts[15]! (L5392.plan.leaves 0x8007d0c8)[0]! := by bleaf
theorem L5392.leaf_8007d0c8_1 : LeafGoal L5392.plan L5392.plan.cuts[15]! (L5392.plan.leaves 0x8007d0c8)[1]! := by bleaf
theorem L5392.leaf_8007d0c8_2 : LeafGoal L5392.plan L5392.plan.cuts[15]! (L5392.plan.leaves 0x8007d0c8)[2]! := by bleaf
theorem L5392.leaf_8007d0c8_3 : LeafGoal L5392.plan L5392.plan.cuts[15]! (L5392.plan.leaves 0x8007d0c8)[3]! := by bleaf
theorem L5392.leaf_8007d0f4_0 : LeafGoal L5392.plan L5392.plan.cuts[16]! (L5392.plan.leaves 0x8007d0f4)[0]! := by bleaf
theorem L5392.leaf_8007d0f4_1 : LeafGoal L5392.plan L5392.plan.cuts[16]! (L5392.plan.leaves 0x8007d0f4)[1]! := by bleaf
theorem L5392.leaf_8007d0f4_2 : LeafGoal L5392.plan L5392.plan.cuts[16]! (L5392.plan.leaves 0x8007d0f4)[2]! := by bleaf
theorem L5392.leaf_8007d0f4_3 : LeafGoal L5392.plan L5392.plan.cuts[16]! (L5392.plan.leaves 0x8007d0f4)[3]! := by bleaf
theorem L5392.leaf_8007d120_0 : LeafGoal L5392.plan L5392.plan.cuts[17]! (L5392.plan.leaves 0x8007d120)[0]! := by bleaf
theorem L5392.leaf_8007d120_1 : LeafGoal L5392.plan L5392.plan.cuts[17]! (L5392.plan.leaves 0x8007d120)[1]! := by bleaf
theorem L5392.leaf_8007d120_2 : LeafGoal L5392.plan L5392.plan.cuts[17]! (L5392.plan.leaves 0x8007d120)[2]! := by bleaf
theorem L5392.leaf_8007d120_3 : LeafGoal L5392.plan L5392.plan.cuts[17]! (L5392.plan.leaves 0x8007d120)[3]! := by bleaf
theorem L5392.leaf_8007d14c_0 : LeafGoal L5392.plan L5392.plan.cuts[18]! (L5392.plan.leaves 0x8007d14c)[0]! := by bleaf
theorem L5392.leaf_8007d14c_1 : LeafGoal L5392.plan L5392.plan.cuts[18]! (L5392.plan.leaves 0x8007d14c)[1]! := by bleaf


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

theorem L5392.leaf_8007cdbc_0 : LeafGoal L5392.plan L5392.plan.cuts[0]! (L5392.plan.leaves 0x8007cdbc)[0]! := by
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

theorem L5392.leaf_8007cdbc_1 : LeafGoal L5392.plan L5392.plan.cuts[0]! (L5392.plan.leaves 0x8007cdbc)[1]! := by eprep
theorem L5392.leaf_8007cdbc_2 : LeafGoal L5392.plan L5392.plan.cuts[0]! (L5392.plan.leaves 0x8007cdbc)[2]! := by eprep
theorem L5392.leaf_8007cdbc_3 : LeafGoal L5392.plan L5392.plan.cuts[0]! (L5392.plan.leaves 0x8007cdbc)[3]! := by eprep
theorem L5392.leaf_8007cdbc_4 : LeafGoal L5392.plan L5392.plan.cuts[0]! (L5392.plan.leaves 0x8007cdbc)[4]! := by eprep
theorem L5392.leaf_8007cdbc_8 : LeafGoal L5392.plan L5392.plan.cuts[0]! (L5392.plan.leaves 0x8007cdbc)[8]! := by eprep

theorem L5392.leaf_8007cdbc_5 : LeafGoal L5392.plan L5392.plan.cuts[0]! (L5392.plan.leaves 0x8007cdbc)[5]! := by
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

theorem L5392.leaf_8007cdbc_6 : LeafGoal L5392.plan L5392.plan.cuts[0]! (L5392.plan.leaves 0x8007cdbc)[6]! := by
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

theorem L5392.leaf_8007cdbc_7 : LeafGoal L5392.plan L5392.plan.cuts[0]! (L5392.plan.leaves 0x8007cdbc)[7]! := by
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

theorem L5392.leaf_8007cdbc_9 : LeafGoal L5392.plan L5392.plan.cuts[0]! (L5392.plan.leaves 0x8007cdbc)[9]! := by
  eprep
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso; simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · exact E_BA2 hpre hm' hso rfl rfl rfl (by decide) (by decide) rfl hc.1 hc.2 he
  · simp [bound]

theorem L5392.leaf_8007d15c_0 : LeafGoal L5392.plan L5392.plan.cuts[19]! (L5392.plan.leaves 0x8007d15c)[0]! := by
  leaf_intro
  intro m mh hA hc
  refine ⟨?_, by simp, fun m' hm' he hso => ?_⟩
  · intro o ho; simp at ho; subst ho
    simp [Oblig.holds, Sym.eval, BinOp.eval, envE, Env.setVars, entryEnv]
    exact ret_al hA.1
  dsimp only at hA hm' he hso; simp only [ExitOk] at he
  exact E_post hA hm' hso he (by decide)

end ZesuExec.Fn.BaLessThan
