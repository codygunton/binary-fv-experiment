import ZesuExec.Fn.AeLessThan.Lemmas
import ZesuExec.Vc.Tactics

/-!
# `buildAccessedEntries…lt`: cut lemmas and leaves

As `BaLessThan/Leaves.lean`. `bleaf` closes every leaf of a byte cut: the leaf's conditions
become facts about the two bytes (`bvals`), then the exit is the next byte cut (`B_next`, bytes
equal), the epilogue with the comparison's result (`B_epi`, by `lex_k`, or `lex_19` for the last
byte), or the path is infeasible (`sltu` neither `0` nor `1`).
-/

namespace ZesuExec.Fn.AeLessThan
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

theorem Ae.cut_80074980 : CutOK Ae.plan Ae.plan.cuts[0]! := by
  cut_intro; intro m mh hA; obtain ⟨rfl, hpc, hpre⟩ := hA
  exact ⟨(cut0_facts hpre).1, (cut0_facts hpre).2, hpre.1, hpc⟩

theorem Ae.cut_80074ad8 : CutOK Ae.plan Ae.plan.cuts[1]! := by bcut
theorem Ae.cut_80074af8 : CutOK Ae.plan Ae.plan.cuts[2]! := by bcut
theorem Ae.cut_80074b14 : CutOK Ae.plan Ae.plan.cuts[3]! := by bcut
theorem Ae.cut_80074b30 : CutOK Ae.plan Ae.plan.cuts[4]! := by bcut
theorem Ae.cut_80074b4c : CutOK Ae.plan Ae.plan.cuts[5]! := by bcut
theorem Ae.cut_80074b68 : CutOK Ae.plan Ae.plan.cuts[6]! := by bcut
theorem Ae.cut_80074b84 : CutOK Ae.plan Ae.plan.cuts[7]! := by bcut
theorem Ae.cut_80074ba0 : CutOK Ae.plan Ae.plan.cuts[8]! := by bcut
theorem Ae.cut_80074bbc : CutOK Ae.plan Ae.plan.cuts[9]! := by bcut
theorem Ae.cut_80074bd8 : CutOK Ae.plan Ae.plan.cuts[10]! := by bcut
theorem Ae.cut_80074bf4 : CutOK Ae.plan Ae.plan.cuts[11]! := by bcut
theorem Ae.cut_80074c10 : CutOK Ae.plan Ae.plan.cuts[12]! := by bcut
theorem Ae.cut_80074c34 : CutOK Ae.plan Ae.plan.cuts[13]! := by bcut
theorem Ae.cut_80074c60 : CutOK Ae.plan Ae.plan.cuts[14]! := by bcut
theorem Ae.cut_80074c8c : CutOK Ae.plan Ae.plan.cuts[15]! := by bcut
theorem Ae.cut_80074cb8 : CutOK Ae.plan Ae.plan.cuts[16]! := by bcut
theorem Ae.cut_80074ce4 : CutOK Ae.plan Ae.plan.cuts[17]! := by bcut
theorem Ae.cut_80074d10 : CutOK Ae.plan Ae.plan.cuts[18]! := by bcut

theorem Ae.cut_80074d20 : CutOK Ae.plan Ae.plan.cuts[19]! := by
  cut_intro; intro m mh hA
  exact ⟨(cutE_facts hA.1 hA.2.2.1).1, (cutE_facts hA.1 hA.2.2.1).2, hA.2.2.1.1, hA.2.1⟩

/-! ## Byte cuts -/

theorem Ae.leaf_80074ad8_0 : LeafGoal Ae.plan Ae.plan.cuts[1]! (Ae.plan.leaves 0x80074ad8)[0]! := by bleaf
theorem Ae.leaf_80074ad8_1 : LeafGoal Ae.plan Ae.plan.cuts[1]! (Ae.plan.leaves 0x80074ad8)[1]! := by bleaf
theorem Ae.leaf_80074ad8_2 : LeafGoal Ae.plan Ae.plan.cuts[1]! (Ae.plan.leaves 0x80074ad8)[2]! := by bleaf
theorem Ae.leaf_80074ad8_3 : LeafGoal Ae.plan Ae.plan.cuts[1]! (Ae.plan.leaves 0x80074ad8)[3]! := by bleaf
theorem Ae.leaf_80074af8_0 : LeafGoal Ae.plan Ae.plan.cuts[2]! (Ae.plan.leaves 0x80074af8)[0]! := by bleaf
theorem Ae.leaf_80074af8_1 : LeafGoal Ae.plan Ae.plan.cuts[2]! (Ae.plan.leaves 0x80074af8)[1]! := by bleaf
theorem Ae.leaf_80074af8_2 : LeafGoal Ae.plan Ae.plan.cuts[2]! (Ae.plan.leaves 0x80074af8)[2]! := by bleaf
theorem Ae.leaf_80074af8_3 : LeafGoal Ae.plan Ae.plan.cuts[2]! (Ae.plan.leaves 0x80074af8)[3]! := by bleaf
theorem Ae.leaf_80074b14_0 : LeafGoal Ae.plan Ae.plan.cuts[3]! (Ae.plan.leaves 0x80074b14)[0]! := by bleaf
theorem Ae.leaf_80074b14_1 : LeafGoal Ae.plan Ae.plan.cuts[3]! (Ae.plan.leaves 0x80074b14)[1]! := by bleaf
theorem Ae.leaf_80074b14_2 : LeafGoal Ae.plan Ae.plan.cuts[3]! (Ae.plan.leaves 0x80074b14)[2]! := by bleaf
theorem Ae.leaf_80074b14_3 : LeafGoal Ae.plan Ae.plan.cuts[3]! (Ae.plan.leaves 0x80074b14)[3]! := by bleaf
theorem Ae.leaf_80074b30_0 : LeafGoal Ae.plan Ae.plan.cuts[4]! (Ae.plan.leaves 0x80074b30)[0]! := by bleaf
theorem Ae.leaf_80074b30_1 : LeafGoal Ae.plan Ae.plan.cuts[4]! (Ae.plan.leaves 0x80074b30)[1]! := by bleaf
theorem Ae.leaf_80074b30_2 : LeafGoal Ae.plan Ae.plan.cuts[4]! (Ae.plan.leaves 0x80074b30)[2]! := by bleaf
theorem Ae.leaf_80074b30_3 : LeafGoal Ae.plan Ae.plan.cuts[4]! (Ae.plan.leaves 0x80074b30)[3]! := by bleaf
theorem Ae.leaf_80074b4c_0 : LeafGoal Ae.plan Ae.plan.cuts[5]! (Ae.plan.leaves 0x80074b4c)[0]! := by bleaf
theorem Ae.leaf_80074b4c_1 : LeafGoal Ae.plan Ae.plan.cuts[5]! (Ae.plan.leaves 0x80074b4c)[1]! := by bleaf
theorem Ae.leaf_80074b4c_2 : LeafGoal Ae.plan Ae.plan.cuts[5]! (Ae.plan.leaves 0x80074b4c)[2]! := by bleaf
theorem Ae.leaf_80074b4c_3 : LeafGoal Ae.plan Ae.plan.cuts[5]! (Ae.plan.leaves 0x80074b4c)[3]! := by bleaf
theorem Ae.leaf_80074b68_0 : LeafGoal Ae.plan Ae.plan.cuts[6]! (Ae.plan.leaves 0x80074b68)[0]! := by bleaf
theorem Ae.leaf_80074b68_1 : LeafGoal Ae.plan Ae.plan.cuts[6]! (Ae.plan.leaves 0x80074b68)[1]! := by bleaf
theorem Ae.leaf_80074b68_2 : LeafGoal Ae.plan Ae.plan.cuts[6]! (Ae.plan.leaves 0x80074b68)[2]! := by bleaf
theorem Ae.leaf_80074b68_3 : LeafGoal Ae.plan Ae.plan.cuts[6]! (Ae.plan.leaves 0x80074b68)[3]! := by bleaf
theorem Ae.leaf_80074b84_0 : LeafGoal Ae.plan Ae.plan.cuts[7]! (Ae.plan.leaves 0x80074b84)[0]! := by bleaf
theorem Ae.leaf_80074b84_1 : LeafGoal Ae.plan Ae.plan.cuts[7]! (Ae.plan.leaves 0x80074b84)[1]! := by bleaf
theorem Ae.leaf_80074b84_2 : LeafGoal Ae.plan Ae.plan.cuts[7]! (Ae.plan.leaves 0x80074b84)[2]! := by bleaf
theorem Ae.leaf_80074b84_3 : LeafGoal Ae.plan Ae.plan.cuts[7]! (Ae.plan.leaves 0x80074b84)[3]! := by bleaf
theorem Ae.leaf_80074ba0_0 : LeafGoal Ae.plan Ae.plan.cuts[8]! (Ae.plan.leaves 0x80074ba0)[0]! := by bleaf
theorem Ae.leaf_80074ba0_1 : LeafGoal Ae.plan Ae.plan.cuts[8]! (Ae.plan.leaves 0x80074ba0)[1]! := by bleaf
theorem Ae.leaf_80074ba0_2 : LeafGoal Ae.plan Ae.plan.cuts[8]! (Ae.plan.leaves 0x80074ba0)[2]! := by bleaf
theorem Ae.leaf_80074ba0_3 : LeafGoal Ae.plan Ae.plan.cuts[8]! (Ae.plan.leaves 0x80074ba0)[3]! := by bleaf
theorem Ae.leaf_80074bbc_0 : LeafGoal Ae.plan Ae.plan.cuts[9]! (Ae.plan.leaves 0x80074bbc)[0]! := by bleaf
theorem Ae.leaf_80074bbc_1 : LeafGoal Ae.plan Ae.plan.cuts[9]! (Ae.plan.leaves 0x80074bbc)[1]! := by bleaf
theorem Ae.leaf_80074bbc_2 : LeafGoal Ae.plan Ae.plan.cuts[9]! (Ae.plan.leaves 0x80074bbc)[2]! := by bleaf
theorem Ae.leaf_80074bbc_3 : LeafGoal Ae.plan Ae.plan.cuts[9]! (Ae.plan.leaves 0x80074bbc)[3]! := by bleaf
theorem Ae.leaf_80074bd8_0 : LeafGoal Ae.plan Ae.plan.cuts[10]! (Ae.plan.leaves 0x80074bd8)[0]! := by bleaf
theorem Ae.leaf_80074bd8_1 : LeafGoal Ae.plan Ae.plan.cuts[10]! (Ae.plan.leaves 0x80074bd8)[1]! := by bleaf
theorem Ae.leaf_80074bd8_2 : LeafGoal Ae.plan Ae.plan.cuts[10]! (Ae.plan.leaves 0x80074bd8)[2]! := by bleaf
theorem Ae.leaf_80074bd8_3 : LeafGoal Ae.plan Ae.plan.cuts[10]! (Ae.plan.leaves 0x80074bd8)[3]! := by bleaf
theorem Ae.leaf_80074bf4_0 : LeafGoal Ae.plan Ae.plan.cuts[11]! (Ae.plan.leaves 0x80074bf4)[0]! := by bleaf
theorem Ae.leaf_80074bf4_1 : LeafGoal Ae.plan Ae.plan.cuts[11]! (Ae.plan.leaves 0x80074bf4)[1]! := by bleaf
theorem Ae.leaf_80074bf4_2 : LeafGoal Ae.plan Ae.plan.cuts[11]! (Ae.plan.leaves 0x80074bf4)[2]! := by bleaf
theorem Ae.leaf_80074bf4_3 : LeafGoal Ae.plan Ae.plan.cuts[11]! (Ae.plan.leaves 0x80074bf4)[3]! := by bleaf
theorem Ae.leaf_80074c10_0 : LeafGoal Ae.plan Ae.plan.cuts[12]! (Ae.plan.leaves 0x80074c10)[0]! := by bleaf
theorem Ae.leaf_80074c10_1 : LeafGoal Ae.plan Ae.plan.cuts[12]! (Ae.plan.leaves 0x80074c10)[1]! := by bleaf
theorem Ae.leaf_80074c10_2 : LeafGoal Ae.plan Ae.plan.cuts[12]! (Ae.plan.leaves 0x80074c10)[2]! := by bleaf
theorem Ae.leaf_80074c10_3 : LeafGoal Ae.plan Ae.plan.cuts[12]! (Ae.plan.leaves 0x80074c10)[3]! := by bleaf
theorem Ae.leaf_80074c34_0 : LeafGoal Ae.plan Ae.plan.cuts[13]! (Ae.plan.leaves 0x80074c34)[0]! := by bleaf
theorem Ae.leaf_80074c34_1 : LeafGoal Ae.plan Ae.plan.cuts[13]! (Ae.plan.leaves 0x80074c34)[1]! := by bleaf
theorem Ae.leaf_80074c34_2 : LeafGoal Ae.plan Ae.plan.cuts[13]! (Ae.plan.leaves 0x80074c34)[2]! := by bleaf
theorem Ae.leaf_80074c34_3 : LeafGoal Ae.plan Ae.plan.cuts[13]! (Ae.plan.leaves 0x80074c34)[3]! := by bleaf
theorem Ae.leaf_80074c60_0 : LeafGoal Ae.plan Ae.plan.cuts[14]! (Ae.plan.leaves 0x80074c60)[0]! := by bleaf
theorem Ae.leaf_80074c60_1 : LeafGoal Ae.plan Ae.plan.cuts[14]! (Ae.plan.leaves 0x80074c60)[1]! := by bleaf
theorem Ae.leaf_80074c60_2 : LeafGoal Ae.plan Ae.plan.cuts[14]! (Ae.plan.leaves 0x80074c60)[2]! := by bleaf
theorem Ae.leaf_80074c60_3 : LeafGoal Ae.plan Ae.plan.cuts[14]! (Ae.plan.leaves 0x80074c60)[3]! := by bleaf
theorem Ae.leaf_80074c8c_0 : LeafGoal Ae.plan Ae.plan.cuts[15]! (Ae.plan.leaves 0x80074c8c)[0]! := by bleaf
theorem Ae.leaf_80074c8c_1 : LeafGoal Ae.plan Ae.plan.cuts[15]! (Ae.plan.leaves 0x80074c8c)[1]! := by bleaf
theorem Ae.leaf_80074c8c_2 : LeafGoal Ae.plan Ae.plan.cuts[15]! (Ae.plan.leaves 0x80074c8c)[2]! := by bleaf
theorem Ae.leaf_80074c8c_3 : LeafGoal Ae.plan Ae.plan.cuts[15]! (Ae.plan.leaves 0x80074c8c)[3]! := by bleaf
theorem Ae.leaf_80074cb8_0 : LeafGoal Ae.plan Ae.plan.cuts[16]! (Ae.plan.leaves 0x80074cb8)[0]! := by bleaf
theorem Ae.leaf_80074cb8_1 : LeafGoal Ae.plan Ae.plan.cuts[16]! (Ae.plan.leaves 0x80074cb8)[1]! := by bleaf
theorem Ae.leaf_80074cb8_2 : LeafGoal Ae.plan Ae.plan.cuts[16]! (Ae.plan.leaves 0x80074cb8)[2]! := by bleaf
theorem Ae.leaf_80074cb8_3 : LeafGoal Ae.plan Ae.plan.cuts[16]! (Ae.plan.leaves 0x80074cb8)[3]! := by bleaf
theorem Ae.leaf_80074ce4_0 : LeafGoal Ae.plan Ae.plan.cuts[17]! (Ae.plan.leaves 0x80074ce4)[0]! := by bleaf
theorem Ae.leaf_80074ce4_1 : LeafGoal Ae.plan Ae.plan.cuts[17]! (Ae.plan.leaves 0x80074ce4)[1]! := by bleaf
theorem Ae.leaf_80074ce4_2 : LeafGoal Ae.plan Ae.plan.cuts[17]! (Ae.plan.leaves 0x80074ce4)[2]! := by bleaf
theorem Ae.leaf_80074ce4_3 : LeafGoal Ae.plan Ae.plan.cuts[17]! (Ae.plan.leaves 0x80074ce4)[3]! := by bleaf
theorem Ae.leaf_80074d10_0 : LeafGoal Ae.plan Ae.plan.cuts[18]! (Ae.plan.leaves 0x80074d10)[0]! := by bleaf
theorem Ae.leaf_80074d10_1 : LeafGoal Ae.plan Ae.plan.cuts[18]! (Ae.plan.leaves 0x80074d10)[1]! := by bleaf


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

theorem Ae.leaf_80074980_0 : LeafGoal Ae.plan Ae.plan.cuts[0]! (Ae.plan.leaves 0x80074980)[0]! := by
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

theorem Ae.leaf_80074980_1 : LeafGoal Ae.plan Ae.plan.cuts[0]! (Ae.plan.leaves 0x80074980)[1]! := by eprep
theorem Ae.leaf_80074980_2 : LeafGoal Ae.plan Ae.plan.cuts[0]! (Ae.plan.leaves 0x80074980)[2]! := by eprep
theorem Ae.leaf_80074980_3 : LeafGoal Ae.plan Ae.plan.cuts[0]! (Ae.plan.leaves 0x80074980)[3]! := by eprep
theorem Ae.leaf_80074980_4 : LeafGoal Ae.plan Ae.plan.cuts[0]! (Ae.plan.leaves 0x80074980)[4]! := by eprep
theorem Ae.leaf_80074980_8 : LeafGoal Ae.plan Ae.plan.cuts[0]! (Ae.plan.leaves 0x80074980)[8]! := by eprep

theorem Ae.leaf_80074980_5 : LeafGoal Ae.plan Ae.plan.cuts[0]! (Ae.plan.leaves 0x80074980)[5]! := by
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

theorem Ae.leaf_80074980_6 : LeafGoal Ae.plan Ae.plan.cuts[0]! (Ae.plan.leaves 0x80074980)[6]! := by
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

theorem Ae.leaf_80074980_7 : LeafGoal Ae.plan Ae.plan.cuts[0]! (Ae.plan.leaves 0x80074980)[7]! := by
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

theorem Ae.leaf_80074980_9 : LeafGoal Ae.plan Ae.plan.cuts[0]! (Ae.plan.leaves 0x80074980)[9]! := by
  eprep
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso; simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · exact E_BA2 hpre hm' hso rfl rfl rfl (by decide) (by decide) rfl hc.1 hc.2 he
  · simp [bound]

theorem Ae.leaf_80074d20_0 : LeafGoal Ae.plan Ae.plan.cuts[19]! (Ae.plan.leaves 0x80074d20)[0]! := by
  leaf_intro
  intro m mh hA hc
  refine ⟨?_, by simp, fun m' hm' he hso => ?_⟩
  · intro o ho; simp at ho; subst ho
    simp [Oblig.holds, Sym.eval, BinOp.eval, envE, Env.setVars, entryEnv]
    exact ret_al hA.1
  dsimp only at hA hm' he hso; simp only [ExitOk] at he
  exact E_post hA hm' hso he (by decide)

end ZesuExec.Fn.AeLessThan
