import ZesuExec.Fn.Alloc.AllocVc
import ZesuExec.Image.Names

/-! # `alloc`: the 26 entry leaves (size-class search), by `leafE` -/

namespace ZesuExec.Fn.Alloc
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

/-- The size class an entry leaf computes, under its conditions on `len` (`sizeClassOfBytes`
unfolded to the interval the conditions fix), and the alignment test of its last condition. -/
macro "sc_tac" : tactic => `(tactic| (unfold sizeClassOfBytes; repeat' split) <;> omega)

set_option hygiene false in
macro "cls_sem" : tactic => `(tactic| (
  intro g hpre hc
  have hx := hpre.2.2.1
  have ha := hpre.2.2.2.1
  simp only [SState.reg, List.getD_cons_succ, List.getD_cons_zero, Nat.reduceEqDiff, ↓reduceIte,
    List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, SBool.eval, Sym.eval,
    BinOp.eval, envOf_vars, Fin.reduceOfNat, Fin.isValue, BitVec.ult, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, BitVec.toNat_ofNat] at hc ⊢
  unfold scOf alOf lenOf
  rw [and63 ha] at hc
  generalize g.m.reg 12 = y at *
  generalize g.m.reg 11 = x at *
  generalize hX : x.toNat = X at *
  have hsl := sc_le X
  try (split <;> rename_i hs <;> simp only [hs, ↓reduceIte] at hc)
  all_goals simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, BitVec.reduceXOr,
    BitVec.reduceSub, BitVec.ofNat_eq_ofNat] at *
  all_goals refine ⟨?_, ?_, ?_⟩
  all_goals first
    | (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, Nat.reduceMod]
       rw [Nat.mod_eq_of_lt (by omega)]; sc_tac)
    | (intro h1 h2; first | exact h1.elim | (
        have hy : y = 4#64 := BitVec.eq_of_toNat_eq (by simp [h2])
        subst hy
        simp only [BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reduceMod] at hc
        sc_tac))))

theorem AllocF.leaf_0_0 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[0]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1ec) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_1 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[1]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1e8) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_2 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[2]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1e8) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_3 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[3]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1ec) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_4 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[4]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1e8) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_5 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[5]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1ec) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_6 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[6]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1e8) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_7 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[7]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1ec) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_8 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[8]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1e8) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_9 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[9]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1ec) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_10 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[10]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1e8) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_11 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[11]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1ec) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_12 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[12]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1e8) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_13 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[13]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1ec) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_14 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[14]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1e8) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_15 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[15]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1ec) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_16 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[16]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1e8) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_17 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[17]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1ec) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_18 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[18]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1e8) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_19 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[19]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1ec) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_20 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[20]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1e8) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_21 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[21]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1ec) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_22 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[22]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1e8) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_23 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[23]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1ec) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_24 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[24]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1e8) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

theorem AllocF.leaf_0_25 :
    LeafGoal AllocF.plan AllocF.plan.cuts[0]! (AllocF.plan.leaves addr% AllocF)[25]! := by
  leaf_intro
  refine leafE (pcJ := addr% AllocF + 0x1ec) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  cls_sem

end ZesuExec.Fn.Alloc
