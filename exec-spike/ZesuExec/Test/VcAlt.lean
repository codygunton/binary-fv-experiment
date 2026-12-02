import ZesuExec.Vc.AssembleW
import ZesuExec.Sym.Tactic
import ZesuExec.Image.Names
import ZesuExec.Platform

/-!
# Alt cuts (S28-engine-2)

The toy loop of `ZesuExec.Test.Vc` with two cuts at the loop head `L`: alt `0` (`c1`, `a0` a
variable in `[2, 3]`, the run takes the loop edge or the exit) and alt `1` (`c2`, `a0 = 1` as a
literal in its start state, the run only returns). The entry enters alt `0`; the loop edge of
alt `0` enters alt `0` (`a0 = 3`) or alt `1` (`a0 = 2`). The query `zesu_auto` (programme plan
S38.2) closes the infeasible exit of alt `0` and the return of alt `1` (`Alt.leaf_4_a1_0`) and
adds nothing; with their generated text (`by leaf_diag`) and the rest by hand
`zesu_assemble Alt` yields `Alt.reach`. Negatives: two cuts with the same (pc, alt); a leaf
theorem with the alt-0 leaves for the alt-1 cut; the alt-0 run theorem as `run_<pc>_a1`; alt
cuts in a `PlanW`.
-/

namespace ZesuExec.Test.VcAltTest
open ZesuExec ZesuExec.Sym ZesuExec.Vc

/-- `li a0,3; L: addi a0,a0,-1; bnez a0,L; ret` at `romAddr+0x0`. -/
def toyImage : Image := ⟨[⟨plat% romAddr, [0x00300513, 0xfff50513, 0xfe051ee3, 0x00008067]⟩], []⟩

def retAddr : Word := plat% romAddr + 0x100

/-- Every register a variable. -/
def S0 : SState where
  regs := (List.range 32).map fun i => if i = 0 then .lit 0 else .var i
  mem := []
  known := []
  regions := []
  steps := 0

/-- `S0` with `a0 = 1`. -/
def S1 : SState where
  regs := (List.range 32).map fun i => if i = 0 then .lit 0 else if i = 10 then .lit 1 else .var i
  mem := []
  known := []
  regions := []
  steps := 0

def envOf (m : Machine) : Env where
  vars := fun i => m.reg ⟨i % 32, Nat.mod_lt _ (by decide)⟩
  regions := []
  mem0 := fun _ _ => 0

def c0 : Cut Unit where
  pc := plat% romAddr
  S := S0
  A := fun _ m => m.pc.toNat = plat% romAddr ∧ m.reg 1 = retAddr
  env := fun _ m => envOf m
  budget := fun _ _ => 8

def c1 : Cut Unit where
  pc := plat% romAddr + 0x4
  S := S0
  A := fun _ m => m.pc.toNat = plat% romAddr + 0x4 ∧ m.reg 1 = retAddr ∧
    2 ≤ (m.reg 10).toNat ∧ (m.reg 10).toNat ≤ 3
  env := fun _ m => envOf m
  budget := fun _ m => 2 * (m.reg 10).toNat + 1

def c2 : Cut Unit where
  pc := plat% romAddr + 0x4
  S := S1
  A := fun _ m => m.pc.toNat = plat% romAddr + 0x4 ∧ m.reg 1 = retAddr ∧ m.reg 10 = 1
  env := fun _ m => envOf m
  budget := fun _ _ => 3
  alt := 1

def cuts : List (Cut Unit) := [c0, c1, c2]

sym_run run0 := run toyImage (cuts.map (·.pc)) 20 plat% romAddr S0
sym_run run1 := run toyImage (cuts.map (·.pc)) 20 plat% romAddr + 0x4 S0
sym_run run2 := run toyImage (cuts.map (·.pc)) 20 plat% romAddr + 0x4 S1

def altPlan : Plan Unit toyImage where
  cuts := cuts
  fuel := 20
  leaves := fun pc =>
    if pc = plat% romAddr then run0_leaves else if pc = plat% romAddr + 0x4 then run1_leaves else []
  leavesAlt := fun pc k => if pc = plat% romAddr + 0x4 ∧ k = 1 then run2_leaves else []
  callee := fun _ => none
  Post := fun _ m => m.reg 10 = 0

/--
info: ZesuExec.Test.VcAltTest.Alt: 3 cut points
  0x80000000: 1 leaves
  0x80000004: 2 leaves
  0x80000004 alt 1: 1 leaves
-/
#guard_msgs in
zesu_plan Alt := altPlan

theorem S_wf (m : Machine) (S : SState) (hS : S.regions = []) : Env.WF (envOf m) S where
  len := by simp [hS, envOf]
  disjoint := by intro r r' j j' _ hj; simp [Env.size, envOf] at hj
  size := by intro r R s h; simp [hS] at h
  align := by intro r R h; simp [hS] at h
  range := by intro r R h; simp [hS] at h

theorem S0_match (m : Machine) : Match (envOf m) S0 m where
  regsLen := rfl
  regs := by
    intro ⟨i, hi⟩
    by_cases h0 : i = 0
    · subst h0; simp [SState.reg, Sym.eval, Machine.reg]
    · simp [SState.reg, S0, h0, hi, Sym.eval, envOf, Nat.mod_eq_of_lt hi]
  mem := by intro r j hr; simp [S0] at hr
  known := by simp [S0]

theorem S1_match (m : Machine) (h10 : m.reg 10 = 1) : Match (envOf m) S1 m where
  regsLen := rfl
  regs := by
    intro ⟨i, hi⟩
    by_cases h0 : i = 0
    · subst h0; simp [SState.reg, Sym.eval, Machine.reg]
    · by_cases h1 : i = 10
      · subst h1; simp [SState.reg, S1, Sym.eval]; exact h10.symm
      · simp [SState.reg, S1, h0, h1, hi, Sym.eval, envOf, Nat.mod_eq_of_lt hi]
  mem := by intro r j hr; simp [S1] at hr
  known := by simp [S1]

theorem toy_ro (m : Machine) : RodataLoaded toyImage m := by
  intro a b h; simp [Image.rodataByte?, toyImage] at h

theorem Alt.cut_0 : CutOK Alt.plan Alt.plan.cuts[0]! := by
  show CutOK Alt.plan c0
  intro _ m hA
  exact ⟨S_wf m S0 rfl, S0_match m, toy_ro m, hA.1⟩

theorem Alt.cut_4 : CutOK Alt.plan Alt.plan.cuts[1]! := by
  show CutOK Alt.plan c1
  intro _ m hA
  exact ⟨S_wf m S0 rfl, S0_match m, toy_ro m, hA.1⟩

theorem Alt.cut_4_a1 : CutOK Alt.plan Alt.plan.cuts[2]! := by
  show CutOK Alt.plan c2
  intro _ m hA
  exact ⟨S_wf m S1 rfl, S1_match m hA.2.2, toy_ro m, hA.1⟩

theorem Alt.leaf_0_0 :
    LeafGoal Alt.plan Alt.plan.cuts[0]! ((Alt.plan.leaves plat% romAddr)[0]!) := by
  show LeafGoal Alt.plan c0 (run0_leaves[0]!)
  intro g m hA _
  obtain ⟨_, h1⟩ := hA
  refine ⟨by simp [run0_leaves], by simp [run0_leaves, c0, S0], fun m' hm' he _ => ?_⟩
  have r1 : m'.reg 1 = m.reg 1 := (hm'.regs 1).symm
  have r10 : m'.reg 10 = 3 := (hm'.regs 10).symm
  refine ⟨c1, by simp [Alt.plan, altPlan, cuts], he, ⟨he, r1.trans h1, ?_⟩, ?_⟩ <;>
    simp [c1, c0, S0, run0_leaves, r10]

/-- The loop edge of the alt-0 cut enters alt 0 again (`a0 = 3`) or alt 1 (`a0 = 2`). -/
theorem Alt.leaf_4_0 :
    LeafGoal Alt.plan Alt.plan.cuts[1]! ((Alt.plan.leaves plat% romAddr + 0x4)[0]!) := by
  show LeafGoal Alt.plan c1 (run1_leaves[0]!)
  intro g m hA _
  obtain ⟨_, h1, hlo, hhi⟩ := hA
  have hs : run1_leaves[0]!.S.steps - c1.S.steps = 2 := rfl
  have he0 : run1_leaves[0]!.exit = .at plat% romAddr + 0x4 := rfl
  rw [hs, he0]
  refine ⟨by simp [run1_leaves], by simp [c1]; omega, fun m' hm' he _ => ?_⟩
  have r1 : (Sym.var 1).eval (c1.env g m) = m'.reg 1 := hm'.regs 1
  have r10 : (Sym.bin .add (.var 10) (.lit 18446744073709551615)).eval (c1.env g m) = m'.reg 10 :=
    hm'.regs 10
  simp [Sym.eval, BinOp.eval, envOf, c1] at r1 r10
  by_cases h3 : (m.reg 10).toNat = 3
  · refine ⟨c1, by simp [Alt.plan, altPlan, cuts], he, ⟨he, r1 ▸ h1, ?_, ?_⟩, ?_⟩ <;>
      simp only [c1, ← r10] <;> bv_omega
  · refine ⟨c2, by simp [Alt.plan, altPlan, cuts], he, ⟨he, r1 ▸ h1, ?_⟩, ?_⟩ <;>
      simp only [c1, c2, ← r10] <;> bv_omega

/-! The query (programme plan S38.2) closes the two items without a theorem and adds no
theorem (it records its attempts, so `zesu_assemble` counts them `auto`); then their generated
text. -/

/--
info: ZesuExec.Test.VcAltTest.Alt: zesu_auto would close 2 of 2 items
  closed ZesuExec.Test.VcAltTest.Alt.leaf_4_1 by leaf_diag
  closed ZesuExec.Test.VcAltTest.Alt.leaf_4_a1_0 by leaf_diag
-/
#guard_msgs in
zesu_auto Alt

run_cmd do
  for n in [`ZesuExec.Test.VcAltTest.Alt.leaf_4_1,
      `ZesuExec.Test.VcAltTest.Alt.leaf_4_a1_0] do
    if (← Lean.getEnv).contains n then throwError "the query zesu_auto added {n}"

theorem Alt.leaf_4_1 :
    LeafGoal Alt.plan Alt.plan.cuts[1]! ((Alt.plan.leaves plat% romAddr + 0x4)[1]!) := by
  leaf_diag

theorem Alt.leaf_4_a1_0 :
    LeafGoal Alt.plan Alt.plan.cuts[2]! ((Alt.plan.leavesAlt (plat% romAddr + 0x4) 1)[0]!) := by
  leaf_diag

/--
info: ZesuExec.Test.VcAltTest.Alt: 7 items, 2 auto, 5 manual, 0 open
-/
#guard_msgs in
zesu_assemble Alt

/-- info: 'ZesuExec.Test.VcAltTest.Alt.reach' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Alt.reach

/-- `Alt.reach` at the entry cut as a `Spec`. -/
example : Spec toyImage plat% romAddr 8 (fun m => m.reg 1 = retAddr) (fun _ m' => m'.reg 10 = 0) :=
  fun m hpc h1 => Alt.reach c0 (by simp [Alt.plan, altPlan, cuts]) () m ⟨hpc, h1⟩

/-! Two cuts with the same pc and alt are refused. -/

/-- error: zesu_plan: two cut points at 0x80000004 with alt 1 -/
#guard_msgs in
zesu_plan AltDup := { altPlan with cuts := [c0, c1, c2, c2] }

/-! A leaf theorem stating the alt-0 leaf list for the alt-1 cut is refused by `zesu_assemble`. -/

/--
info: ZesuExec.Test.VcAltTest.Alt2: 3 cut points
  0x80000000: 1 leaves
  0x80000004: 2 leaves
  0x80000004 alt 1: 1 leaves
-/
#guard_msgs in
zesu_plan Alt2 := altPlan

theorem Alt2.leaf_4_a1_0 :
    LeafGoal Alt2.plan Alt2.plan.cuts[2]! ((Alt2.plan.leaves plat% romAddr + 0x4)[0]!) := by
  show LeafGoal Alt2.plan c2 (run1_leaves[0]!)
  intro g m hA hc
  have hne := hc _ (List.mem_singleton_self _)
  simp [SBool.eval, Sym.eval, BinOp.eval, envOf, c2, hA.2.2] at hne

/--
error: zesu_assemble: ZesuExec.Test.VcAltTest.Alt2.leaf_4_a1_0 does not state `ZesuExec.Vc.LeafGoal _root_.ZesuExec.Test.VcAltTest.Alt2.plan (_root_.ZesuExec.Test.VcAltTest.Alt2.plan.cuts[2]!) ((_root_.ZesuExec.Test.VcAltTest.Alt2.plan.leavesAlt 2147483652 1)[0]!)`
-/
#guard_msgs in
zesu_assemble Alt2

/-! The run theorem of an alt cut is `F.run_<pc>_a<k>`. -/

/--
info: ZesuExec.Test.VcAltTest.Alt3: 3 cut points
  0x80000000: 1 leaves
  0x80000004: 2 leaves
  0x80000004 alt 1: 1 leaves
-/
#guard_msgs in
zesu_plan Alt3 := altPlan

theorem Alt3.run_0 :
    run toyImage (cuts.map (·.pc)) 20 plat% romAddr S0 = some run0_leaves := run0
theorem Alt3.run_4 :
    run toyImage (cuts.map (·.pc)) 20 plat% romAddr + 0x4 S0 = some run1_leaves := run1
theorem Alt3.run_4_a1 :
    run toyImage (cuts.map (·.pc)) 20 plat% romAddr + 0x4 S1 = some run2_leaves := run2

/--
info: ZesuExec.Test.VcAltTest.Alt3: 7 items, 0 auto, 0 manual, 7 open
-/
#guard_msgs in
zesu_assemble Alt3

/-! The alt-0 run theorem stated for the alt-1 cut is refused. -/

/--
info: ZesuExec.Test.VcAltTest.Alt4: 3 cut points
  0x80000000: 1 leaves
  0x80000004: 2 leaves
  0x80000004 alt 1: 1 leaves
-/
#guard_msgs in
zesu_plan Alt4 := altPlan

theorem Alt4.run_4_a1 :
    run toyImage (cuts.map (·.pc)) 20 plat% romAddr + 0x4 S0 = some run1_leaves := run1

/--
error: zesu_assemble: ZesuExec.Test.VcAltTest.Alt4.run_4_a1 does not state the run equation of the cut at 0x80000004 with alt 1 (same function, arguments and leaves)
-/
#guard_msgs in
zesu_assemble Alt4

/-! A `PlanW` has no alt cuts. -/

/--
error: zesu: ZesuExec.Test.VcAltTest.AltW.plan is a PlanW, which has no alt cuts; the cut at 0x80000004 has alt 1 (alt cuts need a Plan)
-/
#guard_msgs in
zesu_planw AltW := ({ toPlan := altPlan, sums := fun _ => none, wleaves := fun _ => [] } :
  PlanW Unit toyImage)

end ZesuExec.Test.VcAltTest
