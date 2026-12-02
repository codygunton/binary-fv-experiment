import ZesuExec.Vc.Assemble
import ZesuExec.Sym.Tactic
import ZesuExec.Vc.Legacy
import ZesuExec.Axioms
import ZesuExec.Image.Names
import ZesuExec.Platform

/-!
# Obligation framework tests (programme plan S2 step 6)

A toy function from four words: `li a0,3; L: addi a0,a0,-1; bnez a0,L; ret`. Cut points at the
entry and at the loop head `L`; three leaves. The query `zesu_auto` (programme plan S38.2), run
after the hand-written items, closes the return leaf of `L` (obligation, budget and
postcondition, programme plan S11) and adds nothing; with that leaf's generated text
(`by leaf_diag`) `zesu_assemble Toy` yields `Toy.reach`; a copy `Toy2` of the plan without the theorem for leaf 1
of `L` yields `Toy2.Open` with exactly that field. Last, the legacy table's theorem names exist.
-/

namespace ZesuExec.Test.VcTest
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
    1 ≤ (m.reg 10).toNat ∧ (m.reg 10).toNat ≤ 3
  env := fun _ m => envOf m
  budget := fun _ m => 2 * (m.reg 10).toNat + 1

theorem S0_wf (m : Machine) : Env.WF (envOf m) S0 where
  len := rfl
  disjoint := by intro r r' j j' _ hj; simp [Env.size, envOf] at hj
  size := by intro r R s h; simp [S0] at h
  align := by intro r R h; simp [S0] at h
  range := by intro r R h; simp [S0] at h

theorem S0_match (m : Machine) : Match (envOf m) S0 m where
  regsLen := rfl
  regs := by
    intro ⟨i, hi⟩
    by_cases h0 : i = 0
    · subst h0; simp [SState.reg, Sym.eval, Machine.reg]
    · simp [SState.reg, S0, h0, hi, Sym.eval, envOf, Nat.mod_eq_of_lt hi]
  mem := by intro r j hr; simp [S0] at hr
  known := by simp [S0]

theorem toy_ro (m : Machine) : RodataLoaded toyImage m := by
  intro a b h; simp [Image.rodataByte?, toyImage] at h

def cuts : List (Cut Unit) := [c0, c1]

sym_run run0 := run toyImage (cuts.map (·.pc)) 20 plat% romAddr S0
sym_run run1 := run toyImage (cuts.map (·.pc)) 20 plat% romAddr + 0x4 S0

def toyPlan : Plan Unit toyImage where
  cuts := cuts
  fuel := 20
  leaves := fun pc =>
    if pc = plat% romAddr then run0_leaves else if pc = plat% romAddr + 0x4 then run1_leaves else []
  callee := fun _ => none
  Post := fun _ m => m.reg 10 = 0

/--
info: ZesuExec.Test.VcTest.Toy: 2 cut points
  0x80000000: 1 leaves
  0x80000004: 2 leaves
-/
#guard_msgs in
zesu_plan Toy := toyPlan

theorem Toy.cut_0 : CutOK Toy.plan Toy.plan.cuts[0]! := by
  show CutOK Toy.plan c0
  intro _ m hA
  exact ⟨S0_wf m, S0_match m, toy_ro m, hA.1⟩

theorem Toy.cut_4 : CutOK Toy.plan Toy.plan.cuts[1]! := by
  show CutOK Toy.plan c1
  intro _ m hA
  exact ⟨S0_wf m, S0_match m, toy_ro m, hA.1⟩

theorem Toy.leaf_0_0 :
    LeafGoal Toy.plan Toy.plan.cuts[0]! ((Toy.plan.leaves plat% romAddr)[0]!) := by
  show LeafGoal Toy.plan c0 (run0_leaves[0]!)
  intro g m hA _
  obtain ⟨_, h1⟩ := hA
  refine ⟨by simp [run0_leaves], by simp [run0_leaves, c0, S0], fun m' hm' he _ => ?_⟩
  have r1 : m'.reg 1 = m.reg 1 := (hm'.regs 1).symm
  have r10 : m'.reg 10 = 3 := (hm'.regs 10).symm
  refine ⟨c1, by simp [Toy.plan, toyPlan, cuts], he, ⟨he, r1.trans h1, ?_⟩, ?_⟩ <;>
    simp [c1, c0, S0, run0_leaves, r10]

theorem Toy.leaf_4_0 :
    LeafGoal Toy.plan Toy.plan.cuts[1]! ((Toy.plan.leaves plat% romAddr + 0x4)[0]!) := by
  show LeafGoal Toy.plan c1 (run1_leaves[0]!)
  intro g m hA hc
  obtain ⟨_, h1, hlo, hhi⟩ := hA
  have hne := hc _ (List.mem_singleton_self _)
  simp [SBool.eval, Sym.eval, BinOp.eval, envOf, c1] at hne
  have hs : run1_leaves[0]!.S.steps - c1.S.steps = 2 := rfl
  have he0 : run1_leaves[0]!.exit = .at plat% romAddr + 0x4 := rfl
  rw [hs, he0]
  refine ⟨by simp [run1_leaves], by simp [c1]; omega, fun m' hm' he _ => ?_⟩
  have r1 : (Sym.var 1).eval (c1.env g m) = m'.reg 1 := hm'.regs 1
  have r10 : (Sym.bin .add (.var 10) (.lit 18446744073709551615)).eval (c1.env g m) = m'.reg 10 :=
    hm'.regs 10
  simp [Sym.eval, BinOp.eval, envOf, c1] at r1 r10
  refine ⟨c1, by simp [Toy.plan, toyPlan, cuts], he, ⟨he, r1 ▸ h1, ?_, ?_⟩, ?_⟩ <;>
    simp only [c1, ← r10] <;> bv_omega

/-! The query (programme plan S38.2) tries the one item without a theorem and adds no theorem;
it records its attempt, so `zesu_assemble` in the same file counts the item `auto`. -/

/--
info: ZesuExec.Test.VcTest.Toy: zesu_auto would close 1 of 1 items
  closed ZesuExec.Test.VcTest.Toy.leaf_4_1 by leaf_diag
-/
#guard_msgs in
zesu_auto Toy

/-- The text `zmap autoleaves` generates for it. -/
theorem Toy.leaf_4_1 :
    LeafGoal Toy.plan Toy.plan.cuts[1]! ((Toy.plan.leaves plat% romAddr + 0x4)[1]!) := by
  leaf_diag

/--
info: ZesuExec.Test.VcTest.Toy: 5 items, 1 auto, 4 manual, 0 open
-/
#guard_msgs in
zesu_assemble Toy

/-- info: 'ZesuExec.Test.VcTest.Toy.reach' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Toy.reach

/-! The same plan with the leaf `romAddr+0x4 [1]` left unproved: `Toy2.Open` has that one field. -/

/--
info: ZesuExec.Test.VcTest.Toy2: 2 cut points
  0x80000000: 1 leaves
  0x80000004: 2 leaves
-/
#guard_msgs in
zesu_plan Toy2 := toyPlan

theorem Toy2.cut_0 : CutOK Toy2.plan Toy2.plan.cuts[0]! := Toy.cut_0
theorem Toy2.cut_4 : CutOK Toy2.plan Toy2.plan.cuts[1]! := Toy.cut_4
theorem Toy2.leaf_0_0 :
    LeafGoal Toy2.plan Toy2.plan.cuts[0]! ((Toy2.plan.leaves plat% romAddr)[0]!) := Toy.leaf_0_0
theorem Toy2.leaf_4_0 :
    LeafGoal Toy2.plan Toy2.plan.cuts[1]! ((Toy2.plan.leaves plat% romAddr + 0x4)[0]!) := Toy.leaf_4_0

/--
info: ZesuExec.Test.VcTest.Toy2: 5 items, 0 auto, 4 manual, 1 open
-/
#guard_msgs in
zesu_assemble Toy2

/--
info: structure ZesuExec.Test.VcTest.Toy2.Open : Prop
number of parameters: 0
fields:
  ZesuExec.Test.VcTest.Toy2.Open.leaf_4_1 : LeafGoal Toy2.plan Toy2.plan.cuts[1]! (Toy2.plan.leaves 2147483652)[1]!
constructor:
  ZesuExec.Test.VcTest.Toy2.Open.mk
    (leaf_4_1 : LeafGoal Toy2.plan Toy2.plan.cuts[1]! (Toy2.plan.leaves 2147483652)[1]!) : Toy2.Open
-/
#guard_msgs in
#print Toy2.Open

/-! The same plan with its run equations given as theorems `Toy3.run_<pc>`: `zesu_assemble`
uses them for `hruns` instead of re-evaluating the runs; a theorem that states another run is
refused with the cut named. -/

/--
info: ZesuExec.Test.VcTest.Toy3: 2 cut points
  0x80000000: 1 leaves
  0x80000004: 2 leaves
-/
#guard_msgs in
zesu_plan Toy3 := toyPlan

theorem Toy3.run_0 :
    run toyImage (cuts.map (·.pc)) 20 plat% romAddr S0 = some run0_leaves := run0
theorem Toy3.run_4 :
    run toyImage (cuts.map (·.pc)) 20 plat% romAddr + 0x4 S0 = some run1_leaves := run1

/--
info: ZesuExec.Test.VcTest.Toy3: 5 items, 0 auto, 0 manual, 5 open
-/
#guard_msgs in
zesu_assemble Toy3

-- A run theorem for the wrong cut.
/--
info: ZesuExec.Test.VcTest.Toy4: 2 cut points
  0x80000000: 1 leaves
  0x80000004: 2 leaves
-/
#guard_msgs in
zesu_plan Toy4 := toyPlan

theorem Toy4.run_0 :
    run toyImage (cuts.map (·.pc)) 20 plat% romAddr + 0x4 S0 = some run1_leaves := run1

/--
error: zesu_assemble: ZesuExec.Test.VcTest.Toy4.run_0 does not state the run equation of the cut at 0x80000000 (same function, arguments and leaves)
-/
#guard_msgs in
zesu_assemble Toy4

/-- `Toy.reach` at the entry cut as a `Spec`. -/
example : Spec toyImage plat% romAddr 8 (fun m => m.reg 1 = retAddr) (fun _ m' => m'.reg 10 = 0) :=
  fun m hpc h1 => Toy.reach c0 (by simp [Toy.plan, toyPlan, cuts]) () m ⟨hpc, h1⟩

/-- Toy2 has `reach_from` and no `reach`. -/
example : ∀ c ∈ Toy2.plan.cuts, ∀ g m, c.A g m → Reaches toyImage (c.budget g m) (Toy2.plan.Post g) m :=
  Toy2.reach_from ⟨Toy.leaf_4_1⟩

run_cmd do
  if (← Lean.getEnv).contains `ZesuExec.Test.VcTest.Toy2.reach then throwError "Toy2.reach exists"
  for l in legacyFns do
    for n in [l.spec, l.sail] ++ l.compliance.toList do
      unless (← Lean.getEnv).contains n do throwError "legacy: {n} missing"

/-! A tail call: `j memcpy` at `romAddr+0x0` (`jal x0, 0xe06c0`). The run stops at the `memcpy`
entry; the plan's `tail` names `Callee.memcpy` there, so the leaf goal asks for `MemcpyPre` at
the jump and `Post` of every `memcpy` result. -/

def tailImage : Image := ⟨[⟨plat% romAddr, [0x6c0e006f]⟩], []⟩

def ct : Cut Unit where
  pc := plat% romAddr
  S := S0
  A := fun _ m => m.pc.toNat = plat% romAddr ∧ MemcpyPre m
  env := fun _ m => envOf m
  budget := fun _ _ => 4

sym_run runT := run tailImage [plat% romAddr] 20 plat% romAddr S0

def tailPlan : Plan Unit tailImage where
  cuts := [ct]
  fuel := 20
  leaves := fun pc => if pc = plat% romAddr then runT_leaves else []
  callee := fun _ => none
  Post := fun _ m => m.pc = (m.reg 1 &&& ~~~(1 : Word))
  tail := fun pc => if pc = Layout.memcpyEntry then some (Callee.memcpy Unit tailImage) else none

/--
info: ZesuExec.Test.VcTest.Tail: 1 cut points
  0x80000000: 1 leaves
-/
#guard_msgs in
zesu_plan Tail := tailPlan

theorem Tail.cut_0 : CutOK Tail.plan Tail.plan.cuts[0]! := by
  show CutOK Tail.plan ct
  intro _ m hA
  exact ⟨S0_wf m, S0_match m, fun a b h => by simp [Image.rodataByte?, tailImage] at h, hA.1⟩

theorem Tail.leaf_0_0 :
    LeafGoal Tail.plan Tail.plan.cuts[0]! ((Tail.plan.leaves plat% romAddr)[0]!) := by
  show LeafGoal Tail.plan ct (runT_leaves[0]!)
  intro g m hA _
  obtain ⟨_, hpre⟩ := hA
  have he0 : runT_leaves[0]!.exit = .at Layout.memcpyEntry := rfl
  have hs : runT_leaves[0]!.S.steps - ct.S.steps = 1 := rfl
  rw [he0, hs]
  refine ⟨by simp [runT_leaves], by simp [ct], fun m' hm' he hso => ?_⟩
  have hr : ∀ i : Fin 32, m'.reg i = m.reg i := fun i => by
    rw [← hm'.regs i, show runT_leaves[0]!.S.reg i.val = S0.reg i.val from rfl]
    exact (S0_match m).regs i
  have hmem : m'.mem = m.mem := funext fun a => hso a fun ⟨r, R, j, h, _⟩ => by
    simp [ct, S0] at h
  have hd : ziskMemcpyDomain m' = true := by
    have : ziskMemcpyDomain m' = ziskMemcpyDomain m := by simp only [ziskMemcpyDomain, hr, hmem]
    rw [this]; exact hpre
  refine ExitGoal.at_tail (k := Callee.memcpy Unit tailImage) (by rfl)
    ⟨(), he, hd, by simp [Callee.memcpy, ct], fun m'' hz => ?_⟩
  have hz : ziskMemcpy m' = some m'' := hz
  rw [ziskMemcpy, if_pos hd] at hz
  cases hz
  rfl

/--
info: ZesuExec.Test.VcTest.Tail: 2 items, 0 auto, 2 manual, 0 open
-/
#guard_msgs in
zesu_assemble Tail

/-- info: 'ZesuExec.Test.VcTest.Tail.reach' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tail.reach

/-! The toy plan over a variable image (programme plan S38.4): `zesu_plan Toy4 (img) over
toyImage` makes `Toy4.plan img` over any `img`, with the runs over `toyImage`; each assertion adds
`RodataLoaded img`. The items are `∀ img, …`; `zesu_assemble` proves `Toy4.reach` under
`toyImage.Sub img` by `vc_sound_of`, from the run theorems it states at `toyImage`. (Namespace
`Img`: `Toy4` is taken above.) -/

namespace Img

def c0I (img : Image) : Cut Unit := { c0 with A := fun g m => c0.A g m ∧ RodataLoaded img m }
def c1I (img : Image) : Cut Unit := { c1 with A := fun g m => c1.A g m ∧ RodataLoaded img m }

def toyPlanAt (img : Image) : Plan Unit img where
  cuts := [c0I img, c1I img]
  fuel := 20
  leaves := fun pc =>
    if pc = plat% romAddr then run0_leaves else if pc = plat% romAddr + 0x4 then run1_leaves else []
  callee := fun _ => none
  Post := fun _ m => m.reg 10 = 0

/-- A run from `S0` (no regions) writes no memory. -/
theorem ro_keep {img : Image} {m m' : Machine} (h : RodataLoaded img m)
    (hs : SameOutside (InWritable (envOf m) S0) m m') : RodataLoaded img m' := fun a b hb => by
  rw [hs _ fun ⟨_, _, _, hR, _⟩ => by simp [S0] at hR]; exact h a b hb

/--
info: ZesuExec.Test.VcTest.Img.Toy4: 2 cut points
  0x80000000: 1 leaves
  0x80000004: 2 leaves
-/
#guard_msgs in
zesu_plan Toy4 (img) over toyImage := toyPlanAt img

theorem Toy4.cut_0 : ∀ img : Image, CutOK (Toy4.plan img) (Toy4.plan img).cuts[0]! := by
  intro img
  show CutOK (Toy4.plan img) (c0I img)
  intro _ m hA
  exact ⟨S0_wf m, S0_match m, hA.2, hA.1.1⟩

theorem Toy4.cut_4 : ∀ img : Image, CutOK (Toy4.plan img) (Toy4.plan img).cuts[1]! := by
  intro img
  show CutOK (Toy4.plan img) (c1I img)
  intro _ m hA
  exact ⟨S0_wf m, S0_match m, hA.2, hA.1.1⟩

theorem Toy4.leaf_0_0 : ∀ img : Image,
    LeafGoal (Toy4.plan img) (Toy4.plan img).cuts[0]! (((Toy4.plan img).leaves plat% romAddr)[0]!) := by
  intro img
  show LeafGoal (Toy4.plan img) (c0I img) (run0_leaves[0]!)
  intro g m hA _
  obtain ⟨⟨_, h1⟩, hro⟩ := hA
  refine ⟨by simp [run0_leaves], by simp [run0_leaves, c0I, c0, S0], fun m' hm' he hs => ?_⟩
  have r1 : m'.reg 1 = m.reg 1 := (hm'.regs 1).symm
  have r10 : m'.reg 10 = 3 := (hm'.regs 10).symm
  refine ⟨c1I img, by simp [Toy4.plan, toyPlanAt], he, ⟨⟨he, r1.trans h1, ?_⟩, ro_keep hro hs⟩, ?_⟩ <;>
    simp [c1I, c1, c0I, c0, S0, run0_leaves, r10]

theorem Toy4.leaf_4_0 : ∀ img : Image,
    LeafGoal (Toy4.plan img) (Toy4.plan img).cuts[1]!
      (((Toy4.plan img).leaves plat% romAddr + 0x4)[0]!) := by
  intro img
  show LeafGoal (Toy4.plan img) (c1I img) (run1_leaves[0]!)
  intro g m hA hc
  obtain ⟨⟨_, h1, hlo, hhi⟩, hro⟩ := hA
  have hne := hc _ (List.mem_singleton_self _)
  simp [SBool.eval, Sym.eval, BinOp.eval, envOf, c1I, c1] at hne
  have hs : run1_leaves[0]!.S.steps - (c1I img).S.steps = 2 := rfl
  have he0 : run1_leaves[0]!.exit = .at plat% romAddr + 0x4 := rfl
  rw [hs, he0]
  refine ⟨by simp [run1_leaves], by simp [c1I, c1]; omega, fun m' hm' he hso => ?_⟩
  have r1 : (Sym.var 1).eval ((c1I img).env g m) = m'.reg 1 := hm'.regs 1
  have r10 : (Sym.bin .add (.var 10) (.lit 18446744073709551615)).eval ((c1I img).env g m) =
      m'.reg 10 := hm'.regs 10
  simp [Sym.eval, BinOp.eval, envOf, c1I, c1] at r1 r10
  refine ⟨c1I img, by simp [Toy4.plan, toyPlanAt], he, ⟨⟨he, r1 ▸ h1, ?_, ?_⟩, ro_keep hro hso⟩, ?_⟩ <;>
    simp only [c1I, c1, ← r10] <;> bv_omega

theorem Toy4.leaf_4_1 : ∀ img : Image,
    LeafGoal (Toy4.plan img) (Toy4.plan img).cuts[1]!
      (((Toy4.plan img).leaves plat% romAddr + 0x4)[1]!) := by
  intro img
  leaf_diag

/--
info: ZesuExec.Test.VcTest.Img.Toy4: 5 items, 0 auto, 5 manual, 0 open
-/
#guard_msgs in
zesu_assemble Toy4

/-- info: 'ZesuExec.Test.VcTest.Img.Toy4.reach' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Toy4.reach

/-- `Toy4.reach` at an image containing `toyImage`: the plan's statement over that image. -/
example (img : Image) (h : toyImage.Sub img) :
    ∀ c ∈ (Toy4.plan img).cuts, ∀ g m, c.A g m → Reaches img (c.budget g m) ((Toy4.plan img).Post g) m :=
  Toy4.reach img h

end Img

end ZesuExec.Test.VcTest
