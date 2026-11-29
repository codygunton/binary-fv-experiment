import ZesuExec.Sym.Env

/-!
# Obligation framework: plans (programme plan S2 step 1)

A function proof is a `Plan`: cut points with an assertion, a symbolic start state, an `Env`
and an instruction budget each; the leaves `sym_run` computed from every cut point; the callees
by return address; the postcondition. `σ` carries the entry machine and the logical parameters
every assertion may mention. `ZesuExec.Vc.vc_sound` turns the per-cut and per-leaf goals of
`ZesuExec.Vc.Goals` into `Reaches` from every cut point.

Alt cuts (S28-engine-2): a plan may list several cuts at one pc, each with its own start state
and assertion, told apart by `Cut.alt` (`0`, the default, for every plan listing one cut per
pc). The leaves of the cut `c` are `P.leavesOf c`: `P.leaves c.pc` for alt `0`,
`P.leavesAlt c.pc k` for alt `k > 0`. An exit to the pc may enter any of its alts.
-/

namespace ZesuExec.Vc
open ZesuExec ZesuExec.Sym

/-- A function the plan calls, with its contract: a family indexed by `X` (the caller picks the
index at each call, so a family contract over e.g. the allocator's list keeps the caller's
instance). `Pre` and `Post` may mention the plan's parameters `σ`. -/
structure Callee (σ : Type) (img : Image) where
  X     : Type := Unit
  entry : Nat
  bound : Nat
  Pre   : σ → X → Machine → Prop
  Post  : σ → X → Machine → Machine → Prop
  spec  : ∀ g x, Spec img entry bound (Pre g x) (Post g x)

/-- Which of the cuts at one pc a cut is (`Cut.alt`). A class so that the field is
instance-implicit: a cut written `⟨pc, S, A, env, budget⟩` or `{ pc := … }` without `alt` gets
`CutAlt.zero`; an alt cut sets `alt := k` (`OfNat`). -/
class CutAlt where
  idx : Nat

instance (priority := low) CutAlt.zero : CutAlt := ⟨0⟩

instance {k : Nat} : OfNat CutAlt k := ⟨⟨k⟩⟩

/-- A cut point: where a symbolic run starts and an assertion is stated. -/
structure Cut (σ : Type) where
  pc     : Nat
  /-- symbolic state its run starts from -/
  S      : SState
  /-- the assertion -/
  A      : σ → Machine → Prop
  env    : σ → Machine → Env
  /-- instructions still allowed from here -/
  budget : σ → Machine → Nat
  /-- which of the cuts at `pc` this is: `0` unless the plan lists several cuts at `pc` -/
  [alt   : CutAlt]

/-- Only for `cuts[i]!` in the generated statements; never a cut of a plan. -/
instance {σ : Type} : Inhabited (Cut σ) :=
  ⟨{ pc := 0, S := default, A := fun _ _ => False,
     env := fun _ _ => { vars := fun _ => 0, regions := [], mem0 := fun _ _ => 0 },
     budget := fun _ _ => 0 }⟩

structure Plan (σ : Type) (img : Image) where
  cuts   : List (Cut σ)
  fuel   : Nat
  /-- by cut pc; filled from `sym_run` constants -/
  leaves : Nat → List Leaf
  /-- by return address of the call site -/
  callee : Nat → Option (Callee σ img)
  Post   : σ → Machine → Prop
  /-- by entry address of a tail-called function (a jump to its entry ends the plan's run;
  the callee's result must satisfy `Post`) -/
  tail   : Nat → Option (Callee σ img) := fun _ => none
  /-- leaves of the alt cut `k > 0` at `pc`, by `pc` and `k` (`Plan.leavesOf`) -/
  leavesAlt : Nat → Nat → List Leaf := fun _ _ => []

/-- The leaves of the cut `c`: `leaves c.pc` for alt `0`, `leavesAlt c.pc k` for alt `k > 0`. -/
def Plan.leavesOf {σ : Type} {img : Image} (P : Plan σ img) (c : Cut σ) : List Leaf :=
  if c.alt.idx = 0 then P.leaves c.pc else P.leavesAlt c.pc c.alt.idx

/-- The `memcpy` service as a callee (`memcpy_spec`). -/
def Callee.memcpy (σ : Type) (img : Image) : Callee σ img where
  entry := Layout.memcpyEntry
  bound := 3
  Pre := fun _ _ => MemcpyPre
  Post := fun _ _ => MemcpyPost
  spec := fun _ _ => memcpy_spec img

end ZesuExec.Vc
