import Lean
import ZesuExec.Vc.Types

/-!
# Assertion form (programme plan S24 step 3)

A cut assertion as data. `Form σ` is the conjunction, under existentials over natural-number
logical variables `x 0 … x (nv-1)`, of

* (a) register equations `reg r = t g x` and frame-slot words `load a 8 = some v`,
* (b) memory facts, (c) linear facts and (d) named predicate atoms, each a `Fact` with its class
  and its meaning over the plan's parameters `g : σ`, the variables and the machine.

`Form.A F : σ → Machine → Prop` (with the pc equation) is usable as a cut's `A`; `Form.A` is
an ordinary proposition, so a plan whose cuts are forms is checked exactly as before.

A fact may carry an evaluator `test` for the snapshot screen (`zesu-assert-test`, S24 step 5).
The evaluator is a test and is not trusted: no theorem mentions it. `Form.check` evaluates a
form on one machine: the variables are solved from the register and slot equations
(`Form.solve`), then every equation and every fact with an evaluator is evaluated; facts with
none are reported as not tested.

Attributes for `leaf_check` (programme plan S25): `@[zesu_step]` tags a step lemma whose
conclusion (or a conjunct of it) closes a target fact; `@[zesu_piecewise]` tags a model function
`leaf_check` may unfold before splitting its `if`s.
-/

namespace ZesuExec.Vc
open ZesuExec

/-- Logical variables of a form: `x 0, x 1, …`. -/
abbrev Vars := Nat → Nat

/-- `a` in front of `x`: variable `0` is `a`, variable `j+1` is `x j`. -/
def Vars.cons (a : Nat) (x : Vars) : Vars
  | 0 => a
  | j + 1 => x j

@[simp] theorem Vars.cons_zero (a : Nat) (x : Vars) : Vars.cons a x 0 = a := rfl
@[simp] theorem Vars.cons_succ (a : Nat) (x : Vars) (j : Nat) : Vars.cons a x (j + 1) = x j := rfl

/-- `∃ x 0, …, ∃ x (n-1), P x`. -/
def Exs : Nat → (Vars → Prop) → Prop
  | 0, P => P fun _ => 0
  | n + 1, P => ∃ a, Exs n fun x => P (Vars.cons a x)

/-- The class of a fact (S24 step 1): (b) memory, (c) linear, (d) named predicate atom. -/
inductive Cls | mem | lin | atom
  deriving DecidableEq, Repr, Inhabited

def Cls.tag : Cls → String
  | .mem => "b" | .lin => "c" | .atom => "d"

/-- A fact of a form: class, name, meaning and an optional evaluator for the screen. -/
structure Fact (σ : Type) where
  cls  : Cls
  name : String
  P    : σ → Vars → Machine → Prop
  /-- `none`: the screen reports the fact as not tested -/
  test : Option (σ → Vars → Machine → Bool) := none

/-- A fact whose evaluator is `decide` of its meaning. -/
def Fact.dec {σ : Type} (cls : Cls) (name : String) (P : σ → Vars → Machine → Prop)
    [h : ∀ g x m, Decidable (P g x m)] : Fact σ :=
  { cls, name, P, test := some fun g x m => decide (P g x m) }

structure Form (σ : Type) where
  pc    : Nat
  nv    : Nat := 0
  /-- (a) `reg r = t` for each `(r, t)` -/
  regs  : σ → Vars → List (Nat × Word) := fun _ _ => []
  /-- (a) the 8-byte word at `a` is `v` for each `(a, v)` -/
  slots : σ → Vars → List (Word × Word) := fun _ _ => []
  /-- (b), (c), (d) -/
  facts : List (Fact σ) := []

/-- Register `r` holds `v` for every `(r, v)`. -/
def Regs (m : Machine) : List (Nat × Word) → Prop
  | [] => True
  | (r, v) :: rest => m.reg (Fin.ofNat 32 r) = v ∧ Regs m rest

/-- The 8-byte word at `a` is `v` for every `(a, v)`. -/
def Slots (m : Machine) : List (Word × Word) → Prop
  | [] => True
  | (a, v) :: rest => m.load a 8 = some v ∧ Slots m rest

def Facts {σ : Type} (g : σ) (x : Vars) (m : Machine) : List (Fact σ) → Prop
  | [] => True
  | f :: fs => f.P g x m ∧ Facts g x m fs

variable {σ : Type}

def Form.body (F : Form σ) (g : σ) (x : Vars) (m : Machine) : Prop :=
  Regs m (F.regs g x) ∧ Slots m (F.slots g x) ∧ Facts g x m F.facts

/-- The meaning of a form: a cut assertion. -/
def Form.A (F : Form σ) (g : σ) (m : Machine) : Prop :=
  m.pc.toNat = F.pc ∧ Exs F.nv fun x => F.body g x m

theorem Regs.get {m : Machine} : ∀ {l : List (Nat × Word)}, Regs m l →
    ∀ {r : Nat} {v : Word}, (r, v) ∈ l → m.reg (Fin.ofNat 32 r) = v
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (r', v') :: l, ⟨h1, h2⟩, r, v, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; exact h1
    · exact Regs.get h2 h

/-! ## Evaluation on a machine (the screen; untrusted) -/

/-- The variables `x` as a function. -/
def varsOf (x : List Nat) : Vars := fun j => x.getD j 0

/-- The equations of `F` read on `m` under the variables `x`: the term and the observed word
(`none` when the slot is unreadable). -/
def Form.eqnsAt (F : Form σ) (g : σ) (m : Machine) (x : List Nat) :
    List (String × Word × Option Word) :=
  ((F.regs g (varsOf x)).map fun (r, t) => (s!"x{r}", t, some (m.reg (Fin.ofNat 32 r)))) ++
  ((F.slots g (varsOf x)).map fun (a, v) => (s!"slot {a.toNat}", v, m.load a 8))

/-- Solve one variable from equation `k` when it is the only unsolved variable the equation
depends on: secant through `x j = 0` and `x j = 1`, checked by evaluation. -/
def Form.solveOne (F : Form σ) (g : σ) (m : Machine) (x : List Nat) (U : List Nat) (k : Nat) :
    Option (Nat × Nat) := Id.run do
  let at_ (j v : Nat) : Option (Word × Option Word) :=
    ((F.eqnsAt g m (x.set j v))[k]?).map fun e => (e.2.1, e.2.2)
  let deps := U.filter fun j =>
    (at_ j 0).map (·.1) != (at_ j 1).map (·.1) || (at_ j 0).map (·.1) != (at_ j 2).map (·.1) ||
    (at_ j 0).map (·.2) != (at_ j 1).map (·.2)
  let [j] := deps | return none
  let some (t0, some v) := at_ j 0 | return none
  let some (t1, _) := at_ j 1 | return none
  let s := t1 - t0
  let d := v - t0
  let c? : Option Nat :=
    if s.toNat = 0 then none
    else if s.toNat < 2 ^ 63 then
      if d.toNat % s.toNat = 0 then some (d.toNat / s.toNat) else none
    else
      let s' := (-s).toNat; let d' := (-d).toNat
      if d' % s' = 0 then some (d' / s') else none
  let some c := c? | return none
  match at_ j c with
  | some (t, some v') => if t == v' then return some (j, c) else return none
  | _ => return none

/-- Solve the variables from the register and slot equations; the unsolved ones are listed. -/
def Form.solve (F : Form σ) (g : σ) (m : Machine) : List Nat × List Nat := Id.run do
  let mut x := List.replicate F.nv 0
  let mut U := List.range F.nv
  for _ in [0:F.nv] do
    let n := (F.eqnsAt g m x).length
    for k in [0:n] do
      if let some (j, c) := F.solveOne g m x U k then
        x := x.set j c
        U := U.erase j
  return (x, U)

/-- Outcome of a form on one machine. -/
inductive Verdict
  /-- every evaluated part holds; the facts without an evaluator -/
  | pass (untested : List String)
  | fail (why : String)
  /-- variables that no equation determines -/
  | unsolved (vars : List Nat)
  deriving Repr, Inhabited

def Form.check (F : Form σ) (g : σ) (m : Machine) : Verdict := Id.run do
  if m.pc.toNat != F.pc then return .fail s!"pc {m.pc.toNat} is not {F.pc}"
  let (x, U) := F.solve g m
  unless U.isEmpty do return .unsolved U
  for (what, t, v) in F.eqnsAt g m x do
    match v with
    | some v => unless t == v do
        return .fail s!"{what} = {v.toNat}, form says {t.toNat} (x = {x})"
    | none => return .fail s!"{what} unreadable"
  let mut untested := #[]
  for f in F.facts do
    match f.test with
    | some t => unless t g (varsOf x) m do return .fail s!"({f.cls.tag}) {f.name} false (x = {x})"
    | none => untested := untested.push s!"({f.cls.tag}) {f.name}"
  return .pass untested.toList

/-! ## Attributes for `leaf_check` -/

initialize zesuStepAttr : Lean.TagAttribute ←
  Lean.registerTagAttribute `zesu_step
    "a step lemma `leaf_check` may apply once to close a fact of a target form"

initialize zesuPiecewiseAttr : Lean.TagAttribute ←
  Lean.registerTagAttribute `zesu_piecewise
    "a model function `leaf_check` may unfold before splitting its `if` expressions"

end ZesuExec.Vc
