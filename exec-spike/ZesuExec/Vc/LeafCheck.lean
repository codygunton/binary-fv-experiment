import Lean
import ZesuExec.Vc.Tactics
import ZesuExec.Vc.Form

/-!
# `leaf_check` (programme plan S25 step 1)

For a leaf whose two ends are forms (`Vc.Form`): the cut's assertion `Form.A F₀ g m` is opened
into its parts (the logical variables as local constants, one hypothesis per register
equation, slot word and fact); after the leaf's run, the target `Form.A F g m'` gets one
metavariable per logical variable and one goal per part, closed in this order:

1. facts (memory facts and atoms; then linear facts that unify): by a hypothesis, or by a
   `@[zesu_step]` lemma whose conclusion (or a conjunct of it) has the fact's head symbol, or has
   it once its own head is unfolded (a postcondition the exit shows unfolded). The
   lemma's conclusion is unified with the fact (this instantiates the target's variables), its
   propositional premises are matched against the hypotheses (non-arithmetic ones first, in
   order). With depth two (the default; programme plan S33), each atom premise left may be
   closed by **one more** tagged lemma whose head matches (its own premises only by hypotheses,
   `decide` or deferral). Then the arithmetic premises by hypotheses; the premises left are
   closed by `decide`, else, when arithmetic (a relation or an equation of numbers), deferred to
   step 3 as goals of their own. A step lemma's whole conclusion is kept, so its other conjuncts
   close later facts as hypotheses. The tagged lemmas are tried in declaration order and the
   first that closes the fact is taken; no backtracking, no other search. `leaf_check 1` is the
   depth-one check of S25 (with deferral).
2. a variable still open is solved from a register equation `reg r = w (x j)`:
   `x j := (m'.reg r).toNat`.
3. the rest (pc, register and slot equations, linear facts, the budget) together: the leaf's
   conditions and register values normalised (`leaf_norm`, `measure_norm`, a field written
   `g.2` as `g.m`), goal and hypotheses rewritten with the leaf's register values and the
   source's register equations (then cleared); a model function tagged `@[zesu_piecewise]` is
   unfolded and its `if`s (and those of the leaf's conditions) are split, at most 64 cases per
   goal (more: fail); each case by `omega`, after word arithmetic is turned into `Nat` (`toNat`,
   constant shifts, low masks). A tactic stopped by a runtime limit counts as failing.

A return exit's postcondition is closed like a fact (step 1), else part by part. The
obligations go to `oblig_auto`, the source budget to `budget_auto` (else step 3). `leaf_check`
fails unless the goal is closed; it guesses no assertion and names no function. `leaf_auto`
and `leaf_diag` (`zesu_auto`) try it on every leaf.
-/

namespace ZesuExec.Vc
open Lean Elab Tactic Meta
open ZesuExec ZesuExec.Sym

initialize registerTraceClass `leaf_check

/-! ## Tagged lemmas -/

def zesuSteps (env : Environment) : Array Name := Id.run do
  let mut out := #[]
  for i in [0:env.header.moduleNames.size] do
    out := out ++ zesuStepAttr.ext.getModuleEntries env i
  out ++ (zesuStepAttr.ext.getState env).toArray

def zesuPiecewise (env : Environment) : Array Name := Id.run do
  let mut out := #[]
  for i in [0:env.header.moduleNames.size] do
    out := out ++ zesuPiecewiseAttr.ext.getModuleEntries env i
  out ++ (zesuPiecewiseAttr.ext.getState env).toArray

/-! ## A form's parts -/

partial def listElems (l : Expr) : MetaM (List Expr) := do
  let l ← whnfD l
  if l.isAppOfArity ``List.cons 3 then return l.appFn!.appArg! :: (← listElems l.appArg!)
  if l.isAppOfArity ``List.nil 1 then return []
  throwError "leaf_check: {l} is not a literal list"

def pairOf (e : Expr) : MetaM (Expr × Expr) := do
  let e ← whnfD e
  unless e.isAppOfArity ``Prod.mk 4 do throwError "leaf_check: {e} is not a pair"
  return (e.appFn!.appArg!, e.appArg!)

/-- `Vars.cons a₀ (Vars.cons a₁ … (fun _ => 0)) k` as `aₖ`. -/
partial def reduceCons (e : Expr) : MetaM Expr := do
  Meta.transform e (post := fun x => do
    if x.isAppOfArity ``Vars.cons 3 then
      let k ← whnfD x.appArg!
      if let some k := k.rawNatLit? then
        if k = 0 then return .done x.appFn!.appFn!.appArg!
        return .visit (mkApp x.appFn!.appArg! (mkRawNatLit (k - 1))).headBeta
    return .continue)

def consChain (as : Array Expr) : Expr :=
  as.foldr (fun a x => mkApp2 (mkConst ``Vars.cons) a x)
    (.lam `j (mkConst ``Nat) (mkNatLit 0) .default)

structure Parts where
  regs  : List (Nat × Expr)
  slots : List (Expr × Expr)
  facts : List (String × Expr)

def regEq (m : Expr) (r : Nat) (t : Expr) : MetaM Expr := do
  mkEq (mkApp2 (mkConst ``Machine.reg) m (← mkAppM ``Fin.ofNat #[mkNatLit 32, mkNatLit r])) t

def slotEq (m a v : Expr) : MetaM Expr := do
  mkEq (mkApp3 (mkConst ``Machine.load) m a (mkNatLit 8)) (← mkAppM ``Option.some #[v])

def andOf (ps : List Expr) : Expr :=
  ps.foldr (fun p acc => mkAnd p acc) (mkConst ``True)

/-- The parts of `F : Form σ` at `g`, `x`, `m`, the variables reduced. -/
def partsOf (σ F g x m : Expr) : MetaM Parts := do
  let fld (n : Name) : MetaM Expr := whnfD (mkApp2 (mkConst n) σ F)
  let regs ← listElems ((← fld ``Form.regs).beta #[g, x])
  let regs ← regs.mapM fun e => do
    let (r, t) ← pairOf e
    let some r := (← whnfD r).rawNatLit? | throwError "leaf_check: register {r} is not a numeral"
    return (r, ← reduceCons t.headBeta)
  let slots ← listElems ((← fld ``Form.slots).beta #[g, x])
  let slots ← slots.mapM fun e => do
    let (a, v) ← pairOf e
    return (← reduceCons a, ← reduceCons v)
  let facts ← listElems (← fld ``Form.facts)
  let facts ← facts.mapM fun f => do
    let P ← whnfD (mkApp2 (mkConst ``Fact.P) σ f)
    let n ← whnfD (mkApp2 (mkConst ``Fact.name) σ f)
    let name := match n with | .lit (.strVal s) => s | _ => "fact"
    return (name, ← reduceCons (P.beta #[g, x, m]))
  return { regs, slots, facts }

/-- The body of a form as its parts' conjunction (definitionally `Form.body F g x m`). -/
def Parts.prop (p : Parts) (m : Expr) : MetaM (List Expr × List Expr × List Expr × Expr) := do
  let rs ← p.regs.mapM fun (r, t) => regEq m r t
  let ss ← p.slots.mapM fun (a, v) => slotEq m a v
  let fs := p.facts.map (·.2)
  return (rs, ss, fs, mkAnd (andOf rs) (mkAnd (andOf ss) (andOf fs)))

/-- `(σ, F, g, m)` of `Form.A F g m`. -/
def formArgs? (ty : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let ty ← instantiateMVars ty
  let ty := ty.headBeta
  if ty.isAppOfArity ``Form.A 4 then
    let a := ty.getAppArgs
    return some (a[0]!, a[1]!, a[2]!, a[3]!)
  return none

/-! ## Opening the source assertion -/

/-- Split `h` along `∧` (dropping `True`); the hypotheses obtained. -/
partial def splitAnd (g : MVarId) (h : FVarId) : MetaM (MVarId × List FVarId) := g.withContext do
  let ty ← whnfR (← instantiateMVars (← h.getType))
  if ty.isConstOf ``True then return (← g.clear h, [])
  unless ty.isAppOfArity ``And 2 do return (g, [h])
  let #[s] ← g.cases h | throwError "leaf_check: cases on ∧"
  let [a, b] := s.fields.toList | throwError "leaf_check: ∧ fields"
  let (g1, l1) ← splitAnd s.mvarId a.fvarId!
  let (g2, l2) ← splitAnd g1 b.fvarId!
  return (g2, l1 ++ l2)

/-- Open `h : Form.A F g m`: the pc equation, the variables, one hypothesis per part. Equations
`m = g` between machines are substituted. -/
def openForm (g : MVarId) (h : FVarId) : MetaM MVarId := g.withContext do
  let some (σ, F, gg, m) ← formArgs? (← h.getType) | throwError "leaf_check: not a form"
  let some nv := (← whnfD (mkApp2 (mkConst ``Form.nv) σ F)).rawNatLit?
    | throwError "leaf_check: the form's variable count is not a numeral"
  let pcE ← whnfD (mkApp2 (mkConst ``Form.pc) σ F)
  let exs (k : Nat) (P : Expr) := mkApp2 (mkConst ``Exs) (mkNatLit k) P
  let body := Expr.lam `x (mkConst ``Vars)
    (mkAppN (mkConst ``Form.body) #[σ, F, gg, .bvar 0, m]) .default
  let pcEq ← mkEq (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) (mkApp (mkConst ``Machine.pc) m)) pcE
  let mut g ← g.replaceLocalDeclDefEq h (mkAnd pcEq (exs nv body))
  let #[s] ← g.cases h | throwError "leaf_check: cases on the form"
  g := s.mvarId
  let some hex := s.fields[1]? | throwError "leaf_check: form fields"
  let mut hex := hex.fvarId!
  let mut as : Array Expr := #[]
  let mut P := body
  for k in [0:nv] do
    -- `Exs (n+1) P = ∃ a, Exs n (fun x => P (cons a x))`
    let n := nv - k - 1
    let P' := Expr.lam `a (mkConst ``Nat)
      (exs n (.lam `x (mkConst ``Vars)
        (mkApp P (mkApp2 (mkConst ``Vars.cons) (.bvar 1) (.bvar 0))) .default)) .default
    g ← g.withContext do g.replaceLocalDeclDefEq hex (← mkAppM ``Exists #[P'])
    let #[s] ← g.cases hex | throwError "leaf_check: cases on ∃"
    g := s.mvarId
    as := as.push s.fields[0]!
    hex := s.fields[1]!.fvarId!
    P := .lam `x (mkConst ``Vars) (mkApp P (mkApp2 (mkConst ``Vars.cons) s.fields[0]! (.bvar 0)))
      .default
  g.withContext do
    let parts ← partsOf σ F gg (consChain as) m
    let (_, _, _, prop) ← parts.prop m
    let g ← g.replaceLocalDeclDefEq hex prop
    let (g, hs) ← splitAnd g hex
    -- substitute a machine equation (`m = g.m` at an entry, `mh = m`): the side that is a
    -- variable is replaced by the other
    for h in hs do
      let ok ← g.withContext do
        let ty ← whnfR (← instantiateMVars (← h.getType))
        return ty.isAppOfArity ``Eq 3 && ty.appFn!.appFn!.appArg!.isConstOf ``Machine &&
          (ty.appArg!.isFVar || ty.appFn!.appArg!.isFVar)
      if ok then
        try return (← Lean.Meta.subst g h) catch _ => pure ()
    return g

/-! ## Facts: hypotheses and step lemmas -/

/-- The conjuncts of `ty` with their proofs from `p : ty`. -/
partial def conjuncts (ty p : Expr) : MetaM (List (Expr × Expr)) := do
  let ty' ← whnfR ty
  if ty'.isAppOfArity ``And 2 then
    let a := ty'.appFn!.appArg!
    let b := ty'.appArg!
    return (← conjuncts a (mkApp3 (mkConst ``And.left) a b p)) ++
      (← conjuncts b (mkApp3 (mkConst ``And.right) a b p))
  return [(ty, p)]

def headOf (ty : Expr) : MetaM (Option Name) := do
  return (← whnfR (← instantiateMVars ty)).getAppFn.constName?

def isArith (ty : Expr) : MetaM Bool := do
  let ty ← whnfR (← instantiateMVars ty)
  return [``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Ne, ``Not].contains (ty.getAppFn.constName?.getD .anonymous)

/-- A premise the arithmetic stage may prove when no hypothesis closes it: a relation, a negation,
or an equation of natural numbers or words. -/
def deferrable (ty : Expr) : MetaM Bool := do
  if ← isArith ty then return true
  let ty ← whnfR (← instantiateMVars ty)
  unless ty.isAppOfArity ``Eq 3 do return false
  let α ← whnfR ty.appFn!.appFn!.appArg!
  return α.isConstOf ``Nat || α.isAppOfArity ``BitVec 1

/-- `isDefEq` at transparency `tr` within 20000 heartbeats: an unfolding that runs away (a model
function unfolded on both sides) counts as a failure, leaving no assignment. -/
def defEqBounded (tr : TransparencyMode) (a b : Expr) : MetaM Bool := do
  let s ← saveState
  tryCatchRuntimeEx
    (do
      let r ← withCurrHeartbeats <|
        withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000 }) <|
          withTransparency tr (isDefEq a b)
      unless r do s.restore
      return r)
    (fun _ => do s.restore; return false)

/-- Close `goal` by a local hypothesis or a known fact: up to reducible unfolding, else, for one
with the goal's head symbol, up to default unfolding (a model definition's arguments). -/
def byHyp (goal : Expr) (known : Array (Expr × Expr)) : MetaM (Option Expr) := do
  let head ← headOf goal
  for tr in [TransparencyMode.reducible, .default] do
    for (ty, p) in known do
      if tr == .default && (← headOf ty) != head then continue
      if ← defEqBounded tr ty goal then return some p
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      unless ← isProp d.type do continue
      if tr == .default && (← headOf d.type) != head then continue
      if ← defEqBounded tr d.type goal then return some d.toExpr
  return none

/-- Close a premise without metavariables by `decide` (kernel-checked `Decidable` evaluation). -/
def byDecide (ty : Expr) : MetaM (Option Expr) := do
  let ty ← instantiateMVars ty
  if ty.hasMVar || ty.hasFVar then return none
  try
    let inst ← synthInstance (mkApp (mkConst ``Decidable) ty)
    let r ← withAtLeastTransparency .default <| whnf (mkApp2 (mkConst ``Decidable.decide) ty inst)
    unless r.isConstOf ``Bool.true do return none
    return some (mkApp3 (mkConst ``of_decide_eq_true) ty inst (← mkEqRefl (mkConst ``Bool.true)))
  catch _ => return none

/-- What a step lemma gives: the proof of the fact, the conclusions applied (each lemma's whole
conclusion with its proof, to join the known facts) and the premises deferred to arithmetic. -/
structure StepRes where
  proof    : Expr
  concls   : List (Expr × Expr)
  deferred : List MVarId

/-- Apply step lemma `n` to close `goal` through a conjunct of its conclusion with head
`head` (directly or after unfolding the conjunct's head once: a postcondition the exit shows
unfolded). With `depth ≥ 2` an atom premise no hypothesis closes may be closed by one more step
lemma (`depth - 1`). -/
partial def stepFor (depth : Nat) (n : Name) (head : Name) (goal : Expr)
    (known : Array (Expr × Expr)) : MetaM (Option StepRes) := do
  let c ← mkConstWithFreshMVarLevels n
  -- the lemma's own binders only: a conclusion that is a definition of a `∀` (`SliceIs`) stays
  let ty ← inferType c
  let (mvs, bis, concl) ← forallMetaTelescopeReducing ty (some ty.getForallArity)
  let prf := mkAppN c mvs
  for (cty, cp) in ← conjuncts concl prf do
    let h1 ← headOf cty
    let h2 ← match ← unfoldDefinition? (← instantiateMVars cty) with
      | some e => headOf e
      | none => pure none
    unless h1 == some head || h2 == some head do continue
    let s ← saveState
    try
      unless ← defEqBounded .default cty goal do
        trace[leaf_check] "{n}: no match: {← instantiateMVars cty}"
        s.restore; continue
      let mut concls : List (Expr × Expr) := []
      let mut deferred : List MVarId := []
      let open? (mv : Expr) : MetaM (Option Expr) := do
        if ← mv.mvarId!.isAssigned then return none
        let ty ← instantiateMVars (← inferType mv)
        unless ← isProp ty do return none
        return some ty
      -- instance premises (`[Image.RoRange img]`) by instance synthesis, once unified
      for (mv, bi) in mvs.zip bis do
        if bi.isInstImplicit && !(← mv.mvarId!.isAssigned) then
          if let some inst ← synthInstance? (← instantiateMVars (← inferType mv)) then
            mv.mvarId!.assign inst
      -- non-arithmetic premises from hypotheses, in order
      for mv in mvs do
        let some ty ← open? mv | continue
        if ← isArith ty then continue
        if let some p ← byHyp ty known then mv.mvarId!.assign p
      -- depth two: an atom premise left by one more step lemma whose head matches
      if depth ≥ 2 then
        for mv in mvs do
          let some ty ← open? mv | continue
          if ← deferrable ty then continue
          let some hd ← headOf ty | continue
          for n' in zesuSteps (← getEnv) do
            if let some r ← stepFor (depth - 1) n' hd ty known then
              mv.mvarId!.assign r.proof
              concls := concls ++ r.concls
              deferred := deferred ++ r.deferred
              break
      -- arithmetic premises from hypotheses; then `decide`; arithmetic ones left are deferred
      for mv in mvs do
        let some ty ← open? mv | continue
        unless ← isArith ty do continue
        if let some p ← byHyp ty known then mv.mvarId!.assign p
      for mv in mvs do
        let some ty ← open? mv | continue
        if let some p ← byDecide ty then mv.mvarId!.assign p
        else if ← deferrable ty then deferred := deferred ++ [mv.mvarId!]
      let ok ← mvs.allM fun mv => do
        return (← mv.mvarId!.isAssigned) || deferred.contains mv.mvarId! ||
          !(← isProp (← inferType mv))
      if !ok then
        for mv in mvs do
          unless ← mv.mvarId!.isAssigned do
            trace[leaf_check] "{n}: premise open: {← instantiateMVars (← inferType mv)}"
        s.restore; continue
      let p ← instantiateMVars cp
      unless (← getMVars p).all deferred.contains do
        trace[leaf_check] "{n}: proof not determined: {← instantiateMVars cty}"
        s.restore; continue
      -- each conjunct of the conclusion is a known fact from now on
      let cs ← conjuncts (← instantiateMVars concl) (← instantiateMVars prf)
      return some { proof := p, concls := cs ++ concls, deferred }
    catch e =>
      trace[leaf_check] "{n}: {e.toMessageData}"
      s.restore
  return none

/-- A fact by a hypothesis, else by a step lemma (chained to `depth`); the conclusions applied
join `known`, the deferred arithmetic premises join `deferred`. -/
def closeFact (depth : Nat) (goal : Expr) (known : IO.Ref (Array (Expr × Expr)))
    (deferred : IO.Ref (Array MVarId)) : MetaM (Option Expr) := do
  if let some p ← byHyp goal (← known.get) then return some p
  let some head ← headOf goal | return none
  for n in zesuSteps (← getEnv) do
    if let some r ← stepFor depth n head goal (← known.get) then
      known.modify (· ++ r.concls.toArray)
      deferred.modify (· ++ r.deferred.toArray)
      return some r.proof
  return none

/-! ## Arithmetic -/

/-- `x &&& m` for a low mask `m = 2^k - 1` is `x % 2^k`. -/
theorem land_lowmask (x m k : Nat) (h : m + 1 = 2 ^ k) : x &&& m = x % 2 ^ k := by
  rw [show m = 2 ^ k - 1 by omega, Nat.and_two_pow_sub_one_eq_mod]

/-- `x &&& m` with `m + 1` a power of two, as `x % (m + 1)`. -/
simproc reduceLowMask ((_ : Nat) &&& _) := fun e => do
  let_expr HAnd.hAnd _ _ _ _ x mE := e | return .continue
  let some m := (← instantiateMVars mE).nat? | return .continue
  let k := (m + 1).log2
  unless 2 ^ k = m + 1 && m > 0 do return .continue
  let h ← mkEqRefl (mkNatLit (m + 1))
  let pf := mkApp4 (mkConst ``land_lowmask) x mE (mkNatLit k) h
  return .done { expr := ← mkAppM ``HMod.hMod #[x, mkNatLit (2 ^ k)], proof? := some pf }

/-- `⟨n, h⟩ : Fin m` for numerals `n < m` as the literal `n` (definitionally equal), so that a
register written `m.reg ⟨1, h⟩` (an environment's `vars`) meets `m.reg 1`. -/
simproc_decl reduceFinMk (Fin.mk _ _) := fun e => do
  let_expr Fin.mk mE nE _ := e | return .continue
  let some m := (← instantiateMVars mE).nat? | return .continue
  let some n := (← instantiateMVars nE).nat? | return .continue
  unless n < m do return .continue
  let ty := mkApp (mkConst ``Fin) mE
  let inst ← synthInstance (mkApp2 (mkConst ``OfNat [0]) ty (mkRawNatLit n))
  return .done { expr := mkApp3 (mkConst ``OfNat.ofNat [0]) ty (mkRawNatLit n) inst }

/-- A word difference without wrap, as `BitVec.toNat_sub` leaves it. -/
theorem sub_mod64 {a n : Nat} (h : a ≤ n) (hn : n < 18446744073709551616) :
    (18446744073709551616 - a + n) % 18446744073709551616 = n - a := by omega

theorem sub_mod64' {a n : Nat} (h : a ≤ n) (hn : n < 18446744073709551616) :
    (n + (18446744073709551616 - a)) % 18446744073709551616 = n - a := by omega

/-- Word arithmetic as `Nat` arithmetic (`toNat`, constant shifts, low masks), then `omega`;
failing that, the `mod 2^64` of terms that do not wrap removed (side conditions by `omega`)
and `omega` again. `word_omega` in the goal, `word_omega at *` also in the hypotheses (where
the side conditions may use the hypothesis being rewritten, so `omega` runs on the hypotheses
first, before they are weakened). -/
syntax "word_omega" (" at" " *")? : tactic
macro_rules
  | `(tactic| word_omega) => `(tactic| (
      try simp -implicitDefEqProofs only [bitvec_to_nat, BitVec.toNat_shiftLeft,
        BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, BitVec.toNat_and,
        reduceLowMask, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd,
        BitVec.toNat_ofNat, BitVec.ofInt_ofNat, BitVec.ult, decide_eq_true_eq, BitVec.reduceXOr,
        Nat.reduceXor]
      first
        | done
        | omega
        | (simp (disch := omega) only [Nat.mod_eq_of_lt, sub_mod64, sub_mod64']
           first | done | omega)))
  | `(tactic| word_omega at *) => `(tactic| (
      try simp -implicitDefEqProofs only [bitvec_to_nat, BitVec.toNat_shiftLeft,
        BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, BitVec.toNat_and,
        reduceLowMask, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd,
        BitVec.toNat_ofNat, BitVec.ofInt_ofNat, BitVec.ult, decide_eq_true_eq, BitVec.reduceXOr,
        Nat.reduceXor] at *
      first
        | done
        | omega
        | (simp (disch := omega) only [Nat.mod_eq_of_lt, sub_mod64, sub_mod64'] at *
           first | done | omega)))

/-- Split every `if` of goal `g` and close each case by `close`; at most `budget` cases. The
hypotheses `piecewise` reverted stay in the goal while it is split, so their `if`s are split
too; `close` sees them introduced. -/
partial def splitClose (g : MVarId) (close : MVarId → TacticM Bool) (budget : IO.Ref Nat) :
    TacticM Bool := do
  let s ← saveState
  let (_, gi) ← g.intros
  if ← close gi then return true
  s.restore
  let some gs ← g.withContext (splitTarget? g) | return false
  if gs.length + (← budget.get) > 64 + 1 then return false
  budget.modify (· + gs.length - 1)
  for g' in gs do
    unless ← splitClose g' close budget do return false
  return true

def mentionsAny (e : Expr) (ns : Array Name) : Bool :=
  (e.find? fun x => match x with | .const c _ => ns.contains c | _ => false).isSome

/-- `@[zesu_piecewise]`: revert the hypotheses that mention a tagged function or an `if` (the
leaf's conditions), unfold the tagged functions in the goal, split. -/
def piecewise (g : MVarId) (close : MVarId → TacticM Bool) : TacticM Bool := g.withContext do
  let ns := zesuPiecewise (← getEnv)
  let mut hs := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← isProp d.type then
      let t ← instantiateMVars d.type
      if mentionsAny t ns || (t.find? (·.isAppOf ``ite)).isSome then hs := hs.push d.fvarId
  let tgt ← instantiateMVars (← g.getType)
  if hs.isEmpty && !mentionsAny tgt ns && !(tgt.find? (·.isAppOf ``ite)).isSome then return false
  let (_, g0) ← g.revert hs
  let mut g1 := g0
  for n in ns do
    g1 ← g1.withContext do
      if mentionsAny (← instantiateMVars (← g1.getType)) #[n] then
        return (← unfoldTarget g1 n)
      return g1
  let budget ← IO.mkRef 1
  splitClose g1 close budget

/-- Close by `rfl`, `omega` or `word_omega` (no splitting). A tactic that runs into a runtime
limit (recursion depth, heartbeats) counts as failing. -/
def closeArith (g : MVarId) : TacticM Bool := do
  for tac in [← `(tactic| rfl), ← `(tactic| omega), ← `(tactic| word_omega),
      ← `(tactic| word_omega at *)] do
    let s ← saveState
    let ok ← tryCatchRuntimeEx (return (← evalTacticAt tac g).isEmpty)
      fun e => do trace[leaf_check] "{tac}: {e.toMessageData}"; return false
    if ok then return true
    s.restore
  return false

/-- One arithmetic goal: as is, else by piecewise splitting. -/
def arithGoal (g : MVarId) : TacticM Bool := do
  if ← closeArith g then return true
  let s ← saveState
  if ← piecewise g closeArith then return true
  s.restore
  return false

/-- The equations `m.reg i = v` among the hypotheses for machine `m'` (the leaf's values) and
the source's register equations, as rewrite rules. -/
def regHyps : MetaM (Array Expr) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Eq 3 && ty.appFn!.appArg!.isAppOfArity ``Machine.reg 2 then
      -- not `m.reg i = m.reg i'` loops; a register defined by itself is skipped
      unless (ty.appArg!.find? (· == ty.appFn!.appArg!)).isSome do
        out := out.push d.toExpr
  return out

/-- Rewrite the goal and the hypotheses other than the register equations with them, then clear
the register equations (spent; they only slow the arithmetic down). -/
def rewriteRegs (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let mut thms : SimpTheorems := {}
  let hs ← regHyps
  for h in hs do
    thms ← thms.add (.fvar h.fvarId!) #[] h
  let mut others := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || hs.contains d.toExpr then continue
    if ← isProp d.type then others := others.push d.fvarId
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  try
    match ← simpGoal g ctx (simplifyTarget := true) (fvarIdsToSimp := others) with
    | (none, _) => return none
    | (some (_, g), _) => return some (← g.tryClearMany (hs.map (·.fvarId!)))
  catch _ => return some g

/-- Primitive projections (`g.2`) as projection functions (`g.m`), so that the two spellings of a
field are one atom for `omega` and one term for splitting. -/
def projFns (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun x => do
    let .proj S i s := x | return .continue
    let some info := getStructureInfo? (← getEnv) S | return .continue
    let some f := info.fieldNames[i]? | return .continue
    try return .done (← mkProjection s f) catch _ => return .continue)

def normProj (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g ← g.replaceTargetDefEq (← projFns (← instantiateMVars (← g.getType)))
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← isProp d.type then
      let t ← instantiateMVars d.type
      let t' ← projFns t
      if t' != t then g ← g.replaceLocalDeclDefEq d.fvarId t'
  return g

/-- A hypothesis arithmetic may use: a relation, an equation, a connective, a `∀` (the leaf's
conditions). The others (the run's `Match`, `SameOutside`, memory facts, atoms) are cleared before
normalising, which only weakens the goal. -/
def arithHyp (ty : Expr) : MetaM Bool := do
  let ty ← whnfR (← instantiateMVars ty)
  if ty.isForall then return true
  let some n := ty.getAppFn.constName? | return false
  return [``Eq, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Ne, ``Not, ``And, ``Or, ``Iff, ``True,
    ``False].contains n

/-- The arithmetic goals: normalised once, then each; fails naming the first one left open. -/
def arithAll (g : MVarId) : TacticM Bool := do
  let g ← g.withContext do
    let mut drop := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if (← isProp d.type) && !(← arithHyp d.type) then drop := drop.push d.fvarId
    g.tryClearMany drop
  let gs ← evalTacticAt (← `(tactic| (
    leaf_norm
    try measure_norm at *
    try simp only [Fin.isValue, Fin.reduceOfNat, reduceFinMk] at *))) g
  for g in gs do
    let some g ← rewriteRegs (← normProj g) | continue
    let gs' ← evalTacticAt (← `(tactic| (
      (try simp only [Fin.isValue, Fin.reduceOfNat, reduceFinMk] at *)
      try and_intros))) g
    for g' in gs' do
      unless ← arithGoal g' do
        throwError "leaf_check: arithmetic left open: {← g'.getType}\n{MessageData.ofGoal g'}"
  return true

/-! ## The target form -/

/-- The proof of the conjunction of the `(type, proof)` pairs, `True` at the end. -/
def andIntros (ps : List (Expr × Expr)) : Expr × Expr :=
  ps.foldr (fun (t, p) (accT, acc) => (mkAnd t accT, mkApp4 (mkConst ``And.intro) t accT p acc))
    (mkConst ``True, mkConst ``True.intro)

/-- A fact that arithmetic may close: a relation, an equation, an implication or a disjunction. -/
def arithLike (ty : Expr) : MetaM Bool := do
  let ty ← whnfR (← instantiateMVars ty)
  return (← isArith ty) || ty.isAppOfArity ``Eq 3 || ty.isAppOfArity ``Or 2 || ty.isForall ||
    ty.isAppOfArity ``Iff 2

/-- The goal `Form.A F g m'`: the variables as metavariables and one goal per part; the facts
closed first (hypotheses, step lemmas chained to `depth`), the variables still open read off
their register; the rest returned as one goal (their conjunction). -/
def targetForm (depth : Nat) (goal : MVarId) (known : IO.Ref (Array (Expr × Expr)))
    (deferred : IO.Ref (Array MVarId)) : MetaM MVarId :=
    goal.withContext do
  let some (σ, F, gg, m) ← formArgs? (← goal.getType) | throwError "leaf_check: target not a form"
  let some nv := (← whnfD (mkApp2 (mkConst ``Form.nv) σ F)).rawNatLit?
    | throwError "leaf_check: the form's variable count is not a numeral"
  let pcE ← whnfD (mkApp2 (mkConst ``Form.pc) σ F)
  let as ← (List.range nv).toArray.mapM fun j =>
    mkFreshExprMVar (mkConst ``Nat) (userName := Name.mkSimple s!"x{j}")
  let parts ← partsOf σ F gg (consChain as) m
  let (rs, ss, fs, _) ← parts.prop m
  let pcEq ← mkEq (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) (mkApp (mkConst ``Machine.pc) m)) pcE
  -- memory facts and atoms first: hypotheses and step lemmas fix the variables (linear facts
  -- and equations are left to arithmetic, never unified with a hypothesis)
  let mut fP : Array (Option Expr) := #[]
  for f in fs do
    fP := fP.push (← if ← arithLike f then pure none else closeFact depth f known deferred)
  -- variables still open: from `reg r = w (x j)`
  for a in as do
    if ← a.mvarId!.isAssigned then continue
    for (r, t) in parts.regs do
      let t' ← whnfR (← instantiateMVars t)
      if t'.isAppOfArity ``BitVec.ofNat 2 && t'.appArg! == a then
        let reg := mkApp2 (mkConst ``Machine.reg) m (← mkAppM ``Fin.ofNat #[mkNatLit 32, mkNatLit r])
        a.mvarId!.assign (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) reg)
        break
  for a in as do
    unless ← a.mvarId!.isAssigned do
      throwError "leaf_check: a variable of the target is determined by no fact or register"
  -- the rest, as one goal
  let mut rest : Array Expr := #[← instantiateMVars pcEq]
  for r in rs do rest := rest.push (← instantiateMVars r)
  for s in ss do rest := rest.push (← instantiateMVars s)
  for (f, p?) in fs.zip fP.toList do
    if p?.isNone then
      unless ← arithLike f do
        throwError "leaf_check: fact {← instantiateMVars f} closed by no hypothesis or step lemma"
      rest := rest.push (← instantiateMVars f)
  let bundleT := andOf rest.toList
  let bundle ← mkFreshExprMVar bundleT
  let ps := ((← conjuncts bundleT bundle).filter fun (ty, _) => !ty.isConstOf ``True).map (·.2)
  let next : StateT (List Expr) MetaM Expr := do
    let p :: tl ← get | throwError "leaf_check: bundle"
    set tl; return p
  let build : StateT (List Expr) MetaM Expr := do
    let ppc ← next
    let rp ← rs.mapM fun r => return (r, ← next)
    let sp ← ss.mapM fun s => return (s, ← next)
    let fp ← (fs.zip fP.toList).mapM fun (f, p?) => do
      match p? with
      | some p => return (f, p)
      | none => return (f, ← next)
    let (rT, rP) := andIntros rp
    let (sT, sP) := andIntros sp
    let (fT, fP') := andIntros fp
    let bodyP := mkApp4 (mkConst ``And.intro) rT (mkAnd sT fT) rP
      (mkApp4 (mkConst ``And.intro) sT fT sP fP')
    -- `Exs nv P₀` with `P_{k+1} = fun x => P_k (cons a_k x)`
    let body := Expr.lam `x (mkConst ``Vars)
      (mkAppN (mkConst ``Form.body) #[σ, F, gg, .bvar 0, m]) .default
    let exs (k : Nat) (P : Expr) := mkApp2 (mkConst ``Exs) (mkNatLit k) P
    let mut Ps : Array Expr := #[body]
    for k in [0:nv] do
      Ps := Ps.push (.lam `x (mkConst ``Vars)
        (mkApp Ps[k]! (mkApp2 (mkConst ``Vars.cons) as[k]! (.bvar 0))) .default)
    let mut p := bodyP
    for k' in [0:nv] do
      let k := nv - 1 - k'
      let pred := Expr.lam `a (mkConst ``Nat)
        (exs (nv - k - 1) (.lam `x (mkConst ``Vars)
          (mkApp Ps[k]! (mkApp2 (mkConst ``Vars.cons) (.bvar 1) (.bvar 0))) .default)) .default
      p := mkApp4 (mkConst ``Exists.intro [1]) (mkConst ``Nat) pred as[k]! p
    return mkApp4 (mkConst ``And.intro) pcEq (exs nv body) ppc p
  let (prf, _) ← build.run ps
  goal.assign (← instantiateMVars prf)
  return bundle.mvarId!

/-! ## `leaf_check` -/

def findForm : MetaM (Option FVarId) := do
  let mut found := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← formArgs? d.type).isSome then found := some d.fvarId
  return found

/-- `tac` closes `g`. -/
def closes (tac : TSyntax `tactic) (g : MVarId) : TacticM Bool := do
  let s ← saveState
  try
    if (← evalTacticAt tac g).isEmpty then return true
  catch _ => pure ()
  s.restore
  return false

/-- One goal of the exit: a target form, a postcondition or fact (hypothesis or step lemmas),
else arithmetic (pc, budget); a conjunction (a return's `Returns ∧ Post`) part by part. -/
partial def exitGoal (depth : Nat) (g : MVarId) (known : IO.Ref (Array (Expr × Expr)))
    (deferred : IO.Ref (Array MVarId)) : TacticM Bool := do
  let g ← match ← evalTacticAt (← `(tactic| try dsimp only)) g with
    | [g] => pure g
    | [] => return true
    | _ => return false
  g.withContext do
  let ty ← instantiateMVars (← g.getType)
  if (← formArgs? ty).isSome then
    let b ← targetForm depth g known deferred
    return ← arithAll b
  if let some p ← closeFact depth ty known deferred then
    g.assign p
    return true
  if (← whnfR ty).isAppOfArity ``And 2 then
    let gs ← evalTacticAt (← `(tactic| constructor)) g
    return ← gs.allM (exitGoal depth · known deferred)
  arithAll g

/-- `leaf_check` with step lemmas chained to `depth`. -/
def leafCheck (depth : Nat) : TacticM Unit := withMainContext do
  let t ← whnfR (← instantiateMVars (← getMainTarget))
  if t.isAppOfArity ``LeafGoal 5 then
    evalTactic (← `(tactic| (leaf_intro; intro g m hA hc; try dsimp only at hA hc ⊢)))
  let g ← getMainGoal
  let some h ← g.withContext findForm | throwError "leaf_check: the cut's assertion is not a form"
  let g ← openForm g h
  let [g] ← evalTacticAt (← `(tactic| zesu_facts)) g | throwError "leaf_check: facts"
  -- an infeasible path
  if ← closes (← `(tactic| (exfalso; leaf_norm; first | omega | word_omega at *))) g then
    replaceMainGoal []
    return
  let [gO, gB, gE] ← evalTacticAt (← `(tactic| refine ⟨?_, ?_, fun m' hm' he hso => ?_⟩)) g
    | throwError "leaf_check: not a leaf goal"
  unless ← closes (← `(tactic| oblig_auto)) gO do throwError "leaf_check: obligations"
  unless ← closes (← `(tactic| budget_auto)) gB do
    unless ← arithAll gB do throwError "leaf_check: budget"
  let [gE] ← evalTacticAt (← `(tactic| ((try dsimp only at he); (try simp only [ExitOk] at he))))
    gE | throwError "leaf_check: exit"
  let gs ← evalTacticAt (← `(tactic| (match_regs hm'; exit_intro))) gE
  let known ← IO.mkRef #[]
  let deferred ← IO.mkRef #[]
  for g in gs do
    unless ← exitGoal depth g known deferred do throwError "leaf_check: exit goal {← g.getType}"
  -- the step lemmas' arithmetic premises, each a goal of its own
  for d in ← deferred.get do
    if ← d.isAssigned then continue
    let ty ← instantiateMVars (← d.getType)
    if ty.hasExprMVar then throwError "leaf_check: a step premise is not determined: {ty}"
    unless ← arithAll d do throwError "leaf_check: step premise {ty}"
  replaceMainGoal []

@[tactic leafCheckCmd] def evalLeafCheck : Tactic := fun _ => leafCheck 2

/-- `leaf_check n`: step lemmas chained to depth `n` (`leaf_check 1` is the check of S25). -/
syntax (name := leafCheckDepthCmd) "leaf_check " num : tactic

@[tactic leafCheckDepthCmd] def evalLeafCheckDepth : Tactic := fun stx =>
  leafCheck stx[1].isNatLit?.get!

end ZesuExec.Vc
