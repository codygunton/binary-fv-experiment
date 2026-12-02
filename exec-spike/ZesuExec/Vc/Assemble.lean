import Lean
import ZesuExec.Vc.Sound

/-!
# Obligation framework: commands (programme plan S2 step 4)

* `zesu_plan F := P` adds `def F.plan := P` (a `Plan σ img`), evaluates its cut points and the
  leaves of each with compiled code, and records them in `zesuExt`.
* `zesu_auto F` is a query, run on demand and never in a built module (programme plan S38.2):
  it tries `cut_auto` on `CutOK` of every cut point and `leaf_diag` (`leaf_auto`'s stages in one
  pass that names the first stage left open) on `LeafGoal` of every leaf that has no theorem yet,
  adds nothing, and prints which items close (with the tactic of their generated theorem, the
  one it tried) and, for the others, the number of remaining goals and the head symbol of the
  first, or the tactic's error (for a leaf, its residual class). `python3 -m zmap autoleaves F`
  runs it and writes the closed items as the generated files `Fn/<F>/Auto<k>.lean`, each item the
  fixed text `theorem F.leaf_<off>_<i> : LeafGoal … := by leaf_diag` (or `cut_auto`): `leaf_diag`
  is what `zesu_auto` always proved its leaves with, and `leaf_auto` is not a superset of it (it
  fails when `dsimp` already closes the goal, e.g. at a cut whose assertion is `False`). The options
  `zesu.autoJson` (a file for the result as JSON), `zesu.autoShards` and `zesu.autoShard` (try
  only the items whose index among those without a theorem is `autoShard` modulo `autoShards`)
  serve that tool.
* `zesu_assemble F` takes the theorems `F.cut_<off>` / `F.leaf_<off>_<i>` that exist (hand-written
  ones are `manual`, those of a generated `Auto<k>` module `auto`), makes the missing ones the
  fields of `structure F.Open : Prop`, and adds `theorem F.reach_from (o : F.Open)` by
  `vc_sound`, and `theorem F.reach` when nothing is missing.
  `vc_sound`'s four hypotheses are the theorems `F.reach_runs`, `F.reach_pos`, `F.reach_cuts` and
  `F.reach_leaves` (the last two take `o`), each its own declaration.

Item names (programme plan S31 step 3): `<off>` is the offset of the cut point's pc from the
plan's entry, in lower-case hex (`planEntry`: the pc of the plan's first cut, its entry cut; the
function's entry that `zesu-status` reports). `zesu_plan` rejects a cut before the entry cut. So
an item's name survives a move of the function; `tools/zmap/names.py` makes the same names.

The statements are fixed: `F.cut_<off> : CutOK F.plan F.plan.cuts[i]!` and
`F.leaf_<off>_<j> : LeafGoal F.plan F.plan.cuts[i]! (F.plan.leaves <pc>)[j]!` where `i` is the
index of the cut point at `pc`. The run equation `run … = some (F.plan.leaves pc)` of a cut is
the theorem `F.run_<off>` when it exists (`runProof?`; its `run` arguments and leaf list must match
the conjunct's by `isDefEq` on the arguments, never by unfolding `run`, else assembly fails naming
the cut), so the kernel compares arguments instead of evaluating the run again. Otherwise
`zesu_assemble` adds `F.run_<off>`, stating the conjunct, proved by `Eq.refl` (the kernel
re-evaluates the run, as `sym_run` does). `hpos` is proved by kernel `decide`.

Every run equation and each of the four hypotheses is a declaration of its own (programme plan
S38.2 step 3), so the kernel checks each with its own caches, freed after it, and in parallel
where Lean checks theorems asynchronously; in one declaration the caches of all of them are live
at once.

Alt cuts (S28-engine-2): `zesu_plan` rejects two cuts with the same pc and alt (`Cut.alt`) and
records the leaves per (pc, alt). A cut with alt `k > 0` names its items with `_a<k>` after the
offset: `F.cut_<off>_a<k> : CutOK F.plan F.plan.cuts[i]!`,
`F.leaf_<off>_a<k>_<j> : LeafGoal F.plan F.plan.cuts[i]! (F.plan.leavesAlt <pc> <k>)[j]!`, and its
run theorem is `F.run_<off>_a<k>`; the items of alt `0` keep the names above.

A plan over a variable image (programme plan S38.4): `zesu_plan F (x) over E := P` adds
`def F.plan (x : ZesuExec.Image) := P` and records `x` and the constant `E` (the image its runs
are evaluated over, a sub-image of `x`) in `zesuPlanParamExt`. Its cut points and leaves are
evaluated at `F.plan E`. Every item statement is `∀ (x : ZesuExec.Image), <statement>` with
`F.plan x` for `F.plan`, and its generated tactic starts with `intro x`. `zesu_assemble F`
proves everything under `x : Image` and `hsub : E.Sub x` by `vc_sound_of E hsub (F.plan x)`:
the four hypotheses, `F.reach_from` and `F.reach` take `x` and `hsub` first
(`F.reach : ∀ x, E.Sub x → ∀ c ∈ (F.plan x).cuts, …`); a generated `F.run_<off>` is stated at
`F.plan E`, closed (`addRunThm`).
`unsafe` is confined to the evaluation of the plan's cut points and leaves; nothing it computes
is trusted.
-/

namespace ZesuExec.Vc
open Lean Elab Command Meta
open ZesuExec.Sym

/-- One leaf of a recorded plan, for `zesu-status`. `steps` counts from the cut point; `target`
is the exit address when it is a literal, `targetSym` the symbolic target otherwise. -/
structure LeafInfo where
  exit : String
  target : Option Nat
  targetSym : Option String
  steps : Nat
  conds : Nat
  obligs : Nat
  deriving Inhabited, Repr

structure CutInfo where
  pc : Nat
  leaves : Array LeafInfo
  /-- `Cut.alt` of the cut -/
  alt : Nat := 0
  deriving Inhabited, Repr

inductive Entry
  /-- a plan registered by `zesu_plan` for the function `fn` -/
  | plan (fn : Name) (cuts : Array CutInfo)
  /-- a `zesu_auto` attempt on the item `item` (a constant name) -/
  | attempt (fn item : Name) (ok : Bool) (residual : String)
  /-- `zesu_assemble`: items taken from hand-written theorems, and the open items -/
  | assembled (fn : Name) (manual opens : Array Name)
  deriving Inhabited, Repr

initialize zesuExt : SimplePersistentEnvExtension Entry Unit ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun _ _ => ()
    addImportedFn := fun _ => () }

/-- Every entry: imported modules in order, then this module's. -/
def zesuEntries (env : Environment) : Array Entry := Id.run do
  let mut out := #[]
  for i in [0:env.header.moduleNames.size] do
    out := out ++ zesuExt.getModuleEntries env i
  out ++ (zesuExt.getEntries env).reverse.toArray

def planOf? (env : Environment) (fn : Name) : Option (Array CutInfo) :=
  (zesuEntries env).findSome? fun | .plan f cs => if f == fn then some cs else none | _ => none

/-- A plan over a variable image (`zesu_plan F (x) over E := P`): the function `fn`, the binder
`x` and the run image `E`. -/
structure PlanParam where
  fn : Name
  binder : Name
  runImg : Name
  deriving Inhabited, Repr

initialize zesuPlanParamExt : SimplePersistentEnvExtension PlanParam Unit ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun _ _ => ()
    addImportedFn := fun _ => () }

def planParam? (env : Environment) (fn : Name) : Option PlanParam := Id.run do
  let mut out := (zesuPlanParamExt.getEntries env).find? (·.fn == fn)
  for i in [0:env.header.moduleNames.size] do
    if out.isSome then break
    out := (zesuPlanParamExt.getModuleEntries env i).find? (·.fn == fn)
  out

/-- An item's statement `goal`: under `∀ (x : ZesuExec.Image),` for a plan over a variable image. -/
def stmtTxt (pp : Option PlanParam) (goal : String) : String :=
  match pp with
  | none => goal
  | some p => s!"∀ ({p.binder} : ZesuExec.Image), {goal}"

/-- The argument of `F.plan` in item statements (the binder) and in evaluation (the run image). -/
def stmtArg (pp : Option PlanParam) : Option String := pp.map (·.binder.toString)
def evalArg (pp : Option PlanParam) : Option String := pp.map fun p => "_root_." ++ p.runImg.toString

/-- `F.plan` as an expression, applied to `img` for a plan over a variable image. -/
def planAt (fn : Name) (pp : Option PlanParam) (img : Expr) : Expr :=
  if pp.isSome then mkApp (mkConst (fn ++ `plan)) img else mkConst (fn ++ `plan)

def hexNat (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- `_a<k>` after the pc in the item names of a cut with alt `k > 0`, empty for alt `0`. -/
def altSfx (alt : Nat) : String := if alt == 0 then "" else s!"_a{alt}"

/-- The entry of a recorded plan: the pc of its first cut (its entry cut). -/
def planEntry (cuts : Array CutInfo) : Nat := (cuts[0]?.map (·.pc)).getD 0

/-- `F.cut_<off>` (`F.cut_<off>_a<k>`), `off` the cut's offset from the plan's entry. -/
def cutItem (fn : Name) (off : Nat) (alt : Nat := 0) : Name :=
  fn ++ Name.mkSimple s!"cut_{hexNat off}{altSfx alt}"
def leafItem (fn : Name) (off j : Nat) (alt : Nat := 0) : Name :=
  fn ++ Name.mkSimple s!"leaf_{hexNat off}{altSfx alt}_{j}"
def runItem (fn : Name) (off : Nat) (alt : Nat := 0) : Name :=
  fn ++ Name.mkSimple s!"run_{hexNat off}{altSfx alt}"

/-- Fully qualified source text of a name. -/
def rootTxt (n : Name) : String := "_root_." ++ n.toString

/-- `F.plan` as source text; for a plan over a variable image, applied to `arg` (`stmtArg`,
`evalArg`). -/
def planRef (fn : Name) (arg : Option String := none) : String :=
  match arg with
  | none => rootTxt (fn ++ `plan)
  | some a => s!"({rootTxt (fn ++ `plan)} {a})"

def cutTxt (fn : Name) (i : Nat) (arg : Option String := none) : String :=
  s!"({planRef fn arg}.cuts[{i}]!)"

def cutGoalTxt (fn : Name) (i : Nat) (arg : Option String := none) : String :=
  s!"ZesuExec.Vc.CutOK {planRef fn arg} {cutTxt fn i arg}"

/-- The leaf list of the cut at `pc` with alt `alt`, as source text (`Plan.leavesOf`). -/
def leavesTxt (fn : Name) (pc : Nat) (alt : Nat := 0) (arg : Option String := none) : String :=
  if alt == 0 then s!"{planRef fn arg}.leaves {pc}"
  else s!"{planRef fn arg}.leavesAlt {pc} {alt}"

def leafGoalTxt (fn : Name) (i pc j : Nat) (alt : Nat := 0) (arg : Option String := none) :
    String :=
  s!"ZesuExec.Vc.LeafGoal {planRef fn arg} {cutTxt fn i arg} (({leavesTxt fn pc alt arg})[{j}]!)"

/-- Placeholder until plan S4: fails, leaving the goal open. S4 adds `macro_rules`. -/
syntax (name := leafAuto) "leaf_auto" : tactic
/-- Placeholder until plan S4: fails, leaving the goal open. S4 adds `macro_rules`. -/
syntax (name := cutAuto) "cut_auto" : tactic
macro_rules | `(tactic| leaf_auto) => `(tactic| fail "leaf_auto: no automation before plan S4")
macro_rules | `(tactic| cut_auto) => `(tactic| fail "cut_auto: no automation before plan S4")
/-- `leaf_auto`'s stages in one pass (implemented in `Vc/Tactics`): closes the goal when they all
close, else fails with the residual class of the first stage left open as its message. -/
syntax (name := leafDiagCmd) "leaf_diag" : tactic
/-- A leaf whose two ends are `Vc.Form`s (implemented in `Vc/LeafCheck`; programme plan S25):
`leaf_auto` and `leaf_diag` try it; without `Vc/LeafCheck` imported it fails. -/
syntax (name := leafCheckCmd) "leaf_check" : tactic

def parseTxt (cat : Name) (s : String) : CoreM Syntax := do
  match Parser.runParserCategory (← getEnv) cat s with
  | .ok stx => pure stx
  | .error e => throwError "zesu: cannot parse `{s}`: {e}"

def elabClosed (s : String) (ty? : Option Expr := none) : TermElabM Expr := do
  let e ← Term.elabTerm (← parseTxt `term s) ty?
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar then throwError "zesu: `{s}` has metavariables"
  pure e

def exitInfo : Exit → String × Option Nat × Option String
  | .at pc => ("at", some pc, none)
  | .call t _ => ("call", some t, none)
  | .callInd t _ => ("callInd", none, some (reprStr t))
  | .ret t => ("ret", none, some (reprStr t))
  | .jumpInd t => ("jumpInd", none, some (reprStr t))

/-- `(x) over E` of a plan over a variable image. -/
syntax zesuPlanImg := " (" ident ")" " over " term
syntax (name := zesuPlanCmd) "zesu_plan " ident (zesuPlanImg)? " := " term : command
syntax (name := zesuAutoCmd) "zesu_auto " ident : command
syntax (name := zesuAssembleCmd) "zesu_assemble " ident : command

/-- The function id `F` named in the current namespace. -/
def fnName (id : Syntax) : CommandElabM Name := return (← getCurrNamespace) ++ id.getId

/-- The definition of `F.plan` for `zesu_plan` / `zesu_planw` (`cmd`) and its `PlanParam`:
`def F.plan := P`, or, with `(x) over E`, `def F.plan (x : ZesuExec.Image) := P` and `E`
recorded (it must elaborate to a constant image). -/
def elabPlanDef (cmd : String) (stx : Syntax) : CommandElabM (Name × Option PlanParam) := do
  let fn ← fnName stx[1]
  if (planOf? (← getEnv) fn).isSome then throwError "{cmd}: {fn} already has a plan"
  let pid := mkIdent (`_root_ ++ fn ++ `plan)
  let body : Term := ⟨stx[4]⟩
  let some o := stx[2].getOptional? | do
    elabCommand (← `(command| def $pid := $body))
    return (fn, none)
  let x : Ident := ⟨o[1]⟩
  let E ← liftTermElabM do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize o[4] (some (mkConst ``Image)))
    let some c := e.constName? | throwError "{cmd}: the run image `{o[4]}` is not a constant"
    pure c
  elabCommand (← `(command| def $pid ($x : ZesuExec.Image) := $body))
  let p : PlanParam := { fn, binder := x.getId, runImg := E }
  modifyEnv (zesuPlanParamExt.addEntry · p)
  return (fn, some p)

@[command_elab zesuPlanCmd]
unsafe def elabZesuPlan : CommandElab := fun stx => do
  let (fn, pp) ← elabPlanDef "zesu_plan" stx
  let p := planRef fn (evalArg pp)
  let cuts ← liftTermElabM do
    let ty ← inferType (planAt fn pp (mkConst ((pp.map (·.runImg)).getD .anonymous)))
    unless (← whnfR ty).isAppOfArity ``Plan 2 do throwError "zesu_plan: {fn}.plan is not a Plan"
    let natNat ← elabClosed "List (Nat × Nat × Nat)"
    let cs ← evalExpr (List (Nat × Nat × Nat)) natNat
      (← elabClosed s!"{p}.cuts.map (fun c => (c.pc, c.alt.idx, c.S.steps))" natNat)
    let leafTy ← elabClosed "List ZesuExec.Sym.Leaf"
    let mut out : Array CutInfo := #[]
    for (pc, alt, s0) in cs do
      if out.any (fun c => c.pc == pc && c.alt == alt) then
        throwError "zesu_plan: two cut points at 0x{hexNat pc}{if alt == 0 then "" else s!" with alt {alt}"}"
      if let some (e, _, _) := cs.head? then
        if pc < e then
          throwError "zesu_plan: the cut at 0x{hexNat pc} lies before the entry cut 0x{hexNat e} \
            (item names are offsets from the first cut)"
      -- each cut's leaf list gets its own heartbeat budget (rule 2's limit, not the plan's total)
      let ls ← withCurrHeartbeats do
        evalExpr (List Leaf) leafTy (← elabClosed (leavesTxt fn pc alt (evalArg pp)) leafTy)
      let infos := ls.toArray.map fun l =>
        let (e, t, ts) := exitInfo l.exit
        { exit := e, target := t, targetSym := ts, steps := l.S.steps - s0,
          conds := l.conds.length,
          obligs := l.obligs.length : LeafInfo }
      out := out.push { pc, alt, leaves := infos }
    pure out
  modifyEnv (zesuExt.addEntry · (.plan fn cuts))
  let mut msg := s!"{fn}: {cuts.size} cut points"
  for c in cuts do
    msg := msg ++ s!"\n  0x{hexNat c.pc}{if c.alt == 0 then "" else s!" alt {c.alt}"}: {c.leaves.size} leaves"
  logInfo msg

/-- Try `tac` on the goal `goalTxt`; on success add theorem `name` (only with `add`). A proof with
a placeholder (an error recovered inside the tactic) is a failure, and so is a tactic stopped by a
runtime limit (heartbeats, recursion depth). A failure leaves no messages and records the
remaining goals' count and the first one's head symbol, or the tactic's error. -/
def tryItem (fn name : Name) (goalTxt : String) (tac : Syntax) (add : Bool := true) :
    CommandElabM Unit := do
  let (ok, residual) ← liftTermElabM do
    let ty ← elabClosed goalTxt (mkSort .zero)
    let mv ← mkFreshExprMVar ty
    let saved ← saveState
    let msgs := (← getThe Core.State).messages
    let fail (r : String) : TermElabM (Bool × String) := do
      saved.restore; modifyThe Core.State ({ · with messages := msgs }); return (false, r)
    let res ← tryCatchRuntimeEx
      (do
        let gs ← Term.withoutErrToSorry <| Tactic.run mv.mvarId! <|
          Tactic.withoutRecover (Tactic.evalTactic tac)
        pure (Except.ok gs))
      fun e => pure (Except.error e)
    match res with
    | .ok [] =>
      let v ← instantiateMVars mv
      if v.hasMVar || v.hasSorry then return ← fail "1 goal; incomplete proof"
      if add then addDecl (.thmDecl { name, levelParams := [], type := ty, value := v })
      return (true, "")
    | .ok (g :: gs) =>
      let head ← ppExpr ((← instantiateMVars (← g.getType)).getAppFn)
      fail s!"{gs.length + 1} goals; head {head}"
    | .error e =>
      let msg := ((← e.toMessageData.toString).splitOn "\n").headD ""
      fail s!"1 goal; head {← ppExpr ty.getAppFn}; {String.ofList (msg.toList.take 160)}"
  modifyEnv (zesuExt.addEntry · (.attempt fn name ok residual))

/-- A theorem of a generated `Auto<k>` module (`zmap autoleaves`, programme plan S38.2). -/
def autoModule (env : Environment) (n : Name) : Bool :=
  match (env.getModuleIdxFor? n).bind (env.header.moduleNames[·.toNat]?) with
  | some (.str _ s) =>
    let cs := s.toList
    cs.take 4 == "Auto".toList && cs.length > 4 && (cs.drop 4).all Char.isDigit
  | _ => false

/-- One item `zesu_auto` tries: its name and statement, the tactic tried, and the tactic of the
theorem `zmap autoleaves` generates when it closes. -/
structure AutoItem where
  name : Name
  goal : String
  tac : Syntax
  genTac : String

/-- The item `name` with statement `goal` (over `F.plan x` for a plan over a variable image,
`stmtArg`) and tactic `tac` (`genTac` as text): for a plan over a variable image, the statement
under `∀ (x : ZesuExec.Image),` and the tactics after `intro x`. -/
def autoItem (pp : Option PlanParam) (name : Name) (goal : String) (tac : TSyntax `tactic)
    (genTac : String) : CommandElabM AutoItem := do
  match pp with
  | none => return { name, goal, tac, genTac }
  | some p =>
    return { name, goal := stmtTxt pp goal, genTac := s!"intro {p.binder}; {genTac}",
             tac := ← `(tactic| (intro $(mkIdent p.binder):ident; $tac)) }

register_option zesu.autoJson : String := {
  defValue := ""
  descr := "zesu_auto: write the query's result as JSON to this file (zmap autoleaves)" }
register_option zesu.autoShards : Nat := {
  defValue := 1
  descr := "zesu_auto: the number of shards the items are split into" }
register_option zesu.autoShard : Nat := {
  defValue := 0
  descr := "zesu_auto: the shard this run tries (index modulo zesu.autoShards)" }

/-- The query of `zesu_auto` (`cmd`) over `items`: tries each item without a theorem (of this
run's shard) and adds nothing; prints the items that close and the residual of the others;
writes the JSON of `zesu.autoJson`. A runtime exception of one item is its residual. -/
def autoQuery (cmd : String) (fn : Name) (items : Array AutoItem) : CommandElabM Unit := do
  let opts ← getOptions
  let n := max 1 (zesu.autoShards.get opts)
  let k := zesu.autoShard.get opts
  let mut rows : Array Json := #[]
  let mut lines := ""
  let mut nOk := 0
  let mut idx := 0
  for it in items do
    if (← getEnv).contains it.name then continue
    idx := idx + 1
    if (idx - 1) % n != k then continue
    let saved ← get
    let (ok, res) ← try
        tryItem fn it.name it.goal it.tac (add := false)
        pure <| match (zesuExt.getEntries (← getEnv)).head? with
          | some (.attempt _ m ok r) => if m == it.name then (ok, r) else (false, "no attempt")
          | _ => (false, "no attempt")
      catch e =>
        set saved
        let msg := ((← e.toMessageData.toString).splitOn "\n").headD ""
        pure (false, "1 goal; error; " ++ String.ofList (msg.toList.take 160))
    if ok then nOk := nOk + 1
    lines := lines ++ (if ok then s!"\n  closed {it.name} by {it.genTac}" else s!"\n  open {it.name}: {res}")
    rows := rows.push <| Json.mkObj [("name", toJson it.name.toString), ("goal", toJson it.goal),
      ("tactic", toJson it.genTac), ("ok", toJson ok), ("residual", toJson res)]
  let shard := if n == 1 then "" else s!" (shard {k} of {n})"
  logInfo s!"{fn}: {cmd} would close {nOk} of {rows.size} items{shard}{lines}"
  let path := zesu.autoJson.get opts
  unless path.isEmpty do
    IO.FS.writeFile path <| (Json.mkObj [("fn", toJson fn.toString), ("shard", toJson k),
      ("shards", toJson n), ("items", toJson (items.map (·.name.toString))),
      ("tried", Json.arr rows)]).compress ++ "\n"

@[command_elab zesuAutoCmd]
def elabZesuAuto : CommandElab := fun stx => do
  let fn ← fnName stx[1]
  let some cuts := planOf? (← getEnv) fn | throwError "zesu_auto: no plan for {fn}"
  let pp := planParam? (← getEnv) fn
  let a := stmtArg pp
  let entry := planEntry cuts
  let mut items : Array AutoItem := #[]
  for h : i in [0:cuts.size] do
    let c := cuts[i]
    items := items.push (← autoItem pp (cutItem fn (c.pc - entry) c.alt) (cutGoalTxt fn i a)
      (← `(tactic| cut_auto)) "cut_auto")
    for j in [0:c.leaves.size] do
      items := items.push (← autoItem pp (leafItem fn (c.pc - entry) j c.alt)
        (leafGoalTxt fn i c.pc j c.alt a) (← `(tactic| leaf_diag)) "leaf_diag")
  autoQuery "zesu_auto" fn items

/-- A proof of `∀ x ∈ l, Q x` (by `forall_mem_of_idx`) from the proofs `pf i : Q l[i]!` for
`i < n`, where `n` is the length of `l`; the kernel checks that the length is `n`. -/
def allOfIdx (α Q l : Expr) (n : Nat) (pf : Nat → TermElabM Expr) : TermElabM Expr := do
  let inst ← synthInstance (mkApp (mkConst ``Inhabited [1]) α)
  let Qi := mkApp4 (mkConst ``idxQ) α inst Q l
  let natTy := mkConst ``Nat
  let mut chain := mkConst ``True.intro
  for k' in [0:n] do
    let k := n - 1 - k'
    let tail ← mkListLit natTy ((List.range' (k + 1) (n - k - 1)).map mkNatLit)
    let rest := mkApp2 (mkConst ``AllL) natTy Qi
    chain := mkApp4 (mkConst ``And.intro) (mkApp Qi (mkNatLit k)) (mkApp rest tail) (← pf k) chain
  pure (mkApp5 (mkConst ``forall_mem_of_idx) α inst Q l chain)

/-! A run depends on its stop list only through membership, so a `sym_run` theorem over another
list with the same members as the plan's cut pcs states the plan's run equation `F.run_<off>`
(`(run_stops (contains_eq h₁ h₂) _ _ _).trans thm`). -/

theorem go_stops {img : Image} {c c' : List Nat} (h : ∀ p, c.contains p = c'.contains p) :
    ∀ fuel st pc S cs os, go img c fuel st pc S cs os = go img c' fuel st pc S cs os := by
  intro fuel
  induction fuel with
  | zero => intro st pc S cs os; rfl
  | succ n ih => intro st pc S cs os; simp only [go, h pc, ih]

theorem run_stops {img : Image} {c c' : List Nat} (h : ∀ p, c.contains p = c'.contains p)
    (fuel pc : Nat) (S : SState) : run img c fuel pc S = run img c' fuel pc S :=
  go_stops h fuel false pc S [] []

theorem contains_eq {a b : List Nat} (h1 : ∀ x ∈ a, x ∈ b) (h2 : ∀ x ∈ b, x ∈ a) (p : Nat) :
    a.contains p = b.contains p := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  exact ⟨h1 p, h2 p⟩

/-- The proof of the run equation `want` of the cut at `pc` (offset `off` from the plan's entry)
with alt `alt` by the theorem `fn.run_<off>` (`fn.run_<off>_a<k>` for alt `k > 0`), if it
exists. Both statements must be `f a₁ … aₙ = some l` with the same head `f` (`run` or
`runWith`); the arguments are compared with `want`'s, the theorem's `l` with `ls` (the cut's leaf
list as the items state it), by `isDefEq`; `f` itself is never unfolded. For a plan over a
variable image, `img` is `#[x]` and a theorem `∀ x, …` is taken at `x`. -/
def runProof? (fn : Name) (pc off alt : Nat) (want ls : Expr) (img : Array Expr := #[]) :
    TermElabM (Option Expr) := do
  let rn := runItem fn off alt
  let some ci := (← getEnv).find? rn | return none
  let (ty, pf) ← if !img.isEmpty && ci.type.isForall then
      pure (← instantiateForall ci.type img, mkAppN (mkConst rn) img)
    else pure (ci.type, mkConst rn)
  let parts (e : Expr) : TermElabM (Option (Expr × Array Expr × Expr)) := do
    let e ← instantiateMVars (← whnfR e)
    let some (_, lhs, rhs) := e.eq? | return none
    let some (_, l) := (← whnfR rhs).app2? ``Option.some | return none
    return some (lhs.getAppFn, lhs.getAppArgs, l)
  let fail : TermElabM (Option Expr) :=
    throwError "zesu_assemble: {rn} does not state the run equation of the cut at 0x{hexNat pc}\
      {if alt == 0 then "" else s!" with alt {alt}"} (same function, arguments and leaves)"
  let some (f₁, as₁, _) ← parts want | fail
  let some (f₂, as₂, l₂) ← parts ty | fail
  unless f₁.isConst && f₁ == f₂ && as₁.size == as₂.size do return ← fail
  for (a, b) in as₁.zip as₂ do
    unless ← isDefEq a b do return ← fail
  unless ← isDefEq ls l₂ do return ← fail
  return some pf

/-- The context of the soundness theorem of plan `fn`: `k xs σ img P vc`. For a closed plan `xs`
is empty, `P` is `fn.plan` over `img` and `vc` is `vc_sound P` (`vc_soundW P` with `w`). For a
plan over a variable image (`PlanParam`), under the locals `x : Image` and `hsub : E.Sub x`
(`xs = #[x, hsub]`), `P` is `fn.plan x`, `img` is `x` and `vc` is `vc_sound_of E hsub P`
(`vc_soundW_of`). -/
def withPlan {α : Type} (fn : Name) (pp : Option PlanParam) (w : Bool)
    (k : Array Expr → Expr → Expr → Expr → Expr → TermElabM α) : TermElabM α := do
  let go (xs : Array Expr) (P : Expr) (vc : Expr → Expr → Expr → Expr) : TermElabM α := do
    let pty ← whnfR (← inferType P)
    let #[σ, img] := pty.getAppArgs | throwError "zesu: {fn}.plan is not a Plan or PlanW"
    k xs σ img P (vc σ img P)
  match pp with
  | none =>
    go #[] (mkConst (fn ++ `plan)) fun σ img P =>
      mkApp3 (mkConst (if w then `ZesuExec.Vc.vc_soundW else ``vc_sound)) σ img P
  | some p =>
    withLocalDeclD p.binder (mkConst ``Image) fun x => do
      let E := mkConst p.runImg
      withLocalDeclD `hsub (mkApp2 (mkConst ``Image.Sub) E x) fun hsub =>
        go #[x, hsub] (mkApp (mkConst (fn ++ `plan)) x) fun σ img P =>
          mkAppN (mkConst (if w then `ZesuExec.Vc.vc_soundW_of else ``vc_sound_of)) #[σ, img, E, hsub, P]

/-- The predicate of `∀ c ∈ P.cuts, Q c` (a hypothesis of `vc_sound`), as `fun c => Q c`. -/
def cutPred (t : Expr) : MetaM Expr :=
  forallBoundedTelescope t (some 2) fun xs b => mkLambdaFVars #[xs[0]!] b

/-- Adds `rn` (`F.run_<off>`): the run equation of cut `i` (the conjunct of `vc`'s first
hypothesis at `cutTxt fn i`), proved by `Eq.refl` of `some ls` with `ls` the cut's leaf list
`lsTxt` (of `leafTy`s), a declaration and an elaboration context of its own. For a plan over a
variable image it is stated at the run image `E`, closed, so the kernel evaluates the run with its
caches (with the binder free in the run's arguments it re-evaluates them at every step);
`runProof?` takes it at the binder by conversion. -/
def addRunThm (fn rn : Name) (pp : Option PlanParam) (w : Bool) (i : Nat) (lsTxt : String)
    (leafTy : Name) : CommandElabM Unit :=
  liftTermElabM <| withPlan fn pp w fun xs _ _ _ vc => do
    let close (e : Expr) : Expr := match pp, xs[0]? with
      | some p, some x => e.replaceFVar x (mkConst p.runImg)
      | _, _ => e
    let vcTy ← inferType vc
    let want := close ((← cutPred vcTy.bindingDomain!).beta #[← elabClosed (cutTxt fn i (stmtArg pp))])
    let ls := close (← elabClosed lsTxt)
    let listTy := mkApp (mkConst ``List [0]) (mkConst leafTy)
    let pf := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) listTy)
      (mkApp2 (mkConst ``Option.some [0]) listTy ls)
    addDecl (.thmDecl { name := rn, levelParams := [], type := want, value := pf })

@[command_elab zesuAssembleCmd]
def elabZesuAssemble : CommandElab := fun stx => do
  let fn ← fnName stx[1]
  let some cuts := planOf? (← getEnv) fn | throwError "zesu_assemble: no plan for {fn}"
  let env ← getEnv
  let pp := planParam? env fn
  let a := stmtArg pp
  let autos : Array Name := (zesuEntries env).filterMap fun
    | .attempt f n true _ => if f == fn then some n else none
    | _ => none
  -- items: (name, field, statement text)
  let mut items : Array (Name × Name × String) := #[]
  for h : i in [0:cuts.size] do
    let c := cuts[i]
    let cn := cutItem fn (c.pc - planEntry cuts) c.alt
    items := items.push (cn, Name.mkSimple cn.getString!, stmtTxt pp (cutGoalTxt fn i a))
    for j in [0:c.leaves.size] do
      let ln := leafItem fn (c.pc - planEntry cuts) j c.alt
      items := items.push (ln, Name.mkSimple ln.getString!,
        stmtTxt pp (leafGoalTxt fn i c.pc j c.alt a))
  -- check the statements of existing theorems
  let mut manual := #[]
  let mut opens := #[]
  for (n, _, txt) in items do
    match env.find? n with
    | some ci =>
      let ok ← liftTermElabM do
        let ty ← elabClosed txt (mkSort .zero)
        isDefEq ci.type ty
      unless ok do throwError "zesu_assemble: {n} does not state `{txt}`"
      unless autos.contains n || autoModule env n do manual := manual.push n
    | none => opens := opens.push n
  -- the structure of open items
  let openName := fn ++ `Open
  let fields := items.filter (opens.contains ·.1) |>.map fun (_, f, txt) => s!"\n  {f} : {txt}"
  let structTxt := s!"structure {rootTxt openName} : Prop" ++
    (if fields.isEmpty then "" else " where" ++ String.join fields.toList)
  elabCommand (← liftCoreM (parseTxt `command structTxt))
  -- each run equation without a theorem: `F.run_<off>` by `Eq.refl` (`addRunThm`)
  for h : i in [0:cuts.size] do
    let c := cuts[i]
    let rn := runItem fn (c.pc - planEntry cuts) c.alt
    unless (← getEnv).contains rn do
      addRunThm fn rn pp false i (leavesTxt fn c.pc c.alt a) ``Leaf
  liftTermElabM <| withPlan fn pp false fun xs σ img P vc => do
    let vcTy ← inferType vc
    -- the image binder (items, run theorems) and every binder (the four hypotheses, `reach`)
    let xi := xs.extract 0 1
    let use (n : Name) : Expr := mkAppN (mkConst n) xs
    let cutTy := mkApp (mkConst ``Cut) σ
    let cutsE := mkApp3 (mkConst ``Plan.cuts) σ img P
    let n := cuts.size
    let cutE (i : Nat) : TermElabM Expr := elabClosed (cutTxt fn i a)
    let hrunsTy := vcTy.bindingDomain!
    let hposTy := vcTy.bindingBody!.bindingDomain!
    let hcutTy := vcTy.bindingBody!.bindingBody!.bindingDomain!
    let hleafTy := vcTy.bindingBody!.bindingBody!.bindingBody!.bindingDomain!
    let addThm (name : Name) (type value : Expr) : TermElabM Unit := do
      let type ← mkForallFVars xs type
      let value ← mkLambdaFVars xs value
      addDecl (.thmDecl { name, levelParams := [], type, value })
    let hruns ← allOfIdx cutTy (← cutPred hrunsTy) cutsE n fun i => do
      let c := cuts[i]!
      let ls ← elabClosed (leavesTxt fn c.pc c.alt a)
      let some p ← runProof? fn c.pc (c.pc - planEntry cuts) c.alt
          ((← cutPred hrunsTy).beta #[← cutE i]) ls xi
        | throwError "zesu_assemble: no run theorem for the cut at 0x{hexNat c.pc}"
      pure p
    addThm (fn ++ `reach_runs) hrunsTy hruns
    let hposInst ← synthInstance (mkApp (mkConst ``Decidable) hposTy)
    addThm (fn ++ `reach_pos) hposTy (mkApp3 (mkConst ``of_decide_eq_true) hposTy hposInst
      (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)))
    let openTy := mkConst openName
    withLocalDeclD `o openTy fun o => do
      let proofOf (name : Name) : Expr :=
        if opens.contains name then
          mkAppN (mkApp (mkConst (openName ++ Name.mkSimple name.getString!)) o) xi
        else mkAppN (mkConst name) xi
      let hcut ← allOfIdx cutTy (← cutPred hcutTy) cutsE n fun i =>
        pure (proofOf (cutItem fn (cuts[i]!.pc - planEntry cuts) cuts[i]!.alt))
      addThm (fn ++ `reach_cuts) (← mkForallFVars #[o] hcutTy) (← mkLambdaFVars #[o] hcut)
      let hleaf ← allOfIdx cutTy (← cutPred hleafTy) cutsE n fun i => do
        let c := cuts[i]!
        let ci ← cutE i
        let Q ← withLocalDeclD `l (mkConst ``Leaf) fun l => do
          mkLambdaFVars #[l] (mkAppN (mkConst ``LeafGoal) #[σ, img, P, ci, l])
        let ls ← elabClosed (leavesTxt fn c.pc c.alt a)
        allOfIdx (mkConst ``Leaf) Q ls c.leaves.size fun j =>
          pure (proofOf (leafItem fn (c.pc - planEntry cuts) j c.alt))
      addThm (fn ++ `reach_leaves) (← mkForallFVars #[o] hleafTy) (← mkLambdaFVars #[o] hleaf)
      let concl := vcTy.bindingBody!.bindingBody!.bindingBody!.bindingBody!
      let val ← mkLambdaFVars #[o] (mkApp4 vc (use (fn ++ `reach_runs))
        (use (fn ++ `reach_pos)) (mkApp (use (fn ++ `reach_cuts)) o)
        (mkApp (use (fn ++ `reach_leaves)) o))
      let ty ← mkForallFVars #[o] concl
      addThm (fn ++ `reach_from) ty val
      if opens.isEmpty then
        addThm (fn ++ `reach) concl (mkApp (use (fn ++ `reach_from)) (mkConst (openName ++ `mk)))
  modifyEnv (zesuExt.addEntry · (.assembled fn manual opens))
  logInfo s!"{fn}: {items.size} items, {items.size - manual.size - opens.size} auto, \
    {manual.size} manual, {opens.size} open"

end ZesuExec.Vc
