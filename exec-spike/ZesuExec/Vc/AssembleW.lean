import ZesuExec.Vc.Assemble
import ZesuExec.Vc.SoundW
import ZesuExec.Vc.Tactics

/-!
# Obligation framework commands for plans with callee summaries

`zesu_planw`, `zesu_autow` and `zesu_assemblew` are `zesu_plan`, `zesu_auto` and `zesu_assemble`
for a `PlanW` (runs by `runWith`). The items and their statements:

* `F.cut_<off> : CutOK F.plan.toPlan F.plan.cuts[i]!`;
* `F.leaf_<off>_<j>` for a leaf without summarised calls:
  `LeafGoal F.plan.toPlan F.plan.cuts[i]! ((F.plan.wleaves <pc>)[j]!).leaf`, for a leaf with calls:
  `LeafGoalC F.plan F.plan.cuts[i]! (F.plan.wleaves <pc>)[j]!`;
* `F.call_<off>_<k> : CallGoal F.plan F.plan.cuts[i]! (F.plan.callsAt <pc>)[k]!`.

`<off>` is the cut's offset from the plan's entry in hex (`Vc/Assemble`, `planEntry`).
`F.reach_from` / `F.reach` come from `vc_soundW`; the run equations are checked by `Eq.refl`, or
by the theorem `F.run_<off>` when it exists (`runProof?`), and `hpos` and the call-free test of
each leaf by kernel `decide`. `zesu_autow` is the query of `zesu_auto` (`Vc/Assemble`, programme
plan S38.2): it tries `cut_auto`, `leaf_diag` (`leaf_auto` in one pass) on leaves without calls
and `leafc_auto` on the others, and adds nothing. `unsafe` only evaluates the plan to
list its items. A `PlanW` has no alt cuts (`Cut.alt`; `vc_soundW` gives every cut at a pc the
leaves `wleaves pc`): the commands reject a cut with alt `k > 0`. `zesu_planw F (x) over E := P`
is a `PlanW` over a variable image, as for `zesu_plan` (`Vc/Assemble`): items `∀ x, …` with
`F.plan x`, tactics after `intro x`, assembled by `vc_soundW_of E hsub (F.plan x)`.
-/

namespace ZesuExec.Vc
open Lean Elab Command Meta
open ZesuExec.Sym

def callItem (fn : Name) (off k : Nat) : Name := fn ++ Name.mkSimple s!"call_{hexNat off}_{k}"

def planTxt (fn : Name) (arg : Option String := none) : String := planRef fn arg

def cutGoalTxtW (fn : Name) (i : Nat) (arg : Option String := none) : String :=
  s!"ZesuExec.Vc.CutOK {planTxt fn arg}.toPlan {cutTxt fn i arg}"

def leafGoalTxtW (fn : Name) (i pc j : Nat) (plain : Bool) (arg : Option String := none) :
    String :=
  let p := planTxt fn arg
  if plain then
    s!"ZesuExec.Vc.LeafGoal {p}.toPlan {cutTxt fn i arg} ((({p}.wleaves {pc})[{j}]!).leaf)"
  else
    s!"ZesuExec.Vc.LeafGoalC {p} {cutTxt fn i arg} (({p}.wleaves {pc})[{j}]!)"

def callGoalTxt (fn : Name) (i pc k : Nat) (arg : Option String := none) : String :=
  s!"ZesuExec.Vc.CallGoal {planTxt fn arg} {cutTxt fn i arg} (({planTxt fn arg}.callsAt {pc})[{k}]!)"

/-- Per cut point: pc, whether each leaf is free of summarised calls, the number of distinct calls. -/
structure CutW where
  pc : Nat
  plain : Array Bool
  calls : Nat
  deriving Inhabited

unsafe def evalCutsW (fn : Name) (pp : Option PlanParam) : TermElabM (Array CutW × Array CutInfo) := do
  let p := planTxt fn (evalArg pp)
  let ty ← inferType (planAt fn pp (mkConst ((pp.map (·.runImg)).getD .anonymous)))
  unless (← whnfR ty).isAppOfArity ``PlanW 2 do throwError "zesu: {fn}.plan is not a PlanW"
  let natNat ← elabClosed "List (Nat × Nat × Nat)"
  let cs ← evalExpr (List (Nat × Nat × Nat)) natNat
    (← elabClosed s!"{p}.cuts.map (fun c => (c.pc, c.alt.idx, c.S.steps))" natNat)
  let leafTy ← elabClosed "List ZesuExec.Sym.LeafW"
  let callTy ← elabClosed "List ZesuExec.Sym.CallRec"
  let mut ws : Array CutW := #[]
  let mut infos : Array CutInfo := #[]
  for (pc, alt, s0) in cs do
    unless alt == 0 do
      throwError "zesu: {fn}.plan is a PlanW, which has no alt cuts; the cut at 0x{hexNat pc} \
        has alt {alt} (alt cuts need a Plan)"
    if infos.any (·.pc == pc) then throwError "zesu: two cut points at 0x{hexNat pc}"
    if let some (e, _, _) := cs.head? then
      if pc < e then
        throwError "zesu: the cut at 0x{hexNat pc} lies before the entry cut 0x{hexNat e} \
          (item names are offsets from the first cut)"
    let ls ← evalExpr (List LeafW) leafTy (← elabClosed s!"{p}.wleaves {pc}" leafTy)
    let calls ← evalExpr (List CallRec) callTy (← elabClosed s!"{p}.callsAt {pc}" callTy)
    ws := ws.push { pc, plain := ls.toArray.map (·.calls.isEmpty), calls := calls.length }
    infos := infos.push { pc, leaves := ls.toArray.map fun lw =>
      let l := lw.leaf
      let (e, t, ts) := exitInfo l.exit
      { exit := e, target := t, targetSym := ts, steps := l.S.steps - s0,
        conds := l.conds.length, obligs := l.obligs.length : LeafInfo } }
  pure (ws, infos)

/-- `leaf_auto` for a leaf through summarised calls (`LeafGoalC`); rules below and in
function files. Placeholder: fails. -/
syntax (name := leafcAuto) "leafc_auto" : tactic
macro_rules | `(tactic| leafc_auto) => `(tactic| fail "leafc_auto: no rule closed the goal")

syntax (name := zesuPlanWCmd) "zesu_planw " ident (zesuPlanImg)? " := " term : command
syntax (name := zesuAutoWCmd) "zesu_autow " ident : command
syntax (name := zesuAssembleWCmd) "zesu_assemblew " ident : command

@[command_elab zesuPlanWCmd]
unsafe def elabZesuPlanW : CommandElab := fun stx => do
  let (fn, pp) ← elabPlanDef "zesu_planw" stx
  let (ws, cuts) ← liftTermElabM (evalCutsW fn pp)
  modifyEnv (zesuExt.addEntry · (.plan fn cuts))
  let mut msg := s!"{fn}: {cuts.size} cut points"
  for c in ws do
    msg := msg ++ s!"\n  0x{hexNat c.pc}: {c.plain.size} leaves \
      ({(c.plain.filter (!·)).size} through summarised calls), {c.calls} calls"
  logInfo msg

@[command_elab zesuAutoWCmd]
unsafe def elabZesuAutoW : CommandElab := fun stx => do
  let fn ← fnName stx[1]
  unless (planOf? (← getEnv) fn).isSome do throwError "zesu_autow: no plan for {fn}"
  let pp := planParam? (← getEnv) fn
  let a := stmtArg pp
  let (ws, _) ← liftTermElabM (evalCutsW fn pp)
  let mut items : Array AutoItem := #[]
  for h : i in [0:ws.size] do
    let c := ws[i]
    let off := c.pc - ws[0]!.pc
    items := items.push (← autoItem pp (cutItem fn off) (cutGoalTxtW fn i a)
      (← `(tactic| cut_auto)) "cut_auto")
    for h : j in [0:c.plain.size] do
      let plain := c.plain[j]
      let tac ← if plain then `(tactic| leaf_diag) else `(tactic| leafc_auto)
      let genTac := if plain then "leaf_diag" else "leafc_auto"
      items := items.push (← autoItem pp (leafItem fn off j) (leafGoalTxtW fn i c.pc j plain a)
        tac genTac)
  autoQuery "zesu_autow" fn items

/-- A kernel `decide` proof of the proposition `txt`. -/
def decideTxt (txt : String) : TermElabM Expr := do
  let p ← elabClosed txt (mkSort .zero)
  let inst ← synthInstance (mkApp (mkConst ``Decidable) p)
  pure (mkApp3 (mkConst ``of_decide_eq_true) p inst
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)))

@[command_elab zesuAssembleWCmd]
unsafe def elabZesuAssembleW : CommandElab := fun stx => do
  let fn ← fnName stx[1]
  unless (planOf? (← getEnv) fn).isSome do throwError "zesu_assemblew: no plan for {fn}"
  let pp := planParam? (← getEnv) fn
  let a := stmtArg pp
  let (ws, _) ← liftTermElabM (evalCutsW fn pp)
  let env ← getEnv
  let autos : Array Name := (zesuEntries env).filterMap fun
    | .attempt f n true _ => if f == fn then some n else none
    | _ => none
  let mut items : Array (Name × Name × String) := #[]
  for h : i in [0:ws.size] do
    let c := ws[i]
    let off := c.pc - ws[0]!.pc
    let cn := cutItem fn off
    items := items.push (cn, Name.mkSimple cn.getString!, stmtTxt pp (cutGoalTxtW fn i a))
    for h : j in [0:c.plain.size] do
      let ln := leafItem fn off j
      items := items.push (ln, Name.mkSimple ln.getString!,
        stmtTxt pp (leafGoalTxtW fn i c.pc j c.plain[j] a))
    for k in [0:c.calls] do
      let kn := callItem fn off k
      items := items.push (kn, Name.mkSimple kn.getString!, stmtTxt pp (callGoalTxt fn i c.pc k a))
  let mut manual := #[]
  let mut opens := #[]
  for (n, _, txt) in items do
    match env.find? n with
    | some ci =>
      let ok ← liftTermElabM do
        let ty ← elabClosed txt (mkSort .zero)
        isDefEq ci.type ty
      unless ok do throwError "zesu_assemblew: {n} does not state `{txt}`"
      unless autos.contains n || autoModule env n do manual := manual.push n
    | none => opens := opens.push n
  let openName := fn ++ `Open
  let fields := items.filter (opens.contains ·.1) |>.map fun (_, f, txt) => s!"\n  {f} : {txt}"
  let structTxt := s!"structure {rootTxt openName} : Prop" ++
    (if fields.isEmpty then "" else " where" ++ String.join fields.toList)
  elabCommand (← liftCoreM (parseTxt `command structTxt))
  -- a plan over a variable image: each run equation without a theorem as `F.run_<off>`, closed
  -- at the run image (`addRunThm`); a closed plan checks them inline below
  if pp.isSome then
    for h : i in [0:ws.size] do
      let rn := runItem fn (ws[i].pc - ws[0]!.pc)
      unless (← getEnv).contains rn do
        addRunThm fn rn pp true i s!"{planTxt fn a}.wleaves {ws[i].pc}" ``LeafW
  liftTermElabM <| withPlan fn pp true fun xs σ img P vc => do
    let xi := xs.extract 0 1
    let vcTy ← inferType vc
    let cutTy := mkApp (mkConst ``Cut) σ
    let cutsE ← elabClosed s!"{planTxt fn a}.cuts"
    let n := ws.size
    let cutE (i : Nat) : TermElabM Expr := elabClosed (cutTxt fn i a)
    let predOf (t : Expr) : TermElabM Expr :=
      forallBoundedTelescope t (some 2) fun xs b => mkLambdaFVars #[xs[0]!] b
    let b1 := vcTy.bindingBody!
    let b2 := b1.bindingBody!
    let b3 := b2.bindingBody!
    let b4 := b3.bindingBody!
    let hrunsTy := vcTy.bindingDomain!
    let hposTy := b1.bindingDomain!
    let hcutTy := b2.bindingDomain!
    let hcallTy := b3.bindingDomain!
    let hleafTy := b4.bindingDomain!
    let leafListTy := mkApp (mkConst ``List [0]) (mkConst ``LeafW)
    let hruns ← allOfIdx cutTy (← predOf hrunsTy) cutsE n fun i => do
      let ls ← elabClosed s!"{planTxt fn a}.wleaves {ws[i]!.pc}"
      match ← runProof? fn ws[i]!.pc (ws[i]!.pc - ws[0]!.pc) 0
          ((← predOf hrunsTy).beta #[← cutE i]) ls xi with
      | some p => pure p
      | none =>
        pure (mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) leafListTy)
          (mkApp2 (mkConst ``Option.some [0]) leafListTy ls))
    let hposInst ← synthInstance (mkApp (mkConst ``Decidable) hposTy)
    let hpos := mkApp3 (mkConst ``of_decide_eq_true) hposTy hposInst
      (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
    withLocalDeclD `o (mkConst openName) fun o => do
      let proofOf (name : Name) : Expr :=
        if opens.contains name then
          mkAppN (mkApp (mkConst (openName ++ Name.mkSimple name.getString!)) o) xi
        else mkAppN (mkConst name) xi
      let hcut ← allOfIdx cutTy (← predOf hcutTy) cutsE n fun i =>
        pure (proofOf (cutItem fn (ws[i]!.pc - ws[0]!.pc)))
      let hcall ← allOfIdx cutTy (← predOf hcallTy) cutsE n fun i => do
        let c := ws[i]!
        let ci ← cutE i
        let Q ← withLocalDeclD `x (mkConst ``CallRec) fun x => do
          mkLambdaFVars #[x] (mkAppN (mkConst ``CallGoal) #[σ, img, P, ci, x])
        let cs ← elabClosed s!"{planTxt fn a}.callsAt {c.pc}"
        allOfIdx (mkConst ``CallRec) Q cs c.calls fun k => pure (proofOf (callItem fn (c.pc - ws[0]!.pc) k))
      let hleaf ← allOfIdx cutTy (← predOf hleafTy) cutsE n fun i => do
        let c := ws[i]!
        let ci ← cutE i
        let Q ← withLocalDeclD `l (mkConst ``LeafW) fun l => do
          mkLambdaFVars #[l] (mkAppN (mkConst ``LeafGoalW) #[σ, img, P, ci, l])
        let ls ← elabClosed s!"{planTxt fn a}.wleaves {c.pc}"
        allOfIdx (mkConst ``LeafW) Q ls c.plain.size fun j => do
          let pf := proofOf (leafItem fn (c.pc - ws[0]!.pc) j)
          let lj := s!"(({planTxt fn a}.wleaves {c.pc})[{j}]!)"
          if c.plain[j]! then
            mkAppM ``LeafGoalW.of_plain #[← decideTxt s!"{lj}.calls = []", pf]
          else
            mkAppM ``LeafGoalW.of_calls #[← decideTxt s!"{lj}.calls ≠ []", pf]
      let concl := b4.bindingBody!
      let val ← mkLambdaFVars (xs.push o) (mkApp5 vc hruns hpos hcut hcall hleaf)
      let ty ← mkForallFVars (xs.push o) concl
      addDecl (.thmDecl { name := fn ++ `reach_from, levelParams := [], type := ty, value := val })
      if opens.isEmpty then
        let v ← mkLambdaFVars xs (mkApp (mkAppN (mkConst (fn ++ `reach_from)) xs)
          (mkConst (openName ++ `mk)))
        let ty ← mkForallFVars xs concl
        addDecl (.thmDecl { name := fn ++ `reach, levelParams := [], type := ty, value := v })
  modifyEnv (zesuExt.addEntry · (.assembled fn manual opens))
  logInfo s!"{fn}: {items.size} items, {items.size - manual.size - opens.size} auto, \
    {manual.size} manual, {opens.size} open"

open Lean.Elab.Tactic in
/-- `leafc_intro`: `LeafGoalC σ img P c l` with the cut unfolded and the leaf evaluated. -/
syntax (name := leafcIntroCmd) "leafc_intro" : tactic

open Lean.Elab.Tactic in
/-- `call_intro`: `CallGoal σ img P c call` with the cut unfolded and the call evaluated. -/
syntax (name := callIntroCmd) "call_intro" : tactic

/-- The goal `t` (`LeafGoalC` / `CallGoal` of the plan `P`) for a plan over a variable image (`P`
has a free variable): unfolded once, with `P.F0` replaced by its value, so that `decide` on the
conditions it passes to `Env.Agree` meets no free variable. Otherwise `t`. -/
def closeF0 (P t : Expr) : MetaM Expr := do
  unless P.hasFVar do return t
  let some t ← unfoldDefinition? t | return t
  Meta.transform t (pre := fun e => do
    if e.isAppOfArity ``PlanW.F0 3 then return .done (← whnf e) else return .continue)

open Lean.Elab.Tactic in
@[tactic leafcIntroCmd] unsafe def evalLeafCIntro : Tactic := fun _ => withMainContext do
  let g ← getMainGoal
  let t ← whnfR (← instantiateMVars (← g.getType))
  unless t.isAppOfArity ``LeafGoalC 5 do throwError "leafc_intro: goal is not `LeafGoalC`"
  let a := t.getAppArgs
  let c ← unfoldCut a[3]!
  let l ← evalClosed LeafW (mkConst ``LeafW) a[4]!
  replaceMainGoal [← g.replaceTargetDefEq
    (← closeF0 a[2]! (mkAppN (mkConst ``LeafGoalC) #[a[0]!, a[1]!, a[2]!, c, l]))]

open Lean.Elab.Tactic in
@[tactic callIntroCmd] unsafe def evalCallIntro : Tactic := fun _ => withMainContext do
  let g ← getMainGoal
  let t ← whnfR (← instantiateMVars (← g.getType))
  unless t.isAppOfArity ``CallGoal 5 do throwError "call_intro: goal is not `CallGoal`"
  let a := t.getAppArgs
  let c ← unfoldCut a[3]!
  let k ← evalClosed CallRec (mkConst ``CallRec) a[4]!
  replaceMainGoal [← g.replaceTargetDefEq
    (← closeF0 a[2]! (mkAppN (mkConst ``CallGoal) #[a[0]!, a[1]!, a[2]!, c, k]))]

/-- A leaf through summarised calls, as `leaf_auto`: the assertion facts, then either the leaf is
infeasible (its conditions moved back to the cut's `Env` by `SBool.conds_agree`, checked by
`decide`) or `oblig_auto`, `budget_auto` and the exit goal close. -/
macro_rules
  | `(tactic| leafc_auto) => `(tactic| (
      leafc_intro
      intro g m hA env' hag hc0
      try dsimp only at hA hag hc0 ⊢
      zesu_facts
      first
        | (have hc := SBool.conds_agree hag (by decide) hc0
           clear hc0
           exfalso
           first
             | (leaf_norm; first | omega | bv_omega | (simp_all [zesu_simp]; done))
             | (sym_simp at hc
                try simp only [zesu_simp] at hc
                simp at hc
                simp only [*] at hc
                first | (simp at hc; done) | (simp_all; done)))
        | (refine ⟨?_, ?_, fun hcalls k m' hrun hm' he hso => ?_⟩
           · oblig_auto
           · budget_auto
           · try dsimp only at he
             match_regs hm'
             exit_intro
             all_goals (try dsimp only)
             all_goals leaf_norm
             all_goals (and_intros <;> field_auto))))

end ZesuExec.Vc
