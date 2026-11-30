import ZesuExec.Census.Exec
import ZesuExec.Vc.Tactics
import ZesuExec.Fn.Common

/-!
# Census plan and `census_diag` (programme plan S18, revision 3 addition)

A function with no contract gets the census plan `censusPlan`: every cut point's assertion says
only that the machine matches the generic state `censusState` (with the region shape, rodata and
`pc` facts `CutOK` needs); the budget is the constant `censusBudget`; every call goes to the
placeholder callee `placeholder` at the call's direct target (`Fn.calls`; entry 0 for an
indirect call) whose precondition is `False` (the leaf ends at the call and the callee's contract
is missing); the postcondition is `True`.

`census_diag F := img, f` (constants; optionally `only [pc, …]`) evaluates the census run of every cut point
with compiled code, adds its leaves as the constant `F.L_<pc>` (as `sym_run` adds `_leaves`, with
no kernel theorem: the census proves nothing about the run), defines `F.plan`, and tries
`leaf_diag` on the `LeafGoal` of every leaf through `zesu_auto`'s `tryItem`. It writes one JSON
line (to the file `ZESU_CENSUS_OUT` names, else stdout) per cut point (`cutrun`, leaves, milliseconds) and per leaf (`ok`, the residual text whose
`class <c> <head>` names the first stage left open and the head symbol of its first open goal,
milliseconds) as it goes, so a run killed for time or memory keeps what it printed. Under this
plan the residual says what a contract must supply for the leaf: an obligation fact (`oblig`),
the next cut's assertion (`cut`), a callee contract (`callee-pre`), and so on.
-/

namespace ZesuExec.Census
open Lean Elab Command Meta
open ZesuExec ZesuExec.Sym ZesuExec.Vc

def censusBudget : Nat := 2 ^ 40

/-- The generic state's `Env` at cut `pc` for machine `m`: variables are registers, region 0 is
the frame `[sp - frame, sp)` at entry and `[sp, sp + frame)` after the prologue. -/
def censusEnv (f : Fn) (pc : Nat) (m : Machine) : Env :=
  Fn.entryEnv m [(m.reg 2 - BitVec.ofNat 64 (if pc = f.entry then f.frame else 0), f.frame)]

def censusCut (img : Image) (f : Fn) (pc : Nat) : Cut Unit where
  pc := pc
  S := censusState f pc
  A := fun _ m => Env.WF (censusEnv f pc m) (censusState f pc) ∧
    Match (censusEnv f pc m) (censusState f pc) m ∧ RodataLoaded img m ∧ m.pc.toNat = pc
  env := fun _ m => censusEnv f pc m
  budget := fun _ _ => censusBudget

/-- A callee with no contract: precondition `False`. Reducible, so that `field_auto` sees its
entry as the literal it was given. -/
abbrev placeholder (img : Image) (entry : Nat) : Callee Unit img where
  entry := entry
  bound := 0
  Pre := fun _ _ _ => False
  Post := fun _ _ _ _ => True
  spec := fun _ _ _ _ h => h.elim

/-- `calls`: the placeholder callee of each direct call by return address (a literal list, so
that `exit_intro`'s `rfl` exposes the placeholder with its literal entry); other calls get entry
0. -/
def censusPlan (img : Image) (f : Fn) (tbl : List (Nat × List Leaf))
    (calls : List (Nat × Callee Unit img)) : Plan Unit img where
  cuts := f.cuts.map (censusCut img f)
  fuel := f.fuel
  leaves := fun pc => ((tbl.find? (·.1 == pc)).map (·.2)).getD []
  callee := fun r => match calls.find? (·.1 == r) with
    | some (_, k) => some k
    | none => some (placeholder img 0)
  Post := fun _ _ => True

/-- A string as a JSON string literal. -/
def jsonStr (s : String) : String := (Json.str s).compress

/-- This process's peak resident set in MiB (`VmHWM`), 0 where `/proc` has none. -/
def peakMiB : IO Nat := do
  try
    for l in (← IO.FS.lines "/proc/self/status") do
      if l.startsWith "VmHWM:" then
        return (((l.drop 6).trimAscii.toString.splitOn " ").headD "0").toNat! / 1024
    return 0
  catch _ => return 0

syntax (name := censusDiagCmd) "census_diag " ident " := " ident ", " ident (" only " term)? :
  command

@[command_elab censusDiagCmd]
unsafe def elabCensusDiag : CommandElab := fun stx => do
  let fn := (← getCurrNamespace) ++ stx[1].getId
  let imgN ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[3]
  let fN ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[5]
  let imgS : Term := mkIdent (`_root_ ++ imgN)
  let fS : Term := mkIdent (`_root_ ++ fN)
  -- the frontend captures a command's stdout until the command ends: lines go to the file
  -- `ZESU_CENSUS_OUT` names (appended, flushed per line), else to stdout
  let out ← match ← IO.getEnv "ZESU_CENSUS_OUT" with
    | some p => IO.FS.Stream.ofHandle <$> IO.FS.Handle.mk p .append
    | none => IO.getStdout
  let natList := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  let leafList := mkApp (mkConst ``List [0]) (mkConst ``Leaf)
  let cuts ← liftTermElabM do
    let e ← Term.elabTermEnsuringType (← `(Fn.cuts $fS)) natList
    Term.synthesizeSyntheticMVarsNoPostponing
    evalExpr (List Nat) natList (← instantiateMVars e)
  let onlyPcs ← match stx[6].getOptional? with
    | some o => liftTermElabM do
      let e ← Term.elabTermEnsuringType o[1] natList
      Term.synthesizeSyntheticMVarsNoPostponing
      evalExpr (List Nat) natList (← instantiateMVars e)
    | none => pure cuts
  -- the runs
  let mut tbl : Array (Nat × Name) := #[]
  let mut nLeaves : Array Nat := #[]
  for pc in cuts do
    let t0 ← IO.monoMsNow
    let lname := fn ++ Name.mkSimple s!"L_{hexNat pc}"
    let n ← liftTermElabM do
      let e ← Term.elabTermEnsuringType
        (← `(censusLeaves $imgS $fS $(Syntax.mkNumLit (toString pc)))) leafList
      Term.synthesizeSyntheticMVarsNoPostponing
      let ls ← evalExpr (List Leaf) leafList (← instantiateMVars e)
      let dv : DefinitionVal :=
        { name := lname, levelParams := [], type := leafList, value := toExpr ls,
          hints := .regular 0, safety := .safe }
      addAndCompile (.defnDecl dv)
      pure ls.length
    tbl := tbl.push (pc, lname)
    nLeaves := nLeaves.push n
    out.putStrLn s!"\{\"cutrun\":{pc},\"leaves\":{n},\"ms\":{(← IO.monoMsNow) - t0}}"
    out.flush
  -- the plan
  let calls ← liftTermElabM do
    let ty ← Term.elabType (← `(List (Nat × Nat)))
    let e ← Term.elabTermEnsuringType (← `(Fn.calls $fS)) ty
    Term.synthesizeSyntheticMVarsNoPostponing
    evalExpr (List (Nat × Nat)) ty (← instantiateMVars e)
  let callsTxt := ", ".intercalate (calls.map fun (r, t) =>
    s!"({r}, ZesuExec.Census.placeholder {rootTxt imgN} {t})")
  let tblTxt := ", ".intercalate (tbl.toList.map fun (pc, n) => s!"({pc}, {rootTxt n})")
  let planTxt := s!"def {rootTxt (fn ++ `plan)} := ZesuExec.Census.censusPlan {rootTxt imgN} {rootTxt fN} [{tblTxt}] [{callsTxt}]"
  elabCommand (← liftCoreM (parseTxt `command planTxt))
  -- leaf_diag on every leaf
  -- a wall limit per leaf (`ZESU_CENSUS_LEAF_SECS`, default 120): a cancel token the kernel and
  -- the elaborator check, set by a timer task
  let leafSecs := ((← IO.getEnv "ZESU_CENSUS_LEAF_SECS").bind String.toNat?).getD 120
  let tAll ← IO.monoMsNow
  -- restart after a hang the cancel token does not reach (`tools/zmap/census.py` kills the job
  -- when its output stalls): `ZESU_CENSUS_FROM` is the ordinal of the first leaf to try (in cut
  -- order), `ZESU_CENSUS_SKIP` the ordinals (comma-separated) not to try again
  let fromK := ((← IO.getEnv "ZESU_CENSUS_FROM").bind String.toNat?).getD 0
  let skipK := (((← IO.getEnv "ZESU_CENSUS_SKIP").getD "").splitOn ",").filterMap String.toNat?
  let mut done := 0
  let mut k := 0
  for h : i in [0:cuts.length] do
    let pc := cuts[i]
    unless onlyPcs.contains pc do continue
    for j in [0:nLeaves[i]!] do
      k := k + 1
      if k - 1 < fromK || skipK.contains (k - 1) then continue
      let t0 ← IO.monoMsNow
      let ln := leafItem fn (pc - cuts.headD pc) j
      -- a heartbeat or recursion limit or the wall limit inside `leaf_diag` is an exception
      -- `tryItem` does not catch (`CommandElabM`'s `catch` does): record it as the leaf's
      -- residual and restore the state
      let saved ← get
      let tk ← IO.CancelToken.new
      let timer ← IO.asTask (prio := .dedicated) do
        for _ in [0:leafSecs] do
          if ← IO.checkCanceled then return
          IO.sleep 1000
        tk.set
      let err ← try
          withReader ({ · with cancelTk? := some tk })
            (tryItem fn ln (leafGoalTxt fn i pc j) (← `(tactic| leaf_diag)))
          pure none
        catch e =>
          set saved
          if e.isInterrupt then pure (some s!"class timeout wall; {leafSecs} s")
          else
            let msg := (((← e.toMessageData.toString).splitOn "\n").headD "")
            pure (some ((if (msg.splitOn "heartbeats").length > 1 then
              "class timeout heartbeats; " else "class error; ") ++
              String.ofList (msg.toList.take 160)))
      IO.cancel timer
      let last := (zesuExt.getEntries (← getEnv)).head?
      let (ok, res) := match err with
        | some msg => (false, msg)
        | none => match last with
          | some (.attempt _ n ok r) => if n == ln then (ok, r) else (false, "no attempt recorded")
          | _ => (false, "no attempt recorded")
      done := done + 1
      out.putStrLn s!"\{\"leaf\":{j},\"k\":{k - 1},\"pc\":{pc},\"ok\":{ok},\"residual\":{jsonStr res},\"ms\":{(← IO.monoMsNow) - t0},\"hwm_mib\":{← peakMiB}}"
      out.flush
  out.putStrLn s!"\{\"diag_done\":true,\"leaves\":{done},\"ms\":{(← IO.monoMsNow) - tAll}}"
  out.flush

end ZesuExec.Census
