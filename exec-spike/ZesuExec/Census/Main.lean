import ZesuExec.Census.Exec

/-!
# `zesu-census`: the S18 run census of one function (compiled `censusGo`, no proof)

`zesu-census <input>` reads lines `entry <n>`, `cuts <n>…`, `words <hex>` (8-digit groups from
the entry), `rodata <hex>` (`.rodata` from `Layout.rodataLo`), and optionally `only <n>…` (the
cut points to run from; default all). It runs `censusGo` from every cut point, counting leaves
without keeping them, and prints JSON lines: a header, a `progress` line every 2^17 leaves, one
line per cut point when its run ends, and `done` at the end. A run killed for time or memory
leaves its last `progress` or cut line as the record (`tools/zmap/census.py`).
-/

open ZesuExec ZesuExec.Sym ZesuExec.Census

structure Tally where
  leaves : Nat := 0
  atCut : Nat := 0
  call : Nat := 0
  callInd : Nat := 0
  ret : Nat := 0
  jumpInd : Nat := 0
  /-- leaves with at least one census step (a load or store the generic state cannot place) -/
  havoc : Nat := 0
  outside : Nat := 0
  fuel : Nat := 0
  stuck : Nat := 0
  unreachable : Nat := 0
  /-- leaves `Sym.run` itself produces: no census step, no census stop -/
  exact : Nat := 0
  maxSteps : Nat := 0
  conds : Nat := 0
  obligs : Nat := 0

def Tally.add (a : Tally) (l : CLeaf) : Tally :=
  let e := l.leaf.exit
  let un := l.leaf.obligs.any fun | .unreachable _ => true | _ => false
  { a with
    leaves := a.leaves + 1
    atCut := a.atCut + (match e, l.stop with | .at _, .none => if un then 0 else 1 | _, _ => 0)
    call := a.call + (match e with | .call .. => 1 | _ => 0)
    callInd := a.callInd + (match e with | .callInd .. => 1 | _ => 0)
    ret := a.ret + (match e with | .ret _ => 1 | _ => 0)
    jumpInd := a.jumpInd + (match e with | .jumpInd _ => 1 | _ => 0)
    havoc := a.havoc + (if l.havoc > 0 then 1 else 0)
    outside := a.outside + (if l.stop == .outside then 1 else 0)
    fuel := a.fuel + (if l.stop == .fuel then 1 else 0)
    stuck := a.stuck + (if l.stop == .stuck then 1 else 0)
    unreachable := a.unreachable + (if un then 1 else 0)
    exact := a.exact + (if l.havoc == 0 && l.stop == .none then 1 else 0)
    maxSteps := max a.maxSteps l.leaf.S.steps
    conds := a.conds + l.leaf.conds.length
    obligs := a.obligs + l.leaf.obligs.length }

def Tally.json (a : Tally) : String :=
  s!"\"leaves\":{a.leaves},\"exact\":{a.exact},\"at\":{a.atCut},\"call\":{a.call}," ++
  s!"\"callInd\":{a.callInd},\"ret\":{a.ret},\"jumpInd\":{a.jumpInd},\"havoc\":{a.havoc}," ++
  s!"\"outside\":{a.outside},\"fuel\":{a.fuel},\"stuck\":{a.stuck}," ++
  s!"\"unreachable\":{a.unreachable},\"max_steps\":{a.maxSteps},\"conds\":{a.conds}," ++
  s!"\"obligs\":{a.obligs}"

def nums (ws : List String) : List Nat := ws.filterMap String.toNat?

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: zesu-census <input>"; return 2
  let mut entry := 0
  let mut cuts : List Nat := []
  let mut only : Option (List Nat) := none
  let mut words := ""
  let mut rodata := ""
  for line in (← IO.FS.lines path) do
    match line.splitOn " " with
    | "entry" :: n :: _ => entry := n.toNat!
    | "cuts" :: ns => cuts := nums ns
    | "only" :: ns => only := some (nums ns)
    | ["words", h] => words := h
    | ["rodata", h] => rodata := h
    | _ => pure ()
  let img := rodataImage rodata
  let f := Fn.ofHex entry words cuts
  let out ← IO.getStdout
  let fpTxt := match f.fp with | some k => toString k | none => "null"
  out.putStrLn s!"\{\"fn\":{entry},\"instr\":{f.words.size},\"cuts\":{cuts.length},\"frame\":{f.frame},\"fp\":{fpTxt}}"
  out.flush
  let cutSet := Std.HashSet.ofList cuts
  let total ← IO.mkRef 0
  let t0 ← IO.monoMsNow
  for pc in only.getD cuts do
    let acc ← IO.mkRef ({} : Tally)
    let t1 ← IO.monoMsNow
    let emit (l : CLeaf) : IO Unit := do
      acc.modify (·.add l)
      total.modify (· + 1)
      let n ← total.get
      if n % 131072 == 0 then
        out.putStrLn s!"\{\"progress\":{pc},\"paths\":{n},\"cut_paths\":{(← acc.get).leaves},\"ms\":{(← IO.monoMsNow) - t0}}"
        out.flush
    censusGo img f cutSet emit f.fuel false pc (censusState f pc) [] [] 0
    let a ← acc.get
    out.putStrLn s!"\{\"cut\":{pc},{a.json},\"ms\":{(← IO.monoMsNow) - t1}}"
    out.flush
  out.putStrLn s!"\{\"done\":true,\"paths\":{← total.get},\"ms\":{(← IO.monoMsNow) - t0}}"
  out.flush
  return 0
