import Lean
import ZesuExec.Vc.Form

/-!
# `zesu-assert-test` (programme plan S24 step 5): the snapshot screen

    lake exe zesu-assert-test --fn F --cut <pc> --form <constant> [--import <module>]
                              [--snaps <dir>]

Evaluates the form `<constant> : Form Machine` (`σ` = the entry machine; found in `<module>`,
default `ZesuExec`) on every visit of the cut point `<pc>` recorded by `tools/snap.py --cuts` in
`<dir>/F/*.json.gz` (default `map/snaps`). For each visit the entry machine is the snapshot's
entry state and the cut machine its registers with the bytes written so far; memory outside the
recorded pages is absent. `Form.check` solves the logical variables from the register and slot
equations, then evaluates every equation and every fact that has an evaluator.

Output: `passed` (with the facts that have no evaluator: `partly tested`), `failed` with the
first failing snapshot, or `not tested` (no visit of the cut point, or no visit where the
variables could be solved). Exit code 0, 1, 2 respectively. The screen is a test: nothing it
computes is trusted.
-/

namespace ZesuExec.Vc.AssertTest
open Lean ZesuExec

def hexVal (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else c.toNat - 'A'.toNat + 10

def hexBytes (s : String) : Array Nat := Id.run do
  let cs := s.toList.toArray
  let mut out := Array.mkEmpty (cs.size / 2)
  for i in [0:cs.size / 2] do
    out := out.push (16 * hexVal cs[2 * i]! + hexVal cs[2 * i + 1]!)
  return out

def parseNum (s : String) : Option Nat :=
  if s.startsWith "0x" then
    (s.drop 2).foldl (fun acc c => acc.bind fun a =>
      if c.isDigit || ('a' ≤ c ∧ c ≤ 'f') || ('A' ≤ c ∧ c ≤ 'F') then some (16 * a + hexVal c)
      else none) (some 0)
  else s.toNat?

/-- Write the byte runs `[{"base", "hex"}]` into `mem`. -/
def addRuns (mem : Std.HashMap Nat Nat) (rows : Array Json) : Std.HashMap Nat Nat := Id.run do
  let mut mem := mem
  for r in rows do
    let base := (r.getObjValAs? Nat "base").toOption.getD 0
    let bs := hexBytes ((r.getObjValAs? String "hex").toOption.getD "")
    for i in [0:bs.size] do
      mem := mem.insert (base + i) bs[i]!
  return mem

def machineOf (pc : Nat) (regs : Array Nat) (mem : Std.HashMap Nat Nat) : Machine where
  regs := fun i => if i.val = 0 then 0 else BitVec.ofNat 64 (regs.getD (i.val - 1) 0)
  pc := BitVec.ofNat 64 pc
  mem := fun a => (mem.get? a.toNat).map (BitVec.ofNat 8 ·)

structure Visit where
  input : String
  k : Nat
  entry : Machine
  cut : Machine

def natArr (j : Json) (key : String) : Array Nat :=
  ((j.getObjValAs? (Array Nat) key).toOption).getD #[]

def arr (j : Json) (key : String) : Array Json :=
  ((j.getObjValAs? (Array Json) key).toOption).getD #[]

/-- The visits of the cut point `pc` in one `zesu-cutsnap/1` snapshot. -/
def visitsOf (j : Json) (pc : Nat) : Array Visit := Id.run do
  let input := (j.getObjValAs? String "input").toOption.getD "?"
  let e := (j.getObjVal? "entry").toOption.getD Json.null
  let mem0 := addRuns {} (arr e "mem")
  let entry := machineOf ((e.getObjValAs? Nat "pc").toOption.getD 0) (natArr e "regs") mem0
  let mut out := #[]
  for v in arr j "visits" do
    if (v.getObjValAs? Nat "pc").toOption != some pc then continue
    let mem := addRuns mem0 (arr v "changed")
    out := out.push { input, k := (v.getObjValAs? Nat "k").toOption.getD 0, entry,
                      cut := machineOf pc (natArr v "regs") mem }
  return out

def usage : String :=
  "usage: zesu-assert-test --fn F --cut <pc> --form <constant> [--import <module>] [--snaps <dir>]"

def argOf (args : List String) (key : String) : Option String :=
  match args.dropWhile (· != key) with
  | _ :: v :: _ => some v
  | _ => none

unsafe def main (args : List String) : IO UInt32 := do
  let (some fn, some cutS, some formS) := (argOf args "--fn", argOf args "--cut", argOf args "--form")
    | IO.eprintln usage; return 3
  let some pc := parseNum cutS | IO.eprintln s!"bad --cut {cutS}"; return 3
  let modName := (argOf args "--import").getD "ZesuExec"
  let dir : System.FilePath := (argOf args "--snaps").getD "map/snaps"
  let formName := formS.toName
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := modName.toName }] {} (trustLevel := 1024)
  let F ← match env.evalConst (Form Machine) {} formName with
    | .ok F => pure F
    | .error e => IO.eprintln s!"--form {formS}: {e}"; return 3
  let files := ((← (dir / fn).readDir).filter (·.fileName.endsWith ".json.gz")).qsort
    (·.fileName < ·.fileName)
  let mut visits : Array Visit := #[]
  for f in files do
    let out ← IO.Process.output { cmd := "gzip", args := #["-dc", f.path.toString] }
    match Json.parse out.stdout with
    | .ok j => visits := visits ++ visitsOf j pc
    | .error e => IO.eprintln s!"{f.path}: {e}"; return 3
  let head := s!"{formS} at 0x{String.ofList (Nat.toDigits 16 pc)} on {fn}: " ++
    s!"{files.size} inputs, {visits.size} visits"
  if F.pc != pc then
    IO.println s!"{head}\nfailed: the form's pc is 0x{String.ofList (Nat.toDigits 16 F.pc)}"
    return 1
  let mut untested : Array String := #[]
  let mut checked := 0
  let mut unsolved := 0
  for v in visits do
    match F.check v.entry v.cut with
    | .fail why =>
      IO.println s!"{head}\nfailed: input {v.input} visit {v.k}: {why}"
      return 1
    | .unsolved _ => unsolved := unsolved + 1
    | .pass u =>
      checked := checked + 1
      for n in u do unless untested.contains n do untested := untested.push n
  if checked = 0 then
    IO.println (s!"{head}\nnot tested: " ++
      (if visits.isEmpty then "no visit of the cut point" else s!"variables unsolved on all {unsolved} visits"))
    return 2
  let part := if untested.isEmpty then "" else
    s!" (partly tested; no evaluator: {", ".intercalate untested.toList})"
  let uns := if unsolved = 0 then "" else s!"; {unsolved} visits with unsolved variables not tested"
  IO.println s!"{head}\npassed on {checked} visits{part}{uns}"
  return 0

end ZesuExec.Vc.AssertTest

unsafe def main (args : List String) : IO UInt32 := ZesuExec.Vc.AssertTest.main args
