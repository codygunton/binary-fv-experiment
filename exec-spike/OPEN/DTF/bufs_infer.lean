import ZesuExec.Fn.DTF.Hand

/-!
Buffer-row inference for `gen_bufs.py` (not part of the build; run with `lake env lean`).

A greatest-fixpoint must-analysis over DTF's leaves with `Gen.lean`'s own rules: per arm `t` the
buffer rows a cut (`cutBufs`) or a call site (`siteBufs`, by return address) holds are those every
leaf into it carries (`bufOk` on a candidate row with guard `[t]`) from its source's rows
(`srcBufsOf`); sources not yet reached are skipped. Afterwards only the rows a later row rests on
are kept (backward from the success write's rows at the slots it reads). Prints
`ROW <cut|site> <pc> <loc> <len> <arms> <value>` and `FAIL` for any leaf that does not carry its
target's packed rows.
-/

open ZesuExec ZesuExec.Sym ZesuExec.Fn.DTF

namespace BInfer

def allLocs : List Loc :=
  ((List.range 31).map fun i => Loc.reg (i + 1)) ++
    (List.range (frameBytes / 8)).map (fun i => Loc.slot (8 * i))

abbrev Ent := Loc × Loc × BufVal
abbrev Rows := List ((Bool × Nat) × List (Nat × List Ent))

def lookupArm (rs : Rows) (key : Bool × Nat) (t : Nat) : Option (List Ent) :=
  (rs.lookup key).bind (·.lookup t)

def cutArms (pc : Nat) : List Nat := (dataAt pc).arms
def siteArms (r : Nat) : List Nat := match (dataAt r).site with
  | some s => s.arms
  | none => []

/-- Rows with guards, `[]` when the row holds for every arm reaching the key. -/
def pack (arms : List Nat) (per : List (Nat × List Ent)) : List BufRow :=
  let keys := (per.flatMap (·.2)).eraseDups
  keys.map fun e =>
    let g := ((per.filter fun p => p.2.contains e).map (·.1)).eraseDups.mergeSort
    ⟨e.1, e.2.1, if !arms.isEmpty && arms.all g.contains then [] else g, e.2.2⟩

def packed (rs : Rows) (key : Bool × Nat) : List BufRow :=
  pack (if key.1 then siteArms key.2 else cutArms key.2) ((rs.lookup key).getD [])

def cbOf (rs : Rows) (pc : Nat) : List BufRow := packed rs (false, pc)
def sbOf (rs : Rows) (r : Nat) : List BufRow := packed rs (true, r)

def heads : List Nat := [0x80000588, 0x8000081c, 0x8000069c, 0x8000075c, 0x800005dc]

def srcKnown (rs : Rows) (d : CutData) (t : Nat) : Bool :=
  if d.pc == entry || d.arms.isEmpty || heads.contains d.pc then true else
  match d.site with
  | none => (lookupArm rs (false, d.pc) t).isSome
  | some _ => (lookupArm rs (true, d.pc) t).isSome &&
      (!d.plain || (lookupArm rs (false, d.pc) t).isSome)

/-- Rows a leaf carries for arm `t` at its target. -/
def produce (rs : Rows) (d : CutData) (l : Leaf) (key : Bool × Nat) (t : Nat) : List Ent :=
  let src := srcBufsOf (cbOf rs) (sbOf rs) d
  let syms := allLocs.map fun loc => (loc, loc.sym l.S)
  let kept := src.flatMap fun (x, y, b) =>
    if guardOk d.arms b.arms [t] then
      (syms.filter (·.2 == x)).flatMap fun p => (syms.filter (·.2 == y)).map fun q => (p.1, q.1, b.v)
    else []
  let isMemcpy := key.1 && match (dataAt key.2).site with
    | some s => s.kind == .memcpy
    | none => false
  let cps : List Ent := if isMemcpy then
    (List.range 16).flatMap fun k =>
      (syms.filter (·.2 == l.S.reg 10)).flatMap fun p =>
        (syms.filter (·.2 == l.S.reg 12)).map fun q => (p.1, q.1, BufVal.cp k)
    else []
  ((kept ++ cps).filter fun e => bufOk src d l ⟨e.1, e.2.1, [t], e.2.2⟩).eraseDups

def target (l : Leaf) : Option (Bool × Nat) :=
  match l.exit with
  | .at pc => match targetOf pc with
    | some d' => if d'.plain && pc != entry then some (false, pc) else none
    | none => none
  | .call _ r => match targetOf r with
    | some d' => if d'.site.isSome then some (true, r) else none
    | none => none
  | _ => none

def edges : List (CutData × Leaf × (Bool × Nat)) :=
  table.flatMap fun d => if d.pc == entry then [] else
    (leavesAt d.pc).filterMap fun l => (target l).map (d, l, ·)

def keys : List (Bool × Nat) := (edges.map (·.2.2)).eraseDups

def keyArms (key : Bool × Nat) : List Nat :=
  if key.1 then siteArms key.2 else cutArms key.2

def inter (a b : List Ent) : List Ent := a.filter b.contains

/-- Rows the hand proofs of a key's leaves produce: the access list row at the return sites of
the TX return sites' call leaves (`AlOrigin.lean`, `leaf_tx_al`); the hashes row at the return
site of the F4 return site's call leaf (`HashOrigin.lean`, `DTF.leaf_80002180_1`); arm 4's
authorization list row where `toOwnedSlice` is left (`AuthOrigin.lean`: `0x80002ee0` leaves 0
and 1, `0x800022e4` leaf 3). -/
def hand (key : Bool × Nat) (t : Nat) : List Ent :=
  if key.1 && [0x80001aa4, 0x80001ccc, 0x80001d88, 0x80001ef8].contains key.2 then
    [(.slot 0x98, .slot 0x90, .al (alIdx t))]
  else if key.1 && key.2 == 0x800021b0 then
    [(.slot 0xc0, .reg 25, .hashes 10)]
  else if t == 4 && (key == (false, 0x800022f0) || key == (true, 0x80002f14)) then
    [(.slot 0xc8, .slot 0x78, .auths 9)]
  else []

def isHand (key : Bool × Nat) (b : BufRow) : Bool :=
  (if key.1 then siteArms key.2 else cutArms key.2).any fun t =>
    (hand key t).contains (b.loc, b.len, b.v)

def pass (rs : Rows) : Rows :=
  keys.map fun key =>
    let ins := edges.filter (·.2.2 == key)
    let per := (keyArms key).filterMap fun t =>
      let outs := ins.filterMap fun (d, l, _) =>
        if (d.arms.isEmpty || d.arms.contains t) && srcKnown rs d t then
          some (produce rs d l key t ++ hand key t)
        else none
      match outs with
      | [] => none
      | o :: os => some (t, os.foldl inter o)
    (key, per)

partial def fix (rs : Rows) (n : Nat) : Rows × Nat :=
  let rs' := pass rs
  if rs' == rs || n == 0 then (rs', n) else fix rs' (n - 1)

/-! ## Backward pruning -/

def srcKeys (d : CutData) : List (Bool × Nat) :=
  match d.site with
  | none => [(false, d.pc)]
  | some _ => if d.plain then [(false, d.pc), (true, d.pc)] else [(true, d.pc)]

/-- The source rows (key, arm, row) a target row `e` (arm `t`) of a leaf rests on. -/
def deps (rs : Rows) (d : CutData) (l : Leaf) (t : Nat) (e : Ent) : List ((Bool × Nat) × Nat × Ent) :=
  let src := srcBufsOf (cbOf rs) (sbOf rs) d
  let xs := e.1.sym l.S
  let ys := e.2.1.sym l.S
  let hits := src.filter fun (x, y, b) => x == xs && y == ys && b.v == e.2.2 &&
    guardOk d.arms b.arms [t]
  hits.flatMap fun (_, _, b) =>
    let cands : List BufVal := match b.v with
      | .data k => [b.v, .cp k]
      | v => [v]
    (srcKeys d).flatMap fun sk =>
      (cands.filter fun v => ((lookupArm rs sk t).getD []).contains (b.loc, b.len, v)).map
        fun v => (sk, t, (b.loc, b.len, v))

partial def need (rs : Rows) (work seen : List ((Bool × Nat) × Nat × Ent)) :
    List ((Bool × Nat) × Nat × Ent) :=
  match work with
  | [] => seen
  | (key, t, e) :: rest =>
    let ins := edges.filter (·.2.2 == key)
    let new := ins.flatMap fun (d, l, _) =>
      if d.arms.isEmpty || d.arms.contains t then deps rs d l t e else []
    let new := new.filter fun x => !seen.contains x && !rest.contains x
    need rs (rest ++ new) (seen ++ new)

/-- The success write's rows at the slices' slots. -/
def wanted (e : Ent) : Bool :=
  match e with
  | (.slot 0xe8, .slot 0xf0, .data _) => true
  | (.slot 0x98, .slot 0x90, .al _) => true
  | (.slot 0xc0, .reg 25, .hashes _) => true
  | (.slot 0xc8, .slot 0x78, .auths _) => true
  | _ => false

def prune (rs : Rows) : Rows :=
  let sd := ((rs.lookup (false, 0x80002dc4)).getD []).flatMap fun (t, es) =>
    (es.filter wanted).map ((false, 0x80002dc4), t, ·)
  let keep := need rs sd sd
  rs.map fun (key, per) =>
    (key, per.map fun (t, es) => (t, es.filter fun e => keep.contains (key, t, e)))

def locStr : Loc → String
  | .reg i => s!".reg {i}"
  | .slot o => s!".slot 0x{String.ofList (Nat.toDigits 16 o)}"

def valStr : BufVal → String
  | .data k => s!".data {k}"
  | .al k => s!".al {k}"
  | .hashes k => s!".hashes {k}"
  | .auths k => s!".auths {k}"
  | .cp k => s!".cp {k}"

end BInfer

open BInfer in
#eval show IO Unit from do
  let (rs, left) := fix [] 300
  IO.println s!"PASSES_LEFT {left}"
  let rs := prune rs
  for (key, _) in rs do
    let bs := if key.1 then sbOf rs key.2 else cbOf rs key.2
    for b in bs do
      IO.println s!"ROW {if key.1 then "site" else "cut"} {key.2} {locStr b.loc} {locStr b.len} {b.arms} {valStr b.v}"
  for (d, l, key) in edges do
    let tgt := if key.1 then sbOf rs key.2 else cbOf rs key.2
    let src := srcBufsOf (cbOf rs) (sbOf rs) d
    for b in tgt do
      if !bufOk src d l b && !isHand key b then
        IO.println s!"FAIL {d.pc} {key.2} {locStr b.loc} {locStr b.len} {b.arms} {valStr b.v}"
