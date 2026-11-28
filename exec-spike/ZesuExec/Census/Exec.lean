import Std.Data.HashSet
import ZesuExec.Sym.Exec

/-!
# Census executor (programme plan S18): `Sym.run`'s path enumeration from a contract-free state

The census runs the symbolic executor over every target function with no contract, so it starts
each cut point from a generic state (`censusState`): every register is its variable, except `sp`
(the frame region, sized from the prologue) and, after the prologue, a frame pointer `s0`.

`censusGo` is `Sym.go` with three census-only differences, each counted on the leaf:

* a load or store the region model cannot place (an address the generic state does not know as
  a region) does not abort the run: a load writes a fresh variable to `rd`, a store is dropped,
  and the leaf's `havoc` count goes up (`run` returns `none` there; a contract supplies the
  region that lets `run` go on);
* the run stops at an address outside the function (a tail jump or fall-through) with an `.at`
  leaf marked `outside`, as a tail callee's entry would stop a plan's run;
* running out of fuel or a step `stepI` refuses for another reason (a misaligned target) ends
  the path with an `.at` leaf marked `fuel` or `stuck` instead of `none`.

A path with none of these marks is a leaf of `Sym.run` itself: the instructions, the forks and
the leaf are computed by `stepI` and `fetch` as `go` does (`Test.Census` checks this against
`run` on closed functions). Nothing here is used by a proof.
-/

namespace ZesuExec.Census
open ZesuExec ZesuExec.Sym ZesuExec.Machine

def hexVal (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - 48
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 87
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 55
  else 0

/-- Groups of `w` hex digits as numbers (`w = 8`: instruction words, `w = 2`: bytes). -/
def ofHex (w : Nat) (s : String) : Array Nat :=
  let (out, _, _) := s.foldl (fun (out, acc, k) c =>
    let acc := acc * 16 + hexVal c
    if k + 1 == w then (out.push acc, 0, 0) else (out, acc, k + 1)) (#[], 0, 0)
  out

/-- `.rodata` as an image with no text: 64-byte segments from `Layout.rodataLo`. -/
def rodataImage (hex : String) : Image :=
  let bs := ofHex 2 hex
  let n := (bs.size + 63) / 64
  { text := [],
    rodata := (List.range n).map fun k =>
      ⟨Layout.rodataLo + 64 * k, (bs.extract (64 * k) (64 * k + 64)).toList⟩ }

/-- One function: its words from `entry`, its cut points, and the frame its prologue sets up. -/
structure Fn where
  entry : Nat
  words : Array Nat
  cuts : List Nat
  /-- bytes `sp` moves down in the prologue -/
  frame : Nat
  /-- `s0` minus the frame base after the prologue, if the prologue sets `s0` from `sp` -/
  fp : Option Nat
  /-- (return address, target) of the direct call sites, for the census plan's callees -/
  calls : List (Nat × Nat) := []

def Fn.hi (f : Fn) : Nat := f.entry + 4 * f.words.size

def Fn.fetch (f : Fn) (pc : Nat) : Option Instr :=
  if Layout.textLo ≤ pc ∧ pc < Layout.textHi ∧ pc % 4 = 0 ∧ f.entry ≤ pc then
    match f.words[(pc - f.entry) / 4]? with
    | some w => decodeNat w
    | none => none
  else none

/-- Frame size and frame pointer from the straight-line prologue: `addi sp, sp, -k`, `sub sp, sp, r`
with `r` a constant from `lui`/`addi`/`addiw`, and `addi s0, sp, k`, up to the first control
transfer. -/
def prologue (words : Array Nat) : Nat × Option Nat := Id.run do
  let mut sp : Int := 0
  let mut fp : Option Int := none
  let mut cst : Array (Option Int) := Array.replicate 32 none
  cst := cst.set! 0 (some 0)
  for w in words.extract 0 64 do
    let some i := decodeNat w | break
    let sxi (x : BitVec 12) : Int := (x.signExtend 64).toInt
    match i with
    | .addi rd rs1 imm =>
      if rd.val = 2 ∧ rs1.val = 2 then sp := sp + sxi imm
      else if rd.val = 8 ∧ rs1.val = 2 then fp := some (sp + sxi imm)
      else if rd.val ≠ 0 then cst := cst.set! rd.val ((cst[rs1.val]!).map (· + sxi imm))
    | .addiw rd rs1 imm =>
      if rd.val ≠ 0 then
        cst := cst.set! rd.val ((cst[rs1.val]!).map fun c =>
          ((BitVec.ofInt 64 (c + sxi imm)).setWidth 32 |>.signExtend 64).toInt)
    | .lui rd imm =>
      if rd.val ≠ 0 then cst := cst.set! rd.val (some ((imm ++ (0 : BitVec 12)).signExtend 64).toInt)
    | .sub rd rs1 rs2 =>
      if rd.val = 2 ∧ rs1.val = 2 then
        match cst[rs2.val]! with
        | some c => sp := sp - c
        | none => break
    | .add rd rs1 rs2 =>
      if rd.val = 2 ∧ rs1.val = 2 then
        match cst[rs2.val]! with
        | some c => sp := sp + c
        | none => break
    | .jal .. | .jalr .. | .beq .. | .bne .. | .blt .. | .bge .. | .bltu .. | .bgeu .. => break
    | _ => pure ()
  let frame := (-sp).toNat
  let fpOff := fp.bind fun v => if 0 ≤ v + frame then some (v + frame).toNat else none
  return (frame, fpOff)

/-- A function from its entry, its words as 8-digit hex groups, and its cut points. -/
def Fn.ofHex (entry : Nat) (hex : String) (cuts : List Nat) : Fn :=
  let ws := Census.ofHex 8 hex
  let (frame, fp) := prologue ws
  { entry, words := ws, cuts, frame, fp }

/-- The generic state at cut `pc`: every register its variable; `sp` the frame region's top at
entry and its base after the prologue; `s0` its prologue offset after the prologue. -/
def censusState (f : Fn) (pc : Nat) : SState :=
  let atEntry := pc == f.entry
  ⟨(List.range 32).map (fun i =>
      if i == 2 then .ptr 0 (if atEntry then (f.frame : Int) else 0)
      else if i == 8 && !atEntry then
        match f.fp with
        | some k => .ptr 0 k
        | none => .var 8
      else .var i),
    [], [], [⟨some f.frame, 16, true⟩], 0⟩

/-- The variable a load the region model cannot place writes. -/
def havocVar (pc : Nat) : Nat := 32 + pc

/-- `stepI`, and where it refuses a load or store, the census step (fresh variable, dropped
store); the flag says the census step was taken. -/
def censusStep (img : Image) (pc : Nat) (i : Instr) (S : SState) :
    Option (SState × StepExit × List Oblig) × Bool :=
  match stepI img pc i S with
  | some r => (some r, false)
  | none =>
    let S1 := { S with steps := S.steps + 1 }
    let fall := (BitVec.ofNat 64 pc + 4).toNat
    let ld (rd : Fin 32) := (some (S1.setReg rd.val (.var (havocVar pc)), StepExit.next fall, []), true)
    match i with
    | .lb rd _ _ | .lbu rd _ _ | .lhu rd _ _ | .lw rd _ _ | .ld rd _ _ | .lwu rd _ _
    | .lh rd _ _ => ld rd
    | .sb .. | .sh .. | .sw .. | .sd .. => (some (S1, StepExit.next fall, []), true)
    | _ => (none, false)

inductive Stop | none | outside | fuel | stuck
  deriving DecidableEq, Repr, Inhabited

/-- A census leaf: the leaf, the number of census steps on its path, and how it stopped. -/
structure CLeaf where
  leaf : Leaf
  havoc : Nat
  stop : Stop
  deriving Inhabited

/-- `Sym.go` with the census differences of the module doc; each leaf goes to `emit`. -/
def censusGo {m : Type → Type} [Monad m] (img : Image) (f : Fn) (cuts : Std.HashSet Nat)
    (emit : CLeaf → m Unit) :
    Nat → Bool → Nat → SState → List SBool → List Oblig → Nat → m Unit
  | 0, _, pc, S, cs, os, h => emit ⟨⟨S, .at pc, cs, os⟩, h, .fuel⟩
  | fuel + 1, started, pc, S, cs, os, h =>
    if (started && cuts.contains pc) || pc == Layout.memcpyEntry then
      emit ⟨⟨S, .at pc, cs, os⟩, h, .none⟩
    else if started && !(f.entry ≤ pc && pc < f.hi) then
      emit ⟨⟨S, .at pc, cs, os⟩, h, .outside⟩
    else
      match f.fetch pc with
      | none => emit ⟨⟨S, .at pc, cs, os ++ [.unreachable pc]⟩, h, .none⟩
      | some i =>
        match censusStep img pc i S with
        | (none, _) => emit ⟨⟨S, .at pc, cs, os⟩, h, .stuck⟩
        | (some (S', e, ob), hv) =>
          let h := if hv then h + 1 else h
          let os' := os ++ ob
          match e with
          | .next pc' => censusGo img f cuts emit fuel true pc' S' cs os' h
          | .branch c t fl => do
            censusGo img f cuts emit fuel true t S' (cs ++ [c]) os' h
            censusGo img f cuts emit fuel true fl S' (cs ++ [c.neg]) os' h
          | .call t r => emit ⟨⟨S', .call t r, cs, os'⟩, h, .none⟩
          | .callInd t r => emit ⟨⟨S', .callInd t r, cs, os'⟩, h, .none⟩
          | .ret t => emit ⟨⟨S', .ret t, cs, os'⟩, h, .none⟩
          | .jumpInd t => emit ⟨⟨S', .jumpInd t, cs, os'⟩, h, .none⟩

/-- Fuel for one run: more than the function's length, so an acyclic segment never runs out. -/
def Fn.fuel (f : Fn) : Nat := f.words.size + 8

/-- The census leaves of the run from cut `pc`. -/
def censusRun (img : Image) (f : Fn) (pc : Nat) : Array CLeaf :=
  let cuts := Std.HashSet.ofList f.cuts
  let act : StateM (Array CLeaf) Unit :=
    censusGo img f cuts (fun l => modify (·.push l)) f.fuel false pc (censusState f pc) [] [] 0
  (act.run #[]).2

/-- The leaves of `censusRun` as a plan's leaf list. -/
def censusLeaves (img : Image) (f : Fn) (pc : Nat) : List Leaf :=
  (censusRun img f pc).toList.map (·.leaf)

end ZesuExec.Census
