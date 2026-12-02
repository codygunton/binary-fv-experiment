import Lean

/-!
# `addr%`, `sym%`, `plat%` and `zesu_fn` (programme plan S31 step 2, S38.4 step 1)

Hand-written proofs name code and data by symbol and offset (plan rule 19):

* `addr% NS` and `addr% NS + <offset numeral>`: the entry of the function whose namespace is
  `NS` (a plan namespace such as `TX`, or a namespace registered in
  `tools/zmap/namespaces.json`), plus the offset;
* `sym% name` and `sym% name + <offset numeral>`: the address of the ELF data name `name` (a
  data symbol, a linker symbol, a section, or a jump table `<NS>.jt<k>`), plus the offset.

Both elaborate to the numeral `base + offset` against the expected type (`Nat`, a bit-vector):
the term the literal gives. An unknown name, or an offset outside the function
(`offset < size`) or the data name (`offset ≤ size`: the end of a section is allowed), is an
error.

Where the numbers come from (`zesuAddrExt`, an environment extension), all registered by
modules that `python3 -m zmap gen` writes:

* `zesu_fn NS := (entry, size)` and `zesu_fn NS := (entry, size) [(name, addr, size), …]`
  register one function and the data names it uses. The generated `Fn/<F>/Addr.lean` holds
  one such command; a module that names `F`'s addresses imports it.
* `zesu_data [(name, addr, size), …]` registers data names only. The generated
  `<dir>/Addrs.lean` registers the names that the hand-written modules of `<dir>` outside a
  converted function use (with a `zesu_fn` for each function that is not converted); those
  modules import it.

* `plat% name` and `plat% name + <offset numeral>`: the value of the platform constant
  `ZesuExec.Platform.name` (`ZesuExec/Platform.lean`; import it too) plus the offset.

All three are term elaborators, so not usable as patterns.
-/

namespace ZesuExec.Vc
open Lean Elab Term Meta Command

syntax:max (name := addrForm) "addr% " ident (" + " num)? : term
syntax:max (name := symForm) "sym% " ident (" + " num)? : term
syntax:max (name := platForm) "plat% " ident (" + " num)? : term

/-- `0x` and the lower-case hex digits of `n`. -/
def hexLit (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- One registered name: a function (`fn`) or a data name. -/
structure AddrEntry where
  fn : Bool
  name : String
  base : Nat
  size : Nat
  deriving Inhabited, Repr

/-- Lookup tables of the registrations. -/
structure AddrTables where
  fns : Std.HashMap String (Nat × Nat) := {}
  syms : Std.HashMap String (Nat × Nat) := {}
  deriving Inhabited

def AddrTables.add (t : AddrTables) (e : AddrEntry) : AddrTables :=
  let v := (e.base, e.size)
  if e.fn then { t with fns := t.fns.insertIfNew e.name v }
  else { t with syms := t.syms.insertIfNew e.name v }

initialize zesuAddrExt :
    SimplePersistentEnvExtension AddrEntry AddrTables ←
  registerSimplePersistentEnvExtension {
    addEntryFn := AddrTables.add
    addImportedFn := fun as => as.foldl (fun t a => a.foldl AddrTables.add t) {}
  }

/-- `(base, size)` of the registered `n`. -/
def lookupAddr (env : Environment) (fn : Bool) (n : String) : Option (Nat × Nat) :=
  let t := zesuAddrExt.getState env
  if fn then t.fns[n]? else t.syms[n]?

/-- The optional `" + " num` of the three forms (a null node with both atoms, or empty). -/
def formOffset (stx : Syntax) : Nat :=
  if stx[2].getNumArgs == 2 then stx[2][1].isNatLit?.getD 0 else 0

/-- `form x + o` with `x` looked up in `zesuAddrExt`; `endOk` allows `off = size`. -/
def elabAddrForm (form : String) (fn endOk : Bool) : TermElab := fun stx ty? => do
  let x : Ident := ⟨stx[1]⟩
  let n := x.getId.toString (escape := false)
  let some (base, size) := lookupAddr (← getEnv) fn n
    | throwErrorAt x "{form}: no entry {n} (import the generated Addr.lean or Addrs.lean that registers it)"
  let off := formOffset stx
  unless off < size || (endOk && off == size) do
    throwErrorAt x "{form}: offset {hexLit off} is outside {n} (size {hexLit size})"
  elabTerm (Syntax.mkNumLit (toString (base + off))) ty?

@[term_elab addrForm] def elabAddr : TermElab := elabAddrForm "addr%" true false
@[term_elab symForm] def elabSym : TermElab := elabAddrForm "sym%" false true

/-- `plat% name + o`: the numeral `ZesuExec.Platform.name + o` against the expected type. -/
@[term_elab platForm] def elabPlat : TermElab := fun stx ty? => do
  let x : Ident := ⟨stx[1]⟩
  let n := `ZesuExec.Platform ++ x.getId
  let some (.defnInfo ci) := (← getEnv).find? n
    | throwErrorAt x "plat%: no platform constant {n} (ZesuExec/Platform.lean)"
  let some v ← (evalNat ci.value).run | throwErrorAt x "plat%: {n} is not a numeral"
  elabTerm (Syntax.mkNumLit (toString (v + formOffset stx))) ty?

/-! ## Registration -/

syntax zesuSym := "(" ident ", " num ", " num ")"
/-- `zesu_fn NS := (entry, size) [(name, addr, size), …]`: register the function `NS` and
the data names its proofs use (generated in `Fn/<F>/Addr.lean`, `<dir>/Addrs.lean`). -/
syntax (name := zesuFnCmd)
  "zesu_fn " ident " := " "(" num ", " num ")" (" [" zesuSym,* "]")? : command

/-- Add `e`, rejecting a second registration of the name with other numbers. -/
def addAddrEntry (ref : Syntax) (e : AddrEntry) : CommandElabM Unit := do
  let t := zesuAddrExt.getState (← getEnv)
  let old := if e.fn then t.fns[e.name]? else t.syms[e.name]?
  if let some (b, s) := old then
    unless b == e.base && s == e.size do
      throwErrorAt ref "{e.name} is registered as ({hexLit b}, {hexLit s}) already"
  modifyEnv (zesuAddrExt.addEntry · e)

/-- Register each `(name, addr, size)` of `ss` as a data name. -/
def addSyms (ss : Array Syntax) : CommandElabM Unit := do
  for s in ss do
    addAddrEntry s[1] ⟨false, s[1].getId.toString (escape := false), s[3].isNatLit?.getD 0,
      s[5].isNatLit?.getD 0⟩

@[command_elab zesuFnCmd] def elabZesuFn : CommandElab := fun stx => do
  let x := stx[1]
  let fnName := x.getId.toString (escape := false)
  let e : AddrEntry :=
    ⟨true, fnName, stx[4].isNatLit?.getD 0, stx[6].isNatLit?.getD 0⟩
  addAddrEntry x e
  if stx[8].getNumArgs > 0 then
    addSyms stx[8][1].getSepArgs

/-- `zesu_data [(name, addr, size), …]`: register data names only (generated in
`<dir>/Addrs.lean`). -/
syntax (name := zesuDataCmd) "zesu_data " "[" zesuSym,* "]" : command

@[command_elab zesuDataCmd] def elabZesuData : CommandElab := fun stx =>
  addSyms stx[2].getSepArgs

end ZesuExec.Vc
