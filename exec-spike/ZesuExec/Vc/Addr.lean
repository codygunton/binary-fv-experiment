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

Where the numbers come from (`zesuAddrExt`, an environment extension):

1. `zesu_fn NS := (entry, size)` and `zesu_fn NS := (entry, size) [(name, addr, size), …]`
   register one function and the data names it uses. The generated `Fn/<F>/Addr.lean`
   (`python3 -m zmap gen`) holds one such command; a module that names `F`'s addresses imports
   it. These registrations are read first.
2. `zesu_names_fallback fns syms` registers the whole names table of the generated
   `ZesuExec/Image/Names.lean`; read when no registration of step 1 names the entry. It goes
   away with `Image/Names.lean` (S38.6).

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

/-- One registered name: a function (`fn`) or a data name; `fallback` when it comes from the
names table. -/
structure AddrEntry where
  fn : Bool
  name : String
  base : Nat
  size : Nat
  fallback : Bool
  deriving Inhabited, Repr

/-- Lookup tables: registrations first, then the names table. -/
structure AddrTables where
  fns : Std.HashMap String (Nat × Nat) := {}
  syms : Std.HashMap String (Nat × Nat) := {}
  fbFns : Std.HashMap String (Nat × Nat) := {}
  fbSyms : Std.HashMap String (Nat × Nat) := {}
  deriving Inhabited

def AddrTables.add (t : AddrTables) (e : AddrEntry) : AddrTables :=
  let v := (e.base, e.size)
  match e.fn, e.fallback with
  | true, false => { t with fns := t.fns.insertIfNew e.name v }
  | false, false => { t with syms := t.syms.insertIfNew e.name v }
  | true, true => { t with fbFns := t.fbFns.insertIfNew e.name v }
  | false, true => { t with fbSyms := t.fbSyms.insertIfNew e.name v }

initialize zesuAddrExt :
    SimplePersistentEnvExtension AddrEntry AddrTables ←
  registerSimplePersistentEnvExtension {
    addEntryFn := AddrTables.add
    addImportedFn := fun as => as.foldl (fun t a => a.foldl AddrTables.add t) {}
  }

/-- `(base, size)` of `n`: a registration, else the names table. -/
def lookupAddr (env : Environment) (fn : Bool) (n : String) : Option (Nat × Nat) :=
  let t := zesuAddrExt.getState env
  if fn then t.fns[n]?.orElse fun _ => t.fbFns[n]? else t.syms[n]?.orElse fun _ => t.fbSyms[n]?

/-- The optional `" + " num` of the three forms (a null node with both atoms, or empty). -/
def formOffset (stx : Syntax) : Nat :=
  if stx[2].getNumArgs == 2 then stx[2][1].isNatLit?.getD 0 else 0

/-- `form x + o` with `x` looked up in `zesuAddrExt`; `endOk` allows `off = size`. -/
def elabAddrForm (form : String) (fn endOk : Bool) : TermElab := fun stx ty? => do
  let x : Ident := ⟨stx[1]⟩
  let n := x.getId.toString (escape := false)
  let some (base, size) := lookupAddr (← getEnv) fn n
    | throwErrorAt x "{form}: no entry {n} (no zesu_fn registration imported, and not in the names table ZesuExec/Image/Names.lean)"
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
the data names its proofs use (generated in `Fn/<F>/Addr.lean`). -/
syntax (name := zesuFnCmd)
  "zesu_fn " ident " := " "(" num ", " num ")" (" [" zesuSym,* "]")? : command

/-- Add `e`, rejecting a second registration of the name with other numbers. -/
def addAddrEntry (ref : Syntax) (e : AddrEntry) : CommandElabM Unit := do
  let t := zesuAddrExt.getState (← getEnv)
  let old := if e.fn then t.fns[e.name]? else t.syms[e.name]?
  if let some (b, s) := old then
    unless b == e.base && s == e.size do
      throwErrorAt ref "zesu_fn: {e.name} is registered as ({hexLit b}, {hexLit s}) already"
  modifyEnv (zesuAddrExt.addEntry · e)

@[command_elab zesuFnCmd] def elabZesuFn : CommandElab := fun stx => do
  let x := stx[1]
  let fnName := x.getId.toString (escape := false)
  let e : AddrEntry :=
    ⟨true, fnName, stx[4].isNatLit?.getD 0, stx[6].isNatLit?.getD 0, false⟩
  addAddrEntry x e
  if stx[8].getNumArgs > 0 then
    for s in stx[8][1].getSepArgs do
      let d : AddrEntry :=
        ⟨false, s[1].getId.toString (escape := false), s[3].isNatLit?.getD 0,
          s[5].isNatLit?.getD 0, false⟩
      addAddrEntry s[1] d

/-- `zesu_names_fallback fns syms`: register the names table (`(name, base, size)` lists, the
constants of the generated `Image/Names.lean`) as the fallback of `addr%` and `sym%`. -/
syntax (name := zesuNamesFallbackCmd) "zesu_names_fallback " ident ppSpace ident : command

unsafe def evalTable (n : Name) : CommandElabM (List (String × Nat × Nat)) := do
  let env ← getEnv
  match env.evalConst (List (String × Nat × Nat)) (← getOptions) n with
  | .ok v => pure v
  | .error e => throwError "zesu_names_fallback: {n}: {e}"

@[command_elab zesuNamesFallbackCmd] unsafe def elabZesuNamesFallback : CommandElab := fun stx => do
  let fnT ← evalTable (← liftCoreM <| realizeGlobalConstNoOverload stx[1])
  let symT ← evalTable (← liftCoreM <| realizeGlobalConstNoOverload stx[2])
  for (n, b, s) in fnT do
    modifyEnv (zesuAddrExt.addEntry · ⟨true, n, b, s, true⟩)
  for (n, b, s) in symT do
    modifyEnv (zesuAddrExt.addEntry · ⟨false, n, b, s, true⟩)

end ZesuExec.Vc
