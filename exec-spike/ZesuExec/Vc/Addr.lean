import Lean

/-!
# `addr%` and `sym%` (programme plan S31 step 2)

Hand-written proofs name code and data by symbol and offset (plan rule 19):

* `addr% NS` and `addr% NS + <offset numeral>`: the entry of the function whose namespace is
  `NS` (a plan namespace such as `TX`, or a namespace registered in
  `tools/zmap/namespaces.json`), plus the offset;
* `sym% name` and `sym% name + <offset numeral>`: the address of the ELF data name `name` (a
  data symbol, a linker symbol, a section, or a jump table `<NS>.jt<k>`), plus the offset.

Both expand to the numeral `base + offset`, so the elaborated term is the one the literal gives
today, against whatever type is expected (`Nat`, a bit-vector, a pattern). The table and the
rules that look it up are in the generated `ZesuExec/Image/Names.lean`; import that module to
use the forms. An unknown name, or an offset outside the function (`offset < size`) or the data
name (`offset ≤ size`: the end of a section is allowed), is an error.

* `plat% name` and `plat% name + <offset numeral>`: the value of the platform constant
  `ZesuExec.Platform.name` (`ZesuExec/Platform.lean`; import it too) plus the offset, as a
  numeral elaborated against the expected type: again the term the literal gives. A term
  elaborator (it reads the constant's value), so not usable as a pattern.
-/

namespace ZesuExec.Vc

syntax:max (name := addrForm) "addr% " ident (" + " num)? : term
syntax:max (name := symForm) "sym% " ident (" + " num)? : term

/-- `0x` and the lower-case hex digits of `n`. -/
def hexLit (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- The numeral `base + off` for `form x + o` (`form` is `addr%` or `sym%`), `(name, base, size)`
looked up in `tbl` by `x`'s name; `endOk` allows `off = size`. -/
def addrLit (form : String) (tbl : List (String × Nat × Nat)) (endOk : Bool) (x : Lean.Ident)
    (o : Option (Lean.TSyntax `num)) : Lean.MacroM (Lean.TSyntax `term) := do
  let n := x.getId.toString (escape := false)
  let some (_, base, size) := tbl.find? (·.1 == n)
    | Lean.Macro.throwErrorAt x s!"{form}: no entry {n} in the names table (ZesuExec/Image/Names.lean)"
  let off := (o.map (·.getNat)).getD 0
  unless off < size || (endOk && off == size) do
    Lean.Macro.throwErrorAt x s!"{form}: offset {hexLit off} is outside {n} (size {hexLit size})"
  return ⟨Lean.Syntax.mkNumLit (toString (base + off))⟩

syntax:max (name := platForm) "plat% " ident (" + " num)? : term

open Lean Elab Term Meta in
/-- `plat% name + o`: the numeral `ZesuExec.Platform.name + o` against the expected type. -/
@[term_elab platForm] def elabPlat : TermElab := fun stx ty? => do
  let x : Ident := ⟨stx[1]⟩
  let n := `ZesuExec.Platform ++ x.getId
  let some (.defnInfo ci) := (← getEnv).find? n
    | throwErrorAt x "plat%: no platform constant {n} (ZesuExec/Platform.lean)"
  let some v ← (evalNat ci.value).run | throwErrorAt x "plat%: {n} is not a numeral"
  -- the optional `" + " num` is a null node with both atoms as its arguments, or empty
  let off := if stx[2].getNumArgs == 2 then stx[2][1].isNatLit?.getD 0 else 0
  elabTerm (Syntax.mkNumLit (toString (v + off))) ty?

end ZesuExec.Vc
