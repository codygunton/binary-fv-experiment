import ZesuExec.Fn.DTF.Regions

/-!
# DTF item values held at cuts and call sites (programme plan S7, open assertion items 1 and 4)

The data of a `cutFieldsTable`/`siteFieldsTable` row (`Rows.lean`); their meaning (`FieldVal.At`,
`FieldsOk`) is in `Cuts.lean`.
-/

namespace ZesuExec.Fn.DTF

/-- A value derived from a top-level item `k`, held in a register or frame word: its payload
pointer as `decodeItem` reports it, its payload length, limb `i` of its number of at most `n` bytes
(`numVal`: `u64`/`nonce` `n = 8`, `u128` `n = 16`, `u256` `n = 32`), whether it is nonempty
(`txAddr`'s tag), bytes `o .. o+n-1` of its payload (the address copy), or a byte loop's
accumulator over it (`acc`: limb `i` of the payload bytes before the cursor register `cur`, the end
register `fin` at the payload's end, at most `n` bytes); the legacy chain id (`lc`), its tag (`lt`)
and `v` (`lv`) the `u256` item `k` (`v_raw`) gives (`legacyV`); the transaction type `a2` (`ty`),
a constant word (`cst`: an arm's tags and empty slices), both stated with item 0; the list item
`k`'s versioned-hash walk succeeds (`hwalk`) and the list item `k`'s authorization-tuple walk
succeeds (`awalk`), facts about the payload only: the word is not read.
-/
inductive FieldVal
  | ptr (k : Nat)
  | len (k : Nat)
  | num (k n i : Nat)
  | nz (k : Nat)
  | raw (k o n : Nat)
  | acc (k n i cur fin : Nat)
  | lc (k : Nat)
  | lt (k : Nat)
  | lv (k : Nat)
  | ty
  | cst (v : Nat)
  | hwalk (k : Nat)
  | awalk (k : Nat)
  deriving DecidableEq, Repr

def FieldVal.k : FieldVal → Nat
  | .ptr k | .len k | .num k _ _ | .nz k | .raw k _ _ | .acc k _ _ _ _ | .lc k | .lt k | .lv k
  | .hwalk k | .awalk k => k
  | .ty | .cst _ => 0

/-- The value does not mention the machine (all but a byte loop's accumulator, whose cursor and
end registers it states). -/
def FieldVal.free : FieldVal → Bool
  | .acc .. => false
  | _ => true

/-- An item value `v` held at `loc` when the transaction type is one of `arms` (any when empty):
the same location holds a different item on each arm reaching a cut (`nonce` is item 0 of the
legacy arm and item 1 of the typed ones). -/
structure Field where
  loc : Loc
  arms : List Nat
  v : FieldVal
  deriving DecidableEq, Repr

/-- A buffer of the result held at a location (a pointer into one of DTF's blocks, `BufsOk`), with
its length at a second location: the copy of top-level item `k`'s payload (`data`), the entries
of the access list item `k` (`txAccessList`'s image, `al`), the versioned hashes of the list item
`k` (`hashes`), the authorization tuples of the list item `k` (`auths`); at a `memcpy` call site
the copy of item `k`'s payload about to be made (`cp`: the destination and length are the call's
`a0`/`a2`, the source `a1` the item's payload), which becomes `data k` at the return. -/
inductive BufVal
  | data (k : Nat)
  | al (k : Nat)
  | hashes (k : Nat)
  | auths (k : Nat)
  | cp (k : Nat)
  deriving DecidableEq, Repr

/-- A buffer `v` whose pointer is held at `loc` and its length at `len`, when the transaction type
is one of `arms` (any when empty). -/
structure BufRow where
  loc : Loc
  len : Loc
  arms : List Nat
  v : BufVal
  deriving DecidableEq, Repr

end ZesuExec.Fn.DTF
