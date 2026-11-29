import ZesuExec.Fn.SortBlock.C9057.Callees
import ZesuExec.Fn.SortBlock.C9057.LvElem

/-!
# `sort.block.block__anon_9057`: the in-place branch's unreachable cuts (programme plan S28)

With distinct keys (`cfg.keysDistinct`, `InPlace.lean`) the in-place level takes one path through
the buffer search, the pull-out and the redistribution; the cut points off that path are
unreachable, as in `__anon_10553` (`C10553/Ip1Forms.lean` `i1X`, `Ip3Cuts.lean` `cu3`,
`Ip4Cuts.lean` `ip4CX`). Their assertion is `False` (`ipX`): the cut lemma is `False.elim`, the
leaves of their runs are vacuous, and a leaf into one from a reachable cut is shown infeasible.

`SX rs ls ks kz` is a start state on which such a cut's run succeeds (any state is sound there,
the assertion being `False`): region 0 the frame (`sp`, `s0` in it); each register of `rs` points
4096 bytes into its own region (unknown size); each register of `ls` holds its literal; each frame
slot of `ks` initially holds a pointer 4096 bytes into its own region; each slot of `kz` holds `0`.
The element addresses the run computes from those registers and slots are then constant offsets
or indices of a region.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc

/-- An unknown-size writable region. -/
def anyR : Region := ⟨none, 1, true⟩

/-- A start state for an unreachable cut's run. -/
def SX (rs : List Nat) (ls : List (Nat × Nat)) (ks : List Nat) (kz : List Nat := []) : SState :=
  entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 cfg.fs)
      else match rs.idxOf? i with
        | some k => some (.ptr (k + 1) 4096)
        | none => match ls.find? (·.1 = i) with
          | some p => some (.lit p.2)
          | none => none)
    (frameR cfg :: (rs.map fun _ => anyR) ++ ks.map fun _ => anyR)
    (ks.mapIdx (fun j off => ⟨0, off, 8, .ptr (rs.length + j + 1) 4096⟩) ++
      kz.map fun off => ⟨0, off, 8, .lit 0⟩)

/-- An unreachable cut: assertion `False`. -/
def ipX (pc : Nat) (st : SState) : Cut Machine :=
  ⟨pc, st, fun _ _ => False, fun m mh => envF cfg m mh, fun _ _ => 0⟩

end ZesuExec.Fn.SortBlock.C9057
