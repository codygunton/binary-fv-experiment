import ZesuExec.Census.Exec
import ZesuExec.Image.Gen

/-!
# Census executor test (programme plan S18)

On functions of `zesuImage`, from every map cut point: where the census run takes no census step
and stops nowhere `Sym.go` would not (every leaf `exact`), `Sym.run` from the same generic state
returns exactly the census leaves; and the check is not vacuous (the number of such cut points
is stated).
-/

namespace ZesuExec.Test.CensusTest
open ZesuExec ZesuExec.Sym ZesuExec.Census

def fnOf (s : Seg) (cuts : List Nat) : Fn :=
  let ws := s.words.toArray
  let (frame, fp) := prologue ws
  { entry := s.base, words := ws, cuts, frame, fp }

def exact (l : CLeaf) : Bool := l.havoc == 0 && l.stop == .none

/-- Cut points where every census leaf is exact, and whether `run` agrees on all of them. -/
def agree (f : Fn) : Nat × Bool :=
  f.cuts.foldl (fun (n, ok) pc =>
    let cl := censusRun zesuImage f pc
    if cl.all exact then
      (n + 1, ok && run zesuImage f.cuts f.fuel pc (censusState f pc) == some (cl.toList.map (·.leaf)))
    else (n, ok)) (0, true)

/-- `alt_fl_alloc.alloc`, `alt_fl_alloc.free`, `mem.rotate__anon_8330`,
`sort.block.mergeInPlace__anon_7964`, `zkvm_sha256`, `ssz_output.sparseRoot`: map cut points. -/
def fns : List Fn :=
  [fnOf Gen.alloc [0x80042494, 0x8004267c, 0x80042680, 0x80042690, 0x800426dc, 0x80042704,
      0x8004273c, 0x8004275c],
   fnOf Gen.free [0x80041f38, 0x80042130, 0x80042134, 0x80042144, 0x80042160],
   fnOf Gen.fn_mem_rotate__anon_8330 [0x8006464c, 0x80064688, 0x8006469c, 0x800646f8,
      0x8006470c, 0x80064758, 0x8006476c, 0x80064798],
   fnOf Gen.fn_sort_block_mergeInPlace__anon_7964 [0x8004f388, 0x8004f3d0, 0x8004f3dc,
      0x8004f3f8, 0x8004f3fc, 0x8004f460, 0x8004f4ac, 0x8004f4d0, 0x8004f69c, 0x8004f6c4,
      0x8004f890, 0x8004f8ac, 0x8004fa78, 0x8004faa0, 0x8004faac, 0x8004fab0, 0x8004fb14,
      0x8004fb54, 0x8004fb70],
   fnOf Gen.fn_zkvm_sha256 [0x800ea180, 0x800ea20c, 0x800ea254, 0x800ea274, 0x800ea394],
   fnOf Gen.fn_ssz_output_sparseRoot [0x80042c0c, 0x80042c70, 0x80042c94, 0x80042d54]]

-- exact cut points per function, and agreement with `run` on all of them
#guard fns.map agree == [(3, true), (4, true), (5, true), (10, true), (3, true), (0, true)]

end ZesuExec.Test.CensusTest
