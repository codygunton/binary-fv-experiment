import ZesuExec.Census.Exec
import ZesuExec.Image.All
import ZesuExec.Fn.Alloc.Addr
import ZesuExec.Fn.Alloc.FreeF.Addr
import ZesuExec.Fn.MergeInPlace.C7964.Addr
import ZesuExec.Fn.Rotate.C8330.Addr
import ZesuExec.Fn.SszRoot.Addr
import ZesuExec.Fn.Sha256.Addr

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
  [fnOf Gen.alloc [addr% AllocF, addr% AllocF + 0x1e8, addr% AllocF + 0x1ec, addr% AllocF + 0x1fc, addr% AllocF + 0x248, addr% AllocF + 0x270,
      addr% AllocF + 0x2a8, addr% AllocF + 0x2c8],
   fnOf Gen.free [addr% FreeF, addr% FreeF + 0x1f8, addr% FreeF + 0x1fc, addr% FreeF + 0x20c, addr% FreeF + 0x228],
   fnOf Gen.fn_mem_rotate__anon_8330 [addr% R8330, addr% R8330 + 0x3c, addr% R8330 + 0x50, addr% R8330 + 0xac,
      addr% R8330 + 0xc0, addr% R8330 + 0x10c, addr% R8330 + 0x120, addr% R8330 + 0x14c],
   fnOf Gen.fn_sort_block_mergeInPlace__anon_7964 [addr% R7964, addr% R7964 + 0x48, addr% R7964 + 0x54,
      addr% R7964 + 0x70, addr% R7964 + 0x74, addr% R7964 + 0xd8, addr% R7964 + 0x124, addr% R7964 + 0x148, addr% R7964 + 0x314, addr% R7964 + 0x33c,
      addr% R7964 + 0x508, addr% R7964 + 0x524, addr% R7964 + 0x6f0, addr% R7964 + 0x718, addr% R7964 + 0x724, addr% R7964 + 0x728, addr% R7964 + 0x78c,
      addr% R7964 + 0x7cc, addr% R7964 + 0x7e8],
   fnOf Gen.fn_zkvm_sha256 [addr% zkvm_sha256, addr% zkvm_sha256 + 0x8c, addr% zkvm_sha256 + 0xd4, addr% zkvm_sha256 + 0xf4, addr% zkvm_sha256 + 0x214],
   fnOf Gen.fn_ssz_output_sparseRoot [addr% sparseRoot, addr% sparseRoot + 0x64, addr% sparseRoot + 0x88, addr% sparseRoot + 0x148]]

-- exact cut points per function, and agreement with `run` on all of them
#guard fns.map agree == [(3, true), (4, true), (5, true), (10, true), (3, true), (0, true)]

end ZesuExec.Test.CensusTest
