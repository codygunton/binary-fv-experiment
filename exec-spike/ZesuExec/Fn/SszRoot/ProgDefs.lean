import ZesuExec.Fn.SszRoot.Spec
import ZesuExec.Sym.Tactic
import ZesuExec.Fn.SszRoot.Prog.Image

/-!
# `progressiveRootAt` in the recursive obligation framework: runs

Cuts at the entry (`cE`), after the `sparseRoot` call (`cS`, `progressiveRootAt+0x58`), after the recursive
call (`cR`, `progressiveRootAt+0x74`) and after `zkvm_sha256` (`cH`, `progressiveRootAt+0x88`). The entry state has the
frame (`0xa0` bytes below `sp`) and the result as regions; `cS` and `cR` touch no memory; `cH`
reads the frame (at `sp`) and writes the result (at `s1`). The runs are over `progressiveRootAt`'s
own image `image`.
-/

namespace ZesuExec.Fn.SszRoot.Prog
open ZesuExec ZesuExec.Machine ZesuExec.Fn ZesuExec.Sym

def pcS : Nat := addr% progressiveRootAt + 0x58
def pcR : Nat := addr% progressiveRootAt + 0x74
def pcH : Nat := addr% progressiveRootAt + 0x88

def pcs : List Nat := [progEntry, pcS, pcR, pcH]
def fuel : Nat := 60

def frR : Region := ⟨some 0xa0, 1, true⟩
def frRo : Region := ⟨some 0xa0, 1, false⟩
def outW : Region := ⟨some 32, 1, true⟩

def ovE (i : Nat) : Option Sym :=
  if i = 2 then some (.ptr 0 0xa0) else if i = 10 then some (.ptr 1 0) else none
def ovH (i : Nat) : Option Sym :=
  if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 0xa0)
  else if i = 9 then some (.ptr 1 0) else none

def SE : SState := entryState ovE [frR, outW] []
def S0 : SState := entryState (fun _ => none) [] []
def SH : SState := entryState ovH [frRo, outW] []

def regsE (m : Machine) : List (Word × Nat) :=
  [(m.reg 2 - BitVec.ofNat 64 0xa0, 0xa0), (m.reg 10, 32)]
def regsH (m : Machine) : List (Word × Nat) := [(m.reg 2, 0xa0), (m.reg 9, 32)]

sym_run runE := run image pcs fuel progEntry SE
sym_run runS := run image pcs fuel pcS S0
sym_run runR := run image pcs fuel pcR S0
sym_run runH := run image pcs fuel pcH SH

end ZesuExec.Fn.SszRoot.Prog
