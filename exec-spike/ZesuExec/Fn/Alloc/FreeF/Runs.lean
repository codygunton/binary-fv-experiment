import ZesuExec.Fn.Alloc.FreeF.Addr
import ZesuExec.Fn.Alloc.FreeF.Lemmas
import ZesuExec.Fn.Alloc.FreeF.Image

/-!
# `alt_fl_alloc.free` (`FreeF+0x0`): symbolic runs

On `FreeF.image`, the function's own code; `free` reads no rodata. Cut points
(`Fn/Alloc/FreeF/Vc.lean`): the entry; the two joins of the size-class search (`FreeF+0x1f8`,
`FreeF+0x1fc`), where the frame holding the saved `ra` and `s0` is region 0; and the push
(`FreeF+0x238`, after `free_lists + 8 * class`), where the head cell, the freed block's first word
and the frame are regions 0, 1, 2.
-/

namespace ZesuExec.Fn.Alloc
open ZesuExec ZesuExec.Sym ZesuExec.Fn.Alloc.FreeF

def fCuts : List Nat := [addr% FreeF, addr% FreeF + 0x1f8, addr% FreeF + 0x1fc, addr% FreeF + 0x238]

def ovFE (i : Nat) : Option Sym := if i = 2 then some (.ptr 0 16) else none
def ovFJ (i : Nat) : Option Sym := if i = 2 then some (.ptr 0 0) else none
def ovFF (i : Nat) : Option Sym :=
  if i = 10 then some (.ptr 0 (-8)) else if i = 11 then some (.ptr 1 0)
  else if i = 2 then some (.ptr 2 0) else none

def SFE : SState := Fn.entryState ovFE [frameR] []
def SFJ : SState := Fn.entryState ovFJ [frameR] []
def SFF : SState := Fn.entryState ovFF [wordR, wordR, frameR] []

sym_run fRunE := run FreeF.image fCuts 64 addr% FreeF SFE
sym_run fRunJ1 := run FreeF.image fCuts 64 addr% FreeF + 0x1f8 SFJ
sym_run fRunJ2 := run FreeF.image fCuts 64 addr% FreeF + 0x1fc SFJ
sym_run fRunF := run FreeF.image fCuts 64 addr% FreeF + 0x238 SFF

end ZesuExec.Fn.Alloc
