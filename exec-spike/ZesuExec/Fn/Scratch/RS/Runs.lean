import ZesuExec.Fn.Scratch.RS.Lemmas
import ZesuExec.Fn.Scratch.RS.Image

/-!
# `scratch_arena.remap`: symbolic runs

On `RS.image`, the function's own code; `remap` reads no rodata. `ScratchArena`
(`src/stateless/executor/scratch_arena.zig`): `chunks` at 16 (the newest chunk or null); a chunk
header holds `cap` at 8, `used` at 16. `remap` loads `chunks` and stops if it is null; otherwise
it sets up a 16-byte frame and works on the newest chunk's header.

Cut points: the entry (region 0: the `chunks` word, `a0 = ptr 0 (-16)`) and the instruction after
the null test (region 0 the chunk's `cap` and `used` words, `a3 = ptr 0 (-8)`; region 1 the 16
bytes below `sp`).
-/

namespace ZesuExec.Fn.Scratch.RS
open ZesuExec ZesuExec.Sym

def ovE (i : Nat) : Option Sym := if i = 10 then some (.ptr 0 (-16)) else none
def SE : SState := Fn.entryState ovE [wordR] []

end ZesuExec.Fn.Scratch.RS

namespace ZesuExec.Fn.Scratch
open ZesuExec ZesuExec.Sym ZesuExec.Fn.Scratch.RS

def remapJ : Nat := addr% RS + 0x8

def ovRJ (i : Nat) : Option Sym :=
  if i = 13 then some (.ptr 0 (-8)) else if i = 2 then some (.ptr 1 16) else none

def SRJ : SState := Fn.entryState ovRJ [capR, frameR] []

sym_run rsRunE := run RS.image [remapEntry, remapJ] 48 remapEntry SE
sym_run rsRunJ := run RS.image [remapEntry, remapJ] 48 remapJ SRJ

end ZesuExec.Fn.Scratch
