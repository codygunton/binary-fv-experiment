import ZesuExec.Fn.Scratch.SA.Lemmas
import ZesuExec.Fn.Scratch.SA.Image

/-!
# `scratch_arena.alloc` (`SA+0x0`): symbolic runs

On `SA.image`: the function's code and `alt_fl_alloc`'s vtable (rodata), from which the run reads
the child's `alloc`.

Regions: 0 the 64-byte frame below the entry `sp`, 1 the `ScratchArena` at `ctx = a0` (`child.ptr`
at 0, `child.vtable` at 8, known to hold `alt_fl_alloc.vtable+0x0`, `chunks` at 16, `last_chunk_size` at 24);
after the null test of `chunks`, 2 the newest chunk's `cap` and `used` words; after the call's
null test, 2 the new chunk's 24-byte header.

Cut points: the entry; `SA+0x40` after the null test of `chunks`; `SA+0x7c` where a new
chunk is requested; `SA+0xd8` the return of the child allocator's `alloc`; `SA+0xdc` after
its null test.
-/

namespace ZesuExec.Fn.Scratch
open ZesuExec ZesuExec.Sym ZesuExec.Fn.Scratch.SA

def aCutsS : List Nat := [addr% SA, addr% SA + 0x40, addr% SA + 0x7c, addr% SA + 0xd8, addr% SA + 0xdc]

def frame64R : Region := ⟨some 64, 16, true⟩
def arenaR : Region := ⟨some 32, 1, true⟩
def hdrR : Region := ⟨some 24, 1, true⟩

/-- `child.vtable` holds `alt_fl_alloc`'s vtable `alt_fl_alloc.vtable+0x0`. -/
def knownS : List Write := [⟨1, 8, 8, .lit sym% alt_fl_alloc.vtable⟩]

def ovAE (i : Nat) : Option Sym :=
  if i = 2 then some (.ptr 0 64) else if i = 10 then some (.ptr 1 0) else none
/-- Inside the frame: `sp`, `s0 = sp + 64`, `s3 = ctx`. -/
def ovIn (i : Nat) : Option Sym :=
  if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 64)
  else if i = 19 then some (.ptr 1 0) else none
def ovAJ (i : Nat) : Option Sym := if i = 10 then some (.ptr 2 (-8)) else ovIn i
def ovAN (i : Nat) : Option Sym := if i = 10 then some (.ptr 2 0) else ovIn i

def SAE : SState := Fn.entryState ovAE [frame64R, arenaR] knownS
def SAJ : SState := Fn.entryState ovAJ [frame64R, arenaR, capR] knownS
def SAS : SState := Fn.entryState ovIn [frame64R, arenaR] knownS
def SAN : SState := Fn.entryState ovAN [frame64R, arenaR, hdrR] knownS

sym_run saRunE := run SA.image aCutsS 64 addr% SA SAE
sym_run saRunJ := run SA.image aCutsS 64 addr% SA + 0x40 SAJ
sym_run saRunS := run SA.image aCutsS 64 addr% SA + 0x7c SAS
sym_run saRunR := run SA.image aCutsS 64 addr% SA + 0xd8 SAS
sym_run saRunN := run SA.image aCutsS 64 addr% SA + 0xdc SAN

end ZesuExec.Fn.Scratch
