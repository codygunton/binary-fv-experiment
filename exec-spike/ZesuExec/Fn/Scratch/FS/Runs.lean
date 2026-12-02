import ZesuExec.Fn.Scratch.FS.Lemmas

/-!
# `scratch_arena.free` (`FS+0x0`): symbolic runs

On `FS.image`, the function's own code; `free` reads no rodata. `ScratchArena`
(`src/stateless/executor/scratch_arena.zig`): `chunks` at 16 (the newest chunk or null); a chunk
header holds `used` at 16. `free` loads `chunks` and stops if it is null; otherwise it sets up a
16-byte frame and works on the newest chunk's `used`.

Cut points: the entry (region 0: the `chunks` word, `a0 = ptr 0 (-16)`) and the instruction after
the null test (region 0 the chunk's `used` word, `a0 = ptr 0 (-16)`; region 1 the 16 bytes below
`sp`).
-/

namespace ZesuExec.Fn.Scratch
open ZesuExec ZesuExec.Sym ZesuExec.Fn.Scratch.FS

def freeJ : Nat := addr% FS + 0x8

def ovFJ (i : Nat) : Option Sym :=
  if i = 10 then some (.ptr 0 (-16)) else if i = 2 then some (.ptr 1 16) else none

def SFJ : SState := Fn.entryState ovFJ [wordR, frameR] []

sym_run fsRunE := run FS.image [freeEntry, freeJ] 32 freeEntry SE
sym_run fsRunJ := run FS.image [freeEntry, freeJ] 32 freeJ SFJ

end ZesuExec.Fn.Scratch
