import ZesuExec.Fn.F1.Spec
import ZesuExec.Fn.F1.Snaps
import ZesuExec.Fn.WinSnap
import ZesuExec.Fn.Alloc.Snap

/-!
# F1 `ensureTotalCapacity`: `Pre` and `Post` on Unicorn snapshots (contract rule (b))

`snapOk` on a window snapshot (`Fn/WinSnap.lean`; `tools/snap.py --fn F1`, rendered by
`tools/snap_post.py --kind win`). `Pre`'s numeric conditions: `StackOk 128` without presence,
`RetAligned`, the header and the allocator object in RAM and 8-aligned, `n ≤ c`, `0 < p`, the
buffer in RAM, the allocator's vtable, `req < 2^32`, and the ranges apart. `Post`: `Returns`;
every changed byte in the header, the stack, the scratch word, the buffer or the allocator's arena
(`Alloc.arenaB`, standing for `A.Priv L`); and, by the request: when `req ≤ c`, `a0 = 0`, the
header and the scratch word unchanged; else either `a0 = 0` with the header `{p', n, grown req}`,
`p'` in RAM holding the entry's items and the scratch word holding `n * 32`, or `a0 = 2` with the
header and the scratch word unchanged. The allocator's state (`Heap`) and `(p, c * 32) ∈ L` are not
tested here (the allocator's own snapshots test `Heap`).
-/

namespace ZesuExec.Fn.F1
open ZesuExec.Fn.Emu

/-- `HeaderIs` after the return. -/
def headerB (s : ESnap) (hdr p n c : Nat) : Bool :=
  s.word true hdr == some p && s.word true (hdr + 8) == some n && s.word true (hdr + 16) == some c

def snapOk (s : ESnap) : Bool :=
  let hdr := s.r0 10; let ao := s.r0 11; let req := s.r0 12; let st := s.r0 2 - 128
  let ep := Layout.extraParams
  match s.word false hdr, s.word false (hdr + 8), s.word false (hdr + 16) with
  | some p, some n, some c =>
    let cb := c * elemBytes
    -- Pre
    stackB s 128 && retAlignedB s && ramB hdr 24 && hdr % 8 == 0 && n ≤ c && 0 < p &&
    (c == 0 || ramB p cb) && ramB ao 16 && ao % 8 == 0 &&
    s.word false (ao + 8) == some vtable && req < 2 ^ 32 &&
    apartB hdr 24 ao 16 && apartB hdr 24 st 128 && apartB ao 16 st 128 && apartB hdr 24 ep 8 &&
    apartB ao 16 ep 8 && apartB st 128 ep 8 &&
    (c == 0 || (apartB p cb hdr 24 && apartB p cb ao 16 && apartB p cb st 128 && apartB p cb ep 8)) &&
    -- Post
    returnsB s &&
    keepsB s (fun a => inR hdr 24 a || inR st 128 a || inR ep 8 a || Alloc.arenaB a ||
      (0 < c && inR p cb a)) &&
    (if req ≤ c then s.r1 10 == 0 && headerB s hdr p n c && sameB s ep 8
     else
       (s.r1 10 == 0 &&
         match s.word true hdr, s.read false p (n * elemBytes) with
         | some p', some items =>
           headerB s hdr p' n (grown req % 2 ^ 64) && 0 < p' && ramB p' (grown req * elemBytes) &&
           bytesAtB s p' items && bytesAtB s ep (natBytes 8 (n * elemBytes % 2 ^ 64))
         | _, _ => false) ||
       (s.r1 10 == 2 && headerB s hdr p n c && sameB s ep 8))
  | _, _, _ => false

/-- Contract rule (b): `Pre` and `Post` hold on the Unicorn snapshots `test/snapshots/F1`,
evaluated by `decide`. -/
theorem post_snapshot : snaps.all snapOk = true := by decide +kernel

end ZesuExec.Fn.F1
