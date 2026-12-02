import ZesuExec.Fn.F5.Spec
import ZesuExec.Fn.F5.Snaps
import ZesuExec.Fn.WinSnap
import ZesuExec.Fn.Alloc.Spec

/-!
# F5 `toOwnedSlice` (40-byte entries): `Pre` and `Post` on Unicorn snapshots (contract rule (b))

`snapOk eb empty` (the text of `ToOwned.snapOk`, `Fn/F4/Snap.lean`) on a window snapshot
(`Fn/WinSnap.lean`; `tools/snap.py --fn F5`, rendered by `tools/snap_post.py --kind win`) with
`entriesElementBytes = 40` and `entriesEmptyPointer = 8`. `Pre`'s numeric conditions:
`StackOk 112` without presence, `RetAligned`, result, header and allocator object in RAM and
8-aligned, `n ≤ c`, `0 < p`, the buffer in RAM, the allocator's vtable, and the ranges apart.
`Post`: `Returns`; every changed byte in the result, the header, the stack, the scratch word, the
buffer or the allocator's arena (`Alloc.arenaB`, standing for `A.Priv L`); and: when `n = 0`, the
header `{empty, 0, 0}`, the result `{p, 0}` and the scratch word unchanged; else either a block
`p'` in RAM holding the entry's items, the header `{p, 0, 0}`, the result `{p', n}` and the scratch
word holding `n * eb`, or the error image with code 2, the header and the scratch word unchanged.
The allocator's state (`Heap`) and `(p, c * eb) ∈ L` are not tested here (the allocator's own
snapshots test `Heap`).
-/

namespace ZesuExec.Fn.F5
open ZesuExec.Fn.Emu ZesuExec.Fn.ToOwned

/-- `HeaderIs` after the return. -/
def headerB (s : ESnap) (hdr p n c : Nat) : Bool :=
  s.word true hdr == some p && s.word true (hdr + 8) == some n && s.word true (hdr + 16) == some c

/-- `ResultImage` after the return. -/
def resultB (s : ESnap) (res ptr len : Nat) : Bool :=
  s.word true res == some ptr && s.word true (res + 8) == some len &&
    bytesAtB s (res + 16) [0, 0] && sameB s (res + 18) 6

/-- `ErrorImage` after the return. -/
def errorB (s : ESnap) (res code : Nat) : Bool :=
  sameB s res 16 && bytesAtB s (res + 16) (natBytes 2 code) && sameB s (res + 18) 6

def snapOk (eb empty : Nat) (s : ESnap) : Bool :=
  let res := s.r0 10; let hdr := s.r0 11; let ao := s.r0 12; let st := s.r0 2 - 112
  let ep := Layout.extraParams
  match s.word false hdr, s.word false (hdr + 8), s.word false (hdr + 16) with
  | some p, some n, some c =>
    let cb := c * eb
    -- Pre
    stackB s 112 && retAlignedB s && ramB res 24 && res % 8 == 0 && ramB hdr 24 && hdr % 8 == 0 &&
    n ≤ c && 0 < p && (c == 0 || ramB p cb) && ramB ao 16 && ao % 8 == 0 &&
    s.word false (ao + 8) == some vtable &&
    apartB res 24 hdr 24 && apartB res 24 ao 16 && apartB res 24 st 112 && apartB res 24 ep 8 &&
    apartB hdr 24 ao 16 && apartB hdr 24 st 112 && apartB hdr 24 ep 8 &&
    apartB ao 16 st 112 && apartB ao 16 ep 8 && apartB st 112 ep 8 &&
    (c == 0 || (apartB p cb res 24 && apartB p cb hdr 24 && apartB p cb ao 16 &&
      apartB p cb st 112 && apartB p cb ep 8)) &&
    -- Post
    returnsB s &&
    keepsB s (fun a => inR res 24 a || inR hdr 24 a || inR st 112 a || inR ep 8 a ||
      Alloc.arenaB a || (0 < c && inR p cb a)) &&
    (if n = 0 then headerB s hdr empty 0 0 && resultB s res p 0 && sameB s ep 8
     else
       (match s.word true res, s.read false p (n * eb) with
        | some p', some items =>
          0 < p' && ramB p' (n * eb) && bytesAtB s p' items && headerB s hdr p 0 0 &&
            resultB s res p' n && bytesAtB s ep (natBytes 8 (n * eb % 2 ^ 64))
        | _, _ => false) ||
       (headerB s hdr p n c && errorB s res 2 && sameB s ep 8))
  | _, _, _ => false

/-- Contract rule (b): `Pre` and `Post` hold on the Unicorn snapshots `test/snapshots/F5`,
evaluated by `decide`. -/
theorem post_snapshot : snaps.all (snapOk elemBytes emptyPtr.toNat) = true := by
  decide +kernel

end ZesuExec.Fn.F5
