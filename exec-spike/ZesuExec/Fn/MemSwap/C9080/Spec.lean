import ZesuExec.Fn.MemSwap.C9080.Addr
import ZesuExec.Fn.Base

/-!
# `mem.swap__anon_9080` (`Swap9080+0x0`, 82 instructions): contract

`std.mem.swap(T, a, b)` (`std/mem.zig`: `tmp = a.*; a.* = b.*; b.* = tmp`) for the 24-byte
`main.buildAccessedEntries.SortEntry` that `sort.block.block__anon_9057` sorts; `a0` = `a`,
`a1` = `b` (DWARF, `map/varloc/f_80074838.json`). The code (read from the binary) is straight
line: an 80-byte frame saving `ra`, `s0`–`s7`; it loads bytes `0`–`12` of `b` (`lh`, `ld` at
offset 2, `lbu`, `lh`) and bytes `0`–`20` of `a`, then stores `b`'s bytes into `a` in three
groups (`0`–`16`, `17`–`20`, `21`–`23`), reading `b`'s bytes `13`–`23` and `a`'s bytes `21`–`23`
in between, then stores `a`'s saved bytes `0`–`23` into `b`.

The interleaving makes partial overlap wrong (after `a`'s bytes `0`–`12` are written it still
reads `b`'s bytes `17`–`23`), but `a = b` and disjoint elements both swap: with `a = b` every
store writes back the byte it read. `Pre` allows exactly these two cases (Zig's `*T` arguments
are either the same element or two different elements of one array).

`PreAt img` (over the image `img`; programme plan S38.4): rodata loaded, an 80-byte frame below
`sp`, a 4-aligned return address, the two 24-byte elements present and writable, equal or
disjoint, and disjoint from the frame.
`Post`: a return (callee-saved registers restored), memory changed only in the two elements and
the frame, and each element holds the other's entry bytes.
`Contract img` is `Spec` over `img`; `Final.lean` states it at `zesuImage` (`Pre`, `swap9080_spec`).
-/

namespace ZesuExec.Fn.MemSwap.C9080
open ZesuExec

/-- `n` as a word. -/
abbrev w (n : Nat) : Word := BitVec.ofNat 64 n

def entry : Nat := addr% Swap9080
/-- The one path is 82 instructions long. -/
def bound : Nat := 82
/-- frame size -/
def fs : Nat := 80
/-- element size (`SortEntry`) -/
def E : Nat := 24

def frame (m : Machine) : Word := m.reg 2 - w fs

/-- The 24 bytes at `p` are present and writable. -/
def ElemOk (m : Machine) (p : Word) : Prop :=
  Machine.writable p.toNat E = true ∧ ∀ j < E, (m.mem (p + w j)).isSome

/-- The precondition over the image `img` (`Final.lean`: `Pre` is `PreAt zesuImage`). -/
def PreAt (img : Image) (m : Machine) : Prop :=
  RodataLoaded img m ∧ StackOk m fs ∧ RetAligned m ∧
  ElemOk m (m.reg 10) ∧ ElemOk m (m.reg 11) ∧
  (m.reg 10 = m.reg 11 ∨ Disjoint (m.reg 10, E) (m.reg 11, E)) ∧
  Disjoint (m.reg 10, E) (frame m, fs) ∧ Disjoint (m.reg 11, E) (frame m, fs)

/-- The two elements or the frame. -/
def Writes (m : Machine) (a : Word) : Prop :=
  InRange (m.reg 10) E a ∨ InRange (m.reg 11) E a ∨ InRange (frame m) fs a

def Post (m m' : Machine) : Prop :=
  Returns m m' ∧ SameOutside (Writes m) m m' ∧
  ∀ j < E, m'.mem (m.reg 10 + w j) = m.mem (m.reg 11 + w j) ∧
    m'.mem (m.reg 11 + w j) = m.mem (m.reg 10 + w j)

/-- The contract over the image `img`. -/
def Contract (img : Image) : Prop := Spec img entry bound (PreAt img) Post

end ZesuExec.Fn.MemSwap.C9080
