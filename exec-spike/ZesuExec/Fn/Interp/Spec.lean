import ZesuExec.Fn.Interp.Model
import ZesuExec.Fn.Interp.Runs
import ZesuExec.Fn.MergeInPlace.Spill
import ZesuExec.Fn.Alloc.Inv

/-!
# `runDispatch`: the abstraction to EVM frames and the draft contract (plan S34 step 3)

Draft, unreviewed, tier 2. `σ : Sig` is the entry machine and the allocator's live blocks there.
`absF m I` reads an EVM `Frame` (`Interp/Model.lean`) off the `Interpreter` at `I` (field offsets
in `Interp/Runs.lean`): the legacy-analyzed code bytes, `bytecode.pc`, `gas.remaining`, the
operand stack (slot `k` the 32 little-endian bytes at `stack.data + 32 k`, four `u64` limbs; the
list top first), the memory words and bytes, `continue_execution`.

`Pre`: the frame (1008 bytes below `sp`), the `Interpreter`, the context, the code bytes, the
stack buffer (`stack.data`, 1024 slots: `Stack.new`, `stack.zig`) and the memory buffer lie in
RAM (the code in readable memory), are present and pairwise disjoint; `ctx.interpreter = self`
(`runWithHost`, `interpreter.zig:489-492`); the bytecode is legacy-analyzed (union tag bit);
`stack.length ≤ 1024`; the memory length a multiple of 32 within the capacity; the allocator
invariant with the memory buffer a live block, apart from every region above.

`Post`: a return; memory changed only in the frame, the `Interpreter`, the stack buffer and
the allocator's private memory at entry; and the frame at return is, under `Sim`, reached from
the entry frame by `Steps` with the frame halted or a sub-call pending. Draft: the cold handlers
(the indirect calls through `InstructionTable`) touch the host state, whose footprint and
meaning are model M7 (`OPEN/top/MEANING.md`); until then `Steps` has only this probe's opcodes
and those paths stay open.
-/

namespace ZesuExec.Fn.Interp
open ZesuExec ZesuExec.Sym ZesuExec.Machine
open ZesuExec.Fn.MergeInPlace (w FrameU64)

/-! ## Reading the `Interpreter` -/

/-- The byte at `a` (`0` when absent). -/
def bt (m : Machine) (a : Word) : Byte := (m.mem a).getD 0

/-- The little-endian `u64` at `a`. -/
def u64 (m : Machine) (a : Word) : Word := ofBytesLE (byteList (fun j => bt m (a + w j)) 0 8)

section
variable (m : Machine) (I : Word)

def fld (off : Nat) : Word := u64 m (I + w off)
def codePtr : Word := fld m I 432
def codeLen : Word := fld m I 440
def pcF : Word := fld m I 488
def gasF : Word := fld m I 512
def dataF : Word := fld m I 568
def capF : Word := fld m I 576
def lenF : Word := fld m I 584
def memPtr : Word := fld m I 624
def memLen : Word := fld m I 632
def memCap : Word := fld m I 640
def tagB : Byte := bt m (I + w 480)
def contB : Byte := bt m (I + w 496)
def pendB : Byte := bt m (I + w 416)
def specB : Byte := bt m (I + w 681)

/-- Limb `i` (`< 4`) of stack slot `k`. -/
def limb (k i : Nat) : Word := u64 m (dataF m I + w (32 * k + 8 * i))

/-- The value of stack slot `k`. -/
def slot (k : Nat) : Nat :=
  (limb m I k 0).toNat + 2 ^ 64 * (limb m I k 1).toNat + 2 ^ 128 * (limb m I k 2).toNat +
    2 ^ 192 * (limb m I k 3).toNat

/-- The operand stack, top first. -/
def stackL : List Nat := (List.range (lenF m I).toNat).reverse.map (slot m I)

def codeL : List Nat := (List.range (codeLen m I).toNat).map fun j => (bt m (codePtr m I + w j)).toNat

def memB (j : Nat) : Nat := if j < (memLen m I).toNat then (bt m (memPtr m I + w j)).toNat else 0

/-- The EVM frame the `Interpreter` at `I` holds. -/
def absF : Frame where
  code := codeL m I
  pc := (pcF m I).toNat
  gas := (gasF m I).toNat
  stack := stackL m I
  memWords := (memLen m I).toNat / 32
  mem := memB m I
  running := decide (contB m I ≠ 0)

end

/-! ## The parameters and the regions -/

structure Sig where
  /-- the entry machine -/
  m : Machine
  /-- the allocator's live blocks at entry -/
  L : List (Word × Nat)

namespace Sig
variable (σ : Sig)
def I : Word := σ.m.reg 10
def C : Word := σ.m.reg 12
def frame : Word := σ.m.reg 2 - w fs
end Sig

/-- The dispatch table `RD.jt0`. -/
def tbl : Nat := sym% interpreter.runDispatch__anon_13271.jt0

/-- The table word for opcode `op`: the handler `continue :sw` jumps to. -/
def tgt (op : Nat) : Nat :=
  (ofBytesLE (byteList (fun j => BitVec.ofNat 8 ((zesuImage.rodataByte? (tbl + 8 * op + j)).getD 0)) 0 8)).toNat

/-- The six RAM regions (frame, `Interpreter`, context, code, stack buffer, memory buffer) of
the machine `mh` for the parameters `σ`. -/
def regs6 (σ : Sig) (mh : Machine) : List (Word × Nat) :=
  [(σ.frame, fs), (σ.I, 688), (σ.C, 16), (codePtr mh σ.I, (codeLen mh σ.I).toNat),
    (dataF mh σ.I, 32 * 1024), (memPtr mh σ.I, (memCap mh σ.I).toNat)]

/-- Region shapes and presence (`Lay`): the six regions lie in RAM, are pairwise disjoint and
present; the frame is 16-aligned; rodata is loaded. -/
def Lay (σ : Sig) (mh : Machine) : Prop :=
  RodataLoaded zesuImage mh ∧ σ.frame.toNat % 16 = 0 ∧
  (regs6 σ mh).Pairwise Disjoint ∧ (∀ p ∈ regs6 σ mh, writable p.1.toNat p.2 = true) ∧
  ∀ p ∈ regs6 σ mh, ∀ j < p.2, (mh.mem (p.1 + w j)).isSome

/-- Field facts. -/
def Fld (σ : Sig) (mh : Machine) : Prop :=
  u64 mh σ.C = σ.I ∧ tagB mh σ.I &&& 1 = 1 ∧ capF mh σ.I = w 1024 ∧
  (lenF mh σ.I).toNat ≤ 1024 ∧ (memLen mh σ.I).toNat ≤ (memCap mh σ.I).toNat ∧
  (memLen mh σ.I).toNat % 32 = 0

/-- The callee-saved registers and their frame slots (`ra`, `s0`–`s11` at `1000 - 8 k`). -/
def saved : List (Nat × Nat) :=
  [(1000, 1), (992, 8), (984, 9), (976, 18), (968, 19), (960, 20), (952, 21), (944, 22),
    (936, 23), (928, 24), (920, 25), (912, 26), (904, 27)]

/-- The registers the loop keeps. -/
def Rg (σ : Sig) (mh : Machine) : Prop :=
  mh.reg 2 = σ.frame ∧ mh.reg 8 = σ.m.reg 2 ∧ mh.reg 9 = σ.I ∧ mh.reg 18 = σ.C ∧
  mh.reg 21 = codePtr mh σ.I ∧ mh.reg 22 = codeLen mh σ.I ∧ mh.reg 24 = w tbl ∧
  mh.reg 19 = w (specB mh σ.I).toNat ∧
  ∀ s ∈ saved, FrameU64 mh σ.frame s.1 (σ.m.reg (Fin.ofNat 32 s.2))

/-! ## Pre, Post -/

/-- What `runDispatch` may write: the frame, the `Interpreter`, the stack buffer, the allocator's
private memory at entry. -/
def Writes (σ : Sig) (a : Word) : Prop :=
  InRange σ.frame fs a ∨ InRange σ.I 688 a ∨ InRange (dataF σ.m σ.I) (32 * 1024) a ∨
    InRange (memPtr σ.m σ.I) (memCap σ.m σ.I).toNat a ∨ Alloc.Priv σ.L a

def Pre (σ : Sig) : Prop :=
  StackOk σ.m fs ∧ RetAligned σ.m ∧ Lay σ σ.m ∧ Fld σ σ.m ∧ pendB σ.m σ.I &&& 3 = 0 ∧
  Alloc.Heap σ.L σ.m

def Post (σ : Sig) (m' : Machine) : Prop :=
  Returns σ.m m' ∧ SameOutside (Writes σ) σ.m m' ∧
  ∃ F, Steps (absF σ.m σ.I) F ∧ Sim F (absF m' σ.I) ∧
    ((absF m' σ.I).running = false ∨ pendB m' σ.I &&& 3 ≠ 0)

end ZesuExec.Fn.Interp
