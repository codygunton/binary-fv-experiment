import ZesuExec.Fn.Common
import ZesuExec.Fn.MergeInPlace.Cuts
import ZesuExec.Image.Names

/-!
# `interpreter.runDispatch__anon_13271` (`RD`): cut points, states and runs (plan S34 step 3)

`runDispatch(self = a0, table = a1, ctx = a2)` with `check_pending = true` (`interpreter.zig:554`).
The prologue saves `ra`, `s0`–`s11` in a 1008-byte frame, keeps `self` in `s1`, `ctx` in `s2`,
the code slice `self.bytecode.bytes()` in `s5` (pointer) and `s6` (length), `spec_id` in `s3`
and the 256-entry dispatch table `RD.jt0` in `s8`. Every case of the labelled switch ends with
its own copy of the computed goto `continue :sw opcodeAt(code, pc)`: `lbu` of the code byte at
`s5 + pc` (or opcode `0` past the end), `ld` of the table word, `jr`.

Regions of every handler-head state `SH` (`ZesuExec.Fn.Interp.SH`): 0 the frame (1008 bytes),
1 the `Interpreter` (688 bytes, DWARF of the pinned debug object), 2 the `InstructionContext`
(16 bytes; its first word is `self`, `known`), 3 the code bytes (size: the code length, `s6`),
4 the dispatch table (2048 bytes of `.rodata`). Interpreter fields (DWARF offsets):
`pending` tag `+416` (low two bits), `bytecode.inner` legacy-analyzed code pointer and length
`+432`/`+440`, union tag `+480` (bit 0: legacy-analyzed), `bytecode.pc` `+488`,
`continue_execution` `+496`, `gas.remaining` `+512`, `stack.data` pointer/length `+568`/`+576`,
`stack.length` `+584`, `memory.buffer` items pointer/length/capacity `+624`/`+632`/`+640`,
`runtime_flags.spec_id` `+681`, `result` `+682`.

Cut points of this probe (S34 step 3): the entry, the dispatch head `RD+0x84` (the first computed
goto, with `s8` the table), the 87 distinct jump-table targets (the handler heads; one state
`SH` for all), the epilogue join `RD+0x54ac`, and inside the three probed handlers the points
where a stack slot address is formed (`ADD` `RD+0x11c`, `PUSH1` `RD+0x1be8`, `MLOAD`
`RD+0x1260`), plus `MLOAD`'s return from `expandMemory` `RD+0x12bc` and its memory read
`RD+0x12fc`. A slot region's base is `stack.data + 32·len − 32·k` (`k` the slots the handler
touches); the `known` word at `+568` is written so that the code's `data + (len << 5)` folds to
the region pointer (`Sym.addFold`).
-/

namespace ZesuExec.Fn.Interp
open ZesuExec ZesuExec.Sym
open ZesuExec.Fn.MergeInPlace (ovL)

/-- Frame size. -/
def fs : Nat := 1008

def frameR : Region := ⟨some fs, 16, true⟩
def interpR : Region := ⟨some 688, 1, true⟩
def ctxR : Region := ⟨some 16, 1, false⟩
def codeR : Region := ⟨none, 1, false⟩
def tableR : Region := ⟨some 2048, 1, false⟩
/-- `n` bytes of stack slots. -/
def slotR (n : Nat) : Region := ⟨some n, 1, true⟩
/-- the 32 memory bytes `MLOAD` reads -/
def memR : Region := ⟨some 32, 1, false⟩

def baseRegions : List Region := [frameR, interpR, ctxR, codeR, tableR]

/-- Registers every handler head keeps: `sp`, `s0`, `self`, `ctx`, the code pointer, the table. -/
def headRegs : List (Nat × Sym) :=
  [(2, .ptr 0 0), (8, .ptr 0 fs), (9, .ptr 1 0), (18, .ptr 2 0), (21, .ptr 3 0), (24, .ptr 4 0)]

/-- `ctx.interpreter = self`; the legacy-analyzed code pointer and length are `s5`, `s6`. -/
def headKnown : List Write := [⟨2, 0, 8, .ptr 1 0⟩, ⟨1, 432, 8, .ptr 3 0⟩, ⟨1, 440, 8, .var 22⟩]

/-- The handler-head state (all 87 heads). -/
def SH : SState := entryState (ovL headRegs) baseRegions headKnown

/-- `stack.data` written as `slot base + off − (len << 5)` (`len` the word at `+584`). -/
def dataSym (off : Int) : Sym := .bin .sub (.ptr 5 off) (.bin .sll (.init 1 584 8) (.lit 5))

/-- `ADD` after the underflow check: `a0 = self`, `a1 = data + 32·len` (= slot base + 64). -/
def SAddB : SState :=
  entryState (ovL (headRegs ++ [(10, .ptr 1 0), (11, .ptr 5 64)])) (baseRegions ++ [slotR 64])
    headKnown

/-- `PUSH1` after the overflow check, at the join of the two `bytes()` arms (legacy-analyzed:
`a2` the code pointer, `a4` its length): `a0 = self`, `a1 = stack.length`. -/
def SPushB : SState :=
  entryState (ovL (headRegs ++ [(10, .ptr 1 0), (11, .init 1 584 8), (12, .ptr 3 0), (14, .var 22)]))
    (baseRegions ++ [slotR 32]) (headKnown ++ [⟨1, 568, 8, dataSym 0⟩])

/-- `MLOAD` after the underflow check: `s4 = self`, `a0 = data + 32·len` (= slot base + 32). -/
def SMloadB : SState :=
  entryState (ovL (headRegs ++ [(20, .ptr 1 0), (10, .ptr 5 32)])) (baseRegions ++ [slotR 32])
    (headKnown ++ [⟨1, 568, 8, dataSym 32⟩])

/-- `MLOAD` after `expandMemory` returns: `s4 = self`. -/
def SMloadR : SState :=
  entryState (ovL (headRegs ++ [(20, .ptr 1 0)])) (baseRegions ++ [slotR 32])
    (headKnown ++ [⟨1, 568, 8, dataSym 32⟩])

/-- `MLOAD`'s memory read: `a1 = memory + offset` (region 6), `a3 = data + 32·len` (= slot
base + 32). -/
def SMloadM : SState :=
  entryState (ovL (headRegs ++ [(11, .ptr 6 0), (13, .ptr 5 32)]))
    (baseRegions ++ [slotR 32, memR]) headKnown

/-! ## Cut points -/

def entry : Nat := addr% RD + 0x0
def disp : Nat := addr% RD + 0x84
def epi : Nat := addr% RD + 0x54ac

def addH : Nat := addr% RD + 0xd8
def addB : Nat := addr% RD + 0x11c
def mloadH : Nat := addr% RD + 0x1224
def mloadB : Nat := addr% RD + 0x1260
def mloadR : Nat := addr% RD + 0x12bc
def mloadM : Nat := addr% RD + 0x12fc
def push1H : Nat := addr% RD + 0x1b5c
def push1B : Nat := addr% RD + 0x1bc4

/-- The joins after each probed handler's body: `lbu a0, 496(s1)` (`continue_execution`), then the
`pending` test, then the computed goto. -/
def addD : Nat := addr% RD + 0x198
def mloadD : Nat := addr% RD + 0x1480
def push1D : Nat := addr% RD + 0x1c0c

/-- The entry: `a0 = self` (region 1), `a2 = ctx` (region 2), `sp` the frame's top; the code
length is `var 32`. -/
def S0 : SState :=
  entryState (ovL [(2, .ptr 0 fs), (10, .ptr 1 0), (12, .ptr 2 0)]) baseRegions
    [⟨2, 0, 8, .ptr 1 0⟩, ⟨1, 432, 8, .ptr 3 0⟩, ⟨1, 440, 8, .var 32⟩]

/-- The 87 distinct words of the dispatch table `RD.jt0`, in address order
(`handlers_table` checks them against the image's rodata). -/
def handlers : List Nat := [
  addr% RD + 0xac, addr% RD + 0xd8, addr% RD + 0x1e0, addr% RD + 0x354, addr% RD + 0x460, addr% RD + 0x57c,
  addr% RD + 0x698, addr% RD + 0x78c, addr% RD + 0x854, addr% RD + 0x938, addr% RD + 0xa1c, addr% RD + 0xb00,
  addr% RD + 0xbc8, addr% RD + 0xd74, addr% RD + 0xf20, addr% RD + 0x1190, addr% RD + 0x1224, addr% RD + 0x14c8,
  addr% RD + 0x1768, addr% RD + 0x1880, addr% RD + 0x19a8, addr% RD + 0x1afc, addr% RD + 0x1b5c, addr% RD + 0x1c54,
  addr% RD + 0x1d8c, addr% RD + 0x1efc, addr% RD + 0x2054, addr% RD + 0x21dc, addr% RD + 0x2374, addr% RD + 0x2538,
  addr% RD + 0x26c0, addr% RD + 0x2898, addr% RD + 0x2a70, addr% RD + 0x2c48, addr% RD + 0x2e20, addr% RD + 0x2ff8,
  addr% RD + 0x31d0, addr% RD + 0x33a8, addr% RD + 0x3580, addr% RD + 0x37b4, addr% RD + 0x39e8, addr% RD + 0x3c1c,
  addr% RD + 0x3e50, addr% RD + 0x4084, addr% RD + 0x42b8, addr% RD + 0x44e8, addr% RD + 0x472c, addr% RD + 0x49dc,
  addr% RD + 0x4c8c, addr% RD + 0x4f3c, addr% RD + 0x51ec, addr% RD + 0x54e8, addr% RD + 0x5798, addr% RD + 0x5a48,
  addr% RD + 0x5cf8, addr% RD + 0x5dbc, addr% RD + 0x5e84, addr% RD + 0x5f48, addr% RD + 0x6010, addr% RD + 0x60d8,
  addr% RD + 0x61a0, addr% RD + 0x6268, addr% RD + 0x6330, addr% RD + 0x63f8, addr% RD + 0x64c0, addr% RD + 0x6594,
  addr% RD + 0x6668, addr% RD + 0x673c, addr% RD + 0x6810, addr% RD + 0x68e4, addr% RD + 0x69b8, addr% RD + 0x6a9c,
  addr% RD + 0x6b7c, addr% RD + 0x6c60, addr% RD + 0x6d44, addr% RD + 0x6e28, addr% RD + 0x6f0c, addr% RD + 0x6ff0,
  addr% RD + 0x70d4, addr% RD + 0x71b8, addr% RD + 0x729c, addr% RD + 0x7380, addr% RD + 0x7464, addr% RD + 0x7548,
  addr% RD + 0x762c, addr% RD + 0x7710, addr% RD + 0x77f4]

/-- The plan's cut points in plan order (`vcPlan.cuts`). -/
def cutPcs : List Nat :=
  entry :: disp :: epi :: handlers ++ [addB, addD, push1B, push1D, mloadB, mloadR, mloadM, mloadD]

sym_run runE := run zesuImage cutPcs 200 entry S0
sym_run runDisp := run zesuImage cutPcs 200 disp SH
sym_run runEpi := run zesuImage cutPcs 200 epi SH
sym_run runAddH := run zesuImage cutPcs 200 addH SH
sym_run runAddB := run zesuImage cutPcs 200 addB SAddB
sym_run runAddD := run zesuImage cutPcs 200 addD SH
sym_run runPush1H := run zesuImage cutPcs 200 push1H SH
sym_run runPush1B := run zesuImage cutPcs 200 push1B SPushB
sym_run runPush1D := run zesuImage cutPcs 200 push1D SH
sym_run runMloadH := run zesuImage cutPcs 200 mloadH SH
sym_run runMloadB := run zesuImage cutPcs 200 mloadB SMloadB
sym_run runMloadR := run zesuImage cutPcs 200 mloadR SMloadR
sym_run runMloadM := run zesuImage cutPcs 200 mloadM SMloadM
sym_run runMloadD := run zesuImage cutPcs 200 mloadD SH

end ZesuExec.Fn.Interp
