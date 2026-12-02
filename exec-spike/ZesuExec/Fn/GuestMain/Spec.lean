import ZesuExec.Fn.GuestMain.Model
import ZesuExec.Fn.Entry.Spec
import ZesuExec.Fn.Common
import ZesuExec.Fn.GuestMain.Addrs

/-!
# `root.guestMain` (`root.guestMain+0x0`): contract, draft (plan S35 step 2)

Drafted from `zkvm/root.zig` (`guestMain`), `stateless/stateless/run.zig` (`runStateless`), the
pinned ZisK's `ziskos/entrypoint/src/zisklib/lib/zkvm_io.rs` (`read_input`, `write_output`) and
`lib.rs` (`set_output`), and the code of `read_input+0x0` and `write_output+0x0`
(`llvm-objdump -d` of `build/stock-zisk/zesu-zisk.elf`, sha256 `e44c18d5…`). Unreviewed
(`map/reviews.json`, `STATEMENTS.md` S35). The input/output relation is `GuestMain.expected`
(`Model.lean`).

Input (model M14, ZisK's input layout). The emulator puts the free-input word at `INPUT_ADDR`
and the input file at `INPUT_ADDR + 8` (`emulator/src/emu_context.rs:66-68`); the file is
length-prefixed records, and the standard input is the first: its length (u64 LE) at
`INPUT_ADDR + 8`, its bytes from `INPUT_ADDR + 16` (`zkvm_io.rs:53-83`, `INPUT_INITIAL_OFFSET = 8`,
`lib.rs:196`; `read_input+0x54`: `ld a3, 8(a4)` with `a4 = INPUT_ADDR`, `+0x70`: `addi a4, a4, 0x10`).
`read_input` caches the pointer and length in `zkvm_standard_input`'s statics, guarded by
`INPUT_READY` (`read_input+0x18`: `lbu a3, 1(a2)`).

Output (model M14, ZisK's output service). `write_output` sends 32-bit little-endian words with
`set_output(slot, w)`, which stores at `OUTPUT_ADDR + 4 slot` when `marchid = ARCH_ID_ZISK`
(`lib.rs:328-350`); the slot counter `OUTPUT_WORD_SLOT` and the pending bytes
`OUTPUT_PENDING_LEN` start at 0 (`.bss`); a last partial word is padded with zero bytes
(`zkvm_io.rs:85-141`). `guestMain` calls it once with the 43 bytes of the result, so the output
region holds those 43 bytes and one zero byte, and nothing else of it changes. The exit `ecall`
publishes the bytes at `OUTPUT_ADDR` (`Service/Arch.lean`, `ziskExit`).

`Pre inp`: rodata loaded; RAM present; `marchid`; the input `inp` at its place; `gp`; `sp`
16-aligned in the stack `[RAM_ADDR, _init_stack_top]`; return address aligned; the writable
sections as ZisK loads them outside the two words `_zisk_main` writes (`ZISK_BUMP_HEAP_POS`,
`_TOP`), which hold the bump allocator's bounds; the allocator's start-up state (`Alloc.Init`,
S13); the I/O statics zero.

`Post P inp`: either `guestMain` returns (`Returns`), with `a0`'s low 16 bits zero (Zig's
`!void`: the error code, `root.main+0x18`: `slli a0, a0, 0x30; beqz`), and the output region
holds `expected P inp`; or, only when the run does not fit (`¬ P.fits inp`, model M15), it
returns an error code or stops at an exit `ecall` with `a0 = 1` (`zkvm_abort`, which `root.panic`
calls: `li a7, 93; li a0, 1; ecall`).
-/

namespace ZesuExec.Fn.GuestMain
open ZesuExec ZesuExec.Machine ZesuExec.Fn ZesuExec.Fn.Alloc ZesuExec.Fn.Entry

/-! ## Model M14: ZisK's input and output -/

/-- The standard input's length word (`INPUT_ADDR + INPUT_INITIAL_OFFSET`). -/
def inputLenAddr : Nat := plat% inputAddr + 0x8
/-- The standard input's first byte. -/
def inputDataAddr : Nat := plat% inputAddr + 0x10

/-- The standard input is `inp`: its length word and its bytes, inside the input region. -/
def InputAt (inp : List Byte) (m : Machine) : Prop :=
  inputDataAddr + inp.length ≤ Layout.inputHi ∧
  rd m inputLenAddr = some (BitVec.ofNat 64 inp.length) ∧
  BytesAt m (BitVec.ofNat 64 inputDataAddr) inp

/-- `zkvm_standard_input::INPUT_READY` (one byte). -/
def inputReady : Nat :=
  sym% «_RNvNvNtNtNtCs1r1jF4enR2T_6ziskos7zisklib3lib7zkvm_io19zkvm_standard_input11INPUT_READY.0»
/-- `zkvm_io::OUTPUT_WORD_SLOT` (u64). -/
def outSlot : Nat :=
  sym% «_RNvNtNtNtCs1r1jF4enR2T_6ziskos7zisklib3lib7zkvm_io16OUTPUT_WORD_SLOT.0»
/-- `zkvm_io::OUTPUT_PENDING_LEN` (u64). -/
def outPendingLen : Nat :=
  sym% «_RNvNtNtNtCs1r1jF4enR2T_6ziskos7zisklib3lib7zkvm_io18OUTPUT_PENDING_LEN.0»

/-- The I/O statics as loaded: input not read yet, no output word sent, none pending. -/
def IoFresh (m : Machine) : Prop :=
  m.mem (BitVec.ofNat 64 inputReady) = some 0 ∧
  (∀ t < 8, m.mem (BitVec.ofNat 64 (outSlot + t)) = some 0) ∧
  ∀ t < 8, m.mem (BitVec.ofNat 64 (outPendingLen + t)) = some 0

/-- The output region after `write_output(out)` from a fresh state (`base` the machine before):
`out` and one zero byte (the padded last word), the rest of the 256 published bytes unchanged. -/
def Published (out : List Byte) (base m' : Machine) : Prop :=
  BytesAt m' (BitVec.ofNat 64 Zisk.outputAddr) (out ++ [0]) ∧
  ∀ a : Word, Zisk.outputAddr + out.length + 1 ≤ a.toNat → a.toNat < Zisk.outputAddr + 256 →
    m'.mem a = base.mem a

/-- `guestMain`'s `!void` result is success: the error code (low 16 bits of `a0`) is 0. -/
def OkCode (m' : Machine) : Prop := (m'.reg 10).toNat % 2 ^ 16 = 0

/-- Stopped at an exit `ecall` with `a0 = 1` (`zkvm_abort`). -/
def Aborted (m' : Machine) : Prop := (ziskExit zesuImage m').isSome ∧ m'.reg 10 = 1

/-! ## The contract -/

/-- Inside the two bump words `_zisk_main` writes. -/
def InBump (a : Word) : Prop := bumpAddr ≤ a.toNat ∧ a.toNat < bumpAddr + 16

structure Pre (inp : List Byte) (m : Machine) : Prop where
  rodata : RodataLoaded zesuImage m
  ram : ZiskRam m
  marchid : m.load (BitVec.ofNat 64 Zisk.marchidAddr) 8 = some (BitVec.ofNat 64 Zisk.archId)
  input : InputAt inp m
  gp : m.reg 3 = BitVec.ofNat 64 gpVal
  /-- `sp` 16-aligned in the stack `[RAM_ADDR, _init_stack_top]`. -/
  sp : (m.reg 2).toNat % 16 = 0 ∧ Layout.ramLo ≤ (m.reg 2).toNat ∧ (m.reg 2).toNat ≤ stackTop
  ra : RetAligned m
  /-- The writable sections as loaded, outside the bump words. -/
  loaded : ∀ a : Word, bssLo ≤ a.toNat → a.toNat < heapTop → ¬ InBump a →
    m.mem a = some (rwByte a.toNat)
  /-- ZisK's bump allocator: `HEAP` and 8 MiB above it (`_zisk_main`). -/
  bump : rd m bumpAddr = some (BitVec.ofNat 64 bumpLo) ∧
    rd m (bumpAddr + 8) = some (BitVec.ofNat 64 bumpHi)
  /-- Zesu's allocator (`alt_fl_alloc.zig`) at start-up (S13). -/
  alloc : Init m
  io : IoFresh m

def Post (P : Params) (inp : List Byte) (m m' : Machine) : Prop :=
  (Returns m m' ∧ OkCode m' ∧ Published (expected P inp) m m') ∨
  (¬ P.fits inp ∧ ((Returns m m' ∧ ¬ OkCode m') ∨ Aborted m'))

/-- The contract of `guestMain` for input `inp`, within `B` instructions. -/
def Contract (P : Params) (inp : List Byte) (B : Nat) : Prop :=
  Spec zesuImage guestMainEntry B (Pre inp) (Post P inp)

end ZesuExec.Fn.GuestMain
