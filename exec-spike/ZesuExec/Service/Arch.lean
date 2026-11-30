import ZesuExec.Service.Basic

/-!
# CSR `0xf12` (`marchid`), the exit `ecall`, and ZisK's start-up state

Pinned ZisK `fbbc69bc`; `ctx.rs` = `transpilers/riscv/src/riscv2zisk_context.rs`.

* `csrrs rd, csr, x0` with `rd ≠ x0` reads CSR `csr` from memory: `rd := mem64[CSR_ADDR + 8 csr]`
  (`ctx.rs:1879-1901`; `CSR_ADDR`, `core/src/mem.rs:165`). Only `marchid` (`ARCH_ID_CSR = 0xf12`,
  `mem.rs:171`) is defined here; `_start` reads it (`_start+0x18`).
* The ROM's start-up code (`add_entry_exit_jmp`, `ctx.rs:2864-2933`) stores `ARCH_ID_ZISK` at
  `CSR_ADDR + 8·0xf12` (`:2875-2885`), the trap vector, `x10 = INPUT_ADDR` (`:2899-2909`) and
  `x11 = OUTPUT_ADDR` (`:2911-2921`), then calls the program. `ZiskBoot` states the facts a
  program can observe.
* `ecall` jumps to the trap handler (`:1550-1570`); with `x17 = CAUSE_EXIT` the handler
  (`:3148-3156`) runs the output loop, which publishes the 32 little-endian `u64` at
  `OUTPUT_ADDR` (`:2936-3049`), and ends. `ziskExit` is that output; the machine has no step
  after it.
-/

namespace ZesuExec
open Machine

/-- `csrrs rd, 0xf12, x0` with `rd ≠ x0` (`csrr rd, marchid`). -/
def Svc.isMarchidRead (w : Nat) : Bool :=
  w < 2 ^ 32 && Svc.opc w == 0x73 && Svc.f3 w == 2 && Svc.rdF w != 0 && Svc.rs1F w == 0 &&
    Svc.csrF w == 0xf12

/-- Where ZisK keeps `marchid`. -/
def Zisk.marchidAddr : Nat := Zisk.csrAddr + 8 * 0xf12

/-- The CSR `0xf12` read at `m.pc`. -/
def csrF12 (img : Image) (m : Machine) : Option SvcEffect :=
  match Svc.fetch img m.pc.toNat with
  | some w0 =>
    if Svc.isMarchidRead w0 then
      match m.load (BitVec.ofNat 64 Zisk.marchidAddr) 8 with
      | some v => some { rd := Decode.reg w0 7, v := v, mem := m.mem, pc := m.pc + 4, cost := 1 }
      | none => none
    else none
  | none => none

/-- The 32-bit word at a 2-aligned `pc` inside `.text`, from the image's bytes (an instruction of
a function with compressed code may start at `pc ≡ 2 mod 4`; ZisK decodes it there,
`transpilers/common/src/elf_extraction.rs:19-21`). -/
def Svc.fetchAny (img : Image) (pc : Nat) : Option Nat :=
  if Layout.textLo ≤ pc ∧ pc < Layout.textHi ∧ pc % 2 = 0 then
    match img.half? pc, img.half? (pc + 2) with
    | some lo, some hi => some (lo + 65536 * hi)
    | _, _ => none
  else none

/-- The exit `ecall` at `m.pc` (any 2-aligned `pc`; `zisk_host.zkvm_abort`'s is at `≡ 2 mod 4`):
the public output, 256 bytes at `OUTPUT_ADDR`. -/
def ziskExit (img : Image) (m : Machine) : Option (List Byte) :=
  if Svc.fetchAny img m.pc.toNat = some 0x73 ∧ m.reg 17 = BitVec.ofNat 64 Zisk.causeExit then
    readBytes m.mem Zisk.outputAddr 256
  else none

/-- What ZisK's start-up code establishes before the program's first instruction. -/
def ZiskBoot (m : Machine) : Prop :=
  m.load (BitVec.ofNat 64 Zisk.marchidAddr) 8 = some (BitVec.ofNat 64 Zisk.archId) ∧
  m.reg 10 = BitVec.ofNat 64 Zisk.inputAddr ∧ m.reg 11 = BitVec.ofNat 64 Zisk.outputAddr

/-- ZisK's RAM `[RAM_ADDR, RAM_ADDR + RAM_SIZE)` (`mem.rs:113-115`) is the emulator's one write
section (`emulator/src/emu_context.rs:71`; `Mem::add_write_section`, `mem.rs:300`): every byte
present and zero (`mem.rs:326`) before the ELF's writable sections are written into it
(`rw_data_64`, `transpilers/common/src/elf2rom.rs:169-200`, written by `emulator/src/emu.rs:146`;
`.bss` as zeros, `transpilers/common/src/elf_extraction.rs:166-167`). `ZiskRam` states the
presence; the contents the loader writes depend on the ELF (`Fn/Entry/Spec.lean`, `ElfLoaded`). -/
def ZiskRam (m : Machine) : Prop :=
  ∀ a : Word, Layout.ramLo ≤ a.toNat → a.toNat < Layout.ramHi → (m.mem a).isSome

end ZesuExec
