import ZesuExec.Fn.Alloc.Inv

/-!
# The entry chain: `_start` → `_zisk_main` → `root.main` → the call of `root.guestMain` (plan S19)

    800f5b30 _start:      gp := 0xa0430000; sp := _init_stack_top = 0xa0400000; call _zisk_main
    800f5b98 _zisk_main:  32-byte frame (ra, s0, s1, s2); ZISK_BUMP_HEAP_POS := 0xa05340c8,
                          ZISK_BUMP_HEAP_TOP := 0xa0d340c8; .init_array loop (empty:
                          __init_array_start = __init_array_end = 0x80118678); call root.main
    80041ee0 root.main:   16-byte frame (ra, s0); s0 := sp + 16; call root.guestMain

Start state (`StartPre`): what ZisK establishes before the ELF's entry point.
* `ZiskBoot` (`Service/Arch.lean`): `marchid`, `a0 = INPUT_ADDR`, `a1 = OUTPUT_ADDR`.
* `ZiskRam` (`Service/Arch.lean`): every RAM byte present.
* `ElfLoaded`: the writable sections of the pinned ELF as ZisK loads them, on
  `[.bss start, __zesu_heap_top)`: `.bss` (`0xa0430000`, `0x904520` bytes, `NOBITS`) zero,
  `.zesu_heap_vars` (`0xa0d34520`, 16 bytes: `ZKVM_HEAP_POS = __zesu_heap_bottom = 0xa0d34530`,
  `ZKVM_HEAP_TOP = __zesu_heap_top = 0xbfff0000`) its file bytes, and the rest up to
  `__zesu_heap_top` zero (no section; ZisK's RAM starts zero, `ZiskRam`'s citation). `.data` is
  empty. Source: `llvm-readelf -lS` / `llvm-objdump -s -j .zesu_heap_vars` of
  `build/stock-zisk/zesu-zisk.elf` (sha256 `e44c18d5…`); ZisK's loader copies `SHF_WRITE`
  sections in RAM, `NOBITS` as zeros (`core/src/elf_extraction.rs:73-111`, `elf2rom.rs:38-41`).

End state (`GuestCall m0 m`): the machine at `root.guestMain`'s first instruction. `guestMain`
(`0x8003c8d8`, 5,506 instructions) is the chain's one assumed callee (plan S19, the single
exception to rule 11): no theorem here says what it does. The return path (`root.main`'s tail,
`zkvm_log`, `__cxa_finalize`, the empty `.fini_array` loop, `_start`'s `marchid` test and the
exit `ecall`) is outside S19.
-/

namespace ZesuExec.Fn.Entry
open ZesuExec ZesuExec.Machine ZesuExec.Fn.Alloc

/-- `_start`, the ELF entry point. -/
def entry : Nat := 0x800f5b30
/-- `root.guestMain`. -/
def guestMainEntry : Nat := 0x8003c8d8
/-- The return address of the call of `guestMain` in `root.main`. -/
def mainRet : Nat := 0x80041ef8
/-- The return address of the call of `root.main` in `_zisk_main`. -/
def zmainRet : Nat := 0x800f5bf8
/-- The return address of the call of `_zisk_main` in `_start`. -/
def startRet : Nat := 0x800f5b48
/-- `_init_stack_top`. -/
def stackTop : Nat := 0xa0400000
/-- `sp` at `guestMain`'s entry: below `_zisk_main`'s 32-byte and `root.main`'s 16-byte frames. -/
def callSp : Nat := 0xa03fffd0
/-- `gp` as `_start` sets it. -/
def gpVal : Nat := 0xa0430000
/-- `__init_array_start = __init_array_end`; `_zisk_main` leaves it in `s0` and `s1`. -/
def initArray : Nat := 0x80118678
/-- Start of `.bss`. -/
def bssLo : Nat := 0xa0430000
/-- `ZISK_BUMP_HEAP_POS`; `ZISK_BUMP_HEAP_TOP` is the next word. -/
def bumpAddr : Nat := 0xa05340b8
/-- What `_zisk_main` stores there: `sys_alloc_heap_bounds::HEAP` and 8 MiB above it. -/
def bumpLo : Nat := 0xa05340c8
def bumpHi : Nat := 0xa0d340c8

/-- The file bytes of `.zesu_heap_vars` at `0xa0d34520` (= `posAddr`). -/
def heapVars : List Byte := [0x30, 0x45, 0xd3, 0xa0, 0, 0, 0, 0, 0, 0, 0xff, 0xbf, 0, 0, 0, 0]

/-- The byte ZisK's loader leaves at `a ∈ [bssLo, heapTop)`. -/
def rwByte (a : Nat) : Byte :=
  if posAddr ≤ a ∧ a < posAddr + 16 then heapVars.getD (a - posAddr) 0 else 0

/-- The pinned ELF's writable sections, loaded. -/
def ElfLoaded (m : Machine) : Prop :=
  ∀ a : Word, bssLo ≤ a.toNat → a.toNat < heapTop → m.mem a = some (rwByte a.toNat)

/-- The state at the ELF's entry point. -/
def StartPre (m : Machine) : Prop := ZiskBoot m ∧ ZiskRam m ∧ ElfLoaded m

/-- Bytes the chain writes: the two stack frames and the two bump words. -/
def Written (a : Word) : Prop :=
  (callSp ≤ a.toNat ∧ a.toNat < stackTop) ∨ (bumpAddr ≤ a.toNat ∧ a.toNat < bumpAddr + 16)

/-- The machine at `root.guestMain`'s entry, reached from `m0` at `_start`. -/
structure GuestCall (m0 m : Machine) : Prop where
  pc : m.pc.toNat = guestMainEntry
  ra : m.reg 1 = BitVec.ofNat 64 mainRet
  sp : m.reg 2 = BitVec.ofNat 64 callSp
  gp : m.reg 3 = BitVec.ofNat 64 gpVal
  s0 : m.reg 8 = BitVec.ofNat 64 (callSp + 16)
  s1 : m.reg 9 = BitVec.ofNat 64 initArray
  /-- `s2`–`s11` are `_start`'s. -/
  saved : ∀ i : Fin 32, 18 ≤ i.val → i.val ≤ 27 → m.reg i = m0.reg i
  /-- `root.main`'s frame: saved `s0`, `ra`. -/
  mainFrame : rd m callSp = some (BitVec.ofNat 64 initArray) ∧
    rd m (callSp + 8) = some (BitVec.ofNat 64 zmainRet)
  /-- `_zisk_main`'s frame: saved `s2`, `s1`, `s0`, `ra`. -/
  zmainFrame : rd m (callSp + 16) = some (m0.reg 18) ∧ rd m (callSp + 24) = some (m0.reg 9) ∧
    rd m (callSp + 32) = some (m0.reg 8) ∧ rd m (callSp + 40) = some (BitVec.ofNat 64 startRet)
  bump : rd m bumpAddr = some (BitVec.ofNat 64 bumpLo) ∧
    rd m (bumpAddr + 8) = some (BitVec.ofNat 64 bumpHi)
  /-- Memory changed only in `Written`; so `marchid`, the input and the output area are ZisK's. -/
  same : SameOutside Written m0 m
  ram : ZiskRam m
  /-- The allocator's start-up state (S13's `Init`). -/
  alloc : Init m

end ZesuExec.Fn.Entry
