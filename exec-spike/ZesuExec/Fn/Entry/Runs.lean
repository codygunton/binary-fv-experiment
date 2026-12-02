import ZesuExec.Fn.Entry.Step
import ZesuExec.Fn.Entry.Image

/-!
# The 32 instructions of the entry chain over the function's image (plan S19, S38.5)

The instructions of `_start`, `_zisk_main` and `root.main` up to `root.guestMain`'s entry, fetched
from `image` (`Image.lean`: the three functions' code), and `run`: from registers `R` and memory
`M` at `_start`, the machine `callM R M` at the call, one `stp` per instruction (the
`.init_array` loop test `bgeu s1, s0` is decided: both are `__fini_array_end+0x0`).
-/

namespace ZesuExec.Fn.Entry
open ZesuExec ZesuExec.Machine ZesuExec.Sym ZesuExec.Fn.Alloc

theorem f_800f5b30 : fetchI image addr% _start = some (.auipc 3 0x2033a) := by decide +kernel
theorem f_800f5b34 : fetchI image addr% _start + 0x4 = some (.addi 3 3 0x4d0) := by decide +kernel
theorem f_800f5b38 : fetchI image addr% _start + 0x8 = some (.auipc 2 0x2030a) := by decide +kernel
theorem f_800f5b3c : fetchI image addr% _start + 0xc = some (.addi 2 2 0x4c8) := by decide +kernel
theorem f_800f5b40 : fetchI image addr% _start + 0x10 = some (.auipc 1 0) := by decide +kernel
theorem f_800f5b44 : fetchI image addr% _start + 0x14 = some (.jalr 1 1 0x058) := by decide +kernel
theorem f_800f5b98 : fetchI image addr% _zisk_main = some (.addi 2 2 0xfe0) := by decide +kernel
theorem f_800f5b9c : fetchI image addr% _zisk_main + 0x4 = some (.sd 2 1 0x018) := by decide +kernel
theorem f_800f5ba0 : fetchI image addr% _zisk_main + 0x8 = some (.sd 2 8 0x010) := by decide +kernel
theorem f_800f5ba4 : fetchI image addr% _zisk_main + 0xc = some (.sd 2 9 0x008) := by decide +kernel
theorem f_800f5ba8 : fetchI image addr% _zisk_main + 0x10 = some (.sd 2 18 0) := by decide +kernel
theorem f_800f5bac : fetchI image addr% _zisk_main + 0x14 = some (.auipc 10 0x2043e) := by decide +kernel
theorem f_800f5bb0 : fetchI image addr% _zisk_main + 0x18 = some (.auipc 11 0x2043e) := by decide +kernel
theorem f_800f5bb4 : fetchI image addr% _zisk_main + 0x1c = some (.lui 12 0x00800) := by decide +kernel
theorem f_800f5bb8 : fetchI image addr% _zisk_main + 0x20 = some (.auipc 13 0x2043e) := by decide +kernel
theorem f_800f5bbc : fetchI image addr% _zisk_main + 0x24 = some (.addi 11 11 0x518) := by decide +kernel
theorem f_800f5bc0 : fetchI image addr% _zisk_main + 0x28 = some (.sd 10 11 0x50c) := by decide +kernel
theorem f_800f5bc4 : fetchI image addr% _zisk_main + 0x2c = some (.auipc 10 0x23) := by decide +kernel
theorem f_800f5bc8 : fetchI image addr% _zisk_main + 0x30 = some (.add 11 11 12) := by decide +kernel
theorem f_800f5bcc : fetchI image addr% _zisk_main + 0x34 = some (.auipc 12 0x23) := by decide +kernel
theorem f_800f5bd0 : fetchI image addr% _zisk_main + 0x38 = some (.addi 8 10 0xab4) := by decide +kernel
theorem f_800f5bd4 : fetchI image addr% _zisk_main + 0x3c = some (.addi 9 12 0xaac) := by decide +kernel
theorem f_800f5bd8 : fetchI image addr% _zisk_main + 0x40 = some (.sd 13 11 0x508) := by decide +kernel
theorem f_800f5bdc : fetchI image addr% _zisk_main + 0x44 = some (.bgeu 9 8 0x014) := by decide +kernel
theorem f_800f5bf0 : fetchI image addr% _zisk_main + 0x58 = some (.auipc 1 0xfff4c) := by decide +kernel
theorem f_800f5bf4 : fetchI image addr% _zisk_main + 0x5c = some (.jalr 1 1 0x2f0) := by decide +kernel
theorem f_80041ee0 : fetchI image addr% main = some (.addi 2 2 0xff0) := by decide +kernel
theorem f_80041ee4 : fetchI image addr% main + 0x4 = some (.sd 2 1 0x008) := by decide +kernel
theorem f_80041ee8 : fetchI image addr% main + 0x8 = some (.sd 2 8 0) := by decide +kernel
theorem f_80041eec : fetchI image addr% main + 0xc = some (.addi 8 2 0x010) := by decide +kernel
theorem f_80041ef0 : fetchI image addr% main + 0x10 = some (.auipc 1 0xffffb) := by decide +kernel
theorem f_80041ef4 : fetchI image addr% main + 0x14 = some (.jalr 1 1 0x9e8) := by decide +kernel

/-- The machine at the call of `guestMain`, from registers `R` and memory `M` at `_start`. -/
def callM (R : Fin 32 → Word) (M : Word → Option Byte) : Machine where
  regs := upd (upd (upd (upd (upd (upd (upd (upd (upd R 1 2147753720#64) 2 2688548816#64)
    3 2688745472#64) 8 2688548832#64) 9 2148632184#64) 10 2148633540#64) 11 2698199240#64)
    12 2148633548#64) 13 2689809336#64
  pc := 2147731672#64
  mem := writeBytes (writeBytes (writeBytes (writeBytes (writeBytes (writeBytes (writeBytes
    (writeBytes M 2688548856 (2148490056#64) 8) 2688548848 (R 8) 8) 2688548840 (R 9) 8)
    2688548832 (R 18) 8) 2689810616 (2689810632#64) 8) 2689810624 (2698199240#64) 8)
    2688548824 (2148490232#64) 8) 2688548816 (2148632184#64) 8

theorem run (R : Fin 32 → Word) (M : Word → Option Byte) (hP : Pres M) :
    Reaches image 32 (fun m => m = callM R M) ⟨R, (BitVec.ofNat 64 (addr% _start)), M⟩ := by
  stp f_800f5b30
  stp f_800f5b34
  stp f_800f5b38
  stp f_800f5b3c
  stp f_800f5b40
  stp f_800f5b44
  stp f_800f5b98
  stp f_800f5b9c
  stp f_800f5ba0
  stp f_800f5ba4
  stp f_800f5ba8
  stp f_800f5bac
  stp f_800f5bb0
  stp f_800f5bb4
  stp f_800f5bb8
  stp f_800f5bbc
  stp f_800f5bc0
  stp f_800f5bc4
  stp f_800f5bc8
  stp f_800f5bcc
  stp f_800f5bd0
  stp f_800f5bd4
  stp f_800f5bd8
  stp f_800f5bdc
  stp f_800f5bf0
  stp f_800f5bf4
  stp f_80041ee0
  stp f_80041ee4
  stp f_80041ee8
  stp f_80041eec
  stp f_80041ef0
  stp f_80041ef4
  exact Reaches.done rfl

end ZesuExec.Fn.Entry
