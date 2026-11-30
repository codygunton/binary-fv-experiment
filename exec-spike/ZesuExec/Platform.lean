/-!
# Platform constants (programme plan S31 step 4, S30.5 step 2)

The one home of the ZisK platform constants the model and the proofs use. Every other file
writes `plat% name` (or `plat% name + 0x<off>`), which elaborates to the same numeral as the
literal (`ZesuExec/Vc/Addr.lean`); `tools/zmap/platform_addrs.json` lists the address literals,
and `zmap names check` allows them only here. `Layout.*` (`Machine.lean`) and `Zisk.*`
(`Service/Basic.lean`) are defined by these names.

Each value is the pinned ZisK's (`/home/cody/zesislar/_build/stock-zisk/sources/zisk`, commit
`fbbc69bc`; `mem.rs` = `core/src/mem.rs`, `ctx.rs` = `transpilers/riscv/src/riscv2zisk_context.rs`)
or the ELF's, cited in its doc comment; `zmap platform` (`tools/zmap/platform.py`, part of
`zmap check`) evaluates those sources and fails on any difference. Each `def` stays one line
`def NAME : Nat := <literal>`: the guard parses exactly this. Audit: `REVIEW/platform-audit.md`.
-/

namespace ZesuExec.Platform

/-- `ROM_ADDR`, the first program instruction (`mem.rs:137`). -/
def romAddr : Nat := 0x80000000

/-- `RAM_ADDR`, the first RAM address (`mem.rs:113`). -/
def ramAddr : Nat := 0xa0000000

/-- `RAM_ADDR + RAM_SIZE`, the end of RAM (`mem.rs:113`, `:115`). -/
def ramHi : Nat := 0xc0000000

/-- `INPUT_ADDR`, the first input address (`mem.rs:107`). -/
def inputAddr : Nat := 0x40000000

/-- `INPUT_ADDR + MAX_INPUT_SIZE`, the end of the input region (`mem.rs:107`, `:109`). -/
def inputHi : Nat := 0x80000000

/-- The stack top: the ELF's symbol `_init_stack_top`, which `_start` loads into `sp`; ZisK's
`RAM_ADDR + STACK_SIZE` (`STACK_ADDR = RAM_ADDR`, `mem.rs:117`, `:119`). -/
def initStackTop : Nat := 0xa0400000

/-- `SYS_ADDR = RAM_ADDR + STACK_SIZE`, the system area (`mem.rs:121`). -/
def sysAddr : Nat := 0xa0400000

/-- `EXTRA_PARAMS_ADDR = SYS_ADDR + 0x0F00`, the staging word of the `memcpy` service
(`mem.rs:161`). -/
def extraParamsAddr : Nat := 0xa0400f00

/-- `CSR_ADDR = SYS_ADDR + 0x8000`, the CSR block: CSR `c` lives at `CSR_ADDR + 8 c`
(`mem.rs:165`). -/
def csrAddr : Nat := 0xa0408000

/-- `OUTPUT_ADDR = SYS_ADDR + SYS_SIZE`, the output region (`mem.rs:123`, `:125`). -/
def outputAddr : Nat := 0xa0410000

/-- `ARCH_ID_ZISK`, the value of `marchid` (`mem.rs:157`). -/
def archIdZisk : Nat := 0xFFFEEEE

/-- `CAUSE_EXIT`, the `a7` value of the exit `ecall` (`ctx.rs:73`). -/
def causeExit : Nat := 93

end ZesuExec.Platform
