/-!
# Platform constants (programme plan S31 step 4, S30.5 step 2)

The one home of the ZisK platform addresses the model and the proofs use. Every other file
writes `plat% name` (or `plat% name + 0x<off>`), which elaborates to the same numeral as the
literal (`ZesuExec/Vc/Addr.lean`); `tools/zmap/platform_addrs.json` lists these literals, and
`zmap names check` allows them only here.

S31 created this file with the values the model used at that point. Each doc comment names the
pinned ZisK source (`/home/cody/zesislar/_build/stock-zisk/sources/zisk`, commit `fbbc69bc`,
`core/src/mem.rs`); where the value there differs, the comment says so. S30.5 audits each
constant against the pin and the ELF and corrects it.
-/

namespace ZesuExec.Platform

/-- `ROM_ADDR`, the first program instruction (`mem.rs:137`, `0x80000000`; agrees). -/
def romAddr : Nat := 0x80000000

/-- `RAM_ADDR`, the first RAM address (`mem.rs:113`, `0xa0000000`; agrees). -/
def ramAddr : Nat := 0xa0000000

/-- `EXTRA_PARAMS_ADDR`, the staging word of the `memcpy` service. The pin has
`SYS_ADDR + 0xF00` with `SYS_ADDR = RAM_ADDR + STACK_SIZE` (`mem.rs:161`, `:121`, `:119`), so
`RAM_ADDR + 0x400f00`: differs (S30.5). -/
def extraParamsAddr : Nat := 0xa0000f00

/-- `CSR_ADDR`, the CSR block. The pin has `SYS_ADDR + 0x8000` (`mem.rs:165`),
`RAM_ADDR + 0x408000`: differs (S30.5). -/
def csrAddr : Nat := 0xa0008000

/-- `OUTPUT_ADDR`, the output region. The pin has `SYS_ADDR + SYS_SIZE` (`mem.rs:125`),
`RAM_ADDR + 0x410000`: differs (S30.5). -/
def outputAddr : Nat := 0xa0010000

end ZesuExec.Platform
