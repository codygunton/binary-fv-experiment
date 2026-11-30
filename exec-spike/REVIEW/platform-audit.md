# Platform audit (plan S30.5 step 1)

Evidence, in the plan's order: the ELF `zesu-zisk.elf` (sha256 `e44c18d5…`; readelf, nm,
objdump), the pinned ZisK `fbbc69bcd2ea9a78d1a438b4a897bc48ff0b00a3` (`/home/cody/zesislar/_build/
stock-zisk/sources/zisk`; lines below are at that commit; `mem.rs` = `core/src/mem.rs`, `ctx.rs` =
`transpilers/riscv/src/riscv2zisk_context.rs`), and `ziskemu` built from it unpatched. Lean side
read at `exec-spike` `fa03aeb8` (S30.5 prep); the rows that differed there were fixed in S30.5b
(branch `s305b`): their Lean column shows the old value → the new one, and their status says
"agree (fixed in S30.5b)". "Lean" = `ZesuExec/`; `Basic` = `Service/Basic.lean`, `Arch` =
`Service/Arch.lean`, `Platform` = `Platform.lean` (since S30.5b the one home of every platform
constant; `Layout.*` and `Zisk.*` are defined by its names). Values in hex. Status: **agree** or
**not modelled** (no Lean constant; the row says why nothing depends on it).
`tools/zmap/platform.py` checks the constant rows mechanically (`python3 -m zmap platform`, strict
inside `zmap check`).

## Memory map

| Fact | Lean constant (file:line) | Lean value | Pinned ZisK (line) | Pinned value | ELF shows | Status |
|---|---|---|---|---|---|---|
| RAM base | `Layout.ramLo` (Machine:22) | a0000000 | `RAM_ADDR` mem.rs:113 | a0000000 | RW `PT_LOAD`s at a0430000, a0d34520 lie in it | agree |
| RAM end | `Layout.ramHi` (Machine:23) | c0000000 | `RAM_ADDR + RAM_SIZE` mem.rs:113,115 | c0000000 | `__zesu_heap_top` = bfff0000 below it | agree |
| Stack size / stack top | none; `Fn/Entry/Spec.stackTop` (Entry/Spec:45) | a0400000 | `STACK_ADDR = RAM_ADDR`, `STACK_SIZE` mem.rs:117,119; top `RAM_ADDR + STACK_SIZE` | 400000; top a0400000 | `_init_stack_top` = a0400000 (abs symbol); `_start` 800f5b38-3c `sp := a0400000` | agree |
| `SYS_ADDR` | `Zisk.sysAddr` (Basic:26) = `Platform.sysAddr` | a0000000 → a0400000 | `SYS_ADDR = RAM_ADDR + STACK_SIZE` mem.rs:121 | a0400000 | = `_init_stack_top` | agree (fixed in S30.5b) |
| Register file | none: `Machine.regs` is a separate array (Machine:29) | — | `REG_FIRST = SYS_ADDR` zisk_registers.rs:50; emulator keeps registers apart, a store to them is plain memory in release (`debug_assert`, mem.rs:645,659) | a0400000..a0400100 | — | not modelled (no program in the target addresses it) |
| UART | none | — | `UART_ADDR = SYS_ADDR + 0x200` mem.rs:159; a 1-byte store is also printed (mem.rs:651) | a0400200 | — | not modelled (memory effect identical) |
| `memcpy` staging word | `Layout.extraParams` (Machine:27) = `Platform.extraParamsAddr` | a0000f00 → a0400f00 | `EXTRA_PARAMS_ADDR = SYS_ADDR + 0x0F00` mem.rs:161; stored by ctx.rs:1018-1021, read by `operations/dma_memcpy.rs:21-23` | a0400f00 | not in the ELF (the transpiler inserts the store) | agree (fixed in S30.5b) |
| CSR area | `Zisk.csrAddr` (Basic:32) = `Platform.csrAddr` | a0008000 → a0408000 | `CSR_ADDR = SYS_ADDR + 0x8000` mem.rs:165 | a0408000 | — | agree (fixed in S30.5b) |
| `marchid` slot | `Zisk.marchidAddr` (Arch:30) | a000f890 → a040f890 | `ARCH_ID_CSR_ADDR = CSR_ADDR + 0xF12·8` mem.rs:173 | a040f890 | — | agree (fixed in S30.5b) |
| `OUTPUT_ADDR` | `Zisk.outputAddr` (Basic:28) = `Platform.outputAddr` | a0010000 → a0410000 | `OUTPUT_ADDR = SYS_ADDR + SYS_SIZE` mem.rs:123,125 | a0410000 | `write_output` 800e188c-90 and 800e18c0-c4: `lui 0xa041; slli 4` = a0410000 | agree (fixed in S30.5b) |
| Output size | `ziskExit` reads 256 bytes (Arch:42) | 100 | output loop publishes 32 × 8 bytes from `OUTPUT_ADDR` ctx.rs:2953-3049; `OUTPUT_MAX_SIZE` mem.rs:127 = 20000 | 100 | `write_output` keeps its `u32` word index below 64 = 256 bytes (800e186c-70) | agree |
| General RAM start | none | — | after `OUTPUT_ADDR + OUTPUT_MAX_SIZE` (mem.rs:49 comment) | a0430000 | `.bss` / `_global_pointer` = a0430000; `Fn/Entry/Spec.gpVal`, `bssLo` (Entry/Spec:49,53) | agree |
| `INPUT_ADDR` | `Zisk.inputAddr` (Basic:26), `Layout.inputLo` (Machine:20) | 40000000 | `INPUT_ADDR` mem.rs:107; emulator: 8-byte header then data, emu_context.rs:66-68 | 40000000 | 800e1764 `lui a4,0x40000` | agree |
| Input end | `Layout.inputHi` (Machine:21) | 80000000 | `INPUT_ADDR + MAX_INPUT_SIZE` mem.rs:107,109 | 80000000 | — | agree |
| ROM base | `Layout.textLo` (Machine:16) | 80000000 | `ROM_ADDR` mem.rs:137 | 80000000 | `PT_LOAD` R E at 80000000 | agree |
| ROM size | none (text/rodata from the ELF: Machine:17-19) | — | `ROM_SIZE` mem.rs:139 | 8000000 | code + rodata end at 80118678 | agree (Lean's ranges are inside) |
| ROM entry (BIOS) | none | — | `ROM_ENTRY` mem.rs:129, `ROM_EXIT` :133; BIOS calls the ELF entry ctx.rs:2923-2933 | 1000, 1004 | entry 800f5b30 = `_start` | not modelled (the Lean chain starts at `_start` under `ZiskBoot`) |
| Float library ROM | none | — | `FLOAT_LIB_ROM_ADDR` mem.rs:145 | 87f00000 | ELF code ends 8010fd78 | not modelled (only with ZisK feature `float`, off in the emulator built; no overlap) |
| Float library RAM / sp | none; RAM up to `ramHi` writable | — | `FLOAT_LIB_RAM_ADDR` mem.rs:151, `FLOAT_LIB_SP` :155 | bfff0000, bffffff0 | `__zesu_heap_top` = bfff0000 (`Fn/Alloc/Inv.heapTop`, Inv:49) | not modelled (feature `float` off; the heap stops below it) |
| `memcpy` entry | `Layout.memcpyEntry` (Machine:24) | 800e06c0 | — (ELF fact) | — | symbol `memcpy` = 800e06c0: `csrs 0x813,a1; add x0,a0,a2; ret` | agree |

## Services and conventions

Every service: the Lean pattern accepts each site of the ELF (counted on the words: 0x813 17
register-count and 5,368 immediate-count sites, 0x816 271 register and 388 immediate, 0x805 5,
`csrr marchid` 4, all with `rd = x0` where Lean requires it). The Lean docstrings cited
`core/src/riscv2zisk_context.rs` lines of `eed62f4d9`; S30.5b re-cited them at the pin (`ctx.rs`,
the lines below).

| Service | Lean (file:line) | Pinned ZisK | Status |
|---|---|---|---|
| CSR 0x813 register count `csrs 0x813,s; add x0,d,n` | `csr813`, `dmaMemcpyMem` (Memcpy:49,32) | `SYSCALL_DMA_MEMCPY_ID` syscall.rs:24; ctx.rs:1730-1732, 2513-2537 → `create_precompiles_triple_param_op` :1003-1043 (store `n` at `EXTRA_PARAMS_ADDR`, then `dma_memcpy d,s`); `dma_memcpy.rs:15-23`; `Mem::memcpy` mem.rs:930-968 (`d = s` or `n = 0`: nothing; overlap copies a snapshot) | agree (staging address fixed in S30.5b; copy semantics agreed before) |
| CSR 0x813 immediate count `…; addi x0,d,k` | `csr813` (Memcpy:62-67) | ctx.rs:2556-2583 (`dma_xmemcpy`, count in `extended_arg`, no staging) | agree |
| `memcpy` function form | `ziskMemcpy` (Memcpy:100) | as the register form at 800e06c0, then `ret` | agree (staging address fixed in S30.5b) |
| CSR 0x816 register `csrs 0x816,d; addi x0,n,b` | `csr816` (Memset:43) | syscall.rs:27; ctx.rs:1734-1736, 2470-2495; byte assert :2485; `dma_memset.rs:8-17`; `Mem::memset` mem.rs:988-1000 | agree |
| CSR 0x816 immediate `csrsi 0x816,2; addi x0,d,k; addi _,_,b` | `csr816`, `Svc.isCsrsi816` (Memset:25) | `csrrsi` :2218-2220 → :2432-2459; byte assert :2449 | agree |
| CSR 0x805 SHA-256 `csrs 0x805,p` | `csr805` (Sha256f:92) | syscall.rs:10; ctx.rs:1806-1844 (continue at the next instruction); `opc_sha256` zisk_ops.rs:644-667; 8-alignment zisk_ops.rs:983; `sha256f` helpers.rs:9-14 | agree |
| `csrr rd, marchid` (0xf12) | `csrF12` (Arch:31) | `csrrs` `rs1 = 0` branch ctx.rs:1879-1901 (`rd := mem[CSR_ADDR + 8·csr]`); `ARCH_ID_CSR` mem.rs:171 | agree (slot address via `csrAddr`, fixed in S30.5b) |
| `marchid` value | `Zisk.archId` (Basic:30) | `ARCH_ID_ZISK` mem.rs:157 = FFFEEEE | agree; ELF compares with it at 800f5b4c-54, 800e1874-80 |
| Exit `ecall` with `a7 = 93` | `ziskExit`, `Zisk.causeExit` (Arch:44, Basic:37) | `CAUSE_EXIT` ctx.rs:73; `ecall` jumps to the trap handler ctx.rs:1550-1570; `beq r17, 93` :3148-3156; output loop :2936-3049 | agree (reads `outputAddr`, fixed in S30.5b); value 93: ELF 800f5b88 `li a7,93; ecall` |
| Start-up state `ZiskBoot` | `ZiskBoot` (Arch:50) | `add_entry_exit_jmp` ctx.rs:2875-2885 (marchid), :2899-2909 (`x10 = INPUT_ADDR`), :2911-2921 (`x11 = OUTPUT_ADDR`) | agree (`marchidAddr`, `outputAddr` fixed in S30.5b) |
| RAM present and zero `ZiskRam` | `ZiskRam` (Arch:58) | `add_write_section(RAM_ADDR, RAM_SIZE)` emu_context.rs:71; mem.rs:300 | agree |

## Sail configuration (`sail/01-profile-config.patch`)

`sail/00-sail-lean-asr.patch` (the one the dispatch named) is the Sail compiler's `asr` builtin
fix and holds no address or size; the configuration values are in `01-profile-config.patch`.

| Value | Sail | Pinned ZisK | Status |
|---|---|---|---|
| Input region base / size (read-only, not executable) | 40000000 / 40000000 | `INPUT_ADDR` / `MAX_INPUT_SIZE` mem.rs:107,109 | agree |
| Program ROM base / size (executable, not writable) | 80000000 / 8000000 | `ROM_ADDR` / `ROM_SIZE` mem.rs:137,139 | agree |
| RAM base / size (`MainMemory`, not executable) | a0000000 / 20000000 | `RAM_ADDR` / `RAM_SIZE` mem.rs:113,115 | agree |
| PMP `count`, `usable_count` | 0, 0 | ZisK has no PMP | agree |
| CLINT `base` (33554432 = 2000000), simple interrupt generator | `supported: false` | no such device | agree (unused) |

## Tools

| Tool constant | Value | Pinned | Status |
|---|---|---|---|
| `tools/snap.py` `EXTRA_PARAMS` | a0000f00 (repointed the runner) → `map/platform.json` `extraParamsAddr` a0400f00; `load_runner` fails unless the runner's `ZISK_SCRATCH` equals it | a0400f00; the runner's own `ZISK_SCRATCH` (`zesislar/tools/oblig/exec/run.py:74`) is a0400f00 | agree (fixed in S30.5b) |
| `tools/snap.py` `REGIONS` | rodata, 40000000-80000000, a0000000-c0000000 (input and RAM from `map/platform.json` since S30.5b) | as above | agree |
| `tools/svc_test.py` `OUTPUT_ADDR`, `EXTRA_ZISK`, `EXTRA_OLD`, `MARCHID_ADDR` | a0010000, a0000f00, a0400f00, a000f890 → a0410000, a0400f00, a0000f00 (the old cell, must stay untouched), a040f890 (from `map/platform.json`) | a0410000, a0400f00, —, a040f890 | agree (fixed in S30.5b) |
| Stored snapshot headers | 21 Unicorn sets `zisk_scratch` a0000f00; 5 emulator sets on `ziskemu-relaxed12` (ZisK `eed62f4d9` patched) → all re-taken in S30.5b: `zisk_scratch` a0400f00, emulator `ef6a04b2…` (the pin, unpatched) | a0400f00; the pin | agree (fixed in S30.5b; `zmap platform --strict` passes) |

## Emulator at the pin (step 4)

Clone `/home/cody/.cache/zesu-tmp/zisk-pin`, `git checkout fbbc69bc…`, no patch;
`CARGO_TARGET_DIR=/home/cody/.cache/zesu-tmp/zisk-pin-target cargo build --release -p ziskemu
--bin ziskemu` inside `systemd-run --user --scope --slice=zesuworkloads.slice -p MemoryMax=48G`.
First attempt: compiled every crate in 34 s, link failed `rust-lld: unable to find library
-liomp5` (peak 11.2 GB). Second, with `LIBRARY_PATH=/home/cody/.local/lib` (the environment the S14
build used, not a source patch): linked in 2 s (peak 0.37 GB). Binary sha256 `ef6a04b2…e2b5`,
recorded in `tools/zmap/emulators.json`. cargo 1.97.0, rustc 1.97.0 (the pin's toolchain file asks
for `stable`).

The unpatched emulator rejected `svc_test.py`'s programs, for two reasons in the harness, not in
the services: an empty `fn` or `rodata` `PT_LOAD` at 0x0 (`transpilers/common/src/
elf_extraction.rs`: "PT_LOAD segment 0x0-0x0 is outside ZisK addressable space ..."), and a
`#`-framed warning about execute-and-read segments that the pinned ZisK prints on stdout
(`elf_extraction.rs:118-122,278`), which broke the output parser (`ValueError` on the word
"requires"). The emulator is not patched. The harness fix below makes the test ELFs valid for
the pin and changes no expectation; it was held back in the prep sitting (`svc_test.py`'s git blob
is part of every emulator snapshot header) and committed in S30.5b together with the re-taken
emulator sets (patch file `/home/cody/.cache/zesu-tmp/s305/svc_test-pin-harness.patch`):

```diff
@@ def load_regions(c: Case):
         out += [f'  la t3, blob{k}', f'  li t4, {addr:#x}', f'  li t5, {len(bs)}', '  jal copy']
+    if len(data) == 1:
+        data.append('  .byte 0')          # no empty `rodata` segment (see `library`)
     return out, data
@@ def library(c: Case):
     elif c.fn:
         out += ['.section .fntext,"ax"'] + [f'  .word {w:#010x}' for w in fn_words()]
+    else:
+        # one `nop` so the `fn` segment is not empty: the pinned ZisK rejects an empty `PT_LOAD`
+        # at 0x0 (`elf_extraction.rs`, "outside ZisK addressable space"); never executed
+        out += ['.section .fntext,"ax"', '  .word 0x00000013']
     return out
@@ def emu_bytes(src: str, c: Case, work: Path, tag: str, ziskemu: str):
-    words = [int(x, 16) for x in r.stdout.split() if len(x) == 8]
+    # the pinned ZisK prints a `#`-framed warning for each execute-and-read segment on stdout
+    words = [int(x, 16) for ln in r.stdout.splitlines() if not ln.startswith('#')
+             for x in ln.split() if re.fullmatch(r'[0-9a-f]{8}', x)]
```

Run 1, `svc_test.py` with that patch and its expectations unchanged, `--ziskemu
…/zisk-pin-target/release/ziskemu`, 100 cases each, 413 s: every check FAILs, no case rejected by
the emulator. The program writes its dump to the model's `OUTPUT_ADDR` a0010000 while the pinned
ZisK publishes a0410000, so every emulator output is zero. Expected until steps 2, 3 and 5.

Run 2 (diagnostic, scratch copy `/home/cody/.cache/zesu-tmp/s305/svc_test_pinlayout.py`, not a
deliverable): the same with only the harness's `OUTPUT_ADDR = 0xa0410000` and `MARCHID_ADDR =
0xa0408000 + 8·0xf12` moved to the pin; the Lean side unchanged (model layout). 417 s.

Run 3 (S30.5b, the gate run): the committed `tools/svc_test.py` (the harness patch above; platform
addresses from `map/platform.json`; default emulator the pinned `ziskemu`, unpatched; the `rev8`
stubs of S14 removed, since the pin transpiles `rev8`, ctx.rs:537-538), the Lean side at the
pinned layout (`ZesuExec/Platform.lean`), seed 14, 100 cases each, 395 s; result `map/svc_test.json`.

| Check | Run 1 | Run 2 | Run 3 | Run 2 detail |
|---|---|---|---|---|
| 0x813-reg | FAIL | FAIL | PASS (staging@a0400f00 100/100, old cell a0000f00 untouched 100/100) | window 100/100, regs 100/100; staging@a0000f00 0/100 and old@a0400f00 0/100 (ZisK stages at a0400f00, Lean at a0000f00) |
| 0x813-imm | FAIL | PASS | PASS | |
| 0x816-reg | FAIL | PASS | PASS | |
| 0x816-imm | FAIL | PASS | PASS | |
| 0x805 | FAIL | PASS | PASS | |
| 0xf12 | FAIL | FAIL | PASS | lean-none 100: `ZiskBoot` puts `marchid` at the model's a000f890 |
| exit | FAIL | FAIL | PASS | lean-none 100: `ziskExit` reads the model's a0010000 |
| fn-memmove | FAIL | FAIL | PASS | as 0x813-reg: copy and registers agree, staging word differs |
| fn-memset | FAIL | PASS | PASS | the 12-byte immediate form runs unpatched at the pin (S14 needed `relaxed12` at `eed62f4d9`) |
| fn-sha256 | FAIL | PASS | PASS (no `rev8` stubs) | (with the `rev8` stubs of S14 still in place) |
| fn-sparseRoot | FAIL | PASS | PASS (no `rev8` stubs) | |
| fn-progressiveRootAt | FAIL | PASS | PASS (no `rev8` stubs) | |

So at the pin every registered service agrees with the Lean definition; no service differed in
behaviour, only in the four addresses fixed in S30.5b. Every service is tested on the unpatched
pinned emulator; no emulator patch was needed (contingency S30.5 not taken).
