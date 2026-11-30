# Review pack: the `memcpy` service and its staging address `0xa0000f00`

CSR `0x813` service (`ZesuExec/Service/Memcpy.lean`, 109 lines) and its function-level form at
`memcpy` (`f_800e06c0`, `map/reviews.json:202-204` `services`; CSR record `:220-226`). Trusted
definition, `review: unreviewed`. Paths are relative to `exec-spike/`. Two ZisK trees:
`ZK/` = `/home/cody/zesislar/_build/stock-zisk/sources/zisk`, commit `fbbc69bc` — **the ZisK the
ELF was built with** (`/home/cody/zesislar/build/stock-zisk/build-recipe.json:10-12`); `ZE/` =
`/home/cody/zisk`, commit `eed62f4d9` (2026-05-30), which the definition and `ziskemu` were taken
from (`ZesuExec/Service/Memcpy.lean:4-18`, `tools/svc_test.py:20`, `:42`). `eed62f4d9` is not an
ancestor of `fbbc69bc` (2026-08-26; `git merge-base` is `790f9e28a`). `ELF` =
`/home/cody/zesislar/build/stock-zisk/zesu-zisk.elf` (`llvm-objdump -d`, `llvm-nm`).

## Lead question (the reviewer decides; nothing was changed)

**Which ZisK memory layout is the trusted one?** The two trees differ:

| constant | `ZK/` fbbc69bc (ELF's pin) | `ZE/` eed62f4d9 (used) | Lean |
|---|---|---|---|
| `STACK_SIZE` / `SYS_ADDR` | `0x400000` / `RAM_ADDR + STACK_SIZE` = `0xa0400000` (`ZK/core/src/mem.rs:119`, `:121`) | `SYS_ADDR = RAM_ADDR` = `0xa0000000` (`ZE/core/src/mem.rs:113`) | `Zisk.sysAddr := 0xa0000000` (`ZesuExec/Service/Basic.lean:22`) |
| `EXTRA_PARAMS_ADDR` (staging) | `SYS_ADDR + 0xF00` = **`0xa0400f00`** (`ZK/core/src/mem.rs:161`) | **`0xa0000f00`** (`ZE/core/src/mem.rs:147`) | `Layout.extraParams := 0xa0000f00` (`ZesuExec/Machine.lean:25`) |
| `OUTPUT_ADDR` | `SYS_ADDR + 0x10000` = `0xa0410000` (`ZK/core/src/mem.rs:125`) | `0xa0010000` (`ZE/core/src/mem.rs:117`) | `Zisk.outputAddr := 0xa0010000` (`Basic.lean:24`) |
| `CSR_ADDR` | `SYS_ADDR + 0x8000` = `0xa0408000` (`ZK/core/src/mem.rs:165`) | `0xa0008000` | `Zisk.csrAddr := 0xa0008000` (`Basic.lean:28`) |

The pinned transpiler stages the count at `EXTRA_PARAMS_ADDR`:
`ZK/transpilers/riscv/src/riscv2zisk_context.rs:1730-1732` (`csrrs` of `0x813` →
`transpile_dma_memcpy_memcmp_pattern`), `:2527-2535` (`csrrs` + `add x0, dst, count` →
`create_precompiles_triple_param_op`), `:1021` (`zib.store("mem", EXTRA_PARAMS_ADDR …)`); the op
reads it back (`ZK/core/src/operations/dma_memcpy.rs:21-23`).

**What the ELF itself shows.**
- It never materialises a staging address: `memcpy` is `csrs 0x813, a1; add zero, a0, a2; ret`
  (`ELF` `0x800e06c0-0x800e06c8`); the address is chosen by the transpiler. No loadable segment
  contains the 4-byte value `0xa0400f00` or `0xa0000f00` (byte search; the only file hits of any
  layout value are in `.symtab`/`.strtab`, offsets ≥ `0x11a5a0`, `llvm-readelf -S`).
- Stack top: `_start` sets `sp` by `auipc sp, 0x2030a; addi sp, sp, 0x4c8` at `0x800f5b38` →
  `0xa0400000`, the symbol `_init_stack_top` (`llvm-nm`: `a0400000 A _init_stack_top`); `gp` =
  `0xa0430000` (`0x800f5b30`). So the stack is `[0xa0000000, 0xa0400000)`, i.e. `fbbc69bc`'s
  `STACK_ADDR..SYS_ADDR` (`ZK/core/src/mem.rs:117-121`). Lean: `stackTop := 0xa0400000`
  (`ZesuExec/Fn/Entry/Spec.lean:45`).
- Output: `write_output` (`0x800e17b8`) builds `0xa0410000` (`lui a2, 0xa041; slli a2, a2, 4` at
  `0x800e188c`, `0x800e18c0`, `0x800e19a4`) and stores there (`0x800e1898`, `0x800e19b0`) —
  `fbbc69bc`'s `OUTPUT_ADDR`, not `0xa0010000`. No `lui` builds `0xa0010000` or `0xa0400f00`.

Under `fbbc69bc`, `0xa0000f00` is the bottom of the guest's stack and `0xa0400f00` is the SYS
area. The correction (`STATEMENTS.md:804-827`, `OPEN/services/extra_params.md:8-11`) moved the
constant *from* the value zesislar used (`0xa0400f00`; also the Unicorn runner's
`/home/cody/zesislar/tools/oblig/exec/run.py:74`) *to* `eed62f4d9`'s.

Lean definitions that depend on this layout:
- `Layout.ramLo/ramHi` `0xa0000000/0xc0000000` (`ZesuExec/Machine.lean:22-23`; same in both
  trees), `writable` (`Machine.lean:51`), `Layout.extraParams` (`Machine.lean:25`).
- `Zisk.sysAddr`, `outputAddr`, `inputAddr`, `csrAddr` (`ZesuExec/Service/Basic.lean:22-28`);
  `Zisk.marchidAddr := csrAddr + 8·0xf12` (`ZesuExec/Service/Arch.lean:28`).
- `ziskExit` reads 256 bytes at `outputAddr` (`Arch.lean:41-44`); `ZiskBoot` fixes the `marchid`
  word and `a1 = outputAddr` (`Arch.lean:48-50`); `ZiskRam` (`Arch.lean:58-59`).
- `dmaMemcpyMem`, `dmaMemcpyDomain`, `csr813` (`Memcpy.lean:32-70`), `ziskMemcpyDomain`,
  `ziskMemcpyMem`, `ziskMemcpy` (`Memcpy.lean:77-103`), `MemcpyPre/MemcpyPost`
  (`ZesuExec/Logic.lean:78-81`), `memcpy_spec` (`Logic.lean:83`).
- Entry chain: `stackTop`, `callSp`, `gpVal`, `bssLo`, bump words (`ZesuExec/Fn/Entry/Spec.lean:45-61`),
  `StartPre` (`:72`); the witness sets `a1 := outputAddr` (`ZesuExec/Fn/Entry/Sail.lean:37`).
- Every contract with a staging-word clause: e.g. `SortBlock.scratch`/`ScratchOk`
  (`ZesuExec/Fn/SortBlock/Spec.lean:66-72`), F1 (`ZesuExec/Fn/F1/Lemmas.lean:37-44`), DTF
  (`ZesuExec/Fn/DTF/Spec.lean:336`, `:340-341`, `:352`), and the list in `STATEMENTS.md:809-811`.
- Snapshots: `tools/snap.py:117` `EXTRA_PARAMS = 0xa0000f00`, `:126` repoints the runner.

## 1. The statement in plain language

At `csrs 0x813, rs` followed by `add x0, rd, rc`, ZisK first writes the 8-byte count to a fixed
staging word, then copies `count` bytes from `rs` to `rd` (from a snapshot of the source, so
overlap is safe; nothing if `rd = rs` or `count = 0`) and continues 8 bytes later. If the source
range covers the staging word, the copy reads the *staged* count. Called as a function at
`memcpy` (`0x800e06c0`), the same plus a return to `ra & ~1`. Defined only when the staging word
and both ranges are present RAM (source readable), not wrapping.

## 2. The Lean statement

`dmaMemcpyMem` (`Memcpy.lean:32-40`), `dmaMemcpyDomain` (`:44-46`), the step `csr813` (`:49-70`;
immediate form without staging `:62-67`), `ziskMemcpyDomain` (`:77-84`), `ziskMemcpyMem`
(`:87-98`), `ziskMemcpy` (`:100-103`), `ziskMemcpyMem_eq` (`:106-107`), `MemcpyPre`, `MemcpyPost`,
`memcpy_spec` (`ZesuExec/Logic.lean:78-83`), with `Layout.extraParams` (`Machine.lean:25`).

## 3. Source lines it rests on

`ZE/core/src/mem.rs:888-926` (`Mem::memcpy`: early return `:890`, overlap via temporary
`:899-911`); `ZE/core/src/operations/dma_memcpy.rs:15-23`; pinned equivalents
`ZK/core/src/operations/dma_memcpy.rs:21-23` and the transpiler lines above. `memcpy`'s three
instructions: `OPEN/services/extra_params.md:13-17`.

## 4. A concrete input the statement gets wrong

`a1 = 0xa0100000`, `a0 = 0xa0100010`, `a2 = 5`, then `csrs 0x813, a1; add zero, a0, a2`
(`OPEN/services/extra_params.md:26-28`). `MemcpyPost` says bytes `0xa0000f00..07` become
`05 00 … 00` and `0xa0400f00..07` are unchanged. `ziskemu` of `eed62f4d9` agrees
(`extra_params.md:27-29`). The ELF's ZisK `fbbc69bc` writes `0xa0400f00..07` and leaves
`0xa0000f00` alone [INFERENCE from `ZK/core/src/mem.rs:161` and
`ZK/…/riscv2zisk_context.rs:1021`; no `fbbc69bc` emulator was run]. A function whose stack reaches
`0xa0000f00` is told its frame is clobbered (conservative); a value kept at `0xa0400f00` is
claimed preserved (unsound under `fbbc69bc`, harmless only if no code uses the SYS area).

## 5. Tests that exist and what they do not cover

- `svc_test` `0x813-reg`, `0x813-imm`, `fn-memmove`: 100/100 each (`map/reviews.json:225`), on
  `ziskemu` built from `eed62f4d9` (`tools/svc_test.py:39-42`; `LOG.md:1489-1493`). Not run on a
  `fbbc69bc` emulator, so they cannot detect the layout split.
- Unicorn snapshots use the address set by `tools/snap.py:117` (Lean's value), so agreement on it
  is by construction (`OPEN/services/extra_params.md:31-33`).
- Not covered: `0xa0010000` vs `0xa0410000` for the output (`ziskExit`), `marchid` at
  `csrAddr + 8·0xf12`; a source range covering the staging word; a count ≥ 2^63.

## 6. Questions the reviewer must answer

1. **Is `fbbc69bc` (the build recipe's ZisK) the layout to trust?** If so, `Layout.extraParams`,
   `Zisk.sysAddr`, `outputAddr`, `csrAddr` (and `marchidAddr`) follow `0xa0400000`-based values,
   the correction of `STATEMENTS.md:804-827` is reverted, and `svc_test` needs a `fbbc69bc`
   `ziskemu`. If `eed62f4d9` is intended, why does the ELF's `write_output` target `0xa0410000`?
2. Should Lean name these from one place (a `Zisk` layout record per ZisK pin) rather than four
   literals in two files (`Machine.lean:25`, `Basic.lean:22-28`)?
3. Is reading the *staged* count when the source covers the staging word (`Memcpy.lean:34-40`)
   ZisK's order in both trees (store at `:1021` before the op)?
4. Is the domain (both ranges present, non-wrapping; `writable` = RAM only) narrow enough that no
   real call is excluded (e.g. a source in the input area `0x40000000`)?
