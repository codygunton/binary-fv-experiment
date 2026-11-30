# Review pack: the `memcpy` service and its staging word `0xa0400f00`

CSR `0x813` service (`ZesuExec/Service/Memcpy.lean`) and its function-level form at `memcpy`
(`0x800e06c0`). Trusted definition, `review: unreviewed`. Rewritten for the pinned layout in
S30.5b (plan S30.4 gate; DECISIONS.md D1). Paths are relative to `exec-spike/`. `ZK/` =
`/home/cody/zesislar/_build/stock-zisk/sources/zisk` at `fbbc69bc`, the ZisK the ELF was built
with (`/home/cody/zesislar/build/stock-zisk/build-recipe.json`); `ctx.rs` =
`ZK/transpilers/riscv/src/riscv2zisk_context.rs`; `ELF` =
`/home/cody/zesislar/build/stock-zisk/zesu-zisk.elf`. Full audit of every platform fact:
`REVIEW/platform-audit.md`.

## Layout (settled by the evidence rule, not by this pack)

| constant | pinned ZisK | Lean (`ZesuExec/Platform.lean`) |
|---|---|---|
| `SYS_ADDR` | `RAM_ADDR + STACK_SIZE` = `0xa0400000` (`ZK/core/src/mem.rs:121`) | `sysAddr` (`:39`) |
| `EXTRA_PARAMS_ADDR` (staging) | `SYS_ADDR + 0x0F00` = **`0xa0400f00`** (`mem.rs:161`) | `extraParamsAddr` (`:43`) = `Layout.extraParams` (`Machine.lean:27`) |
| `CSR_ADDR` | `SYS_ADDR + 0x8000` = `0xa0408000` (`mem.rs:165`) | `csrAddr` (`:47`) |
| `OUTPUT_ADDR` | `SYS_ADDR + SYS_SIZE` = `0xa0410000` (`mem.rs:125`) | `outputAddr` (`:50`) |

`zmap platform` (`tools/zmap/platform.py`, strict inside `zmap check`) evaluates `mem.rs` at the
pin and fails if any `Platform.lean` value differs. Until S30.5b the model used `0xa0000f00`
(from `/home/cody/zisk` `eed62f4d9`, which is not the ELF's ZisK; STATEMENTS.md "S30.5").

What the ELF shows: it never names the staging word — `memcpy` is `csrs 0x813, a1; add zero, a0,
a2; ret` (`ELF` `0x800e06c0-0x800e06c8`); the transpiler inserts the store. The ELF does show the
same layout elsewhere: `_init_stack_top = 0xa0400000` (`sp` at `_start`, `0x800f5b38`) =
`SYS_ADDR`, and `write_output` builds `0xa0410000` (`0x800e188c`) = `OUTPUT_ADDR`. So the
staging word lies in the SYS area, 0xf00 bytes above the stack top: no guest stack frame, heap
block or `.bss` object can overlap it (stack `[0xa0000000, 0xa0400000)`, `.bss` from `0xa0430000`).

## 1. The statement in plain language

At `csrs 0x813, rs` followed by `add x0, rd, rc`, ZisK first writes the 8-byte count to the
staging word `0xa0400f00`, then copies `count` bytes from `rs` to `rd` (from a snapshot of the
source, so overlap is safe; nothing if `rd = rs` or `count = 0`) and continues 8 bytes later. If
the source range covers the staging word, the copy reads the *staged* count. With `addi x0, rd,
k` instead of the `add`, the count is the immediate and nothing is staged. Called as a function at
`memcpy`, the register form plus a return to `ra & ~1`. Defined only when the staging word and
both ranges are present RAM (source readable), not wrapping.

## 2. The Lean statement

`dmaMemcpyMem` (`Service/Memcpy.lean:34`), `dmaMemcpyDomain` (`:46`), the step `csr813` (`:51`,
immediate form without staging inside it), `ziskMemcpyDomain` (`:79`), `ziskMemcpyMem` (`:89`),
`ziskMemcpy` (`:102`), `ziskMemcpyMem_eq` (`:108`); `MemcpyPre`, `MemcpyPost`, `memcpy_spec`
(`ZesuExec/Logic.lean:78-83`). Every contract whose function reaches `memcpy` states the staging
word `[Layout.extraParams, +8)` apart from what it owns and lists it in its write set; the
restated statements and witnesses are in `STATEMENTS.md` § "S30.5".

## 3. Source lines it rests on

- Dispatch: `ctx.rs:1730-1732` (`csrrs` of `0x813` → `transpile_dma_memcpy_memcmp_pattern`,
  `:2513-2583`).
- Register form: `:2513-2537` → `create_precompiles_triple_param_op` (`:1003-1043`): `copyb` of the
  count register stored at `EXTRA_PARAMS_ADDR` (`:1018-1021`), then the `dma_memcpy` op.
- The op reads the count back: `ZK/core/src/operations/dma_memcpy.rs:15-23`; copies with
  `Mem::memcpy` (`ZK/core/src/mem.rs:930-968`: early return for `dst = src` or `count = 0`,
  overlap through a temporary).
- Immediate form: `:2556-2583` (`dma_xmemcpy`, count in `extended_arg`, no staging).
- `memcpy`'s three instructions: `ELF` `0x800e06c0`.

## 4. A concrete input a wrong version would get wrong

`a1 = 0xa0100000`, `a0 = 0xa0100010`, `a2 = 5`, then `csrs 0x813, a1; add zero, a0, a2`.
`MemcpyPost` says bytes `0xa0400f00..07` become `05 00 … 00`, `0xa0000f00..07` keep their value,
and `[0xa0100010, +5)` receive `[0xa0100000, +5)`. The pinned `ziskemu` agrees on 100 random cases
of this shape (`svc_test` `0x813-reg`, parts `staging@0xa0400f00` and `old@0xa0000f00`). The
model before S30.5b (`0xa0000f00`) fails exactly these two parts (audit, Run 2), so the test
distinguishes the two layouts.

## 5. Tests that exist and what they do not cover

- `tools/svc_test.py` on `ziskemu` built from `ZK/` unpatched (`ef6a04b2…`,
  `tools/zmap/emulators.json`), 100 cases each, all PASS (`map/svc_test.json`; audit Run 3):
  `0x813-reg` (window, staging word, old cell, registers), `0x813-imm`, `fn-memmove` (the real
  `memmove` at `0x800e06d0`, which reaches the service).
- `fn-memmove` emulator snapshots (`test/snapshots/emu/fn-memmove`, re-taken on the pinned
  emulator) are checked against `MemcpyPre`/`MemcpyPost` by `Fn/Memmove/Snap.lean`
  `post_snapshot` (`decide +kernel`).
- Unicorn snapshots of the functions that call `memcpy` (F1, TX, DTF, the `sort.block.block`
  copies) stage through the runner's hook at its `ZISK_SCRATCH = 0xa0400f00`; `tools/snap.py`
  refuses a runner whose value differs from `Layout.extraParams` (`map/platform.json`). Agreement
  there is by construction for the staging address; the emulator tests above are the independent
  check. `zesu-difftest` agrees on all of them (LOG.md § S30.5b).
- Not covered: a source range that covers the staging word (no target call site does it; the
  definition reads the staged count, as `:1018-1021` stores before the op); a count ≥ 2^63; a
  source in the input area `0x40000000..0x80000000` (allowed by the definition, not exercised).

## 6. Questions the reviewer must answer

1. Is reading the *staged* count when the source covers the staging word (`Memcpy.lean:36-42`)
   ZisK's order? The store precedes the op in `create_precompiles_triple_param_op`
   (`ctx.rs:1018-1021`, then the op instruction).
2. Is the domain (both ranges present and non-wrapping; destination `writable` = RAM only) narrow
   enough that no real call is excluded?
3. Is a write set that names the staging word (8 bytes in the SYS area) acceptable in every
   caller's contract, given that no guest data can live there?
4. The function-level `ziskMemcpy` replaces the three instructions at `memcpy` by one transition
   (cost 3); `ziskMemcpyMem_eq` relates it to the CSR form. Is that the intended granularity?
