# Decisions without the user (revision 4, rule 23)

One entry per decision. The user may reverse any of them later.

## D1. ZisK platform layout follows the pin (2026-11-30, S30.2/S30.4 → S30.5)

- **Question:** which ZisK memory layout the Lean model and tools follow.
- **Options:** (a) the ELF's ZisK pin `fbbc69bc`: `SYS_ADDR = RAM_ADDR + STACK_SIZE = 0xa0400000`,
  `memcpy` staging (`EXTRA_PARAMS_ADDR`) `0xa0400f00`, `OUTPUT_ADDR` `0xa0410000`; (b) keep
  `/home/cody/zisk` `eed62f4d9`'s values (`0xa0000000`, `0xa0000f00`, `0xa0010000`, CSR `0xa0008000`)
  as a recorded divergence.
- **Choice:** (a). The user also chose it when asked (before rule 23); the evidence rule decides it.
- **Rule:** evidence order 1 and 2; "the model disagrees with the binary or the pinned sources:
  change the model". `eed62f4d9` and emulators built from it are never evidence.
- **Evidence:**
  - Pinned ZisK `/home/cody/zesislar/_build/stock-zisk/sources/zisk` at `fbbc69bc`
    (`build-recipe.json:11`): `core/src/mem.rs:119,121` (STACK_SIZE, SYS_ADDR), `:161`
    (EXTRA_PARAMS_ADDR); transpiler `transpilers/riscv/src/riscv2zisk_context.rs:1021,2535`.
  - ELF: `_start` sets `sp = 0xa0400000` = symbol `_init_stack_top`; `write_output` builds
    `0xa0410000` (at `0x800e188c` and two more sites).
  - `REVIEW/memcpy-staging.md`; `LOG.md` § S30.2 (commit `63e26e39` moved the model to
    `eed62f4d9`'s layout; seven stored snapshot sets used the pin's staging word).
- **What changes:** S30.5 (after S31, exclusive on `ZesuExec/`): `ZesuExec/Platform.lean` with each
  constant once at the pinned value; `Layout.extraParams`, `Zisk.outputAddr`, `csrAddr`, `sysAddr`
  corrected; service definitions re-cited against the pin; `ziskemu` rebuilt from the pin; all
  snapshots re-taken; affected theorems restated in `STATEMENTS.md`.
- **Undo:** revert the S30.5 merge commit on `exec-spike`.
