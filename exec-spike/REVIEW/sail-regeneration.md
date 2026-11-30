# Review pack: the regenerated Sail RISC-V model (S12b)

Trusted model `exec-spike/sail-riscv-lean/` (the Lean translation of sail-riscv that every
`*_sail` theorem is stated against). Regenerated in commit `b4c89751` ("S12b: regenerate
sail-riscv-lean …"); user-approved 2026-11-28 (`STATEMENTS.md:831`). `review: unreviewed`. Paths
are relative to `exec-spike/`; `nix/` is the repository's `nix/` beside it; `NEW/` and `OLD/` are
`sail-riscv-lean/LeanRV64DExecutable/` at `b4c89751` and at its parent `6d854b9c`.

## 1. The statement in plain language

The model is what "the RISC-V machine does" in every Sail-level theorem. It was rebuilt from the
same sail-riscv source with the same Sail compiler release plus one upstream bug fix, and with four
more ISA extension modules. Claimed effect: arithmetic right shifts now shift instead of rotate,
and the Zba/Zbb/Zbs/Zbkb instructions the binary uses now decode and execute instead of being
`ILLEGAL`. Nothing else in the model's behaviour changed.

| | old pin (`OLD/`) | new pin (`NEW/`) |
|---|---|---|
| sail-riscv | `65ddde80` (0.12) | same (`sail/PROVENANCE.md:5`) |
| lean-sail runtime | `79b4d085` | same (`PROVENANCE.md:6`) |
| Sail compiler | `pkgs.ocamlPackages.sail` 0.20.1 unpatched (`nix/proof.nix:34`) | 0.20.1 + `sail/00-sail-lean-asr.patch` (`nix/proof.nix:91-92`, `PROVENANCE.md:8`, `:11`) |
| modules | `main;I_insts;M_insts` (`nix/proof.nix:48`) | `main;I_insts;M_insts;Zba;Zbb;Zbs;Zbkb` (`nix/proof.nix:105`) |
| patches `01`, `02` | sha256 `2b7e4c59…`, `d06cf8ae…` | unchanged (`PROVENANCE.md:12-13`) |

## 2. The Lean statement (definitions that changed meaning)

- `shift_bits_right_arith` (`NEW/Prelude.lean:387-388`): `BitVec.sshiftRight value
  (BitVec.toNatInt shift)` (was `BitVec.rotateRight`, `OLD/Prelude.lean:382`). Used by
  `SRAIW`, `SRAI`, `SRAW`, `SRA` (`NEW/InstsEnd.lean:9877`, `:9888`, `:9927`, `:9953`).
- `currentlyEnabled Ext_B := hartSupports Ext_B && _get_Misa_B misa == 1`; `Ext_Zba/Zbb/Zbs :=
  hartSupports … || currentlyEnabled Ext_B`; `Ext_Zbkb := hartSupports Ext_Zbkb`
  (`NEW/PlatformConfig.lean:1750-1754`).
- Repository side: `Configured.misa` now also requires `_get_Misa_B v = 1`
  (`ZesuExec/Sail/Rel.lean:79`), `configuredB` likewise (`Rel.lean:102-111`); the decoder lemma
  file needs `set_option maxRecDepth 8192` (`ZesuExec/Sail/Decode.lean:22`).

## 3. Source lines it rests on, and each changed hunk

**The patch** (`sail/00-sail-lean-asr.patch:1-13`, sha256 `97476ae1…cf2eefd`, matches
`PROVENANCE.md:11`): one hunk of the Sail compiler's `lib/vector.sail`, `@@ -383,7 +383,7 @@`,
`lean: "BitVec.rotateRight"` → `lean: "BitVec.sshiftRight"` for `sail_arith_shiftright`; other
backends use `arith_shiftr`, untouched. Identical (same blob ids `e593f9cdd8..02eb3656eb`) to the
`lib/vector.sail` hunk of rems-project/sail `895028208155d9a020b2e66d38dda4faddeea1da`
(https://github.com/rems-project/sail/commit/895028208155d9a020b2e66d38dda4faddeea1da; that
commit also adds tests, not carried).

**The generated tree.** `git diff -U0 6d854b9c b4c89751 -- exec-spike/sail-riscv-lean`: 114 files,
+9,805 −1,194. Classified by a scratch script (not committed):

| class | hunks | content |
|---|---|---|
| new files | 5 | `BextTypes.lean` (305 lines), `ZbaInsts.lean` (248), `ZbbInsts.lean` (281), `ZbkbInsts.lean` (217), `ZbsInsts.lean` (249) |
| `open` lines only | 324 | added `open` of the new modules in existing files |
| type-quantifier renames | 63 | `k_exNNN_` comment/binder names renumbered |
| local-name renumbering | 966 | only `v__NNN` changed (InstsEnd 618, CsrEnd 336, SysControl 12) |
| **substantive** | **22** | listed below |

Substantive hunks (new-file line ranges):
1. `Prelude.lean` `-382 +388`: `rotateRight` → `sshiftRight` (the fix).
2. `Defs.lean` `+285,24`: op enums `extop_zbb`, `brop_zbb`, `bropw_zbb`, `brop_zbkb`, `biop_zbs`,
   `brop_zbs` (`NEW/Defs.lean:285-305`).
3. `Defs.lean` `+313,2`: `abbrev shamt_zba := BitVec 2`.
4. `Defs.lean` `+349,23`: 23 new `instruction` constructors (`SLLIUW`, `ZBA_RTYPEUW`, `ZBA_RTYPE`, …).
5. `InstsEnd.lean` `-2055,4 +2061,2786`: `encdec_backwards` (the decoder) tries the Zb* encodings
   before its final `ILLEGAL` fallback.
6. `InstsEnd.lean` `+4935,227`: `encdec_forwards_matches` clauses for the new constructors.
7. `InstsEnd.lean` `-3904,3 +6919,2731`: `encdec_backwards_matches`, as 5.
8. `InstsEnd.lean` `+9672,112`: `execute_ZIP`, … (Zbkb executes; `ZIP` asserts `xlen == 32`).
9–14. `InstsEnd.lean` `+9806,4`, `+9866,5`, `-4093 +9957,16`, `+10010,18`, `+10237,27`,
   `+10277,4`: `execute_UNZIP`, `execute_SLLIUW`, `execute_RORIW/RORI/REV8`, `execute_ORCB`,
   `execute_CTZW`, `execute_BREV8` (the `-4093` line removed is a type-quantifier comment).
15. `InstsEnd.lean` `+10315,23`: `execute` dispatch clauses for the new constructors.
16. `PlatformConfig.lean` `+719,59`: `zba_rtype_mnemonic_forwards` etc. (assembly strings).
17–18. `PlatformConfig.lean` `+954,141`, `+1138,23`: `assembly_forwards(_matches)` clauses.
19. `PlatformConfig.lean` `+1343,3`: `_get_Misa_B` (moved here) …
20. `SysRegs.lean` `-223,3`: … from here.
21. `PlatformConfig.lean` `+1750,5`: `currentlyEnabled` clauses for `Ext_B`, Zba/Zbb/Zbs/Zbkb.
22. `PlatformConfig.lean` `+2176,446`: `encdec_forwards` (encoder) clauses.

## 4. A concrete input the old model gets wrong

`srai rd, rs1, 1` with `rs1 = 1`: RISC-V gives `0`; the old model gave `2^63` (a rotation;
`LOG.md:1282-1284`, `OPEN/forms/Srai.lean` at the time). The new model: `shiftIopResult .SRAI 1#6
1#64 = 0#64` and `… 0x8000000000000000#64 = 0xc000000000000000#64` by `decide`
(`ZesuExec/Sail/Forms/RegWrite.lean:177-178`). The binary has 24 `srai` (no `sra`, `sraiw`,
`sraw`): 9 in `sort.block.block__anon_10553`, 7 in `__anon_9057`, 1 in `mergeInPlace__anon_9098`,
7 elsewhere (`llvm-objdump -d` of the ELF). So `b10553_sail` is only meaningful with the fix.

## 5. Tests that exist and what they do not cover

- Regeneration check: `nix build .#zesuSailRiscvLeanRegenerationCheck` rebuilds and compares with
  the committed tree (`nix/proof.nix:125-129`; passed, `LOG.md:1246`).
- `shiftI_srai` (`RegWrite.lean:170-171`) and the two examples (`:177-178`); per-form `dec_<form>`
  and `sim_<form>` proofs relate the executor to the generated model (`LOG.md:1252-1263`);
  executor tests with `srai`, `rev8`, `maxu` … (`ZesuExec/Test/Sym.lean:69`).
- Three-way difftest (executor, Sail model, Unicorn) 80/80 on F1, F2, TX, DTF snapshots
  (`LOG.md:1269-1271`); none of those functions uses an added form, and `LOG.md` records no
  difftest on the `B10553`/`B9057` snapshots, the functions that execute `srai`.
- `zkvm_sha256` (`rev8`): `svc_test` 100/100, with `rev8` sites run through harness stubs because
  `ziskemu` `eed62f4d9` decodes `rev8` as reserved (`map/reviews.json:120`). The ELF's ZisK
  `fbbc69bc` does transpile `rev8`, `packh`, `maxu`, `bext`, `srai`
  (`/home/cody/zesislar/_build/stock-zisk/sources/zisk/transpilers/riscv/src/riscv2zisk_context.rs:537-538`,
  `:551`, `:566`, `:608`, `:182`); no test compares the model with it.
- Not covered: Zb* semantics against an independent reference (the `sim_` proofs compare two
  readings of the same Sail text); `Zbc` is deliberately absent (`PROVENANCE.md:41-42`).

## 6. Questions the reviewer must answer

1. Do you accept a patched 0.20.1 (one upstream hunk) over moving to Sail 0.20.2
   (`LOG.md:1239`: not done, "would change unrelated generated code")?
2. Do the 22 substantive hunks match what you expect from adding `Zba;Zbb;Zbs;Zbkb`, and is the
   classification of the other 1,353 hunks as names/`open`s acceptable without reading them?
3. Is `misa.B = 1` in `Configured` (`Rel.lean:79`) a fact of ZisK's machine, or only a model
   setting that enables decoding? Zbkb is enabled without it (`NEW/PlatformConfig.lean:1753`).
4. The root model `generated/sail-riscv-lean` still rotates (`PROVENANCE.md:36-37`); is it used by
   anything you rely on?
5. Should the difftest be rerun on the sort snapshots (the only `srai` users proved)?
