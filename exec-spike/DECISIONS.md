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

## D2. S30.1: generated Sail model not scanned by the hook (2026-11-30)

- **Question:** whether the pre-commit forbidden-construct scan covers `sail-riscv-lean/`.
- **Options:** scan it (every commit touching it fails: it contains `to_bits_unsafe`, `bv_decide`); exclude it.
- **Choice:** exclude. **Rule:** "anything else": fewer trusted lines changed (the model is generated, pinned, and audited by `REVIEW/sail-regeneration.md`).
- **Evidence:** `tools/hooks/pre-commit`; `sail/00-sail-lean-asr.patch`. **Undo:** drop the exclusion in the hook.

## D3. S30.2: stored snapshots kept where equivalent; provenance recorded (2026-11-30)

- **Question:** regenerate stored snapshots, or record equivalence.
- **Choice:** recorded equivalence (only the base of the staging-word page differs; no check reads it), then re-took every set with provenance headers so drift fails `zmap check`. **Rule:** S30.2 step 3.
- **Evidence:** `LOG.md` § S30.2; `tools/zmap/snapcheck.py`. The snap.py id is a git blob id (a commit cannot contain its own id). **Undo:** revert the s302 merge.

## D4–D10. S31 (S31Names)

- **D4 Plan entry** = the plan's first cut (the existing source in `Assemble` and `zesu-status`); `zesu_plan` now rejects a cut before it. Rule: "unverified fact: read the code". Undo: drop the check.
- **D5 RAM literals** below the stack top become `plat% ramAddr + off`; a literal equal to a constant takes its name. S30.5 reviews them when values move. Rule: S31 step 4 platform bullet.
- **D6 Toy-image tests** (`Test/Vc`, `VcAlt`, `Auto`) use `plat% romAddr + off`; elsewhere `0x80000000` is `TX`'s entry. Rule: "anything else", smaller scope.
- **D7 `#guard_msgs` expected output** is left literal (it is Lean's message text). Rule: S31 step 4.
- **D8 Non-addresses** (two instruction words, one SHA-256 constant) are listed in `platform_addrs.json` as `not_addresses`, scoped to their files. Rule: S31 step 5.
- **D9 Functions without a plan** are registered under their ELF symbol (Rust: crate hash dropped), in `tools/zmap/namespaces.json`. Rule: S31 step 4.
- **D10 `tools/sortnet` generators** left unconverted and reported (rerunning them would emit old-style text). Rule: S31 step 6 "report the rest".

## D11–D16. S30.5 preparation (S305Prep)

- **D11 Harness, not emulator:** the pinned `ziskemu` stays unpatched; `svc_test.py`'s harness (empty segment at 0, stdout banner) is fixed instead; patch held until the snapshot re-take. Rule: evidence order 3; fewer trusted lines.
- **D12 Linker:** `LIBRARY_PATH=/home/cody/.local/lib` for `libiomp5`; an environment setting, not a source patch. Rule: toolchain choice.
- **D13 Sail patch audited:** `01-profile-config.patch` (holds address/size values), not `00-sail-lean-asr.patch` (holds none). Rule: unverified fact.
- **D14 Guard strictness:** `zmap platform` only warns on missing `Platform.lean` and old-layout snapshot sets until S30.5 lands (`STRICT_IN_CHECK = False`); ELF-vs-pin and value mismatches always fail. Undo: flip the flag. Rule: gate sequencing.
- **D15 Emulator registry:** `tools/zmap/emulators.json` maps emulator sha256 to source commit and patch. Rule: S30.5 step 7.
- **D16 Platform names:** S30.5 keeps the existing `Layout.*`/`Zisk.*` names where it can so proof text does not change; reconciled with S31's `Platform.lean` in S30.5b. Rule: fewer trusted lines.

## D17–D24. S31 completion (S31Finish)

- **D17 F2 literal** `0x80200000` → existing bound `Layout.rodataHi` (`Fn/F2/Vc.lean:128`, `Fn/Common.lean:171`), not a new constant. Rule: fewer trusted lines. Undo: revert the line.
- **D18 Build memory:** waves of ready modules within a 52 GiB estimate per wave, each wave one job under 64 GiB (`/home/cody/.cache/zesu-tmp/s31/finish/sched.py`); 100 waves, no OOM. Worst module `MergeInPlace/C9098/Leaves.lean` 45.6 GiB. Rule: rule 13, then cheaper.
- **D19 `#guard_msgs` reflow** in `Test/Vc.lean:178`, `Test/Auto.lean:92` (shorter item names). Rule: fewer lines.
- **D20 `famconf.json`:** functions by `key`, cuts as `[key, "0x<off>"]`, resolved in `famconf.load_spec`. Rule: S31 step 6.
- **D21 `svc_test.py` FN table** reported, not converted (tool constant; S30.5 owns service tests). Rule: smaller scope.
- **D22 `zesu-difftest`** (`Test/Difftest.lean:30`, `Unknown identifier Gen.DTF`, pre-existing) left for S30.5, which needs it. Rule: rule 22.
- **D23 Decisions for S31** recorded in GO.md and here at merge (no add/add conflict). Rule: smaller scope.
- **D24 `varloc` and `replay` parsers** migrated to the new item names (they had silently broken). Rule: clean cutover.

## D25. Push order after S31 (2026-11-30)

- **Question:** S31 merged and builds (742 jobs; hashes and axioms identical), but `zmap check` now fails: S31 created `Platform.lean` with the model's current values and the S30.5 guard (D14) always fails on a value that differs from the pin.
- **Options:** weaken the guard to push now; hold the push until S30.5 corrects the values.
- **Choice:** hold. `exec-spike` stays pushed at `08868a28`; the S31 merge is local until S30.5 lands. **Rule:** rule 2 (verify passes before every push); never keep a known divergence.
- **Undo:** none needed.

## D26–D34. S32 port (S32Port; full entries in `/home/cody/.cache/zesu-tmp/upgrade/PORT.md`, branch `upgrade` `da846f21`, never merged)

- **D26** Namespaces on L carried through the class-L match; class D dropped. Rule: fewer trusted lines.
- **D27** L's `cfg.json` derived from the zmap map (`closure.py` cannot run on L). Rule: smaller change.
- **D28** Rodata ranges on L found through the address-forming instruction (30 of 32 byte-equal; the other two hold code addresses). Rule: ELF is evidence.
- **D29** Emulator snapshots not regenerated on L (14 hard-coded pin sites in `svc_test.py`); counted as upgrade cost. Rule: smaller scope.
- **D30** Seven shared hand lines before counting failures (`Machine.lean` text end, `Vc/Legacy.lean`, `Sail/Forms/Common.lean`). Rule: smaller scope.
- **D31** ROM base written `addr% TX` by S31 is wrong outside TX: `plat% romAddr` on `upgrade`; the same fix (about 44 sites) is made on `exec-spike` by S30.5 (same literal, hashes unchanged). Rule: model agrees with binary.
- **D32** Builds beside S30.5: waves up to 40 GiB unlocked at 48G, heavier locked at 64G. Rule: cheaper; rule 13 holds.
- **D33** Port choice: cheapest with a costed ledger item; class B has no proved function on L, so F4 from class C (contingency S32). Rule: contingency, cheaper.
- **D34** `memset` port has no ledger item of its own (built unchanged in step 5). Rule: cheaper.
- **Possible behaviour changes upstream (not Zesu bugs; recorded for the pin decision):** at `9fd1e6e6` the error values of F2, TX, DTF are renumbered, and `txAccessList` rejects an entry with extra fields (`if (ep.len != keys_r.consumed)`); the contracts of F2, TX, DTF do not describe L.

## D35–D45. S30.5 (S305Fix, S305Fin; 2026-11-30, branch `s305b`)

S305Fix numbered D35–D43 as D26–D34 in its report; those numbers were taken on another branch.

### D35. Where the platform constants live

- **Question:** the prep plan proposed `namespace Layout`/`namespace Zisk` blocks in
  `Platform.lean`; S31 had already created `ZesuExec.Platform` names read by `plat%`.
- **Options:** (a) keep S31's `ZesuExec.Platform` names and define `Layout.*` (`Machine.lean`) and
  `Zisk.*` (`Service/Basic.lean`) from them; (b) the prep plan's blocks, with S31's names as aliases.
- **Choice:** (a). `Platform.lean` holds all 12 guarded constants (`romAddr`, `ramAddr`, `ramHi`,
  `inputAddr`, `inputHi`, `initStackTop`, `sysAddr`, `extraParamsAddr`, `csrAddr`, `outputAddr`,
  `archIdZisk`, `causeExit`), each one line with its pinned `mem.rs`/`ctx.rs` line.
- **Rule:** one convention (no second naming scheme); fewer trusted lines. Supersedes D16's
  wording.
- **Evidence:** `ZesuExec/Platform.lean`; `python3 -m zmap platform --strict`: 12 rows agree.
- **Undo:** revert `Platform.lean`, `Machine.lean`, `Service/Basic.lean`.

### D36. `stackTop` in `Fn/Entry/Spec.lean` stays `sym% _init_stack_top`

- **Question:** the prep plan said to define `stackTop` as `Layout.initStackTop`.
- **Options:** (a) keep the ELF symbol form S31 wrote; (b) point it at the platform constant.
- **Choice:** (a): it is an ELF fact, and the guard already compares `_init_stack_top` with
  `Platform.initStackTop`. **Rule:** fewer trusted lines.
- **Evidence:** `Fn/Entry/Spec.lean` (unchanged); `tools/zmap/platform.py` (ELF symbol row).
- **Undo:** none needed.

### D37. `rev8` stubs removed from `tools/svc_test.py`

- **Question:** the harness linked stub routines for `rev8` because `eed62f4d9`'s decoder lacked it.
- **Options:** keep the stubs; drop them if the pin runs `rev8` and the checks still agree.
- **Choice:** drop. **Rule:** fewer trusted lines (the harness then runs the binary's own code).
- **Evidence:** the pin transpiles `rev8` (`transpilers/riscv/src/riscv2zisk_context.rs:537-538`);
  `fn-sha256`, `fn-sparseRoot`, `fn-progressiveRootAt` pass 100/100 on the pinned emulator without
  them (`map/svc_test.json`).
- **Undo:** revert those lines of `svc_test.py` (then re-take the emulator sets: the blob id moves).

### D38. Freshness check on `map/platform.json`

- **Question:** `snap.py` and `svc_test.py` read the generated `map/platform.json`; nothing checked
  that it still matches `Platform.lean`.
- **Options:** trust regeneration by hand; fail `zmap platform` (and so `zmap check`) when the file
  differs from what `--emit` would write.
- **Choice:** fail. **Rule:** never keep a known divergence.
- **Evidence:** `tools/zmap/platform.py` (`findings`), test in `tools/zmap/tests/test_platform.py`.
- **Undo:** drop the check.

### D39. Witness constant `0xa0010000` written back as `plat% ramAddr + 0x10000`

- **Question:** S31's rewrite named the witness value `0xa0010000` (a stack pointer or window end
  chosen by the prover) `plat% outputAddr`, because the old `outputAddr` had that value. With
  `outputAddr` at `0xa0410000` those witnesses silently changed.
- **Options:** (a) restore the original value under its true meaning; (b) keep the name and rebuild
  whatever still closes with the larger value.
- **Choice:** (a), in 14 files: `AeLessThan/Proof`, `BaLessThan/Proof`, `MemSwap/C9080/Proof`,
  `MergeInPlace/{C7964,C9098,C10916,C11564}/Proof`, `Rotate/Spec`, `Sha256/Sail`,
  `SszRoot/{ProgProof,SparseSail}`, `SortBlock/{C10553,C9057}/NonVac`, and their doc comments.
  Witnesses that reach `memcpy` and whose window held the old staging word `0xa0000f00` now also
  hold the 8 bytes at `extraParamsAddr` (`SortBlock/{C10553,C9057}/NonVac` `witness_scratch`;
  `F4/Witness` `Win`, D44).
- **Rule:** rule 19 (a platform name only for the platform value); the model follows the
  source meaning.
- **Evidence:** the pre-S31 text (`git show e5eff3ed^:exec-spike/<file>`) has the literal
  `0xa0010000` at each site; `zesu-status` and `#print axioms` unchanged by the renames (LOG § S30.5).
- **Undo:** per-file revert.

### D40. `zesu-difftest` accepts M9098, L5392, A4980, S9080; not B10553, B9057

- **Question:** S30.5 step 5 says to re-run `zesu-difftest` on every re-taken set; the tool's
  `segOf` accepted 15 sets and failed to build (`Gen.DTF`, D22).
- **Options:** keep 15; add every Unicorn set; add the ones whose Unicorn profile runs the binary's
  own code.
- **Choice:** DTF by its first image part (`Gen.DTF_p0`); add M9098, L5392, A4980, S9080 (19 sets,
  233 snapshots). B10553/B9057 stay out: their Unicorn profile replaces `memmove`/`memset` by
  one-instruction stubs (`tools/snap.py` `block_profile`), so Unicorn's instruction count (and the
  temporaries the real `memset` leaves) are not the binary's; their `post_snapshot` theorems check
  them, as for the five emulator sets the tool cannot read.
- **Rule:** smaller scope; never claim agreement a tool cannot measure.
- **Evidence:** partial run `s305b/difftest_B_partial.out`: 30 of 38 finished, 26 agree, 4 B10553
  snapshots differ only in instruction count (machine 4–28 more).
- **Undo:** add the two lines to `segOf` (`Test/Difftest.lean`).

### D41. No emulator patch

- **Question:** contingency S30.5 (patch the pinned emulator if it cannot run a service test).
- **Choice:** not taken: all 12 checks pass on the unpatched pinned `ziskemu` (sha256 `ef6a04b2…`)
  after the harness fix (D11). **Rule:** evidence order 3.
- **Evidence:** `map/svc_test.json`; `REVIEW/platform-audit.md` § service tests.
- **Undo:** none needed.

### D42. Old `eed62f4d9` emulators

- **Question:** step 4 "delete the use of any emulator built from `eed62f4d9`": delete the binaries
  and registry entries, or only their use.
- **Choice:** no tool default or check uses them; the binaries stay on disk and in
  `tools/zmap/emulators.json` so old snapshot headers stay explainable; `map/svc_test_relaxed12.json`
  stays as history. **Rule:** smaller scope.
- **Undo:** none needed.

### D43. ROM base written as `plat% romAddr`, not `addr% TX`

- **Question:** S31 wrote the literal `0x80000000` as `addr% TX` (TX's entry happens to be the ROM
  base) also where it means the ROM base or an arbitrary aligned return address.
- **Options:** leave it; rename where the meaning is not TX's code.
- **Choice:** `plat% romAddr` at 46 sites in 24 files (return-address witnesses,
  `Sail/Forms/Common.lean` `matching_input`/`matching_rom`); `addr% TX` kept in `Fn/TX` where it is
  TX's code and in generated `Test/AddrGen.lean`. Both forms elaborate to the same numeral, so
  hashes and axioms must not change: checked, see LOG § S30.5. The witnesses' doc comments say
  `ra = romAddr+0x0` to match (S305Fin).
- **Rule:** rule 19 (no misnamed addresses). Coordinator's item after S32Port's report.
- **Undo:** revert those lines.

### D44. F4/F5 `ToOwned.pre_satisfiable`: the staging word joins the witness window

- **Question:** the witness window `[ramAddr, ramAddr+0x1000)` held the old staging word
  `0xa0000f00`; the new one, `0xa0400f00`, is outside it, so `Present … scratch 8` failed.
- **Options:** (a) the window becomes `[ramAddr, +0x1000) ∪ [extraParamsAddr, +8)` (hypothesis
  `hwin`, "the window is outside `A.Priv []`", then also covers the staging word); (b) move the
  witness stack and frames next to `0xa0400f00`.
- **Choice:** (a), as for the two `SortBlock` witnesses (D39). **Rule:** smaller change; the
  model follows the pin (the staging word is where ZisK writes it).
- **Evidence:** `Fn/F4/Witness.lean` `Win`, `win_add_scratch`.
- **Undo:** revert `Fn/F4/Witness.lean`.

### D45. `zesu-status` hashed a definition's body only on its first visit

- **Question:** comparing statement hashes for S30.5, `TX`'s `pre` hash was the same before and
  after although `TX.Pre` reaches `Layout.extraParams`, which moved. Cause:
  `ZesuExec/Vc/Status.lean` `constHash`, arm `defnInfo`, wrote `return mixHash …` inside `let body
  ← match …`; in `do` notation that `return` leaves `constHash`, so the memo kept the placeholder
  (the name's hash) for every definition. A definition's body counted only at its first visit in
  one traversal: `spec`, `cuts` and `callees` (fresh traversals) still covered every reachable
  constant, but `pre` and `post` (computed after `spec` with its memo) saw only names.
- **Options:** (a) fix it (`return` → `pure`) and compare both builds with the fixed tool; (b) keep
  the tool and compare only `spec`/`cuts`/`callees`.
- **Choice:** (a). The fixed tool, run on HEAD's build (`wt-s31`, `lake env lean --run`) and on
  this branch's, gives the S30.5 comparison in `STATEMENTS.md`; every hash in `map/status.json`
  changes value once (new hashing), the plans' items do not. S31's gate (D25: "hashes
  identical") rests on `spec`, `cuts`, `callees`, which the defect did not weaken.
- **Rule:** never keep a known divergence (a gate check that cannot see a change); fewer trusted
  lines (one word).
- **Evidence:** probe `/home/cody/.cache/zesu-tmp/s305b/hprobe.lean`: `constHash TX.Pre` returns
  `6897821355614147411` (HEAD) / `8992848495156123074` (S30.5) but memoises `2955974037779992280`
  in both.
- **Undo:** revert line 79 of `ZesuExec/Vc/Status.lean` and regenerate `map/status.json`.


## D-S35.1–D-S35.12. S35 steps 2 to 4 (S35Top; 2026-11-30, branch `s35b`)

Numbered per stage because S33, S34 and S30.3 append beside this branch; the coordinator may
renumber at merge.

### D-S35.1. The relation's level: envelope as models, execution over EVM-Sail

- **Question:** `MEANING.md` finding 2: the vendored EVM-Sail (d0e4aabd) has an older zkevm
  envelope than the pinned Zesu (v0.8.4). (a) re-vendor an EVM-Sail for v0.8.4; (b) envelope as
  models, execution over EVM-Sail's block-level definitions.
- **Choice:** (b). **Rule:** anything else: fewer trusted lines changed and smaller scope ((a)
  would replace the vendored model and re-check every closed compliance proof).
- **Evidence:** `Evm/Lib/Ssz/StatelessInput.lean:79-85,169` vs `stateless/stateless/ssz.zig:7`;
  `Evm/Executor/Result.lean:83-103` vs `ssz_output.zig:471-498`.
- **What changed:** `Fn/GuestMain/Model.lean`: `sailAccepts` over `verify_stateless_payload`;
  `MEANING.md` finding 2 records the decision. **Undo:** re-vendor and restate `expected`.

### D-S35.2. Which envelope models are written now

- **Options:** write M1 (v0.8.4 decode, ~350 lines), M2 (progressive root, ~250), M3 (output),
  M14 (ZisK I/O), M12 (EIP-7934), M15 (resources) now; or make some of them `Params` fields.
- **Choice:** M3 and M14 written (`resultBytes`, `failedOutput`; `InputAt`, `IoFresh`,
  `Published`); M1, M2, M12, M15 fields of `GuestMain.Params`. **Rule:** plan S35 step 2 ("none"
  cases are named fields of a parameter record); smaller scope for the large models.
- **Evidence:** `ssz_output.zig:471-498`; ZisK `zkvm_io.rs:53-141`, `lib.rs:196,328-350`,
  `emulator/src/emu_context.rs:66-68`; `read_input+0x54`, `+0x70`.
- **Undo:** replace a field by a written model and drop it from `Params`.

### D-S35.3. Crypto agreement: one hypothesis over EVM-Sail's whole oracle

- **Options:** (a) hypotheses for selectors 0, 1, 18 (keccak, SHA-256, ecrecover); (b) one
  hypothesis `oracle` that `nativeAccelerateBytes` equals the field `accel` on every selector;
  (c) hypotheses over the public wrappers (`keccak256_address`, …), which miss the private uses.
- **Choice:** (b): the verdict also depends on the precompile selectors 2-17 once a transaction
  calls a precompile. The private constant is named by the elaborator `evm_native_oracle%`
  (`Lean.mkPrivateNameCore`), which adds no fact. **Rule:** strongest correct statement; fewer
  lines.
- **Evidence:** `Evm/HostAxioms.lean:1241-1259` (opaque oracle, `callNative`), `:1262,1267,1767`.
- **Undo:** split `oracle` per selector in `Model.lean`.

### D-S35.4. The verdict is `sail_main` without its output writer

- **Options:** `.ok` of `sail_main`; of its body without `write_validation_result`; or of the four
  pipeline functions restated.
- **Choice:** `sailVerify` = EVM-Sail's init, then `sail_main` through `verify_stateless_payload`.
  `write_validation_result` writes the older envelope's output and can only add failures that
  are not EVM semantics. Register state: the one EVM-Sail's own `main` uses (`Evm.lean:116`).
  **Rule:** the model disagrees with the pinned sources (older output) → leave it out; fewer
  trusted lines than restating the pipeline.
- **Evidence:** `Evm/Main.lean` `sail_main`; `Evm/Executor/Stateless.lean` `verify_stateless_payload`.
- **Undo:** use `sail_main` in `sailVerify`.

### D-S35.5. EIP-7934 is a conjunct of the verdict (possible divergence, no witness yet)

- **Question:** Zesu rejects a block whose RLP size exceeds `MAX_RLP_BLOCK_SIZE`
  (`stateless/executor/block_rlp_size.zig:1-4,119`, used at `executor/main.zig:89`); EVM-Sail
  d0e4aabd has no such check (`grep -rn "7934\|MAX_RLP_BLOCK" vendor/evm-sail-lean/Evm`: none).
- **Choice:** `verdict P d = sailAccepts d.sailInput && P.blockSizeOk d` (M12 a field).
  **Rule:** "Zesu differs from EVM-Sail": recorded as a divergence class of EVM-Sail's revision
  (Osaka's EIP-7934 missing), not a Zesu bug; no concrete witness constructed in S35 (it needs an
  over-limit block input). Listed under possible divergences for S36.
- **Undo:** drop the conjunct and the field.

### D-S35.6. `Post` allows failure only when the run does not fit (M15)

- **Question:** `guestMain` can stop at `zkvm_abort` (`root.panic`, `root.zig`) or return an error
  (`try ssz_output.serialize`, `run.zig`) when memory runs out; a total contract that always
  publishes would be false.
- **Choice:** `Post`: return with error code 0 and `expected` published; or, only under
  `¬ P.fits inp`, an error return or an exit `ecall` with `a0 = 1`. **Rule:** strongest provable
  statement.
- **Evidence:** `zkvm_abort+0x8`: `li a7, 93; li a0, 1; ecall`; `root.main+0x18`: `slli a0, a0, 0x30`.
- **Undo:** remove the `¬ P.fits inp` disjunct from `Post` and `Outcome`.

### D-S35.7. A new reset predicate instead of a changed `StartPre`

- **Question:** `StartPre` (S19) states no rodata and no input, so `guestMain`'s `Pre`
  (`RodataLoaded`, the input) cannot follow from it; `bootM` has no byte outside RAM.
- **Options:** (a) add both to `StartPre` (changes S19's end theorems); (b) `Top.ZiskStart inp =
  StartPre ∧ RodataLoaded zesuImage ∧ InputAt inp` for the new theorems only.
- **Choice:** (b). **Rule:** rule 7 (existing statements unchanged); fewer trusted lines changed.
  ZisK loads rodata as ROM read sections and the input at `INPUT_ADDR + 8`
  (`emulator/src/emu_context.rs:66-68`). `ziskStart_nonvacuous` shows the predicate holds for
  every input that fits.
- **Evidence:** `Fn/Entry/Spec.lean` `StartPre`; `Fn/Entry/Sail.lean` `bootM`.
- **Undo:** delete `ZiskStart`; strengthen `StartPre` instead.

### D-S35.8. `ZesuCorrect` takes the parameter record

- **Question:** "`def ZesuCorrect : Prop`" with unwritten models: `∀ P` is false (arbitrary
  models), `∃ P` is near vacuous.
- **Choice:** `def ZesuCorrect (P : Params) : Prop`, a `Prop` for each record. **Rule:** plan S35
  contingency ("state `ZesuCorrect` over the parameter record of step 2"); strongest meaningful.
- **Undo:** instantiate `P` once the models are written.

### D-S35.9. The statement ends at `guestMain`'s return into `root.main`

- **Options:** end at the return (`root.main+0x18`) or at the exit `ecall` (`ziskExit`).
- **Choice:** the return. **Rule:** smaller scope; S19 leaves the return path out (13 compressed
  instructions in `root.main`'s tail and `zkvm_log`).
- **Undo:** extend `Outcome` to `ziskExit` when the return path is proved.

### D-S35.10. EVM-Sail's `sail_model_init` copied, checked by `rfl` in its own library

- **Question:** `sail_model_init` exists only in EVM-Sail's root module `Evm`, which declares
  `main`, as does `LeanRV64DExecutable` (imported by `ZesuExec`): the first full build failed
  (`import LeanRV64DExecutable failed, environment already contains 'main' from Evm`).
- **Choice:** the verbatim copy `evmModelInit` (`Fn/GuestMain/EvmInit.lean`, last line
  `pure ()` for `pure (initialize_registers ())`), and `evmModelInit_eq : evmModelInit =
  Evm.Functions.sail_model_init () := rfl` in `ZesuExec/Test/EvmInitCheck.lean`, built by a new
  default target `lean_lib EvmInitCheck` (3 lines in `lakefile.lean`). **Rule:** the pattern of
  `Sail/ModelInit.lean` and `Sail/InitCheck.lean` (no second convention); fewest trusted lines
  that keep the check in `lake build`.
- **Undo:** remove the library and the copy; import `Evm` where `ZesuExec` does not import
  `LeanRV64DExecutable`.

### D-S35.11. Stage-local decision numbers

- **Choice:** `D-S35.n`. **Rule:** anything else (cheaper merge; three stages append beside
  this one). **Undo:** renumber.

### D-S35.12. `_start`'s end theorem in `zesu-status` becomes `start_guestMain`

- **Question:** the status plan of `_start` (`Vc/Legacy.lean`) named `start_spec`, whose
  hypothesis `hPre` the report counts as a non-`Pre` hypothesis; step 4 proves it for the draft.
  Also: record the draft contract as a `reviews.json` contract (state `contract-draft`) or keep
  `guestMain` `assumed`.
- **Choice:** the plan names `start_guestMain` / `start_guestMain_sail` (hypotheses: `hG`, the
  contract in `Spec` form, and `P`, the parameter record with the oracle hypothesis);
  `start_spec` stays proved and guarded. `guestMain` stays `assumed` (its contract is not
  proved); the draft is noted in `assumed_notes`, because a `contracts` entry turns the state into
  `contract-draft` and fails three tracking tests that pin `guestMain` as the one assumed
  function (`tools/zmap/tests/test_tracking.py:323`). **Rule:** `start_spec` spoke about an
  incomplete start state (no rodata, no input; D-S35.7), so its replacement as the plan's end
  theorem is allowed; fewer lines changed than editing the tests.
- **Undo:** restore the tuple in `Vc/Legacy.lean`.
## D303.1–D303.8. S30.3 backfill (S303Backfill; 2026-11-30, branch `s303`)

Numbered by stage so that stages running beside each other do not collide.

### D303.1. Tier-1 provers for non-vacuity items that have no theorem yet

- **Question:** `zmap pack` and `tools/prove_item.py` know open leaves and cut lemmas only; a
  missing `pre_nonvacuous` had no item to pack.
- **Options:** (a) open non-vacuity items in `tools/zmap/pack.py`: a function with an end theorem
  and no `pre_nonvacuous` gets the item `<ns>.pre_nonvacuous`, statement
  `theorem pre_nonvacuous : ∃ m, Pre m` (contract rule (a), the registration convention of
  `Vc/Status.lean`), materialised before `end <ns>` of the module declaring `<ns>.Pre`; (b) write
  the statement on disk with a placeholder proof (forbidden); (c) prove them at tier 2.
- **Choice:** (a). All four tier-1 provers hit (F0 1, F2 2, F3 3, F6 2 attempts); `zmap replay
  audit` found all four clean. Also fixed: constants of the item's own module were shown at line
  numbers shifted by the inserted probe (`probe_goal`).
- **Rule:** model routing (rule 14: non-vacuity is tier 1); otherwise fewer trusted lines.
- **Evidence:** `tools/zmap/pack.py` (`pre_file`, `items`, `open_statement`, `materialize`),
  `tools/zmap/tests/test_famconf.py` `test_open_nonvacuity`; attempts
  `/home/cody/.cache/zesu-tmp/s303/logs/attempts.jsonl`; ledger 906–909.
- **Undo:** revert the `pack.py` hunks and the test.

### D303.2. The `example : ∃ m, Pre m` blocks replaced by the tier-1 theorems

- **Question:** `Fn/F0`, `F2`, `F3`, `F6` `Spec.lean` each ended with an anonymous
  `example : ∃ m, Pre m` (so `zesu-status` saw no `pre_nonvacuous`). Keep them beside the new
  theorems, or replace them?
- **Options:** (a) replace each `example` by `theorem pre_nonvacuous` with the tier-1 proof and
  delete the helpers only the example used (`F2`/`F3`/`F6` `witness_present`, `F3`
  `witness_inp`/`witness_len`); (b) keep the examples and add the theorems in new modules (no
  rebuild of the 150-odd modules that import `F0.Spec`/`F2.Spec`, DTF and TX among them, but two
  proofs of each statement).
- **Choice:** (a). The cost was one wave rebuild (21 minutes).
- **Rule:** fewer trusted lines.
- **Evidence:** `git diff` of the four `Spec.lean`; no other module used the deleted helpers.
- **Undo:** revert the four `Spec.lean`.

### D303.3. The waiver list was larger than the plan's Status table

- **Question:** `map/waivers.json` waived `nonvacuity` for six functions; the plan names four.
- **Choice:** read the code: `F4.pre_nonvacuous` (`Fn/F4/Proof.lean:331`) and
  `F5.pre_nonvacuous` (`Fn/F5/Proof.lean:339`) exist and `map/map.json` records them; the two
  waivers were stale. All eight entries are deleted.
- **Rule:** a fact marked unverified: read the data and proceed on it.
- **Undo:** restore the `waivers` object.

### D303.4. One window format for the eight new snapshot checks

- **Question:** each earlier Unicorn check has its own `Snap` structure and renderer kind.
- **Options:** (a) eight new structures and kinds; (b) reuse `Emu.ESnap` (`Fn/EmuSnap.lean`):
  `snap_post.py --kind win` writes windows `(base, bytes at entry, bytes at exit)` over the
  ranges `Post` reads plus every changed run (so `keepsB` is the frame condition), with the
  numeric helpers in the new `Fn/WinSnap.lean`.
- **Choice:** (b). `TX.okB` reuses `DTF.alB` for the entry images.
- **Rule:** no second convention; fewer trusted lines.
- **Undo:** delete `Fn/WinSnap.lean`, `Fn/<F>/Snap.lean`, `Fn/<F>/Snaps.lean` and the `win` kind.

### D303.5. What the snapshot checks leave out

- **Question:** F1, F4, F5 and TX's `Post` include `A.Heap` and `Priv L`, and their `Pre` the live
  list `L`; a snapshot holds neither.
- **Choice:** as `DTF.dtfOk` (S20): `Heap` and `(p, c * eb) ∈ L` are not tested (the
  allocator's own snapshots test `Heap`), and `Alloc.arenaB` stands for `Priv L` in the frame
  condition. Presence (`Present`, `StackOk`'s bytes) is not tested: a snapshot lists only the
  pages the run touches. Every other clause of `Pre` and `Post` is evaluated.
- **Rule:** precedent; the smaller scope.
- **Undo:** none needed; a stronger check can replace a `snapOk`.

### D303.6. Inputs outside `Pre` are not in the snapshot sets

- **Question:** two input sets contain rows that violate `Pre`: F1 `x_len1_cap1_overflow`
  (`req = 2^59`; `F1.Pre` has `req.toNat < 2^32`, `Fn/F1/Spec.lean` `Pre`) and the six
  `outer_wraps` rows of the runner's `decodeParentHeader.json` (`A1`…`A3c`: outer length
  `2^64 - 1`, so `headerFits` fails, `F6.Pre`'s last clause).
- **Options:** (a) drop them from the snapshot sets (`--input` lists in the re-take command); (b)
  test `Pre → Post` instead of `Pre ∧ Post`.
- **Choice:** (a). A run outside `Pre` says nothing about the contract; the checks keep the form
  of every other `post_snapshot` (`Pre`'s testable part must hold).
- **Rule:** the smaller scope.
- **Evidence:** `/home/cody/.cache/zesu-tmp/s303/retake_unicorn.sh`; the F1 check fails on the
  overflow row only (probe `/home/cody/.cache/zesu-tmp/s303/scratch/f1dbg2.lean`).
- **Undo:** remove the `--input` lists, re-take F1 and F6.

### D303.7. `zmap check` regenerates on the plan's ELF

- **Question:** the F2 set was taken with the runner of zesislar `1ddfae683` (the only one with a
  `decodeItem` profile, S30.2), extracted to `/home/cody/.cache/zesu-tmp/s302/runner-1ddfae683`;
  its default ELF path does not exist there, so the regeneration failed.
- **Options:** (a) `snapcheck` passes `--elf` = `zmap platform`'s ELF (the one every snapshot's
  `elf_sha256` names); (b) a symlink in the extracted runner tree; (c) record the ELF path in
  every snapshot header (re-take all again).
- **Choice:** (a).
- **Rule:** fewer trusted lines.
- **Evidence:** `tools/zmap/snapcheck.py` `plan`; `tests/test_snapcheck.py`.
- **Undo:** drop `'--elf', ELF` from the command.

### D303.8. Every Unicorn set re-taken after the `snap.py` change

- **Question:** adding the F0, F3 profiles (own inputs `tools/snap_inputs/remap.json`,
  `next_uint64.json`) and F4, F5, F6 (runner profiles) changes `snap.py`'s blob, which S30.2's
  check compares.
- **Choice:** re-take all 21 stored sets (S30.5's recipe, `s303/retake_unicorn.sh`): the 271
  files differ from HEAD in `snap_py_blob` only; the 18 Lean data files re-rendered from them are
  byte-identical; the emulator sets are untouched.
- **Rule:** S30.2's drift rule.
- **Undo:** revert `snap.py` and the snapshot files together.


## D46–D53. S34 step 3, interpreter probe (S34Interp; 2026-11-30, branch `s34c`)

- **D46 Image.** Q: how to fetch `runDispatch`? Options: extend `tools/gen_image.sh` (shared `Gen.lean`, full rebuild) / a second image module (new generator code). Choice: extend (existing convention, no new trusted tool). Rule: fewer trusted lines. Evidence: `tools/gen_image.sh`; `tools/check_image.sh` 0 mismatches. Changed: `gen_image.sh` (+`interpreter.runDispatch__anon_13271`, `instruction_context.expandMemory`, rodata `0x80113d20:2048`), regenerated `Image/{Gen,Expected}.lean`; `tools/zmap/namespaces.json` `RD`, `ExpMem`; `Image/Names.lean`, `Test/AddrGen.lean` (`zmap names gen`). Merge rule: union of the generator argument lists, rerun the generator. Undo: revert those files.
- **D47 Contract target.** Q: handler postconditions against EVM-Sail's monadic `execute_*` (needs M7) or a frame model? Choice: a pure `Frame` model (`Fn/Interp/Model.lean`) whose steps transcribe `execute` = `validate_stack` then `execute_opcode`, using EVM-Sail's own `alu_add`, `G_verylow`, `mem_cost`, `memory_word_count`, `memory_required_size`. Rule: anything else (fewer trusted lines than M7). Evidence: `vendor/evm-sail-lean/Evm/Evm/Execute.lean:162,1142,1581,3809`, `Interpreter.lean:250,496`. Undo: delete `ZesuExec/Fn/Interp/`.
- **D48 Exception kind dropped.** Zesu charges static gas before its stack check; EVM-Sail checks the stack first (`Execute.lean:3817-3818`). Both halt exceptionally with gas 0; only the kind differs, and the kind is unobservable (`frame_succeeded`, `Interpreter.lean:323-328`, its only use). The model keeps no kind; `Sim` compares only `running` and `gas` after an exceptional halt (PUSH's pc on OOG differs too: Zesu `pc+1`, Sail `pc+2`; also unobservable). Not a divergence.
- **D49 Memory words.** EVM-Sail keeps the exact byte high-water mark, Zesu a 32-byte-rounded length; every cost and `MSIZE` read only the word count, so the model keeps `memWords`. Rule: anything else.
- **D50 Possible Zesu divergence (resource exhaustion).** `expandWithGas` (`memory.zig:303-317`) charges gas, then a failed `buffer.resize` returns false and `opMload` halts `out_of_gas`; EVM-Sail continues. Kept as `ZStep.mloadExhaust` in the model and listed under possible Zesu bugs; no Lean witness (needs allocator exhaustion).
- **D51 EIP-7702 inline code not assumed away.** Q: add "bytecode is legacy-analyzed" to `Pre`? `mainnet_builder.zig:523-556` and `host.zig:775-786` follow one delegation hop, so a delegation designator can itself be executed. Rule: a precondition some caller does not establish → leave the path open (the entry leaf into the dispatch head with union tag bit 0).
- **D52 Stop rule.** The probe ended at the request budget, before the named set closed; the measured rate is reported in GO.md S34.3 and is above $6 per cut point.
- **D53 Phase split.** MLOAD's internal cut pcs are in `cutPcs` (runs computed) but not yet in `vcPlan.cuts`; `expandMemory`'s draft contract is in GO.md, not yet in Lean. Next: append the four MLOAD cuts at the end of `vcPlan.cuts`.

## S34b-1 … S34b-6. S34 step 2, irreducible probe (S34Irreducible; 2026-11-30, branch `s34b`)

### S34b-1. Contingency S34: contracts counted before the first cut point closes, lazily

- **Question:** `BAD` has 13 direct callees without a contract (plus allocator vtable calls inside
  them). Does "more than 10 new draft contracts before its first cut point closes" stop the probe?
- **Options:** (a) draft all 13 first, contingency fires, stop at contracts, class unsampled;
  (b) draft only the contracts the cut points being proved need (multi-entry region first, as the
  step says), count those.
- **Choice:** (b). The region needs 4 new drafts (`HmPutKA`, `HmGopCS`, `HmGopU`, `HmIdxA`;
  `memset` and `memcpy` exist); 4 ≤ 10, the contingency does not fire.
- **Rule:** "Anything else": fewer trusted lines (4 drafted assumptions instead of 13).
- **Evidence:** `map/map.json` `f_800cbb74.calls` (region calls `BAD+0x26d0`…`BAD+0x28b0`).
- **What changed / undo:** nothing to undo; re-reading as (a) means stopping at the contracts.

### S34b-2. `BAD`'s contract is machine-only (footprint), not a model of the BAL tracker

- **Question:** what does `Post` state? **Options:** a model of the recorded changes (needs an
  abstract hash-map semantics in every callee contract) or the footprint (`Returns`, memory outside
  stack ∪ `self` ∪ (arena ∖ `evm_state` memory) unchanged, some `Heap`).
- **Choice:** footprint (`Fn/BaDetect/Spec.lean`); meaning level `machine-only`.
- **Rule:** strongest statement provable inside the stage's stop rule ($6 per cut point).
- **Undo:** strengthen `Post` and the four drafts; record in `STATEMENTS.md`.

### S34b-3. Seven hand-placed cuts and an epilogue join inside the region

- **Question:** the executor needs region bases for the stride-0xc0/0x70 slots and for pointers
  loaded from memory. **Choice:** cuts at `BAD+0x262c, 0x26e8, 0x275c, 0x278c, 0x27e4, 0x2884,
  0x28a4` beside S17's 14 region cut points, plus S17's `BAD+0x28f4` (epilogue join).
- **Rule:** smaller scope (no executor change). **Evidence:** `Fn/BaDetect/Runs.lean` header.
- **Undo:** delete the seven pcs from `cutPcs` and the plan.

### S34b-4. Callee bounds are constants (`hmBound = 2^80`)

- **Choice:** every hash-map callee is bounded by `2^80` (capacity ≤ 2^31, probe loops bounded
  by capacity), so budgets stay linear (`PA`, `PS`, `Ri`). **Rule:** cheaper. **Undo:** tighter
  bounds in `Contracts.lean`.

### S34b-5. Image and names extended

- **Choice:** `tools/gen_image.sh` adds `BAD`'s code and rodata `0x80115680:32` (KECCAK_EMPTY),
  `0x8010fdb0:8` (the `/100` magic); `tools/zmap/namespaces.json` registers `BAD`, `HmPutKA`,
  `HmGopCS`, `HmGopU`, `HmIdxA`. Regenerated `Image/{Gen,Expected}.lean`, `Image/Names.lean`,
  `Test/AddrGen.lean`. **Rule:** required for `addr%` (rule 19) and the executor. **Undo:** revert
  the two tool files and regenerate.

### S34b-6. Probe stopped at the request budget, before the checkpoint

- **Question:** continue to 40 cut points? **Choice:** stop (run's request budget); report the
  measured state and cost; precise hand-off in `LOG.md`. **Rule:** a gate not reached is reported
  with its measured value. **Undo:** continue from the hand-off.

## D54. Dispatch-table rodata split into 32-byte segments (2026-11-30, merge of s34c/s34b)

- **Question:** after merging S34's interpreter image (one 2048-byte rodata segment at `0x80113d20`), `decide` over image rodata hit "maximum recursion depth" in `F1/Spec`, `F3/Spec`, `TX/Spec`, `Scratch/AllocNonVacuous`, `Test/Decode`, and `C10553/Plan` timed out; neither probe had run the full build.
- **Options:** drop the interpreter from the shared image; split the segment like every other rodata range (32 bytes each).
- **Choice:** split into 64 segments of 32 bytes in `tools/gen_image.sh`; regenerate. Same bytes (`check_image`: 0 mismatches). Also `decode_table_size` 34256 (both probes left it at 23799). **Rule:** fewer trusted lines, smaller scope.
- **Undo:** restore `0x80113d20:2048` and regenerate.

## D55. Rule 24's 32-byte limit and the four older rodata ranges (2026-11-30)

- **Question:** `gen_image.py` does not split rodata; four ranges above 32 bytes predate rule 24 (`0x80114fb8:80`, `0x80110050:40`, `0x80110418:40`, `0x801103f0:40`) and never caused a failure.
- **Options:** split them now (changes segments every existing proof was built against); allow them by name.
- **Choice:** listed as `legacy_rodata` in `map/image_sensitive.json`; `tools/imagecheck.py` refuses any other range above 32 bytes. **Rule:** fewer trusted lines changed. **Undo:** empty the list and split the ranges.

## D56. `F6/Spec` non-vacuity stops evaluating the image (rule 26)

- **Question:** after the image grew, `F6.pre_nonvacuous` timed out: its `decide +kernel` goals evaluated `witness.mem`, which looked up every address in the whole rodata list.
- **Choice:** `witnessMem` is a separate irreducible definition; `witnessMem_ram` proves (from `zesu_rodata_range`) that above `Layout.rodataHi` it is `witnessRam`, so the 600 RAM bytes are decided without the image; the proof is split into per-conjunct lemmas. Statement of `pre_nonvacuous` unchanged. **Rule:** rule 26. **Undo:** revert `Fn/F6/Spec.lean`.

## D57. `zesu_plan` gives each cut its own heartbeat budget (rule 26)

- **Question:** `C10553/Plan` (472 cuts) timed out at the default 200,000 heartbeats after the image grew; its source did not change. The whole command shared one budget across 472 leaf-list elaborations.
- **Options:** `set_option maxHeartbeats 400000` (within rule 2, but rule 26 asks for the evaluation fix); give each cut's leaf-list evaluation its own budget.
- **Choice:** `withCurrHeartbeats` around each cut's leaf-list evaluation in `Vc/Assemble.lean` `elabZesuPlan`; the limit per evaluation stays rule 2's default. `C10553/Plan` builds in 148 s. **Rule:** rule 26 (no limit raised). **Undo:** remove the wrapper.

## D-S34.5a–g. S34 step 5, forecast corrections (S34Forecast, 2026-11-30, branch `s34a`)

Code: `tools/zmap/metrics.py` (`ledgered`, `families`, `sampled_classes`, constants
`DUP_KEYS_REF`/`DUP_KEYS_REF_CUTS`/`REUSE_DISCOUNT_BELOW`/`SAMPLED_MIN_CLOSED_CUTS`, `forecast`
`copy_rates` and table `by_copy`, `reuse` on `families`, `compute` passes
`reviews.json` `distinct_keys`); tests `tools/zmap/tests/test_forecast_s34.py`. Undo for all:
revert those two files and the `distinct_keys` key of `map/reviews.json`, regenerate the map.

### D-S34.5a. Keccak-keyed sorts count as "may contain duplicates"

- **Question:** `__anon_8316` (`output.zig:152`, `:218`) and `__anon_11541` (`builder.zig:43`,
  callers with keys `keccak256(addr)`/`keccak256(slot)`, `output.zig:178`, `:239`) sort keccak
  images of distinct preimages: distinct or not?
- **Options:** (a) distinct (preimages are hash-map keys); (b) not established.
- **Choice:** (b), `distinct: false`. **Rule:** "a proof needs a precondition": add it only when
  every caller's source establishes it; distinct images need keccak collision-freeness, which no
  source line establishes and no proof can.
- **Evidence:** `map/reviews.json` `distinct_keys` `f_8005a564`, `f_8008baec`.
- **Changed:** both copies costed at the duplicate-key rate. **Undo:** set `distinct: true`.

### D-S34.5b. One copy, several source sites: the verdict must hold at every site

- **Question:** `__anon_7840` (`main.zig:237` distinct; `bal.zig:288` decoded BAL, no dedup) and
  `__anon_8211` (`main.zig:232`, `:285` distinct; `bal.zig:257` decoded BAL, no dedup) are each
  called from distinct and non-distinct sites (map call sites in `f_800308b0`).
- **Options:** (a) per site; (b) per copy, false if any site may sort duplicates.
- **Choice:** (b): the copy's code (and its cost) is shared. **Rule:** precondition rule ("never
  put into a shared … contract a precondition that one copy's caller fails").
- **Evidence:** `bal.zig:203-262`, `:268-293`, `block_validation.zig:181`; reviews records
  `f_80042f84`, `f_8004fd6c`. **Undo:** set `distinct: true` in those records.

### D-S34.5c. `__anon_12614` distinct (vacuously)

- **Question:** `emitBurnLogs` sorts `pending_burns`; can addresses repeat?
- **Choice:** distinct: the only append (`addPendingBurn`, `journal.zig:1033-1034`) has no caller
  in the pinned sources; the list is always empty and the sort is not reached (`:1058`).
  **Rule:** evidence order 2 (pinned source). **Evidence:** record `f_8009f348`. **Undo:** set
  `distinct: false`.

### D-S34.5d. Where the verdicts live

- **Options:** (a) `obligations` (used for copies whose contract carries the flag); (b) a new
  top-level `distinct_keys` keyed by copy. **Choice:** (b): none of the six has a contract, and
  `metrics.py` reads one flag per copy. **Rule:** "anything else": fewer trusted lines.

### D-S34.5e. Measured later-copy ratio: mean over proved later copies

- **Question:** which later copies measure a family's ratio, and how they combine.
- **Options:** (a) every ledgered later copy (the `reuse` table, including `__anon_9057` in proof
  at 0.33); (b) proved later copies only; aggregate: mean or max.
- **Choice:** (b), mean (dollars for the dollar rate, tokens for the token rate); a family under
  0.4 costs copies at first-copy rate x that mean. **Rule:** the plan's own list of measured
  ratios (`mem.rotate` 0.10, 0.04; `mergeInPlace` 0.94, 1.57, 1.45, plan "Status at revision 4")
  leaves out the unfinished 9057; an unfinished copy's partial cost is not a reuse ratio.
- **Changed:** `copy_rates` `later`. **Undo:** take `later` from `fs[1:]` unfiltered.

### D-S34.5f. Duplicate-key rate is per open cut point in both units

- **Question:** the headline unit is leaves; 377 counts cut points.
- **Choice:** cost = open cut points x (`__anon_10553` ledgered $ / 377), same value for p25/p50/p75
  (one measured copy). **Rule:** plan S34 step 5 states the rate per cut point; smaller scope.

### D-S34.5g. "Closed" in the sampled-class rule

- **Choice:** states `closed`, `closed+sail`, `closed+compliance` (`merge.CLOSED`), not
  `closed-on-assumptions`; otherwise at least 30 map cut points with `closed` and ledgered
  dollars > 0 for the function. **Rule:** literal plan text; smaller scope. **Undo:** use `PROVED`.

### D-S34.1a. Compressed forms in the Sail model (2026-11-30, S34 step 1)

- **Question:** keep the Sail model without `Zca`, or regenerate with it. **Choice:** regenerate.
  **Rule:** the model disagrees with the binary or the pinned sources. **Evidence:** generated
  `encdec_compressed_backwards` returned `C_ILLEGAL`; ELF `zkvm_abort` (`addr% zisk_host.zkvm_abort`)
  is compressed code; ZisK `riscv2zisk_context.rs:319-386`. **Changed:** `nix/proof.nix`,
  `sail-riscv-lean/` (generator output installed as in S12b), `Configured.misa` requires
  `misa.C`. **Undo:** drop `Zca`, regenerate, revert the `Rel.lean` hunk.

### D-S34.1b. Where compressed steps live

- **Options:** inside `step`, or a separate `stepC` after the service steps in `next`.
  **Choice:** `stepC`. **Rule:** "anything else": fewer trusted lines (the 55 `step` proofs stay).
  **Undo:** revert `Image.lean`, `Service.lean`.

### D-S34.1c. Reusing the 4-byte form proofs for compressed steps

- **Options:** duplicate the execute proofs of `addi slli add ld sd beq jalr` from `T s (pc-2)`,
  or generalise the shared simulation lemmas over the execute state `T s q`. **Choice:** generalise
  (`Fetched`, `sim_of_run`, `*_at`), the old names kept as specialisations. **Rule:** "anything
  else": fewer lines. **Undo:** revert `Forms/Common`, `Mem`, `Misaligned`, `Load`, `Store`.

### D-S34.1d. The `ecall` exit service

- **Question:** register the exit `ecall` as a service. **Choice:** not again: S19 registered it
  (`ziskExit`, svc_test check `exit`); only its fetch is widened to 2-aligned `pc`
  (`Svc.fetchAny`, ZisK `elf_extraction.rs:19-21`). `exit` re-run 100/100.

### D-S34.1e. `zkvm_abort` proof route and snapshot

- **Options:** the symbolic executor (no compressed support) or a hand proof over `next`.
  **Choice:** hand proof (`next_cStep`, `next_cStop`, six steps). Snapshot: emulator
  (`svc_test.py --snap-out`, check `fn-zkvm_abort`), the output window at the exit `ecall`;
  Unicorn's `snap.py` stops only at a return. **Rule:** smaller scope. Changing `svc_test.py`
  changed its blob, so the five other emulator sets were re-taken (only `svc_test_blob` differs,
  checked field by field). **Undo:** drop `Fn/Abort`, the check and the set; re-take the five.

### D-S34.1f. Blockers in `analyze.py`

- **Question:** do compressed forms stop being a blocker. **Choice:** no: `compressed` stays (the
  symbolic executor, used by every plan proof and the census, reads 4-aligned words); new kind
  `misaligned-32` for a 4-byte instruction at `pc ≡ 2 mod 4` other than the exit `ecall`
  (`zkvm_log`: three, not four as the S34Ecall handoff said; ELF). Census skips it.
  **Rule:** the model disagrees with the binary → record truthfully; smaller scope.

### D-S34.1g. Stop rule accounting

- **Choice:** the forms, model change and Sail proofs are infrastructure (ledger 905, 908); the
  `zkvm_abort` contract and proof were a small part of 908. **Rule:** plan S34 "a probe stops above
  $6 per cut point" applies to the probe's proof cost. **Undo:** count 905+908 against the one
  cut point.

### D-S34.1h. Namespace of `zisk_host.zkvm_abort`

- **Question:** `addr% zisk_host.zkvm_abort` (the ELF key) or `addr% zkvm_abort`. **Choice:**
  `zkvm_abort`: once `legacyFns` lists it, `zesu-status` reports `status_id` `zkvm_abort` and
  `zmap names gen` names it so (`names.ns_of`); the key form broke `zesu-status` after
  `make map`. `namespaces.json` maps the key to `zkvm_abort`. **Rule:** smaller scope.
  **Undo:** rename the legacy entry's id and the two `addr%` uses together.

## D58. `zmap names gen` is a no-op on a clean tree (S38.1)

- **Question:** jump tables were named by plan namespace only, so `interpreter.runDispatch__anon_13271.jt0` became `RD.jt0` once `RD`'s plan reached `zesu-status`, and a `make map` changed `Image/Names.lean` and broke `Fn/Interp/Spec.lean`; the build needed for `zesu-status` needed the names table first (a cycle).
- **Choice:** jump tables are named by the function's `addr%` namespace (`ns_of`: plan namespace, else the registered one in `namespaces.json`); `Fn/Interp/Spec.lean` uses `sym% RD.jt0`; `zmap names gen --check` writes nothing and fails on a difference; `make map` runs it instead of writing; `zmap check` fails on a stale names file. Only `RD.jt0` changed in the table. **Rule:** S38.1. **Undo:** revert `names.py`, `metrics.py`, the Makefile line, `Fn/Interp/Spec.lean`; regenerate.
## S33-1 … S33-n. S33 leaf-check chain and `__anon_9057` (S33LeafChain; 2026-11-30, branch `s33`; numbered `S33-k` because other stages add entries in parallel, renumber at merge)

### S33-1. The four rotate lemmas are tagged through `SliceIs`-headed restatements

- **Question:** plan S33 step 2 says tag `rev_short`, `revAt_zero`, `slice_next`, `slice_end`. The
  first two are equations between byte functions (head `Eq`), which `leaf_check` treats as
  arithmetic and never closes by a step lemma; the last two fix the finished swap's byte count as
  the element size `E`, which does not unify with `inner_step`'s `k + 1`.
- **Options:** (a) tag the four as they are (no leaf closes); (b) change their statements in
  `Model.lean`/`Cuts.lean` (every Rotate, MergeInPlace and SortBlock dependant rebuilds, 30 call
  sites); (c) four restatements with the slice as conclusion in a new module.
- **Choice:** (c) `Fn/Rotate/Steps.lean`: `slice_revAt_zero`, `slice_rev_short`, `slice_next_k`
  (byte count `k` with premise `k = E`), `slice_end_k`, each proved from the original.
- **Rule:** anything else: fewer trusted lines, cheaper. **Evidence:** `Fn/Rotate/Model.lean:44,96`,
  `Fn/Rotate/Cuts.lean:310,315`; census `s33/cen_R8330_*.jsonl`.
- **Undo:** delete `Fn/Rotate/Steps.lean` and its import in `C8330/Leaves.lean`; restore the 7
  hand leaves from `098d8eb7`.

### S33-2. `leaf_check` defers an arithmetic premise of a step lemma to its arithmetic stage

- **Question:** a step lemma's premise like `k = E` or `L / 2 = 0` holds by the leaf's register
  values, not by a hypothesis or `decide`; S25 failed the lemma then.
- **Options:** (a) keep failing (S33-1's lemmas never apply); (b) the premise becomes a goal of the
  arithmetic stage (step 3 of `leaf_check`: normalisation and `omega`), a decision procedure.
- **Choice:** (b), for relations and equations of numbers or words only; a premise with an
  undetermined variable still fails. **Rule:** rule 6 (decision procedure; no search added);
  otherwise the plan's step 2 is void. **Evidence:** `Vc/LeafCheck.lean` `deferrable`, `stepFor`;
  FreeF 29/32 before and after (`cen_FreeF_*.jsonl`).
- **Undo:** revert `Vc/LeafCheck.lean` to `098d8eb7`.

### S33-3. Two defects of S25's `leaf_check` fixed

- **Question:** (i) the step lemma's whole conclusion joined the known facts as one conjunction,
  so (contrary to its doc) its other conjuncts never closed later facts; (ii) the lemma's binders
  were opened with a reducing telescope, which unfolded a conclusion defined as a `∀` (`SliceIs`)
  into its body, so no `SliceIs` lemma could match.
- **Options:** fix / keep.
- **Choice:** fix: each conjunct joins the known facts; the telescope stops at the lemma's own
  binders (`getForallArity`). **Rule:** the tool disagrees with its stated behaviour: change it to
  agree. **Evidence:** traces in `s33/t1.lean`, `t3.lean`; S25 counts unchanged (FreeF 29, R8330 7
  at depth one before the new lemmas).
- **Undo:** revert `Vc/LeafCheck.lean`.

### S33-4. Depth two is the default; `leaf_check 1` stays available

- **Question:** contingency S33: depth one default if chaining is slower than 10 s per leaf.
- **Choice:** depth two default (`leaf_check`), `leaf_check n` for any depth (measurement and
  fallback). Measured below 10 s (LOG § S33). **Rule:** the plan's contingency, not triggered.
- **Undo:** `evalLeafCheck` → `leafCheck 1`.

### S33-5. Step 3 "before" is the S25 tactic at `098d8eb7`

- **Question:** what to compare "automatic leaves before and after" against for each plan whose
  assertions are forms (FreeF, R8330, B10553, B9057).
- **Choice:** `#lc_census` (scratch `s33/LcCensus.lean`) tries the tactic on every leaf of the plan
  in a fresh namespace: "before" with W's build of `098d8eb7`, "after" `leaf_check 1`/`leaf_check 2`
  with `Steps.lean` in scope; a leaf that hangs past the wall limit is skipped and counted failed.
  **Rule:** smaller scope than re-running `zesu_auto` with the hand proofs removed in the
  SortBlock plans (thousands of leaves, hours of rebuild).
- **Undo:** none needed (measurement only).

### S33-6. Placeholder cuts keep plan indices stable while five agents add forms

- **Question:** the in-place table required forms in `REACH` order, so 75 cuts could only be done
  one after another.
- **Options:** (a) one prover in order; (b) every `REACH` cut without a form is a placeholder
  `(ipX pc (SF cfg), [])` (assertion `False`, no leaves, no item; the leaves into it stay open), so
  indices never move and segments proceed in parallel.
- **Choice:** (b); the segments' forms in `tools/sortnet/ip9057_s1.py` … `_s5.py`, one owner each;
  the generator now writes S31 names (`B9057.cut_<off>`, `addr%`) and reproduces the committed
  files byte for byte. **Rule:** cheaper (smaller contexts per prover). A placeholder proves
  nothing: it has no cut lemma and no leaf theorem, and a leaf into it cannot be proved.
- **Undo:** revert `tools/sortnet/ip9057*.py` and regenerate.

### S33-7. Pair-loop forms carry `s11 = ptr`

- **Question (Seg1, Seg5):** the code after the pair loop's head/done/body reads `s11` (=
  `items.ptr`, kept since the pull-out) without reloading it, but `IpH9.regs` (`IpP3Forms.lean`)
  drops register 27, so leaves out of `0x8007030c`/`0x80070214` were unprovable.
- **Choice:** add `(27, ptr m)` to `IpH9.regs` for `.head`, `.done`, `.b0` and re-prove the leaves
  into them (Seg1 owns `IpP3Forms.lean`, `Ip1Leaves9/10.lean` for this). **Rule:** the model must
  say what the code keeps; smallest change. **Evidence:** `B9057+0x4ae8`, `B9057+0x7a08`
  (`add a0, s11, a0`). **Undo:** revert those files.


### S33-8. Three extra cuts at `0x80070fe4` (coordinator choice, S33LeafChain)

- **Question (Seg2):** the drop's `blockSwap` loop `B9057+0x578c` needs four start states (`a0 = 0`
  or `≥ 1` × `minA ≠`/`= blockA.start`); the executor has one state per cut. **Options:** one state
  (unprovable exits); alt cuts. **Choice:** alts 1–3 (`SD1`–`SD3`, `ALT_FORMS`), plan indices
  392–394, appended in a fixed order. **Rule:** strongest provable statement; indices never move
  (S33-6). **Evidence:** disassembly from `B9057+0x578c`. **Undo:** drop `ALT_FORMS` and the three
  rows in `ip9057.py`, regenerate.

### S33-9. `IpTable.lean` writes `addr%` (coordinator choice, S33LeafChain)

- **Question:** the generator wrote literal `ipX 0x…` rows; with a segment import the
  "Generated by" line moved past `names.is_generated`'s 6-line window and the hook rejected every
  regenerated table. **Options:** widen the window; emit `addr%`. **Choice:** emit `addr% B9057 +
  0x…`. **Rule:** rule 19; fewer trusted lines than a hook exception. **Evidence:**
  `tools/sortnet/ip9057.py`, Seg5 report. **Undo:** revert `a4ee7300`'s table hunk.

### S33-10. Optional cut-fact imports for `IpCuts.lean` (coordinator choice, S33LeafChain)

- **Question:** some cut facts import the plan, so they cannot live in a form module imported by
  `IpTable` (import cycle). **Options:** move facts into forms (cycle); a second import list.
  **Choice:** `CUT_IMPORTS` per segment, imported by `IpCuts.lean` only. **Rule:** smaller scope.
  **Evidence:** `ip9057_s*.py`. **Undo:** remove `CUT_IMPORTS` and merge the facts into the forms.

### S33-11. Rule-18 audit of `IpS3Leaves1.lean` (Seg3's Python string replace)

- **Question:** Seg3 changed `IpS3Leaves1.lean` once with a Python `str.replace` (rule 18 breach);
  is the committed content what was intended? **Options:** keep; rewrite with the edit tool.
  **Choice:** keep. **Rule:** "anything else": fewer trusted lines (the content is correct, so
  rewriting changes nothing). **Evidence:** the file has one commit (`288e19c8`, 275 lines, new
  file), so its diff is the whole file; read line by line against the stated edit ("add
  `exists_or` to simp lists, one `congr` fix"): `exists_or, exists_eq', exists_eq` appears only in
  the eight slot-membership `simp` calls of `leaf_65d4_0` (lines 264–271), each the same
  well-formed list; `congr 1` (line 86, `ev24`) and `congr 2` (line 254, `g23`) are the only
  `congr`s and close their goals; no duplicated, truncated or stray replacement elsewhere. The
  file builds on the integrated tree (`50268de8`) and contains no forbidden word. **What
  changed:** nothing. **Undo:** none needed.

### S33-12. Segment definitions in their own namespaces

- **Question:** with all five segments, `IpS2Forms.lean` and `IpS4Items.lean`/`IpS4Lib.lean`
  both define `C9057.ybs`, `yK`, `ye`, `yn`, `yb2s`, `yla`, `yll`, `SIx`, `envIx`, and
  `IpS4Leaves3.lean`'s `w_ne0` clashes with `Ip2Lib.w_ne0`. **Options:** rename every clashing
  name; a namespace per segment (as Seg3's `C9057.S3`). **Choice:** `C9057.S2` (`IpS2Forms`,
  `IpS2Cuts`), `C9057.S4` (`IpS4Items`, `IpS4Lib`, `IpS4Forms`, `IpS4Cuts`); leaf files `open`
  them; `ip9057_s2/s4.py` name `S2.cs2`, `S4.c4`, `S2.s2*_cut`, `S4.s4*_cut`; S4's leaf-local
  `w_ne0` renamed `w_bne0`. Item names (`B9057.*`) unchanged. **Rule:** fewer trusted lines (no
  statement changes). **Evidence:** the clash list (scan of `C9057/*.lean`). **Undo:** revert those
  hunks of `50268de8`.

### S33-13. `tools/wavebuild.py` taken from `exec-spike`

- **Question:** the full build is `python3 tools/wavebuild.py`, on `exec-spike` (`d9bc3b5b`) but
  not on `s33`. **Options:** locked `lake build` only; check the file out. **Choice:** check it out
  (byte-identical). **Rule:** smaller scope. **Undo:** none needed after merge.

### S33-14. Wave 2: six provers, then at most 3 at a time

- **Question:** how to spend the rest of the $300 step cap on ~135 open leaves. **Options:** one
  prover in order; shares by segment. **Choice:** six shares W1–W6 by segment and target (W4 also
  the two last forms), caps $20–30. After the account rate limit stopped all agents, resumed with
  at most 3 concurrent (Main's instruction); W2's cap cut to $18 to fit the step cap. **Rule:**
  cheaper (parallel shares reuse wave-1 patterns). **Evidence:** `zmap cost agents`. **Undo:** n/a.

### S33-15. Forms of `0x800701c4`/`0x80070208` (W4)

- **Options:** reuse segment 4's `S4` phases; a separate two-phase family. **Choice:** `W4.Ph` in
  `IpW4Forms.lean` over segment 4's item definitions (`YFin`/`YMx` at `ai`, `bi`; after `memcpy`
  `IpIt9 (j+1)` with `s11 = ptr`), budgets `bF9 + 200`/`bF9 + 100`. **Rule:** fewer trusted lines
  changed, smaller scope. **Undo:** drop the two `FORMS` entries in `ip9057_s1.py` and
  `IpW4Forms`, regenerate.

### S33-16. Slot 376 dropped from `S4` phases `i5`/`i6` (W4)

- **Question:** `i5`/`i6` required slot 376, but on the path `B9057+0x7390` → `+0x75e4` the code
  never stores it. **Options:** leave `7390_1` open; drop 376 there. **Choice:** drop. **Rule:** the
  model agrees with the binary. **Evidence:** slot 376 stored only at `B9057+0x74fc`, read only at
  `B9057+0x75d4` (`i4` path). **What changed:** `IpS4Forms` (`s4MI`, `S4.slots`); `leaf_759c_1`,
  `leaf_75c4_1` re-proved. **Undo:** revert; `7390_1` reopens.

### S33-17. `s11 = ptr` in `S4` phase `i6` (W4)

- **Question:** `7664_1` → `done` needs `s11 = items.ptr`. **Choice:** add `(27, ptr m)` to
  `S4.regs .i6`. **Rule:** the model says what the code keeps. **Evidence:** `s11` loaded from
  slot 248 at `B9057+0x75f0`, never written in the loop at `B9057+0x7664`. **What changed:**
  `IpS4Forms`; `leaf_75e4_0`, `leaf_7664_0` re-proved. **Undo:** revert; `7664_1` reopens.

### S33-18. Leaves needing forms outside the prover's ownership stay open (W3, W6)

- **Question:** `5cc4_0`, `621c_1`, `63f0_1` (→ `dc8`) need `blockB.end ≤ B.end` in `S2Drop`,
  `XRoll`, `XDrop`; `578c_a1_1`, `578c_a3_1` (→ `65d4`) are 51 budget units short (`bE2`'s `+128`
  against `S3.ih2`'s 2000); `578c_a1_3`, `578c_a3_3` (→ `6a0c`) need an alt `bs2` cut without the
  `mergeInternal` slots. **Options:** strengthen forms owned by others; leave open. **Choice:**
  leave open. **Rule:** the dispatch's form-ownership rule; stop rule. **Evidence:**
  `IpS2Forms.lean` (`bE2`), `IpS3Forms.lean` (`ih2`, `bs2`, `XDrop`), `IpRoll.lean` (`BlkB`).
  **Undo:** none (nothing changed).

### S33-19. No end theorems for `__anon_9057` at this stop

- **Question:** 19 leaves stay open, so `zesu_assemble B9057` cannot give `B9057.reach`.
  **Options:** add `zesu_assemble` now (only `reach_from (o : B9057.Open)`; needs a 9057
  `RunAliases` so assembly does not re-evaluate ~400 runs); stop. **Choice:** stop without
  assembly; `b9057_spec`/`_sail` and their guards wait for closure. **Rule:** stop rule; smaller
  scope. **Evidence:** the missing-item list (0 cuts, 19 leaves). **Undo:** n/a.

### S33-20. No third prover wave

- **Question:** about $55 of the cap remained after wave 2. **Options:** a third share on the 19
  leaves; stop. **Choice:** stop: the resumed coordinator session had no sub-agent tool, and 7 of
  the 19 need form changes across owners (S33-18). **Rule:** stop rule; cheaper. **Undo:** n/a.

### S33-21. `blockB.end ≤ B.end` carried through the drop (S33Last, 2026-11-30)

- **Question:** `5cc4_0`, `621c_1`, `63f0_1` enter `S2Roll` (`dc8`), which needs `x 8 ≤ e`; the drop's
  forms lose it (`BlkB`'s empty-`blockB` case leaves `x 8` free). **Options:** add the fact to
  `S2Drop`/`XRoll`/`XDrop` (positional, ~100 proof sites); add it as a separate form fact; leave
  open. **Choice:** a separate `"blockB"` fact: `S2.B8` (phases `f84`, `d0`–`d3`; `True` otherwise)
  in `s2F`, `xB8` in every `s3F` phase; `s2F_A8`/`s3F_A8` expose it, `s2F_A`/`s3F_A` unchanged,
  `s3F_of` takes it, `s2F_of`'s is an auto-param (`trivial`) outside the drop. **Rule:** the model
  says what the code keeps (`S2Roll` already states it); fewer trusted lines. **Evidence:**
  `IpS2Forms.lean` `S2Roll`, `IpRoll.lean` `BlkB`. **Changed:** `IpS2Forms`, `IpS3Forms`, 16 leaf
  files (constructor sites pass `h8`), new `IpXDc8` (`X8.xdrop_roll`, `X8.dc8_of`). **Undo:** revert
  `fe990895`'s hunks in those files.

### S33-22. `S3.ih2`'s constant 2000 → 1940

- **Question:** `578c_a1_1`/`a3_1` (227 steps into `ih2`) have `bE2`'s `2^11 + 128` spare, 51 short of
  `2000 + 227`. **Options:** raise `bE2`'s 128; lower `ih2`'s constant. **Choice:** lower to 1940:
  `ih2`'s only leaf (`65d4_0` → `im`, 1900) still closes; entries into `ih2` only get easier.
  **Rule:** anything else, smaller scope (one form constant, no leaf into `d*` re-proved).
  **Undo:** set 2000 back; `IpXIh2` reopens.

### S33-23. `S3.bs2` keeps the drop's slots only

- **Question:** `578c_a1_3`/`a3_3` reach `bs2` (`B9057+0x6a0c`) with `Y` empty and never store
  `mergeInternal`'s slots 40/48/56/168/176/360. **Options:** an alt `bs2` cut; drop those slots from
  `bs2`. **Choice:** drop them (`S3.slots .bs2 = pS ++ dS`): the `6a0c` runs read no frame slot
  (dump of `runIp72264_leaves`), its exits need only `pS ++ dS`. **Rule:** fewer trusted lines than an
  alt form and cut. **Changed:** `IpS3Forms`, `6648_5` (`W3.slots_dS`), `6a0c_0/1`. **Undo:** revert.

### S33-24. No `RunAliases`/assembly for `B9057` at this stop

- **Question:** 12 leaves stay open, so `zesu_assemble` gives only `reach_from`. Also 215 runs use
  `cutPcs`, which lacks 6 plan pcs (`netExtra`), so `run_stops`/`plan_stops` cannot alias them as
  for 10553 (needs the run generators to emit `netStops`). **Choice:** stop without; no sub-agent
  tool in this session (as S33-20). **Rule:** stop rule. **Undo:** n/a.

## S33-25. S33 ends with its stop report (coordinator, 2026-11-30)

- **Question:** step 4 is at about $262 of its $300 cap with 12 leaves open and `RunAliases` blocked (215 runs use a stop list missing 6 cut points; S33-24).
- **Options:** another sitting on the remaining ~$38; stop.
- **Choice:** stop. The remaining work (12 leaves at the observed ~$3.6 per closed cut point, plus regenerating four run families on `netStops` and assembly) does not fit in $38; a partial sitting would leave the same open items. **Rule:** S33 gate ("closed, or the stop report with what remains"); a gate's stop is recorded and the next stage starts.
- **What remains:** the 12 leaves listed in GO § S33 finish; run generators on `netStops`; `RunAliases`; `zesu_assemble B9057`; `b9057_spec`/`_sail` and guards.
- **Undo:** dispatch a sitting with a new cap.

## D-S38.3a–f. S38.3 build tool (S38Build, 2026-12-01, branch `s383`)

### D-S38.3a. Which peak a module is admitted with

- **Options:** S37's alone-run max RSS, its cgroup `memory.peak`, the wave-build sample, or the
  largest of them. **Choice:** the largest of alone max RSS, wave-build and parallel peaks; new
  measurements are `VmHWM` (max RSS). RSS counts shared `.olean` pages in every process, so the
  sum over-estimates (a 4-module build with 1.4 GiB RSS each ran inside a 0.5 GiB fence).
  Unmeasured modules: 6 GiB (S37: 602 of 634 below 6 GiB); Lake: 1 GiB. **Rule:** "anything
  else": smaller scope (no kills to diagnose). **Evidence:** `map/buildprofile/modules.json`,
  `BUILDPROFILE.md` § S37.4.3. **Undo:** `build.seed`, `DEFAULT_PEAK_GIB`, `LAKE_GIB`.

### D-S38.3b. How much memory a build asks for

- **Options:** a fixed grant; the grant of a chosen `N`; any grant between "largest module
  alone" and "every module at once (at most one per CPU)". **Choice:** the last, first come
  first served: earlier waiters' least needs are set aside before a later build is admitted, so
  a large build is not starved. A build whose largest module exceeds 150 GiB runs alone.
  **Rule:** plan S38.3 ("picks the largest N whose worst case fits the memory it is granted";
  "waits for memory, not for a lock"). **Undo:** `build.grant_of`, `build.request`.

### D-S38.3c. How the rebuild set is found

- **Options:** reproduce Lake's source hash (it is not Lean's `String.hash`; tried, no match),
  ask Lake (`--no-build` stops at the first stale job), or source mtime against the `.trace`
  plus a SHA-1 record of the last successful `build.py` build. **Choice:** the last. A file
  touched by a checkout but unchanged is fresh; an unrecorded newer file counts as changed (it
  can only lower `N`). **Rule:** "anything else": smaller scope. **Undo:** `build.stale`.

### D-S38.3d. A memory kill at `N=1`

- **Question:** "retry once with `N` halved" when `N` is already 1. **Choice:** no retry (the
  same run again); the event is recorded with `retry_threads: null` and the build fails.
  **Rule:** "anything else": cheaper. A Lake process killed by SIGKILL (rc −9/137) also counts as
  a memory kill: the scope can die before the first 0.5 s sample. **Undo:** `build.build_cmd`.

### D-S38.3e. `imagecheck.py` and `verify.sh`

- **Choice:** `imagecheck.py` builds the image-sensitive modules in one `build.py` run (it sizes
  `N`), not one by one under a 64 GiB fence; it reports the build's exit, not a line per module.
  `verify.sh`'s map-freshness check builds `zesu-status` with `build.py` before `lake exe` (which
  would otherwise build outside the ledger). `pack.py`/`prove_item.py`'s fenced `lake env lean`
  of one scratch file is a check, not a build of package modules, and is left as it is.
  **Rule:** rule 13 (builds only through `build.py`); smaller scope. **Undo:** revert the two
  files.

### D-S38.3f. `map/build.json` schema

- **Choice:** `zmap.build.v2`: one row per module (`module`, `file`, `wall_s`, `cpu_s`,
  `peak_gib`, `ok`, `source`, `commit`, `measured`, `threads`) and `events`; the latest
  measurement replaces the row, a failed module keeps the larger peak. The v1 rows of
  `buildstat.py` (2026-11-28, 116 modules) are replaced by S37's 885. `zmap metrics`' `build` group
  reads the new fields. **Rule:** plan S38.3 ("seed from S37"); smaller scope. **Undo:**
  `git checkout 2d53c3d2 -- map/build.json tools/zmap/metrics.py`.

## D-S38.2.2a–e. S38.2 item 2, `sym_run` in parallel (S38SymRun, 2026-12-01, branch `s38-hot2`)

### D-S38.2.2a. Which `Runs` files are split

- **Question:** "every `Runs` file" into run files of at most 120 s: also the 29 whose runs
  already take at most 120 s? **Options:** split all 45; split those above 120 s. **Choice:**
  `tools/splitruns.py` treats all 45 and splits a file only when its runs exceed 120 s (16
  files); a file at most 120 s would become one run file plus two import-only modules for no
  gain. Three files (`F4/Runs`, `F5/Runs`, `C9057/Runs`; 4, 5 and 54 s) define start states from
  earlier runs' leaves between their runs; the script leaves them as they are and fails if such
  a file exceeds 120 s. **Rule:** "anything else": smaller scope. **Evidence:**
  `map/runtimes.json`. **Undo:** `splitruns.py join` on the 16 files.

### D-S38.2.2b. Names

- **Choice:** `<P>Runs<S>.lean` → `<P>RunDefs<S>.lean` + `<P>Run<S>/R<k>.lean` (`Runs.lean` →
  `RunDefs.lean` + `Run/R1.lean` …, the plan's names; `IpRuns.lean` → `IpRunDefs.lean` +
  `IpRun/R<k>.lean`; `NetRuns8.lean` → `NetRunDefs8.lean` + `NetRun8/R<k>.lean`). `R<k>`, not
  `<k>`: a module name component cannot start with a digit. **Rule:** "anything else": smaller
  scope. **Undo:** `join`.

### D-S38.2.2c. Seconds of runs S37 did not time

- **Question:** S37's per-command times (`decltime/commands.tar.gz`) cover 10 of the 16 files,
  and of `C9057/Ip1Runs` (78 runs added by s33 after the profile) 29 of 107 runs. **Choice:** a
  run without its own time gets its module's measured time less the timed runs, shared
  equally (S37 module rows; s33's `user` time for `C9057/Ip1Runs`); after a split, the part
  modules' measured times replace the estimate (`times --lake-log`), and a part over 120 s is
  partitioned again. Parts are packed to at most 100 s by these numbers (20 s for import and
  estimate error); parts that fit in 120 s are kept, so new numbers do not churn files.
  **Rule:** "a fact marked unverified": read the data; "anything else": cheaper. **Undo:**
  edit `BUDGET`/`LIMIT` in `tools/splitruns.py`, `split`.

### D-S38.2.2d. Run files are rendered, and keep their source's classification

- **Choice:** `RunDefs` is the original file without its runs (byte-identical lines); run
  files and the new `Runs.lean` are rendered by the committed script and edited only via
  `join`/`split`. A run file says "generated by" in its first lines only when its source file
  did (sortnet outputs), so runs taken from hand-written files stay subject to `zmap names
  check` (rule 19). **Rule:** "anything else": fewer trusted lines (none change). **Undo:**
  `join`.

### D-S38.2.2e. No `zmap check` gate for the split

- **Choice:** `splitruns.py split --check` exists but is not added to `zmap check`: a new
  `Runs` file has no time in `map/runtimes.json` until `times` runs, which would fail other
  agents' checks (S38.5 adds files). A run file over budget is S38.8's per-module budget check
  on `map/build.json` to catch. **Rule:** "anything else": smaller scope. **Undo:**
  add the call to `zmap check`.

## D-S38.2.4a–e, D-S38.2.5a–b. S38.2 items 4 and 5: tables, snapshots, axiom guards (S38Tables, 2026-12-01, branch `s38-hot4`)

### D-S38.2.4a. How `Memset/Table.table_words` is split

- **Question:** "per segment of at most 256 words": what each part evaluates. **Options:** (1) the
  same `decide +kernel` over `zesuImage` on 4 ranges of 64 entries; (2) look up, once per block,
  the one code segment meeting the block's bytes (`segCheck`: `zesuImage.text.filter segHits`
  is a single segment) and check the block's words in that segment only, with a general lemma
  (`segCheck_spec`) that `zesuImage.word? pc` is that segment's word for every `pc` of the block.
  **Choice:** (2): blocks of 64, 64, 64, 61 entries in `fn_memset_p0` and 3 in `fn_memset_p1`
  (each at most 256 words); the `addi` decoding facts by one image-free `decide` over the 256
  entries; `table_words` (statement unchanged) combines them. Option (1) still scans the image
  for each of the 768 words. **Rule:** rule 26 (look up the one segment the proof needs); plan
  S38.2.4. **Evidence:** `Image/Gen.lean` (`fn_memset_p0` base `0x800e06f0`, 1,024 words;
  `fn_memset_p1` base `0x800e16f0`); S37 `Fn.Memset.Table` 41.4 GiB, `table_words` 229 s.
  **Undo:** `git checkout 0a441984 -- ZesuExec/Fn/Memset/Table.lean`.

### D-S38.2.4b. `table_words`' axioms

- **Question:** `table_words` depended on `[propext]`; the split proof (`omega`, `simp`, list
  lemmas) depends on `[propext, Classical.choice, Quot.sound]`. **Options:** keep the old list by
  avoiding those tactics, or accept it. **Choice:** accept: `table_words` is not an end theorem
  and has no guard; `memset_spec` and `memset_sail` already list all three, so no guarded list
  changes (checked: every `#guard_msgs` of the tree passes). **Rule:** rule 3 (only the three
  standard axioms); smaller scope. **Undo:** as D-S38.2.4a.

### D-S38.2.4c. Which `post_snapshot` theorems are "above 4 GiB"

- **Question:** S37 measured per-command memory for one `post_snapshot` (`Rotate.C10572`, 17 GiB).
  **Choice:** every module whose S37 peak is above 4 GiB and whose largest cost is a
  `post_snapshot`: `Rotate.C10572.Proof` (17.1 GiB), `Rotate.C12629.Proof` (7.3),
  `Rotate.C8330.Proof` (4.9), `SszRoot.Snap` (5.4; `Sparse.` and `Prog.post_snapshot`). Not
  changed: `AeLessThan.Proof`, `BaLessThan.Proof` and `MemSwap.C9080.Proof` (their peaks are the
  `zesu_assemble` command, item 3; `post_snapshot` 0.2 s there), `SortBlock.C10553.SnapCheck`
  (5.4 GiB, already one theorem per snapshot). **Rule:** "anything else": smaller scope.
  **Evidence:** `map/buildprofile/decls_top10.json`, `map/build.json`. **Undo:** revert the files
  of D-S38.2.4d.

### D-S38.2.4d. Where the per-snapshot theorems live

- **Choice:** the `Rotate` copies' `post_snapshot` moves out of `Proof.lean` into a new
  `C<k>/SnapCheck.lean` (the `MergeInPlace`/`SortBlock` layout): `snap<i>_ok` per snapshot,
  `post_snapshot` by `simp only [snaps, List.all_cons, …]`; same name and statement, so
  `zesu-status` still finds it; `ZesuExec.lean` imports the three files. `SszRoot` keeps its file:
  `Sparse.snap<i>_ok`/`Prog.snap<i>_ok` over `snaps[i]` and `all_of_getElem` (snapshots are one
  generated list, not named). Axioms unchanged: Rotate `[propext]`, SszRoot `[propext,
  Quot.sound]`. **Rule:** plan S38.2.4; S38.8 (checks off the proof chain). **Cost:** the
  `C10572/Proof.lean` edit rebuilds its 168-module cone once; later snapshot edits rebuild only
  `SnapCheck`. **Undo:** `git checkout 0a441984 -- ZesuExec/Fn/Rotate ZesuExec/Fn/SszRoot/Snap.lean
  ZesuExec.lean` and delete the three `SnapCheck.lean`.

### D-S38.2.4e. Branch above the 100-module merge limit

- **Question:** S38.8 splits a branch whose targeted check rebuilds more than 100 modules; the
  `Memset/Table.lean` edit alone rebuilds 223 (`build.py --cone`), the `Rotate/C10572/Proof.lean`
  edit 168. **Options:** skip the items, or land them as separate commits. **Choice:** one commit
  per item (Table; snapshots; axiom guards), each mergeable alone; neither file can be split
  further (the cones are their importers'). **Rule:** plan S38.2 names the items; "anything
  else": smaller scope. **Undo:** revert the commit.

### D-S38.2.5a. Which directory owns a guard

- **Choice:** the directory of the module declaring the theorem: a family copy's own directory
  (`Fn/Rotate/C8330/Axioms.lean`, `Fn/MergeInPlace/C9098/…`, `Fn/SortBlock/C10553/…`,
  `Fn/MemSwap/C9080/…`); a directory holding several functions keeps one file (`Fn/Alloc`,
  `Fn/Scratch`, `Fn/SszRoot`); `Compliance/<F>.lean` theorems go to `Fn/<F>/Axioms.lean`
  (`Compliance/DTFAgree.decode_rel` to `Fn/DTF`). The root `Axioms.lean` keeps 13 framework
  guards (`Sym`, `Sail`, `Vc`, `Fn/Preserve.svc_framed`). 145 guards moved to 30 files, text
  unchanged; each file imports only the modules declaring its theorems. The root `Axioms.lean`
  imports the 30 files (not `ZesuExec.lean`): `Test/Vc.lean` imports the root file and its
  `legacyFns` check and `zesu_auto Toy` need every function's modules, as before. **Rule:** plan
  S38.2.5; S38.5's per-function layout. **Undo:** `git checkout 0a441984 -- ZesuExec/Axioms.lean`
  and delete `ZesuExec/Fn/**/Axioms.lean`.

### D-S38.2.5b. Guards already inside function modules

- **Question:** 27 `#print axioms` guards sit in `Fn/*/Proof.lean`, `Compliance/*.lean`,
  `Sail/Axioms.lean`, `Test/*.lean`. **Choice:** left where they are: item 5 names the root file,
  and moving them edits modules with large cones (`F1/Proof.lean` …). **Rule:** smaller scope.
  **Undo:** —

## D-S38.3g–h. `build.py` fix: rebuild set, memory kill (S38Build, 2026-12-01, branch `s38-buildfix`)

### D-S38.3g. The rebuild set is Lake's own (replaces D-S38.3c)

- **Question:** how to see the modules Lake must rebuild because an import was rebuilt.
  **Options:** (a) the coordinator's proposal: a module is stale when its `.olean`/`.trace` is
  older than an import's; (b) records of import `.olean` hashes kept by `build.py`; (c) read
  Lake's `.trace` files and recompute Lake's hashes. **Choice:** (c). (a) fails in every
  worktree made by `tools/new_worktree.sh`: `cp -r` gives `.lake` files copy-order times, and
  in `wt-bfix` it counted 844 of 935 modules with no change. (b) cannot judge modules built
  before the records existed (it missed 4 of the 7 modules Lake reports). (c) matches
  `lake build --no-build` exactly here. **Rule:** evidence first (Lake's own record), then
  "anything else": fewer moving parts (no state file). **Evidence:** Lake
  `Build/Module.lean:441-475` (`importAllArts` = `mix nil olean`), `:282-305` (legacy
  transitive trace), `Build/Trace.lean:107,169-177`, `lean.h:1952` (`lean_uint64_mix_hash`).
  **Limit:** for files using the module system (`module` header) the artifact hash mixes four
  artifacts; their importers then count as stale (more rebuilt, never fewer).
  **Undo:** revert `tools/build.py` to `4a6aba31`.

### D-S38.3h. SIGTERM counts as a memory kill

- **Choice:** rc 143/−15 of the scope counts as a memory kill (retry at `N/2`, event recorded),
  beside the sampler's `oom_kill` count and rc 137/−9. `OOMPolicy` stays `stop`: the build fails
  fast and the retry starts sooner. A user's SIGTERM is also retried once (harmless).
  **Rule:** the coordinator's bug report; cheaper. **Undo:** `memory_killed`.

## D-S38.2.3a–f. S38.2 step 3, `zesu_assemble` memory (S38Assemble, 2026-12-01, branch `s38-hot3`)

### D-S38.2.3a. The unverified note on DTF

- **Question:** is "DTF's assembly fell from 41.8 to 2.4 GiB with `F.run_<pc>`" true, and do the
  six modules lack the run theorems? **Evidence:** `LOG.md` S2-runs (2026-11-27: 328 s, 41.8 GB,
  deterministic timeout without them; 11.2 s, 2.4 GB with them); `map/build.json` (S37 alone run)
  `Fn.DTF.Reach` 12.5 s, 2.58 GiB; `Fn/DTF/Vc.lean` states `DTF.run_<off>` for its 161 runs. None
  of `R9098`, `R11564`, `R10916`, `R7964`, `Ae` (A4980), `L5392` (BaLessThan) had a `run_` theorem.
  **Choice:** recorded as true for the six; applied (D-S38.2.3b). The "before" number of DTF was
  not re-measured (it needs the old engine path back). **Rule:** "a fact marked unverified".

### D-S38.2.3b. Where the run aliases go

- **Options:** after `zesu_plan` in `Vc.lean` (as DTF), or just before `zesu_assemble`.
  **Choice:** just before `zesu_assemble` (in `Leaves.lean` for the four `MergeInPlace` copies,
  `Proof.lean` for `Ae`, `L5392`, `Swap9080`): an edit there rebuilds only the assembling module.
  Each alias is `theorem F.run_<off> : <the sym_run statement> := <sym_run theorem>`.
  **Rule:** "anything else": smaller scope. **Undo:** delete the alias blocks.

### D-S38.2.3c. `mem.swap__anon_9080` (not in the plan's list)

- **Question:** `MemSwap/C9080/Proof` peaks at 11.7 GiB in `zesu_assemble` (DeclTime, 34.6 s), the
  same cause; fix it here? **Choice:** yes, same fix (target: every module at most 8 GiB). Its
  `sym_run` theorems use `cutPcs = [entry]` and the plan's stop list is `[entry, entry]` (two alt
  cuts at one pc), so the aliases go through `run_stops` with `plan_stops` by `decide +kernel` (two
  2-element lists). **Rule:** S38.2 target; smaller scope than leaving it to a later item.
  **Undo:** delete the block in `MemSwap/C9080/Proof.lean`.

### D-S38.2.3d. `SortBlock/C10553/Proof`: another cause, an engine change

- **Question:** `B10553` already has 462 run aliases; its assembly still peaks at 18.1 GiB (DeclTime,
  77.7 s). **Evidence (DeclTime and an instrumented copy of the command in a scratch file,
  `Elab.async false`):** with the 10 remaining runs given as `sym_run` theorems over the plan's
  stops the monolithic assembly is still 48 s; with every run equation and each of `vc_sound`'s four
  hypotheses a declaration of its own the kernel takes 21 s (run at `+0x0`), ≤ 6.5 s (each other
  run), 11.7 s (`hruns`), 6.8 s (`hpos`), 0.4 s (`hcut`), 11.3 s (`hleaf`), 0 s (`reach_from`) and the
  whole file peaks at 7.5 GiB. One declaration keeps every kernel cache of all of them live at once.
  **Options:** (1) `sym_run` the 10 runs over the plan's stops in `RunAliases` (52 s, 9.0 GiB peak,
  run checked twice); (2) `zesu_assemble` emits each missing run equation as `F.run_<off>` by
  `Eq.refl`, and `F.reach_runs`, `F.reach_pos`, `F.reach_cuts`, `F.reach_leaves` (the last two over
  `o : F.Open`), then `F.reach_from` from them. **Choice:** (2), in `Vc/Assemble.lean`; the
  statements of `F.reach_from` and `F.reach` are unchanged. It is an engine merge (S38.8: `Vc/*`;
  `build.py --cone ZesuExec/Vc/Assemble.lean`: 432 modules). `zesu_assemblew` (only `F1`, 2.2 GiB)
  is left as it is. **Rule:** plan S38.2 step 3 ("fix it in `Vc/Assemble*.lean`"); fewer trusted
  lines (elaborator code only; the kernel checks every declaration). **Undo:** revert the
  `elabZesuAssemble` hunk.

### D-S38.2.3e. `go_stops`, `run_stops`, `contains_eq` move into the engine

- **Question:** `MemSwap` needs the stop-list lemmas that `C10553/RunAliases.lean` defined locally.
  **Options:** a second copy in `MemSwap`, or one copy in the engine. **Choice:** `ZesuExec.Vc`
  in `Vc/Assemble.lean` (beside `runProof?`, inside the engine merge's cone; `Sym/Exec.lean` would
  rebuild every module); `tools/sortnet/runaliases.py` emits no local copy and opens
  `ZesuExec.Vc`. The generator matched only literal pcs (102 of 462 runs since S31); it now reads
  `addr% B10553 + 0x<off>` too and reproduces the committed file but for the moved lemmas.
  **Rule:** one convention, clean cutover. **Undo:** revert the three files.

### D-S38.2.3f. Statement baseline and measurement

- **Choice:** the before-hashes are the committed `map/status.json` of `0a441984` (`verify.sh`
  checks it equals `lake exe zesu-status` on a clean tree); a fresh `zesu-status` build waited over
  15 min for memory behind the CI full build. Peaks the `build.py` sampler missed (modules shorter
  than its period) were measured alone with `DeclTime` (`lake env lean --run DeclTime.lean`,
  fenced scope of 12 or 24 GiB): a check, not a package build (as D-S38.3e). **Rule:** "anything
  else": cheaper. **Undo:** none needed.

## D-S38.2.1a–h. `zesu_auto` out of the build (S38Auto, 2026-12-01, branch `s38-hot1`)

### D-S38.2.1a. Where the query runs for each plan

- **Question:** the environment `zesu_auto F` sees, now that no built module runs it.
  **Options:** the module that held it, unchanged (split files where it sat mid-file); or the
  position just before `zesu_assemble F`. **Choice:** the module that held it (the generated
  `Auto<k>.lean` import it, so they build beside the hand-written leaf modules, off the critical
  path). Where `zesu_auto` and `zesu_assemble` shared a file, `zesu_assemble` moved to the
  function's `Proof.lean` (`F1`, `F2`, `F6`, `R8330`: one line each; `Axioms.lean` already
  imports those `Proof.lean`) and `FreeF`'s three hand leaves moved from `FreeProof.lean` to the
  end of `FreeLeaves.lean` (the query imports `FreeLeaves` and `Vc/LeafCheck`). `F1`/`F2`/`F6`'s
  query now runs after their hand items instead of before; it closes the same items.
  **Rule:** "anything else": fewer trusted lines. **Evidence:** every stored query closes exactly
  the items `map/status.json` at `0a441984` lists as `auto` (B10553 186, FreeF 29, R8330 14, F1 10,
  TX 10, R7964/R9098/R10916/R11564 1 each, DTF/F2/F6/R10572/R12629 0). **Undo:** move the
  `zesu_assemble` lines back and change `imports` in `map/autoleaves.json`.

### D-S38.2.1b. Which tactic the query tries and which the generated text names

- **Question:** the plan's fixed text is `… := by leaf_auto`, but `zesu_auto` always proved
  leaves with `leaf_diag`. **Options:** write `leaf_auto`; query with `leaf_auto` (closes fewer
  items, the rest would need hand proofs); write `leaf_diag`. **Choice:** the query tries
  `leaf_diag` (as before; it names a failure's residual class, which `zmap merge` keeps) and the
  generated text names `leaf_diag`, the tactic the query checked; cuts keep `cut_auto`, call
  leaves `leafc_auto`. **Evidence:** with `leaf_auto` 182 of the 186 B10553 theorems failed to
  build (`Auto1.lean:12`, `leaf_5aac_0`: the cut's assertion is `False`, `try dsimp only at
  hA hc ⊢` closes the goal and `leaf_auto`'s next step `zesu_facts` fails on no goals, while
  `leaf_diag` runs `try (dsimp …; zesu_facts)`); R8330's 14 and the MergeInPlace leaves built
  with either. **Rule:** "the
  model disagrees" spirit (generate what was checked) and "anything else": fewer trusted lines (no
  change to `leaf_auto`, which hand proofs use). **Undo:** `genTac` in `Vc/Assemble*.lean`, then
  `zmap autoleaves --all`.

### D-S38.2.1c. Item names, statements, auto/manual

- **Choice:** the query prints each item's name (`cutItem`/`leafItem`, the names
  `zesu_assemble` takes) and its statement text (the text `zesu_assemble` checks by `isDefEq`),
  and the generator writes them verbatim. A theorem from a module named `Auto<digits>` counts as
  `auto` in `zesu_assemble`'s counts and in `zesu-status` (`autoModule`), so the auto/manual split
  of the map does not change. **Rule:** "anything else": fewer trusted lines (no attribute, no
  second registration). **Undo:** `autoModule` in `Vc/Assemble.lean`.

### D-S38.2.1d. What "stale" means in `zmap check`

- **Options:** rerun every query in `zmap check` (B10553 alone is 1,437 attempts); fail when the
  input fingerprint changed; check the generated text against the stored result and the stored
  items against `map/status.json`, and only warn on a changed fingerprint. **Choice:** the last.
  `zmap check` fails on a generated file that differs from the rendering of
  `map/autoleaves/<F>.json` or an unaccounted `Auto*.lean`, an `assemble` module that does not
  import `Auto` exactly when there is one, a plan whose items differ from the stored query's, an
  item the stored query closes that is `open` in the status, and any `zesu_auto` command in a
  module outside `ZesuExec/Test/`; a fingerprint change (any source in the query's import closure,
  e.g. `Image/Names.lean`) is a `WARN` naming `zmap autoleaves F --check`, which reruns the query.
  **Rule:** "anything else": cheaper (a fingerprint fail would fail every image change until
  ~30 min of queries rerun). **Undo:** move the fingerprint line in `autoleaves.failures` from
  `warns` to `fails`.

### D-S38.2.1e. Which plans

- **Choice:** the 14 plans whose module ran `zesu_auto`/`zesu_autow` (`map/autoleaves.json`),
  including the five whose query closes nothing (DTF, F2, F6, R10572, R12629: no generated file,
  the command just leaves the build). Not the three in-proof plans that never ran it (B9057, RD,
  BAD): their proof work is paused (S38 header); one config line adds a plan. **Rule:** rule 22
  (scope); smaller scope. **Undo:** add entries.

### D-S38.2.1f. Generated layout

- **Choice:** `Auto1.lean` … `Auto<k>.lean` (≤ 40 theorems, plan order) and `Auto.lean` importing
  them; the `assemble` module imports `Auto`, so a change in the count edits no hand-written
  file. The config holds `imports`, `open`, `options` (`maxRecDepth 4000` for B10553 from its file,
  `maxRecDepth 20000` for DTF and `maxHeartbeats 400000` for FreeF from the former
  `set_option … in zesu_auto`). Plans run in dependency order (TX's query imports FreeF's
  assembled proof). **Rule:** "anything else": fewer trusted lines. **Undo:** `render`.

### D-S38.2.1g. Residuals

- **Choice:** the build records no `zesu_auto` attempt, so `zesu-status` has no residual for
  manual and open items; `zmap merge` fills them from the stored queries
  (`autoleaves.fill_residuals`) so the cost model's residual classes stay. **Rule:** "anything
  else": smaller scope (no Lean JSON reader). **Undo:** the line in `merge.go`.

### D-S38.2.1h. The query's attempt records

- **Question:** the query adds no theorem but still records each attempt in `zesuExt` (as
  `zesu_auto` did; the census reads them), so a `zesu_assemble` later in the same file counts the
  items it closed `auto` (seen in `Test/VcAlt`: `2 auto, 5 manual`). **Options:** drop the
  records (restore the state after each item: one more engine edit, a third full rebuild of
  ~450 modules under memory contention); keep them. **Choice:** keep them; the tests state the
  counts; no built module outside `ZesuExec/Test/` may run the query (`zmap check`). **Rule:**
  "anything else": cheaper. **Undo:** `set saved` after each item in `autoQuery`.

## D-S38.4a–h. S38.4 framework (S38Frame, 2026-12-02, branch `s38-framework`)

### D-S38.4a. `Image.Sub` is semantic
- **Question:** define `Image.Sub a b` as "every segment of `a` occurs in `b`" or by what it gives.
- **Options:** (a) segment inclusion; (b) `next a m = some r → next b m = some r` and read-only
  bytes of `a` are bytes of `b`, with `Image.Sub.of_segs` / `of_check` proving it from segment
  inclusion (4-aligned code bases, no earlier overlapping segment of `b`).
- **Choice:** (b): `refl`/`trans` are immediate, and the `run`/`RunsIn`/`Spec` lemmas need exactly
  (b); segment inclusion alone does not give it (`next` falls through to service and compressed
  steps when a word is missing; `of_segs` proves the fall-through cannot differ).
- **Rule:** anything else: fewer trusted lines (no new trusted definition; `Image/Mono.lean` is
  proved). **Evidence:** `ZesuExec/Image/Mono.lean` (`Image.SegsIn.next`). **Undo:** none needed by callers; replace the structure.

### D-S38.4b. `addr%`/`sym%` are term elaborators over an environment extension
- **Question:** how `addr%` reads `zesu_fn` registrations "first" while `Image/Names.lean` stays.
- **Options:** (a) macros generated per registration (macros cannot read the environment);
  (b) term elaborators over `zesuAddrExt`, `Names.lean` registering its table as the fallback
  (`zesu_names_fallback`) instead of `macro_rules`.
- **Choice:** (b). Same numeral term as before (`AddrGen` `=ₛ` tests pass); not usable as a
  pattern (no pattern use exists). **Rule:** the plan's text (extension, read first). **Undo:** restore the `macro_rules` lines in `names.py`.

### D-S38.4c. Runs over a sub-image: `go_sound`/`goW_sound` take the evaluation image
- **Question:** how a plan over an arbitrary image uses runs evaluated over `F.image`.
- **Choice:** `go_sound`, `goW_sound`, `stepThen`, `stepW` take `ev` and `hev : ev.Sub img`;
  `run_sound`, `runWith_sound`, `vc_sound`, `vc_soundW` are their `ev = img` cases (statements
  unchanged); new `run_sound_of_sub`, `runWith_sound_of_sub`, `vc_sound_of`, `vc_soundW_of`.
  **Rule:** plan text (S38.4 step 2/3). **Undo:** revert `Sym/Sound.lean`, `Sym/Summary.lean`, `Vc/Sound*.lean`.

### D-S38.4d. `Image.RoRange` instance argument; `leaf_check` synthesizes instances
- **Question:** family lemmas over an arbitrary image need "read-only bytes are not RAM"
  (`zesu_rodata_range` held only for `zesuImage`).
- **Options:** (a) a hypothesis in every lemma (tactic scripts must thread it); (b) a class
  `Image.RoRange img`, instances generated per function image and for `zesuImage`; `leaf_check`
  synthesizes instance premises of step lemmas.
- **Choice:** (b). **Rule:** anything else: fewer lines changed. **Evidence:** `Vc/LeafCheck.lean`
  `stepFor`. **Undo:** revert those lines.

### D-S38.4e. `Fn/Common.lean` split into `Fn/Base.lean`
- **Choice:** `Fn/Base.lean` holds everything but `zesu_rodata_range` and imports no global
  image; `Fn/Common.lean` = Base + `Image/Gen` + `zesu_rodata_range` (+ `RoRange zesuImage`).
  `Fn/Stage`, `Fn/EmuSnap`, `Fn/Rotate/Model` import Base; `Fn/MergeInPlace/Spec` gains
  `import ZesuExec.Fn.Common` (it relied on it through `Rotate/Model`). **Rule:** S38.4 step 5
  (no global image under a converted function). **Undo:** point the three imports back to Common.

### D-S38.4f. `Pre` at `zesuImage` lives in `Final.lean`, written out
- **Question:** keep the end theorems' statement hashes while `Spec.lean` cannot import the
  global image. **Choice:** `Spec.lean` has `PreAt img`; `Final.lean` defines `Pre` with the old
  text (same elaborated value, so `spec`/`pre`/`post` hashes are equal), and the end theorem is
  `f_spec_of zesuImage image_sub`. The plans' `cuts` hashes of the converted plans change (their
  assertions are over `F.image`). **Rule:** Rule 7 / S38.5 (statements identical). **Undo:** revert the function's directory.

### D-S38.4g. `Final.lean` may import `Fn/Common` and modules of unconverted functions
- **Rule:** anything else: smaller scope (until the callees are converted, their end theorems
  live only in their proof modules). Enforced in `zmap check` (`gen.import_failures`).

### D-S38.4h. F1 not converted in S38.4
- **Question:** F1's plan takes callee contracts (`AllocContract`, F0) at an arbitrary image,
  so `F1.plan` must be a function of the image; `zesu_plan`/`zesu_assemble(w)`, `zmap
  autoleaves` and `zesu-status` accept only a closed plan.
- **Choice:** stop at the engine lemmas (`vc_soundW_of`, `runWith_sound_of_sub`) and the
  generated `Fn/F1/Addr.lean`, `Fn/F1/Image.lean` (with the vtable segment); the plan-binder
  tooling and F1 itself are the next item (`OPEN/convert/RECIPE.md`, last section). **Rule:**
  agent budget; a missed step is reported with what remains. **Undo:** n/a.

## D-S38.4i–r. Plans over a variable image; F1 converted (S38FrameF1, 2026-12-02, branch `s38-framework`)

### D-S38.4i. S38Frame's stop at `69962b23` (recorded for it)
- **Question:** at about 215 of its 300 requests, start the plan-binder tooling and the F1
  rewrite, or hand them off. **Options:** (a) begin, risking an uncommitted, unbuildable branch
  at the forced stop; (b) commit the building state (`69962b23`) and write a precise hand-off.
- **Choice:** (b). **Rule:** anything else: fewer trusted lines changed / smaller scope.
  **Evidence:** S38Frame's final message (its sections 1 and 2). **Undo:** none needed.

### D-S38.4j. Continue to the end in S38FrameF1 (not stop again)
- **Question:** convert F1 in this branch now, or stop after the tooling. **Options:** (a) the
  tooling only, F1 left for another item; (b) tooling, F1, recipe and the full check cycle.
- **Choice:** (b): the request budget sufficed, and S38.4 step 6 names F1 as a worked example
  of this branch; D-S38.4h is superseded. **Rule:** the plan text (S38.4 step 6). **Undo:** revert
  this commit.

### D-S38.4k. Plan binder: `zesu_plan F (x) over E`, `E` a constant, kept in `zesuPlanParamExt`
- **Choice:** the binder and the run image's constant name in a separate persistent extension
  (no new constructor in `zesuExt`'s `Entry`, so no match over it changes); `E` must elaborate to
  a constant. Items `∀ (x : ZesuExec.Image), …`, generated tactic `intro x; …`; cut points and
  leaves evaluated at `F.plan E`. **Rule:** anything else: fewer lines changed. **Evidence:**
  `Vc/Assemble.lean` (`PlanParam`, `elabPlanDef`, `withPlan`). **Undo:** revert `Vc/Assemble*.lean`.

### D-S38.4l. Run theorems of a plan over a variable image are stated at `E`, closed
- **Question:** the hand-off proposed `F.run_<off> : ∀ img, …` by `Eq.refl`. Measured: F1's
  `reach_from` with the runs checked at a free `img` hit the kernel's deterministic timeout
  (`Proof.lean`, 133 s); a closed run equation and its conversion to the `img` form check in
  0.27 s together (`/tmp/s38f1/R.lean`). **Choice:** `addRunThm` states each missing run equation
  at `F.plan E` (closed; the kernel's caches serve the evaluation), `runProof?` takes it at `img`
  by conversion; `zesu_assemblew` does this for plans over a variable image (closed plans keep
  the inline `Eq.refl`). F1's `Proof.lean` now builds in 2.1 s. **Rule:** rule 26 (stop the
  kernel evaluating with a free variable; no limit raised). **Undo:** revert `addRunThm` and its
  two callers.

### D-S38.4m. Tactic evaluation at the empty image; `P.F0` evaluated in `leafc_intro`/`call_intro`
- **Question:** `leaf_intro`, `leaf_diag`, `exit_intro`, `match_regs`, `sym_show` evaluate
  terms with `evalExpr`, which fails on a free image (`(kernel) declaration has free variables`);
  `decide` refuses goals with `(F.plan img).F0` in them. **Choice:** `closeImg` replaces local
  images by the empty image before evaluation (`evalImg`, `evalClosed`; the results enter goals
  only up to the kernel's definitional check); `closeF0` unfolds `LeafGoalC`/`CallGoal` once and
  evaluates `P.F0` when `P` has a free variable (closed plans unchanged). **Rule:** rule 6 (a
  proved-sound executor feature; names no address or contract). **Evidence:** `Vc/Tactics.lean`,
  `Vc/AssembleW.lean`. **Undo:** revert those functions.

### D-S38.4n. `Image.RoRange img` in F1's `Sig img` and in `f1_spec_of`
- **Question:** the join assertions need `RodataLoaded img` after the callees, which needs
  `img`'s read-only bytes below RAM (`Inv.ro`). **Options:** (a) a field `ro : img.RoRange` of
  `Sig img` and an instance argument of `f1_spec_of`; (b) the fact in every join assertion.
  **Choice:** (a): `f1_spec_of (img) [Image.RoRange img] (h : image.Sub img) (hF0 : F0.Contract
  img) : Contract img`; `Final.lean` discharges it with `Fn/Common`'s instance for `zesuImage`.
  **Rule:** anything else: fewer lines changed. **Undo:** revert `Fn/F1`.

### D-S38.4o. `AllocContract` and `Alloc.arenaB` moved into `Fn/Alloc/Spec.lean`
- **Question:** F1's `Spec.lean` needs `AllocContract`, its snapshot check `Alloc.arenaB`; `zmap
  check` lets a converted function import only another function's `Spec`, `Addr`, `Image`.
  **Options:** (a) import `Alloc/Contract` / `Alloc/Snap` (fails the check); (b) move the
  structure (with `heap_frame'`) and `arenaB` into `Alloc/Spec.lean`, names unchanged (hashes
  unchanged); `Alloc/Snap` imports `Alloc/Spec`. **Choice:** (b) (cone of `Alloc/Spec.lean` 165
  modules, an engine-branch rebuild). **Rule:** plan S38.5 layout (callers import the callee's
  `Spec.lean`). **Undo:** move them back.

### D-S38.4p. F0's `runWith` summary moved into `Fn/F1/Remap.lean`
- **Question:** `Fn/F0/Summary.lean` (`F0.summary`, `F0.callPost`) is a module of F0 other than
  its `Spec`; F1 is its only user. **Options:** (a) add `Summary` to the modules open to all
  callers in `zmap check`; (b) move it into F1 as `remapSummary`, `remapPost` (F1's `callees`
  hash changes, as its `cuts` hash does anyway). **Choice:** (b). **Rule:** anything else:
  smaller scope (no policy change). **Undo:** move the file back, restore the names.

### D-S38.4q. F1's generic contract names; `zesu_rodata_low` in `Final.lean`
- **Choice:** `Spec.lean`: `PreAt img A L items`, `PostAt img A L items`, `PostKeepAt img A L
  items` (`A : AllocContract img`), `Contract img` (`Spec` with `PreAt`/`PostKeepAt` for every
  allocator); `Final.lean`: `Pre`, `Post`, `PostKeep` written out with their old text,
  `f1_spec_keep`, `f1_spec`, `pre_nonvacuous` and `zesu_rodata_low` (used by DTF and TX). The
  callers `TX/Cuts`, `DTF/Cuts` import `F1.Final`. **Rule:** D-S38.4f (statements identical).
  **Undo:** revert `Fn/F1` and the two imports. The `cuts`/`callees` hashes of TX and DTF change
  (their assertions use F1's `Entry`/`Inv`/`AllocOut`, now `{img}`-generic); spec/pre/post do not.

### D-S38.4r. `zmap autoleaves` warnings for the other plans
- **Question:** the engine edits (`Vc/Assemble*`, `Vc/Tactics`) change every stored query's
  input fingerprint (`zmap check` warns, does not fail). **Choice:** re-run the F1 query only
  (its items changed); the others' items and statements are unchanged, their generated files
  still build. **Rule:** anything else: cheaper. **Undo:** n/a (run `zmap autoleaves --all`).

### MergeInPlace D-S38.5-MIP-a. Family library over any image
- **Choice:** `Spec.lean` (family) defines `PreAt c img`; `Cuts/Steps/Lemmas/Spill/Slice` take `{img}` (`[Image.RoRange img]` where rodata is told from RAM); `Common c img`. `Spec.lean` imports `Fn/Base` and `Rotate/Spec` (not `Rotate/Model`, which `zmap check` forbids). Cone of `MergeInPlace/Spec.lean` 459 → 465 (400 outside: SortBlock, Ae, Ba*, Interp, MemSwap import the shared library). **Rule:** S38.5 layout. **Undo:** revert the family files.

### MergeInPlace D-S38.5-MIP-b. `Words.lean`: five word lemmas copied from `Rotate/Cuts`
- **Question:** copies' leaf tactics used `Rotate.add_big/mul_big/add_neg'/wsub_mod/reg_of_lt` (`Rotate/Cuts`, forbidden import). **Options:** import (check fails); move to a shared module (outside scope); copy into `MergeInPlace/Words.lean`. **Choice:** copy. **Rule:** anything else: smaller scope. **Undo:** delete `Words.lean`, restore imports.

### MergeInPlace D-S38.5-MIP-c. `Pre` in `MergeInPlace/Final.lean` keeps its term
- `Pre`'s literals `11`, `12 : Fin 32` used `Spec.lean`'s aux proof `ptr._proof_1`; in `Final.lean` Lean made `Pre._proof_1` and the pre/spec hashes moved. Fix (as CvAe's D-S38.5-Ae-g): `attribute [local instance high] ptr._proof_1 in def Pre`. Hashes of R7964/R10916/R11564 spec/pre/post equal to 8cbbc61a. **Undo:** revert `Final.lean`.

### MergeInPlace D-S38.5-MIP-d. R9098 not converted; item marked converted
- **Question:** `zmap check` scans the whole family directory; C9098 (unconverted) fails it (16 lines: `Image/Names`, `Fn/Common`, `Rotate/Cuts`, `AeLessThan.Proof`), but `converted: false` removes `image_sub` the three Finals need. **Choice:** `converted: true` for R7964/R10916/R11564; R9098 conversion started after Ae landed (dd18f7f5) and handed off as a patch (`/home/cody/.cache/zesu-tmp/zmap/cvmip-c9098-wip.patch`: Ae Spec/Addr/Image cherry-pick, convert.json R9098 + Ae item, C9098 `FamCuts` over `img` with `Common` carrying `AeLessThan.Contract img`). Until R9098 converts, `zmap check` FAILs on C9098 files and this branch should merge after it. **Rule:** dispatch (R9098 waits for Ae). **Undo:** `converted: false` and drop the three Finals' `image_sub` use.
- **Resolved (CvMIP2, 2026-12-02):** R9098 converted (D-S38.5-MIP-e…i); `zmap check` PASS on the branch.

### MergeInPlace D-S38.5-MIP-e. `cv-ae` merged into `cv-mip`
- **Question:** the WIP patch carried only Ae's `Spec`/`Addr`/`Image`; on `cv-mip` Ae's old `Proof`, `Vc`, `Leaves` use `Pre`, which the new `Spec.lean` no longer defines, so the whole tree cannot build. **Options:** keep the cherry-pick (tree broken until both branches merge); copy Ae's other files; merge `cv-ae` (dd18f7f5). **Choice:** merge `dd18f7f5` (merge commit `c890aa2f`; conflicts only in `DECISIONS.md`, `Image/All.lean`, `convert.json`, union of both sides). **Rule:** anything else: fewer trusted lines (Ae's files exactly as reviewed on `cv-ae`). **Undo:** revert the merge (R9098 then needs Ae's files again).

### MergeInPlace D-S38.5-MIP-f. R9098's plan over `img`: the comparator's contract and `img.RoRange` in `Common`
- **Question:** R9098 calls Ae, whose contract over `img` (`AeLessThan.Contract img`) cannot hold over R9098's own `image` (Ae's code is not in it), and the cut lemmas need `img.RoRange` (rodata below RAM) for an arbitrary `img`. **Options:** ghost state `σ` carrying both (as F1's `Sig img`; every assertion and item changes shape); `Common c img` carrying both (σ stays `Machine`). **Choice:** `Common c img … ∧ AeLessThan.Contract img ∧ img.RoRange` (`Common.ro`), the entry assertion `PreAt cfg img m ∧ AeLessThan.Contract img ∧ img.RoRange`; `ltC img` has `Pre := PreAt img ∧ Contract img` and takes `spec` from it. `zesu_plan R9098 (img) over image := vcPlan img`; `m9098_spec_of (img) [RoRange img] (h : image.Sub img) (hae : AeLessThan.Contract img) : Contract img`; `Final.lean`: `m9098_spec := m9098_spec_of zesuImage image_sub (AeLessThan.ae_spec_of zesuImage AeLessThan.image_sub)`. **Rule:** S38.5 layout (callee contract as hypothesis); anything else: fewer lines. **Undo:** revert `C9098/`.

### MergeInPlace D-S38.5-MIP-g. `exit_at` / `exit_call` in `C9098/Lib.lean` in place of `exit_intro`
- **Question:** `exit_intro` (`Vc/Tactics.lean`) proves the exit cut's membership `i < P.cuts.length` by `decide`, which refuses a goal with a free variable; with the plan over `img` every hand leaf failed there ("Expected type must not contain free variables"). **Options:** change `exit_intro` (engine; rebuilds most of the tree; outside this item); two local macros (no `unsafe`) doing the same `refine` with the cut named (`exit_at xFv img`, `exit_call xFr img`) and membership by `simp [R9098.plan, vcPlan]`. **Choice:** the macros; 26 sites (targets read from the runs' leaf lists); the `ret` exit keeps `exit_intro`. **Rule:** anything else: smaller scope. **Undo:** an engine fix of `exit_intro` (e.g. `decide +revert` or `simp`), then `exit_intro` again at the 26 sites. **Engine note:** every hand-proved plan over a variable image with `Plan` items will hit this.

### MergeInPlace D-S38.5-MIP-h. R9098 `Pre` pinned to `Fam.lean`'s `low._proof_1`
- As D-S38.5-MIP-c: `Pre` (old text, `Final.lean`) with `attribute [local instance high] low._proof_1 in` (the first `Fin 32` literal of the old `Fam.lean` is in `low`). Spec/pre/post hashes of R9098 equal to 8cbbc61a (`zesu-status`). **Undo:** drop the line (the hashes move).

### MergeInPlace D-S38.5-MIP-i. Generated query record and root imports
- `zmap autoleaves R9098` rewrote `Auto1.lean` (committed) and `map/autoleaves/R9098.json` (not committed: the dispatch commits no regenerated map output but `convert.json` and `ledger.jsonl`; `zmap check` then WARNs that R9098's query inputs changed, as for the other copies). `ZesuExec.lean` imports the four copies' `Final.lean` (RECIPE step 7) in place of `Proof.lean`. **Rule:** dispatch; RECIPE. **Undo:** commit the JSON; restore the `Proof` imports.

## Ae: D-S38.5-Ae a–g. `main.buildAccessedEntries__struct_5732.lt` converted (CvAe, 2026-12-02, branch `cv-ae`)

### Ae: D-S38.5-Ae a. The `mergeInPlace` proof lemmas Ae used are restated in `Fn/AeLessThan/Lib.lean`
- **Question:** Ae's proof imported `Fn/MergeInPlace/Cuts`, `Spill` (and through them `Win`,
  `Steps`, `Lemmas`) for `ovL`, `match_ovL`, `keepsB`, `keeps_of`, `reg_at`, `FrameU64`,
  `init_entry`, `slotB`, `slot_of`, `inW_entry`, `mem_nowrite`, `lex_step`, `lex_prefix`,
  `init1_eval`, `byte_word_eq`, `byte_word_ult`; `zmap check` fails a converted function that imports
  a module of another function other than its `Spec`/`Addr`/`Image` (`tools/zmap/gen.py`
  `import_failures`, lines 328–374). **Options:** (a) keep the imports (check fails); (b) move the
  lemmas to a shared library or widen the check (files outside this item); (c) restate these 16
  (with the helpers `ovL_mem`, `FrameU64.keep`, `byteList_shift`; same statements and proofs,
  about 150 lines) in Ae's directory.
- **Choice:** (c). No trusted line is added (all are proved); the precedent is
  `Fn/Rotate/Cuts.lean`, which restates `keeps_of`/`reg_at`. **Rule:** anything else: fewer trusted
  lines, then smaller scope. **Evidence:** `Fn/AeLessThan/Lib.lean`. **Undo:** when the
  `mergeInPlace` library is open to other functions, delete `Lib.lean` and import it again.

### Ae: D-S38.5-Ae b. `lexLt` reached through `Fn/MergeInPlace/Spec.lean`
- **Question:** `Post` names `ZesuExec.Fn.MergeInPlace.lexLt` (`Fn/MergeInPlace/Model.lean`); the
  `post` hash covers the constant's name, so it cannot be restated; importing `Model` fails `zmap
  check`. **Options:** (a) import `Model` (check fails); (b) import `MergeInPlace/Spec.lean`, which
  imports `Model` and is open to every function. **Choice:** (b). `Ae/Spec.lean` still reaches
  `Fn/Common` and `Image/Gen` through it (as it did directly before) until the `mergeInPlace`
  family's `Spec.lean` is converted. **Rule:** S38.5 (statements identical) and the check.
  **Undo:** import whatever module holds `lexLt` once it is open.

### Ae: D-S38.5-Ae c. `Proof.lean` kept as `import Final` for `SortBlock/C9057/Callees.lean`
- **Question:** `C9057/Callees.lean` imports `AeLessThan.Proof` for `ae_spec` and `Pre`, which move
  to `Final.lean`; `build.py --cone` of `Callees.lean` is 186 modules, above the 100 a caller's
  import edit may rebuild. **Options:** (a) edit `Callees.lean` anyway; (b) leave it broken;
  (c) the proof over `image` in `ProofOf.lean`, and `Proof.lean` one import of `Final.lean`.
- **Choice:** (c). `C9098/Vc.lean` (cone 13) and `ZesuExec.lean` (cone 1) import `Final.lean`.
  **Rule:** the assignment's 100-module rule; anything else: smaller scope. **Undo:** when
  `C9057` is converted (it imports `Ae/Spec.lean`), delete `Proof.lean` and rename `ProofOf.lean`
  to `Proof.lean`.

### Ae: D-S38.5-Ae d. `C9098/FamCuts.lean` imports `AeLessThan.Final`
- **Question:** `FamCuts.lean` states `AeLessThan.Pre mh` (lines 952, 967) with only
  `AeLessThan.Spec` imported (through `C9098/Fam.lean`); `Pre` moved to `Final.lean` (D-S38.4f).
  **Choice:** one import line (`build.py --cone` 19 modules). **Rule:** D-S38.4f, the assignment
  (callers: import lines only). **Undo:** remove the line when C9098 states `PreAt`.

### Ae: D-S38.5-Ae e. `Leaves.lean` split in three
- **Choice:** `Leaves.lean` (macros, the 20 cut lemmas, the entry's and the epilogue's leaves,
  32 theorems), `LeavesB.lean` (byte cuts 2–10, 36), `LeavesC.lean` (byte cuts 11–19, 34): the file
  held 71 theorems, above S38.8's 40. **Rule:** S38.8 (split by cut point). **Undo:** join them.

### Ae: D-S38.5-Ae f. `post_snapshot` stays beside the proof (`ProofOf.lean`)
- **Choice:** where it was (old `Proof.lean`); it needs only `Snaps.lean`.
  **Rule:** anything else: fewer lines changed. **Undo:** move it.

### Ae: D-S38.5-Ae g. `Pre` in `Final.lean` takes the old auxiliary proof as a local instance
- **Question:** with the old text in `Final.lean`, `Pre`'s `pre` hash (and so `spec`) changed:
  the register literals `m.reg 10 : Fin 32` need `NeZero (31 + 1)`, which Lean abstracts as an
  auxiliary theorem per module; in the old `Spec.lean` it was `frame._proof_1` (made for
  `frame`, reused by `Pre`), in `Final.lean` a new `Pre._proof_1` (the only difference, by `#print`
  with `pp.all` of both). **Options:** (a) record a changed hash (not allowed); (b) write the
  instance terms out in `Pre`; (c) `attribute [local instance high] frame._proof_1 in def Pre`.
- **Choice:** (c): the text of `Pre` stays, the elaborated value is the old one (`pp.all`
  identical), `zesu-status` spec/pre/post equal to 8cbbc61a. **Rule:** S38.5 (statements
  identical); anything else: fewer lines. **Undo:** drop the attribute line (the hashes change).

## L5392: D-S38.5-L5392 a–d. `computeHash…lessThan` converted (CvL5392, 2026-12-02, branch `cv-l5392`)

### L5392 D-S38.5-L5392-a. The `mergeInPlace` proof lemmas restated in `Fn/BaLessThan/Lib.lean`
- **Question:** the proof imported `MergeInPlace/Cuts` and `Spill` (`ovL`, `match_ovL`, `keepsB`,
  `keeps_of`, `reg_at`, `FrameU64`, `init_entry`, `slotB`, `slot_of`, `inW_entry`, `mem_nowrite`,
  `lex_step`, `lex_prefix`, `init1_eval`, `byte_word_eq`, `byte_word_ult`); `zmap check` fails a
  converted function importing another function's module other than `Spec`/`Addr`/`Image`
  (`tools/zmap/gen.py` `import_failures`). **Options:** (a) keep the imports (check fails);
  (b) move them to a shared library (files outside this item); (c) restate them here.
- **Choice:** (c), the same text as `Fn/AeLessThan/Lib.lean` (D-S38.5-Ae a); `lexLt`,
  `lexLt_irrefl` through `MergeInPlace/Spec.lean` (open to all). No trusted line added.
  **Rule:** anything else: fewer trusted lines, then smaller scope. **Undo:** delete `Lib.lean`
  and import the library once it is open.

### L5392 D-S38.5-L5392-b. `Pre`'s register literals pinned to `Spec.lean`'s `frame._proof_1`
- **Question:** `Pre` with its old text in `Final.lean` elaborates `m.reg 10`, `m.reg 11` with a
  new auxiliary proof `Pre._proof_1` (before: `frame._proof_1`), so the `pre` and `spec` hashes
  changed (`9f40f1a2…` → `62d52948…`). **Options:** (a) accept (forbidden); (b) local notations
  `r10`, `r11` naming `frame._proof_1` explicitly (as `MergeInPlace/Final.lean`, CvMIP).
  **Choice:** (b); hashes back to `d93f6838907dc3de`/`9f40f1a26bf1a5f5`; `pre_iff : Pre m ↔
  PreAt zesuImage m := Iff.rfl`. **Rule:** S38.5 (statements identical). **Undo:** n/a.

### L5392 D-S38.5-L5392-c. `Leaves.lean` split in three
- **Choice:** `Leaves.lean` (macros, 20 cut lemmas, entry and epilogue leaves, 32 theorems),
  `LeavesB.lean` (byte cuts 2–10, 36), `LeavesC.lean` (byte cuts 11–19, 34): the file held 102
  theorems, above S38.8's 40. **Rule:** S38.8 (split by cut point). **Undo:** join them.

### L5392 D-S38.5-L5392-d. `SortBlock/C10553/Vc.lean` imports `BaLessThan.Final`
- **Question:** `l5392_spec` and `Pre` moved to `Final.lean`; `C10553/Vc.lean` imported
  `BaLessThan.Proof` (cone 225, above the 100 a caller's import edit may rebuild). **Options:**
  (a) keep `Proof.lean` as a one-line import of `Final.lean` (CvAe's route); (b) change the one
  import line. **Choice:** (b): the module is inside this branch's rebuild set (cone of
  `BaLessThan/Spec.lean`, 278, and of `Proof.lean`, 227, contain it), so the edit adds no
  rebuild; no shim module. `ZesuExec.lean` likewise. `post_snapshot` stays in `Proof.lean`.
  **Rule:** the assignment (caller import lines inside the rebuild set); fewer lines.
  **Undo:** revert the two import lines with the conversion.

### D-S38.5-Memmove-a. Memmove: `memmove_spec` not through `image_sub`
- **Question:** RECIPE step 6 writes `f_spec := f_spec_of zesuImage image_sub`; `Image.Sub.of_check`
  (hence `Memmove.image_sub`) depends on `Classical.choice`, and `memmove_spec` listed `[propext,
  Quot.sound]`. **Options:** (a) follow the recipe and change the guarded list; (b) prove the
  contract over any image from its four fetch facts (`Run.lean` `spec_of_fetch`) and close
  `memmove_spec` with those facts at `zesuImage` by kernel `decide` (as before the conversion),
  `memmove_spec_of` from `Spec.of_sub`. **Choice:** (b). **Rule:** assignment (axiom lists
  unchanged), plan rule 7. **Evidence:** `#print axioms` of `Image.Sub.of_check`,
  `Spec.of_sub` (root `Axioms.lean`). **Undo:** `memmove_spec := memmove_spec_of zesuImage
  image_sub` and update its guard.

### D-S38.5-Memmove-b. Memmove: `Proof.lean` forwards to `Final.lean`
- **Question:** `Fn/SortBlock/C10553/Plan.lean` (unconverted) imports `Memmove.Proof` for
  `memmove_spec`; switching its import to `Memmove.Final` is an edit whose cone is 174 modules
  (`build.py --cone`), over the 100 S38.8 allows outside the function's directory.
  **Options:** (a) edit the import anyway; (b) keep `Proof.lean` as `import
  ZesuExec.Fn.Memmove.Final` and put the image-generic proof in `Run.lean`. **Choice:** (b).
  **Rule:** S38.8 (no outside edit rebuilding more than 100 modules). **Undo:** when SortBlock is
  converted (or its import is switched), delete `Memmove/Proof.lean` and rename `Run.lean` to
  `Proof.lean` (update `Final.lean`, `ZesuExec.lean`).

## Memset: D-S38.5-Memset-a–c. `memset` converted (CvMemset, 2026-12-02, branch `cv-memset`)

### Memset D-S38.5-Memset-a. `Pre` stays in `Spec.lean`; no `PreAt`
- **Question:** RECIPE step 3 turns `Pre` into `PreAt img`; memset's `Pre` (return address
  aligned, destination empty or present RAM) mentions no image. **Options:** (a) `PreAt img :=`
  the same body, `Pre` restated in `Final.lean`; (b) keep `Pre` in `Spec.lean`, `Contract img :=
  Spec img entry bound Pre Post`. **Choice:** (b). **Rule:** anything else: fewer trusted lines.
  **Evidence:** `Fn/Memset/Spec.lean` `Pre`. **Undo:** add `PreAt` and move `Pre` to `Final.lean`.

### Memset D-S38.5-Memset-b. `nvMachine`, `pre_nonvacuous` moved from `Sail.lean` to `Final.lean`
- **Choice:** as RECIPE step 6 (`Final.lean` holds the witness); `Sail.lean` imports `Final.lean`.
  Names, statements and axiom lists unchanged. **Rule:** S38.5 layout. **Undo:** move them back.

### Memset D-S38.5-Memset-c. Callers' import lines with cones above 100
- **Question:** `memset_spec` moved to `Final.lean`, so `SortBlock/C10553/Ip1Lib.lean` (cone 175)
  and `SortBlock/C9057/Callees.lean` (cone 186) must import `Memset.Final` instead of
  `Memset.Proof`; the per-edit limit is 100 modules. **Options:** (a) leave them (they no longer
  build); (b) change the one import line. **Choice:** (b): both import `Memset.Proof`, whose cone
  (264) this conversion rebuilds anyway, so their cones are subsets and the branch's rebuild set
  does not grow (whole-tree build: 346 rebuilt). `BaDetect/Plan.lean` (cone 8) likewise.
  **Rule:** anything else: smaller scope. **Undo:** revert the three import lines with the
  conversion.

## Swap9080: D-S38.5-Swap9080 a–c. `mem.swap__anon_9080` converted (CvSwap9080, 2026-12-02, branch `cv-swap9080`)

### Swap9080 D-S38.5-Swap9080-a. The `mergeInPlace` proof lemmas restated in `Fn/MemSwap/C9080/Lib.lean`
- **Question:** the proof imported `MergeInPlace/Cuts`, `Steps`, `Lemmas`, `Bytes` (`ovL`,
  `match_ovL`, `keepsB`, `keeps_of`, `reg_at`, `inW_entry`, `mem_of_src`, `memSrc`); `zmap check`
  fails a converted function importing another function's module other than `Spec`/`Addr`/`Image`
  (`tools/zmap/gen.py` `import_failures`). **Options:** (a) keep the imports (check fails);
  (b) move them to a shared library (files outside this item); (c) restate them here.
- **Choice:** (c), as D-S38.5-L5392-a: the same statements and proofs (with `srcB`, `srcB_sound`,
  `memSrc_sound`, `byteList_getElem'`, `byteOf_byteList'`, `byteOf_sext`, `ovL_mem` they need).
  No trusted line added. **Rule:** anything else: fewer trusted lines, then smaller scope.
  **Undo:** delete `Lib.lean` and import the library once one is open to all.

### Swap9080 D-S38.5-Swap9080-b. `SortBlock/C9057/Callees.lean` imports `MemSwap.C9080.Final`
- **Question:** `swap9080_spec` and `Pre` moved to `Final.lean`; `C9057/Callees.lean` imported
  `MemSwap.C9080.Proof`. **Options:** (a) keep `Proof.lean` as a one-line import of `Final.lean`;
  (b) change the one import line. **Choice:** (b): `Callees.lean` is inside this branch's rebuild
  set (cone of `MemSwap/C9080/Proof.lean`, 191 before; of `Spec.lean`, 198), so the edit adds no
  rebuild; no shim module. **Rule:** the assignment (caller import lines inside the rebuild set);
  fewer lines. **Undo:** revert the import line with the conversion.

### Swap9080 D-S38.5-Swap9080-c. Lemmas generic in the image
- **Choice:** the frame, cut and return lemmas (`pre_frame` … `Q_post`, `ret_al`) take
  `{img : Image} (h : PreAt img m)` (they use no rodata fact) rather than `PreAt image`; the cuts
  and the plan are over `image`. **Rule:** anything else: smaller scope of later edits (a caller
  or a family copy can reuse them at any image). **Undo:** specialise `img` to `image`.

## SortBlock: D-S38.5-SortBlock a–i. `sort.block.block` family converted (CvSortBlock, CvSortBlock2, 2026-12-02, branch `cv-sortblock`)

### SortBlock D-S38.5-SortBlock-a. Both plans over one fixed image `imageC`
- **Question:** S38.5's layout has the plan over an arbitrary `img` with each callee's
  `Contract img` as a hypothesis. The engine's `exit_intro` (1,391 uses in the two copies) picks
  the exit's cut with `decide`, which does not evaluate a plan that mentions a variable image.
  **Options:** (a) plans over `img`, rewriting about 3,000 leaf statements and their proofs;
  (b) plans over the closed image `imageC` (`Fn/SortBlock/Ctx.lean`: both copies' code and the
  six callees'), with the callees' contracts over `imageC` in `Ctx`.
- **Choice:** (b). `b10553_spec_of (img) (h : imageC.Sub img) (hctx : Ctx) : Contract img`;
  `Final.lean` discharges `imageC_sub` and `ctx_holds` from the callees' `Final.lean`. The
  leaf statements are unchanged. **Rule:** anything else: fewer changed lines. **Evidence:**
  `Vc/Tactics.lean` `exit_intro`; `C10553/Proof.lean` `b10553_spec_of`. **Undo:** state the
  plans over `img` (`Sig img` as F1) and give `b10553_spec_of` the callees' `Contract img`.

### SortBlock D-S38.5-SortBlock-b. One context shared by both copies
- **Choice:** `imageC` and `Ctx` cover both copies' callees (`BaLessThan`, `AeLessThan`,
  `Rotate.C10572`, `Memmove`, `Memset`, `MemSwap.C9080`), so `C10553/Final.lean` also uses the
  `AeLessThan` and `Swap9080` results, which only `C9057` calls. **Rule:** anything else: fewer
  lines (one `Ctx`, one `ctx_holds`). **Undo:** split `Ctx` per copy.

### SortBlock D-S38.5-SortBlock-c. The end theorems keep the family `Pre`
- **Choice:** the copies' proof files keep `Pre cfg` through `abbrev Pre := PreI` in each
  copy's `Runs.lean` (`PreI`: the old conjuncts over `imageC`, `Ctx` last); the end theorems name
  `SortBlock.Pre` (old text, `Fn/SortBlock/Final.lean`). Measured: B10553 spec/pre/post
  `072f3db2f8549b44`/`78de45794af7f810`/`8d11026a115e832f`, unchanged. **Rule:** S38.5
  (statement hashes unchanged); fewer changed lines. **Undo:** write `PreI` at the 449 uses.

### SortBlock D-S38.5-SortBlock-d. Merged generated files
- **Choice:** the base merge kept `cv-mip`'s regenerated `map/` outputs and commits
  `map/autoleaves/R9098.json`, which `cv-mip` left uncommitted; without it `zmap gen`
  regenerates `C9098/Auto1.lean` in its old form. **Rule:** anything else: smaller scope.
  **Undo:** drop the file and rerun the R9098 query.

### SortBlock D-S38.5-SortBlock-e. The memmove and Ae forward modules removed
- **Choice:** `Fn/Memmove/Proof.lean` and the Ae `Proof.lean` forward modules (kept only for
  `SortBlock`'s imports) are deleted; `SortBlock` imports `Spec.lean`, the family `Final.lean`
  the callees' `Final.lean`. **Rule:** the assignment (forwards removed with this conversion).
  **Undo:** restore the two one-line modules.

### SortBlock D-S38.5-SortBlock-f. Copies of the Rotate and mergeInPlace proof lemmas
- **Question:** the copies used `Rotate/Cuts` and `MergeInPlace/{Spill,Steps,Bytes}`; `zmap
  check` fails a converted function importing another function's module other than
  `Spec`/`Addr`/`Image`. **Options:** (a) keep the imports (check fails); (b) a shared library
  outside this item; (c) restate the parts used. **Choice:** (c): `Fn/SortBlock/RotCuts.lean`
  (namespace `SortBlock.Rotate`) and `Slots.lean` (`SortBlock.MergeInPlace`), same statements
  and proofs, as D-S38.5-L5392-a and D-S38.5-Swap9080-a. The copies' 1,871 fully qualified uses
  `ZesuExec.Fn.Rotate.{reg_at,keeps_of,entryEnv_vars_lt}` (87 files) now read
  `SortBlock.Rotate.…`; edited with the edit tool, one call per file. No trusted line added.
  **Rule:** anything else: fewer trusted lines, then smaller scope. **Undo:** delete the two
  files and import a shared library once one exists.

### SortBlock D-S38.5-SortBlock-g. `Rotate.pre_hfit` restated as a `@[zesu_fact]` in `RotCuts.lean`
- **Question:** with `Rotate/Cuts` no longer imported, no `@[zesu_fact]` lemma was in scope of
  `C10553/Auto1`–`Auto5`, and their generated `leaf_diag` items failed (182 errors, "no goals"). The
  cause is in `leaf_diag`: its first stage is `try (dsimp only at hA hc ⊢; zesu_facts)`. On the
  unreachable cuts (assertion `False`, e.g. `B10553+0x5aac`) `dsimp` closes the goal; with a
  fact in scope `zesu_facts` then fails, `try` undoes both and the later stages close the goal;
  with none it succeeds on no goals and `leaf_diag` fails at its next `getMainGoal`. Measured
  on the base and on this branch with the same leaf (`zesuFacts` = `[Rotate.pre_hfit]` vs `[]`).
  **Options:** (a) fix `leaf_diag` (an engine change; rebuilds the whole tree, an engine merge);
  (b) rerun the `zesu_auto` query (the failing items would become manual); (c) restate
  `Rotate.pre_hfit` (with `pre_ram`, same statement and proof) as a `@[zesu_fact]` in
  `RotCuts.lean`, giving the copies the fact set they had before.
- **Choice:** (c). **Rule:** anything else: fewer changed lines, smaller scope. **Evidence:**
  `Vc/Tactics.lean` `evalLeafDiag`; `Vc/Facts.lean` `addFacts`; `RotCuts.lean` `pre_hfit`.
  **Undo:** fix `leaf_diag` so that a closed goal after its first stage counts as closed, then
  delete the restated fact. Open for the next build review: the engine defect in (a).

### SortBlock D-S38.5-SortBlock-h. Callee preconditions carry `Ctx`
- **Choice:** a leaf that enters a callee over `imageC` proves `callee.Pre ∧ Ctx`: the
  `memmoveC` call sites (`PwLeaves6` `0x3510`, `Ip3LeavesC`, `Ip3LeavesE`) give
  `⟨cpy_pre …, hpre.ctx⟩`; the comparator helpers built on `call_pre_gen` (which already
  returns `… ∧ Ctx`) lost a second `⟨?_, h.ctx⟩` (`Ip1LeavesB`, `Ip3LeavesB2`, `Ip3LeavesC`,
  `Ip4Lib`, `IpLeafLib`, `QwLeavesC`). Calls through `Callee.memcpy` keep `MemcpyPre`. **Rule:**
  follows from D-S38.5-SortBlock-a. **Undo:** with -a.

### SortBlock D-S38.5-SortBlock-i. `C9057/Runs.lean` imports `MemSwap/C9080/Addr.lean`
- **Question:** `zmap check`: `addr% Swap9080` in `C9057/Runs.lean` without importing its
  `Addr.lean` (it came through `Image/Names` before). **Choice:** add the one import (allowed
  by the S38.5 import rule). **Rule:** anything else: fewer lines. **Undo:** remove the line.

### SortBlock incidents (recorded, no decision)
- CvSortBlock: an edit-tool move with a relative path wrote `C10553/Final.lean` under
  `/home/cody/zesislar` for a moment; it was moved back and the directories it created removed.
- CvSortBlock's WIP commit `90477183` staged with `git add -A` restricted to explicit paths,
  against rule 4's wording; this branch's later commits stage explicit paths only.
