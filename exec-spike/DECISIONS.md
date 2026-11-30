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
