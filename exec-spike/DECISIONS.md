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

