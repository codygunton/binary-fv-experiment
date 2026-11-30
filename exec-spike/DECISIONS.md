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
