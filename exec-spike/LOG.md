# exec-spike log

Times local (2026-11-27). GNU time: `/usr/bin/time` is not installed on this host; every
`/usr/bin/time -v` of the plan runs as `/home/cody/.cache/zesu-tmp/exec-spike/gtime/bin/time -v`
(nixpkgs `time-1.10`).

## S0 — workspace and baseline
- Worktree `.worktrees/exec-spike`, branch `exec-spike` from `main` 38a3a14a.
- `nix build .#sailRiscvLean -o build/sail-riscv-lean`: ok (6 s).
- B0 `lake build BinaryFv`: ok, 91 jobs, wall 64.2 s, user 121.3 s, sys 41.0 s, peak RSS 1.83 GiB.
- `nix build -L .#sailRiscvLeanRegenerationCheck`: running (log `~/.cache/zesu-tmp/exec-spike/regen.log`).
- Package `exec-spike/` created (lakefile as in the plan); `sail-riscv-lean` = copy of `generated/sail-riscv-lean`.
- Interface files written and built: `ZesuExec/{Machine,Decode,Image,Service,Logic}.lean`
  (`lake build ZesuExec.Logic` ok). Deviation: `step` also requires `pc % 4 = 0` (Sail's fetch
  check without Zca); `Reaches.trans`, `Reaches.loop`, `memcpy_spec` proved.

## S2
- SnapDiff, 2026-11-27: S2 steps 4–5 (difftest, engine B). Gate part: **pass**, 45/45 `agree`.
  - `tools/snap.py` imports zesislar `origin/main` 1dd527a9b `tools/oblig/exec/run.py` (read-only
    worktree `~/.cache/zesu-tmp/exec-spike/zesislar-main`). Deviation from run.py: its bump-allocator
    hooks on `alloc/resize/remap/free` are removed, so Unicorn runs the real `alt_fl_alloc.alloc`,
    `remap` (F0) and `free` through the vtable; only the `memcpy` hook (ZisK service) stays. The
    initial list buffer is still placed by run.py's setup at `0xb0000000` (not by `alloc`).
  - Snapshot (`zesu-snap/1`, `test/snapshots/<Fn>/<id>.json`, 2.1 MB): entry `pc`, `x1..x31`,
    every byte of each 4 KiB page (clipped to rodata/input/RAM) the run reads or writes, plus
    memcpy src/dst, scratch word, argument ranges and ELF RAM data; exit `pc`, `x1..x31`, changed
    bytes, Unicorn instruction count. 16–32 KiB of memory per snapshot.
  - Inputs: F1 = zesislar's 15 `keysEnsureCapacity` rows (no-growth, growth from cap 0, growth
    with remap-null → alloc + memcpy + free) + 4 in `tools/snap_inputs/keysEnsureCapacity.json`
    (shrink request, grow to 200, byte-size overflow → OutOfMemory, 2^30 request refused by the
    real allocator → OutOfMemory). F2 = zesislar's 26 `decodeItem` rows (strings, lists,
    length-of-length 1–8, truncated/too-long errors, empty input).
  - `ZesuExec/Test/Difftest.lean`: compares pc, x1..x31, every entry byte (changed → exit value,
    else entry value) and transitions = Unicorn instruction count. Negative checks (mutated
    exit reg, exit byte, missing entry page, count) each print `DIFFER` and exit 1.
  - Measurements: `lake build zesu-difftest` 3.4 s wall, 925 MB peak RSS; snapshots 1.6 s for
    all 41 base inputs; 45 difftest runs 9.3 s wall total (~0.2 s each). F1 runs 29–187
    transitions, F2 15–75.
  - Next: `for f in test/snapshots/F{1,2}/*.json; do lake exe zesu-difftest --fn $(basename $(dirname $f)) --snap $f; done`.

## S4 — executor (coordinator)
- 2026-11-27: `Sym/{Types,Env,Smart,Exec,Tactic}.lean` written and built. Address forms: `lit` (rodata),
  `ptr r off`, `ptr r off + idx`, `ptr r off + (idx << k)`. Loads: fast path when the newest
  overlapping write (or `known` entry) has the same offset and width, else byte-by-byte `cat`.
  Symbolic `jalr` targets emit `Oblig.aligned t 4`.
- Measurement (S4 step 5, early): `sym_run` over F1 from entry, `cuts := []`, fuel 400: 8 leaves
  (3 `ret`, 5 `call`), whole file (elaboration + compiled eval + kernel `Eq.refl` check)
  1.20 s wall, 1.52 GB peak RSS. Within the 60 s / 8 GiB gate; no representation change needed.
- Next: `Sym/SmartLemmas.lean`, `Sym/Sound.lean` (`stepI_sound`, `run_sound`).
- 2026-11-27: `Sym/{SmartLemmas,MemLemmas,LoadStore,Sound}.lean` built. `run_sound` proved
  (`#print axioms`: propext, Classical.choice, Quot.sound). Deviations from the plan's statement:
  extra hypothesis `RodataLoaded img m` (needed for literal rodata loads) and extra conclusion
  `SameOutside (InWritable env S) m m'`; `Match` carries `regsLen : S.regs.length = 32`.
  `bv_decide` was removed (its proofs add `_native.bv_decide` axioms); bit-level proofs instead.
  Literal `jalr` targets also check `t < 2^64`.

## S1 — specialised Sail model (TrackT)
- 2026-11-27 01:45 TrackT: S0 gate confirmed (`regen.log`: "Generated source matches", EXIT 0).
  Scratch worktree `~/.cache/zesu-tmp/exec-spike/sail-riscv` (branch `zesu-spec`, pin 65ddde80).
- Patches `sail/01-profile-config.patch` (config keys) and `sail/02-specialise.patch` (10 hunks:
  C `pmpCheck`, `within_clint`, `within_sig`, `execute JALR`; R `within_htif_writable` (I3),
  `run_hart_active` landing pad ×2 (I5), `try_step` selector (I4), `translateAddr` (I1+I6),
  `dispatchInterrupt` (I2)). No hunk dropped. Deviations (see `sail/SPECIALISATION.md`): the
  landing-pad hunks are Class R under an extra invariant I5 `elp = NO_LP_EXPECTED` (the plan calls
  them C, but the stock body reads `elp`); `translateAddr` also needs I6 `mstatus.MPRV = 0`.
  `dtb_address` left unchanged (Lean generation does not validate the configuration).
- `nix/proof.nix`: `zesuSailRiscvRaw` (= `sailRiscvRegeneratedRaw.overrideAttrs` with `patches`),
  `zesuSailRiscvLean`, `zesuSailRiscvLeanRegenerationCheck`, exported via `proof.public`.
  `nix build -L .#zesuSailRiscvLean`: ok, 6 min 57 s wall. Result copied to `sail-riscv-lean`.
  `nix build -L .#zesuSailRiscvLeanRegenerationCheck`: "Generated source matches", EXIT 0.
- Effect in the generated Lean: `pmpCheck`, `dispatchInterrupt`, `within_clint`, `within_sig`,
  `within_htif_*`, `within_mmio_*` became pure functions; `translateAddr` reads no register.
- Three variants, `lake build LeanRV64DExecutable` in scratch packages (24 cores via `taskset`):

  | Variant | files | lines | wall | user | peak RSS | defs reachable / registers read (`tools/reach.py`, addi via `execute_ITYPE`) |
  |---|---|---|---|---|---|---|
  | stock (committed tree) | 111 | 54,283 | 66.1 s | 123.0 s | 1.83 GiB | 474 / 87 |
  | config patch only | 111 | 54,283 | 59.6 s | 113.9 s | 1.82 GiB | 474 / 87 |
  | both patches | 111 | 54,175 | 60.9 s | 115.1 s | 1.83 GiB | 331 / 76 |

  The configuration alone changes only inlined constants (same line count, same reach).
  `reach.py` counts textually, including the trap-handling paths of `try_step`.
- Gate S1: passed on the top rung (both patches). `sail/PROVENANCE.md`, `sail/SPECIALISATION.md`.
- Next: S3 step 1-2 (`tools/closure.py` copied 55 modules, no `BinaryFv.Zesu` import, no
  `native_decide`); repair against the specialised tree.
- 2026-11-27: `Test/Sym.lean` builds: all 32 `Instr` constructors (the plan's list of "33 forms"
  names 32 mnemonics) agree between `stepI` and `exec`; refusals of
  `csrrs`, store past end, odd halfword load hold (`decide +kernel`). Gate S4 met.
- 2026-11-27 TrackT2: configuration fixed so the model's own `config_is_valid` holds (it failed
  `check_mmu_config`, `check_mem_layout`, `check_misc_extension_dependencies`). `01-profile-config.patch`
  now also disables Ssccptr, Sscofpmf, Sscounterenw, Sstc, Sstvala, Svade, Svadu, Svinval,
  Svrsw60t59b, Svnapot, Ssnpm, Svpbmt, Svvptc (S-mode/Sv* dependants); input and ROM regions are
  IOMemory, not cacheable, not coherent (the validator requires MainMemory to be read-write); RAM is
  not cacheable (Ziccif requires cacheable coherent main memory to be executable). Attempt 1 also
  disabled Ziccif: that turns the 4-byte fetch into two 2-byte fetches and broke
  `bfv/.../Platform/Fetch.lean`; reverted in attempt 2 in favour of the non-cacheable RAM.
  Regeneration (`nix build .#zesuSailRiscvLean`, 408 s) changed only `PlatformConfig.lean`
  (`hartSupports`), `ValidateConfig.lean` and the root `sail_model_init` (region attributes);
  regeneration check passes. Repairs: `Rel.zesuPma` takes the memory type; `ModelInit.lean`
  re-copied (`modelInit_eq` by `rfl` holds). All 55 `bfv` modules, `ZesuExec.Sail.*` (incl. the
  `#guard_msgs` axioms check) and `ZesuExec.Fn.F{0,1,2}.Sail` build; rebuild of model + S3 59 s
  wall. Engine A now runs `init_model ""` (validator + reset); the zero-init of the 14 registers the
  Lean backend leaves absent is still needed (without it `init_model` throws `Unreachable`).
  Three-way `zesu-difftest`: 45/45 agree, `configuredB` on every initial state. Rung unchanged:
  both patches. PROVENANCE sha256 of `01-profile-config.patch` updated; SPECIALISATION lists keys.

## S5 — functions (coordinator)
- 2026-11-27: `Fn/Common.lean` (entry state/env, `entry_match`, `entry_wf`, `inWritable_entry`).
  F0 `f0_spec : Spec zesuImage 0x8004218c 9 Pre Post` proved; axioms standard; `Fn/F0/Proof`
  builds in ~1 s.
- 2026-11-27 ProveF2: F2 `rlp.decodeItem` proved. `f2_spec : Spec zesuImage 0x800d6960 75 Pre Post`;
  `#print axioms` = propext, Classical.choice, Quot.sound (`#guard_msgs` in `Fn/F2/Proof.lean`).
  Three `sym_run`s, cuts = the loop heads `0x800d6a24`, `0x800d6ac4`, fuel 100: entry 11 leaves
  (9 returns, 2 loop entries), each loop head 3 leaves (back edge, error, success); `run` never
  returned `none` (no unaligned access). Loops: invariant `Inv` (length bytes read `j` of `w`,
  accumulator = big-endian value), induction on `w - 1 - j` (`loop_reaches`), 5 instructions per
  back edge, at most 17 for the last trip; tight bound 23 + 7*5 + 17 = 75 (expected 75), so
  `Reaches.loop` (bound `(μ+1)*c`) was not used. Loop-head states are `entryState` with `var 32` =
  bytes read and `var 33` = caller `s0` (generic `entry_match_vars` in `Fn/F2/Lemmas.lean`).
  Clean `lake build ZesuExec.Fn.F2.Proof` (F2 modules only; dependencies built): 8.05 s wall,
  13.7 s user, peak RSS 1.96 GiB; `Proof.lean` alone 5.4 s. The three `sym_run`s alone (scratch
  file): 1.69 s wall, 1.58 GiB peak (bare import 0.68 s, 1.37 GiB). Lines: Spec 158, Regions 47,
  Proof 738, Lemmas 399. Non-vacuity `example : ∃ m, Pre m` (witness with input `[0x00]`).
  `STATEMENTS.md` `## F2` lists Pre/Post beside the Rocq definitions and 8 deliberate differences.
- 2026-11-27 ProveF2: F3 `rlp_decode.nextUint64` proved. `f3_spec : Spec zesuImage 0x800d6274 160
  Pre Post`, axioms standard (`#guard_msgs` in `Fn/F3/Proof.lean`). Uses `F2.f2_spec` for the
  decodeItem call (black box, `Reaches.preserve` + `Reaches.trans`). Three `sym_run`s, cuts =
  return point `0x800d62b8` and loop head `0x800d6318`: entry → call (1 leaf, 17 steps); return
  point (5 leaves: 3 error returns, empty payload, loop entry; ≤ 26 steps); loop (back edge 5,
  exit 20). The state after the call is not `S.override`: decodeItem writes its outcome inside
  F3's frame, which `after_call` forbids, so the return point and the loop head are fresh
  `entryState`s matched against machine-level invariants (`CallState`, `Inv`) through
  `F2.entry_match_vars`; the saved `ra, s0..s4` are `known` frame words (`var 33..38`). Bound
  17 + 75 + 13 + 7*5 + 20 = 160 (tight, payload of 8 bytes). Clean `lake build
  ZesuExec.Fn.F3.Proof` (F3 modules only): 7.35 s wall, 12.7 s user, peak RSS 1.76 GiB;
  `Proof.lean` 4.0 s. Lines: Spec 157, Regions 58, Proof 1057, Lemmas 148. Non-vacuity example
  (slice `{0xa0003000, 1}`, input `[0x00]`). `STATEMENTS.md` `## F3`: 9 deliberate differences.
  Next: F6 `decodeParentHeader`.
- 2026-11-27 ProveF2: F2/F3 switched to `Fn.zesu_rodata_range` after the image gained
  `0x80114fb8:80`, `0x801152b0:16`; `lake build ZesuExec.Fn.F3.Proof` passes (also rebuilds F2).
  F6 open, not started in Lean: findings and design in `OPEN/F6/plan.md` (all 20 call segments
  evaluate with the extended image; contract files and line ranges; F3-style fresh cut states per
  call because the callees write inside F6's frame; loops as in F3). Next: `Fn/F6/Spec.lean`
  (candidate walk over `F2.decode`, 80-byte result, scratch word, `headerFits` in `Pre`), then
  Regions/Proof per the plan; `lake build ZesuExec.Fn.F6.Proof`.

- 2026-11-27 F45: F4 `array_list.Aligned([32]u8,null).toOwnedSlice` and F5
  `array_list.Aligned(input.AccessListEntry,null).toOwnedSlice` proved.
  `f4_spec (A) L items : Spec zesuImage 0x800d677c 194 …`, `f5_spec … 0x800d6554 204 …`; axioms
  standard (`#guard_msgs`). Bounds equal the expected 194 / 204 (own 87 / 97 + remap 9 + alloc 53
  + memcpy 3 + free 42). One shared statement `ToOwned.Pre eb` / `ToOwned.Post eb empty`
  (`F4/Spec.lean`), shared regions (frame 96, result 24, header 24, allocator object 16) and
  generic lemmas (`F4/Lemmas.lean`: `Entry`, `Inv`, `alloc_step`, `free_step`, `copy_step`,
  `remap_step`, `success_post`, `oom_post`, `empty_post`); per function six `sym_run`s (entry 12
  leaves, after free(len 0) 4, after remap 3, after alloc 2, after memcpy 2, after free 1), `run`
  never returned `none` (no unaligned access). Infeasible leaves (ptr 0, length > capacity 0,
  length·eb overflow) closed from `Pre`. F5 = F4's proof text with `slli 5 + slli 3` / `mulhu 40`
  lemmas and its own addresses/budgets. Non-vacuity: `ToOwned.pre_satisfiable`
  (`F4/Witness.lean`), an `example` in each Proof. Clean build of the F4/F5 modules (deps
  built) `lake build ZesuExec.Fn.F4.Proof ZesuExec.Fn.F5.Proof`: 6.9 s wall, peak RSS 1.77 GB
  (Runs 3.2 s / 3.5 s, Lemmas 3.1 s, Proof 1.6 s / 1.7 s). Lines: F4 Spec 134, Regions 32,
  Runs 30, Lemmas 968, Witness 115, Proof 330; F5 Spec 26, Runs 31, Proof 338.
- 2026-11-27 F6: `f6_spec : Spec zesuImage 0x800d5cb8 2178 Pre Post`
  (`rlp_decode.decodeParentHeader`) proved; `#guard_msgs` axioms: `propext`, `Classical.choice`,
  `Quot.sound`. Callees `F2.f2_spec` (17 calls), `F3.f3_spec` (3), `memcpy_spec` (tail). Files
  `ZesuExec/Fn/F6/`: `Spec` 187 lines (`fieldWalk`/`walk` = the Rocq candidate walk over
  `F2.decode`, `headerFits`, `ResultOK`, `ErrorOK`, `Pre`, `Post`, non-vacuity `example`),
  `Regions` 90, `Runs` 35 (24 `sym_run`s: entry, 20 return points, 3 loop heads), `Lemmas` 1277
  (frame invariant `Fr`, cut environment `envC`, `Fr.of_leaf`, `dcall`/`ncall` = the callees as
  machine steps, outcome readers, `memcpy_exit`, `err_exit`, `succ_exit`, walk steps,
  `decode_fits`), `Proof` 1751 (one theorem per cut from `after18` back to `after0`, generic
  `loop_gen` for the three byte loops, `skip_req` for fields 0..7, `opt_skip` for 12..13,
  `f6_spec`). Bound 2178 = 423 own steps + 17 · 75 + 3 · 160 on the longest path (all 19 fields,
  8-byte integers). `lake build ZesuExec.Fn.F6.Proof` (deps built) passes; per module
  `lake env lean`: Spec 0.9 s, Regions 0.8 s, Runs 9.7 s, Lemmas 4.1 s, Proof 5.2 s; peak ≤ 1.8 GB.
  `OPEN/F6/plan.md` removed (resolved). `ZesuExec.lean` (root, not F6's) does not import F6 yet.

## Verification tools
- ImageCheck 2026-11-27: `tools/check_image.sh [Gen.lean] [ELF]` (item 9): parses every
  `Seg`/`RoSeg` in `ZesuExec/Image/Gen.lean`, compares each word with the encoding
  `llvm-objdump -d --start-address --stop-address` prints at that address (flags missing, extra
  and non-4-byte encodings) and each rodata byte with `.rodata` dumped by `llvm-objcopy
  --dump-section`. Result: 10 text segments, 1138 words matched; 1 rodata segment, 32 bytes
  matched; 0 mismatches; exit 0. A copy of Gen.lean with one word and one byte changed gives
  5 mismatches (the word occurs in 4 segments), exit 1.
- `tools/verify.sh [--build]`: items 2 (plan regex plus `bv_decide` outside backticks, `unsafe`
  only in `Sym/Tactic.lean`), 3 (plan file list, missing globs skipped; 18 files), 9; item 1
  only with `--build`. Result: 2 PASS, 3 PASS, 9 PASS; exit 0. The only `bv_decide` text in
  `ZesuExec bfv` is backticked prose in `bfv/BinaryFv/RiscV/Model/SailEnumAux.lean`.

## S3 — Sail link (TrackT, TrackT2)
- 2026-11-27 TrackT: step 1 `tools/closure.py` (55 modules, no `BinaryFv.Zesu`, no
  `native_decide`). Step 2 done: all 55 `bfv` modules build against the specialised tree
  (`/home/cody/.cache/zesu-tmp/exec-spike/bin/bfvbuild` EXIT 0); removed-feature premises
  (PMP, MMIO, landing pad, interrupts, waiting-hart selector) deleted, docstrings say
  "exec-spike repair:"; every `bv_decide` replaced (all 1981 theorems: standard axioms only).
- Step 3: `ZesuExec/Sail/Rel.lean` (`Configured` 12 fields incl. I1–I6, `configuredB` +
  `configuredB_sound`, `xreg`, `xreg_type`, `Rel`, `toSail`) checks with `lake env lean`.
  Deviations: `Rel.regs` reads through `cast (xreg_type i).symm` (`RegisterType (xreg i)` does
  not reduce for open `i`); `Rel.code` covers only words inside `.text` (needed so RAM stores
  preserve it).
- Step 5 measurement: the generic per-form statement works (no per-word fallback needed):
  `dec_<form>` over symbolic operand fields, ~0.2 s each, whole file 7 s. 23/33 proved;
  open: `dec_jal`, branches ×5, stores ×4 — only the final immediate-reassembly equality
  (`ofNat a ++ ofNat b … = ofNat (…)`) remains; goals in `OPEN/S3/decode_immediates.goals.txt`.
- Not started: `decode_sound` assembly, `Forms/sim_*`, `Step.lean`, `Run.lean`, engine A.
- Next: fix the append finisher in `dec_tac` (`simp` leaves the `+++` goal before `apply
  BitVec.eq_of_toNat_eq`; the standalone `simp only [toNat_append_add, toNat_ofNat]; omega`
  proof works), then `lake build ZesuExec.Sail.Decode`.
- 2026-11-27 coordinator: F1 `f1_spec (A : AllocAssumptions zesuImage) L items : Spec zesuImage
  0x800cb40c 197 (Pre A L items) (Post A L items)` proved (`#guard_msgs` axioms: standard).
  Seven `sym_run`s (entry, after remap, after alloc ×2, after memcpy ×2, after free); paths
  29 / 112 / 123 / 137 / 197 steps; bound 197 equals the plan's expected value. Infeasible leaves
  closed from conditions (growth below 2^32 never overflows). Helper modules: `Fn/Assumed.lean`
  (`AllocAssumptions`: abstract `Heap L m`, `Priv L`, `alloc_spec` 53, `free_spec` 42),
  `Fn/Stage.lean` (`after_call_ov`, `run_reaches'`, memcpy byte lemmas, `returns_leaf`),
  `Fn/Preserve.lean` (`Reaches.preserve`: presence and bytes below RAM survive every run).
  `lake build ZesuExec.Fn.F1.Proof` (deps built): 5.0 s wall, 1.81 GB peak. Lines: Spec 95,
  Regions 28, Runs 29, Proof 1310. Non-vacuity example for F1 still to add.
- 2026-11-27 TrackT2: `dec_tac` finisher fixed (`rw [toNat_append_add]` instead of `simp only`:
  the generated `+++` carries instance widths `1+8+1+10` that `simp` does not unify); all 32
  `dec_<form>` proved; `decode_sound` (`ZesuExec/Sail/Decode.lean`) by splitting `decodeNat` with
  `ite_imp` (`split at h` exceeds simp's step limit on the 32-way `if` chain).
- TrackT2: rung = S1 as built (both patches; no fallback). `ZesuExec/Sail/Forms/`: `Common.lean`
  (`sim_of_exec`: generic lift of an `execute` run from `T s pc` through `runHartActiveControlFlow`
  + `tryStepGenericRetires`; `sim_wreg`, `sim_fall`, `sim_ctl`; `rX_rg_run`/`wX_rg_run` for any
  `Fin 32`; PMA matching of the three profile regions), `Mem.lean` (byte lists, `loadPma`,
  `storePma`, `sim_store_of_exec`), `RegWrite.lean` (16 forms), `Branch.lean` (5), `Jump.lean`
  (jal, jalr), `Load.lean` (5), `Store.lean` (4). All 32 `Instr` constructors proved: no `Proved`
  restriction. `Step.lean` `sail_step_sim`; `Run.lean` `SailReaches`, `sail_reaches` (service case
  builds `sailMemcpy m s`); `Axioms.lean` `#guard_msgs` `#print axioms` = [propext,
  Classical.choice, Quot.sound] for `decode_sound`, `sail_step_sim`, `sail_reaches`.
  Fresh build of all `ZesuExec.Sail.*` (bfv cached): 22.3 s wall, 95 s CPU, 2.3 GB peak; slowest
  modules Decode 8.1 s, Forms.Common 8.2 s, the rest ≤ 1.3 s each.
- TrackT2 engine A (`ZesuExec/Test/DifftestSail.lean`, wired into `Difftest.lean`): the model's
  root module `LeanRV64DExecutable` declares the Sail simulator's `main` (clash with
  `zesu-difftest`'s), so `bfv/.../Model/{State,Abi}.lean` now import its 13 submodules, and
  `ZesuExec/Sail/ModelInit.lean` copies `sail_model_init` verbatim (`InitCheck.modelInit_eq : modelInit
  = sail_model_init () := rfl`). Initial state: `modelInit`, then zero for the 14 registers the
  Lean backend leaves absent (its `initialize_registers` is empty; the C emulator zeroes undefined
  registers), then the model's `reset ()`. `init_model` is not used: the model's own
  `config_is_valid` rejects the S1 profile configuration (`check_mmu_config`: Svrsw60t59b, Ssccptr,
  Svade, Svadu still enabled with S/Sv39 disabled; `check_mem_layout` (`check_pma_regions`);
  `check_misc_extension_dependencies`) — an S1 configuration issue, not fixed here.
  `configuredB` holds on every initial state. Result: `zesu-difftest` prints `agree … sail = machine
  = unicorn … configuredB` on all 19 F1 and 26 F2 snapshots (45/45; ≤ 0.95 s, 82 MB each).
  `OPEN/S3/decode_immediates.goals.txt` removed (resolved).
- Gate S3: PASS. Next: S6 (`Fn/<Id>/Sail.lean`) uses `sail_reaches` unrestricted.

## S6

- S6: step 2. `vendor/evm-sail-lean` (already tracked since e9fd6eea) is byte-identical to
  `W/generated/evm-sail-lean` (EVM-Sail d0e4aabd, `diff -r` empty). Its modules already
  `import Sail`; `nix/evm-sail.nix` only installs lean-sail 79b4d085 as the `Sail` package, and
  the package's `sail-riscv-lean/Sail{,/*}.lean` is byte-identical to that lean-sail source
  (`diff -q` per file), so no import rewrite is needed. `lake build Evm.Lib.Rlp.Decoding`
  (`rlp_decode_item`; Sail lib cached, 14 Evm modules): 16.7 s wall, 21.2 s user, 1.88 GB peak.
  `lake build Evm.Lib.Ssz.StatelessInput` (`decode_parent_header_fields`, 21 more modules):
  21.0 s wall, 30.7 s user, 3.24 GB peak. No fallback.
- S6: step 3, F2. `ZesuExec/Compliance/`: `SailRun.lean` (`SailRegs`, `hostOf`, run lemmas for
  `pure`/`throw`/`<$>`/`>>=` through `StateT HostState (EStateM …)`), `RlpItem.lean`
  (`uint64_width_eval`, `ref_hdr_eval`, `decode_item_eval`: `rlp_decode_item` in closed form
  `sailItem`), `KnownBugs.lean` (the 13 Rocq classes), `F2.lean` (`f2_candidate_agrees`,
  `f2_compliance`, `f2_compliance_sail`; `#guard_msgs` axioms standard three for all three).
  Candidate reused: `Fn.F2.decode`/`result40`. `lake build ZesuExec.Compliance.F2` passes;
  per-module `lake env lean`: SailRun 0.8 s, RlpItem 1.3 s, KnownBugs 0.4 s, F2 1.4 s, ≤ 1.6 GB.
  Lines: 52 + 148 + 58 + 265.
- S6: F3 not started: `Fn/F3/Proof.lean` has no `f3_spec` yet (`OPEN/S6/README.md`). F6 not
  attempted. `ZesuExec/Axioms.lean` not edited (not mine): guards live in `Compliance/F2.lean`.
- S6: F3. `ZesuExec/Compliance/RlpUint.lean` (`uint_canonical_short` = `uintCanon`,
  `uint_canonical_long`, `decode_uint64_eval`); `RlpItem.lean`'s width lemmas now take any slice
  offset. `ZesuExec/Compliance/F3.lean`: Sail side `sailNext` = `rlp_decode_item` then
  `rlp_decode_uint64`, advance by the field's full length (what
  `_rec_decode_parent_header_fields` does at fields 17/18); `f3_candidate_agrees` with
  `rlpUintNonCanonical` the only excusing class (wrap impossible: header ≤ 9, payload ≤ 8),
  `f3_compliance`, `f3_compliance_sail` (via `sail_reaches`, as `f3_sail`); `#guard_msgs` axioms
  standard three. Witnesses `82 00 01` (bug) and `82 01 00` (agree). `lake build
  ZesuExec.Compliance.F2 ZesuExec.Compliance.F3` passes; per module: RlpItem 1.4 s, RlpUint 1.7 s,
  F3 1.5 s, ≤ 1.6 GB. Lines: RlpUint 145, F3 310.
- S6: F6. `Compliance/RlpItem.lean`/`RlpUint.lean` generalised to cursors at any offset
  (`SliceAt hs o xs`; `uintCanon` now on the item's byte list). `Compliance/ParentHeaderSail.lean`:
  `decode_word_eval`, `decode_u256_eval`, `run_readReg`, `fields_eval` (`_rec_decode_parent_header_fields`
  = `fieldsSpec`, register `k_execution_profile` holding `prof`), `node_cursor_eval`, `parent_eval`
  (`parentAction` = `sailParent`). `Compliance/ParentHeaderAgree.lean`: candidate trace `scan`, the
  ten parent-header trigger classes, `stepOK`, `walk_agree`, `parent_agree`. `Compliance/F6.lean`:
  `f6_candidate_agrees`, `f6_compliance`, `f6_compliance_sail`; `#guard_msgs` standard three.
  Witness `c0` (missing field). `lake build ZesuExec.Compliance.F2 ZesuExec.Compliance.F3
  ZesuExec.Compliance.F6` passes; per module ParentHeaderSail 1.8 s, ParentHeaderAgree 1.7 s,
  F6 1.6 s, ≤ 1.7 GB. Lines: 395 + 566 + 163.

## Programme plan (ZESU_VERIFICATION_PROGRAMME_PLAN.md)

- S0 (2026-11-27): head 7a9e7da8 (no upstream configured; pull skipped). `lake build` 247 jobs, cached, 1 s; `tools/verify.sh` items 2, 3, 9 PASS. Gate S0 passed.
- S1 (2026-11-27): `tools/zmap/` (`elfread.py`, `analyze.py`, `hints.py`, `ledger.py`, `__main__.py`;
  `vendor/dwarf.py`, `vendor/inventory.py` copied unchanged from zesislar `tools/stock_zisk/`).
  `python3 -m zmap build` (from `tools/`) runs in 12 s (analysis 2 s, DWARF 8 s) and writes
  `map/static.json` (12.8 MB, compact JSON; addresses are integers). Census reproduced: 524 functions,
  278,372 instructions, 39,926 blocks; 504 indirect call sites (493 table-heuristic, 11 unresolved),
  193 other indirect jumps (18 resolved jump tables, 175 unresolved: 174 in
  `interpreter.runDispatch__anon_13271`, whose table base is built in the previous block, so the
  block-local rule does not apply; 1 in `memset`). Reachable from `_start` by direct and tail calls
  alone: 195 functions, 202,867 instructions (= plan census); with table candidates `target` = 206
  functions, 203,606 instructions; `maybe` 14; `other` 304. 4 function-pointer tables in `.rodata`
  (4, 4, 17, 4 slots). Hints: `code_dwarf` accepted the object (388 anchors), 32,591 of 39,926 blocks
  have a source hint, 26,503 an inlined-function name; `hints_error` null.
  Heuristic tests matched without changes: `txAccessList`'s three indirect calls (`0x8000033c`,
  `0x800003d0`, `0x80000428`, each `ld` from the allocator vtable at slots 2, 0, 3) have candidates
  `alt_fl_alloc.remap`/`alloc`/`free` among 4 each; `decodeTxFields`'s `jalr zero,0(a0)` at
  `0x80000584` loads from `0x80110050 + ((a2 & 0xff) << 3)` (auipc/addi base), 5 entries inside the
  function (`0x80000588 0x800005dc 0x8000069c 0x8000075c 0x8000081c`), the 6th word is outside.
  Two deviations from the literal S1 text, both recorded in the code: (1) `irreducible` is an edge to
  an earlier address that is not a back edge *and* lies on a cycle of the graph without back edges;
  the literal rule flagged 266 functions for layout jumps to lower addresses (e.g. `txAccessList`
  `0x80000368 -> 0x800002ec`); now 7 functions. (2) Calls to functions that never return (greatest
  fixpoint over the call graph; 12 functions, the Rust panic/`handle_error` family and `_start`) have
  no fall-through edge and their return sites are not cut points (`calls[].noreturn: true`); the
  fall-through after `panic_nounwind_fmt` in `rem_long` had made a false cycle. Path counts treat a
  resolved jump table as a leaf end (the executor's `jumpInd`). Extra fields: `jump_tables`,
  `noreturn` per function, `hints` (helper evidence) at top level, `tables[].kind` `fnptr`|`jump`.
  `python3 -m unittest discover -s tools/zmap/tests`: 15 tests OK (2.3 s; structural counts, loop
  heads `0x800000c4`/`0x8000018c`, `ensureTotalCapacity` 107/no loop/4 calls, `decodeItem` 2 loop heads,
  `_start` in target, heuristics, committed `static.json` agrees with a fresh build). Ledger
  `map/ledger.jsonl` created (S0 and S1 infra items). Gate S1 passed.
- S2 (2026-11-27): `ZesuExec/Vc/` `Types` (`Callee`, `Cut`, `Plan`, `Callee.memcpy` from
  `memcpy_spec`), `Goals` (`CutOK`, `ExitGoal`, `LeafGoal`), `Sound` (`vc_sound`, strong induction on
  the budget via `run_sound`, `RunsIn.trans`, callee `spec`; `AllL`/`idxQ`/`forall_mem_of_idx`),
  `Assemble` (`zesuExt`, `zesu_plan`, `zesu_auto`, `zesu_assemble`, placeholder tactics
  `leaf_auto`/`cut_auto` that `fail` until S4, extendable by `macro_rules`), `Legacy` (F0-F6 entries
  and theorem names), `Status` + `lean_exe «zesu-status»`. `Test/Vc.lean`: toy
  `li a0,3; L: addi; bnez a0,L; ret`, 2 cuts / 3 leaves; `zesu_auto` closes 0 of 5; all hand-proved
  gives `Toy.reach` (axioms standard three, guarded; used to derive a `Spec`); `Toy2` without leaf
  `80000004_1` gives `Toy2.Open` with exactly that field (`#guard_msgs` on `#print`), `reach_from`, no
  `reach`; legacy names checked to exist. `Axioms.lean`: `vc_sound` guarded, standard three.
  `tools/verify.sh` unsafe allowlist now also `ZesuExec/Vc/`. Deviations from the plan text:
  `ExitOk` for `.call` gives `pc = target`, so the call case of `LeafGoal` needs `m'.pc.toNat = k.entry`
  proved from it (kept as stated); `Plan.leaves`/`cuts` are looked up by evaluating the plan with
  compiled code (`evalExpr`), so a plan must be computable and its cut pcs distinct;
  fixed statements `F.cut_<pc> : CutOK F.plan F.plan.cuts[i]!`,
  `F.leaf_<pc>_<j> : LeafGoal F.plan F.plan.cuts[i]! (F.plan.leaves <pc>)[j]!` (checked by `isDefEq`
  before use); `hruns` is re-proved by kernel `Eq.refl` per cut (each run evaluated once more by the
  kernel, as `sym_run` does), `hpos` by kernel `decide`; `zesu-status` reads the extension entries
  of the imported `ZesuExec` environment (no `loadExts`), skips plans under `ZesuExec.Test`, emits
  `assembled`, integer `entry`/`target` (`target_sym` for symbolic exits), `steps` relative to the cut,
  and `names`; for plan functions `<f>_spec` etc. are looked up as `<fn lowercased>_spec` in `F`'s
  namespace or its parent. `lake build` 253 jobs OK; `tools/verify.sh` 2, 3, 9 PASS; `lake exe
  zesu-status | jq .` valid, F0-F6 `legacy: true` with spec/sail true, compliance true for F2, F3, F6.
  No elaborator fallback needed (no `gen-vc`). Gate S2 passed.
- S3 (2026-11-27): `tools/zmap/` `merge.py` (states by the plan's first-applies rule, leaf-to-CFG join by
  cut pc and exit target, ledger totals per function and kind with status ids such as `F1`/`TX`
  mapped to `f_<entry>`, `trust` list), `workqueue.py` (queue order of the plan; card and next action),
  commands `merge`, `queue`, `show`, `next`, `site`; `Makefile` target `map` (static rebuilt only when
  the ELF hash differs from `static.json`'s; status from `lake exe zesu-status` (S2, a0b9205e) into
  `map/status.json`; merge; queue; site). `map/reviews.json`: F1-F6 transcribed/unreviewed, F0
  draft/unreviewed (sources from STATEMENTS.md), assumed `alt_fl_alloc.alloc`/`free`, service `memcpy`.
  Page `W/tools/binary-regions-ui/map.html` (link added in `index.html`'s header): tabs Overview
  (treemap by state; area instructions / log10 leaves_estimate / open items; set filter; search),
  Function (CFG at precomputed x,y; cuts, loop heads, joins, call kinds, blocker sites, back and
  table edges, leaf arcs coloured auto/manual/open; card, leaves, source hints), Calls, Queue, Cost,
  Trust; data from `map-data.js` (`window.ZMAP`, `window.ZQUEUE`), opens from file://; opened from
  `tools/binary-regions-ui/` it loads `../../exec-spike/map/site/map-data.js`. `map/site/` is
  generated (gitignored); `map.json` (13 MB), `status.json`, `queue.json`, `QUEUE.md` committed.
  `tools/verify.sh` gains "map freshness": fails if `map.json` is missing or older than `static.json`
  or `status.json`, or `status.json` differs from the current `lake exe zesu-status` output.
  Gate: `make -C tools/zmap map` OK (3 s with lake cached); `tools/verify.sh` 2, 3, 9, map freshness
  PASS; headless Chromium on `file://…/map/site/map.html` (dump-dom and screenshots
  `/home/cody/.cache/zesu-tmp/zmap/overview.png`, `tx.png`): header text "524 functions ·
  closed+compliance 3 · closed+sail 4 · assumed 3 · blocked 318 · ready 18 · waiting 46 · out 132"
  (F2, F3, F6 closed+compliance; F0, F1, F4, F5 closed+sail); all six tabs render without page
  errors; `txAccessList` shows 53 blocks, 2 loop heads, 15 cuts, 11 joins. `zmap show f_800cb40c`
  prints F1's card (state closed+sail, legacy, f1_spec/f1_sail). `zmap next` head: 18 `ready`
  functions (bottom-up), then 44 blocker classes by target-set instructions. Note: `blocked` precedes
  `out` in the rule order, so 318 includes functions outside the target set. Unit tests 18 OK
  (merge/queue on the legacy fixture `tests/fixtures/status_legacy.json`, tests only). Gate S3 passed.
- S6-prep (2026-11-27, TX `rlp_decode.txAccessList`): `ZesuExec/Fn/TX/Spec.lean` transcribes
  `TxAccessListContract.v` with the reference decoder of `AccessListCandidate.v` (over `F2.decode`)
  and the domain of `TxAccessListMeaning.v`: `Params` (σ: input bytes, allocator live list), `Pre A
  g`, `OutcomeImage`, `Post A g`; the Sail half of the meaning is left to compliance (as F2).
  `decide` checks the decoder on `c0`, `80`, one entry with one key, a 19-byte address;
  `pre_nonvacuous` (input `c0`). Checked with `lake env lean ZesuExec/Fn/TX/Spec.lean` (clean, 1.5 s);
  `lake build ZesuExec.Fn.TX.Spec` not run: `ZesuExec/Sym/Tactic.lean` is modified (S4, uncommitted)
  and the build would rebuild it and everything after it under S4's build. Not imported in
  `ZesuExec.lean`. `STATEMENTS.md` section TX (8 differences), `map/reviews.json` TX
  transcribed/unreviewed, ledger `contract` item. `OPEN/TX/CUTS.md`: the 15 map cuts with segment
  exits and longest paths, regions per cut from the segment's own loads/stores, assertion content from
  the annotation rows (`loop-c4`, `loop-18c`, `join-*`, `return-d8`, `dead-3e0/344/2ec`), budgets
  (`32·len + 1130` at entry, `32·r + 1006` at `0xc4`, `10·kr + 1464 + 32·R` at `0x18c`, from the callee
  bounds and the map's longest segment paths), the image change S6 needs (only TX's 323 words; no new
  rodata). Finding: TX loads the address and key payloads from the input with `ld`/`lw` at
  `+0x130..+0x138` and `+0x1c4..+0x1d0` (unaligned for real inputs: zesislar's `one_entry_1_key` has
  the address at offset 4) and stores keys with `sd` into a keys buffer allocated with alignment 1
  (`+0x230..+0x23c`); the machine's loads/stores are aligned, so TX's runs need S5 probe 3 before S6
  step 5. Compliance check: `vendor/evm-sail-lean/Evm/Lib/Rlp/Codecs/Transactions.lean` has
  `decode_access_list` (l.180) and its entries/keys walkers, so no `compliance-spec-missing`.
  `tools/snap.py --fn TX` added: 16/16 zesislar inputs `returned` under Unicorn (real allocator);
  `zesu-difftest --fn TX` needs `Gen.TX` (image change), not wired.
- S4 (2026-11-27): `Sym/Pretty.lean` (ABI-name printers, depth-6 truncation, `Leaf.pp` against
  the cut state); `sym_run` log lines now carry the exit target and first condition. `Vc/SimpAttr`
  (`zesu_simp`), `Vc/Regions` (`Layout`, `Layout.apart`/`wf`/`inWritable_iff`/`sameOutside_frame`,
  `region_tac`), `Vc/Tactics` (`leaf_intro`, `cut_intro`, `sym_show`, `match_regs`, `leaf_norm`,
  `leaf_infeasible`, `exit_intro`, `field_auto`, `leaf_auto`/`cut_auto` as `macro_rules`).
  Deviations: `sym_show` lives in `Vc/Tactics.lean` (needs `unsafe` evaluation; allowlist kept);
  `zesu_auto` now rejects proofs containing `sorryAx` and runs tactics without error recovery (found
  while testing: a recovered error was recorded as `auto`). `Test/Auto.lean`: toy 5/5 auto,
  `Toy3.reach` axioms guarded; false leaf goals (reachable back edge asserted infeasible; wrong
  postcondition `Toy5`) fail under `fail_if_success`, `Toy5.Open` has exactly the false leaf;
  `region_tac` positive and wrong-layout tests; `sym_show` output guarded.
  `leaf_infeasible` at existing call sites: replaced where it closes the same goal — F3 `f3_conds`
  3 of 5 closing sites (kept: `Proof.lean` the `exfalso; f3_conds` at the second leaf of the
  `cases b` branch and the last `all_goals`; the 3 normalising uses stay); F6 `conds; exfalso; simp`
  8 of 14 closing sites (kept: 4 single-leaf sites, the `| none =>` site, one `all_goals try`);
  kept entirely: `f1_overflow` (2 sites; needs `g_or'`/`grown_srl59` rewriting of `|||` terms),
  `f4_infeasible`, `f5_infeasible` (derive facts inside the macro), and all `conds`/`iconds`
  normalising uses.
- S4 benchmark F2: `Fn/F2/Vc.lean` (the old `Proof.lean` renamed and converted: `loop_step` →
  `loop_leaves`, `f2_spec` body → `entry_leaves`, `loop_reaches` deleted), `Fn/F2/Proof.lean` derives
  `f2_spec` from `F2.reach` (22 lines). 3 cuts, 17 leaves, 20 items: auto 0, manual 20, open 0.
  Hand lines before 736 (Proof.lean), after 848 + 22 = 870 (+17 one-line leaf theorems + plan/cut
  definitions). `f2_spec`, `f2_sail`, F2 compliance unchanged and building.
- S4 benchmark F1 (fallback taken: conditional): `Fn/F1/Vc.lean` (561 lines): 5 cuts (entry, after
  remap/alloc/memcpy/free), 16 leaves, 21 items: auto 2 (two overflow leaves), manual 11 (entry and
  after-remap cut lemmas, entry leaves 0-4 and 7, after-remap leaves 0-2; `alloc_call` splits
  `alloc_step` for `ExitGoal`), open 8: the cut lemmas of the three join cuts and the 5 leaves of
  their runs. Join states are `genS` of the spike's two path states; their `CutOK` needs matching a
  path state against its `genS` (S5 probe 1), attempted twice in design, not proved. `F1.reach_from`
  assembles (axioms guarded); `f1_spec` keeps its spike proof; `Fn/F1/Runs.lean` and the old bodies
  are not deleted. Hand lines before 1309 + 29; after: unchanged + 561 conditional.
  `zesu-status`: F1, F2 now plan rows (legacy rows dropped for them, legacy theorem names kept).
  `lake build` 260 jobs OK; `tools/verify.sh` items 2, 3, 9 PASS; "map freshness" FAILS until
  `make -C tools/zmap map` is rerun (S3's step; `zesu-status` output changed). Gate S4: automation
  items done and tested; F2 converted; F1 conditional (fallback).
- S5 probe 3 (2026-11-27, branch `probe-unaligned`, worktree `~/.cache/zesu-tmp/zmap/wt-unaligned`):
  unaligned accesses. `Machine.load`/`Machine.store` drop natural alignment (the range must lie in
  one permitted interval, bytes present); `Sym`'s `cstCheck`, rodata and indexed loads drop their
  alignment checks (`cstCheck_spec`, `load_cst`, `load_idx` lose the alignment hypotheses);
  `run_sound` re-proved with its statement unchanged. Sail link: new
  `ZesuExec/Sail/Forms/Misaligned.lean` (no sorry): the profile has
  `plat_misaligned_access.load_store = none`, so `vmem_read_addr`/`vmem_write_addr` split a
  misaligned `2^k`-byte access into `2^k / 2^c` aligned pieces (`c` = trailing zeros of the
  address); `split_misaligned_run`, the loop lemmas `go_runs`/`go_runs_st` over
  `untilFuelM.go`, `vmem_read_addr_split_run` (the pieces assemble to the little-endian value),
  `vmem_read_any_run`, `vmem_write_addr_split_run` (memory after the pieces = the bytes of the
  value), `execute_STORE_misaligned_run`, `sim_store_of_exec'`. `sim_ld`, `sim_lw`, `sim_lhu`
  and `sim_sd`, `sim_sw`, `sim_sh` now cover both cases (aligned path unchanged); byte forms are
  always aligned. Stores to alignment-1 heap blocks (TX's keys buffer) are ordinary misaligned
  stores here. Gate: `lake build` 254 jobs OK, F0-F6 statements unchanged (proof edits only in
  `Fn/F1/Proof`, `F3/Lemmas`, `F4/Lemmas`, `F6/Lemmas`, `Preserve`: alignment arguments to
  `load_cst` dropped, unused alignment hypotheses kept as `_ha`), `Sym/Tactic.lean` untouched;
  `tools/verify.sh` all PASS; `zesu-difftest` 45/45 F1/F2 snapshots agree and, with TX in the
  image, 16/16 TX snapshots agree three ways (e.g. `one_entry_1_key`: the address payload `ld` at
  input offset 4). Test `odd_halfword_refused` replaced by `odd_halfword_accepted` and
  `halfword_past_end_refused`. Gate passed; no fallback (no `stepU`, no trust item). Image:
  `tools/gen_image.{sh,py}` add `rlp_decode.txAccessList` as `Gen.TX` (323 words; Expected table
  1249 -> 1572), `zesu-difftest` knows `--fn TX`, snapshots in `test/snapshots/TX/` (16).
  `STATEMENTS.md` notes the new meaning of `Machine.load`/`store`. 25 min.
- S7-prep (2026-11-27, branch `probe-unaligned`): DTF `rlp_decode.decodeTxFields`.
  `OPEN/DTF/BLOCKERS.md`: jump table `0x80000584` = `0x80110050 + 8·(tx_type & 0xff)`, five targets
  (types 0-4: `0x80000588 0x8000081c 0x8000069c 0x8000075c 0x800005dc`; the sixth word points
  outside), **no range check** — both callers (`decodeSingleTx`, `decodeTxItem`) reject
  `tx_type > 4`, so `Pre` carries `tx_type ≤ 4`; the 11 indirect calls are allocator vtable slots
  (alloc ×7 slot 0, remap ×2 slot 2, free ×2 slot 3); 24 misaligned sites (`to` and blob-hash copies
  from RLP payloads, odd result offsets `0x21 0xa9 0x109 0x111 0x119`), supported since probe 3.
  `ZesuExec/Fn/DTF/Spec.lean` (draft/unreviewed): reference decoder over `F2.decode` and
  `TX.candidate` (`StateT (List Byte) Option` parsers per field helper), `Pre`/`Post` with the
  `input.Transaction` layout from the debug object; `decide` on four inputs; `lake build
  ZesuExec.Fn.DTF.Spec` OK; open points in `STATEMENTS.md` § DTF (error disjunct unrestricted,
  unwritten bytes, `@intCast` truncation unchecked, heap shape, Sail agreement).
  `OPEN/DTF/CALLEES.md`: the only non-closed callee is TX (4 calls); all others closed or assumed.
  Image: `rlp_decode.decodeTxFields` added as `Gen.DTF` (2,825 words) with rodata
  `0x80110050:40` (jump table) and `0x8010fe00:8` (the `/144` multiplier); `zesu-difftest`
  knows `--fn DTF`. `Test/Decode`'s single `decide` over a per-entry `word?` lookup became
  quadratic (368 s, kernel recursion limit at 4,397 entries): replaced by two linear checks
  (`table_pairs`: the table's `(pc, word)` pairs equal the image's segments in order; every word
  decodes to its mnemonic), 3.4 s. No DTF snapshots: zesislar's runner has no `decodeTxFields`
  profile or inputs. After the image change: `lake build` OK, difftest F1 19 + F2 26 + TX 16
  agree, `tools/verify.sh` all PASS. 18 min (contract 7).
- S7-prep (2026-11-27, branch `probe-unaligned`): DTF snapshots, join cuts, legacy `v`.
  `tools/snap.py` gains `--fn DTF` with its own profile `dtf_profile` (zesislar's runner has none):
  `a0` result (0x128 bytes), `a1` allocator object, `a2` `tx_type`, `a3`/`a4` payload. Inputs
  `tools/snap_inputs/decodeTxFields.json` (19, hand-encoded RLP payloads; no EVM test vectors under
  `vendor/`): legacy (EIP-155, contract creation with data, `v_raw = 2^70+36`, `v_raw = 5`),
  2930 with one access-list entry and two keys, 1559, 4844 with two blob hashes, 7702 with two
  authorizations, a 9-byte nonce (clamped), a non-canonical `00 05` nonce (accepted), and nine
  errors (truncated, 19-byte `to`, 9-byte gas limit, 33-byte value, 19-byte access-list address,
  31-byte blob hash, byte-string authorization, list chain id, empty payload). All 19 `returned`
  under Unicorn with the expected kind; `zesu-difftest --fn DTF`: **19/19 agree** (sail = machine =
  unicorn), no disagreement. The draft `DTF.decode` (`#eval` on the same 19 payloads) gives the
  snapshots' outcome kind and the compared fields (chain id, nonce, `v`, `to` present, data length,
  access-list, blob-hash and authorization counts) on every input. zmap: `build --join-cuts` (off by
  default) adds every `join_cut_candidates` pc as a cut with `why: "join"` and recounts paths
  (`txAccessList` 15 → 21 cuts, 53 → 50 leaves; DTF 138 → 153 cuts, 527 → 478; F1 5 → 9, 20 → 18);
  `static.json` records `join_cuts`; test `JoinCuts`; 19 tests OK. Legacy `v`
  (`STATEMENTS.md` § DTF open point 3) settled against the disassembly `0x80002a88..0x80002b28`:
  `chain_id = ((v_raw-35)>>1) mod 2^64`, `v = (v_raw-35) & 1`, as `legacyV`; snapshot
  `legacy_v_huge` gives `chain_id 0`, `v 1`. 5 min.
- S6 TX steps 3-5 checkpoint (S1StaticMap, worktree `wt-unaligned`): `Fn/TX/Regions.lean` (regions,
  17 cut states), `Fn/TX/Runs.lean` (17 `sym_run`, 51 leaves, 8 s total; map estimate 53),
  `Fn/TX/Cuts.lean` (walk transcriptions `OuterWalked`/`KeysWalked`, one assertion per cut,
  call-site predicates, 8 callees as `famCallee` families, budgets, `vcPlan`; `zesu_plan TX`,
  `zesu_auto TX`: 5 of 68 items closed — leaves `25c_7`, `25c_8`, `340_4..6`). Cut rule: the 15
  default cuts plus store-site cuts `0x230`/`0x460` (executor stores only at constant region
  offsets; recorded in `OPEN/TX/CUTS.md`). Assumption interface: `AllocAssumptions.Arena` +
  `arena_split` (approved by Main; evidence and model sketch in `STATEMENTS.md`); while checking
  it found that `heap_frame` + `live_ok` force live blocks to be empty (reported; Main: option 1,
  P1Joins). Leaves: 63 open. ~45 min.
- S5-p1 (2026-11-27): join cuts. New `ZesuExec/Sym/Join.lean`: `generalise F Ss K` (F1's
  `genS`/`entryOnly`, generalised and made sound), `genEnv`, `Sym.eval_clean`,
  `Match.generalise_to` (target-`Env` form: any `env'` that agrees with `env` below `K`, on the
  regions and on clean initial bytes, reads `var (F + i)` and dirty initial bytes off the machine)
  and `Match.generalise` (plan form), axioms guarded. Deviations from the plan statement: extra
  parameter `K` (kept terms mention variables below `K`, default `F`; F1 uses 32 = entry
  variables); a register/write/known fact is kept only if every state agrees and it is *clean*
  (no `init`/`initx` of a region some state writes; a write must also be the newest write of each
  of its bytes in every state, else a dropped newer write could shadow it; the old `genS`
  membership test did not check this); dirty regions' initial bytes are re-read from the machine,
  so the conclusion is `Env.Ext env env' F 0 ∧ env'.regions = env.regions ∧ Match ∧ WF`, with
  hypothesis `∀ S' ∈ Ss, S'.regions = S.regions`. `cut_auto` is not extended: F1's three join cut
  lemmas are 3 lines each through `join_cut` (F1-specific: frame dirty, header/allocator object
  clean, `envJ`). F1 (`Fn/F1/Vc.lean`): cuts after `alloc` (join of 2), `memcpy` (1 incoming),
  `free` (join of 2: capacity 0 skips `free`) have state `generalise F [incoming] 32`; assertions
  are machine facts plus `MatchIn` (some incoming state matches under an entry-consistent `Env`).
  Runs: spike `run0, run1, run2a, run2b, run3a, run3b, run4b` (7) -> `runE, runR, runJ2, runJ3,
  runJ4` (5); run2a/2b collapse to `runJ2`, run3a/3b to `runJ3`. `freeC` now names its list
  (`freeL`: entry list + new buffer). `F1.reach` assembles: 5 cuts, 16 leaves, 21 items: auto 2,
  manual 19 (5 cut lemmas, 14 leaves), open 0 (was 8). `Fn/F1/Proof.lean` derives `f1_spec` from
  `F1.reach` (statement unchanged); `Fn/F1/Runs.lean` and the stage bodies (`stage0`-`stage4b`,
  `alloc_step`) deleted; shared lemmas kept in `Fn/F1/Lemmas.lean` (`copy_step` -> `copy_call`
  split for `ExitGoal`, `EnvOk.mem2`, `EnvOk.regions`). `Test/Budget.lean` restated on the new
  runs (same path costs 29/112/123/137/197). Hand lines before 1308 (Proof) + 29 (Runs) + 561
  (conditional Vc) = 1898; after 750 (Lemmas) + 933 (Vc) + 24 (Proof) = 1707, plus 222 generic
  (`Sym/Join.lean`). `lake build` 263 jobs OK (F3-F6, Sail, compliance build); `tools/verify.sh`
  all PASS after `make -C tools/zmap map`; `zmap show f_800cb40c`: closed+sail, reach=yes,
  leaves auto 2 / manual 14 / open 0. Gate S5.1 passed; no fallback; `join_cut_candidates` may be
  turned on. ~18 min.
- S5-fix (2026-11-27): soundness finding by S1StaticMap. `AllocAssumptions.heap_frame` (any `m'`
  agreeing with `m` on `Priv L` keeps `Heap L`) with `live_ok` (live blocks present) and
  `priv_not_live` proved every live block empty (`heap_blocks_empty`: drop a live block's bytes,
  the heap survives, presence fails), so `alloc`'s non-null branch was unsatisfiable and F1/F4/F5
  were vacuous for any real allocator. Fix: `heap_frame` also requires
  `∀ b ∈ L, Present m' b.1 b.2`; new `AllocAssumptions.heap_frame'` takes `Preserved m m'`
  instead (every run keeps present bytes present). All 18 uses re-proved (F1 Lemmas/Vc, F4
  Lemmas: `heap_frame'` with the step's `Preserved`; F1/TX `pre_nonvacuous`, F4 witness: empty
  list). New `Test/AllocModel.lean`: an `AllocAssumptions zesuImage` instance whose heap has one
  live 1-byte block (`heap_nonempty`), so `heap_blocks_empty` no longer goes through. `f*_spec`,
  `*_sail`, `*_compliance` statements textually unchanged; STATEMENTS.md updated. Built in a clean
  worktree of HEAD plus the fix: `lake build` 263 jobs OK (P2's uncommitted `Fn/F3/Proof.lean`
  edit does not build in the shared tree and is not part of this commit).
- S6 TX merge (S1StaticMap): merged exec-spike `b5baa03f` into `probe-unaligned` (LOG/ledger kept
  both sides; generated map files regenerated). `Test/AllocModel.lean`: `Arena := True`,
  `arena_split` by excluded middle (the model stays non-vacuous). `zmap`: join cuts are the
  default (`--no-join-cuts` turns them off; `analyze.build(join_cuts=True)`; `make map` rebuilds a
  static map built without them); `static.json` rebuilt (`txAccessList` 21 cuts, 50 leaves);
  tests updated (`JoinCuts`, 19 OK). TX keeps its 17-cut plan, no join cuts (reasons in
  `OPEN/TX/CUTS.md`). Full `lake build` OK.
- S5-p1b (2026-11-27): `cut_auto` closes join cuts. `Sym/Join.lean`: `joinEnv K F Ss E` (the
  join cut's `Env` over a fixed `E`), `Agrees`, `JoinIn K Ss E m` (some incoming state matches
  `m` under an `Env` agreeing with `E`), `JoinIn.ok` (cut lemma, via `Match.generalise_to`).
  `Vc/Tactics.lean`: tactic `conj_assumption` (closes a goal with a conjunct of a hypothesis,
  definitions unfolded, reducible comparison) and a second `cut_auto` rule: `cut_intro`, then
  `JoinIn.ok` for `Env.WF`/`Match`, `conj_assumption` for `JoinIn`, `RodataLoaded` and the pc.
  F1: join `Env`s are `envJ F Ss = joinEnv 32 F Ss (env0 ·.m)`; `AJ2`-`AJ4` end with
  `RodataLoaded ∧ JoinIn` (producing leaves add `hinv.ro E` and `EnvOk.agrees`); the three hand
  cut lemmas and `join_cut` deleted. `zesu_auto F1`: 21 items, auto 2 -> 5 (cut lemmas 3 of 5
  auto), manual 19 -> 16, open 0. `Fn/F1/Vc.lean` 933 -> 903 lines (`Sym/Join.lean` 222 -> 265).
  Built in a clean worktree of HEAD plus these files: `lake build` 263 jobs OK, `tools/verify.sh`
  all PASS after `make -C tools/zmap map`.
- S5-p2 (2026-11-27): callee summaries in the executor. `Sym/Summary.lean`: `Summary`
  (`bound`, `clobbers`, `result : Option Sym`, `writes : List (arg reg × bytes)`); `runWith img
  sums cuts F0 fuel pc S : Option (List LeafW)` continues through a direct call whose target has a
  summary: the state at the callee entry is recorded in a `CallRec`; after the return the
  clobbered registers are `var (F + i)` (`F = F0 + 32 * calls so far`), `a0` is the result if
  given, the written byte ranges (resolved from the argument registers to constant region places)
  become fresh initial memory, `steps += bound`. `LeafW` = `Leaf` + `calls` + written ranges, a
  separate structure, so `Leaf`, `run` and `run_sound` are untouched. `runWith_sound` (guarded):
  given per recorded call a `CallHyp` (from any machine matching the call state, reached from the
  start, the callee returns within `bound` to a `CallPost`: return pc, kept registers, result,
  bytes outside the written ranges, written bytes present, footprint in the caller's writable
  regions or a caller-chosen `X`, rodata kept; plus a caller-chosen fact `Qc`), some leaf's
  conditions hold under an `env'` that `Env.Agree`s with the start `Env` below `F0` and outside
  the written ranges; if its obligations hold, every call on its path has a `CallFact` (the
  machines at its entry and return with `Qc`, and `env'` reading the return through
  `Env.havoc`) and the machine runs to the leaf within its step count (an upper bound now),
  memory changed only in the writable regions and `X`. Obligations before a call need no
  pre-call discharge: a failing one is met by following the same `Env` to a leaf (`goW_follow`).
  Checked restrictions (`CallRec.okB`, else `runWith` = `none`): the call state, path conditions
  and result mention only variables below `F` and no initial byte of a written range; no symbolic
  write or known fact overlaps a written range. `runWith_reaches` is the `run_reaches` form.
  `Vc/RunWith.lean`: `sym_runw` (as `sym_run`, logs the calls per leaf).
  F3 (`decodeItem` inside `nextUint64`): `f3_spec` (statement unchanged) now runs
  `runW := runWith … [loopHead] 64 100 entry S0` with `decodeItemSum = ⟨75, abiClobbers, none,
  [(a0, 40)]⟩`: 5 leaves (3 error returns, empty payload, loop entry; 105–118 steps incl. 75).
  The return-site cut `0x800d62b8` is gone with its run `runR`, state `SR`, re-entry lemma
  `after_call` and `leafE`; `CallHyp` is discharged by `f2_spec` + the existing `call_state`
  (now from `FootW`), `Qc = CallState m m₂`; the leaves read decodeItem's outcome through
  `CallFact` (`envW` → `RetEnv`, shared with the loop's `envR` via `CallState.retEnv`). Runs
  3 → 2 (`runW`, `runL`), leaves 1 + 5 + 2 → 5 + 2, cut points 2 → 1 (loop head). Hand lines
  `Fn/F3/Proof.lean` 1056 → 1333 (+277: `CallHyp` footprint/frame arithmetic, `envW`,
  `CallState.of_leafW`, `leavesW` re-proved over the new `Env`); generic 763 (`Sym/Summary.lean`)
  + 54 (`Vc/RunWith.lean`). F1/`remap` half: `Fn/F0/Summary.lean` (`F0.summary = ⟨9, abiClobbers,
  some (lit 0), []⟩`, `F0.callPost`: `F0.Post` → `CallPost`); F1 not converted (owned by P1Joins,
  and F1 is a `Vc.Plan`: `vc_sound` runs `run`). The F1 change: (1) Vc: `Plan` gains
  `sums`/`F0`, `leaves` become `List LeafW`, `vc_sound` uses `runWith_sound`; `LeafGoal` takes
  `∀ env', Env.Agree (c.env g m) env' F0 l.wr` and `∀ call ∈ l.calls, CallFact …` as hypotheses;
  a new goal `CallGoal P c call` (= `CallHyp` under `c.A`) named `F.call_<pc>_<i>`; (2)
  `Fn/F1/Vc.lean`: `sums t := if t = F0.entry then some F0.summary else none`; cut `cR`
  (`0x800cb4f8`, `S1`, `AR`, `envR`, budget 148) and `remapC`/`callee 0x800cb4f8` deleted, runs
  `runE` + `runR` → one `runWith` from the entry (checked: 10 leaves = legacy 8 + 3 − the remap
  call leaf; 3 of them carry the remap call); `leaf_800cb40c_4`'s body becomes the call goal
  (`F0.Pre` from `hinv1.ro E`, `E.calleeStack`, `RetAligned` as now; `f0_spec`; `F0.callPost`
  with `E.calleeApart` for the frame and `X` = remap's 16 bytes); `runR`'s three leaf theorems
  become entry leaves with `var (64 + i)` for `var (100 + i)` (callee-saved terms are kept, so
  `envR`'s `vars 120/122` facts become entry facts). `alloc` stays a cut: its new block is a
  region that does not exist before the call, and a summary adds no region (recorded
  restriction: summaries for non-allocating callees only; `alloc`'s return site keeps its cut;
  `free` and `memcpy` not attempted, and `memcpy`'s write length is a register, not a constant
  range). `lake build` OK (all targets), `tools/verify.sh` all PASS after
  `make -C tools/zmap map`. Gate S5.2 passed for F3/decodeItem; fallback for alloc as above.
  ~75 min.
- S2-tail (2026-11-27): tail calls in the obligation framework (found converting F6: its error
  paths end with a jump to `memcpy`, `go` stops at the memcpy entry, and a cut there is impossible
  because its run is a 0-step leaf, so `hpos` fails). `Plan` gains `tail : Nat → Option (Callee σ
  img) := fun _ => none` (default: existing plans unchanged). `ExitGoal` at `.at pc`: when
  `P.tail pc = some k`, `m'.pc.toNat = k.entry ∧ k.Pre g m' ∧ k.bound ≤ rem ∧ ∀ m'', k.Post g m'
  m'' → P.Post g m''`; otherwise the cut case as before (`.jumpInd` unchanged). Helper lemmas
  `ExitGoal.at_cut` / `ExitGoal.at_tail`. `vc_sound` handles the tail case with the callee's
  `spec` (axioms unchanged). `exit_intro` picks the tail case when `P.tail pc` is `some`.
  `Test/Vc.lean`: plan `Tail` (`jal x0, memcpy` from one cut, `tail` = `Callee.memcpy`) assembles
  to `Tail.reach` with clean axioms. F1/F2 proofs unchanged; `lake build` 263 jobs OK.
- S5-p2b (2026-11-27): `runWith` in the Vc framework; F1 through `remap` without its return-site
  cut. `Sym/Summary.lean`: `runWith_sound` also gives, for leaves without summarised calls,
  `env' = env` and `SameOutside` of the writable regions only (new `goW_calls`). `Vc/SoundW.lean`:
  `PlanW extends Plan` (`sums`, `F0`, `X` callee footprint outside the caller's regions, `Qc`,
  `wleaves : Nat → List LeafW`; existing plans unchanged), `PlanW.callsAt` (distinct calls per
  cut), goals `CallGoal` (= `CallHyp` under the cut's assertion), `LeafGoalC` (leaves with calls:
  `∀ env'` agreeing with the cut `Env`, the run `RunsIn k m m'`, `CallFact`s, `FootW` footprint),
  `LeafGoalW` (plain `LeafGoal` of `P.toPlan` for call-free leaves, so their statements and proofs
  are as before); `vc_soundW` (guarded; tail case of S2-tail included). `Vc/AssembleW.lean`:
  `zesu_planw` / `zesu_autow` / `zesu_assemblew` (items `cut_`, `leaf_`, `call_<pc>_<k>`),
  tactics `leafc_intro`, `call_intro`. F1 (`Fn/F1/Vc.lean`, a `PlanW`, `sums` = `F0.summary`,
  `X` = remap's 16 bytes below F1's frame): cut `0x800cb4f8` (`cR`, `S1`, `AR`, `envR`, `remapC`,
  `runR`) gone; entry run is `runWith` (10 leaves; 4–6 carry the remap call). Old `leaf_..._4`'s
  body became `F1.call_800cb40c_0` (`f0_spec` + `F0.callPost`); old `runR` leaves 0/1/2 became
  entry leaves 4/5/6 over the entry terms (conditions moved to `env0` by `conds_env0`, `EnvOk`
  by `EnvOk.of_agree`); `alloc_call` takes the footprint with `X`. Cut points 5 → 4, runs 5 → 4,
  items 21 → 20 (4 cut lemmas, 15 leaves, 1 call goal): auto 5, manual 15, open 0 (was auto 5,
  manual 16). `Fn/F1/Vc.lean` 903 → 902 lines; generic `Vc/SoundW.lean` 136, `Vc/AssembleW.lean`
  249. `f1_spec` derived as before (`Proof.lean` unchanged); `Test/Budget.lean` restated on the
  `runWith` leaves (same costs 29/112/123/137/197). `lake build` OK, `tools/verify.sh` all PASS
  after `make -C tools/zmap map`. Gate S5.2 now passed for both halves (F3/decodeItem, F1/remap);
  alloc fallback unchanged. `zmap show f_800cb40c` still lists the static map's 5 cut points
  (S1 cut rule); the plan uses 4. ~60 min.
- S2-idx (2026-11-27): indexed callees. `Vc.Callee` gains `X : Type := Unit`; `Pre : σ → X →
  Machine → Prop`, `Post : σ → X → Machine → Machine → Prop`, `spec : ∀ g x, …`. `ExitGoal`'s
  call case is `∃ k x, P.callee r = some k ∧ … k.Pre g x m' ∧ ∀ m'', k.Post g x m' m'' → …`,
  its tail case `∃ x, …` (`ExitGoal.at_tail` likewise); `vc_sound` and `vc_soundW` pick the
  caller's `x` (`CallGoal` is about summaries and unchanged); `exit_intro` leaves `x` as a goal
  and closes it with `()` for `Unit` indices. `Callee.memcpy`, F1's `allocC` use `X := Unit`.
  F1's `freeC` is now the family over the allocator list (`X := List (Word × Nat)`), the call
  passes the list `L3`: the `freeL` workaround (list read back from `s3` inside the contract) is
  gone. Test/Vc `Tail` passes `()`. F1 20 items (auto 5, manual 15, open 0), F2 unchanged;
  `lake build` OK, `tools/verify.sh` all PASS after `make -C tools/zmap map`.
- S8 (2026-11-27): cost model tooling. `tools/zmap/costmodel.py` and subcommand
  `python3 -m zmap costmodel --map map/map.json --ledger map/ledger.jsonl --out map/COSTMODEL.md`
  (one block in `__main__.py`; run by `make -C tools/zmap map`). Sections: effort by ledger kind
  (count, median/total minutes and $), plan leaves by state and manual/open leaves by residual
  class; per function with proof material or ledger rows the static features (cuts, loops,
  calls, joins, `leaves_estimate`, instructions) beside actual leaves and ledger totals;
  auto-closed share before/after each automation item, from ledger notes
  `auto_share <fn> a/t -> a/t` (six zero-minute `rule` rows added from the counts recorded in
  this LOG: F2 0/20; F1 2/21 (S4) → 2/21 (S5-p1) → 5/21 (S5-p1b) → 5/20 (S5-p2b) → 5/20
  (S2-idx)); these rows are left out of the effort table; target set by state with feature sums
  and the median `leaves_estimate`. Rates and counts only. `tests/test_costmodel.py` (4 tests);
  `python3 -m unittest discover -s tools/zmap/tests` 22 OK. Residual classes are all `none` now:
  hand-written leaf theorems record no residual. `Test/Auto.lean` (Verification item 4, five
  `fail_if_success`) builds after S2-idx. `tools/verify.sh` all PASS.
- S6 TX step 6 progress (S1StaticMap): merged exec-spike 5de908a3 and fb4071d9 (indexed callees,
  tail, runWith, costmodel) at `68287580`; TX callees adapted to indexed `Callee` (`famCallee`
  with `X`, `ARet k site` with the index). `Fn/TX/Vc.lean`: cut lemmas `0x80000000`, `0x68`,
  `0xc4`, `0xd8`, `0x10c`, `0x15c`, `0x18c`, `0x1a0` (8 of 17); leaf `0x80000000_0`; generic
  lemmas (`pre_wf`, `pre_match`, `f2_pre`, `common_ret`, `common_f2`, `body_ok`, `payload_ok`,
  `priv_sub`, `error_post` for the 20 error-exit `ret` leaves). Open: 9 cut lemmas, 45 leaves.
  WIP (not committed, does not build): `bytes_of_present`, `init_slot`, `f2_result` in
  `/home/cody/.cache/zesu-tmp/zmap/p9/Vc_wip.lean`.
- S4-F6 (2026-11-27): F6 (`decodeParentHeader`) converted to the obligation framework
  (assumption "Legacy proofs": F1's conversion reduced hand lines, so F6 next). Plan `F6` in
  `Fn/F6/Vc.lean`: the map's 24 cuts (entry, 20 call-return points, 3 loop heads), the runs of
  `Fn/F6/Runs.lean` unchanged; callees `kD` (decodeItem/F2) and `kN` (nextUint64/F3) by return
  address, both `X := Unit` with `Preserved`; the error paths tail-call `memcpy` via `Plan.tail`
  (S2-tail, made for this). Assertions = the spike's per-cut hypotheses (`DSt`/`NSt`/`SSt`/`OSt`,
  registers, frame words, walk position) plus `Entry m` and the pc; budgets the spike's constants;
  loop heads `LInv` plus the exit's registers/walk, budget `((a2 - a1) - 1) * 5 + E` (E = 1178,
  1043, 907) read off the machine, `Env` var 32 = `a1 - a1₀`. Leaves: 74; items 98 (24 cut lemmas,
  74 leaves): auto 0, manual 98, open 0 (`zesu_auto F6` closes 0 of 74 leaf items it tries; cut
  lemmas are 1-line `cutR_ok`/`cutL_ok` wrappers of `Fr.match`). Continuation helpers split for
  `ExitGoal`: `call_d`/`call_n` (Lemmas) now return the callee precondition and a
  continuation-for-every-result instead of `Reaches`; `memcpy_exit` returns `MemcpyPre ∧ ∀ result,
  Post`; `loop_gen`'s induction replaced by `back_step` (one back edge re-establishes `LInv` at
  j+1) and `exit_last`; `entry_fr` no longer needs `Preserved`. `F6.reach` assembled with clean
  axioms (guarded in Axioms.lean); `Fn/F6/Proof.lean` derives `f6_spec` from it (statement
  unchanged); `f6_sail`, F6 compliance unchanged and build. Old stage theorems (`after0`..
  `after18`, `afterF0`, `skip_req`, `opt_skip`, `loop_gen`, `cut_reaches`) deleted. Hand lines
  before: Proof 1752 + Lemmas 1277 + Runs 35 = 3064; after: Vc 2269 + Lemmas 1259 + Proof 22 +
  Runs 35 = 3585 (+521, +17%; of Vc, 148 lines are the generated-shape `leaf_<pc>_<i>` wrappers,
  ~130 the assertion/cut/plan definitions, ~110 the generic `lg`/`call_goal`/`at_goal`/cut
  lemmas). Comparison with F1 (1898 -> 1707, -10%): F6's leaves were already per-cut in the
  spike, so the framework adds per-cut assertion definitions and per-leaf boilerplate without
  removing duplicated runs; a `zesu_assemble` option taking `∀ l ∈ runX_leaves` lemmas per cut
  (instead of one theorem per leaf) would remove the 148 wrapper lines (F6 then ~3437, +12%).
  Merged exec-spike (indexed callees 5de908a3, runWith): F6 adapted (`kD`/`kN` over `Unit`,
  `call_goal` takes `x`). runWith summaries for decodeItem could remove F6's 20 return-site cuts;
  not attempted. `lake build` 269 jobs OK; `make -C tools/zmap map`, `tools/verify.sh` all PASS;
  `zmap show f_800d5cb8`: closed+compliance, reach=yes.
- S4b (2026-11-27): automation coverage. Classification of the manual leaves by what the hand
  proof does (read, before this item): F1 13 = infeasible-by-bitvector 5 (needs `Pre`'s
  `req < 2^32` and the `grown` lemmas), callee precondition 4, postcondition 3, assertion at
  the next cut 1; F2 17 = postcondition 13 (decode semantics), assertion at the next cut 4.
  Recorded classes (`zesu_auto` now runs `leaf_diag` after a failed `leaf_auto`: the first
  stage that does not close, `class <c> <head>`; `zesu-status` reports it for manual items too;
  `costmodel` reads it): F1 oblig 3 / budget 4; F2 oblig 17; F6 oblig 27 / tail 24 /
  callee-pre 20 / cut 3; TX oblig 22 / budget 16 / callee-pre 4 / cut 4 — all functions: oblig
  69, callee-pre 24, tail 24, budget 20, cut 7 (first failing stage, so a leaf whose
  obligation is open is `oblig` whatever follows). Automation for infeasible leaves (top class
  by reading in F1): `Vc/Facts.lean` attribute `@[zesu_fact]` (lemmas deriving a fact from a
  cut's assertion) and tactic `zesu_facts` (forward chaining over the context: premises matched
  by unification, conclusion added; adds hypotheses only); a new `leaf_auto` rule (tried first,
  earlier rules unchanged on failure): `exfalso; zesu_facts`, then `leaf_norm` with
  `omega`/`bv_omega`/`simp_all`, or `simp` normal form of the conditions rewritten with the
  facts and closed by `simp`/`simp_all`; `leafc_auto` (new) does the same for leaves through
  summarised calls after `SBool.conds_agree` and `zesu_autow` now tries it. F1: six facts
  (`AE.req`, `AE.cap`, `AE.grown_or`, `AE.grown_shl5`, `AE.grown_srl59`, `AE.grown_bytes_ne`);
  hand leaves 1, 3, 9 (plain) and 4, 6 (through `remap`) deleted, `f1_overflow` deleted. F1
  items 20: auto 5 → 10 (leaves 2 → 7 of 15), manual 15 → 10; F2 0/20 unchanged (no
  infeasible leaves; its leaves need decode semantics); TX 5/68 and F6 0/74 unchanged (no
  facts declared). The second class by reading, postcondition, is per-function semantics; the
  recorded classes point at obligations (return alignment, `inBounds`) and budgets (`if` budgets)
  next, which close once the function declares its assertion facts (`@[zesu_fact]`), not
  attempted here. `Test/Auto.lean` negative tests build; `lake build` OK; zmap tests OK;
  `tools/verify.sh` all PASS after `make -C tools/zmap map`.
- S4c (2026-11-27): the two recorded top classes, `oblig` and `budget`. `Vc/Facts.lean`:
  attribute `@[zesu_oblig]` (a lemma proving `Oblig.holds env o` from assertion facts) and tactic
  `zesu_apply` (apply a tagged lemma, unifying its conclusion with the goal; its premises must be
  hypotheses or conjuncts of hypotheses, definitions unfolded). `Vc/Tactics.lean` (additive):
  `oblig_auto` (each obligation by `zesu_apply`, else normalisation and `field_auto`),
  `budget_auto` (`omega`, `decide` for budgets behind definitions, or `split` the budget's `if`s
  then `omega`), and a new `leaf_auto` rule (tried first; earlier rules unchanged on failure):
  facts, `oblig_auto`, `budget_auto`, then the exit goal as before. `leaf_diag` uses the same
  stages. Lemmas: F1 `ra_oblig` (entry), `ra_oblig_join` (join cuts); F2 `ra_oblig`,
  `loop_inb_oblig` (`j < w < len` from `Inv`), `loop_ra_oblig`, `@[zesu_simp]` `envE_size1`,
  `envE_vars`; F6 `ra_oblig` (saved `ra` under any return cut's `envC`). Classes before → after
  (first failing stage): F1 oblig 3 / budget 4 → post 3 / callee-pre 3 / cut 1; F2 oblig 17 →
  post 13 / cut 4 (now equal to the classes read off the hand proofs); F6 oblig 27 → oblig 7
  (`inBounds` at decodeItem calls and loop entries, not attempted) with 20 moved to post; TX
  unchanged (no lemmas declared on this branch); all: oblig 69 → 29, budget 20 → 16, post 0 → 36.
  Auto counts unchanged: F1 10/20, F2 0/20, F6 0/98: with obligations and budgets closed every
  remaining leaf fails at the exit goal (postcondition semantics, callee preconditions, the next
  cut's assertion, tail callee), so no hand leaf was deleted. `Test/Auto.lean` builds; `lake
  build` 258 jobs OK; `tools/verify.sh` all PASS after `make -C tools/zmap map`.
- S4d (2026-11-27, decision): exit-goal automation for F6 stopped. Residual tail/callee-pre/post/cut goals in F6 are per-field decoder correctness (SSt/DSt step over the field schedule, walk semantics), not side conditions; tagging per-field hand steps as @[zesu_fact] would relabel hand proofs as auto. Automation scope stays: infeasible leaves (zesu_fact), obligations/budgets (S4c), residual classification. No commit.
- S6.8 (2026-11-27, gate: closed, conditional on `tx_spec`): TX compliance, new files only.
  `Compliance/TXSail.lean`: EVM-Sail `decode_access_list` in closed form — pure `sailKeys`,
  `sailEntry`, `sailEntries`, `sailAccess` (address/slot counts) with `keys_eval`, `dkeys_eval`,
  `entries_eval`, `access_eval` (fuel induction over the Sail recursions; every failure is the
  `fatal_error RlpDecode` exit). `Compliance/TX.lean`: triggers of `TxAccessListBugTriggers.v`
  (`addrC`/`keyC`/`trailC` over `calls input`, `bugTrigger`), `fits_eq` (on `HeaderFits` the
  candidate's `decode` is Sail's item), `keys_rel`/`entry_rel`/`entries_rel`/`access_rel`
  (candidate counts = Sail counts or a trigger), `tx_candidate_agrees` (on `Domain`),
  `tx_compliance_of`/`tx_compliance_sail_of` taking `hspec : Spec zesuImage TX.entry bound
  (Pre A g) (Post A g)`. Sail's `encoded` span is not compared. Witnesses by `decide`: agreeing
  (1 entry, 1 key), 19-byte address, 31-byte key, trailing byte after keys. Axiom guards added
  (3). `lake build` 277 jobs OK; `tools/verify.sh` all PASS after `make -C tools/zmap map`.
- S5-p2c (2026-11-27, gate: blocked, fallback taken; no Fn/F6 change): F6 through decodeItem
  `runWith` summaries (`⟨F2.bound, abiClobbers, none, [(a0, 40)]⟩`, as F3). Measured with every
  current cut kept, one `runWith` per cut start: of the 17 cut-started runs that cross a
  decodeItem call, `runWith` returns `none` for 11 (from retS0..retS7, ret9, ret10, ret12,
  ret13); it accepts the runs from entry, ret0, ret11, ret14, ret15, ret16 (same leaf counts as
  `run`). Removing a skip return cut makes the merged run fail at the second call. Cause:
  `CallRec.okB` (S5-p2) havocs a written range into the leaf's single initial memory `mem0`, so
  a call may not write bytes the path already read. F6 reuses its outcome slots (frame 64 for
  fields 0..8, 280 for 9..11, 104 for 12..14) and branches on the previous outcome before the
  next call. Cuts/leaves/items/hand lines unchanged (24 / 74 / 98 / Vc 2276 + Lemmas 1259).
  Probe time ~2 s per `runWith` batch. Needed before this conversion: summaries that leave fresh
  symbolic writes (new variables per call) in the written range instead of havocking `mem0`
  (generic: `Sym/Summary.lean`, `runWith_sound`). Prior evidence on the line count: F3's one
  summarised call took hand lines +277. Reported to DTFPipeline. ~25 min.
- S6 TX step 6/7 (TXLeaves, 2026-11-27): merged exec-spike 8d760c3a (F6) and 9f7202ca (S4b
  `zesu_fact`). Cut lemmas: all 17 closed (`Ret.lean`: `0x1f8 0x25c 0x340 0x3d4 0x400 0x42c 0x4a0`
  via `ret_*` = `Common` + pc after each callee; `Store.lean`: `0x230 0x460`, a sixth region (slot in
  a live block, `wf_snoc`, `slot_ok`)). S4b facts (`Facts.lean`: dead-344 `a0 = 0` after remap,
  `40 c' ≠ 0`, growth `n < 2^32` with `grow_mulhu`/`grow_bytes`, `Common` at every cut, saved `ra`):
  `zesu_auto TX` re-run in `Proof.lean`, auto 5 -> 10 of 68 (`25c_2 25c_3 25c_6 340_1 340_3`).
  Hand leaves (mine, 17): `068_0..1` (`Err.lean`: `err_leaf`, `f2_result`, outcome bytes),
  `0d8_0..1` (`Outer.lean`: `outer_err`, `OuterState` over `decodeItem`), `10c_0..2`
  (`Entry.lean`), `15c_0..1`, `1a0_0..2` (`Keys.lean`), `0c4_0`, `18c_0` (`Calls.lean`); P2Summaries
  adds 5 in `Leaves2.lean` (`1f8_0 25c_0 3d4_1 340_0 4a0_1`). Counts: 68 items, 10 auto, 37 manual
  (17 cut lemmas + 20 leaves), 21 open. Gate S6 fallback: `TX.reach_from` assembled with the 21
  open leaves as fields of `TX.Open`, listed in the map and saved one goal each in `OPEN/TX/`
  (statement, residual class, `Leaf.pp`). `tx_spec`/`tx_sail` not added (needs `TX.reach`).
- S2-runs (2026-11-27, branch `dtf`, separate commit): `zesu_assemble`/`zesu_assemblew` take a
  theorem `F.run_<pc>` as the proof of that cut's run equation (`runProof?`: same head `run` /
  `runWith`, arguments and leaves matched by `isDefEq` on the arguments, the head never unfolded;
  a mismatch fails naming the cut); without one they use `Eq.refl` as before. Fixes S2's double
  check: DTF's assembly re-evaluated all 161 runs in one kernel declaration — 328 s, peak RSS
  41.8 GB, `(kernel) deterministic timeout`; with `DTF.run_<pc>` (aliases of the `sym_run`
  theorems) 11.2 s, 2.4 GB. `Test/Vc.lean`: Toy3 assembles with run theorems, Toy4's run theorem
  for the wrong cut is refused.
- S7 (2026-11-27, branch `dtf`): `rlp_decode.decodeTxFields` (DTF) through the pipeline to
  `DTF.reach_from`. **Gate S7 passed** (`DTF.reach_from` assembles, guarded in `Axioms.lean`;
  `zmap show f_8000050c`: state `conditional`, leaves auto 0 / manual 0 / open 486, cut lemmas
  manual 70 / open 91).
  - Cut points 161 (`Fn/DTF/Regions.lean`): the map's 153 (join cuts on), the 5 jump-table
    targets, 3 hand-placed (ledger `assertion` items): `0x80000574` (the jump-table load; the
    table word is region 4 because the executor reads rodata only at literal addresses),
    `0x80002138` and `0x80002434` (stores into the `txHashList` / `txAuthList` buffers; the
    executor stores only at constant region offsets). Register/frame-slot shapes, arms, `rest`
    locations and call sites per cut are generated by `OPEN/DTF/shape.py` (forward analysis).
  - Runs (`Runs.lean`): 161 `sym_run`, 486 leaves, 218 s for the module, slowest run 7.6 s
    (none near the 60 s limit, so no cuts beyond the three above). `decodeItem` summaries
    measured: `runWith` returns `none` as soon as a second call reuses the outcome slot
    (`S-0x90`), so the 63 return-site cuts stay (`OPEN/DTF/CUTS.md`; P2Summaries found the same on
    F6).
  - TX as callee: `Sig.hTX : TXSpec A` (`∀ x, Spec zesuImage TX.entry txBound (TX.Pre A x)
    (TX.Post A x)`, `txBound = 32·2^30 + 424`, TX's entry budget for the largest input area);
    the TX callee's `spec` is `σ.hTX`, so `DTF.reach_from` is conditional on TX's contract as
    well as on `DTF.Open`. TX files untouched.
  - Assertions (`Cuts.lean`): `PlainA` = pc, `Common` (frame, saved registers, `SameOutside` from
    the entry, presence, heap `Live`), `ShapeOk`, `ArmOk`, `RestOk` (the `rest` slice after `k`
    top-level items: `skip k payload`), `Extra` (table address, buffer slots, the written
    result); return sites `RetA` (call-site predicate and the callee's `Post`). Open assertion
    items (field values, per-field checks, list buffers, byte-loop state, callee indices) are
    listed in `OPEN/DTF/CUTS.md` and the ledger; the success write and every leaf needing a field
    value stay open until they are added.
  - Budgets: `K + 256·(rest length) + inner` (`K` longest path over the cut graph with callee
    bounds; byte loops `20·(end - cur)`, list loops `256·(bytes left)`); entry 34,359,750,421.
  - Counts: items 647 (161 cut lemmas, 486 leaves); `zesu_auto` 0 (262 s; needs
    `maxRecDepth 20000`, its `simp` on the 161-row table overflows the default); manual 70 (the
    cut lemmas of all jump/branch-only cuts without an extra region, one generic theorem
    `cut_plain` in `Lemmas.lean`); open 577 (91 cut lemmas, 486 leaves). First queue classes:
    `budget` (the budget lookup is behind `budgetAt`), `oblig`.
  - `lake build` 283 jobs OK (268 s from cold DTF modules, peak 2.6 GB); `tools/verify.sh` all
    PASS after `make -C tools/zmap map`; ledger +978 S7 items (980 DTF items in all).
- S7 cont. (2026-11-27, branch `dtf`, after `git merge exec-spike`, fast-forward): DTF budget
  lookups and cut lemmas. **Counts before → after: manual 70 → 150, auto 0 → 0, open 577 → 497**
  (cut lemmas open 91 → 11, leaves open 486 → 486).
  - Budget: `@[zesu_simp] budgetOf_eq` and one `budgetAt_<pc>` row per cut (`Cuts.lean`,
    generated from `budgetTable`). No leaf's first failing stage is `budget` any more (the 113
    `oblig` leaves stop before it). `zesu_auto DTF` still closes 0 of 647 (each leaf also needs
    its obligations and exit). `Vc.lean` now takes 14 min (262 s at S7); the likely cause, not
    measured, is the 161 extra `zesu_simp` rows tried by every `leaf_norm`.
  - Return sites (`Ret.lean`): "`Common` survives the call" per callee kind, modelled on TX's
    `common_ret`/`common_f2`: `common_ret` (any callee whose writes are DTF's stack below the save
    area or `Priv g.L`, given the live list after it), `ret_f2` (outcome slot `a0 = fr + k`,
    `k + 144 ≤ 0x370`), `ret_alloc` (`Live` grows by the new block, carved from `Priv g.L`),
    `ret_remap`, `ret_tx` (TX's result and `rest` slots, its stack below DTF's frame, the scratch
    word; the returned or leaked blocks it adds to the live list are `Priv g.L` by `added_priv`:
    `arena_split` at the entry and after the call, apart from the caller's blocks by `live_ok`).
    One generic theorem `cut_ret` (return-site shape vs call-site shape checked by `decide`,
    `RetCheck`) closes 76 return-site cut lemmas (63 `decodeItem`, 7 `alloc`, 2 `remap`, 4 TX).
    `IdxOk` (call-site predicate) now carries the callee's `Pre` and `Live σ m x.1 X` (allocator,
    F1, F4, TX), which `ret_alloc` needs (the block size is positive, the live list is DTF's).
  - Entry: `cut_entry` (`Avail`, the part of `Common` `Match` needs, holds at the entry machine).
    Region 4: `match_gen` (the base regions and region 4 at `a0`), `wf_slot` (`entry_wf` with
    pointwise disjointness, so a zero-length payload needs no `Apart` with the slot),
    `cut_slot` (`0x80002138`, `0x80002434`: the slot is `Priv g.L`, apart from frame, result,
    allocator object and payload by `Pre`), `cut_table` (`0x80000574`: the table word is rodata,
    `table_rodata` by `decide`).
  - Still open cut lemmas (11): 7 `memcpy` and 2 `free` returns (the destination / freed block is
    not located by the assertions: `OPEN/DTF/CUTS.md` groups 1 and 3), F1 and F4 (the list
    buffer, group 3).
  - Queue classes (486 leaves): `cut ite` 268 (`leaf_auto` stops at `if pc = entry` in
    `mkCut`), `callee-pre` 105, `oblig` 113.
  - `lake build` OK; `tools/verify.sh` all PASS after `make -C tools/zmap map`; ledger +82.
- S7 cont. (2026-11-27, branch `dtf`, `git merge exec-spike` at c6ee8585): build time, TX contract.
  - `Vc.lean` regression measured (`lake env lean -Dprofiler=true`, one run each, same machine):
    with the 161 `@[zesu_simp] budgetAt_<pc>` rows and `budgetOf_eq` **897 s** (simp 497 s,
    tactic 200 s, interpretation 122 s); with them removed (`attribute [-zesu_simp]`) **274 s**
    (simp 62 s). The simp-set size is not the cause: `leaf_norm` alone costs the same with and
    without them (4 sample leaves, 74 ms vs 77 ms). The cause is progress: with the rows
    `budget_auto` passes on every leaf whose obligations pass, so two `leaf_auto` rules and
    `leaf_diag` run the exit stage (`exit_intro`, `leaf_norm`, `field_auto`'s `simp_all`) and fail
    there, about 1.2 s more per leaf (single leaf 0x8000059c #0: 1.2 s vs 0.2 s) — for 0 more
    closed items (DTF leaves need `Common`/`RestOk`, which `field_auto` cannot prove).
  - Fix: the rows and `budgetOf_eq` removed (`budgetOf` documents why); budgets are proved in the
    hand-written leaf theorems. `Vc.lean` **265 s** in `lake build` (was ~14 min); `zesu_auto
    DTF` 0 of 647 as before; the residual class of the 268 `cut ite` leaves is `budget` again.
  - `hTX` discharged: `Sig` has no `hTX` field; the TX callee is `TX.tx_spec σ.A x.2.2` (bound
    `TX.bound` = the former `txBound`), so `DTF.reach_from` depends only on `DTF.Open`.
  - `lake build ZesuExec.Fn.DTF.Reach` OK: 647 items, 0 auto, 150 manual, 497 open.
  - Generic leaf theorem `leaf_keep` (`Keep.lean`): a leaf ending at a plain cut without `Extra`,
    without obligations, writing only frame words below the save area (`writesLow`), whose
    target shape holds syntactically in the leaf state (`shapeHolds`), whose target `rest`
    locations hold the same symbolic values as source locations with the same item count
    (`restKeep`, `lenKeep`, via `Loc.sym`/`loc_word_eval`), arms widening, no inner budget at the
    target and `K' + steps ≤ K` (`budgetKeep`); the source's `Facts` from its assertion
    (`facts_of_A`; return sites by `SrcOk`: `restRet`, `armsKeep`). `common_leaf` (save area
    kept: `frame_byte_keep`; the rest by `common_keep`, the former `common_ret` without its
    unused `Returns`). `LeavesKeep.lean`: 191 instances, generated from `KeepCheck` evaluated
    over all 486 leaves (each a one-line `leaf_keep` with `decide`), mostly the error branches to
    `0x800011f0`/`0x800013fc`. **Counts: manual 150 → 341, auto 0 → 0, open 497 → 306** (leaves
    open 486 → 295). `LeavesKeep.lean` builds in 6 s.
  - `skip` (assertion item, `Cuts.lean`): an item consumes `TX.itemConsumed h p = (h+p) mod 2^64`,
    as the binary adds it to `rest` and the reference decoder drops it (the old `h + p` could not
    follow a wrapped consumption). `entry_eq` (`@[zesu_simp]`, `entry = 0x8000050c`) added; it
    has no effect on `zesu_auto` while budgets stop the leaves (Vc 263 s).
  - `leaf_gen` (`Gen.lean`) supersedes `leaf_keep` (removed with `LeavesKeep.lean`): `rest`
    locations kept or **advanced by one item** after a `decodeItem` return whose error halfword
    the leaf tests zero (`advOf`/`advUse`, `adv_of_A`: `F2.Post`'s `result40` at the outcome slot
    gives `decode` success and the consumed word; `skip_snoc`, `skip_le`), and **`decodeItem`
    call exits** to a return site (`f2_pre_dtf`: `F2.Pre` from `Common`, the shape and `rest`;
    the return site's `RetA`; budget `F2.bound + K' + steps ≤ K` with the return site's `rest`
    length kept by the callee, `ret_loc_keep`). `LeavesGen.lean`: 250 generated instances.
    **Counts: manual 341 → 400, auto 0, open 306 → 247** (leaves open 295 → 236).
  - Remaining leaves by first failing `GenCheck` part: obligations 112 (byte loops: the cursor is
    not yet in the assertion — `CUTS.md` item 4), byte-loop-head targets 57 (inner budget
    `20·(end - cur)`: needs the payload-length bound from the leaf's `8 >=u len` condition or the
    item-4 conjunct), sources without `SrcOk` 23 (memcpy/free/alloc/F1/F4/TX return sites), calls
    to memcpy 12, alloc 7, F4 1, decodeItem sites without `f2Site` 8, `lenFrom` 5, region-4 /
    `Extra` / result writes 10. Field values (`FieldsOk`/`ChecksOk`/`body_prefix`, step 3) are
    still not implemented; no contract issue found.
- S7 cont. (DTFCursor, 2026-11-27, branch `dtf`): byte-loop cursor, loop budgets, outcome reads.
  - Assertion (`Cuts.lean`, open assertion item 4, cursor part): `PlainA` gains
    `CurOk σ m (budgetAt pc).2`; at a byte-loop head (`Inner.be cur fin`) the cursor and end
    registers are `inp + c`, `inp + e` with `c < e ≤ len`, `e ≤ c + 32`; elsewhere `True`. The
    accumulator is not stated (field values, step 3). `Vc.lean` 278 s (was 263–265 s); no
    `zesu_simp`/`zesu_fact` change, `zesu_auto` still 0 of 647.
  - `leaf_gen` (`Gen.lean`) widened, same instance form: obligations may be the read at the
    source loop's cursor (`curObl`, from `CurOk`: `c + 1 ≤ len`) or reads inside a `decodeItem`
    outcome's payload whose length the leaf fixes to `L ≤ 32` (`outObl`, the 20-byte `to`
    copies); targets with an inner budget: the loop's own head with the cursor one byte on, the
    end kept and the leaf's `cur + 1 ≠ end` (`stepOk`, `K' + steps ≤ K + 20`), or a loop entered
    from a `decodeItem` return site with the outcome's payload pointer and pointer + length,
    `len ≠ 0`, `len ≤ b ≤ 32` from the leaf's `b ≥u len` (`entryOk`, `K' + 20 b + steps ≤ K`;
    `out_ptr`: `F2.Post`'s `result40` gives pointer `inp + c + h`, the header is at most 9 bytes
    so `h + len` does not wrap, `decode_hdr`); `lenFrom` takes any source length location with
    the first one's item count (the jump-table arms' `s5` copies of `a4`); `writesLow` allows
    writes into the result, and the error write `0x800011f0 → 0x800011f8` gives `Done`'s code-3
    disjunct (`errDone`, `extra_err`). `adv_of_A` now goes through `f2_out` (shared with
    `out_ptr`).
  - `LeavesGen.lean` regenerated by the committed `OPEN/DTF/gen_leaves.py` (evaluates `SrcOk` and
    `GenCheck` over all leaves, keeps those whose source cut lemma is in `Leaves.lean` and that no
    hand-written file proves): 395 instances (250 before; none dropped).
  - `Exit.lean` (hand): the return leaf `0x800011f8_0`: `ra`'s alignment from `RetAligned`,
    `Returns` from the save area (`frame_init`: a loaded frame word is its `init` read), `Common`
    at the end (`common_leaf`, no writes), the heap from `Live`, `Done` over the unchanged memory
    (`mem_same`, `done_congr`, `txAt_congr`).
  - **Counts: manual 400 → 546, auto 0, open 247 → 101** (leaves open 236 → 90, cut lemmas open
    11). `lake build ZesuExec.Fn.DTF.Reach`: "647 items, 0 auto, 546 manual, 101 open"; full
    `lake build` 306 jobs OK; `tools/verify.sh` PASS after `make -C tools/zmap map`;
    `DTF.reach_from` axioms `propext`, `Classical.choice`, `Quot.sound`.
  - Open leaves by first failing check (90): sources without `SrcOk` 23 (memcpy/free/F1/F4
    return sites with open cut lemmas, and the four TX return sites, whose `rest` is one item on
    from the call's), calls to memcpy 12, alloc 7, F4 1, decodeItem calls inside the
    authorization tuples / hash list without a top-level `rest` input (`f2Site` none) 12,
    obligations of reads at list-relative pointers 9, list-loop targets (inner `.list`) 9,
    byte-loop entries from tuple items 7, region-4 sources 6, the two success writes into the
    result (`0x80001400`, `0x80002dc4` → `Done`, field values) 2, the `Extra`-slot target
    `0x80002434` 1, the entry 1.
  - Return sites (`Keep.lean`, `Gen.lean`): `Facts.rest` is over `kRest` (all `rest` locations at a
    cut reached by jumps; at a return site those the call keeps, `retKeep`), so `SrcOk` no longer
    requires every return-site location kept (`restRet` moved into `GenCheck`'s call branch, for
    the target's budget). At a TX return site a leaf testing TX's error halfword zero may also use
    the moved `rest` slot (`txRest`, `tx_rest`: `TX.Pre`'s input is the payload after `c`
    (`bytes_unique`), the error halfword zero excludes the error outcomes (`init_three`), so the
    outcome is `ok`, `candidate` accepted, `decode` a list success and `consumed = itemConsumed`,
    `skip_snoc`). The 8 TX return leaves close. **Counts: manual 546 → 554, open 101 → 93**
    (leaves open 82; `LeavesGen.lean` 403 instances).
- S6 TX second hand (P2Summaries, 2026-11-27): (1) Cuts.lean assertion fix (Main-approved, S6.6
  wrong-assertion rule): `OuterWalked`/`KeysWalked` carry `WalkFits`/`KeysFits` (HeaderFits of
  every call the rest of the walk reaches; from `Domain` at 068_3), since `EntryOk`/`AKeyStore`
  length facts need no-wrap and only `Domain` gives it; lemmas `fits_bounds`, `fits_rest`,
  `keysWalk_fuel`, `entriesWalk_fuel`, `walkFits_head/entry/tail`, `keysFits_head/tail`.
  (2) `Leaves2.lean`: `oom_err`, `rest_keep2`, `ed_congr` + `edsame_of` (EntryDone across a callee
  whose footprint is free stack / scratch / `Priv L` / other live blocks), `growing_keep`,
  `common_congr`, `alloc_congr`; leaves 1f8_0, 25c_0, 3d4_1, 340_0 (dead), 4a0_1, 400_0.
  Counts: 68 items, 10 auto, 38 manual, 20 open. Found: `Site428` requires `Copied` hence
  `Growing`'s `s11 = ec`, but leaf 400_1 sets `s11 := ec << 5` before the `free` call, so
  400_1 is unprovable until `Site428` drops that register fact (fix in Cuts.lean: move
  `m.reg 27 = o.ec` out of `Growing` into `Allocated`/`Site33c`/`Site3d0`, give `Site428` a
  copy of `Copied` without it; adjust `ret_340`/`ret_400`/`ret_42c` indices).
- S6 TX third hand (TXLeavesB, 2026-11-27): `Fn/TX/Leaves3.lean` (imports Leaves2, imported by
  Proof.lean and Grow.lean) closes leaves 068_2, 068_3, 0d8_2, 10c_3, 15c_2, 15c_3, 1a0_3,
  230_0, 230_1. Reusable: `towned_pre`/`f1_pre_tx` (callee preconditions at TX call sites),
  `after068`, `after15c`, `after230` (`slot_same`, `slot_bytes`), `frame_only`, `sl_apart`,
  `outer_frame_keep`, `ie_keep`, `ret10c'`/`ret1a0'`, input copies (`leaf_bytes`,
  `byteOf_byteList`, `byteOf_sext32`, `input_byte`, `slot_word`), `dec_ptr_str`, `dec_hpos`.
  The generic write-leaf helpers moved to Leaves2 (TXLeavesC). Proof build at 00fdea01 had 14 open;
  1f8_1 and 4a0_0 went back to TXLeavesC unstarted.
- S6 TX third hand (TXLeavesC, 2026-11-27): Cuts.lean: `s11 = ec` moved out of `Growing` into
  `Site33c`/`Site3d0`/`Site3fc` (the `free` leaf overwrites `s11`; `Copied`/`Allocated`
  unchanged). `Fn/TX/Grow.lean` closes 3d4_0, 400_1, 42c_0, 25c_1, 25c_4, 25c_5, 340_2;
  `Fn/TX/Finish.lean` closes 460_0, 460_1. Reusable: `live_of_heap` (new blocks are in
  `Priv g.L` via `arena_split`), `erase_perm`, `live_perm`, `Grown`/`ELNoHdr`/`grown_keep`
  (EntryDone without header/copy B), `ret25c`, `grow25c` (+`growS_eval`), `ret400_copied`,
  `at42c`, `after460`, `walked_step`, `frame_leaf_so`, `fr_in`, `wr_miss`, `edsame_frame`,
  `leaf_copy`, `fw_same`, `cframe_keep`, `callee_frame`, `memcpy_pre`, `ctx_eval`, `shl5/3/40`.
  Still open: 4a0_0 (success exit; needs an `ok_post` analogue of `error_post` with the
  `OutcomeImage .ok` heap `L.erase (ep,40ec) ++ [(p',40n)] ~ g.L ++ returnedBlocks`) and
  1f8_1, which is BLOCKED by F1's contract: `F1.Post`'s no-growth branch (`req ≤ c`) does not
  state `BytesAt m' p items`, while its `SameOutside` lets F1 write the list buffer, so the keys
  stored so far are not known after `ensureTotalCapacity` returns. Fix: add `BytesAt m' p items`
  to that branch of `F1.Post` (Fn/F1/Spec.lean) and reprove it in F1 (the early-exit path writes
  only its frame). TX.reach / tx_spec / tx_sail / compliance not assembled.
- S6 TX finish (TXFinish, 2026-11-27): F1's contract is not changed (rule 7); its plan's Post is
  `PostKeep := Post ∧ (req ≤ capacity → BytesAt m' p items)` (`Fn/F1/Vc.lean`): leaf 0 (no
  growth) writes only F1's frame and the header (its `InWritable` is frame ∪ header, the buffer
  is apart by `oldNotOwn`), the other exits grow or fail and take the conjunct vacuously.
  `f1_spec_keep` (new) is `F1.reach`; `f1_spec` is derived by dropping the conjunct
  (`git diff 7a9e7da8 -- Fn/F1/Spec.lean`: no statement change). TX's `f1C` uses
  `f1_spec_keep`. `Fn/TX/Room.lean`: `after1f8` (the keys loop state after F1 returned 0, both
  branches; grown buffer `{p', grown(n+1)}` via `live_of_heap`/`erase_perm`, footprint through
  `edsame_of`), `ie_same`, leaf 1f8_1. `Fn/TX/Vc.lean`: `error_post` refactored onto
  `exit_post` (epilogue, registers, `rest`), `ok_post` (`OutcomeImage .ok` from `okWrites` and a
  live list `L ~ g.L ++ returnedBlocks`). `Fn/TX/Done.lean`: `accepted_of` (walked payload →
  `candidate = accepted done (itemConsumed h p)`), leaf 4a0_0 (F5's empty and success branches;
  keys slices survive F5 by `live_apart`). `zesu_assemble TX`: 68 items, 10 auto, 58 manual,
  0 open → `TX.reach`. `tx_spec : Spec zesuImage 0x80000000 bound (Pre A g) (Post A g)` with
  `bound := 32·2^30 + 424` (`len_le`: the input is in the input buffer or RAM); `tx_sail`
  (`Fn/TX/Sail.lean`). Compliance: `Compliance/TX.lean`, `TXSail.lean` taken from exec-spike
  (258a3dba, unchanged since), `tx_compliance`/`tx_compliance_sail` specialise the `_of` forms
  to `tx_spec`; `zesu-status` finds compliance theorems under `ZesuExec.Compliance.<F>`
  (`complianceName`). Axioms guards for `f1_spec_keep`, `TX.reach`, `tx_spec`, `tx_sail` and the
  five compliance theorems. `lake build` OK; `make -C tools/zmap map`; `tools/verify.sh` all PASS;
  `zmap show f_80000000`: closed+compliance.
- S7 cont. (DTFFinish, 2026-11-27, branch `dtf`): contract domain, entry/jump leaves, data copies,
  item checks. **Counts before → after: manual 554 → 580, auto 0, open 93 → 67** (leaves open 82 →
  63, cut lemmas open 11 → 4).
  - Contract (coordinator-approved, STATEMENTS § DTF point 6 settled): `Domain` gains `Fits`
    (`ItemsFit`/`fieldCount`: `TX.HeaderFits` of the first `fieldCount t` top-level items and of the
    items of list payloads, two levels deep); `Domain` stays one `Pre` conjunct, no index change.
    The 19 DTF snapshots' payloads satisfy `Fits` (scratch: `decide +kernel` over a `Bool` mirror,
    not committed).
  - `leaf_gen`'s call branch is per callee kind (`argsOk`, `call_idx`): `decodeItem`, `alloc`
    (size a literal or the outcome's length of a fitting item: `fit_of_arms`, `out_ptr` with
    `armsFit`), `memcpy` (`memcpyArgs`: zero length by the leaf's condition, or the alloc's new
    block with the kept item length/pointer). 5 data alloc calls, 10 data memcpy calls.
  - Assertions (`Cuts.lean`): `FieldVal`/`FieldsOk` (item payload pointer/length, conditional on the
    item decoding) with `siteFields` (the data length/pointer across the 5 alloc calls; `fieldsFrom`
    in `leaf_gen`); `IdxOk .memcpy = MemDst` (nothing, or bytes of one of DTF's blocks); `ret_memcpy`
    and `cut_ret` for the 7 memcpy return sites. `Chk`/`armChecks`/`ChecksOk` (open assertion item
    2: the first `chkCount rest` items pass their helper's check) in `PlainA` and `SiteA`, kept by
    `chkStep` in `leaf_gen` (all 120 item advances match their check patterns; TX's accepted access
    list via `tx_rest_al`). No new item closes with it yet; it is what the TX call leaves need
    (`accessListInput` = the payload after the checked typed head, for `TX.Domain`).
  - Hand leaves: `Entry.lean` (entry → `0x80000574`, `common_entry`), `Jump.lean` (dispatch,
    `table_word`/`ArmCheck` by `decide`, `common_leaf_of` + `inWritable_owned_ro` for the read-only
    region 4).
  - Open (67): 4 TX call leaves (need `accessListInput` from `ChecksOk` and a `TX.Pre` builder at
    DTF's call site); hash-list loop (12 leaves, F1/F4 return cuts: list buffer state, CUTS item 3);
    authorization list (~45 leaves, 2 `free` return cuts); 2 success writes (field values, step 4).
- S7 cont. (DTFLists, 2026-11-27, branch `dtf`): TX call leaves, F1/F4 return sites, hash-list
  loop state and its first leaves. **Counts before → after: manual 580 → 592, auto 0, open 67 → 55**
  (leaves open 63 → 53, cut lemmas open 4 → 2). No contract change (coordinator: `Domain`'s TX part
  kept).
  - Typed head (`Head.lean`): `ChecksL`/`Reads`/`StepOk`, `head_reads`, `al_input` (checked and
    fitting typed head ⇒ `accessListInput t payload = some (payload.drop c)`); `fits_at` moved here.
  - `Gen.lean`: `tx_pre_dtf` (`TX.Pre` at DTF's call from the site's result/`rest` slots, the
    input, `Domain` via `al_input`, the live list), `txArgs` in `argsOk`, `call_idx` TX branch (takes
    the site's arms and checks), `allowed_le`/`tx_ret_len`/`retLen`/`ret_len` (TX return budget: TX
    consumes at most its input). Leaves `80001a5c_0`, `80001c84_0`, `80001d40_0`, `80001eb0_0`.
  - F1/F4 (`Cuts.lean`, `Ret.lean`): F1's callee is `f1_spec_keep`; `IdxOk` f1/f4 states the list
    buffer is one of DTF's blocks (`BufOwn`); `SiteFine`/`Keeps` f1/f4, `ret_f1`/`ret_f4` with
    `live_erase`/`live_drop`/`live_swap`. Cut lemmas `0x8000211c`, `0x80002180`; leaves
    `8000211c_0`, `80002180_0`, `80002180_1` by `leaf_gen`.
  - Hash-list loop (CUTS item 3, arm 3): `ListHdr`, `HashList`, `HashLoop`, `HashItem` in
    `Cuts.lean`; `Extra 0x800020ac = HashLoop`, `Extra 0x80002138 = SlotOk ∧ HashItem 1`; `SiteA`
    gains `SiteX` (`0x800020c0`, `0x8000211c`), `leaf_gen` builds it where `noSiteX`. `Hand.lean`:
    `leaf_at_x`/`leaf_call_x` (`leaf_gen` with the target's `Extra`/budget or the callee index,
    `SiteX` and return budget as hypotheses). `Hash.lean`: `ctx_*` keep lemmas, `f2_pre_cur`,
    `f4_pre_dtf` (`apart_priv`, `bytesOf`), leaves `800020ac_0`, `80002064_3`, `80002064_2`.
  - Open (55): hash loop 4 leaves (`800020c0_3`, `8000211c_1`, `80002138_0`, `80002138_1`; what
    each needs: `OPEN/DTF/CUTS.md` "Hash-list loop"); authorization list (~45 leaves, `free`
    return cuts `0x80002a6c`, `0x80002f14`); 2 success writes (field values, step 4).
  - Checks: `lake build` (311 jobs) passes; `Vc.lean` not touched in its `zesu_simp`/`zesu_fact`
    sets; no `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`, no `maxHeartbeats` change.
- S7 cont. (DTFAuth, 2026-11-28, branch `dtf`): hash-list loop closed, authorization-list state.
  **Counts before → after: manual 592 → 594, auto 0, open 55 → 53** (closed 5: `800020c0_3`,
  `8000211c_1`, `80002138_0`, `80002138_1`, `80001ccc_3`; reopened 3 self-loop leaves
  `80002690_0`, `80002710_0`, `80002868_0` by the `.beL` budget fix).
  - Hand: `CoreChk0`, `leaf_at_xo`/`leaf_call_xo` (obligations as a hypothesis).
  - Hash loop: `HashF1.lean` (`res_words`, `hash_item`, `f1_pre_dtf`), `HashSlot.lean`
    (`hash_f1` from F1 `PostKeep`, `hdr_slot`), `Slot.lean` (`common_slot`: leaves from a store
    cut), `HashStore.lean` (both store leaves). `SiteX 0x800020c0` gains `a1/a2 = s7/s6`,
    `0x8000211c` `a2 = s9 + 1`; `Extra 0x80002138` gains `HashSlot`.
  - Authorization list: state `AuthList/AuthOut/AuthBuf/AuthLoop/AuthPre/AuthTup/AddrOk/AuthEnd/
    CurSlice`, `AuthExtra`/`AuthSite` (`noExtra`/`noSiteX` via `extra_of_no`/`siteX_of_no`);
    `Inner.beL` for the five byte loops inside the list loop (their `.be` budget dropped the list
    term: no exit leaf could hold). `AuthLib.lean`, `AuthFront.lean` (`80001ccc_3`). Open front
    leaves and what each needs: `OPEN/DTF/CUTS.md` § Authorization-list loop.
  - Blocker (STATEMENTS.md § DTF point 7, coordinator asking the user): alloc/free with log2
    alignment 4 on the tuple buffer; 4 leaves false under `altFlMaxLog2Alignment = 3`.
  - Checks: `lake build` (317 jobs) and `tools/verify.sh` pass after `make -C tools/zmap map`; no
    `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`, no `maxHeartbeats` change, no
    `zesu_simp`/`zesu_fact` lemma added.
- S7 cont. (DTFAuth2, 2026-11-28, branch `dtf`): allocator alignment bound, `.beL` loop step,
  back-half state. **Counts before → after: manual 594 → 597, auto 0, open 53 → 50** (closed 8:
  `80002574_0`, `80002690_0`, `80002710_0`, `8000279c_0`, `80002868_0`, `cut_80002a6c`,
  `cut_80002f14`, `80002f14_0`; reopened 5: `80001ccc_2`, `800022e4_0`, `80002c68_0`,
  `80002f54_0`, `80002f54_1`, whose targets now carry the `toOwnedSlice` state).
  - Trust-base change (user-approved; commit `9285684f`): `alloc_spec`/`free_spec` log2 alignment
    `≤ 4` (was 3, as zesislar's `altFlMaxLog2Alignment`); evidence from `alt_fl_alloc.zig` and the
    ELF in STATEMENTS.md; F1/F4/F5/TX/DTF restated, `AllocModel` unchanged.
  - `.beL` factor 22 (chainId/r loops take 22 instructions a byte), `K` raised along paths into
    the list loop; `AuthStep.lean` (`leaf_beL`, `curOblL`, `loopExtra_keep`); back-half state,
    `SiteX` with the callee index, `IdxOk .free`, `ret_free`/`cut_both` (`OPEN/DTF/CUTS.md`).
  - Checks: `lake build` (318 jobs) and `tools/verify.sh` pass after `make -C tools/zmap map`; no
    `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`, no `maxHeartbeats` change, no
    `zesu_simp`/`zesu_fact` lemma added.
- S7 cont. (DTFAuth3, 2026-11-28, branch `dtf`): authorization-list loop closed, error write.
  **Counts before → after: manual 597 → 646, auto 0, open 50 → 1** (closed 49 leaves: the 8 exits
  after the last field, 13 growth/slot leaves, 3 store leaves, 8 `toOwnedSlice` leaves incl. the 5
  reopened by DTFAuth2 and `80001ccc_2`, 16 front leaves, `80001400_0`; 5 leaves into
  `0x80001400` reopened by its new `Extra` and re-closed by hand).
  - Files: `AuthBack.lean` (draft fixed), `AuthExit.lean`, `AuthGrow.lean`, `AuthStore.lean`,
    `AuthOwn.lean`, `AuthFields.lean` (subagent DTFAuth3.DTFFront), `ErrWrite.lean`
    (`OPEN/DTF/CUTS.md` § Authorization-list loop, § Error write).
  - Allocator-alignment leaves (`800029c8_2`, `800022e4_1`, `80002a38_1`, `80002ee0_1`) closed
    under the bound 4.
  - Assertion change: `AuthExtra 0x80001400` := `a0 = 3` (TX writes error code 0 or 3: `tx_err`);
    `LeavesGen.lean` regenerated (`gen_leaves.py`, 5 instances fewer).
  - Budgets: no change (several leaves use exactly the slack: `80002868_3` (remap), `800029c8_2`
    (alloc), `80002a38_1` (free), four front leaves).
  - Open (1): the success write `80002dc4_0` — field values, buffers' bytes and the bridge to
    `decode` (CUTS.md § Open); so `DTF.reach`, `dtf_spec`, `dtf_sail` and the `Axioms.lean` guards
    are not attempted.
  - Checks: `lake build` (325 jobs) and `tools/verify.sh` pass after `make -C tools/zmap map`; no
    `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`, no `maxHeartbeats` change, no
    `zesu_simp`/`zesu_fact` lemma added.
- S10 tracking (S10Tracking, 2026-11-28, branch `tracking`): gate passed in the worktree:
  `make -C tools/zmap map test` (41 tests) and `zmap check` pass; `COSTMODEL.md` has non-zero
  dollars for every item kind and the forecast table.
  - S10.1 `tools/zmap/cost.py`: one row per model request from the session logs of
    `map/sessions.json` (assistant messages and `model_usage` side requests; 0 lines without
    usage). Ledger schema 2 (`zmap ledger start/stop/open`, items keyed by agent and id);
    `zmap ledger log` removed. `zmap cost backfill` costed the 1642 schema-1 rows once
    (`map/backfill.jsonl`, $465); `make map` backfills rows added later. Session dollars $713,
    inside items $472, unattributed $240 (34%; per agent in `COSTMODEL.md`, `zmap cost agents`).
  - S10.2 `zesu-status`: per item theorem name, file, lines, closing rule (`auto:infeasible`,
    `auto:path`, `auto:cut`, `+facts`; `manual`); statement hashes (spec, pre, post, cuts,
    callees); non-`Pre` hypotheses with the `Spec` entries they assume; `pre_nonvacuous` /
    `post_snapshot` names; `Post`'s package constants (merge computes `meaning_link`).
  - S10.3 `tools/buildstat.py`: 116 modules, -j 16: wall 1447 s, CPU 1631 s, peak 4.3 GB
    (`map/build.json`).
  - S10.4-6 `merge` writes `map/metrics.json` (11 groups) and a `map/history.jsonl` line per
    commit; classes; state rule: F1, F4, F5, TX `closed-on-assumptions` (rest on `alloc`,
    `free`). Forecast p25/p50/p75 $3.4k/$10.8k/$40.4k for 9986 open cut points; 90% of them in a
    class with no closed sample.
  - S10.7 `zmap brief`, `zmap metrics --group`, `zmap check` (in `tools/verify.sh`);
    `map/waivers.json` waives the nine pre-revision functions.
- S7 cont. (DTFAuth3, 2026-11-28, branch `dtf`, after merging exec-spike S10.1): field-value
  carry, stage 1 (coordinator decision: generic carry before the assertion change). **Counts
  before → after: manual 646 → 646, open 1 → 1** (no leaf reopened: the cut field table is empty).
  - Measured: 155 of 161 cuts lie on paths to `0x80002dc4`; 297 leaves target them (236
    `leaf_gen` instances, 61 hand proofs) — the reopen footprint without a generic carry.
  - `FieldVal` kinds `ptr`/`len`/`num k n i`/`nz`/`raw`/`acc`; arm-guarded entries; `PlainA` gains
    `FieldsOk σ m (cutFields d.pc)` (`cutFieldsTable = []`); `fieldsCarry` (vacuous, kept,
    from the `decodeItem` result, loop entry/step/exit) with `fieldsCarry_sound`, checked in
    `GenCheck`, `AtChk`, `CallChk` (`Fields.lean`, `Gen.lean`, `Hand.lean`; subagent
    DTFAuth3.DTFFields1). Smoke test (legacy nonce, not committed): 42/42 leaves pass.
  - Next (stage 2): `shape.py` emits guarded rows arm by arm; rules for the address copy and
    sub-word stores; then `Extra 0x80002dc4` and the bridge to `decode`/`TxAt`; buffer bytes
    (CUTS.md § Open).
  - Checks: `lake build ZesuExec.Fn.DTF.Reach` (647 items, 646 manual, 1 open), `tools/verify.sh`
    pass; no `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`, no `maxHeartbeats` change.
- S7 cont. (DTFFieldsB, 2026-11-28, branch `dtf`): field rows, stage 2 steps 1-3 (arms 0-2
  committed), bridge lemmas. **Counts before → after: manual 646 → 646, open 1 → 1** after each
  arm step (arm 0: 281 entries; arms 0-1: 592; arms 0-2: 963; each: `gen_leaves.py` 415 instances,
  `lake build ZesuExec.Fn.DTF.Reach` 647 items, 646 manual, 1 open).
  - `OPEN/DTF/shape.py --fields <arms>` runs `OPEN/DTF/fields_infer.lean` (greatest-fixpoint
    must-analysis over the leaves with `Gen.lean`'s own `fieldOk`, per arm; backward pruning from
    the entries at `0x80002dc4` and the allocator sites' copy arguments; a final pass re-checks every
    leaf's packed row) and writes `ZesuExec/Fn/DTF/Rows.lean` (generated; types in `Field.lean`).
  - Carry rules (`Gen.lean`): `guardOk` also accepts "every arm of the target's guard reaching the
    source is in the source's guard"; clamp literals compared mod 2^64 (u128 limb 0); address copy:
    `raw` from bytes of a 20-byte payload read at the outcome pointer (`payBytes`) and zero bytes of
    an empty one (`zeroBytes`); sub-word loads/stores: `rawKept` compares bytes (`Fields.lean`
    `byteAt`, `byteAt_sound`); both-kind cuts (`0x80002a6c`) take the `cutFields` entries the call
    site also states (`srcFieldsOf`). `keptOk`/`keptOk_sound` factor the source-only rules;
    `Slot.lean` `keptCarry` for store-cut sources (no `Ctx`), `Keep.lean` `loc_word_eval0`.
  - Hand proofs: `CallFacts.fields` (the call site's `FieldsOk`, from `CallChk`) replaces the
    eleven `siteFields … = []` proofs; `AuthFields.field_call` lost its `hfl`; `Jump`'s `ArmCheck`
    checks the arm heads' rows are empty.
  - Measured (all arms, not committed): 2481 entries; every scalar field of every arm reaches
    `0x80002dc4` at the locations the success write reads, except legacy `chainId` (`s10`), its tag
    (`a4`) and `v` (`s7`), computed from `vRaw` in the leaves `0x80001fac_3..5`, `0x80002004_1..3`.
    Arm 3 rows break `HashStore.lean` (the store cut's two leaves use `fieldsOk_nil`/`siteFields
    0x80002180 = []`; replace by `keptCarry_sound … (by decide)` with `store_src` returning the
    source's `FieldsOk`), same for `AuthStore.lean` with arm 4.
  - `Bridge.lean`: `StepV`/`ReadsV` values of the field helpers (`numOf`, `payOf`, `addrOf`, `alOf`),
    `body_legacy`, `head_run`, `body_typed`, `body_blob`, `body_auth`, `decode_legacy`,
    `decode_typed` (`decode t b = some (legacyOf/typedOf …)` from `ChecksL (armChecks t) b`).
    `restOf` is irreducible (nested ones unfold to exponentially many `F2.decode`s).
  - Not done: arms 3-4 rows committed, legacy `v` values, `Extra 0x80002dc4` (`ChecksOk σ
    (fieldCount σ.t)` plus buffers), the 16 leaves into `0x80002db8/dbc/dc4` by hand, `TxAt` from
    the stores, the buffers (data copy, access list image, hashes, tuples) — CUTS.md § Open.
- S9.3 step 1 (S9Viewer, 2026-11-28, branch `viewer`): S9.1 viewer measured before any change,
  in omp's managed headless Chromium 157 on this machine (WebGL 2 via ANGLE), 1365x768 window,
  site served from `map/site` on a scratch port. Pan = one d3-zoom `translateBy` per animation
  frame for 3 s; fps = frames / seconds. First frame = `openFn` (the double-click handler) until
  the fitted function is drawn and one more frame has passed.
  - program level: pan 33.4 fps (worst frame 43 ms); layer change proof->meaning 81 ms,
    meaning->proof 41 ms; selecting a function 56 ms.
  - `f_8001e8fc` (2,690 blocks, `data/fn` file 2.54 MB, Canvas path): first frame 241 ms;
    pan 36.8 fps at zoom 0.6, 20.3 fps at zoom 0.1 (worst frame 51 ms).
- S9.3 gate (S9Viewer, 2026-11-28, branch `viewer`): WebGL renderer in. `graph.html` draws both
  levels into one PixiJS 8.23.0 stage (`vendor/pixi.min.js`, sha256 in `vendor/README.md`); the
  SVG and Canvas 2D code is deleted; D3 keeps zoom, quadtrees and the HTML panels. Scenes are
  built once per view (program once; each function once, cached); clicks, hovers, layer, badge
  and size changes set tint, alpha, visibility (size redraws node circles); pan and zoom set the
  stage transform. Culling via `PIXI.Culler` (labels, nodes, edges, 1200 px tiles of blocks and
  CFG edges); bitmap-font labels, glyphs and cut labels hidden below zoom 0.35. Hit-testing
  through d3 quadtrees over block, stub and node rectangles and edge samples; no per-object
  listeners. `data/fn/<id>.js` now holds flat arrays (largest 463 KB, was 2.54 MB);
  disassembly, source lines and the card are in `data/fn/<id>.detail.js` (largest 829 KB),
  loaded when a block or the card opens. No WebGL context: one line, no second renderer.
  Two fixes found by measuring: dashed long call/return routes made 2.5 M stroke primitives
  (17 M indices per frame on `f_8001e8fc`, 2.1 s first frame) and are now solid; MSAA and
  translucent program edges halved software-WebGL frame rates and are off (edge colours are
  pre-mixed with the background).
  Before -> after, `f_8001e8fc`, same harness as step 1, 1365x768:
  - omp's managed headless Chromium (the step-1 browser; WebGL there is software, SwiftShader):
    first frame 241 -> 215-231 ms; pan at zoom 0.6 36.8 -> 49.3-52.3 fps, at zoom 0.1 20.3 ->
    59.9 fps; program layer change 81/41 -> 47/45 ms (1.2 ms of it JavaScript, the rest one
    software-rasterised frame); program pan 33.4 -> 20 fps (not gated; software raster of 1,095
    curved edges is the top cost, JavaScript per frame is about 3 ms).
  - `/usr/bin/chromium` 157 with this machine's GPU (`--enable-gpu --ignore-gpu-blocklist
    --use-angle=vulkan`, ANGLE Vulkan on the RTX 5090): first frame 226 -> 165 ms; pan at zoom
    1.5/0.6/0.1/0.03: 54.7/50.1/25.5/4.7 -> 60/60/59.9/60 fps; program pan 11.1 -> 60 fps;
    layer change 94 -> 16 ms (one frame); selection 95 -> 27 ms.
  Gate: on the GPU browser every number passes; on the software-WebGL browser first frame and
  layer change pass and pan at zoom 0.6 sits at the 50 fps line (49-52 over runs). No main
  per-function file exceeds 1 MB (test). S9.1 screenshots retaken in `map/site/shots/` (same
  content; `fn-decodeTxFields-webgl.png` replaces the Canvas one). `make -C tools/zmap map test`
  passes (54 tests).
- S12b Sail model regeneration (SailRegen, 2026-11-28, branch `sailregen` from `e4b99948`):
  both S12 defects fixed at their source; the 9 open forms added.
  - Root cause of `srai`: `shift_bits_right_arith` in sail-riscv's `prelude.sail` calls
    `sail_arith_shiftright` correctly; Sail 0.20.1's `lib/vector.sail` binds that builtin to
    `BitVec.rotateRight` for Lean (the C/OCaml binding `arith_shiftr` is right). Upstream fixed it
    in rems-project/sail `895028208155` ("Correct Lean asr builtin", in 0.20.2). Fix: that hunk
    as `sail/00-sail-lean-asr.patch`, applied to `pkgs.ocamlPackages.sail` (`zesuSailCompiler`
    in `nix/proof.nix`); bumping to 0.20.2 was not done (would change unrelated generated code).
  - Regeneration: `zesuSailRiscvRaw` uses the patched compiler and
    `-DSAIL_MODULES=main;I_insts;M_insts;Zba;Zbb;Zbs;Zbkb` (no `Zbc`); `01`/`02` patches
    unchanged. `nix build .#zesuSailRiscvLean` 7.5 min (Lean generation 7:18), output
    `/nix/store/ra4gifmv…-zesu-sail-riscv-lean-rv64-regenerated` copied over
    `sail-riscv-lean/` (5 new files `BextTypes ZbaInsts ZbbInsts ZbkbInsts ZbsInsts`; most others
    differ only by new `open`s and renumbered type-quantifier names; `InstsEnd` gains the Zb*
    decode clauses and executes). `zesuSailRiscvLeanRegenerationCheck` passes. Versions and
    commands in `sail/PROVENANCE.md`.
  - Re-proofs: only `ZesuExec/Sail/Decode.lean` broke (`maximum recursion depth` in `dec_tac`'s
    `simp` on the deeper clause chain); `set_option maxRecDepth 8192` there. Everything else,
    including `sail_step_sim`, `Misaligned.lean`, every `*_sail` and compliance theorem, built
    unchanged; `tools/verify.sh` passed; difftest 80/80 agree (before the forms).
  - Forms (`srai` first, commit `127b5c9c`; then `rev8 maxu pack packh bext bset bclri clz`):
    decoder, `Machine.exec` (`Machine.rev8` by shifts and masks; `clz` is `BitVec.clz`; `bext`
    as `if x &&& 1 <<< k = 0 then 0 else 1`), new `BinOp`s `sra rev8 maxu pack packh bext bset
    bclr clz` (`rev8`/`clz` ignore the second operand), `stepI`/`stepI_sound`, `dec_<form>`,
    `sim_<form>` (bit-manipulation forms in the new `Sail/Forms/Bitmanip.lean`: result functions
    copying the generated `execute_*` bodies, `execute_*_run` contracts, agreement lemmas; the
    `rev8` loop is unrolled with `IntRange.forIn'.loop` and closed bitwise by a 64-way case split),
    tests (`Test/Sym.lean` 70 forms, two ELF samples per form in `decode_s12_samples`). Decoder
    notes: Zbb/Zbs are gated by `currentlyEnabled Ext_B = misa.B`, so `Configured.misa` (and
    `configuredB`) now also fix `_get_Misa_B v = 1`; `dec_bclri` needs the fact that bits
    20..31 are not one of the Zbb unary constants, `dec_pack` a case split on the RV32 `zext.h`
    clause (`pack` with `rs2 = 0`, guarded by `xlen == 32`). `decide` now shows
    `shiftIopResult .SRAI 1 1 = 0` (regression examples after `shiftI_srai`).
  - Measures (forced `zmap build`; the committed `static.json` had pre-S12 `FORMS`, so the
    S12-era map showed 141 blocked): target `blocked` 36 → 30, any blocker 37 → 31, blocked only
    by non-CSR forms 6 → 0; target functions with an unsupported-form blocker 24 → 16 (all
    CSR); whole map `blocked` 135 → 122. Full `lake build` 330 jobs, 12 min 17 s.
  - Three-way difftest after the forms: 80/80 snapshots (F1, F2, TX, DTF) `agree`, with
    `configuredB` (now including `misa.B = 1`) on every initial state. No function of the image
    uses an added form, so the difftest is a regression check of the new model, not of the forms.
  - Ledger: ids 22 (regeneration, 22 min), 23 (`srai`, 18 min), 24 (`rev8`, 19 min, carries the
    shared time of the eight Zb* forms), 25–31 (the other seven, no own time), 32 (gate).
- S12 instruction forms (S12Forms, 2026-11-28, branch `s12` from `adcabc3e`): 14 of the 23
  non-CSR forms added; 9 left unsupported under the contingency; `unimp` handled.
  - Added, each with decoder case, `Machine.exec` case, `stepI` case, `stepI_sound` case, Sail
    decode lemma `dec_<form>`, Sail simulation `sim_<form>` (in `sail_step_sim`), an executor
    test (`Test/Sym.lean`, two operand shapes for most) and an ELF sample word
    (`Test/Decode.lean` `decode_s12_samples`): `xor addiw bge lwu srliw subw lh ori srl divu
    remu slliw slti slt`. New `BinOp`s `divu remu slt`; word forms use `mkSext 32`. `divu`/`remu`
    needed the `funct3` bit facts in `dec_<form>` (the generated decoder splits bit 12).
  - Unsupported (`OPEN/forms/`): `srai` — the generated `shift_bits_right_arith` is
    `BitVec.rotateRight` (`sail-riscv-lean/.../Prelude.lean:381`), so the model's `srai`/`sra`/
    `sraiw`/`sraw` rotate (`srai 1, 1` = `2^63`, checked by `decide`); `sim_srai` is false for the
    RISC-V shift. `maxu packh pack rev8 bext bset bclri clz`: the compiled model has no Zbb/Zbkb/
    Zbs instructions (`inductive instruction` lacks them; `currentlyEnabled` has no clause), so the
    model decodes them as `ILLEGAL`.
  - `unimp`: before, `Sym.go` returned `none` for the whole run at an undecodable word (no plan
    at all, not an assumption). Now it ends the path with a leaf whose obligations include the new
    `Oblig.unreachable pc` (`holds = False`): `LeafGoal` then asks for the path to be infeasible.
    Same in `Summary.goW`; `go_sound`, `goW_follow/calls/sound` re-proved. `analyze.py` `TRAPS`
    stops `unimp` blocking a function. `Fn/Preserve.lean` (exhaustive on `Instr`) gained the new
    load and branch names (mechanical; no other `Fn/` or `Vc/` file changed).
  - Measures (`zmap build` forced, then `make -C tools/zmap map`): target functions in state
    `blocked` 132 → 33 (`ready` 18 → 32, `waiting` 44 → 129); with any blocker 133 → 34; blocked
    only by non-CSR forms 103 → 4. Cost per form (ledger ids 2–16): closed forms $0.30–$1.31,
    mean $0.52, 1–3 min each ($7.23 for 14); `srai` $0.62 (open); the 8 bit-manipulation forms
    share one item, $0.39 (open); `unimp` $3.86 (includes the 13 min full build). Core chain
    build per form ~25 s; full `lake build` (491
    jobs) 12 min 47 s, passes; `tools/verify.sh` passes.
  - Three-way difftest: no function of the image uses any added form (the image tables hold none
    of their mnemonics), so none applies. Regression: `lake exe zesu-difftest` on all 80
    snapshots (F1, F2, TX, DTF) prints `agree`.
- S16 partial (S16Generic, 2026-11-28, branch `s16` from `f80e9854`): `mem.rotate__anon_8330`
  closed to Sail level; the other two rotate copies and both `mergeInPlace` copies not started
  (agent step budget).
  - Image: the five S16 functions added to `tools/gen_image.sh` and `Image/{Gen,Expected}.lean`
    regenerated (they were not in `zesuImage`; runs hit `unreachable`). Merge rule (agreed with
    Main): union of the `--functions` lists, rerun the script.
  - Shared, element-size-generic (`ZesuExec/Fn/Rotate/`): `Model.lean` (byte model `rev`/`revAt`,
    `rev_rotate`, per-byte swap lemma `slice_revAt_succ`), `Spec.lean` (`Cfg`, `Pre`, `Post`,
    `Common`, `post_slice`, non-vacuity witness `pre_witness`), `Cuts.lean` (cut states
    `S0/SO/SI/SE`, assertions `OuterA/InnerA/EpiA` over a copy's register-equation lists, step
    lemmas `inner_step/outer_step/entry_step/epi_post`, cut lemmas `cut0/cutO/cutI/cutE_facts`,
    budget readers), `Tac.lean` (leaf scripts `iprep/oprep/eprep`, `istep/ostep/estep`, `rgoal`,
    `wgoal`, `regs_tac`, `bud`), `Snap.lean` (`SnapOk`: `Post` on snapshot data).
  - Copy 8330 (`Fn/Rotate/C8330/`): `cfg`, 8 map cuts, register equations and budgets (`Vc.lean`),
    28 items (8 cut lemmas, 20 leaves) in `Leaves.lean`, every one a few lines of the shared
    tactics/lemmas; `zesu_auto` closed 0 of 28 (generic `leaf_auto` cannot see the slice
    model); `zesu_assemble` → `R8330.reach`; `r8330_spec`, `r8330_sail`, `pre_nonvacuous`,
    `post_snapshot` (kernel `decide` on 9 Unicorn snapshots, `tools/snap.py --fn R8330`,
    `tools/snap_post.py`); axioms guarded.
  - Found: `simp` with `BitVec.toNat_ofNat` on a 64-bit literal ≥ 2^63 builds a proof the kernel
    rejects ("deep recursion"); `add_big`/`mul_big` rewrite such literals to negations first.
  - Measures: ledger item 20 (contract, model, shared lemmas, assertions, 28 items) 45 min, item
    22 (contract rule) 5 min. Items per cut point 28/8 = 3.5. Automatic share 0/28. Reuse ratio
    not measured (no second copy yet). Lines: shared 1,207, copy-specific 603 (of which 73
    generated snapshot data).
  - Checks run: `lake build ZesuExec.Axioms zesu-difftest` passes (470 jobs, 13 min 21 s after the
    image change); `zesu-difftest --fn R8330` prints `agree` on all 9 snapshots (21–2,455
    transitions; sail = machine = unicorn); F2 regression snapshot `agree`. Not run: full
    `lake build`, `tools/verify.sh`, `make -C tools/zmap map test`.
- S11 automation (S11Auto, 2026-11-28, branch `s11`): `budget_auto` and `oblig_auto` as decision
  procedures; residual class `budget` closed on every leaf of the five plans; `oblig` partly.
  Contingency taken for the rest of `oblig` (goal shapes below). Whole-leaf auto counts unchanged.
  - `Vc/Tactics.lean`: `measure_norm` (unfolds `Nat`-valued non-recursive project definitions,
    `Env.base`, projections of such values, `List.getD` at numerals, `if` on closed conditions,
    `match` on constructors; closed `Nat`/`BitVec` terms become numerals by compiled evaluation,
    kernel-checked; goal and arithmetic hypotheses), `sym_rw` (rewrite with `Sym.eval env t = u`
    hypotheses), `assert_open` (unfold the assertion, split `∧`/`∃`/structures). `budget_auto` =
    `leaf_norm`, `measure_norm at *`, `omega` (or split `if`s). `oblig_auto` = `oblig_region`
    (normal form, `sym_rw`, hypothesis/`omega`/`bv_omega`/`region_arith`, then `assert_open`) |
    `zesu_apply` | the old fallback; goal grammar from 20 TX leaves plus DTF/F6 in its doc comment.
    `field_auto` gains a `Nat ≤` budget branch. `leaf_auto` is one rule (was four); `leafc_auto`
    gets the main path (`oblig_auto`, `budget_auto`, exit).
  - Cheap failure (the DTF lesson): `leaf_diag` now proves the leaf when its stages close and
    otherwise fails at the first open stage/conjunct; `zesu_auto`/`zesu_autow` run it once per leaf
    instead of `leaf_auto` then `leaf_diag`. `zesu_apply` skips `@[zesu_oblig]` lemmas whose `Env`
    head differs from the goal's (TX's oblig stage spent ~5 s per leaf unifying F1/F2/F6 lemmas).
    TX: `zesu_auto TX` moved from `Cuts.lean` (ran before any fact, 280 s) to the end of
    `Facts.lean`; `Proof.lean` no longer re-runs it; `@[zesu_simp] envP_init`, `envS_init` (`rfl`)
    so `common_ra` applies at `envP`/`envS` cuts.
  - Stage shares (per-leaf harness over every leaf, facts in scope; before → after): budget F1
    15/15, F2 17/17, F6 67/74 → 74/74, TX 25/51 → 51/51, DTF 0/486 → 486/486 (all: 124/643 →
    643/643); oblig (leaves with obligations) F1 6/6, F2 17/17, F6 20/27 → 27/27, TX 15/23 → 21/23,
    DTF 0/113 → 0/113 (all: 58/186 → 71/186). Whole leaves auto: 17/643 before and after.
  - Not closed (contingency; shapes): TX `10c_3`, `1a0_3`: `inBounds 4 off (var 40) 1 n`, the bound
    is the decoded item's payload length (decode semantics, `fits_bounds`); DTF 113 leaves:
    `inBounds 3 0 (var 42) 1 1` (byte loops) and `inBounds 3 off (var 156) 1 n` (call arguments)
    under the disjunctive assertion `plain ∧ PlainA ∨ ∃ s, site = some s ∧ RetA s`, the bound from
    `F2.Post`'s decoded header (`out_ptr`) or `CurOk`; ra alignment in F1/F2/F6 still needs their
    `@[zesu_oblig]` lemmas (no saved-`ra` fact; without the lemmas 4/6, 4/17, 6/27 close).
  - Hand proofs removed: 27 TX budget bullets (2 lines each) and 12 inline budget proofs now
    `budget_auto` (TX leaf files: 70 lines out, 39 in); `Test/Vc.lean`'s toy return leaf
    (23 lines) is now closed by `zesu_auto` (guards updated). `Test/Auto.lean`: positive and
    `fail_if_success` tests for both tactics (its garbled module doc repaired).
  - Build times (`lake env lean`, 23 modules concurrently, same machine, before → after): Fn/TX
    modules 366.0 → 92.3 s (Cuts 283.6 → 3.4, Facts 1.9 → 19.2, Proof 18.3 → 7.5); Fn/F6 132.4 →
    54.9 s (Vc 125.0 → 48.0); F1/Vc 45.7 → 19.5; F2/Vc 34.5 → 18.7; Test/Auto 18.4 → 10.7.
    DTF (read-only): `Fn/DTF/Vc` 307.7 s here vs 303.5 s in W with the old tactics (W's DTF cuts
    are newer); per-leaf tactic time of `zesu_auto` on DTF: old `leaf_auto` 180 s (old `leaf_diag`
    not measured) vs new `leaf_diag` 281 s, budget passing on all 486 leaves.
  - `lake build` 325 jobs OK; no `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`, no
    `maxHeartbeats` change. Ledger item 2 (S11Auto), $15.07 session.

## S13 (S13Alloc, partial)
- Free-list invariant `Fn/Alloc/Inv.lean` (`Alloc.Heap`/`Priv`/`Arena` from alt_fl_alloc.zig + FREELIST_ALLOC.md): AllocAssumptions fields `priv_not_live`, `heap_frame`, `live_ok`, `arena_split` are theorems; transitions `pop_ok`, `bump_ok`, `push_ok`, `erase_ok`; start-up `init_heap : Init m → Heap [] m`.
- `alloc_spec`/`alloc_sail` (0x80042494, bound 53) proved: plan AllocF, 9 cuts, 43 leaves, 52 items, 0 auto. Log2 alignment ≤ 4 proved from code (`ClassOk`, leafPB_inf).
- `free` (0x80041f38): plan FreeF (4 cuts, 32 leaves), all 4 cut theorems, entry-leaf lemma `leafFE` and J1 leaf proved; J2/push leaves drafted in `OPEN/s13/FreeLeaves.lean` (2 small errors). Not yet assembled.
- Not done: F1/F4/F5/TX/DTF rebuild, AllocModel deletion, non-vacuity alloc,free,alloc run, scratch_arena.*.
- S17 map precision (S17MapPrecision, 2026-11-28, branch `s17`): gate measured; `make -C
  tools/zmap test` passes (see GO.md § S17 for the tables).
  - `tools/zmap/precision.py`: one forward abstract interpretation per function (registers,
    frame slots, terms over entry arguments, read-only loads, bounded indices from byte loads,
    masks and `bltu`/`bgeu` bounds, small constant sets) gives each indirect call/jump a target
    term (`calls[].slice`). Kinds: `exact` (all values enumerated from constants and
    `.rodata`), `precondition` (an argument or a load chain from one; `targets` substituted from
    every caller's state, `targets_complete`), `unknown` (`reason`). Write summaries (argument,
    offset window) per function, least fixpoint over rounds; memcpy/memmove/memset modelled.
    `table-heuristic` is gone for calls; jumps use it only when nothing else applies (now none
    in the target set).
  - Indirect calls of the 458 sites: exact 49, precondition 392 (296 complete, 44 without a
    target), unknown 17. Jumps: runDispatch 174/174 and memset exact; 5 tables bounded by an
    argument. Recursive target functions 19 -> 7. Target set 206 -> 222 (vtable slots referenced
    by target code count for reachability). ready 18 -> 31, waiting 44 -> 38.
  - Irreducible: every multi-entry region listed (`irreducible_regions`); cycle cuts (`why:
    cycle`) +3 in `computeHash`, +3 in `sort.block.block__anon_10892`, 0 elsewhere; the
    `irreducible` blocker is removed.
- S9.4 gate (S9Viewer, 2026-11-28, branch `viewer`): source-centred main view; the page opens on
  it, Program and the control-flow view stay (`#view=program`, `#fn=`). Data: `vendor/dwarf.py`
  gains `inline_frames` (every out-of-line subprogram and its nested inlined subroutines with
  call file/line) and `line_rows`/`file_name` (moved from `hints.py`); `tools/zmap/source.py`
  assigns each target instruction to its innermost source function, a `compiler` bucket (frame
  but no line) or a `runtime` bucket (no debug code), keys source functions by declaration so a
  generic is one record, and builds source edges with sites (inlined, call, tail, indirect with
  resolution, accelerator with CSR); call and CSR sites are drawn from the innermost Zesu frame
  at the Zesu line that reached them. `zmap site --debug-object` writes `data/src/index.js`
  (1.7 MB) and 71 `data/src/file/<n>.js`; `layout.neighbourhood` orders each depth-one view.
  On the 222-function target set (after S17): 207,134 instructions; 723 source functions (540
  zesu, 183 std) plus 179 compiler and 29 runtime buckets and 14 accelerators; 13,314 inlined
  sites, 55 of them (0.41%) without a call-site line (DW_AT_call_line 0), drawn as `inlined`, no
  line; instructions without a source line (compiler bucket) 48,627 (23.5%). Missing file: `std/builtin.zig`
  (generated by Zig, not on disk), listed as missing, functions kept. Tests `test_source.py`
  (instruction ownership, location totals equal the target total, TX edges to `rlp.decodeItem`
  call and `alt_fl_alloc.alloc` indirect, site lines inside caller ranges, generics, closed
  rule); `make -C tools/zmap map test` passes (78 tests). Screenshots in `map/site/shots/`:
  `src-txAccessList`, `src-executeBlockStateless` (runtime and compiler folded),
  `src-drilldown-cfg` (`nibbles.hpEncode` inlined into `main.updMakeExtension`, 11 blocks
  highlighted), `src-meaning-layer`.
- S7 cont. (DTFFieldsB, 2026-11-28, branch `dtf`): field rows, stage 2 steps 1-3 (arms 0-2
  committed), bridge lemmas. **Counts before → after: manual 646 → 646, open 1 → 1** after each
  arm step (arm 0: 281 entries; arms 0-1: 592; arms 0-2: 963; each: `gen_leaves.py` 415 instances,
  `lake build ZesuExec.Fn.DTF.Reach` 647 items, 646 manual, 1 open).
  - `OPEN/DTF/shape.py --fields <arms>` runs `OPEN/DTF/fields_infer.lean` (greatest-fixpoint
    must-analysis over the leaves with `Gen.lean`'s own `fieldOk`, per arm; backward pruning from
    the entries at `0x80002dc4` and the allocator sites' copy arguments; a final pass re-checks every
    leaf's packed row) and writes `ZesuExec/Fn/DTF/Rows.lean` (generated; types in `Field.lean`).
  - Carry rules (`Gen.lean`): `guardOk` also accepts "every arm of the target's guard reaching the
    source is in the source's guard"; clamp literals compared mod 2^64 (u128 limb 0); address copy:
    `raw` from bytes of a 20-byte payload read at the outcome pointer (`payBytes`) and zero bytes of
    an empty one (`zeroBytes`); sub-word loads/stores: `rawKept` compares bytes (`Fields.lean`
    `byteAt`, `byteAt_sound`); both-kind cuts (`0x80002a6c`) take the `cutFields` entries the call
    site also states (`srcFieldsOf`). `keptOk`/`keptOk_sound` factor the source-only rules;
    `Slot.lean` `keptCarry` for store-cut sources (no `Ctx`), `Keep.lean` `loc_word_eval0`.
  - Hand proofs: `CallFacts.fields` (the call site's `FieldsOk`, from `CallChk`) replaces the
    eleven `siteFields … = []` proofs; `AuthFields.field_call` lost its `hfl`; `Jump`'s `ArmCheck`
    checks the arm heads' rows are empty.
  - Measured (all arms, not committed): 2481 entries; every scalar field of every arm reaches
    `0x80002dc4` at the locations the success write reads, except legacy `chainId` (`s10`), its tag
    (`a4`) and `v` (`s7`), computed from `vRaw` in the leaves `0x80001fac_3..5`, `0x80002004_1..3`.
    Arm 3 rows break `HashStore.lean` (the store cut's two leaves use `fieldsOk_nil`/`siteFields
    0x80002180 = []`; replace by `keptCarry_sound … (by decide)` with `store_src` returning the
    source's `FieldsOk`), same for `AuthStore.lean` with arm 4.
  - `Bridge.lean`: `StepV`/`ReadsV` values of the field helpers (`numOf`, `payOf`, `addrOf`, `alOf`),
    `body_legacy`, `head_run`, `body_typed`, `body_blob`, `body_auth`, `decode_legacy`,
    `decode_typed` (`decode t b = some (legacyOf/typedOf …)` from `ChecksL (armChecks t) b`).
    `restOf` is irreducible (nested ones unfold to exponentially many `F2.decode`s).
  - Not done: arms 3-4 rows committed, legacy `v` values, `Extra 0x80002dc4` (`ChecksOk σ
    (fieldCount σ.t)` plus buffers), the 16 leaves into `0x80002db8/dbc/dc4` by hand, `TxAt` from
    the stores, the buffers (data copy, access list image, hashes, tuples) — CUTS.md § Open.
- S9.4 feedback (S9Viewer, 2026-11-28, branch `viewer`): the page lands on the Zesu entry
  `root.main` (`zkvm/root.zig:46`, the first Zesu function reached from `_start` via
  `_zisk_main`), pinned as "★ main" at the top of the file tree and found by searching `main`;
  the tree opens the Zesu group and lists each file's functions. Navigation: every navigation
  (centre a function, open a control-flow view, select a block, change the source file, switch
  view) pushes a history entry with the whole view in the hash and `popstate` restores it;
  in-page ◀ ▶ and the list of visited places, Alt+Left/Alt+Right. Scripted check (GPU Chromium):
  main -> root.guestMain -> alt_fl_alloc.get -> Back -> Back -> Forward -> Alt+Right -> ◀ gave
  root.main, guestMain, get, guestMain, main, guestMain, get, guestMain (PASS). Call lines in the
  source are marked and clickable (enter the callee). Hand-written Zig highlighter (keywords,
  types, literals, builtins, strings, numbers, comments, calls; nothing vendored); layer colour
  as a gutter bar and faint background. Draggable splitters (source | stage | panel, drawer),
  sizes in localStorage. Linked hover: a source line lights the neighbour node and edge whose
  call site is on it, or in the control-flow view the blocks covering it; a node, label or block
  marks its lines with a dashed outline, scrolled into view after a 0.7 s hold. Neighbours are
  ordered by the line of their first call site (tested). Crisp drawing: renderer at the device
  pixel ratio with autoDensity and roundPixels (re-sized on DPR change), stage translation
  snapped to device pixels, label font rasterised at 1.5x the pixel ratio, source view at scale
  1 when it fits; MSAA back on (GPU: `f_8001e8fc` pans at 60 fps at zoom 1.5/0.6/0.1/0.03).
  Screenshots `map/site/shots/fb-*.png` (DPR 1 and 2, hovers, resized panes); `make -C
  tools/zmap map test` passes (80 tests).
- S9.2 + viewer follow-up (S9Viewer, 2026-11-28, branch `viewer`): views the user has not moved
  are refitted when the stage changes size (splitter drag, window resize). HTML label overlay
  (S9.3 contingency) at pixel ratio < 1.5: node, block and edge labels are HTML spans in a layer
  that follows the stage transform (one CSS transform per frame). S9.2 layers: Cost spent and
  Forecast (dollar bands from `cost.all.usd` and `forecast.p50`), Automation (`auto_share`);
  Meaning edges drawn thick green from `meaning_link` (0 true in today's map, so none show);
  Metrics drawer renders every group of `metrics.json`; Trend drawer lists `history.jsonl`
  (17 commits) and a click moves the time slider, which recolours Proof and Meaning as of that
  commit (program, source and control-flow views); block panel lists the leaves through the
  block with theorem name, file:lines and closing rule (S10.2); badge legend shows the cost
  multiplier per driver ($ per cut point in closed functions with ÷ without; "not measured"
  where either side has no cost); indirect calls coloured exact / precondition / unknown (S17);
  irreducible regions hatched with entry marks from `irreducible_regions`. Screenshots
  `map/site/shots/s92-*.png`; `make -C tools/zmap map test` passes (80 tests).

## S14 gate (services) — 2026-11-28, branch s14

- `ziskemu` (ZisK eed62f4d9) builds only from a clone (`/home/cody/.cache/zesu-tmp/zisk-src`,
  `/home/cody/zisk` untouched) with two build fixes: `mpi-sys` patched to bindgen 0.72 (0.69 with
  clang 23 emits an opaque `ompi_status_public_t`), `lib-float/c/lib` copied back after the clone's
  mtimes triggered `make clean`, linked with `RUSTFLAGS=-L ~/.local/lib` (`libiomp5`). Binary:
  `/home/cody/.cache/zesu-tmp/ziskemu-eed62f4d9` (needs `LD_LIBRARY_PATH=~/.local/lib`).
  `ziskemu-relaxed12` = same with the `inst_size` assertion at `riscv2zisk_context.rs:695`
  admitting 12.
- **The pinned ziskemu cannot load the target ELF**: `csrsi 0x816, 2; addi; addi` (immediate
  `memset`, e.g. in `zkvm_sha256`) → `create_extended_precompiles_op(.., 12)` asserts
  `inst_size ∈ {2,4,8}`. The relaxed build loads it.
- Registry `ZesuExec/Service/` (Basic, Memcpy 0x813, Memset 0x816, Sha256f 0x805, Arch 0xf12 +
  exit + `ZiskBoot`); `next` and `SailReaches` extended (STATEMENTS.md S14). Full `lake build`
  green after the `next` change.
- `tools/svc_test.py` (100 random cases each, Lean evaluation of the registry vs ziskemu): see
  GO.md S14 and `map/svc_test.json`.
- Proved: `memmove_spec/_sail`, `memset_spec/_sail` (+ `pre_nonvacuous` each), guarded in
  Axioms.lean. Image gains `memmove`, `memset` (`tools/gen_image.sh`).
- `zkvm_sha256`: blocked on `rev8`; contract drafted, not proved (coordinator decision B).
- S7 cont. (DTFFieldsC, 2026-11-28, branch `dtf`): merged `exec-spike` (S11/S12/S17/S9.4; union of
  LOG/ledger/history, map regenerated). Stage 2 step 1 done: arms 3-4 rows (`shape.py --fields
  0,1,2,3,4`, 2481 entries; `gen_leaves.py` 415 instances). `store_src`/`astore_src` return the
  source's `FieldsOk`; the four store-cut leaves (`HashStore.lean`, `AuthStore.lean`) prove their
  targets' rows by `keptCarry_sound … (by decide)`. **Counts before → after: manual 646 → 646,
  open 1 → 1** (`lake build ZesuExec.Fn.DTF.Reach`: 647 items).
- S7 cont. (DTFFieldsC, 2026-11-28, branch `dtf`): stage 2 steps 2-3 and the scalar part of step 4.
  New value kinds (`Field.lean`, `FieldVal.At`): `lc`/`lt`/`lv` (legacy chain id, tag, `v` from
  `v_raw`'s limbs, rule `legacyOk`, arithmetic `lt_word`/`lv35`/`lv27`/`lc35` in `Fields.lean`),
  `ty` (`a2` in `s2`, rows at `0x80000574` and the arm heads proved in `Entry.lean`/`Jump.lean`),
  `cst` (constant tags and empty slices, `cstOk`). `Extra` at `0x80002db8/dbc/dc4` =
  `ChecksOk σ (fieldCount σ.t)`, proved by `leaf_gen` (`succOk`, `extra_succ`). `Rows.lean`: 2687
  entries; the row at `0x80002dc4` carries every scalar `TxAt` reads on every arm. `gen_leaves.py`
  415 instances. **Counts before → after: manual 646 → 646, open 1 → 1** (`lake build
  ZesuExec.Fn.DTF.Reach`: 647 items). `80002dc4_0` still open: needs the hash/tuple walks in the
  loop invariants (arms 3/4 `decode`), the `TxAt` store proof, and the buffers (CUTS.md § Stage 2
  status, items 1-3). `tools/verify.sh`, `zmap check` pass.

## Correction: memcpy staging address — 2026-11-28, branch xparams (XParamsFix)

- `Layout.extraParams := 0xa0000f00` (ZisK `EXTRA_PARAMS_ADDR`, `core/src/mem.rs:147`; was
  `0xa0400f00`). STATEMENTS.md "Correction: memcpy staging address".
- First `lake build` after the change: only 3 modules failed, all non-vacuity witnesses whose stack
  or window covered `0xa0000f00` (F4 `Witness.lean`, F6 `Spec.lean` example, TX `pre_nonvacuous`),
  plus one literal `0xa0400f00` in `F6/Lemmas.lean`. Every proof that uses the staging word's
  numeric value (F1, F4, F5, F6, TX, DTF, memmove, `Stage`, `Preserve`, `Sail/Run`) rebuilt
  unchanged: each Pre already states the word apart from its frame, so no Pre changed.
- Witnesses moved: F4/F5 window `0xa0400000` → `0xa0000000`; F6 and TX `sp` `0xa0001000` →
  `0xa0001800`.
- `tools/snap.py` overrides the runner's `ZISK_SCRATCH` (read as a global by the pre-fill,
  `_inside` and `_memcpy`) with `0xa0000f00`; all 80 snapshots (F1 19, F2 26, TX 16, DTF 19)
  re-taken: same stop/outcome/instruction count/registers; only the scratch page and the 16
  staged bytes moved. `lake exe zesu-difftest` on all 80: agree.
- `tools/svc_test.py --check 0x813-reg fn-memmove`: 100/100 on every part (window,
  `staging@0xa0000f00`, `old@0xa0400f00` untouched, registers); `map/svc_test.json` updated,
  `map/reviews.json` csr `0x813` `emulator_tested: true`.
- Full `lake build` 341 jobs green; `tools/verify.sh` all PASS (after `make -C tools/zmap map`).
- S7 cont. (DTFFieldsD, 2026-11-28, branch `dtf`): step 2 (the `TxAt` store) and the hash half of
  step 1. `Success.lean`: `TxAt` split into `TxScal`/`TxBufs`; `scal_of` checks every scalar result
  byte against a byte of a row location on the leaf's final state (decided, `byteOf_limb`), and
  `scal_legacy`/`scal_t1`…`scal_t4` instantiate it from the row per arm; `decode_dc4` gives
  `decode t payload = some (txOf t payload)` on arms 0-3 (`decode_blob`/`decode_auth` given the
  walks). `HashLoop`/`HashItem` now carry `HashesOk` (each item a 32-byte string); the two exits to
  `toOwnedSlice` prove the new machine-free row value `.hwalk 10` (`hash_walk_ok`,
  `leaf_call_xf`/`CallChkF` for hand-proved call-site entries), carried to `0x80002dc4` by the kept
  rule. `Rows.lean` 2695 entries; `gen_leaves.py` 415 instances. **Counts before → after: manual
  646 → 646, open 1 → 1.** Still open in `80002dc4_0`: the tuple walk (arm 4) and the four
  buffers, which need one shared live list `L` across `Extra`/`FieldsOk`/call sites (S13AllocC:
  `Heap` does not pin `L`); CUTS.md § Stage 3 status.

## S13 (S13AllocC, 2026-11-28, branch s13)

- Contract rule for `alloc`/`free`: `AllocF.pre_nonvacuous`, `FreeF.pre_nonvacuous` (concrete
  machines `initM`, `freeM`); `AllocF.post_snapshot`, `FreeF.post_snapshot` (`decide` on 10 + 6
  Unicorn snapshots, `tools/snap.py --fn Alloc|Free`, Lean data `tools/snap_alloc.py`, checker
  `Fn/Alloc/Snap.lean`). `zesu-difftest --fn Alloc|Free --snap …`: `agree` (sail = machine =
  unicorn) on all 16, rerun on the merged build (exec-spike with xparams, `7107de07`) by S13AllocD.
- End theorems moved into plan namespaces so `zesu-status` finds them: `AllocF.allocf_spec`,
  `FreeF.freef_spec`, `FS.fs_spec`, `RS.rs_spec` (+ `_sail`); Axioms guards added (incl. scratch).
- Re-point: `AllocAssumptions` → `AllocContract` (`Fn/Alloc/Contract.lean`), proved instance
  `Alloc.contract`; `Fn/Assumed.lean` deleted. F1/F4/F5/TX end theorems and TX compliance drop
  `A` (generic `f1_spec_keep`, `f4_spec_of`, `f5_spec_of`, `tx_spec_of` kept for callers); free's
  two new preconditions proved at the F1, F4/F5 (`free_step`), TX (`Grow`) and DTF
  (`free_pre_dtf`) sites; DTF in its own commit. `pre_nonvacuous` of F1/F4/F5/TX concrete.
  `(-if` → `(- if` in F1 (token clash once Sail modules are imported).
- `map/reviews.json`: allocator no longer `assumed`; draft contracts for alloc, free,
  scratch free/remap. Tests: `test_meaning_from_reviews` on guestMain; state-rule tests use an
  "allocator assumed" reviews copy; `test_states` expects `contract-draft`.
- GO.md `## S13` written (with the measures).
- S13AllocD: contract rule for `scratch_arena.free`/`remap`: `FS.pre_nonvacuous`,
  `RS.pre_nonvacuous` (concrete machine `scrM`, an arena with one chunk, so the chunk branch of
  `Pre` is exercised; `decide`); `FS.post_snapshot`, `RS.post_snapshot` (`decide` on 5 + 7
  Unicorn snapshots, `tools/snap.py --fn ScratchFree|ScratchRemap`, inputs
  `tools/snap_inputs/scratch_{free,remap}.json`, Lean data `tools/snap_alloc.py`, checker
  `Fn/Scratch/Snap.lean`). `zmap check` passes (`d40e67b7`).
- Open: `scratch_arena.alloc` (Pre must fix `ctx+8 = 0x801136d8`; the indirect target is then
  read from rodata, as in F1).

## S14 `zkvm_sha256`, S15 recursion (Sha256Rec, Sha256RecB, 2026-11-28, branch sha256)

- Merged `exec-spike` (s13 allocator) into `sha256`; image regenerated from the union of the
  `--functions` lists (`tools/gen_image.sh`), `check_image`: 20 text segments, 5975 words, 33
  rodata segments, 0 mismatches; `decode_table_size` 5975.
- `zkvm_sha256` proved: `Sha256.sha256_spec n` (bound `200 + 10 ⌊n / 64⌋`), `sha256_sail`,
  `pre_nonvacuous`; guards in `Axioms.lean`, modules in the root import. This round:
  `Tail.lean` (fill, the three slice-bound panics infeasible, register-count `0x813` copy with
  staging, hand step for `sb 0x80` at `0x800ea2b4`; `tail_p`, 14 steps), `Pad.lean` (one or two
  padding blocks, the big-endian length from `rev8 (8 n)`; `pad`, ≤ 33 steps), `Out.lean` (the
  output piece in shape `shapeO`, 96 steps; `out_post` gives `Post` through `hash_eq`),
  `Proof.lean`, `Sail.lean`. Earlier rounds: contract, model, prologue, both block loops.
- S15: `vc_sound_rec`; `sparseRoot` (30 cuts, 34 leaves) and `progressiveRootAt` (4 cuts, 6
  leaves) proved with `pre_nonvacuous`; `zkvm_sha256`'s contract discharged (`Sparse.shaSpec :=
  Sha256.sha256_spec 64`), so `sparseRoot_spec`, `progressiveRootAt_spec` and their `_sail`
  carry no hypothesis.
- Emulator: `svc_test.py fn-sha256` replaces the 10 `rev8` sites with stubs (the pinned ZisK has
  no Zbb and halts at the first one); 100/100 on every measurable `Post` clause, flipped-digest
  mutant rejected 100/100.
- GO.md `## S15` written; GO.md S14 `zkvm_sha256` paragraph replaced; STATEMENTS.md S14/S15
  updated.
- S13AllocD/S13ScratchAlloc: `scratch_arena.alloc` proved (`SA.sa_spec`, `SA.sa_sail`,
  `sa_spec_of`; 5 cuts, 18 items; `Pre` fixes `ctx+8 = 0x801136d8`, the indirect target read from
  rodata as in F1, and bounds the request against wraparound). Contract rule: `SA.pre_nonvacuous`
  (`saM`, first call of an empty arena); `SA.post_snapshot` (`decide` on 7 Unicorn snapshots,
  `tools/snap.py --fn ScratchAlloc` over the real child `alt_fl_alloc`, inputs
  `tools/snap_inputs/scratch_alloc.json`, checker `saOk` in `Fn/Scratch/Snap.lean`). Now in the
  root import with Axioms guards. `zesu-difftest` takes `--fn ScratchAlloc|ScratchFree|ScratchRemap`:
  `agree` on all 7 + 5 + 7.

## S22 steps 3-4 on branch `sha256` (Sha256Land, 2026-11-28)

- Committed Sha256RecB's uncommitted work (`994ae7dd`). The five functions `memmove`, `memset`,
  `zkvm_sha256`, `sparseRoot`, `progressiveRootAt` are in `legacyFns` (`Vc/Legacy.lean`; the
  `Test/Vc.lean` name check covers them) with `pre_nonvacuous` and `post_snapshot` in the end
  theorem's namespace; the `Snap` modules are in the root import, guards in `Axioms.lean`.
- Contract rule (b) for these five is emulator-based: `tools/svc_test.py --snap-out
  test/snapshots/emu --ziskemu /home/cody/.cache/zesu-tmp/ziskemu-relaxed12` (ZisK `eed62f4d9`
  with the `inst_size == 12` assertion relaxed; `zkvm_sha256`'s 10 `rev8` sites through harness
  stubs), 6 snapshots each, every run reaching `ret_ok`; rerunning reproduces the committed JSON
  byte for byte. `tools/snap_emu.py` renders them as Lean data; the checks evaluate by
  `decide +kernel`.
- Kernel cost fixes, found when `Sha256.Snap` failed after the merge: the window bytes were
  string literals, and the kernel exhausted memory decoding strings of a few hundred bytes
  (12 GiB at 768 bytes); they are now little-endian numerals (`ESnap.ofLE`, `natBytes`). The window
  comparisons walk both lists once (`allIdx`) instead of indexing with `getD` (quadratic). The
  kernel cannot evaluate the well-founded `progressiveRootAt`, `progFits`, `progStack` (24 GiB
  and still running); `Prog.post_snapshot` rewrites them to fuel copies (`progRootF_eq`,
  `progFitsF_eq`, `progStackF_eq`) and then decides. Each `Snap` module now builds in under 35 s.
- Merged `exec-spike` (`d2c35f78`: S16 rotate/mergeInPlace, s13 `scratch_arena.alloc`): Lean
  files merged automatically; image from the union of both `--functions` lists, regenerated by
  `tools/gen_image.sh`; `check_image`: 25 text segments, 7334 words, 33 rodata segments, 0
  mismatches; `decode_table_size` 7334; `map/*` taken from `sha256` and regenerated.
- Full `lake build` runs out of the 48 GiB scope when lake schedules the whole merged tree at
  once (OOM kill twice); built instead layer by layer and module by module under the same limit.
- `zkvm_sha256` (and through it `sparseRoot`, `progressiveRootAt`) showed `closed-on-assumptions`
  resting on `core.slice.index.slice_index_fail` and `core.panicking.panic_bounds_check`: for a
  legacy function `zmap merge` took the static direct calls as proof callees, and the proof shows
  those panic calls unreachable. `zesu-status` now measures `spec_callees` for legacy functions:
  the other functions whose end theorems the proof uses (constants walked from the end theorem,
  not entering another function's end theorem); `zmap merge` uses them in place of the direct
  calls (test `test_legacy_spec_callees_replace_direct_calls`). Measured: `memmove`, `memset`,
  `zkvm_sha256`, F0 none; `sparseRoot` `zkvm_sha256`; `progressiveRootAt` `sparseRoot`,
  `zkvm_sha256`; F3 `rlp.decodeItem`; F4, F5 the allocator's `alloc`, `free`, `remap`.
- Checks on the merged branch: `lake build` (463 jobs) passes; `make -C tools/zmap map test`: 81
  tests OK, map `closed+compliance 4, closed+sail 17, closed 2, conditional 1, assumed 1`; the
  five functions `closed+sail` with their theorem names, `pre_nonvacuous` and `post_snapshot`;
  `tools/verify.sh` all PASS, `zmap check: pass`. `memcpy` still shows `assumed` although
  `reviews.json` lists it as a service (S22 step 4, not changed here).
- S29 gate (branch s29): ledger `--tier 1|2` (required) and `--escalates`, kind `replay`; check
  fails on untiered starts after `waivers.json` `tier_required_from` and on stem-shared proofs
  outside one family directory; forecast in dollars and tokens per cut point from fully ledgered
  functions (p50 $24,562, 69.5G tokens over 10,147 open cut points; >3,000 band $17,722 p50, was
  $2,887); new metric groups tiers, replay, reuse, varloc, fit. `make -C tools/zmap map test` 86
  OK, `zmap check: pass`.
- S24 steps 1–2 (S24Fit, tier 2, branch s24): `OPEN/checkable/FIT.md` and `fit.json`.
  Assertions 102 of 104 fit; leaves 92 of 245 (37.6%; 95 of 258 with `scratch_arena.alloc`).
  Decision: stop S24 and S25 (leaves below 40%); S26–S28 with Prop assertions. Main swing: 52
  `sizeClassOfBytes` leaves (would fit if `leaf_check` split `if` chains).
- S23 gate (branch s23): `zmap varloc build` writes `map/varloc/<id>.json` for all 222 target
  functions from the relocated debug object (387 subprograms, 27,587 variable/parameter DIEs; 29
  target functions have no debug information). Coverage at the 10,489 cut points: 96,598 of
  165,550 in-scope variables located (58.4%). `zmap brief` prints the table per cut point
  (`f_80076ed0`: 465 cut lines); the viewer's block panel lists the variables. Validation against
  the hand-written assertions of `mem.rotate__anon_8330`, `mergeInPlace__anon_7964`,
  `__anon_11564`: 155 of 520 register/slot facts supplied (29.8%; plain-variable facts 104/217),
  3 of the 155 stale (11564 slot `0x38`). `make -C tools/zmap map test` 100 OK.
- S26 gate (branch s26): `zmap pack`, `tools/prove_item.py`, `zmap replay sample|collect|table|
  routing`, `zmap brief` shows each open item's tier. Replay at tier 1 (haiku-5-5, effort high,
  pack + check command only) of 100 leaves, 60 cut lemmas, 12 non-vacuity theorems, 8 rotate
  configurations: run 2 hits 8/100, 51/60, 19/20 at $0.017, $0.012, $0.008 per item (run 1:
  13, 25, 18). `map/routing.json`: tier 1 for cut lemmas, non-vacuity, configurations,
  leaf/post, leaf/none; tier 2 otherwise. Replay cost $5.34 in 425 `replay` ledger items. Step 4
  waits for S24. `make test` 92 OK.
- S27 (branch s27): `mergeInPlace__anon_10916` proved on the family library with the machine half
  generated from `map/varloc` by `tools/zmap/famconf.py` (78 table entries, 3 rejected by Lean,
  63 hand-filled); u256 order lemma `ltBy_u256`; image extended (Decode table 7932); tier-1
  dispatch 19/19 (cut lemmas, post leaf), 46 leaves tier 2; `pack.py` open items; snapshots
  M10916 (12); `OPEN/sortblock/STRATEGY.md` (8 copies, library split, $4.9k–$8.5k estimate).
- S24 steps 3–5 (S24S25Form, tier 2, branch s24b, after the ruling "continue"): `Vc/Form.lean`,
  `tools/snap.py --cuts` (`map/snaps/mem.rotate__anon_8330`, 9 inputs, 40 KB),
  `lake exe zesu-assert-test`, `C8330/Forms.lean`. Gate: the eight true forms pass (partly
  tested: `Pre`, `Common` have no evaluator); `fI1_bad` fails at `n4_a4` visit 0.
- S25 gate (S24S25Form, S25LeafCheck, tier 2, branch s24b): `Vc/LeafCheck.lean` `leaf_check`
  in `leaf_auto`/`leaf_diag`; free and `mem.rotate__anon_8330` assertions as forms. Closed by
  `leaf_check`: 36 of 52 (free 29 of 32, rotate 7 of 20; predicted 36), so ≥ 27: S28 writes its
  assertions in the form. 3.6 s per leaf (4.5 s over the closed; max 10.5 s). Hand lines
  deleted: free 406 (`FreeE.lean` removed), rotate 116; the forms cost 264 lines net. Misses:
  free 3 (obligations), rotate 13 (step lemma plus a slice lemma). `Test/Auto`: `ToyF` 3 of 3,
  false invariant rejected. Locked full `lake build` 465 jobs OK; `make -C tools/zmap map test`
  100 OK (`varloc.hand_facts` reads the forms); `tools/verify.sh` PASS, `zmap check: pass`.
- S18 census (S18Census, tier 2, branch s18): `map/census.json` via `zmap census run|diag|show`
  (`ZesuExec/Census/*`, `lake exe zesu-census`, `census_diag`). Runs: 204 of 204 runnable target
  functions finish (18 skipped for CSR/compressed/ecall forms), 10,356 of 10,489 cut points
  (98.7%), 28,381 leaves = 2.74 per cut point (61% pass an access only a contract region could
  place). `leaf_diag` per leaf under the contract-free census plan: 201 of 204 functions within
  1 h (7,817 cut points, 74.5%); classes cut 21,723 (head `Env.WF`), callee-pre 2,752 (`False`),
  oblig 1,161, auto 236, timeout 90 (20 hangs the cancel token does not reach), exit 50; peak
  6.4 GiB; ≤ 99 GiB MemoryMax in total. Not finished (time): computeHash__anon_5051,
  transitionWithContext__anon_2321, sort.block.block__anon_11541. `Test/Census.lean`: `run`
  equals the census leaves on 25 exact cut points.
- S29b (branch s29b): census leaves replace leaves_estimate in the forecast (p50 $22,908, 64.6G
  tokens over 27,708 open leaves; per cut point p50 $22,166) and cost model; `census` metric group
  (98.7% cut points finished, 2.74 leaves/cut, per-class leaves and residual classes, not finished
  and why); map functions carry `census`. `make -C tools/zmap map test` 116 OK, `zmap check: pass`.
- S28 (S28SortBlock, tier 2, branch s28): zesu-status name table now lists the mergeInPlace
  copies (f_8008a26c, f_80098ddc, f_8004f388 → closed+sail); image extended with both block copies
  and their callees (functions > 1,024 words as split segments); comparator `computeHash…lessThan`
  (f_8007cdbc) closed: `Fn/BaLessThan`, plan L5392 20 cuts / 81 leaves, `l5392_spec`/`_sail`,
  `pre_nonvacuous`; `Fn/SortBlock` Model (SortedPerm, 2- and 3-element arms), Spec (Cfg), C10553
  runs (465 cut pcs; entry run 4 leaves). 0 of 465 block cut points closed; checkpoint not
  reached. `__anon_9057` element size 24 B. Hand-off in GO.md `## S28`.
- S28 sitting 2 (S28SortBlockB, tier 2, branch s28): comparator `post_snapshot` (`tools/snap.py`
  profile L5392, 22 inputs; `snap_post.py --kind lessthan`; `BaLessThan.SnapOk`), `verify.sh`
  all PASS (commit 8af478a2). `__anon_10553` short input (`len < 4`) in the form: shared
  `Fn/SortBlock/Cuts.lean`, plan `B10553` with 10 cut points, 30 of 31 items closed (open: the
  entry's leaf to the network loop). Tier 1 dispatched: 10 cut lemmas to `sonic` provers on
  `zmap pack`, 7 hits (≤ 5 attempts), 3 escalated and closed at tier 2; 20 leaves at tier 2.
  Session $19.26 at the commit (fe0b4253), about $1.9 per cut point including step 1.

## S7 tail, DTF buffers stage A (DTFBuffers, 2026-11-28, branch dtf2)

- Shared heap witness refactor (OPEN/DTF/CUTS.md § Stage 3, "stage A"): `HeapA`/`IdxOk` bind one
  `∃ L Xo Xl, Live σ m L (Xo ++ Xl)`; loop predicates take `Xl`; `RetHeap` (callees keep `Xo`);
  `BufVal`/`BufsOk` rows plumbed with empty tables. All DTF leaves re-proved against it (22 modules
  under `ZesuExec/Fn/DTF/`); no statement change of end theorems; `80002dc4_0` still the one open
  leaf.
- Not done (handoff): stage B (buffer rows, origins, carry) and the dc4 leaf, `DTF.reach`,
  `dtf_spec`, `dtf_sail`, guards, `pre_nonvacuous`, `post_snapshot`; S20 `dtf_compliance`.
- Checks run: module builds of `ZesuExec.Fn.DTF.Reach`, `.Success`, `ZesuExec.Axioms` (fenced).
  Not run: locked full build, `make -C tools/zmap map test`, `tools/verify.sh`.
- Checks of `35e59323` (DTFBuffersB): locked full `lake build` 476 jobs OK; `make -C tools/zmap
  map test` 116 OK; `tools/verify.sh`: layering, image, map freshness, `zmap check` PASS; item 2
  FAIL only for `unsafe` in `ZesuExec/Census/Plan.lean:83` (`elabCensusDiag`, from S18 `00a7bf27`,
  not DTF; the rule allows `unsafe` only in `Sym/Tactic.lean` and `Vc/`).
- S19 entry chain (S19Entry, tier 2, branch s19): statement fixed first (STATEMENTS.md S19), then
  `Fn/Entry/{Spec,Proof,Sail}.lean`: `start_call : Spec zesuImage 0x800f5b30 32 StartPre
  GuestCall` (32 instructions to `root.guestMain`'s entry), top-level `start_spec` (any `guestMain`
  contract `hG`, the one assumed callee), `start_sail`, `start_call_sail`, `pre_nonvacuous`,
  `alloc_initM` (the allocator bytes at the call are `Alloc.initM`'s). New trusted `ZiskRam`
  (`Service/Arch.lean`) and per-ELF `ElfLoaded`. Image + `_start`, `_zisk_main`, `root.main`
  (Decode table 8025; `ecall`, `unimp` accepted as non-decoding). `reviews.json`: `_start` draft
  contract, `guestMain` `assumed`. ziskemu `-l` pc path from `0x800f5b30` = the proof's 32 pcs.
  Checks: locked full `lake build` 479 jobs OK; `make -C tools/zmap map test` 116 OK (test_merge
  now expects the `assumed` trust kind); `zmap check: pass`; `tools/verify.sh` image, layering,
  freshness PASS, item 2 FAIL only on `unsafe` in `ZesuExec/Census/Plan.lean` (S18, unchanged).
  Ledger 490: 58 min, $11.52.
- Stage B in progress (DTFBuffersB) on branch `dtf2-stageB-wip` (`b9bebba4`, does not build yet;
  `dtf2` stays at the green `e6ba14d2`): `BufRow` gains a length location and the pending copy
  `cp k`; `BufVal.At` over `BytesIn`/`AuthIn`; `Bufs.lean` (keep/mono lemmas); `Gen.lean`
  `srcBufsOf`, `SrcBufsOk`, `srcBufs_ret` (`memcpy` promotes its destination block into `Xo` and
  makes `cp` into `data`), `srcHeap_of`, `bufOk`/`bufsCarry`(+sound), `SrcHeap`, `call_idx` and
  `leaf_gen` carry rows; `Hand.lean` `HeapT`/`IdxT` (hand proofs return `SrcHeap` or rows),
  `rowsKept` for slot leaves; generated `BufRows.lean` (`OPEN/DTF/gen_bufs.py` +
  `bufs_infer.lean`): 86 data rows reach `0x80002dc4` on every arm. Done: Gen, Hand, Hash*,
  Jump, AuthFront, AuthStep, most of AuthGrow (needs `src_extra` to take `C` and return
  `SrcHeap`). Left: AuthGrow `src_extra`, AuthBack/AuthExit/AuthFields/AuthOwn/AuthStore/ErrWrite/
  Entry to `HeapT`/`IdxT` (ErrWrite targets have no rows: `.inr (bufsOk_nil rfl)`), then the AL
  (TX return), hashes (F4 return, `HashLoop` buffer bytes) and auths (`AuthLoop` tuples, owned
  copy, empty-list hand row at `0x800022e4_3`) origins, the dc4 leaf and the end theorems.
- Stage B builds (DTFBuffersC, tier 2, ledger 490): the remaining hand leaves carry the rows.
  `src_extra`/`extra_heap` take the leaf's `Ctx` and return `SrcHeap`; `ret_site` (the return
  site's call site), `f2_ret`, `end_2820*`, `end_2868h`, `tup_ret`/`tup_field`, `remap_ret*`,
  `alloc_ret2`, `memcpy_ret2`, `done_22e4` return the source's `SrcHeap` over the same `Xo`;
  `remap_call`, `field_call` and the alloc/memcpy/free call leaves return `IdxT`; AuthStore's
  store leaves prove their targets' rows by `rowsKept` (as HashStore); ErrWrite targets have no
  rows. Entry, Exit, Jump needed no change. `gen_leaves.py`: 415 instances (unchanged). Merged
  `exec-spike` (`47998455`; no image change on the dtf2 side, so the image is exec-spike's).
  Checks on the merge: locked full `lake build` 511 jobs OK; `make -C tools/zmap map test` 116
  OK; `tools/verify.sh` forbidden constructs, layering, image, map freshness, `zmap check` PASS.
- S7 closes (DTFHashes, DTFAuths, DTFFinish2; tier 2): the blob-hash rows originate at F4's
  return (`HashOrigin`), the authorization rows where `toOwnedSlice` is left (`AuthOrigin`; hand
  rows `(false, 0x800022f0)`, `(true, 0x80002f14)`). The tuple store leaves of `0x80002434`
  store the tuple `CurV` names in `AuthAt`'s layout (`tupStore`, a per-byte check of the leaf's
  slot writes against `CurV`'s locations, `slot_auth`) and keep the first `n` (`Stored n+1`).
  `gen_bufs.py`: 173 rows, `.hashes 10` (arm 3) and `.auths 9` (arm 4) reach `0x80002dc4`;
  `gen_leaves.py`: 408 instances. `Dc4.lean` proves the success write's slices: `DTF` 647 items,
  647 manual, 0 open, so `DTF.reach`. `dtf_spec` (`Proof.lean`, bound `34359750741 + 256·2^30`),
  `dtf_sail`, `pre_nonvacuous` (`NonVacuous.lean`), `post_snapshot` (19 snapshots,
  `snap_post.py --kind dtf`, `decide +kernel`); the `f_8000050c` waivers are removed; the map
  shows DTF `closed+sail`. No compliance theorem yet (S20).
  Checks on the merge with `exec-spike`: locked full `lake build` 537 jobs OK; `make -C
  tools/zmap map test` 116 OK; `tools/verify.sh` forbidden constructs, layering, image, map
  freshness, `zmap check` PASS.

## S20 `decodeTxFields` compliance (S20Compliance, S20ComplianceB, 2026-11-29, branch s20)

- Sitting 1 (ledger 787, open): `DTFSail.lean` (closed forms of EVM-Sail's field decoders,
  `sailBody`/`sailDecode`, `tame_signing`) and `DTFEval.lean` (`legacy_eval` … `set_code_eval`:
  each Sail run relates to `sailDecode` when the payload has at most `2^30` bytes).
- Sitting 2 (ledger 788, closed): `DTFAgree.lean` — field relations, typed head, the five bodies,
  `decode_rel` (candidate vs `sailDecode`: `CandRel` or a `DtfBug` class); `DTF.lean` —
  `sailRun`, `TxRelates`, `DtfMeaningModuloKnownBugs`, `dtf_candidate_agrees`,
  `dtf_compliance(_sail)(_of)` from `dtf_spec` (`len_le` for the bound), and one `decide` witness
  per divergence class (11 `DtfBug` classes + TX's three, STATEMENTS.md § "DTF compliance").
  Axiom guards added; root imports the four modules; `reviews.json` meaning `spec-sail` (and
  `test_layout` expects it); the map shows DTF `closed+compliance`, `spec-sail`. Ledger ids
  669/670 of this branch collided with S28's after the merge and were renumbered 787/788.
  Gate: S20 done; GO.md § S20 (2,576 lines vs txAccessList's 809; $33.26 of sessions).
  Checks on the merge with `exec-spike` (`7a2e2b13`): locked full `lake build` 550 jobs OK;
  `make -C tools/zmap map test` 121 OK; `tools/verify.sh` (see the commit message).

## S28-engine (2026-11-29, S28SortBlockI)

- `Sym/Smart.lean`: `mkAdd`'s default case is `addFold`, which folds `(ptr r o − x) + x` and
  `x + (ptr r o − x)` (syntactically equal `x`) to `ptr r o`, so a byte loop that addresses
  `base + counter` runs from a start state with `base = ptr − counter` (the executor stores only
  at constant places). Sound: `addFold_eval` (`SmartLemmas.lean`); `mkAdd_eval`'s statement is
  unchanged. Tests `add_fold_left/right/other` in `Test/Sym.lean`. Needed by the in-place branch
  of `sort.block.block__anon_10553` (9+ byte loops). No other function's proof edited.

## S28-engine-2 (2026-11-29, S28SortBlockI.EngAlt)

- Alt cuts: a plan may list several cuts at one pc, each with its own start state, assertion and
  leaves (needed by `sort.block.block__anon_10553`'s byte loop `0x8007b450`, whose pointers alias
  in one case and are disjoint in the other). `Cut.alt : CutAlt` (instance-implicit, `0` when
  omitted, so every `⟨pc, S, A, env, budget⟩` and `{ … }` cut is unchanged), `Plan.leavesAlt`
  (default `fun _ _ => []`), `Plan.leavesOf`. `vc_sound` states `P.leavesOf c` (definitionally
  `P.leaves c.pc` at alt `0`); axioms unchanged. `vc_soundW`/`zesu_planw` refuse alt cuts;
  `vc_sound_rec` is by index already. `unfoldCut` takes `Cut.mk`'s new arity.
- `zesu_plan`/`zesu_auto`/`zesu_assemble`: duplicate (pc, alt) refused; items of alt `k > 0` are
  `F.cut_<pc>_a<k>`, `F.leaf_<pc>_a<k>_<j>` over `F.plan.leavesAlt <pc> <k>`, run theorem
  `F.run_<pc>_a<k>` (`runProof?` now compares the theorem's leaf list with the items' list).
- `zesu-status`: alt cuts carry `"alt": k` and their item names; zmap `merge` adds `cut_points`
  (`{pc, alts, closed}`) and counts `open_cuts` per pc, closed only when every alt is closed;
  queue items, cards, `pack` names/statements/cut index and `layout.leaf_paths` (one entry per pc,
  leaves of every alt) handle `alt`.
- Tests: `Test/VcAlt.lean` (toy loop with two cuts at `L`, `Alt.reach`, negatives: duplicate
  (pc, alt), alt-0 leaves stated for the alt-1 cut, alt-0 run theorem as `run_<pc>_a1`, alt cut
  in a `PlanW`); zmap `test_merge.AltCuts`. No `ZesuExec/Fn/**` file edited.

## Revision 4 start (2026-11-30)

Spend baseline for rule 21: $2,499.01 by `zmap cost agents` (sum of session dollars) at exec-spike 6c9156d2. Checkpoint when the total passes $5,499.01. S30.1 dispatched (S30Hooks, branch s30-hooks).

## S30.2 Why regenerated snapshots differ (S302Snap, 2026-11-30, branch s302)

- Step 1. `tools/snap.py --fn M7964` (snap.py `44feecb3`, runner
  `/home/cody/zesislar/tools/oblig/exec/run.py` at zesislar `ec3752dbe`, Unicorn 2.1.4) into
  `/home/cody/.cache/zesu-tmp/s302/cur`: all 10 files differ from `test/snapshots/M7964`, each in
  exactly one field: `entry.mem[0].base` is `0xa0400000` stored, `0xa0000000` regenerated. The
  4096 bytes of that row are the same (zero except `5a`×8 at offset `0xf00`, the runner's pre-fill
  of the `memcpy` staging word); registers, `pc`, every other memory row, `exit` and the counts are
  equal.
- Step 2, cause. Running the `snap.py` of each earlier commit (`git log -- tools/snap.py`) on the
  same inputs: every version from `36f08729` to `44feecb3` gives the regenerated bytes; `0c3ceda8`
  (S16, branch s16, the commit that added `test/snapshots/M7964`) reproduces the stored files byte
  for byte. The difference is `63e26e39` ("Correct Layout.extraParams to ZisK EXTRA_PARAMS_ADDR
  0xa0000f00", branch xparams): `load_runner` sets the runner's `ZISK_SCRATCH` (0xa0400f00) to
  `EXTRA_PARAMS = 0xa0000f00`, and `snapshot` always lists the page of `ZISK_SCRATCH` in
  `entry.mem` (`add_range(pages, r.ZISK_SCRATCH, 8)`). That commit re-took the 80 snapshots on its
  branch; the sets taken on s13 (`b820e713`: Alloc, Free) and s16 (`bb9f3fee`: R8330, R10572,
  R12629; `0c3ceda8`: M7964, M11564) were never re-taken after `36f08729`/`7107de07` merged it in.
  Unicorn and the runner were not needed: the old `snap.py` alone reproduces the stored files.
- Layouts (lead from S304Review). The ELF's ZisK pin `fbbc69bc`
  (`_build/stock-zisk/sources/zisk/core/src/mem.rs`) has `SYS_ADDR = RAM_ADDR + STACK_SIZE
  (0x400000)`, so `EXTRA_PARAMS_ADDR = 0xa0400f00`; ZisK `eed62f4d9` (`/home/cody/zisk`, the
  `ziskemu` builds, `Layout.extraParams`) has `SYS_ADDR = RAM_ADDR`, `0xa0000f00`. The runner's
  constant 0xa0400f00 is the pin's; `snap.py` since `63e26e39` uses eed62f4d9's. Stored sets by
  staging word before this stage: **0xa0400f00 (fbbc69bc layout)**: Alloc, Free, M7964, M11564,
  R8330, R10572, R12629; **0xa0000f00 (eed62f4d9 layout)**: A4980, B10553, B9057, DTF, F1, F2,
  L5392, M10916, M9098, S9080, ScratchAlloc, ScratchFree, ScratchRemap, TX (checked per file:
  the pre-filled `5a`×8 cell, and the count written there by `memcpy` in DTF 14, TX 11, F1 11,
  B10553 8, B9057 8 files). The emulator sets (`test/snapshots/emu`, `svc_test.py`, ziskemu
  eed62f4d9-relaxed12) are eed62f4d9's by construction. Which layout `Layout.extraParams` should
  follow is outside S30.2 (reported to the coordinator).
- Step 3, decision: equivalent up to the base of a page no check depends on. None of the seven
  functions reads or writes the staging word (`exit.changed` identical; Unicorn `unmapped` 0 both
  ways); re-rendering every `Snaps*.lean`/`SnapData.lean` (`snap_post.py`, `snap_alloc.py`,
  `snap_emu.py`, the arguments of their headers) from the regenerated snapshots gives all 23 files
  byte for byte, so no `post_snapshot` theorem changes and nothing under `ZesuExec/` is touched;
  `zesu-difftest` (`.lake/build/bin`, reads `fn`/`entry`/`exit`/`unicorn_insns` at run time only)
  agrees on all 63 regenerated snapshots of the seven sets. No Lean file reads the JSON at
  elaboration. Every stored set is re-taken with the current tool (only those seven change beyond
  the new header fields).
- Re-take commands: default inputs for all profiles; `--max-insns 20000000` for B10553, B9057
  (n1100, n2048); F1 `--inputs <runner>/inputs/keysEnsureCapacity.json --inputs
  tools/snap_inputs/keysEnsureCapacity.json`; F2 needs the runner of zesislar `1ddfae683` (branch
  aa/b5-tx, the only commit with `inputs/decodeItem.json`), extracted to
  `/home/cody/.cache/zesu-tmp/s302/runner-1ddfae683` with `--elf` the ELF (old `snap.py` reproduces
  the stored F2 with it); emulator: `svc_test.py --snap-out test/snapshots/emu --ziskemu
  /home/cody/.cache/zesu-tmp/ziskemu-relaxed12 --check fn-memset fn-memmove fn-sha256
  fn-progressiveRootAt fn-sparseRoot`.
- Step 4. `snap.py` writes, after `elf_sha256`: `snap_py_blob` (git blob id of `snap.py`; a commit
  id cannot be written into a file committed with the tool change, and `git log
  --find-object=<blob>` names the commit), `runner`, `runner_sha256`, `unicorn`, `zisk_scratch`,
  `inputs`. `svc_test.py --snap-out` writes, after `case`: `svc_test_blob`, `ziskemu`,
  `ziskemu_sha256`, `elf_sha256`, `seed`. `zmap check` (`tools/zmap/snapcheck.py`) regenerates
  one snapshot per closed function with a `post_snapshot` (22: the `snap.py` row with the fewest
  `unicorn_insns`, the emulator case 0) from those fields and fails when the bytes differ or the
  fields are missing; 9 s on 22 functions, all pass. Consequence: any edit of `snap.py` or
  `svc_test.py` fails the check until the snapshots are re-taken and their Lean data re-rendered
  and compared. Test: `tests/test_snapcheck.py`.

## User ruling 2026-11-30: ZisK layout follows the pin

Layout constants (memcpy staging 0xa0400f00, output 0xa0410000, SYS_ADDR 0xa0400000) follow the ELF's ZisK pin fbbc69bc, not /home/cody/zisk eed62f4d9; ziskemu rebuilt at the pin. Scheduled after S31 (rule 20). Evidence: REVIEW/memcpy-staging.md, LOG.md S30.2.

Rule 21 now stops at revision-4 spend $3,500: total $5,999.01 by `zmap cost agents` (baseline $2,499.01). Rule 23 in force: decisions in DECISIONS.md.

## S31 relocatable proof text (2026-11-30, S31Names, S31Finish; branch `s31`)

- Prep (`17406848`, S31Names): `addr%`/`sym%`/`plat%` (`Vc/Addr.lean`), `Image/Names.lean`,
  `Platform.lean`, `platform_addrs.json`, `zmap relocate`, `zmap names check` in the hook and
  `zmap check`, item names by offset (`cut_<off>`, `leaf_<off>_<j>`, `run_<off>`).
- Rewrite: the coordinator ran `zmap relocate --write` (326 files, counts equal to the dry run;
  `map/relocate.md`). Code literals: `addr%` plan namespace 9,396, registered namespace 74,
  `sym%` 169, `plat%` 542; comments 1,301 / 5 / 39 / 128; unchanged 14 allowed and 26 in
  `#guard_msgs` output; item names cut 1,706, leaf 2,529, run 1,276, call 1.
- Hand fixes (edit tool; 3 declarations failed after the script, contingency threshold 200):
  `Fn/F2/Vc.lean` `pre_rodata` (the one unclassified literal, `a < 0x80200000`, now
  `a < Layout.rodataHi` from `zesu_rodata_range`); `Test/Vc.lean` and `Test/Auto.lean`
  `#print …Open` expected output (the shorter field name fits on one line).
- Build: every module rebuilds (`Machine.lean` imports `Names`). Waves of ready modules, each one
  `flock fullbuild.lock systemd-run … MemoryMax=64G lake build +M…` with an estimated ≤ 52 GiB
  (scheduler `/home/cody/.cache/zesu-tmp/s31/finish/sched.py`): 100 waves, 5,618 s, no OOM. Peak
  per module: `MergeInPlace/C9098/Leaves.lean` 45.6 GiB, `Memset/Table.lean` 41.4,
  `AeLessThan/Proof.lean` 26.4, `MergeInPlace/C11564/Leaves.lean` 24.4, `C10916/Leaves.lean`
  23.9, `BaLessThan/Proof.lean` 21.4. Then the locked full `lake build`: 742 jobs OK.
- Pre-existing, not S31: `Test/Difftest.lean` (`zesu-difftest`, not in the default target) fails
  with `Unknown identifier Gen.DTF`; the image now splits segments into `Gen.<F>_p<k>`.
- Gate: `lake exe zesu-status` against the recording before: 32 plans, all 133 statement hashes
  equal, 3,906 items equal in number, order, pc and state, names equal through
  `map/renames.json`; `#print axioms` of the 133 theorems byte-identical; `zmap names check` over
  `git ls-files 'ZesuExec/*.lean'` (586 files): 0; `git grep` for `leaf_80…`/`cut_80…`: empty.
- Tools: `varloc.hand_facts` reads `def x : Nat := addr% NS + 0x<off>` (it found no pc after the
  rewrite: 3 `test_varloc` failures, `validation.json` without hand facts); `replay.tier2_costs` matches
  offset names and resolves ledger text through `renames.json`; tests `test_famconf`,
  `test_merge.AltCuts` expect offset names; viewer queue rows show the item and `NS+0x<off>`.
  `ZesuExec.lean` imports `Test/AddrGen`.
- Step 6: `Fn/MergeInPlace/C10916/famconf.json` names the copy by `key` and each cut as
  `[key, "0x<off>"]`; `famconf.load_spec` resolves them through `map/map.json` (`Gen.lean`
  unchanged, `--check` passes). Reported, not converted: see GO.md § S31.
- Checks: `make -C tools/zmap map test` 137 OK; `tools/verify.sh`: forbidden constructs, layering,
  image check, map freshness, `zmap check` all PASS.


## S30.5 Platform layout follows the pin (S305Prep, S305Fix, S305Fin; 2026-11-30, branch `s305b`)

- Step 2. `ZesuExec/Platform.lean` holds the 12 constants the guard checks, one line each with
  the pinned line (`mem.rs`, `ctx.rs` at ZisK `fbbc69bc`); `Layout.*` (`Machine.lean`) and `Zisk.*`
  (`Service/Basic.lean`) are defined from them (D35); `stackTop` stays `sym% _init_stack_top`
  (D36). `platform_addrs.json` lists the new literals and the system/output ranges.
  `python3 -m zmap platform --strict`: 12 rows agree, 0 warnings.
- Step 3. Moved: `extraParams` `0xa0000f00`→`0xa0400f00`, `sysAddr` `0xa0000000`→`0xa0400000`,
  `csrAddr` `0xa0008000`→`0xa0408000`, `outputAddr` `0xa0010000`→`0xa0410000` (`marchidAddr`
  `0xa040f890`). Service headers re-cited at the pin; no service changes behaviour; `git grep
  "eed62f4d9\|/home/cody/zisk" ZesuExec` is empty. `REVIEW/platform-audit.md` has no "differ" row;
  `REVIEW/memcpy-staging.md` rewritten for `0xa0400f00`; `OPEN/services/extra_params.md` marked
  superseded.
- Step 4. `tools/svc_test.py` defaults to the pinned `ziskemu` (sha256 `ef6a04b2…e2b5`), takes its
  addresses from `map/platform.json`, harness patch applied (D11), `rev8` stubs removed (D37).
  No tool default uses an `eed62f4d9` emulator (D42).
- Step 5. `map/platform.json` emitted by `zmap platform --emit`; `zmap platform` fails when it is
  stale (D38). `tools/snap.py` reads the staging word and regions from it and refuses a runner
  whose `ZISK_SCRATCH` differs. All 21 Unicorn sets and 5 emulator sets re-taken
  (`/home/cody/.cache/zesu-tmp/s305b/retake_unicorn.sh`, `render.py`), the 23 generated Lean data
  files re-rendered (7 changed: DTF, B10553, B9057 `Snaps`; `Memmove`/`Sha256` `SnapData`;
  `SszRoot` `Prog`/`SparseSnapData`), every `post_snapshot` rebuilt.
- `zesu-difftest` (`Test/Difftest.lean`): builds again (`Gen.DTF_p0`, D22 closed) and accepts 19
  sets (adds M9098, L5392, A4980, S9080; not B10553/B9057, D40): 233 of 233 snapshots agree
  (`s305b/difftest.out`, after the final rebuild).
- Step 6. Proofs. Three wave builds (the last one full: a comment edit in `Service/Memcpy.lean`) (`s305b/sched.py`, each wave one `flock fullbuild.lock
  systemd-run … MemoryMax=64G lake build +M…`). Repairs:
  - S31 had named the witness value `0xa0010000` `plat% outputAddr`; with the move 14 witnesses
    changed silently; written back as `plat% ramAddr + 0x10000` (D39).
  - Witnesses that reach `memcpy` and held the old staging word in their window: the 8 bytes at
    `extraParamsAddr` added (`SortBlock` `C10553`/`C9057` `NonVac`, `F4/Witness`; D44).
  - `Sha256/Body`, `Sha256/Tail`: the staging word's end `ramAddr + 0xf08` → `extraParamsAddr + 0x8`.
  - ROM base written `addr% TX` → `plat% romAddr` at 46 sites in 24 files (D43); a comment literal
    in `Service/Memcpy.lean` the names check caught.
  No restated proof needed more than a few edits; contingency (twice the original ledger cost →
  conditional) not taken; no function changed status.
- Hashes. `zesu-status`'s `constHash` kept only the name of a definition in its memo (`return`
  inside a `match` arm, D45): `pre`/`post` hashes saw no definition bodies. Fixed; the fixed tool on
  HEAD's build (`wt-s31`) and on this one: 13 of 32 plans change, 44 of 133 hashes; the
  per-constant comparison of everything those statements reach finds exactly
  `Layout.extraParams`, `Zisk.csrAddr`, `Zisk.outputAddr` changed (so nothing from the
  `plat% romAddr` edit). `STATEMENTS.md` § S30.5 lists each. Items: 3,906, equal. `#print axioms` of
  the 133 guarded theorems byte-identical to HEAD.
- Step 7. `STRICT_IN_CHECK = True` in `tools/zmap/platform.py`.
- Gate S30.5 (after the last rebuild): locked `lake build` 742 jobs OK, then `ZesuExec.Axioms`,
  `zesu-status`, `zesu-difftest` (812 jobs OK); audit without a "differ" row; `tools/svc_test.py` on
  the unpatched pinned emulator: 12 of 12 checks PASS, 100/100 cases each (`map/svc_test.json`);
  `zesu-difftest` 233/233 agree on the 19 accepted sets; `zmap platform --strict` pass (12
  constants, 0 warnings); `make -C tools/zmap map test` 155 OK; `tools/verify.sh`: forbidden
  constructs, layering, image check, map freshness, `zmap check` (strict platform guard and
  snapshot regeneration) all PASS. Regenerated map outputs committed as in S31.
- Cost (`zmap cost agents`): S305Prep $7.84, S305Fix $14.80 (ledger 903), S305Fin $7.23 at the gate
  (ledger 904).

## S35 steps 2-4: the top of the proof (S35Top; 2026-11-30, branch `s35b`)

- Level (`OPEN/top/MEANING.md`, ends with the recommended level of each of the 36 files): the
  execution side over EVM-Sail's `verify_stateless_payload`, the envelope as models (D-S35.1).
- Step 2. `ZesuExec/Fn/GuestMain/Model.lean`: M3 output (`resultBytes`, `failedOutput`),
  `sailVerify`/`sailAccepts`, `Params` (fields M1 `decode`, M2 `requestRoot`, M12 `blockSizeOk`,
  M15 `fits`, `accel`; hypothesis `oracle` on EVM-Sail's private `nativeAccelerateBytes`),
  `expected`. `Fn/GuestMain/Spec.lean`: M14 (`InputAt`, `IoFresh`, `Published`), `Pre`, `Post`,
  `Contract` (draft, unreviewed; `map/reviews.json`). `Fn/GuestMain/EvmInit.lean`: verbatim copy
  of EVM-Sail's `sail_model_init`, `rfl`-checked by `ZesuExec/Test/EvmInitCheck.lean` in a new
  default `lean_lib` (the first full build failed: `Evm` and `LeanRV64DExecutable` both declare
  `main`; D-S35.10).
- Step 3. `ZesuExec/Top/Statement.lean`: `ZiskStart`, `Outcome`, `def ZesuCorrect (P : Params) :
  Prop` over `SailReaches`/`Rel` from `_start`; elaborates; no proof.
- Step 4. `ZesuExec/Fn/Entry/GuestPre.lean`: `guest_pre` (`hPre` for the draft), `start_guestMain`
  (its one hypothesis `Contract P inp B`), `zesuCorrect_of_guestMain`, `ziskStart_nonvacuous`,
  `guest_pre_nonvacuous`; axioms `propext`, `Classical.choice`, `Quot.sound` (guarded in
  `Axioms.lean`).
- Decisions D-S35.1 to D-S35.12; statements `STATEMENTS.md` § S35. Ledger 905 (step 2), 906
  (steps 3-4 and gate).
- Gate S35: `MEANING.md` done; the statement elaborates; `_start` has no hypothesis other than
  `guestMain`'s contract (`start_guestMain`). Checks: see GO.md § S35.

## S30.3 Backfill (S303Backfill; 2026-11-30, branch `s303`)

- Non-vacuity (tier 1). `zmap pack` learned open non-vacuity items (D303.1): a function with an
  end theorem and no `pre_nonvacuous` gets `theorem pre_nonvacuous : ∃ m, Pre m` before `end <ns>`
  of the module declaring `Pre`. Packs `/home/cody/.cache/zesu-tmp/s303/packs/F{0,2,3,6}.md`, four
  `sonic` provers (prompt `replay.prompt`, `INTEGRITY` verbatim, ≤ 5 attempts): F0 HIT 1, F2 HIT 2,
  F3 HIT 3, F6 HIT 2 (`s303/logs/attempts.jsonl`); `zmap replay audit` (with the four packs,
  `--notes`): all clean. The proofs replace the anonymous `example`s of `Fn/F{0,2,3,6}/Spec.lean`
  (D303.2). F4 and F5 already had `pre_nonvacuous`; their waivers were stale (D303.3).
- Snapshots. `tools/snap.py` gained F0 (`remap_profile`, `tools/snap_inputs/remap.json`), F3
  (`next_uint64_profile`, `next_uint64.json`) and F4, F5, F6 (the runner's profiles). All 26
  Unicorn sets taken with `/home/cody/.cache/zesu-tmp/s303/retake_unicorn.sh` (S30.5's recipe plus
  the new sets; F1 and F6 with `--input` lists that leave out the rows outside `Pre`, D303.6): the
  271 earlier files differ from HEAD in `snap_py_blob` only, the 18 Lean data files re-rendered
  from them are byte-identical (D303.8). New sets: F0 5, F3 13, F4 6, F5 6, F6 30 rows; F1 18 (one
  row removed), F2 26, TX 16.
- Checks. `tools/snap_post.py --kind win` renders the eight sets as `Emu.ESnap` windows
  (`Fn/<F>/Snaps.lean`); `Fn/WinSnap.lean` holds the numeric `Pre` helpers; `Fn/<F>/Snap.lean`
  holds `snapOk` (testable `Pre` clauses and `Post`, D303.4, D303.5) and `post_snapshot` (`decide
  +kernel`): F0, F1, F2, F3, F4, F5 (`ToOwned.snapOk`), F6, TX. 12 `#guard_msgs` axiom entries.
- `zmap check`'s regeneration passes `--elf` (D303.7): F2's set needs the extracted runner of
  zesislar `1ddfae683`, whose default ELF path does not exist.
- `map/waivers.json`: `waivers` is empty.
- Build: `F0.Spec` and `F2.Spec` sit below DTF and TX, so the wave scheduler
  (`s303/sched.py`): 94 waves, 604 of 604 modules, 1,252 s, no failure; then the locked full
  `lake build`: 759 jobs OK.
- Gate S30.3: `make -C tools/zmap map test` 156 OK; `tools/verify.sh`: forbidden constructs,
  layering, image check, map freshness, `zmap check` all PASS; `zmap check`: pass, with no waiver
  entry (30 closed functions, every one with `nonvacuity` and `snapshot` in `map/map.json`, 30
  snapshot regenerations equal). `zesu-difftest` on the eight sets: 120 of 120 agree
  (`s303/difftest.out`).
- Cost (`zmap cost agents`): S303Backfill $15.42, the four provers $0.01 each (ledger 905–910).

## S34 step 3, interpreter probe (S34Interp, 2026-11-30, branch `s34c`)

Image extended (D46). `ZesuExec/Fn/Interp/`: `Runs` (states, 99 cut pcs, 14 `sym_run`s; every probed run succeeds), `Model` (frame model, D47–D50), `Spec` (`absF`, `Pre`, `Post`), `Vc` (plan `RD`, 94 cuts: entry, dispatch head, epilogue, 87 jump-table targets, `ADD`/`PUSH1` bodies and joins), `Lemmas` (table facts by `decide +kernel`, region facts, `cutH_facts`), `Exits` (`inv_same`, `epi_goal`, `jump_goal`, table-word evaluation), `LeavesD` (the four join leaves, generic in the join pc), `ItemsD` (items). Builds: `lake build +ZesuExec.Fn.Interp.ItemsD` ok; `forbidden.sh` ok; `zmap names check` 0 literals. Not run: locked full build, `make -C tools/zmap map test`, `tools/verify.sh`, `zmap check` (request budget). Hand-off: `ItemsD_wip` text for the dispatch-head leaves and the epilogue return is at `/home/cody/.cache/zesu-tmp/s34c/ItemsD_wip.lean` (three small errors listed in GO.md); then the `ADD`/`PUSH1` heads and bodies (the 256-bit add identity is proved in `/home/cody/.cache/zesu-tmp/s34c/add256b.lean`), the entry, then MLOAD (D53).

## S34 step 2 Irreducible probe `BAD` (S34Irreducible, sub-agents S34bOuter, S34bInner; 2026-11-30, branch `s34b`)

- Contracts (ledger 905): 4 new drafts for the multi-entry region's callees in
  `ZesuExec/Fn/BaDetect/Contracts.lean` over the hash-map model `HashMap.lean`; contingency S34
  not fired (4 ≤ 10, DECISIONS S34b-1). `reviews.json`: 5 drafts, caller obligation on `f_8001e8fc`.
- Plan (ledger 906): `Spec.lean` (machine-only footprint contract, `Sig` carries the four
  assumed specs), `Runs.lean` (S17's 145 pcs + 7 hand cuts; 24 runs, 47 region leaves),
  `Plan.lean` (`zesu_plan BAD`, 23 cuts: entry, 14 S17 region cuts, epilogue join `+0x28f4`, 7
  hand cuts; the other 129 cut points not in the plan yet). Lemmas: `Lemmas.lean` (hash-map
  framing `map_same`, `trackOk_frame`), `Step.lean` (`step_frame`, `leaf_frame`, `E_same`),
  `CutOk.lean` (`cutF`). Image/names extended (DECISIONS S34b-5).
- Proved (all compile with `lake env lean --tstack=4000000`, no sorry): cut lemmas of the 8
  frame-only cuts (`Proof.lean`); leaves `26d4_0` (Proof), `25d0_0` (Outer), `26d8_0`, `287c_0`
  (Inner). Closed cut points: `BAD+0x25d0`, `0x26d4`, `0x26d8` (3).
- Not run (stopped at the run's request budget, DECISIONS S34b-6): locked full build (the image
  changed: near-full rebuild, use the wave scheduler), `make -C tools/zmap map test`,
  `tools/verify.sh`, `zmap check`, `zesu_assemble BAD`, `Axioms.lean` entries (no end theorem yet).
  Module builds note: `lake build` of these modules in parallel hit the 48G OOM once; build them
  one at a time.
- Hand-off, in order: (1) multi-region cut lemmas (`entry_wf`/`entry_match`; a `setVars` variant
  of `entry_match` for `c16c`/`c2a4`; a lemma `Sym.init 0 off n` ↦ `rd m σ.fb off n` for frame
  reads); (2) remaining at-leaves listed in `/home/cody/.cache/zesu-tmp/s34b/GUIDE.md` (outer:
  Outer.lean, inner: Inner.lean; infeasible ones: `25b8_1/2`, `26dc_1/2`, `28b4_0`); (3) call
  leaves `262c_2/3`, `275c_1`, `278c_0/1`, `2858_0`, `28a4_0` need framing lemmas per callee
  (Post ⇒ `Core`/`Heaped` at the return; for `GopCS` a two-header `Same` across the rehash using
  `ValsFrom`); store leaves `27e4_0`, `28b4_1` via `trackOk_frame` (values area is not read).
- Cost (`zmap cost agents`): S34Irreducible $25.45, S34bOuter $1.42, S34bInner $1.45: $28.32.

## S34 step 1: compressed forms and `zkvm_abort` (S34Ecall, S34EcallB; 2026-11-30, branch `s34a`)

- Sail model regenerated with `Zca`; `Configured.misa` requires `misa.C`; machine model `decodeC`,
  `execC`, `stepC` (in `next` after the services); `ziskExit` fetches at any 2-aligned `pc`.
- `Sail/Forms/Compressed.lean`: 2-byte fetch, `F_RVC` fetch at 4-aligned and `≡ 2 mod 4` `pc`,
  the `F_RVC` arm, nine decode and nine redirect lemmas, `decC_sound`, `fetchedC`, seven
  `simC_*`, `sail_stepC_sim`. `Forms/Common` etc. generalised (`Fetched`, `sim_of_run`, `*_at`).
  `Sail/Run.sail_runsIn` and `Fn/Preserve.next_preserved` cover `stepC`.
- `Fn/SvcSteps`: `cStep`, `next_cStep`, `cStop`, `next_cStop`. `Fn/Abort`: `abort_spec`,
  `abort_sail`, `pre_nonvacuous`, `post_snapshot`; `legacyFns` entry; `Axioms.lean` guards for
  `decC_sound`, `sail_stepC_sim` and the four `Abort` theorems.
- `Test/Decode`: table size 23804, `decode_ctable` (8 instructions of `zkvm_abort`).
  `tools/check_image.sh` reads compressed encodings (0 mismatches, 23804 words).
- `namespaces.json` registers `zisk_host.zkvm_abort`; `names gen`. `analyze.py`: blocker
  `misaligned-32` (`zkvm_log` 3 sites); census skips it; `static.json` rebuilt; new test.
- `svc_test.py` check `fn-zkvm_abort` (noreturn harness): 100/100; `exit` 100/100. Emulator set
  `fn-zkvm_abort` taken; the other five sets re-taken (only `svc_test_blob` differs).
- Checks: full wave build 592/592 modules, 0 failed; `lake build` 747 jobs OK; `make -C tools/zmap
  map test` OK (163 tests); `tools/verify.sh`: forbidden constructs, layering, image check, map
  freshness, `zmap check` all PASS. `zkvm_abort` is `closed+sail` in the map. The first `make map`
  exposed the namespace clash of D-S34.1h (fixed, rebuilt, checks re-run).
- Ledger 908 (S34EcallB); 905 (S34Ecall) was already stopped `open`.

## S33 leaf-check chain, then `__anon_9057` (S33LeafChain + Seg1–Seg5; 2026-11-30, branch `s33`)

- Step 1. `Vc/LeafCheck.lean`: `leaf_check` (depth 2) / `leaf_check n`. An atom premise of a step
  lemma no hypothesis closes may be closed by one more tagged lemma (declaration order, first
  that closes). Arithmetic premises left open are deferred to the arithmetic stage (S33-2). Two
  S25 defects fixed (S33-3): conclusion conjuncts join the known facts one by one; the lemma's
  telescope stops at its own binders.
- Step 2. `Fn/Rotate/Steps.lean`: `slice_revAt_zero`, `slice_rev_short`, `slice_next_k`,
  `slice_end_k` tagged (S33-1). `C8330/Leaves.lean`: 7 hand leaves deleted; `zesu_auto R8330`
  closes 14 of 14 (was 7). `FreeF` unchanged 29 of 29. `Test/Auto.lean` item 7: `TA` closes only
  through two chained lemmas (`leaf_check`), `leaf_check 1` fails, the false leaf `TC` fails.
- Step 3 (census `s33/LcCensus.lean`, `s33/cen_*.jsonl`; before = W `098d8eb7`):
  - the 13 rotate leaves S25 missed: 7 close (`50_1`, `c0_1`, `120_1`, `50_4`, `c0_2`, `c0_3`,
    `120_2`); `0_2`, `0_3` chain but their register equations defeat the arithmetic stage; `0_0`,
    `0_1`, `50_2`, `50_3` need three lemmas in sequence.
  - automatic leaves before → depth 1 → depth 2: R8330 7 → 11 → 14 of 20; FreeF 29 → 29 → 29 of
    32; B9057 2 of 606 tried (before; d2 run disturbed by the step-4 rebuild, 1 of 562); B10553
    6 of 897 / 6 of 917 so far (run unfinished at hand-off). SortBlock forms have no tagged step
    lemma, so chaining cannot add there.
  - seconds per leaf (one process, no import): R8330 1.17 → 1.41 → 1.91; FreeF 4.92 → 4.94 → 5.30;
    SortBlock ≈ 0.5–1.2 (fast failures). Below 10 s: contingency not taken, depth 2 default.
- Step 4. Generator `tools/sortnet/ip9057.py`: S31 names, `addr%` in `IpTable`, placeholders for
  formless `REACH` cuts (S33-6), segment modules `ip9057_s1..5.py` (`FORMS`, `IMPORTS`,
  `CUT_IMPORTS`, `ALT_FORMS`), `ALTS` (3 alt cuts at `0x80070fe4`, indices 392–394). Five
  segment provers in worktrees `wt-s33-s1..5`, branches `s33-s1..5`:
  - forms: 73 of the 75 cuts (all but `0x800701c4`, `0x80070208`, Seg1), plus the 3 alts.
  - leaves proved: Seg1 27 (incl. S28's `4ab4_0/1`), Seg2 3, Seg3 8, Seg4 13, Seg5 24 = 75.
  - open: Seg1 `5118_1/2`; Seg2 ~40 (b0c, b98, ce8, dc8_1, f10, f18, f48, f68, f84, e50, ebc, fe4
    and alts); Seg3 26; Seg4 the rotation exits, `mergeExternal` loop, f0, i1/i2, `75e4_1`,
    `7664_1`; Seg5 16 + S28's `49bc_1/2`. Lists in each report (history://S33LeafChain.SegN).
  - condition 4: infeasible by arithmetic Seg1 8 (`4b38_1..3`, `4bc8_1/2`, `4d88_1`, `50a0_1/2`),
    Seg3 `5c7c_0/1`; by distinct keys none.
  - rule breaches reported by provers: `sorry` in a draft for one edit (Seg2, Seg3, Seg4), a
    Python string replace on `IpS3Leaves1.lean` (Seg3). None committed with `sorry`.
- Cost (`zmap cost agents`): S33LeafChain 17.15 (ledger 905 steps 1–3, 906 step 4), Seg1 20.47,
  Seg2 17.62, Seg3 19.33, Seg4 20.77, Seg5 19.26: step 4 ≈ $106 so far (cap $300).
- Hand-off: see GO.md § S33.
- **S33 finish (S33Finish + W1–W6; ledger 908, provers 909).**
  - Integration `50268de8`: S2/S4 forms into `C9057.S2`/`C9057.S4` (S33-12), segment heads
    merged, `Ip1Runs`/`IpTable`/`IpCuts` regenerated (`IpCuts` build 32 min, `Ip1Runs` ≈ 20 GB),
    segment leaf modules root-imported. Rule-18 audit of `IpS3Leaves1.lean`: correct (S33-11).
  - Wave 2 (six shares; rate limit stopped all at once, resumed ≤ 3 concurrent): W4 forms for
    `0x800701c4`/`0x80070208` (`IpW4Forms`, S33-15), so every cut of the plan has a form and a cut
    lemma; leaves proved W1 18, W2 11, W3 23, W4 21, W5 18 (share closed), W6 28 = 119.
  - Open: 19 leaves, 0 cuts (`missing_B9057.txt`): `49bc_1/2`, `52b4_2` (memcpy), `55f8_3/4`,
    `5664_5/6`, `6bd4_1/2`, `70d8_0`, `7180_1/2` (no blocker named, budget), `5cc4_0`, `621c_1`,
    `63f0_1`, `578c_a1_1/_3`, `578c_a3_1/_3` (need form changes across owners, S33-18).
  - Of the 75 cut points: 66 closed (form, cut lemma, every leaf); open 52b4, 55f8, 5664, 5cc4,
    621c, 63f0, 6bd4, 70d8, 7180; alts 392/394 open, 393 closed.
  - Condition 4 (`__anon_9057`, both waves): 38 leaves infeasible by arithmetic only (Seg1 8,
    Seg3 2, W1 1, W2 3, W3 2, W4 1, W5 3, W6 18), none by distinct keys only.
  - Census at depth 2 on the final plans: B9057 4 of 809 tried (5 hung, skipped; before 2 of 606
    on the pre-S33 plan), 0.71 s/leaf; B10553 6 of 987 (8 skipped; before 6 of 943), 1.29 s/leaf.
  - No end theorem (S33-19). Ledger ids: W1–W6 all got 909 from parallel starts (stop records carry
    the agent).
- **S33 last (S33Last; ledger 910, stopped open; $21.8 by `zmap cost agents`).** S33-18 form changes
  made (DECISIONS S33-21…23) and the 7 affected leaves proved: `5cc4_0`, `621c_1`, `63f0_1`
  (`IpXDc8`), `578c_a1_1/a3_1` (`IpXIh2`), `578c_a1_3/a3_3` (`IpXBs2`); commit `fe990895`. Focused
  `lake build +ZesuExec` 822 jobs OK. Open: the 12 time-only leaves; a draft of `55f8_3` did not
  build and was deleted. No assembly (S33-24). No sub-agent tool, so no provers were dispatched.

## S38.3 One build tool, no lock, no waves (S38Build, 2026-12-01, branch `s383`)

- **How to build from now on (rule 13):** `tools/build.py [targets…]` is the only way to build.
  Targets as for `lake build` (`+Module`, a library or executable, nothing for the defaults), or a
  `.lean` file or a directory (its modules). `tools/build.py --cone FILE` prints what an edit to
  FILE rebuilds and the estimated time; `--dry-run` prints the rebuild set, grant and `N`;
  `--profile` stores a lakeprof log and report in `map/buildprofile/<commit>/`; `--mem GIB` asks
  for less. There is no `fullbuild.lock` and no wave build any more.
- `tools/build.py`: rebuild set from the import graph (`lakefile.lean`'s libraries, header
  imports) and the changed sources (no `.olean`/`.trace`, or newer than the `.trace` with a
  SHA-1 other than the one recorded at the last successful build in `.lake/build.py-sources.json`);
  peaks from `map/build.json`; `N` = the largest count whose `N` largest peaks plus 1 GiB fit the
  grant; `LEAN_NUM_THREADS=N lake build` in a `systemd-run --user --scope` with `MemoryMax` = grant
  and no swap; one retry at `N/2` after a memory kill, recorded under `events` in
  `map/build.json`; per rebuilt module wall (Lake's log), CPU and peak RSS (`VmHWM` of the scope's
  `lean` processes, sampled every 0.5 s) merged into `map/build.json`. Admission ledger
  `/home/cody/.cache/zesu-tmp/buildbudget.json` (file lock held for milliseconds; 150 GiB for all
  worktrees; first come first served; dead builds dropped by pid and start time).
- `map/build.json` is schema `zmap.build.v2`, seeded from S37's `map/buildprofile/modules.json`
  (copied from `exec-spike` `d17d0b56`): 885 modules, 825 with a peak. `zmap metrics` reads
  `cpu_s` and `peak_gib`. Deleted: `tools/wavebuild.py`, `tools/buildstat.py` (and its test).
  `tools/imagecheck.py` builds `map/image_sensitive.json`'s modules in one `build.py` run;
  `tools/verify.sh --build` and its map-freshness check and `make -C tools/zmap status` build
  through `build.py`.
- **Unverified item confirmed** (toy package, two git worktrees, 4 modules of `IO.sleep 4000`,
  Lean 4.29.0): `LEAN_NUM_THREADS` bounds Lake's concurrent `lean` processes (`N=1` 17.1 s, `N=4`
  4.5 s). Two `lake build` runs in different worktrees do not block each other (together 4.7 s).
  Two `lake build` runs in one worktree do not serialise either: both built all four modules at
  once. `build.py` in one worktree: the second run printed "another build.py runs in this
  worktree; waiting for it", started after the first ended and found 0 of 4 modules to rebuild.
- Real build (this worktree, `.lake` empty, `--mem 20`): `+ZesuExec.Machine`, 4 modules, fence
  5.9 GiB, `N=4`, peaks 1.36 to 1.40 GiB measured and merged; rerun 0 of 4; a touched but
  unchanged `Platform.lean` 0 of 4; an edited one 2 of 4. Memory kill forced with test peaks of
  0.03 GiB (fence 0.1 GiB, `N=2`): killed, retried at `N=1`, killed, event recorded, exit 137.
  `--profile`: lakeprof log and report written.
- What the seeded peaks imply: a full build asks for 150 GiB and runs at `N=4` (the four largest
  peaks, `MergeInPlace/C9098/Leaves` 45.6, `Memset/Table` 41.4, `AeLessThan/Proof` 26.4,
  `MergeInPlace/C11564/Leaves` 24.5 GiB, sum 139 GiB); estimate 3,045 s, critical path
  2,444 s. 23 modules peak above 8 GiB; S38.2 lowers them and raises `N`.
- Decisions D-S38.3a to D-S38.3f. Ledger 913 (S38Build).

## S38.2 items 4 and 5: tables, snapshots, axiom guards (S38Tables, 2026-12-01, branch `s38-hot4`)

- **Item 4, `Memset/Table.table_words`** (statement unchanged): five blocks of at most 64 entries
  (≤ 256 words), each `blockOk b0 n` one `decide +kernel` that finds the one code segment meeting
  the block's bytes (`segCheck`) and checks its words there; `segCheck_spec` (general, proved)
  turns that into `zesuImage.word? pc` for every `pc` of the block; an image-free `decide` gives
  the `addi` decoding facts. Module: 41.4 GiB / 178 s (S37) → **3.56 GiB / 27 s**.
- **Item 4, `post_snapshot` above 4 GiB:** the three `Rotate` copies move `post_snapshot` from
  `Proof.lean` to a new `C<k>/SnapCheck.lean` (`snap<i>_ok` per snapshot, combined by
  `List.all_cons`); `SszRoot.Snap` gets `Sparse.`/`Prog.snap<i>_ok` combined by
  `all_of_getElem`. Names, statements and axioms unchanged. `Rotate.C10572.Proof` 17.1 GiB / 61 s
  → `SnapCheck` **7.06 GiB / 65 s** (`Proof` 1.5 GiB / 0.6 s); `C12629` 7.3 → 3.84 GiB;
  `C8330` 4.9 → 2.94 GiB; `SszRoot.Snap` 5.4 → 3.40 GiB (36 s). Not changed (D-S38.2.4c):
  `AeLessThan`/`BaLessThan`/`MemSwap.C9080` (assembly, item 3), `SortBlock.C10553.SnapCheck`
  (already per snapshot).
- **Item 5:** 145 guards moved out of the root `Axioms.lean` into 30 `Fn/<F>/Axioms.lean` (per
  copy for families, text unchanged); the root keeps the 13 framework guards and imports the 30
  files (`Test/Vc` needs every end theorem through it). Each file builds in 0.6–8.8 s, 1.4–2.0 GiB.
- **Checks:** `tools/build.py` (whole tree) passes; `zesu-status` before/after: 35 functions,
  140 statement hashes and every other field identical; all `#guard_msgs` axiom texts in the
  tree identical (185); Rotate `post_snapshot` `[propext]`, SszRoot `[propext, Quot.sound]` as
  before; `table_words` (no guard, not an end theorem) now `[propext, Classical.choice,
  Quot.sound]` (D-S38.2.4b). `make -C tools/zmap map test` 179 tests OK; `tools/verify.sh`:
  forbidden, layering, image check, map freshness, `zmap check` PASS.
- **Cones** (`build.py --cone`): `Memset/Table.lean` 223 modules, `Rotate/C10572/Proof.lean`
  168: above the 100-module merge limit, committed separately (D-S38.2.4e).
- Decisions D-S38.2.4a–e, D-S38.2.5a–b. Ledger 914 (S38Tables).

## S38.3 fix: `build.py` rebuild set and memory-kill detection (S38Build, 2026-12-01, branch `s38-buildfix`)

- Bug (S38ProbeMod): after a targeted build, a whole-tree `build.py` counted 4 of 902 modules
  (fence 11.2 GiB), Lake started 337 jobs, and the scope died at 26 s with rc 143; no retry, no
  event. Two causes: the rebuild set saw only modules whose own source changed, not importers of
  a module a targeted build had rebuilt; and systemd's `OOMPolicy=stop` ends the scope with
  SIGTERM, which was not counted as a memory kill.
- Fix: the rebuild set is now read from Lake's own `.trace` files. `build.py` reproduces Lake's
  hashes (Lean's `mixHash` and `String.hash`, checked against a toy `lake build`). A module is
  stale when an output is missing, its source hash differs from the trace's, or an import's
  `importAllArts` or transitive-imports hash differs from the import's current one; then its
  cone. No file times, no `.lake/build.py-sources.json`. rc 143/−15 counts as a memory kill.
- Checks in `wt-bfix`: whole-tree dry run 215 of 935 modules: exactly the cone of the 7 modules
  `lake build --no-build` reports as needing a build (the tree is behind `exec-spike`: new
  `Axioms` modules, `C9057/Ip1Runs` and their importers), where the old code said 139 and missed
  4 of the 7. `+ZesuExec.Fn.TX.Spec`: 0 of 202; with `Decode.olean` moved away 74 of 202 (its
  cone in that closure; whole tree 719), 0 again after it was put back. Runtime 1.0 s for the
  whole tree (22.8 MB of sources hashed). Unit tests: Lake hash values, targeted-build importers,
  early cutoff, a change two levels down, missing `.olean`, rc 143/−15.
- Decisions D-S38.3g, D-S38.3h.

## S38.2 step 3, `zesu_assemble` memory (S38Assemble, 2026-12-01, branch `s38-hot3`) — ENGINE MERGE

- **Engine merge (S38.8):** `Vc/Assemble.lean` changes; `build.py --cone`: 432 modules. Merge it
  as the day's one engine merge, nothing else merged until its check passes.
- Unverified note confirmed for the six (D-S38.2.3a): none had `F.run_<off>`. Aliases added before
  `zesu_assemble` in `MergeInPlace/C9098|C11564|C10916|C7964/Leaves.lean`, `AeLessThan/Proof.lean`,
  `BaLessThan/Proof.lean`, and `MemSwap/C9080/Proof.lean` (through `run_stops`).
- Alone peaks (DeclTime or `build.py`), before → after: C9098.Leaves 45.6 → 3.4 GiB (assembly
  265 → 0.2 s), Ae 26.4 → 3.4, C11564 24.5 → 4.2, C10916 23.8 → 3.9, Ba 21.5 → 3.4, C7964 18.1 →
  3.7, MemSwap.Proof 11.7 → 1.6 GiB.
- `SortBlock/C10553/Proof` (18.1 GiB, aliases present): one kernel declaration held every cache;
  `zesu_assemble` now makes each missing run equation `F.run_<off>` (own declaration and own
  elaboration context) and `F.reach_runs/_pos/_cuts/_leaves` (D-S38.2.3d). Measured with the
  split but runs in the main context: 8.4 GiB (1 thread), 8.2 GiB (8); with the runs in their own
  contexts (scratch copy of the command): 7.2 GiB, 85 s. Stop-list lemmas moved into the engine
  (D-S38.2.3e); `tools/sortnet/runaliases.py` fixed for `addr%` pcs.
- `map/build.json`: rows for Ae, Ba, C10916 set from DeclTime, C9057 rows raised to the s33
  alone peaks (Ip1Runs 8.8 → 25.0 GiB; it OOM-killed a 19.7 GiB fence) (D-S38.2.3f).
- Finding for S38.3: `build.py`'s `BUILT` regex lacks `ℹ`, so modules that print info
  (every `zesu_assemble`/`sym_run` module) are never merged into `build.json`.
- Ledger 914 (S38Assemble).

## Engine merge 2026-12-02: s38-hot3 (Vc/Assemble.lean, cone 432)
Per S38.8 at most one engine merge per day; nothing else merged until its targeted check passes.

## S38.2 item 2: `sym_run` in parallel (S38SymRun, 2026-12-01, branch `s38-hot2`)

- `tools/splitruns.py` (`times`, `split`, `join`, `split --check`): every `Runs` file whose runs
  exceed 120 s becomes `<P>RunDefs<S>.lean` + `<P>Run<S>/R<k>.lean` + an import-only
  `<P>Runs<S>.lean`; 16 of 45 files, 74 parts, 90 new modules; importers unchanged.
  `map/runtimes.json`: seconds per run (S37 DeclTime, else module time shared, then measured
  parts). `C9057/Ip1Runs` re-partitioned once after its first parts measured 14–331 s.
- All parts measured at most 120 s (Lake log, `N=1`; slowest `C9057/Ip1Run/R8` 119–120 s).
  Hungriest: `C9057/Ip1Run/R8`, `R21`–`R23` about 24 GiB, one `sym_run` each (not reducible by
  splitting files).
- Found: `build.py` dropped Lake's `ℹ` lines (no measurement of any module with info output);
  fixed by the coordinator on `s38-buildfix` (merged here with `exec-spike` 675d9cac).
- Checks: `build.py` whole tree rc 0 (349 modules after the merge); `zesu-status` identical to
  the 0a441984 baseline up to order (35 functions' statement hashes equal); axiom guards build;
  `make -C tools/zmap map test` 181 tests OK; `tools/verify.sh`: forbidden, layering, image,
  map freshness, `zmap check` PASS.
- Decisions D-S38.2.2a–e. Ledger 914 (S38SymRun).

## S38.2 item 1: `zesu_auto` out of the build (S38Auto, 2026-12-01, branch `s38-hot1`)

- **What:** `zesu_auto F` / `zesu_autow F` are queries (`Vc/Assemble*.lean`): they try every item
  without a theorem, add no theorem, print what closes (and the residual of the rest), write JSON
  with `set_option zesu.autoJson`, shard with `zesu.autoShards`/`zesu.autoShard`.
  `python3 -m zmap autoleaves F…|--all [--jobs N] [--render|--check]` (`tools/zmap/autoleaves.py`,
  config `map/autoleaves.json`, results `map/autoleaves/<F>.json`) runs them (imports built by
  `build.py`, queries admitted by its ledger) and writes `Fn/<F>/Auto<k>.lean` (≤ 40 theorems,
  `theorem F.<item> : <statement> := by leaf_diag|cut_auto|leafc_auto`) and `Auto.lean`, which the
  plan's assembling module imports. A theorem from an `Auto<k>` module counts `auto` in
  `zesu_assemble` and `zesu-status`.
- **Plans (14):** generated B10553 186 (5 files), FreeF 29, R8330 14, F1 10, TX 10,
  R7964/R9098/R10916/R11564 1 each; no file for DTF, F2, F6, R10572, R12629 (query closes 0; DTF's
  647-item `set_option maxRecDepth 20000 in zesu_auto` left the build). Every query's closed set
  equals the `auto` items of `map/status.json` at `0a441984`.
- **Moves:** `zesu_assemble` of F1/F2/F6/R8330 into their `Proof.lean`; FreeF's three hand leaves
  from `FreeProof.lean` to `FreeLeaves.lean`. Statement hashes of all 35 functions unchanged; every
  `#guard_msgs` axiom check builds.
- **`zmap check`:** fails on a stale or unaccounted `Auto*.lean`, a missing/extra `Auto` import, a
  plan whose items differ from the stored query, a stored-closed item without theorem, and any
  `zesu_auto` outside `ZesuExec/Test/`; warns when a query's input fingerprint changed.
  `zmap merge` fills status residuals from the stored queries.
- **C10553/Leaves alone:** before (S37) 1,486 s wall, 1,571 s CPU, 4.36 GiB; after (build.py,
  N=1) 7.6 s wall, 69 s CPU, 1.96 GiB. Its 186 items now in `C10553/Auto1..5`: 14–21 s wall each
  (in parallel inside the file), 2,196 s CPU together, peak ≤ 2.47 GiB.
- **Query cost:** B10553 1,437 attempts in 8 shards, slowest shard 13 min; DTF 647 attempts.
- **Decisions:** D-S38.2.1a–h (generated text is `by leaf_diag`, not `leaf_auto`: 182 of 186
  B10553 items fail with `leaf_auto`).
- **Build:** modules rebuilt 452 (engine change: `Vc/Assemble`), build minutes ≈ 171 (wall,
  including memory waits, `N=1`); slowest new module `Fn/Alloc/Auto1` 26 s; hungriest new
  module `Fn/SortBlock/C10553/Auto2` 2.47 GiB. Ledger 914 (S38Auto).

## Engine merge 2026-12-02: s38-hot1 (Vc/Assemble*.lean; zesu_auto query, Auto<k> generated files)
## S38.4 framework (S38Frame, 2026-12-02, branch `s38-framework`) — ENGINE-WIDE merge
Engine change (`Vc/*`, `Image/*`, `Sym/Sound`, `Sym/Summary`, `Fn/Common`): announce per S38.8;
nothing else merged until its targeted check passes. Details in `GO.md` § S38.4.
- Steps 1–5 done; step 6: F0 and the Rotate family (three copies) converted; F1 not converted
  (D-S38.4h). `OPEN/convert/RECIPE.md` written from F0 and Rotate.
- Checks: `tools/build.py` whole tree rc 0; `zesu-status` spec/pre/post hashes of all 35
  functions equal to 54891a76; Rotate plans' cuts/callees hashes changed (D-S38.4f); every
  axiom guard builds. Ledger 915 (S38Frame).

## S38.4 step 6, F1 (S38FrameF1, 2026-12-02, branch `s38-framework`) — same engine merge
- Plans over a variable image: `zesu_plan`/`zesu_planw F (x) over E` (`Vc/Assemble*.lean`:
  `PlanParam`, items `∀ x, …`, generated tactic `intro x; …`, assembly by `vc_sound_of` /
  `vc_soundW_of` under `x`, `hsub`; run theorems closed at `E`, D-S38.4l), tactics evaluate at the
  empty image (`Vc/Tactics.lean` `closeImg`, `closeF0`; D-S38.4m), `zesu-status` reads a plan
  under its binder (`Vc/Status.lean`); engine test `Test/Vc.lean` (`Img.Toy4`).
- F1 converted (`map/convert.json` `converted: true`): `Spec`/`Lemmas`/`Vc`/`Proof`/`Final`, items
  `∀ img`, `Auto1.lean` regenerated by `zmap autoleaves F1` (10 of 10 tried close);
  `AllocContract`, `Alloc.arenaB` into `Alloc/Spec.lean`; F0's summary into `F1/Remap.lean`
  (D-S38.4n–q). `OPEN/convert/RECIPE.md`: F1 section.
- Cones (`build.py --cone`): F1 `Spec.lean` 79 → 80, `Proof.lean` 71 → 72.
- Checks: `tools/build.py` whole tree rc 0 (209 of 1069 rebuilt); `zesu-status` spec/pre/post
  hashes of all 35 functions equal to 54891a76 (cuts/callees changed: F1, TX, DTF and the three
  Rotate plans); `make -C tools/zmap map test` rc 0, 181 tests OK; `tools/verify.sh` rc 0
  (forbidden, layering, image, map freshness, `zmap check` PASS). Ledger 916 (S38FrameF1).

## Engine merge 2026-12-02: s38-framework (S38.4: zesu_fn, Image/Mono, plans over a variable image, zmap gen, convert status; F0, Rotate, F1 converted)

## S38.5 FreeF (CvFreeF, 2026-12-02, branch `cv-freef`)
- FreeF converted into `Fn/Alloc/FreeF` (separate item, agreed with CvAllocF); import lines only in
  `Alloc/NonVacuous.lean`, `Alloc/Axioms.lean`, `ZesuExec.lean`; `map/autoleaves.json` FreeF entry.
- Checks: `tools/build.py` whole tree rc 0 (323 of 1075 rebuilt); `zesu-status` spec/pre/post of
  all 35 functions equal to 8cbbc61a (cuts/callees changed: FreeF); `make -C tools/zmap map test`
  rc 0, 181 tests OK; `tools/verify.sh` rc 0 (forbidden, layering, image, map freshness, `zmap
  check` PASS); `zmap convert status`: FreeF converted. Ledger 917 (CvFreeF).

## S38.5 AllocF (CvAllocF, 2026-12-02, branch `cv-allocf`)
- AllocF converted in `Fn/Alloc` on top of FreeF (`3aa0e495`); outside the directory only import
  lines: `F1/Final` (`Alloc.Contract` → `Alloc.Final`, cone 71), `Scratch/Runs` (`Alloc.Runs` →
  `Alloc.Final`, cone 14), `ZesuExec.lean`.
- Checks: `tools/build.py` whole tree rc 0 (1081 jobs); `zesu-status` spec/pre/post of all 35
  functions equal to `3aa0e495` (AllocF callees changed); `make -C tools/zmap map test` rc 0, 181
  tests OK; `tools/verify.sh` rc 0 (forbidden, layering, image, map freshness, `zmap check`
  PASS); `zmap convert status`: AllocF converted (7 of 35). Ledger 918 (CvAllocF; the start
  record first got id 917, already used by CvFreeF on its branch, renumbered).

## S38.5 F4 (CvF4, 2026-12-02, branch `cv-f4`)
- F4 converted on `fefe0307` (AllocF, FreeF): `Addr`/`Image` generated, `Spec` (`ToOwned.PreAt`,
  `PostAt`, `F4.Contract img`), runs over `F4.image`, `Lemmas`/`Witness` generic in the image,
  `Proof` (`f4_contract_of`), `Final` (`ToOwned.Pre`/`Post`, `F4.Pre`/`Post`, `f4_spec_of`,
  `f4_spec`, `pre_nonvacuous`, `ToOwned.remap_step` for F5). Outside the directory only import
  lines: `TX/Cuts`, `DTF/Cuts` (`F4.Proof` → `F4.Final`), `F5/Spec` (`F4.Spec` → `F4.Final`),
  `ZesuExec.lean` (D-S38.5-F4-a–f).
- Checks: see the commit message. Ledger 919 (CvF4).

## S38.5 F5 (CvF5, 2026-12-02, branch `cv-f5`)
- F5 converted in `Fn/F5` on `fefe0307`; outside the directory only import lines: `TX/Cuts`
  (`F5.Proof` → `F5.Final`, cone 68), `ZesuExec.lean`; `Image/All.lean` regenerated. `F5/Final`
  imports `F4.Spec` for `ToOwned.Pre`/`Post`; after `cv-f4` merges it imports `F4.Final`
  (agreed with CvF4, D-S38.5-F5-a).
- Checks: `tools/build.py` whole tree rc 0 (1089 jobs); `zesu-status` output identical to
  `map/status.json`; `make -C tools/zmap map test` rc 0, 181 tests OK; `tools/verify.sh` rc 0
  (forbidden, layering, image, map freshness, `zmap check` PASS); `zmap convert status`: F5
  converted (8 of 35). Ledger 919 (CvF5).

## S38.5 convert F2 (CvF2, 2026-12-02, branch `cv-f2`)
- F2 converted per `OPEN/convert/RECIPE.md`; `Vc` split into `Vc`/`Entry`/`Loop`; callers
  `F3/Lemmas`, `TX/Cuts`, `DTF/Cuts` import `F2.Final`, `F3/Spec` imports `Fn/Common`
  (D-S38.5-F2a–d).
- Checks: `tools/build.py` whole tree rc 0; `zesu-status` spec/pre/post hashes of all 35
  functions equal to 8cbbc61a (F2 cuts/callees changed); `make -C tools/zmap map test` rc 0,
  181 tests OK; `tools/verify.sh` rc 0 (forbidden, layering, image, map freshness, `zmap check`
  PASS); `zmap convert status`: F2 converted. Ledger 917 (CvF2).

## S38.5 convert TX (CvTX, 2026-12-02, branch `cv-tx`)
- Integration base `b5236459` (`cv-f4` + `cv-f5` + `cv-f2`, D-S38.5-TX-a). TX converted:
  `Addr`/`Image` generated, `Spec` (`PreAt`, `OutcomeImageAt`, `PostAt`, `Contract img`),
  plan over `img` with callee contracts in `Sig img`, `Proof` (`tx_contract_of`), `Final`
  (`Pre`, `OutcomeImage`, `Post`, `tx_spec_of`, `tx_spec`, `pre_nonvacuous`). Outside the
  directory only import lines: `DTF/Cuts`, `DTF/Spec`, `BaDetect/HashMap`, `ZesuExec.lean`
  (D-S38.5-TX-a–j).
- Checks: `tools/build.py` whole tree rc 0 (1100 jobs); `zesu-status` spec/pre/post of all 35
  functions equal to `exec-spike` and `b5236459` (TX cuts/callees changed); `make -C tools/zmap
  map test` rc 0; `tools/verify.sh` PASS; `zmap convert status`: TX converted (11 of 35).
  Ledger 920 (CvTX).

## S38.5 convert DTF (CvDTF, 2026-12-02, branch `cv-dtf`)
- Base `43c45ba8` (`cv-tx`). DTF converted: `Addr`/`Image` generated (rodata vtable, `DTF.jt0`,
  `0x8010fe00`), `Spec` (`bound`, `PreAt`, `PostAt`, `Contract img`), plan over `img` with callee
  contracts, `RoRange` and `image.Sub img` in `Sig img`, `Proof` (`dtf_contract_of`), `Final`
  (`Pre`, `Post`, `dtf_spec_of`, `dtf_spec`, non-vacuity; `NonVacuous.lean` merged). Outside
  the directory only import lines: `Compliance/DTF`, `ZesuExec.lean` (D-S38.5-DTF-a–k).
- Checks: `tools/build.py` whole tree rc 0 (1102 jobs); `zesu-status` spec/pre/post of all 35
  functions equal to `map/status.json` at `b5236459` and to `cv-tx`'s (DTF cuts/callees changed,
  line numbers only otherwise); DTF axiom guards unchanged (incl. `dtf_compliance`,
  `dtf_compliance_sail`) plus `dtf_contract_of`; `make -C tools/zmap map test` rc 0, 181 OK;
  `tools/verify.sh` PASS; `zmap convert status`: DTF converted (12 of 35). Ledger 921 (CvDTF).

## S38.5 convert F3 (CvF3, 2026-12-02, branch `cv-f3` from `cv-f2` fca9b143)
- F3 converted per `OPEN/convert/RECIPE.md`; `Proof` split into `Entry`/`Loop`/`Proof`; F2's
  generic lemmas copied; callers `F6/Lemmas` (`F3.Final`), `F6/Spec` (`Fn/Common`)
  (D-S38.5-F3a–f).
- Checks: `tools/build.py` whole tree rc 0; `zesu-status` equal to `map/status.json` (all 35
  functions, every field); `make -C tools/zmap map test` rc 0, 181 tests OK; `tools/verify.sh`
  rc 0 (forbidden, layering, image, map freshness, `zmap check` PASS); `zmap convert status`: F3
  converted, F6 ready. Ledger 918 (CvF3).

## S38.5 convert F6 (CvF6, 2026-12-02, branch `cv-f6` from `cv-f3` 7b910a6f)
- F6 converted per `OPEN/convert/RECIPE.md` ("Functions with callees"); `Lemmas`/`Vc` split into
  files of at most 40 theorems; F2/F3 generic lemmas copied into `F6/Shared`; callers `F6/Sail`,
  `F6/Axioms` import `F6.Final` (D-S38.5-F6a–h).
- Checks: `tools/build.py` whole tree rc 0; `zesu-status` spec/pre/post hashes equal to
  7b910a6f (all 35 functions; F6 `cuts`/`callees` and item locations changed); `make -C tools/zmap
  map test` rc 0, 181 tests OK; `tools/verify.sh` rc 0 (forbidden, layering, image, map freshness,
  `zmap check` PASS); `zmap convert status`: F6 converted (8 of 35). Ledger 919 (CvF6).

## S38.5 SA (CvSA, 2026-12-02, branch `cv-sa`)
- SA (`scratch_arena.alloc`) converted into `Fn/Scratch/SA` on `fefe0307`; outside the directory
  only import lines and SA's own lines: `Scratch/Snap` (`AllocSpec` → `SA.Spec`),
  `Scratch/AllocNonVacuous` (`AllocProof` → `SA.Final`), `Scratch/Axioms` (`AllocProof` →
  `SA.Axioms`; the `sa_spec`/`sa_sail` guards moved there), `Image/All.lean` (generated).
- Checks: `tools/build.py` whole tree rc 0 (1086 jobs); `zesu-status` spec/pre/post of all 35
  functions equal to `fefe0307` (SA cuts/callees changed); `make -C tools/zmap map test` rc 0,
  181 tests OK; `tools/verify.sh` rc 0 (forbidden, layering, image, map freshness, `zmap check`
  PASS); `zmap convert status`: SA converted (8 of 35). Ledger 919 (CvSA).

## S38.5 FS (CvFS, 2026-12-02, branch `cv-fs`)
- FS (`scratch_arena.free`) converted into `Fn/Scratch/FS` (own item, D-S38.5-FS-a–d); shared
  files: FS's lines removed from `Scratch/Runs.lean`, `FreeProof.lean` deleted, import lines only
  in `RemapProof.lean`, `NonVacuous.lean`, `Scratch/Axioms.lean`, `ZesuExec.lean`.
- Checks: `tools/build.py` whole tree rc 0 (1080 jobs); `zesu-status` spec/pre/post of all 35
  functions equal to 8cbbc61a (cuts/callees changed: FS); `make -C tools/zmap map test` rc 0, 181
  tests OK; `tools/verify.sh` (forbidden, layering, image, map freshness, `zmap check` PASS); `zmap
  convert status`: 6 of 35 converted, FS among them. Ledger 917 (CvFS).

## S38.5 RS (CvRS, 2026-12-02, branch `cv-rs`)
- RS converted into `Fn/Scratch/RS`; outside it only: deletions in `Fn/Scratch/Runs.lean`, import
  lines of `Fn/Scratch/NonVacuous.lean`, `Fn/Scratch/Axioms.lean`, `ZesuExec.lean`;
  `RemapProof.lean` removed (no other importer).
- Checks: `tools/build.py` whole tree rc 0; `zesu-status` spec/pre/post of all 35 functions equal
  to 8cbbc61a (cuts/callees changed: RS); `make -C tools/zmap map test` rc 0, 181 tests OK;
  `tools/verify.sh` rc 0 (forbidden, layering, image, map freshness, `zmap check` PASS); `zmap
  convert status`: RS converted. Ledger 917 (CvRS).

## S38.5 convert `zkvm_sha256` (CvSha256, 2026-12-02, branch `cv-sha256`)
- `Fn/Sha256` converted by `OPEN/convert/RECIPE.md`; `Image/All.lean` regenerated
  (`zkvm_sha256` `image_sub`); theorem `pad` renamed `pad_blocks`; `Pre` reuses
  `msgOf._proof_1` (DECISIONS Sha256-a, -b, -c).
- Checks: `tools/build.py` whole tree rc 0; `zesu-status` spec/pre/post hashes of all 35
  functions equal to 8cbbc61a; `make -C tools/zmap map test` rc 0, 181 tests OK;
  `tools/verify.sh` rc 0 (forbidden, layering, image, map freshness, `zmap check` PASS);
  `zmap convert status`: `zkvm_sha256` converted (6 of 35). Ledger 917 (CvSha256).

## S38.5 convert `sparseRoot` and `progressiveRootAt` (CvSszRoot, 2026-12-02, branch `cv-sszroot`)
- `Fn/SszRoot` converted by `OPEN/convert/RECIPE.md` on `cv-sha256` (`15dd7242`);
  `Image/All.lean` regenerated (`Sparse.image_sub`, `Prog.image_sub`); `zkvm_sha256` used only
  through `Sha256/Spec.lean` and `Sha256.Contract img` (DECISIONS SszRoot-a … -e).
- Checks: `tools/build.py` whole tree rc 0; `zesu-status` facts of all 35 functions equal to
  15dd7242; `make -C tools/zmap map test` rc 0, 181 tests OK (regenerated map outputs not
  committed); `tools/verify.sh` rc 0 (forbidden, layering, image, map freshness, `zmap check`
  PASS); `zmap convert status`: both converted (8 of 35). Ledger 918 (CvSszRoot).

## S38.5 MergeInPlace (CvMIP, 2026-12-02, branch `cv-mip`)
- R7964, R10916, R11564 converted (family library over `img`, per-copy Spec/Proof/Final, `Words.lean`); spec/pre/post hashes and axiom lists unchanged. R9098 not converted (WIP patch, D-S38.5-MIP-d); `zmap check` fails on C9098 files until it is. Ledger 917 (open).

## S38.5 Ae (CvAe, 2026-12-02, branch `cv-ae`)
- `main.buildAccessedEntries__struct_5732.lt` converted (`map/convert.json` `converted: true`,
  `zmap gen`); D-S38.5-Ae a–g; details in `GO.md` § S38.5 Ae.
- Checks: `tools/build.py` whole tree rc 0; `zesu-status` spec/pre/post hashes of all 35
  functions equal to 8cbbc61a (Ae cuts/callees changed); `make -C tools/zmap map test` rc 0, 181
  tests OK; `tools/verify.sh` rc 0 (forbidden, layering, image, map freshness, `zmap check` PASS);
  `zmap convert status`: Ae converted, R9098 now ready. Ledger 917 (CvAe).

## S38.5 MergeInPlace R9098 (CvMIP2, 2026-12-02, branch `cv-mip`)
- R9098 converted (plan over `img`, D-S38.5-MIP-e…i); `cv-ae` (dd18f7f5) merged into `cv-mip`.
- Checks: `tools/build.py` whole tree rc 0 (1094 jobs); `zesu-status` spec/pre/post hashes of all
  35 functions equal to 8cbbc61a (cuts/callees changed: Ae and the four MergeInPlace copies);
  `make -C tools/zmap map test` rc 0, 181 tests OK; `tools/verify.sh` rc 0 (forbidden, layering,
  image, map freshness, `zmap check` PASS); `zmap convert status`: 10 of 35 converted, R7964,
  R9098, R10916, R11564 converted. Ledger 918 (CvMIP2).

## S38.5 L5392 converted (CvL5392, 2026-12-02, branch `cv-l5392`)
- `map/convert.json` item `BaLessThan` (`ns L5392`, symbol
  `transition.BaTracker.computeHash__anon_5051__struct_5392.lessThan`, no rodata), `converted:
  true`; `zmap gen`: `Fn/BaLessThan/Addr.lean`, `Image.lean`, `Image/All.lean` (`image_sub`).
  `Spec.lean` imports `Addr`, `Fn/Base`, `MergeInPlace/Spec`; `PreAt img`, `Contract img`.
  `Lib.lean` restates the `mergeInPlace` lemmas the proof used (D-S38.5-L5392-a); runs, plan,
  lemmas over `image`; `Leaves.lean` split into `Leaves`/`LeavesB`/`LeavesC` (D-S38.5-L5392-c);
  `Proof.lean`: `l5392_spec_image`, `l5392_spec_of`, `post_snapshot`; `Final.lean`: `Pre` (Fin
  literals pinned to `frame._proof_1`, D-S38.5-L5392-b), `pre_iff`, `l5392_spec`, `l5392_sail`,
  witness, `pre_nonvacuous`. `C10553/Vc.lean`, `ZesuExec.lean` import `BaLessThan.Final`
  (D-S38.5-L5392-d); `Axioms.lean` guards `l5392_spec_of`.
- Checks: `tools/build.py` whole tree rc 0; `zesu-status` spec/pre/post of all 35 unchanged
  (L5392 `d93f6838907dc3de`/`9f40f1a26bf1a5f5`/`09853ff3f7f60da5`; cuts/callees changed);
  axiom guards unchanged plus `l5392_spec_of` (all three); `make -C tools/zmap map test` rc 0
  (181 OK); `tools/verify.sh` rc 0 (all PASS); `zmap convert status`: L5392 converted. Ledger 917.

## S38.5 Swap9080 converted (CvSwap9080, 2026-12-02, branch `cv-swap9080`)
- `map/convert.json` item `MemSwap` (`ns Swap9080`, symbol `mem.swap__anon_9080`, no rodata),
  `converted: true`; `zmap gen`: `Fn/MemSwap/C9080/Addr.lean`, `Image.lean`, `Image/All.lean`
  (`image_sub`). `Spec.lean` imports `Addr`, `Fn/Base`; `PreAt img`, `Contract img`. `Lib.lean`
  restates the `mergeInPlace` lemmas the proof used (D-S38.5-Swap9080-a); runs, plan over `image`,
  lemmas generic in `img` (D-S38.5-Swap9080-c); `Proof.lean`: `swap9080_spec_image`,
  `swap9080_spec_of`, `post_snapshot`; `Final.lean`: `Pre` (Fin literals pinned to
  `frame._proof_1`, as D-S38.5-L5392-b), `pre_iff`, `swap9080_spec`, `swap9080_sail`, witness,
  `pre_nonvacuous`. `SortBlock/C9057/Callees.lean` imports `MemSwap.C9080.Final`
  (D-S38.5-Swap9080-b); `Axioms.lean` guards `swap9080_spec_of`.
- Checks: `tools/build.py` whole tree rc 0; `zesu-status` spec/pre/post of all 35 unchanged
  (Swap9080 `802d86ca00d645aa`/`d916bdd933792ebb`/`ff3913f2c17d69b1`; its cuts/callees changed);
  axiom guards unchanged plus `swap9080_spec_of` (all three); `make -C tools/zmap map test` rc 0
  (181 OK); `tools/verify.sh` rc 0 (all PASS); `zmap convert status`: Swap9080 converted.
  Ledger 917 (CvSwap9080).
## S38.5 Memmove (CvMemmove, 2026-12-02, branch `cv-memmove`)
- `Fn/Memmove` converted (`map/convert.json`); `zmap gen` wrote `Addr`, `Image`, `Image/All`.
- Checks: `tools/build.py` whole tree rc 0; `zesu-status` output equal to `map/status.json`;
  `make -C tools/zmap map test` rc 0, 181 tests OK; `tools/verify.sh` rc 0 (forbidden,
  layering, image check, map freshness, `zmap check` PASS); `zmap convert status`: memmove
  converted (6 of 35).

## S38.5 Memset converted (CvMemset, 2026-12-02, branch `cv-memset`)
- `map/convert.json` item `Memset` (`ns memset`, symbol `memset`, no rodata), `converted: true`;
  `zmap gen`: `Fn/Memset/Addr.lean`, `Image.lean` (two segments), `Image/All.lean`
  (`Memset.image_sub`). `Spec.lean` imports `Addr`, `Fn/Base`; `Contract img` (D-S38.5-Memset-a).
  `Table.lean`, `Proof.lean` over `image`: `memset_spec_image`, `memset_spec_of`; `Final.lean`:
  `memset_spec := memset_spec_of zesuImage image_sub`, `nvMachine`, `pre_nonvacuous`. Callers
  `BaDetect/Plan`, `C10553/Ip1Lib`, `C9057/Callees`, `ZesuExec.lean` import `Memset.Final`.
## S38.5 MergeInPlace (CvMIP, 2026-12-02, branch `cv-mip`)
- R7964, R10916, R11564 converted (family library over `img`, per-copy Spec/Proof/Final, `Words.lean`); spec/pre/post hashes and axiom lists unchanged. R9098 not converted (WIP patch, D-S38.5-MIP-d); `zmap check` fails on C9098 files until it is. Ledger 917 (open).

## S38.5 Ae (CvAe, 2026-12-02, branch `cv-ae`)
- `main.buildAccessedEntries__struct_5732.lt` converted (`map/convert.json` `converted: true`,
  `zmap gen`); D-S38.5-Ae a–g; details in `GO.md` § S38.5 Ae.
- Checks: `tools/build.py` whole tree rc 0; `zesu-status` spec/pre/post hashes of all 35
  functions unchanged (memset `3441b0952bab8e7b`/`f88371003e3ed891`/`c1002285e1c75410`); axiom
  guards unchanged plus `memset_spec_of`; `make -C tools/zmap map test` rc 0 (181 OK);
  `tools/verify.sh` rc 0 (all PASS); `zmap convert status`: memset converted. Ledger 917.

## S38.5 BAD converted (CvBAD, 2026-12-02, branch `cv-bad`)
- `map/convert.json` item `BAD`: `BAD` (rodata `0x8010fdb0:8`, `0x80115680:32`) and the four
  assumed hash-map callees `HmPutKA`, `HmGopCS`, `HmGopU`, `HmIdxA` (no code; D-S38.5-BAD-a);
  `zmap gen`: `Fn/BaDetect/{,Hm*/}Addr.lean`, `Image.lean`, `Image/All.lean`. Contracts, `Sig
  img` (callee contracts incl. `Memset.Contract img`, `img.RoRange`), `Pre`, plan
  (`zesu_plan BAD (img) over image`), runs over `BAD.image`, lemmas and the 12 proved items over
  any image; no end theorem, so no `Final.lean` (D-S38.5-BAD-b). `Frame.lean`: `ovL`, `FrameU64`
  copied from `MergeInPlace`. Open items stay open.
- Checks: `tools/build.py` whole tree rc 0 (346 rebuilt); `zesu-status`: spec/pre/post hashes of
  all 35 functions unchanged, BAD's cuts/callees hashes changed (plan over image), BAD item states
  unchanged (8 cut lemmas, 4 leaves); `make -C tools/zmap map test` rc 0 (181 OK);
  `tools/verify.sh` rc 0 (all PASS); `zmap convert status`: BAD converted. Ledger 918.
## S38.5 RD (CvRD, 2026-12-02, branch `cv-rd`)
- `Fn/Interp` (`interpreter.runDispatch__anon_13271`) converted (`map/convert.json`); `zmap gen`
  wrote `Addr`, `Image` (8 code parts, 64 `RD.jt0` segments), `Image/All` (`Interp.image_sub`).
- Checks: `tools/build.py` whole tree rc 0; `zesu-status`: RD's items and states unchanged,
  `cuts`/`callees` hashes changed (D-S38.5-RD-b), the other 34 functions identical;
  `make -C tools/zmap map test`, `tools/verify.sh`: see the branch's final report.
## S38.5 zkvm_abort (CvAbort, 2026-12-02, branch `cv-abort`)
- `Fn/Abort` converted (`map/convert.json`); `zmap gen` wrote `Addr`, `Image`, `Image/All`.
- Checks: `tools/build.py` whole tree rc 0; `zesu-status` output equal to `map/status.json`;
  `make -C tools/zmap map test` rc 0, 181 tests OK; `tools/verify.sh` (forbidden, layering, image
  check, map freshness, `zmap check` PASS); `zmap convert status`: zkvm_abort converted (6 of 35).
## S38.5 `_start` (CvStart, 2026-12-02, branch `cv-start`)
- `Fn/Entry` converted (`map/convert.json`, D-S38.5-Start-a–d); `zmap gen` wrote `Addr`, `Image`
  (and those of `ZiskMain`, `RootMain`, `GuestCallee`), `Image/All`.
- Checks: `tools/build.py` whole tree rc 0; `zesu-status` output equal to `map/status.json`;
  `make -C tools/zmap map test` rc 0, 181 tests OK; `tools/verify.sh` rc 0 (forbidden,
  layering, image check, map freshness, `zmap check` PASS); `zmap convert status`: `_start`
  converted (6 of 35).
## S38.5 integration (CvIntegrate, 2026-12-02, branch `cv-all`)
- Fourteen `cv-*` heads merged on `8cbbc61a` (D-S38.5-Int-a–h); `Entry/Final` imports
  `Alloc/Final`.
- Checks: `tools/build.py` whole tree rc 0 (708 of 1212 rebuilt, 55 min wall with memory waits);
  `zesu-status`: spec/pre/post hashes, theorem flags, hypotheses and open lists of all 35
  functions equal to `8cbbc61a`'s `map/status.json`; `make -C tools/zmap map test` rc 0 (181 OK);
  `tools/verify.sh` rc 0 (forbidden, layering, image check, map freshness, `zmap check` PASS);
  `zmap convert status`: 33 of 35 converted, ready B10553, B9057.

## S34 step 2 resumed: `BAD` in the converted layout (S34BadResume, 2026-12-02, branch `s34-bad-resume`)
- Base `exec-spike` 58e6e555 (BAD converted). Ledger 923 (`--agent S34BadResume --tier 2`,
  stopped `open`).
- New helper module `Fn/BaDetect/Leaf.lean` (frame reads as `rd`, a leaf without stores keeps
  memory, `frame_keep`/`leaf_regs` macros, region lemmas `ctx_ok`/`head_ok`/`sto_head`,
  `cutHead`/`cutHeadSV` with `entry_match_sv` for `setVars` environments, `Ri_succ`, `sext8_rd`).
- Proofs (modules `Loop`, `Ctx`, `Acct`, `Sto`, `Slot`; ≤ 40 theorems each): cut lemmas
  `25b8`, `28e4`, `259c`, `26e8`, `2730`; leaves `26dc_0..4`, `2780_0..1`, `27dc_0..1`,
  `287c_1`, `28f4_0`, `25b8_0..2`, `28e4_0..1`, `259c_0..2`, `26e8_0..1`, `2730_0` (28 items).
- Cut points closed (cut lemma and every leaf): `+0x26dc`, `+0x2780`, `+0x27dc`, `+0x287c`,
  `+0x28f4`, `+0x25b8`, `+0x28e4`, `+0x259c`, `+0x26e8` (9); with S34Irreducible's 3: **12**.
- Open in the region: `2730_1/2` (drafted, not checked: budget arithmetic and the loop counter),
  the call leaves (`262c_2/3`, `275c_1`, `278c_*`, `2858_0`, `28a4_0`), the store leaves
  (`27e4_0`, `28b4_*`), the cut lemmas of `25f8`, `262c`, `275c`, `278c`, `27e4`, `2858`,
  `2884`, `28a4`, `28b4`; the entry leaf exits to `+0x110`, outside the plan.
- Checks: `python3 tools/build.py` whole tree rc 0 (new modules only); `make -C tools/zmap map
  test` under the systemd scope rc 0 (181 OK; regenerated outputs restored); `tools/verify.sh`
  rc 0 (forbidden, layering, image check, map freshness, `zmap check` PASS).
## S38.5 MergeInPlace R9098 (CvMIP2, 2026-12-02, branch `cv-mip`)
- R9098 converted (plan over `img`, D-S38.5-MIP-e…i); `cv-ae` (dd18f7f5) merged into `cv-mip`.
- Checks: `tools/build.py` whole tree rc 0 (1094 jobs); `zesu-status` spec/pre/post hashes of all
  35 functions equal to 8cbbc61a (cuts/callees changed: Ae and the four MergeInPlace copies);
  `make -C tools/zmap map test` rc 0, 181 tests OK; `tools/verify.sh` rc 0 (forbidden, layering,
  image, map freshness, `zmap check` PASS); `zmap convert status`: 10 of 35 converted, R7964,
  R9098, R10916, R11564 converted. Ledger 918 (CvMIP2).

## S38.5 L5392 converted (CvL5392, 2026-12-02, branch `cv-l5392`)
- `map/convert.json` item `BaLessThan` (`ns L5392`, symbol
  `transition.BaTracker.computeHash__anon_5051__struct_5392.lessThan`, no rodata), `converted:
  true`; `zmap gen`: `Fn/BaLessThan/Addr.lean`, `Image.lean`, `Image/All.lean` (`image_sub`).
  `Spec.lean` imports `Addr`, `Fn/Base`, `MergeInPlace/Spec`; `PreAt img`, `Contract img`.
  `Lib.lean` restates the `mergeInPlace` lemmas the proof used (D-S38.5-L5392-a); runs, plan,
  lemmas over `image`; `Leaves.lean` split into `Leaves`/`LeavesB`/`LeavesC` (D-S38.5-L5392-c);
  `Proof.lean`: `l5392_spec_image`, `l5392_spec_of`, `post_snapshot`; `Final.lean`: `Pre` (Fin
  literals pinned to `frame._proof_1`, D-S38.5-L5392-b), `pre_iff`, `l5392_spec`, `l5392_sail`,
  witness, `pre_nonvacuous`. `C10553/Vc.lean`, `ZesuExec.lean` import `BaLessThan.Final`
  (D-S38.5-L5392-d); `Axioms.lean` guards `l5392_spec_of`.
- Checks: `tools/build.py` whole tree rc 0; `zesu-status` spec/pre/post of all 35 unchanged
  (L5392 `d93f6838907dc3de`/`9f40f1a26bf1a5f5`/`09853ff3f7f60da5`; cuts/callees changed);
  axiom guards unchanged plus `l5392_spec_of` (all three); `make -C tools/zmap map test` rc 0
  (181 OK); `tools/verify.sh` rc 0 (all PASS); `zmap convert status`: L5392 converted. Ledger 917.
## S38.5 Memmove (CvMemmove, 2026-12-02, branch `cv-memmove`)
- `Fn/Memmove` converted (`map/convert.json`); `zmap gen` wrote `Addr`, `Image`, `Image/All`.
- Checks: `tools/build.py` whole tree rc 0; `zesu-status` output equal to `map/status.json`;
  `make -C tools/zmap map test` rc 0, 181 tests OK; `tools/verify.sh` rc 0 (forbidden,
  layering, image check, map freshness, `zmap check` PASS); `zmap convert status`: memmove
  converted (6 of 35).

## S38.5 Memset converted (CvMemset, 2026-12-02, branch `cv-memset`)
- `map/convert.json` item `Memset` (`ns memset`, symbol `memset`, no rodata), `converted: true`;
  `zmap gen`: `Fn/Memset/Addr.lean`, `Image.lean` (two segments), `Image/All.lean`
  (`Memset.image_sub`). `Spec.lean` imports `Addr`, `Fn/Base`; `Contract img` (D-S38.5-Memset-a).
  `Table.lean`, `Proof.lean` over `image`: `memset_spec_image`, `memset_spec_of`; `Final.lean`:
  `memset_spec := memset_spec_of zesuImage image_sub`, `nvMachine`, `pre_nonvacuous`. Callers
  `BaDetect/Plan`, `C10553/Ip1Lib`, `C9057/Callees`, `ZesuExec.lean` import `Memset.Final`.
- Checks: `tools/build.py` whole tree rc 0; `zesu-status` spec/pre/post hashes of all 35
  functions unchanged (memset `3441b0952bab8e7b`/`f88371003e3ed891`/`c1002285e1c75410`); axiom
  guards unchanged plus `memset_spec_of`; `make -C tools/zmap map test` rc 0 (181 OK);
  `tools/verify.sh` rc 0 (all PASS); `zmap convert status`: memset converted. Ledger 917.

## S38.5 Swap9080 converted (CvSwap9080, 2026-12-02, branch `cv-swap9080`)
- `map/convert.json` item `MemSwap` (`ns Swap9080`, symbol `mem.swap__anon_9080`, no rodata),
  `converted: true`; `zmap gen`: `Fn/MemSwap/C9080/Addr.lean`, `Image.lean`, `Image/All.lean`
  (`image_sub`). `Spec.lean` imports `Addr`, `Fn/Base`; `PreAt img`, `Contract img`. `Lib.lean`
  restates the `mergeInPlace` lemmas the proof used (D-S38.5-Swap9080-a); runs, plan over `image`,
  lemmas generic in `img` (D-S38.5-Swap9080-c); `Proof.lean`: `swap9080_spec_image`,
  `swap9080_spec_of`, `post_snapshot`; `Final.lean`: `Pre` (Fin literals pinned to
  `frame._proof_1`, as D-S38.5-L5392-b), `pre_iff`, `swap9080_spec`, `swap9080_sail`, witness,
  `pre_nonvacuous`. `SortBlock/C9057/Callees.lean` imports `MemSwap.C9080.Final`
  (D-S38.5-Swap9080-b); `Axioms.lean` guards `swap9080_spec_of`.
- Checks: `tools/build.py` whole tree rc 0; `zesu-status` spec/pre/post of all 35 unchanged
  (Swap9080 `802d86ca00d645aa`/`d916bdd933792ebb`/`ff3913f2c17d69b1`; its cuts/callees changed);
  axiom guards unchanged plus `swap9080_spec_of` (all three); `make -C tools/zmap map test` rc 0
  (181 OK); `tools/verify.sh` rc 0 (all PASS); `zmap convert status`: Swap9080 converted.
  Ledger 917 (CvSwap9080).

## S38.5 SortBlock integration base (CvSortBlock, 2026-12-02, branch `cv-sortblock`)
- From `cv-mip` (aabac5fd, with `cv-ae`), merged `cv-l5392`, `cv-memmove`, `cv-memset`,
  `cv-swap9080`: `map/convert.json` the union, `Image/All.lean` by `zmap gen`, `DECISIONS`/`LOG`/
  `GO` and `ZesuExec.lean` imports the union; `C9057/Callees.lean` imports both callees' `Final`;
  regenerated `map/` outputs (`build.json`, `metrics.json`, `map.json`, `COSTMODEL.md`) kept from
  `cv-mip`; `map/autoleaves/R9098.json` (the `∀ img` query result `cv-mip` left uncommitted) so
  that `zmap gen` keeps `C9098/Auto1.lean`.
- Checks: `tools/build.py` whole tree rc 0 (1112 jobs); `zesu-status` B10553 spec/pre/post
  `072f3db2f8549b44`/`78de45794af7f810`/`8d11026a115e832f` (= `map/status.json`); `zmap check`
  pass. Cones: `SortBlock/Spec.lean` 365 modules, `C10553/NetLeaves4.lean` 7. Ledger 919.

## S38.5 SortBlock converted (CvSortBlock, CvSortBlock2, 2026-12-02, branch `cv-sortblock`)
- `map/convert.json` item `SortBlock` (B10553, B9057, jump tables `B10553.jt0`, `B9057.jt0`),
  `converted: true`; `zmap gen`: both copies' `Addr.lean`, `Image.lean`, `Image/All.lean`.
  Family: `Spec.lean` (`PreAt c img`), `Ctx.lean` (`imageC`, `Ctx`), `RotCuts.lean`, `Slots.lean`
  (D-S38.5-SortBlock-f, -g), `Cuts`/`NetCuts` with `PreI`, `Final.lean` (`Pre`, `imageC_sub`,
  `ctx_holds`). Copies: `Spec.lean` (`Contract`), plans and runs over `imageC`
  (D-S38.5-SortBlock-a, -b), `abbrev Pre := PreI` (-c); `C10553/Proof.lean`
  `b10553_spec_image`, `b10553_spec_of`; `C10553/Final.lean`, `C9057/Final.lean` (were
  `NonVac.lean`). Memmove and Ae forward modules removed (-e).
- Fixes after the WIP commit `90477183` (CvSortBlock2): 87 files' `ZesuExec.Fn.Rotate.*` names
  repointed (-f); `pre_hfit` restated as a `@[zesu_fact]` (-g); `Ctx` at three `memmoveC` call
  sites and six doubled wraps removed (-h); `Ip3States` uses `PreI`; `C9057/Runs.lean` imports
  `MemSwap/C9080/Addr` (-i).
- Checks: `tools/build.py ZesuExec/Fn/SortBlock` rc 0 (633 jobs; `B10553: 1467 items, 183 auto,
  1284 manual, 0 open`); whole tree rc 0 (1120 jobs); `zesu-status` against the base: spec/pre/post
  of all 35 functions unchanged (B10553 `072f3db2f8549b44`/`78de45794af7f810`/
  `8d11026a115e832f`), only B10553's and B9057's `cuts`/`callees` hashes changed; axiom guards
  unchanged, new guard `b10553_spec_of` `[propext, Classical.choice, Quot.sound]` (checked by
  `#print axioms` under `#guard_msgs`); `make -C tools/zmap map test` rc 0 (181 OK);
  `tools/verify.sh` rc 0 (all PASS); `zmap convert status`: B10553, B9057 converted (16 of 35).
  Cones: `SortBlock/Spec.lean` 365 → 368, `C10553/NetLeaves4.lean` 7 → 8. Ledger 919
  (CvSortBlock), 920 (CvSortBlock2), closed.

## S38.6 old globals removed (S38Globals, 2026-12-02, branch `s38-globals`)
- **Announcement (S38.8): engine merge, `Image/*`.** `Machine.lean` imports the generated
  `ZesuExec/Addrs.lean` instead of `Image/Names.lean`, and `Vc/Addr.lean` changes: the whole
  tree rebuilds once. Merge alone; no other engine merge in flight with it.
- Deleted: `ZesuExec/Image/Names.lean`, `ZesuExec/Image/Gen.lean`, `map/image_sensitive.json`;
  in `Vc/Addr.lean` the names-table fallback (`zesu_names_fallback`, `evalTable`, the fallback
  tables); `zmap names gen` (`names.gen_names`, `write_gen`). Added `zesu_data [...]`.
- `zmap gen` now writes: `Image/All.lean` with `zesuImage` and its segments verbatim from
  `tools/gen_image.py` (D-S38.6-a; without the ELF the segments are read back from `All.lean`);
  `<dir>/Addrs.lean` for the modules outside converted functions (`ZesuExec/`, `Test/`,
  `Fn/GuestMain/`, `Fn/Scratch/`; D-S38.6-b); `Test/AddrGen.lean` over every function's
  `Addr.lean` (D-S38.6-d); function `Image.lean` headers name `All.lean`.
  `tools/gen_image.sh` takes the output path; `tools/check_image.sh` reads `All.lean`;
  `tools/imagecheck.py` is `gen.image_failures` (D-S38.6-c); `zmap check`'s import rule keeps
  `Fn/Common` only (D-S38.6-e); `zmap relocate`, `metrics.names_failures`, `tools/sortnet`
  follow. Imports edited in 19 hand-written modules (`Machine`, `Vc/Legacy`, `Sail/Rel`,
  `Sail/Forms/Common`, `Service/Basic`, `Fn/Common`, `Fn/GuestMain/Spec`, three `Fn/Scratch`
  files, eight `Test/*`, `ZesuExec.lean`); `Fn/Base`'s doc names `Image/All.lean`.
- Checks: `tools/build.py` whole tree rc 0 (1023 of 1228 modules rebuilt, 1231 jobs, 17.9 min
  wall); `lake exe zesu-status` byte-identical to `map/status.json` at base `3b03cf0f` (35 of
  35: spec, pre, post, cuts, callees); every `#guard_msgs` axiom list builds unchanged;
  `make -C tools/zmap map test` (in `zesuworkloads.slice`, 48G) rc 0 (`zmap gen --check` pass,
  181 tests OK);
  `tools/verify.sh` rc 0 (2, 3, 9, map freshness, zmap check: PASS); `tools/imagecheck.py` PASS;
  `zmap names check` 0; `zmap convert status` 35 of 35.
- Cones (`build.py --cone`, before → after): `Image/All.lean` 99 → 108 (it now holds `Gen`'s
  content; `Gen.lean` was 109), `Fn/F1/Image.lean` 105 → 114, `Fn/F1/Addr.lean` 83 → 86;
  `Image/Names.lean` (986) is gone; `ZesuExec/Addrs.lean` 983 changes only when `Machine`'s
  four names change. Ledger 924, closed.

## Gate S38 (S38Gate, 2026-12-02, branch `s38-gate`, measured at `75cd50b0`)
- Clean build from empty `.lake/build` in the profile worktree, `build.py --profile --mem 90`
  (`N=6`, `ci-full8` beside it): 21.5 min wall, critical path 5.6 min, highest module peak
  15.1 GiB (`SortBlock/C9057/Ip1Run/R8`), slowest module 118 s (`Ip1Run/R21`); 1,231 jobs rc 0.
- Scenarios (rebuilt outside / in all, wall): 1 `Image/All` comment 102/103, 99 s; 2 one function
  added 103/105 + `Test.Decode` failed, 102 s; 5 TX leaf 10/20, 95 s; 6b LeafCheck string 47/48,
  100 s; 7 Rotate lemma 471/508, 997 s; 8 new directory 1/2, 3.5 s. `make map`: 0 Lean files.
- Ready to pushed: median 239 min per branch (35), 123 min per merge (12).
- Targets met: critical path, slowest module, `make map`. Missed: clean build, peak, add one
  function, TX leaf, family lemma, ready to pushed (`BUILDPROFILE.md` § After S38).
- Hashes: 31 `spec` hashes differ from `d17d0b56`, all at the S38.1 merge `78d8b3ee`; 0 of 35
  differ from `78d8b3ee` to `75cd50b0` (D-S38-gate-g). Axiom guards: 162 of 162 identical text.
- Cost: S38 $429.36 (S38.5 $253.88); revision-4 total $3,506.88, past rule 21's $3,500.
  Decisions D-S38-gate-a–i. Ledger 925 (S38Gate).

## S38 end (coordinator)
S38.8 GitHub workflow not added: memory target missed (15.1 GiB > 8 GiB). Rule 21: revision-4 spend $3,506.88 passed $3,500 at the gate; running items finished, report regenerated, pushed, run ends.

## Worktree hygiene (coordinator)
Removed 64 merged worktrees and stale scratch (/home 2.7 GiB -> 130 GiB free); WIP diffs saved in /home/cody/.cache/zesu-tmp/patches/. `tools/prune_worktrees.sh` now runs after every merge.
