# Paused work (revision 4b, S37.1, 2026-11-30)

Everything below is paused until a later revision of the programme plan resumes it. Branches
live in `/home/cody/binary-fv-experiment/.git`; worktrees under `/home/cody/.cache/zesu-tmp/zmap/`.
`exec-spike` is at `d9bc3b5b` (S30.3 landed, pushed). No subagent is running; every project
build was stopped.

## 1. Combined S34 merge (side worktree) — not landed

- **Branch / head:** `mrg-s34b` at `2d53c3d2`, worktree `wt-mrg`. Contains: S34 step 3
  (`s34c` `f8d81630`, interpreter probe), step 2 (`s34b` `f6384804`, irreducible probe),
  steps 1/4/5 (`s34a` `39291d60`, Zca + `zkvm_abort` + indirect sites + forecast corrections);
  D54 (dispatch-table rodata in 32-byte segments), D56 (F6 non-vacuity without image evaluation),
  D57 (`zesu_plan` per-cut heartbeat budget); `tools/imagecheck.py`, `map/image_sensitive.json`
  (rule 24); decode table 34261.
- **Done:** a full wave build of `b2fa1371` passed (634/634 modules), locked `lake build` 824
  jobs OK, `verify.sh` items 2, 3, 9 and `zmap check` PASS.
- **Remaining:**
  - `make map` regenerates `Image/Names.lean` with the data name `RD.jt0`, but
    `Fn/Interp/Spec.lean:104` uses `sym% interpreter.runDispatch__anon_13271.jt0`, so a tree
    after `make map` fails to build; the names generator and S34Interp's file disagree on
    data-symbol naming.
  - An `imagecheck` build of `C10553/Plan` was OOM-killed at 64 GiB (lake rebuilt stale
    imports in parallel after an earlier 48 GiB kill); a restoring wave build was stopped at
    wave 35 by the pause.
  - Then: `imagecheck`, `make -C tools/zmap map test`, `verify.sh`, merge into `exec-spike`, push.
- **Local `exec-spike` before the pause** (`d624d4e7`, s34c merged without the D54 split, does
  not build) is kept as branch `paused-w-s34c`; `mrg-s34b` supersedes it.
- **Resume:**
  ```
  cd /home/cody/.cache/zesu-tmp/zmap/wt-mrg/exec-spike && \
  WAVEBUILD_OUT=/home/cody/.cache/zesu-tmp/wavebuild/mrg4 python3 tools/wavebuild.py && \
  (cd tools && python3 -m zmap names gen) && python3 tools/imagecheck.py && \
  systemd-run --user --scope --slice=zesuworkloads.slice -p MemoryMax=48G -q -- make -C tools/zmap map test && \
  tools/verify.sh
  ```
  (first make `names gen` and `Fn/Interp/Spec.lean` agree on the `jt0` name.)

## 2. S33 — `sort.block.block__anon_9057` (stopped at its stop rule, S33-25)

- **Branch / head:** `s33` at `b9b413ba`, worktree `wt-s33`.
- **Done:** chained `leaf_check` (steps 1–3, measured); 75 in-place cut points with forms and cut
  lemmas; 66 fully closed; S33-18 form changes; step-4 spend ≈ $262 of $300.
- **Remaining:** 12 leaves (`49bc_1/2`, `52b4_2`, `55f8_3/4`, `5664_5/6`, `6bd4_1/2`, `70d8_0`,
  `7180_1/2`); run generators moved to `netStops`; `RunAliases`; `zesu_assemble B9057`;
  `b9057_spec`/`_sail` and guards. Final checks of `fe990895`/`410c01a3` not run.
- **Resume:**
  ```
  cd /home/cody/.cache/zesu-tmp/zmap/wt-s33/exec-spike && python3 tools/wavebuild.py && \
  /usr/bin/flock /home/cody/.cache/zesu-tmp/fullbuild.lock systemd-run --user --scope \
    --slice=zesuworkloads.slice -p MemoryMax=64G -q -- lake build && \
  systemd-run --user --scope --slice=zesuworkloads.slice -p MemoryMax=48G -q -- make -C tools/zmap map test && \
  tools/verify.sh
  ```
  then dispatch the leaves per GO § S33 finish with a new cap.

## 3. S36 — second report and per-function image measurement

- **Not started.** Needs items 1 and 2 landed. **Resume:** `cd /home/cody/binary-fv-experiment/.worktrees/exec-spike/exec-spike/tools && python3 -m zmap report` after both merges, then S36 step 2 on a new branch `subimage` (cap $150).

## 4. Branches kept (not merged by design)

- `upgrade` at `da846f21` (S32 port; never merged).
- `s34a`, `s34b`, `s34c`: contained in `mrg-s34b`.
