# Build profile (S37)

Measured 2026-11-30 on the profile tree (branch `profile`, 2d53c3d2, the combined S34 merge; never merged).
Raw data: `map/buildprofile/`. Measurements only; no recommendation. Times in seconds unless marked.

## Summary

**Full build: 89.6 min wall** (memory-bounded wave build, 84 `lake build` invocations, 634/634 ZesuExec modules + 193 dependency modules; CPU 16,510 s = 4.6 h; mean 3.1 of 64 hardware threads busy). Why:

- *Memory limit.* A plain parallel `lake build` from clean was killed by the 112 GiB slice cap after 283 s (482 of 824 jobs; 20 `lean` processes running, scope at 111 GiB). Lake has no job-count flag; it starts every ready module at once.
- *Critical path.* With unlimited processors the Lake graph still needs 2,120 s (35.3 min): `SortBlock.C10553.Leaves` alone is 1272.0 s of it (one theorem elaborated on one thread). Simulated (lakeprof, wave-build durations): 1 CPU 187 min, 2 CPU 96 min, 4 CPU 60 min, 8 CPU 44 min, 16 CPU 38 min, 32 CPU 35 min, 64 CPU 35 min.
- *Parallel work.* Summed module time is 3.1 h; above 8 processors the simulated time stays within 25% of the critical path.
- *Harness.* The wave build took 54 min more than the critical path: waves end at their slowest module (wave barrier) and each wave is a separate `lake` run under the lock; per-wave overhead and idle threads in § S37.7.3.

Ten most expensive modules by CPU (run alone) and by peak memory:

| module | CPU s | wall s | peak GiB | cause |
|---|---|---|---|---|
| Fn.SortBlock.C10553.Leaves | 1,571 | 1,486 | 4.2 | tactic execution 879 s, interpretation 508 s; tactic omega 683 s |
| Fn.SortBlock.C10553.NetLeaves7 | 986 | 42 | 3.7 | tactic execution 52 s, type checking 20 s |
| Fn.SortBlock.C10553.NetLeaves8 | 896 | 46 | 3.9 | tactic execution 60 s, type checking 24 s; tactic decide 7 s |
| Fn.SortBlock.C10553.NetLeaves6 | 772 | 35 | 3.3 | tactic execution 39 s, type checking 15 s |
| Fn.SortBlock.C9057.IpRuns | 736 | 738 | 16.4 | type checking 736 s, interpretation 3 s |
| Fn.SortBlock.C10553.Ip3Runs | 608 | 606 | 8.7 | type checking 603 s, interpretation 7 s |
| Fn.SortBlock.C10553.NetLeaves5 | 563 | 27 | 3.1 | interpretation 847 s, tactic execution 26 s |
| Fn.DTF.Vc | 330 | 325 | 2.8 | simp 152 s, tactic execution 109 s; tactic omega 40 s |
| Fn.Interp.Runs | 315 | 317 | 18.3 | type checking 315 s |
| Fn.SortBlock.C10553.Ip1Runs | 312 | 310 | 8.6 | type checking 308 s, interpretation 4 s |

| module | peak GiB | CPU s | cause |
|---|---|---|---|
| Fn.MergeInPlace.C9098.Leaves | 45.6 | 227 | type checking 230 s |
| Fn.Memset.Table | 41.4 | 178 | type checking 178 s |
| Fn.AeLessThan.Proof | 26.4 | 105 | type checking 104 s |
| Fn.MergeInPlace.C11564.Leaves | 24.5 | 289 | type checking 130 s, tactic execution 115 s; tactic decide 34 s |
| Fn.MergeInPlace.C10916.Leaves | 23.8 | 259 | type checking 131 s, tactic execution 85 s; tactic decide 32 s |
| Fn.BaLessThan.Proof | 21.5 | 87 | type checking 87 s |
| Fn.Interp.Runs | 18.3 | 315 | type checking 315 s |
| Fn.MergeInPlace.C7964.Leaves | 18.1 | 164 | type checking 85 s, tactic execution 47 s; tactic omega 9 s |
| Fn.Rotate.C10572.Proof | 17.1 | 61 | type checking 60 s |
| Fn.SortBlock.C9057.IpRuns | 16.4 | 736 | type checking 736 s, interpretation 3 s |

Five most expensive rebuild cones (module and every transitive importer):

| module | cone modules | cone CPU s | cone critical path s |
|---|---|---|---|
| Vc.Addr | 621 | 18,880 | 2,120 |
| Image.Names | 620 | 18,879 | 2,119 |
| Platform | 618 | 18,876 | 2,118 |
| Machine | 617 | 18,876 | 2,118 |
| Decode | 611 | 18,864 | 2,118 |

Rebuild scenarios (each from a fully built tree):

Only scenario 9 measured (nothing changed: 0.43 s, 824 jobs replayed, 0.8 GiB); scenarios 1-8 not measured (§ S37.6).

## S37.2 Trees

| tree | commit | use | state |
|---|---|---|---|
| `/home/cody/.cache/zesu-tmp/profile/wt` (branch `profile`) | 2d53c3d2 | every measurement | `.lake` empty at start; wave build 634/634 OK; `make map` breaks it (§ S37.7.1) |
| `/home/cody/.cache/zesu-tmp/zmap/wt-s33` (branch `s33`) | b9b413ba | `SortBlock/C9057` modules alone (S37.4.3) | fully built (`lake build --no-build`: 823 jobs up to date) |

## S37.3 Machine and tools

| fact | value |
|---|---|
| CPU | AMD Ryzen Threadripper PRO 7975WX, 32 cores, 64 hardware threads |
| RAM / swap | 251 GiB / 7 GiB |
| `user-1000.slice` MemoryMax | 243.2 GiB (261,109,075,968 B) |
| `zesuworkloads.slice` MemoryMax | **112.0 GiB** (120,259,084,288 B); it caps every scope in it, so the 200 GiB scope of S37.4 ran at 112 GiB |
| load average (1 min) at start | 5.95 (5 min 6.85, 15 min 6.40) |
| load average (1 min), 38 samples every 5 min during the measured runs | min 2.4, median 6.5, max 22.6 |

Processes of others above 1 core or 4 GiB in the 5-minute samples (none stopped):

| owner | process-samples | max RSS GiB | max cores |
|---|---|---|---|
| this project: coordinator builds in W | 19 | 42.8 | 0.99 |
| another project: clifv (Lean 4.34.1) | 2 | 7.2 | 0.99 |

Toolchain (run on Lean 4.29.0; newest release Lean 4.36.0 of 2026-11-16: its release notes and the installed 4.36.0 toolchain):

| feature | Lean 4.29.0 (measured) | Lean 4.36.0 |
|---|---|---|
| `lake build` job-count flag | none (`lake help`): Lake starts every ready job. `LEAN_NUM_THREADS=N` caps concurrent jobs: 8 modules × 3 s sleep took 3.8 s by default, 13.8 s with N=2, 27.3 s with N=1 (the variable is inherited by each `lean`) | none (`lake help`, reference manual) |
| `lake query` | present (`--json`; lakeprof uses it) | present |
| local artifact cache | `enableArtifactCache` works (artifacts under the toolchain's `lake/cache`); `lake cache get/put/clean` | 4.30 "Lake cache overhaul"; `enableArtifactCache`, `restoreAllArtifacts`, `LAKE_ARTIFACT_CACHE` |
| dependant rebuilt when a dependency's source changes but its `.olean` does not | no: Lake *replays* the dependant (toy test: comment at end of file; changed private proof in a `module`); measured on this tree in S37.6 | no; 4.36 also stops exporting proof-only equation lemmas and private extension data (#15558, #15559) |
| module system | `module`, `public import`, `meta import` accepted; `private import` is a parse error (plain `import` in a `module` is private); no ZesuExec file is a `module` | same; `private import` still a parse error; importing module-system files is faster and needs less memory (#15512) |
| `lake samply` | absent | present (#12545; `samply` installed separately) |

Tools: lakeprof `4b456daea316fae73974c468e52b9b1807f6007d` (uvx). `perf record -g` cannot run here (`perf_event_paranoid` = 2, no sudo: every call-graph mode fails with "Failure to open any events"); flat `perf record -e cpu-clock:u -p <pid>` was used. `trace.profiler` output (threshold 50 ms) names trace classes and syntax kinds only, not declarations, and with it on `MergeInPlace/C11564/Leaves` and `C10916/Leaves` hit `maxHeartbeats 200000` (they build without it). Per-declaration seconds therefore come from `DeclTime.lean` (in `/home/cody/.cache/zesu-tmp/profile/`, not committed: a Lean file): a frontend loop that elaborates a file command by command with `Elab.async false` and records wall time, RSS and peak RSS after each command.

## S37.4 Clean build

### S37.4.1 Clean parallel build, then the wave build

`lakeprof record lake build` in one scope (112 GiB, no swap), `.lake` empty: **killed for memory at 283 s**, 482 of 824 jobs built. Running at the last sample (111 GiB, 20 `lean`): `Fn/Interp/Runs`, `Fn/Memset/Table`, `Fn/MergeInPlace/C10916/Leaves`, `Fn/MergeInPlace/C11564/Leaves`, `Fn/MergeInPlace/C7964/Leaves`, `Fn/MergeInPlace/C9098/Runs`, `Fn/SortBlock/C10553/Ip1Runs`, `Fn/SortBlock/C10553/Ip3Runs`, `Fn/SortBlock/C10553/Ip4Runs`, `Fn/SortBlock/C10553/NetRuns5`, `Fn/SortBlock/C10553/NetRuns6`, `Fn/SortBlock/C10553/NetRuns7`, `Fn/SortBlock/C10553/NetRuns8`, `Fn/SortBlock/C10553/QwRuns`, `Fn/SortBlock/C9057/NetRuns7`, `Fn/SortBlock/C9057/NetRuns8`, `Fn/SortBlock/C9057/PwRuns`, `Fn/SortBlock/C9057/QwRuns`, `Fn/SszRoot/SparseDefs`, `Sail/Forms/Compressed`.

Then the wave build (a copy of `tools/wavebuild.py`: budget 100 GiB of estimated peaks under the 112 GiB cap, one lock for the whole run): 84 waves, 5,375 s, 0 failures, highest scope peak 62.7 GiB. Waves of ≥ 200 s (every wave in `waves.json`):

| wave | wall s | modules | scope peak GiB | busy threads (CPU alone ÷ wall) | slowest module |
|---|---|---|---|---|---|
| 23 | 300 | 16 | 42.9 | 3.7 | Fn.Interp.Runs |
| 29 | 236 | 21 | 46.5 | 6.4 | Fn.MergeInPlace.C9098.Runs |
| 32 | 552 | 12 | 56.6 | 2.8 | Fn.SortBlock.C10553.Ip3Runs |
| 34 | 678 | 18 | 41.4 | 2.2 | Fn.SortBlock.C9057.IpRuns |
| 35 | 207 | 13 | 47.9 | 2.6 | Fn.DTF.Runs |
| 44 | 1,273 | 11 | 10.7 | 3.9 | Fn.SortBlock.C10553.Leaves |
| 55 | 286 | 14 | 8.4 | 2.1 | Fn.DTF.Vc |

These 13 waves take 4,373 of 5,375 s. Mean busy threads over the whole build 3.5 of 64 (idle 60.5).

### S37.4.2 lakeprof report (wave-build durations)

| critical path module | s | cumulative s |
|---|---|---|
| Fn.SortBlock.C10553.Runs | 42.0 | 69.0 |
| Fn.SortBlock.C10553.NetRuns | 45.0 | 114.0 |
| Fn.SortBlock.C10553.Ip3Runs | 551.0 | 666.2 |
| Fn.SortBlock.C10553.Ip3FormsB | 23.0 | 689.2 |
| Fn.SortBlock.C10553.Plan | 30.0 | 719.8 |
| Fn.SortBlock.C10553.Leaves | 1272.0 | 1991.8 |
| Fn.SortBlock.C10553.Proof | 72.0 | 2063.8 |
| Axioms | 43.0 | 2106.8 |

(16 more modules under 20 s each on the path.)

| average contribution to critical paths | s | share |
|---|---|---|
| Fn.SortBlock.C10553.Leaves | 395.3 | 61.3% |
| Fn.SortBlock.C10553.Ip3Runs | 36.6 | 5.7% |
| Axioms | 33.4 | 5.2% |
| Fn.SortBlock.C10553.Proof | 27.9 | 4.3% |
| Fn.DTF.Vc | 26.2 | 4.1% |
| Fn.SortBlock.C9057.IpRuns | 15.6 | 2.4% |

| processors | simulated s | min | mean CPU% |
|---|---|---|---|
| 1 | 11,239 | 187.3 | 100% |
| 2 | 5,763 | 96.0 | 195% |
| 4 | 3,574 | 59.6 | 314% |
| 8 | 2,650 | 44.2 | 424% |
| 16 | 2,298 | 38.3 | 489% |
| 32 | 2,121 | 35.3 | 530% |
| 64 | 2,120 | 35.3 | 530% |

Chrome traces: `lakeprof.trace_event` (actual) and `lakeprof.trace_event.<n>` (simulated, n processors).

### S37.4.3 Every module alone

Each ZesuExec module compiled again by itself on the built tree (`lake env lean --tstack=4000000 --profile`, `-o/-i/-c` to scratch, own scope, `/usr/bin/time -v`), 8 at a time within 40 GiB of estimated peaks; the two modules above 30 GiB alone under the lock. Every column per module is in `modules.json` (with Lake duration, wave, .olean/.ilean size, importers, profile categories). Peak = max RSS (cgroup `memory.peak` also recorded; it is lower because shared `.olean` pages are charged elsewhere).

Totals over 634 modules: CPU 18,932 s, wall 11,852 s; import median 0.50 s, max 0.84 s, sum 319 s; .olean 1.59 GiB, .ilean 36 MiB.

| top 10 by CPU | wall | user | sys | peak GiB | olean MiB | ilean MiB | import s | direct importers | transitive |
|---|---|---|---|---|---|---|---|---|---|
| Fn.SortBlock.C10553.Leaves | 1,486 | 1,522 | 49 | 4.2 | 3.2 | 0.11 | 0.55 | 2 | 5 |
| Fn.SortBlock.C10553.NetLeaves7 | 42 | 200 | 786 | 3.7 | 12.4 | 0.98 | 0.56 | 2 | 5 |
| Fn.SortBlock.C10553.NetLeaves8 | 46 | 215 | 681 | 3.9 | 13.6 | 1.04 | 0.54 | 2 | 5 |
| Fn.SortBlock.C10553.NetLeaves6 | 35 | 157 | 616 | 3.3 | 9.9 | 0.81 | 0.53 | 2 | 5 |
| Fn.SortBlock.C9057.IpRuns | 738 | 711 | 25 | 16.4 | 5.4 | 0.00 | 0.51 | 1 | 52 |
| Fn.SortBlock.C10553.Ip3Runs | 606 | 600 | 8 | 8.7 | 7.0 | 0.01 | 0.48 | 2 | 97 |
| Fn.SortBlock.C10553.NetLeaves5 | 27 | 111 | 452 | 3.1 | 7.4 | 0.57 | 0.52 | 2 | 5 |
| Fn.DTF.Vc | 325 | 329 | 1 | 2.8 | 0.3 | 0.11 | 0.53 | 2 | 33 |
| Fn.Interp.Runs | 317 | 307 | 8 | 18.3 | 1.7 | 0.02 | 0.46 | 1 | 7 |
| Fn.SortBlock.C10553.Ip1Runs | 310 | 308 | 4 | 8.6 | 4.5 | 0.01 | 0.50 | 2 | 97 |

| dependency library (wave build; not run alone) | modules built | Lake s (sum) | max module s | peak GiB (sampled) | .olean MiB |
|---|---|---|---|---|---|
| BinaryFv | 44 | 44 | 6 | 1.9 | 27 |
| Evm | 68 | 90 | 15 | 3.0 | 61 |
| LeanRV64DExecutable | 76 | 192 | 82 | 1.9 | 63 |
| Sail | 5 | 5 | 2 | 1.4 | 5 |

### S37.4.4 Inside the heaviest modules

The 37 modules in the union of the 30 with most CPU and the 15 with highest peak. Categories: `--profile` cumulative times of the alone run (main thread; for modules whose proofs run on many threads, e.g. `NetLeaves*`, they cover a fraction of CPU). Commands: `DeclTime` run (`Elab.async false`, so one thread; its total is the single-thread cost). Ten most expensive commands per module with seconds: `decls_top10.json` (DeclTime pass not finished at the stop: columns marked – are not measured); trace-profiler files (Firefox format) in `profiles/`.

| module | CPU | import | elab | tactic | simp | kernel type check | compile | one-thread total | top 3 commands (s) |
|---|---|---|---|---|---|---|---|---|---|
| Fn.SortBlock.C10553.Leaves | 1,571 | 0.6 | 1 | 879 | 148 | 26 | 15.4 | – | – |
| Fn.SortBlock.C10553.NetLeaves7 | 986 | 0.6 | 1 | 52 | 17 | 20 | 0.9 | – | – |
| Fn.SortBlock.C10553.NetLeaves8 | 896 | 0.5 | 1 | 60 | 20 | 24 | 0.9 | – | – |
| Fn.SortBlock.C10553.NetLeaves6 | 772 | 0.5 | 0 | 39 | 14 | 15 | 0.7 | – | – |
| Fn.SortBlock.C9057.IpRuns | 736 | 0.5 | 0 | – | – | 736 | 0.5 | – | – |
| Fn.SortBlock.C10553.Ip3Runs | 608 | 0.5 | 0 | – | – | 603 | 0.7 | – | – |
| Fn.SortBlock.C10553.NetLeaves5 | 563 | 0.5 | 0 | 26 | 10 | 9 | 0.5 | – | – |
| Fn.DTF.Vc | 330 | 0.5 | 1 | 109 | 152 | 4 | 9.3 | – | – |
| Fn.Interp.Runs | 315 | 0.5 | 0 | – | – | 315 | 0.2 | – | – |
| Fn.SortBlock.C10553.Ip1Runs | 312 | 0.5 | 0 | – | – | 308 | 0.5 | – | – |
| Fn.MergeInPlace.C11564.Leaves | 289 | 0.4 | 1 | 115 | 25 | 130 | 1.1 | – | – |
| Sail.Decode | 284 | 0.5 | 1 | 121 | 114 | 5 | 0.3 | – | – |
| Fn.Alloc.AllocE | 283 | 0.5 | 0 | 18 | 259 | 3 | 0.1 | – | – |
| Fn.SortBlock.C9057.Ip1Runs | 274 | 0.5 | 0 | – | – | 273 | 0.2 | – | – |
| Fn.BaDetect.Runs | 270 | 0.5 | 1 | – | – | 268 | 0.2 | – | – |
| Fn.MergeInPlace.C10916.Leaves | 259 | 0.5 | 1 | 85 | 25 | 131 | 0.7 | – | – |
| Fn.MergeInPlace.C9098.Runs | 235 | 0.5 | 0 | – | – | 234 | 0.1 | – | – |
| Fn.DTF.Runs | 229 | 0.5 | 0 | – | – | 217 | 1.3 | – | – |
| Fn.MergeInPlace.C9098.Leaves | 227 | 0.5 | 0 | 1 | 0 | 230 | 0.0 | – | – |
| Fn.SortBlock.C10553.Ip3LeavesC | 215 | 0.5 | 1 | 70 | 26 | 20 | 0.2 | – | – |
| Fn.SortBlock.C9057.NetLeaves8 | 213 | 0.6 | 1 | 56 | 7 | 17 | 0.9 | – | – |
| Fn.SortBlock.C10553.Ip3LeavesD | 206 | 0.6 | 0 | 62 | 18 | 18 | 0.3 | – | – |
| Fn.SortBlock.C10553.QwRuns | 203 | 0.5 | 0 | – | – | 201 | 0.2 | – | – |
| Fn.SortBlock.C9057.QwRuns | 193 | 0.5 | 0 | – | – | 192 | 0.2 | – | – |
| Fn.SortBlock.C10553.Ip3LeavesE | 192 | 0.5 | 0 | 60 | 18 | 19 | 0.3 | – | – |
| Fn.Alloc.FreeProof | 183 | 0.5 | 0 | 44 | 99 | 23 | 1.9 | – | – |
| Fn.DTF.LeavesGen | 180 | 0.5 | 40 | 110 | – | 33 | 0.0 | – | – |
| Fn.Memset.Table | 178 | 0.5 | 0 | 0 | – | 178 | 0.0 | – | – |
| Fn.SortBlock.C9057.NetLeaves7 | 173 | 0.5 | 0 | 38 | 5 | 10 | 0.7 | – | – |
| Fn.SortBlock.C10553.Ip1LeavesB | 172 | 0.5 | 0 | 21 | 7 | 10 | 0.2 | – | – |
| Fn.AeLessThan.Proof | 105 | 0.5 | 0 | 0 | 0 | 104 | 0.0 | – | – |
| Fn.BaLessThan.Proof | 87 | 0.5 | 0 | 0 | 0 | 87 | 0.0 | – | – |
| Fn.MergeInPlace.C7964.Leaves | 164 | 0.6 | 1 | 47 | 24 | 85 | 1.0 | – | – |
| Fn.Rotate.C10572.Proof | 61 | 0.5 | 0 | 0 | 0 | 60 | 0.0 | – | – |
| Fn.SortBlock.C10553.Proof | 83 | 0.6 | 0 | 0 | – | 64 | 0.0 | – | – |
| Fn.SszRoot.Model | 79 | 0.5 | 0 | 0 | 0 | 78 | 0.0 | – | – |
| Fn.Interp.Lemmas | 105 | 0.5 | 0 | 0 | 0 | 105 | 0.0 | – | – |

| tactic by name (`--profile` lines ≥ 100 ms, heavy modules) | s |
|---|---|
| omega | 811 |
| decide | 175 |
| simp | 135 |
| other: refine | 17 |
| leaf_check | 13 |
| other: exact | 10 |

`decide +kernel` occurrences in these modules: 20 (Fn.Memset.Table 12, Fn.SszRoot.Model 3, Fn.Interp.Lemmas 2, Fn.AeLessThan.Proof 1, Fn.BaLessThan.Proof 1, Fn.Rotate.C10572.Proof 1); its time is inside `decide` tactic time and kernel type checking above.

### S37.4.5 Memory: the three highest-peak modules

`perf record -e cpu-clock:u -F 199 -p <lean pid>` for the whole run (no call graphs, see S37.3). `libleanshared.so` has no symbol table: hidden C++ functions show as the nearest exported symbol plus offset.

| # | Fn.MergeInPlace.C9098.Leaves | Fn.Memset.Table | Fn.AeLessThan.Proof |
|---|---|---|---|
| 1 | 23.0% lean_dec_ref_cold | 23.5% lean_dec_ref_cold | 23.0% lean_dec_ref_cold |
| 2 | 7.8% lean_smap_foreach_test +0xda3c | 8.0% lean_smap_foreach_test +0xda3c | 8.3% lean_smap_foreach_test +0xda3c |
| 3 | 6.1% lean_smap_foreach_test +0xd9bd | 6.1% lean_smap_foreach_test +0xd9bd | 6.6% lean_smap_foreach_test +0xd9bd |
| 4 | 4.8% mi_reserve_huge_os_pages +0x627 | 4.4% mi_reserve_huge_os_pages +0x627 | 4.0% lean_smap_foreach_test +0xd9c5 |
| 5 | 4.0% lean_smap_foreach_test +0xd9c5 | 4.3% lean_smap_foreach_test +0xe14f | 3.5% lean_smap_foreach_test +0xe14f |
| 6 | 3.9% lean_smap_foreach_test +0xe14f | 3.9% lean_smap_foreach_test +0xd9c5 | 3.3% mi_free |
| 7 | 3.1% mi_free | 3.4% mi_free | 2.7% mi_reserve_huge_os_pages +0x627 |
| 8 | 1.9% lean_smap_foreach_test +0xd8b7 | 2.1% lean_smap_foreach_test +0xd8b7 | 1.9% lean_smap_foreach_test +0xd8b7 |


### S37.4.6 By kind

| directory | modules | CPU s | share | max peak GiB | sum peak GiB |
|---|---|---|---|---|---|
| Fn/* | 539 | 18,161 | 95.9% | 45.6 | 1,443 |
| Sail | 17 | 458 | 2.4% | 3.3 | 29 |
| Image | 4 | 69 | 0.4% | 2.5 | 7 |
| Compliance | 15 | 66 | 0.3% | 2.5 | 24 |
| Test | 11 | 62 | 0.3% | 4.7 | 21 |
| top | 7 | 56 | 0.3% | 2.6 | 10 |
| Vc | 19 | 29 | 0.2% | 1.5 | 27 |

| file role | modules | CPU s | share | max peak GiB |
|---|---|---|---|---|
| Leaves | 94 | 9,155 | 48.4% | 45.6 |
| Runs | 47 | 5,524 | 29.2% | 18.3 |
| other | 318 | 2,722 | 14.4% | 13.8 |
| Proof | 33 | 752 | 4.0% | 26.4 |
| Snaps/SnapData | 63 | 264 | 1.4% | 5.4 |
| tables | 10 | 229 | 1.2% | 41.4 |
| Cuts/Forms | 41 | 165 | 0.9% | 2.2 |
| Spec | 25 | 73 | 0.4% | 3.5 |
| Gen | 3 | 48 | 0.3% | 2.4 |

| function / copy dir | modules | CPU s | cut points | CPU s per cut point | namespaces |
|---|---|---|---|---|---|
| Fn/SortBlock/C10553 | 97 | 8,950 | 471 | 19.0 | B10553 |
| Fn/SortBlock/C9057 | 88 | 2,924 | 317 | 9.2 | B9057 |
| Fn/DTF | 48 | 1,009 | 161 | 6.3 | DTF |
| Fn/MergeInPlace/C9098 | 13 | 619 | 13 | 47.6 | R9098 |
| Fn/Alloc | 23 | 552 | 13 | 42.5 | AllocF,FreeF |
| Fn/Interp | 8 | 428 | – | – |  |
| Fn/MergeInPlace/C11564 | 7 | 421 | 22 | 19.2 | R11564 |
| Fn/MergeInPlace/C10916 | 9 | 387 | 18 | 21.5 | R10916 |
| Fn/SszRoot | 17 | 342 | – | – |  |
| Fn/AeLessThan | 8 | 286 | 20 | 14.3 | Ae |

(25 smaller function directories in `modules.json`.)

## S37.5 Dependency graph

885 modules, 3174 import edges inside the package (`graph.json`: imports and importers per module; cone size, cone CPU and cone critical path per module in `modules.json`). ZesuExec modules: median cone 20 modules; 26 modules have a cone of ≥ 500 modules.

| module (20 most expensive cones) | cone | cone CPU s | cone crit. path s | decls | used by direct importers | used in cone | most used (modules) |
|---|---|---|---|---|---|---|---|
| Vc.Addr | 621 | 18,880 | 2,120 | 3 | 1 | 1 | addrLit 1 |
| Image.Names | 620 | 18,879 | 2,119 | 2 | 1 | 1 | fns 1 |
| Platform | 618 | 18,876 | 2,118 | 12 | 11 | 11 | ramHi 131, ramAddr 37, inputHi 34 |
| Machine | 617 | 18,876 | 2,118 | 23 | 3 | 23 | Machine 421, reg 357, Word 297 |
| Decode | 611 | 18,864 | 2,118 | 12 | 4 | 12 | reg 356, Instr 16, decodeNat 15 |
| Image | 610 | 18,862 | 2,116 | 22 | 5 | 22 | Image 336, rodataByte? 54, step 32 |
| Service.Basic | 594 | 18,350 | 2,110 | 27 | 22 | 25 | apply 169, dstOk 21, present 21 |
| Service.Sha256f | 590 | 18,347 | 2,109 | 15 | 6 | 9 | leBytes 13, hash 12, leWord 7 |
| Image.Gen | 551 | 18,333 | 2,116 | 166 | 28 | 28 | zesuImage 208, TX 65, F2 61 |
| Service.Memcpy | 588 | 18,266 | 2,109 | 7 | 2 | 7 | ziskMemcpy 38, ziskMemcpyDomain 12, csr813 6 |
| Service.Arch | 588 | 18,266 | 2,109 | 7 | 1 | 6 | csrF12 3, marchidAddr 3, ziskExit 3 |
| Service.Memset | 588 | 18,266 | 2,109 | 4 | 1 | 4 | csr816 5, byteImm? 3, isCsrsi816 3 |
| Service | 587 | 18,265 | 2,108 | 2 | 1 | 2 | next 72, svc 6 |
| Logic | 586 | 18,264 | 2,108 | 15 | 6 | 15 | trans 165, SameOutside 137, Spec 114 |
| Sym.Types | 585 | 18,264 | 2,107 | 13 | 9 | 13 | Sym 429, reg 340, BinOp 163 |
| Sym.Env | 583 | 18,260 | 2,106 | 20 | 10 | 20 | eval 235, Env 203, base 175 |
| Sym.Smart | 576 | 18,251 | 2,105 | 11 | 11 | 11 | mkAdd 4, joinBytes 3, mkBin 3 |
| Sym.SmartLemmas | 569 | 18,242 | 2,105 | 16 | 1 | 5 | ofBytesLE_bytes8 15, mkAdd_eval 1, mkBytes_eval 1 |
| Sym.MemLemmas | 568 | 18,240 | 2,104 | 12 | 5 | 9 | toNat_add_ofNat 94, ofNat_toNat_add 25, readBytes_isSome_of 20 |
| Sym.Exec | 568 | 18,237 | 2,104 | 21 | 11 | 20 | run 94, readConst 28, neg 22 |

Names are matched as words in importer sources (`git grep`-level), so a short name may overcount.

Who imports the infrastructure modules and why (rows with a cone of ≥ 600 modules plus Image.Gen and the root; all listed modules in `infra_usage.json`; `Layout` is a namespace in `Machine`):

| module | direct importers | cone | decls | used in cone | most used names | importer directories |
|---|---|---|---|---|---|---|
| Image.Gen | 9 | 551 | 166 | 28 | zesuImage, TX, F2, F1 | Fn.Common, Fn.Memmove, Fn.Memset, Fn.SszRoot, Test.Census, Test.Decode, Test.Difftest, Tes |
| Image.Names | 298 | 620 | 2 | 1 | fns | Fn.Abort, Fn.AeLessThan, Fn.Alloc, Fn.BaLessThan, Fn.DTF, Fn.Entry, Fn.F0, Fn.F1, Fn.F2, F |
| Platform | 44 | 618 | 12 | 11 | ramHi, ramAddr, inputHi, romAddr | Fn.Abort, Fn.AeLessThan, Fn.BaLessThan, Fn.DTF, Fn.Entry, Fn.F0, Fn.F1, Fn.F2, Fn.F3, Fn.F |
| Machine | 4 | 617 | 23 | 23 | Machine, reg, Word, Byte | Decode, Fn.GuestMain, Fn.MergeInPlace, ZesuExec |
| Vc.Addr | 1 | 621 | 3 | 1 | addrLit | Image.Names |
| ZesuExec | 0 | 0 | 0 | 0 |  |  |

| file contents | import s | wall s | peak GiB |
|---|---|---|---|
| import ZesuExec.Image.Gen | 0.471 | 0.75 | 1.36 |
| import every ZesuExec.Vc.* (19 modules) | 0.311 | 0.62 | 1.01 |
| import ZesuExec.Fn.TX.Proof | 0.509 | 0.79 | 1.55 |
| import ZesuExec.Fn.SortBlock.C10553.Proof | 0.544 | 0.83 | 1.77 |
| import ZesuExec (root) | 0.66 | 0.95 | 2.32 |

Import cost before the first declaration (`--profile` "import", warm page cache).

## S37.6 Rebuild scenarios

**Not measured** (run stopped at its request budget before the scenarios). Measured so far: scenario 9, `lake build` with nothing changed on the built tree: 0.43 s wall, 0.34 s user, 0.8 GiB (824 jobs replayed; three runs 0.43–0.47 s); `lake build +ZesuExec.Fn.TX.Proof` 0.37 s (247 jobs). Scenarios 1–8 remain; the runner `scen.sh` (lakeprof record in a 112 GiB scope, sampler) is in the scratch directory.

## S37.7 Merge pipeline

### S37.7.1 Per-step timings

**Not measured** (budget); script `pipeline.sh` prepared. Known state, not run: `make map` regenerates `Image/Names.lean` (`RD.jt0`) while `Fn/Interp/Spec.lean:104` uses `sym% interpreter.runDispatch__anon_13271.jt0`.

### S37.7.2 Timeline of the last five merges (UTC)

| merge | window | min | build | checks | agent work | coordinator other | idle | wave lock wait |
|---|---|---|---|---|---|---|---|---|
| s32 (52ac7887) | 05:00–05:37 | 37.6 | 0.0 | 5.0 | 22.9 | 1.1 | 8.6 | 0.0 |
| s31 | 05:37–07:45 | 127.6 | 96.2 | 3.5 | 27.6 | 0.0 | 0.4 | 0.0 |
| s305b | 07:45–12:33 | 288.1 | 256.7 | 1.0 | 24.6 | 0.1 | 5.7 | 72.7 |
| s35b (ff af933d88) | 12:33–13:07 | 34.1 | 17.4 | 0.0 | 13.1 | 0.1 | 3.4 | 0.0 |
| s303 | 13:07–13:23 | 16.0 | 14.2 | 0.0 | 1.7 | 0.0 | 0.0 | 0.0 |
| S34 combined (2d53c3d2, unmerged, paused) | 13:23–23:00 | 576.7 | 474.1 | 10.1 | 7.0 | 1.6 | 84.0 | 150.5 |

Sources: coordinator and subagent session logs (bash calls classified by command; backgrounded jobs end at their completion notice), wave logs under `zesu-tmp/*/` (interval = log mtime − wave seconds from that run's `status.json`; includes the flock wait). "build" = minutes with at least one build running anywhere; "wave lock wait" = summed overlap of wave intervals of different builds (one of them waits on `fullbuild.lock`); it can exceed the window when several builds wait. Last row: the S34 merge check stopped by the pause.

### S37.7.3 `tools/wavebuild.py`

- One `lake build` per wave: 84 invocations for a full build. Lake start-up on the built tree 0.37–0.47 s per invocation (above). Per-wave overhead (wave wall − slowest module's Lake time; covers start-up, replay of the dependency closure, scope creation): median 0.4 s, max 111.5 s, sum 158 s.
- Idle hardware threads: mean busy 3.5 of 64 (S37.4.1).
- Memory estimate (its `estimate()`: S31 peak × 1.3, else 20/7/3 GiB by name) against the measured alone peak: 3 of 634 modules above their estimate (largest: `Fn.Interp.Lemmas` 11.9 vs 3.0, `Fn.F3.Spec` 3.5 vs 2.5, `Fn.F1.Spec` 2.5 vs 2.5); summed estimate 2,340 GiB vs measured 1,593 GiB.
- Its RSS sampler only records processes whose path contains `wt-s305b`, so in any other tree it records no peaks (`tools/wavebuild.py` line 42).

### S37.7.4 Seconds per check

| check | n | p10 | p50 | p90 | max | total h |
|---|---|---|---|---|---|---|
| tier 1 `prove_item.py` (attempt logs) | 1580 | 1.2 | 4.4 | 39.0 | 900.1 | 6.15 |
| tier 2 lake build (one/several modules) (session logs) | 1450 | 0.0 | 2.9 | 53.9 | 1928.8 | 5.98 |
| tier 2 lake env lean (one file) (session logs) | 1282 | 0.9 | 2.3 | 12.0 | 60.3 | 2.36 |
| tier 2 wave/full build (session logs) | 42 | 0.0 | 0.0 | 2.3 | 10049.0 | 6.18 |

Tier-2 rows: calls that returned within the tool deadline, plus backgrounded ones whose completion arrived via `wait`; commands that only read wave logs also match the pattern, hence p50 0 in the last row.

## S37.8 GitHub (read only)

| fact | value |
|---|---|
| `codygunton/binary-fv-experiment` | PUBLIC (owner is a user account) |
| hosted runner (public repo, `ubuntu-latest`) | 4 vCPU, 16 GB RAM, 14 GB SSD, 6 h per job, free |
| larger runners | only for organizations on Team / Enterprise Cloud: not available; 0 self-hosted runners |
| workflow "Required Nix checks" (active) | `nix flake check --max-jobs 2` on push to main / PRs, 30 min timeout; 14 successful runs 1,014–1,947 s; last run 2026-09-14 |
| workflow "Regenerate Sail Lean snapshots" (disabled_inactivity) | weekly + PRs on generated paths: two jobs `nix build` regeneration checks, 20 min timeout; 17 successful runs 458–778 s; free on a public repo |
| ZesuExec modules with peak < 6 GiB | 602 of 634, 71.4% of CPU |
| ZesuExec modules with peak < 14 GiB | 622 of 634, 85.3% of CPU |
| simulated full build at 4 processors | 3,574 s (60 min) |

## Decisions (rule 23)

- Slice cap 112 GiB < 200 GiB: every measured scope used 112 GiB (assignment rule).
- Clean `lake build` OOM → wave build with budget 100 GiB (not 150: above the cap); one lock for the whole run.
- Dependency libraries: one row each from wave-build durations, not run alone.
- "Imports ZesuExec.Vc": no such module; used all 19 `ZesuExec.Vc.*`. "A whole function": `Fn/TX/Proof` and `Fn/SortBlock/C10553/Proof`.
- perf call graphs impossible (paranoid 2): flat profiles; addresses mapped to the nearest exported symbol.
- trace.profiler has no declaration names: per-command times from `DeclTime.lean` (frontend loop, async off).
- Alone pass ran unlocked with a 40 GiB budget beside coordinator waves; >30 GiB modules under the lock.
- Stopped at the request budget: S37.6 (1–8), S37.7.1 and the DeclTime pass not measured; reported as such.
