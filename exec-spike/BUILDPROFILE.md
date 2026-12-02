# Build profile (S37)
Measured 2026-11-30 (clean build, S37.4-S37.5) and 2026-12-01 (S37.6, S37.7.1, DeclTime, s33) on the profile tree (branch `profile`, 2d53c3d2, the combined S34 merge; never merged).
Raw data: `map/buildprofile/`. Measurements only; no recommendation. Times in seconds unless marked.

## Summary
**Full build: 89.6 min wall** (memory-bounded wave build, 84 `lake build` invocations, 634/634 ZesuExec modules + 193 dependency modules; CPU 16,510 s = 4.6 h; mean 3.1 of 64 hardware threads busy). Why:

- *Memory limit.* A plain parallel `lake build` from clean was killed by the 112 GiB slice cap after 283 s (482 of 824 jobs; 20 `lean` processes running, scope at 111 GiB). Lake has no job-count flag; it starts every ready module at once.
- *Critical path.* With unlimited processors the Lake graph still needs 2,120 s (35.3 min): `SortBlock.C10553.Leaves` alone is 1272.0 s of it (one theorem elaborated on one thread). Simulated (lakeprof, wave-build durations): 1 CPU 187 min, 2 CPU 96 min, 4 CPU 60 min, 8 CPU 44 min, 16 CPU 38 min, 32 CPU 35 min, 64 CPU 35 min.
- *Parallel work.* Summed module time is 3.1 h; above 8 processors the simulated time stays within 25% of the critical path.
- *Harness.* The wave build took 54 min more than the critical path: waves end at their slowest module (wave barrier) and each wave is a separate `lake` run under the lock; per-wave overhead and idle threads in § S37.7.3.

| top 10 by CPU (alone run) | CPU s (user+sys) | wall s | peak GiB | .olean MiB | importers direct/transitive | cause |
|---|---|---|---|---|---|---|
| Fn.SortBlock.C10553.Leaves | 1,571 | 1,486 | 4.2 | 3.2 | 2/5 | tactic execution 879 s, interpretation 508 s; largest command `zesuAutoCmd` (line 723) 1,250 s; tactic omega 683 s |
| Fn.SortBlock.C10553.NetLeaves7 | 986 | 42 | 3.7 | 12.4 | 2/5 | tactic execution 52 s, type checking 20 s; largest command `B10553.leaf_1ce0_0` (line 3133) 1 s |
| Fn.SortBlock.C10553.NetLeaves8 | 896 | 46 | 3.9 | 13.6 | 2/5 | tactic execution 60 s, type checking 24 s; largest command `B10553.leaf_1340_1` (line 2213) 1 s; tactic decide 7 s |
| Fn.SortBlock.C10553.NetLeaves6 | 772 | 35 | 3.3 | 9.9 | 2/5 | tactic execution 39 s, type checking 15 s; largest command `B10553.leaf_ad4_0` (line 1094) 1 s |
| Fn.SortBlock.C9057.IpRuns | 736 | 738 | 16.4 | 5.4 | 1/52 | type checking 736 s, interpretation 3 s; largest command `symRunCmd` (line 51) 66 s |
| Fn.SortBlock.C10553.Ip3Runs | 608 | 606 | 8.7 | 7.0 | 2/97 | type checking 603 s, interpretation 7 s; largest command `symRunCmd` (line 42) 32 s |
| Fn.SortBlock.C10553.NetLeaves5 | 563 | 27 | 3.1 | 7.4 | 2/5 | interpretation 847 s, tactic execution 26 s; largest command `B10553.leaf_1054_2` (line 679) 2 s |
| Fn.DTF.Vc | 330 | 325 | 2.8 | 0.3 | 2/33 | simp 152 s, tactic execution 109 s; largest command `in` (line 182) 364 s; tactic omega 40 s |
| Fn.Interp.Runs | 315 | 317 | 18.3 | 1.7 | 1/7 | type checking 315 s; largest command `symRunCmd` (line 156) 76 s |
| Fn.SortBlock.C10553.Ip1Runs | 312 | 310 | 8.6 | 4.5 | 2/97 | type checking 308 s, interpretation 4 s; largest command `symRunCmd` (line 81) 29 s |

| top 10 by peak memory (alone run) | peak GiB | CPU s | cause |
|---|---|---|---|
| Fn.MergeInPlace.C9098.Leaves | 45.6 | 227 | type checking 230 s; largest command `zesuAssembleCmd` (line 135) 265 s |
| Fn.Memset.Table | 41.4 | 178 | type checking 178 s; largest command `table_words` (line 12) 229 s |
| Fn.AeLessThan.Proof | 26.4 | 105 | type checking 104 s; largest command `zesuAssembleCmd` (line 18) 104 s |
| Fn.MergeInPlace.C11564.Leaves | 24.5 | 289 | type checking 130 s, tactic execution 115 s; largest command `zesuAssembleCmd` (line 1754) 177 s; tactic decide 34 s |
| Fn.MergeInPlace.C10916.Leaves | 23.8 | 259 | type checking 131 s, tactic execution 85 s; largest command `zesuAssembleCmd` (line 1573) 89 s; tactic decide 32 s |
| Fn.BaLessThan.Proof | 21.5 | 87 | type checking 87 s; largest command `zesuAssembleCmd` (line 18) 86 s |
| Fn.Interp.Runs | 18.3 | 315 | type checking 315 s; largest command `symRunCmd` (line 156) 76 s |
| Fn.MergeInPlace.C7964.Leaves | 18.1 | 164 | type checking 85 s, tactic execution 47 s; largest command `zesuAssembleCmd` (line 1148) 59 s; tactic omega 9 s |
| Fn.Rotate.C10572.Proof | 17.1 | 61 | type checking 60 s; largest command `post_snapshot` (line 26) 59 s |
| Fn.SortBlock.C9057.IpRuns | 16.4 | 736 | type checking 736 s, interpretation 3 s; largest command `symRunCmd` (line 51) 66 s |

| 5 most expensive rebuild cones (module + transitive importers) | cone modules | cone CPU s | cone critical path s |
|---|---|---|---|
| Vc.Addr | 621 | 18,880 | 2,120 |
| Image.Names | 620 | 18,879 | 2,119 |
| Platform | 618 | 18,876 | 2,118 |
| Machine | 617 | 18,876 | 2,118 |
| Decode | 611 | 18,864 | 2,118 |

| scenario (from a fully built tree; fences, kills, overlap: § S37.6) | change | modules rebuilt | wall s | peak GiB | critical path s |
|---|---|---|---|---|---|
| 1 | comment line added after the import of `Image/Gen.lean` | 549 | 2,566 | 160 | 2,561 |
| 2 | one function added to the image (`gen_image.py` + 1 function) | 548 | 2,423 | 140 | 2,415 |
| 3a | comment line added before `namespace` in `Platform.lean` | 613 | 2,459 | 140 | 2,453 |
| 3b | doc comment of `causeExit` changed in `Platform.lean` | 619 | 5,651 | 140 | 2,118 |
| 4 | comment line added after the import of `Image/Names.lean` | 621 | 5,410 | 140 | 2,119 |
| 5 | one leaf proof edited in `Fn/TX/Leaves2.lean` (`common_keep`, +1 line) | 54 | 464 | 5 | 460 |
| 6 | one line changed in `Vc/LeafCheck.lean` | 1 | 3 | 0 | 2 |
| 6b | one code line changed in `Vc/LeafCheck.lean` (an error-message string) | 127 | 804 | 22 | 800 |
| 7 | one lemma added to `Fn/Rotate/Model.lean` | 297 | 2,271 | 129 | 2,265 |
| 8 | new directory `Fn/S37Free/` (copy of `Scratch/FreeProof`) + root import | 2 | 5 | 1 | 4 |
| 9 | `lake build` with nothing changed | 0 | 0 | 1 | 0 |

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
| `zesuworkloads.slice` MemoryMax | **112.0 GiB** (120,259,084,288 B) on 2026-11-30: it caps every scope in it, so the 200 GiB scope of S37.4 ran at 112 GiB; raised by the coordinator on 2026-12-01 to 200, then 180 GiB (S37.6, S37.7.1) |
| load average (1 min) at start | 5.95 (5 min 6.85, 15 min 6.40) |
| load average (1 min), 120 samples every 5 min during the measured runs | min 1.2, median 5.2, max 65.4 |

Processes of others above 1 core or 4 GiB in the 5-minute samples (none stopped):

| owner | process-samples | max RSS GiB | max cores |
|---|---|---|---|
| another project: clifv (Lean 4.34.1) | 35 | 11.1 | 1.00 |
| this project: coordinator builds in W | 19 | 42.8 | 0.99 |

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

Then the wave build (a copy of `tools/wavebuild.py`: budget 100 GiB of estimated peaks under the 112 GiB cap, one lock for the whole run): 84 waves, 5,375 s, 0 failures, highest scope peak 62.7 GiB. Waves of ≥ 500 s (every wave in `waves.json`):

| wave | wall s | modules | scope peak GiB | busy threads (CPU alone ÷ wall) | slowest module |
|---|---|---|---|---|---|
| 32 | 552 | 12 | 56.6 | 2.8 | Fn.SortBlock.C10553.Ip3Runs |
| 34 | 678 | 18 | 41.4 | 2.2 | Fn.SortBlock.C9057.IpRuns |
| 44 | 1,273 | 11 | 10.7 | 3.9 | Fn.SortBlock.C10553.Leaves |

These 3 waves take 2,503 of 5,375 s. Mean busy threads over the whole build 3.5 of 64 (idle 60.5).

### S37.4.2 lakeprof report (wave-build durations)
| critical path module | s | cumulative s |
|---|---|---|
| Fn.SortBlock.C10553.Ip3Runs | 551.0 | 666.2 |
| Fn.SortBlock.C10553.Leaves | 1272.0 | 1991.8 |

(22 more modules under 100 s each on the path.)

| average contribution to critical paths | s | share |
|---|---|---|
| Fn.SortBlock.C10553.Leaves | 395.3 | 61.3% |
| Fn.SortBlock.C10553.Ip3Runs | 36.6 | 5.7% |
| Axioms | 33.4 | 5.2% |

| processors | simulated s | min | mean CPU% |
|---|---|---|---|
| 1 | 11,239 | 187.3 | 100% |
| 4 | 3,574 | 59.6 | 314% |
| 8 | 2,650 | 44.2 | 424% |
| 16 | 2,298 | 38.3 | 489% |
| 32 | 2,121 | 35.3 | 530% |
| 64 | 2,120 | 35.3 | 530% |

Chrome traces: `lakeprof.trace_event` (actual) and `lakeprof.trace_event.<n>` (simulated, n processors).

### S37.4.3 Every module alone
Each ZesuExec module compiled again by itself on the built tree (`lake env lean --tstack=4000000 --profile`, `-o/-i/-c` to scratch, own scope, `/usr/bin/time -v`), 8 at a time within 40 GiB of estimated peaks; the two modules above 30 GiB alone under the lock. Every column per module is in `modules.json` (with Lake duration, wave, .olean/.ilean size, importers, profile categories). Peak = max RSS (cgroup `memory.peak` also recorded; it is lower because shared `.olean` pages are charged elsewhere).

Totals over 634 modules: CPU 18,932 s, wall 11,852 s; import median 0.50 s, max 0.84 s, sum 319 s; .olean 1.59 GiB, .ilean 36 MiB.

| dependency library (wave build; not run alone) | modules built | Lake s (sum) | max module s | peak GiB (sampled) | .olean MiB |
|---|---|---|---|---|---|
| BinaryFv | 44 | 44 | 6 | 1.9 | 27 |
| Evm | 68 | 90 | 15 | 3.0 | 61 |
| LeanRV64DExecutable | 76 | 192 | 82 | 1.9 | 63 |
| Sail | 5 | 5 | 2 | 1.4 | 5 |

Branch `s33` (b9b413ba), `SortBlock/C9057`: 168 modules alone, CPU 5,921 s, max peak 25.0 GiB, failures 0. Heaviest: `Fn.SortBlock.C9057.Ip1Runs` 2,029 s / 25.0 GiB, `Fn.SortBlock.C9057.IpRuns` 841 s / 16.4 GiB, `Fn.SortBlock.C9057.NetLeaves8` 278 s / 3.3 GiB, `Fn.SortBlock.C9057.QwRuns` 263 s / 5.4 GiB, `Fn.SortBlock.C9057.NetLeaves7` 233 s / 3.2 GiB. Rows: `s33_c9057.json`. (The profile tree has 88 `C9057` modules; `s33` has 168.) Run 2026-12-01, 6 at a time in a 40 GiB lane overlapping scenarios 5 and 1; `Ip1Runs` (killed at the lane cap) rerun alone.

### S37.4.4 Inside the heaviest modules
The 37 modules in the union of the 30 with most CPU and the 15 with highest peak. Categories: `--profile` cumulative times of the alone run (main thread; for modules whose proofs run on many threads, e.g. `NetLeaves*`, they cover a fraction of CPU). Commands: `DeclTime` run (`Elab.async false`, so one thread; its total is the single-thread cost). Ten most expensive commands per module with seconds: `decls_top10.json` (DeclTime runs of 35 modules overlapped the scenario builds in a 40/30 GiB lane; the two above 40 GiB ran alone under the lock); trace-profiler files (Firefox format) in `profiles/`.

| module | CPU | import | elab | tactic | simp | kernel type check | compile | one-thread total | top 3 commands (s) |
|---|---|---|---|---|---|---|---|---|---|
| Fn.SortBlock.C10553.Leaves | 1,571 | 0.6 | 1 | 879 | 148 | 26 | 15.4 | 1,263 | `zesuAutoCmd` 1,250; `end` 1; `B10553.leaf_c8_0` 1 |
| Fn.SortBlock.C10553.NetLeaves7 | 986 | 0.6 | 1 | 52 | 17 | 20 | 0.9 | 108 | `B10553.leaf_1ce0_0` 1; `B10553.leaf_d9c_0` 1; `B10553.leaf_1c04_0` 1 |
| Fn.SortBlock.C10553.NetLeaves8 | 896 | 0.5 | 1 | 60 | 20 | 24 | 0.9 | 127 | `B10553.leaf_1340_1` 1; `B10553.leaf_860_0` 1; `B10553.leaf_7e0_0` 1 |
| Fn.SortBlock.C10553.NetLeaves6 | 772 | 0.5 | 0 | 39 | 14 | 15 | 0.7 | 80 | `B10553.leaf_ad4_0` 1; `B10553.leaf_18ac_0` 1; `B10553.leaf_1854_0` 1 |
| Fn.SortBlock.C9057.IpRuns | 736 | 0.5 | 0 | – | – | 736 | 0.5 | 710 | `symRunCmd` 66; `symRunCmd` 42; `symRunCmd` 40 |
| Fn.SortBlock.C10553.Ip3Runs | 608 | 0.5 | 0 | – | – | 603 | 0.7 | 628 | `symRunCmd` 32; `symRunCmd` 32; `symRunCmd` 28 |
| Fn.SortBlock.C10553.NetLeaves5 | 563 | 0.5 | 0 | 26 | 10 | 9 | 0.5 | 69 | `B10553.leaf_1054_2` 2; `B10553.leaf_116c_0` 2; `B10553.leaf_1188_0` 2 |
| Fn.DTF.Vc | 330 | 0.5 | 1 | 109 | 152 | 4 | 9.3 | 367 | `in` 364; `zesuPlanCmd` 2; `end` 1 |
| Fn.Interp.Runs | 315 | 0.5 | 0 | – | – | 315 | 0.2 | 309 | `symRunCmd` 76; `symRunCmd` 26; `symRunCmd` 26 |
| Fn.SortBlock.C10553.Ip1Runs | 312 | 0.5 | 0 | – | – | 308 | 0.5 | 311 | `symRunCmd` 29; `symRunCmd` 29; `symRunCmd` 28 |
| Fn.MergeInPlace.C11564.Leaves | 289 | 0.4 | 1 | 115 | 25 | 130 | 1.1 | 306 | `zesuAssembleCmd` 177; `R11564.leaf_3fc_1` 12; `R11564.leaf_3fc_0` 11 |
| Sail.Decode | 284 | 0.5 | 1 | 121 | 114 | 5 | 0.3 | 70 | `dec_lui` 4; `decode_sound` 4; `dec_remu` 4 |
| Fn.Alloc.AllocE | 283 | 0.5 | 0 | 18 | 259 | 3 | 0.1 | 81 | `AllocF.leaf_0_19` 4; `AllocF.leaf_0_13` 4; `AllocF.leaf_0_11` 4 |
| Fn.SortBlock.C9057.Ip1Runs | 274 | 0.5 | 0 | – | – | 273 | 0.2 | 271 | `symRunCmd` 30; `symRunCmd` 27; `symRunCmd` 26 |
| Fn.BaDetect.Runs | 270 | 0.5 | 1 | – | – | 268 | 0.2 | 268 | `symRunCmd` 60; `symRunCmd` 44; `symRunCmd` 18 |
| Fn.MergeInPlace.C10916.Leaves | 259 | 0.5 | 1 | 85 | 25 | 131 | 0.7 | 229 | `zesuAssembleCmd` 89; `in R10916.leaf_890_1` 17; `R10916.leaf_188_0` 15 |
| Fn.MergeInPlace.C9098.Runs | 235 | 0.5 | 0 | – | – | 234 | 0.1 | 242 | `symRunCmd` 50; `symRunCmd` 41; `symRunCmd` 40 |
| Fn.DTF.Runs | 229 | 0.5 | 0 | – | – | 217 | 1.3 | 232 | `symRunCmd` 8; `symRunCmd` 7; `symRunCmd` 7 |
| Fn.MergeInPlace.C9098.Leaves | 227 | 0.5 | 0 | 1 | 0 | 230 | 0.0 | 266 | `zesuAssembleCmd` 265; `R9098.leaf_0_2` 1; `R9098.leaf_690_0` 0 |
| Fn.SortBlock.C10553.Ip3LeavesC | 215 | 0.5 | 1 | 70 | 26 | 20 | 0.2 | 93 | `B10553.leaf_4684_0` 8; `B10553.leaf_4684_1` 5; `B10553.leaf_4774_1` 5 |
| Fn.SortBlock.C9057.NetLeaves8 | 213 | 0.6 | 1 | 56 | 7 | 17 | 0.9 | 60 | `B9057.leaf_710_0` 1; `B9057.leaf_788_1` 1; `B9057.leaf_750_1` 1 |
| Fn.SortBlock.C10553.Ip3LeavesD | 206 | 0.6 | 0 | 62 | 18 | 18 | 0.3 | 81 | `B10553.leaf_4ddc_3` 6; `B10553.leaf_4f94_2` 5; `B10553.leaf_4e58_1` 5 |
| Fn.SortBlock.C10553.QwRuns | 203 | 0.5 | 0 | – | – | 201 | 0.2 | 206 | `symRunCmd` 17; `symRunCmd` 14; `symRunCmd` 13 |
| Fn.SortBlock.C9057.QwRuns | 193 | 0.5 | 0 | – | – | 192 | 0.2 | 198 | `symRunCmd` 16; `symRunCmd` 15; `symRunCmd` 12 |
| Fn.SortBlock.C10553.Ip3LeavesE | 192 | 0.5 | 0 | 60 | 18 | 19 | 0.3 | 78 | `B10553.leaf_5384_0` 5; `B10553.leaf_54cc_2` 4; `B10553.leaf_5560_1` 4 |
| Fn.Alloc.FreeProof | 183 | 0.5 | 0 | 44 | 99 | 23 | 1.9 | 157 | `in` 142; `zesuAssembleCmd` 15; `guardMsgsCmd` 0 |
| Fn.DTF.LeavesGen | 180 | 0.5 | 40 | 110 | – | 33 | 0.0 | 114 | `DTF.leaf_28b0_0` 3; `DTF.leaf_1aa0_4` 1; `DTF.leaf_1aa0_3` 1 |
| Fn.Memset.Table | 178 | 0.5 | 0 | 0 | – | 178 | 0.0 | 233 | `table_words` 229; `fetch_jr` 0; `fetch_addi` 0 |
| Fn.SortBlock.C9057.NetLeaves7 | 173 | 0.5 | 0 | 38 | 5 | 10 | 0.7 | 47 | `B9057.leaf_1468_1` 1; `B9057.leaf_14bc_0` 1; `B9057.leaf_1468_2` 1 |
| Fn.SortBlock.C10553.Ip1LeavesB | 172 | 0.5 | 0 | 21 | 7 | 10 | 0.2 | 48 | `in B10553.leaf_3788_0` 6; `in B10553.leaf_39d8_0` 2; `in B10553.leaf_39d8_1` 2 |
| Fn.AeLessThan.Proof | 105 | 0.5 | 0 | 0 | 0 | 104 | 0.0 | 104 | `zesuAssembleCmd` 104; `post_snapshot` 0; `pre_nonvacuous` 0 |
| Fn.BaLessThan.Proof | 87 | 0.5 | 0 | 0 | 0 | 87 | 0.0 | 86 | `zesuAssembleCmd` 86; `post_snapshot` 0; `pre_nonvacuous` 0 |
| Fn.MergeInPlace.C7964.Leaves | 164 | 0.6 | 1 | 47 | 24 | 85 | 1.0 | 132 | `zesuAssembleCmd` 59; `R7964.leaf_148_1` 9; `R7964.leaf_148_0` 8 |
| Fn.Rotate.C10572.Proof | 61 | 0.5 | 0 | 0 | 0 | 60 | 0.0 | 59 | `post_snapshot` 59; `r10572_spec` 0; `r10572_sail` 0 |
| Fn.SortBlock.C10553.Proof | 83 | 0.6 | 0 | 0 | – | 64 | 0.0 | 74 | `in` 74; `cE_mem` 0; `b10553_spec` 0 |
| Fn.SszRoot.Model | 79 | 0.5 | 0 | 0 | 0 | 78 | 0.0 | 78 | `tableEntry_succ` 55; `tableEntry_present` 22; `tableEntry_zero` 0 |
| Fn.Interp.Lemmas | 105 | 0.5 | 0 | 0 | 0 | 105 | 0.0 | 105 | `tbl_present` 58; `in tgt_mem` 46; `lay_regionOk` 0 |

| heavy modules: DeclTime command kind / `--profile` tactic (lines ≥ 100 ms) | s | share |
|---|---|---|
| command: sym_run | 3,373 | 42.7% |
| command: theorem/def/… declarations | 1,785 | 22.6% |
| command: zesu_auto | 1,250 | 15.8% |
| command: zesu_assemble | 794 | 10.1% |
| command: in | 682 | 8.6% |
| tactic: omega | 811 |  |
| tactic: decide | 175 |  |
| tactic: simp | 135 |  |
| tactic: other: refine | 17 |  |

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

- `Fn.MergeInPlace.C9098.Leaves`: peak RSS 47.3 GiB (DeclTime run); the command running at the peak is `zesuAssembleCmd` (line 135), 265 s, which raised the peak by 43.9 GiB; import alone 3.3 GiB.
- `Fn.Memset.Table`: peak RSS 43.1 GiB (DeclTime run); the command running at the peak is `table_words` (line 12), 229 s, which raised the peak by 40.0 GiB; import alone 3.2 GiB.
- `Fn.AeLessThan.Proof`: peak RSS 28.2 GiB (DeclTime run); the command running at the peak is `zesuAssembleCmd` (line 18), 104 s, which raised the peak by 24.9 GiB; import alone 3.3 GiB.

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

(30 smaller function directories in `modules.json`.)

## S37.5 Dependency graph
885 modules, 3174 import edges inside the package (`graph.json`: imports and importers per module; cone size, cone CPU and cone critical path per module in `modules.json`). ZesuExec modules: median cone 20 modules; 26 modules have a cone of ≥ 500 modules. Names used: matched as words in importer sources (`git grep` level; a short name may overcount).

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
Each from the fully built profile tree (`.lake/build` restored from a snapshot and the edit reverted between scenarios; a `lake build` replay of 0.43-0.48 s confirmed the restore each time). Runner: `lakeprof record lake build` in one scope (`MemoryMax` below, no swap; slice `zesuworkloads.slice` at 180-200 GiB during these runs); if that scope was killed for memory, the wave build (`wavebuild.py` copy, budget 140 GiB, fence 140 GiB) finished the rebuild. "rebuilt" = ZesuExec modules Lake rebuilt (both phases). Peak = scope `memory.peak` (page cache included, so a run at its fence reads the fence).

Numbers per scenario: the summary table and `scenarios.json`. Scenarios not listed below ran as one plain `lake build` at a 140 GiB fence with nothing beside them.

| # | critical path s | how | fence GiB | overlapped |
|---|---|---|---|---|
| 1 | 2,561 | plain `lake build` | 160, lowered to 140 at ~400 s | lane 1, lane 2 |
| 2 | 2,415 | plain `lake build`; failed: `Test.Decode` (maximum recursion depth) | 140 | – |
| 3a | 2,453 | plain `lake build` | 140 | lane 2 |
| 3b | 2,118 (cone) | plain killed at 328 s after 297 modules, then 83 waves 5322 s | 140 | lane 2 |
| 4 | 2,119 (cone) | plain killed at 301 s after 299 modules, then 83 waves 5110 s | 140 | – |
| 5 | 460 | plain `lake build` | 112 | lane 1 |

- Critical path, largest modules (lakeprof of the plain run): 1: `Fn.SortBlock.C10553.Leaves` 1,501, `Fn.SortBlock.C10553.Ip3Runs` 684; 2: `Fn.SortBlock.C10553.Leaves` 1,397, `Fn.SortBlock.C10553.Ip3Runs` 670; 3a: `Fn.SortBlock.C10553.Leaves` 1,442, `Fn.SortBlock.C10553.Ip3Runs` 660; 3b: `Fn.SortBlock.C10553.NetRuns5` 114, `Fn.SortBlock.C10553.Runs` 89; 4: `Fn.SortBlock.C10553.NetRuns5` 110, `Fn.SortBlock.C10553.Runs` 83; 5: `Fn.DTF.Vc` 300, `Axioms` 49; 6: `Vc.LeafCheck` 2; 6b: `Fn.DTF.Vc` 299, `Fn.DTF.Runs` 210; 7: `Fn.SortBlock.C10553.Leaves` 1,317, `Fn.SortBlock.C10553.Ip3Runs` 631; 8: `Fn.S37Free.Proof` 3, `ZesuExec` 1.
- Early cutoff on this tree: scenario 6 changes a comment without moving any line, so `LeafCheck.olean` is unchanged and Lake replays its 126-module cone (1 module rebuilt). Every other edit (moved lines shift declaration ranges; a changed message changes compiled code) changes the `.olean` and rebuilds the whole cone.
- Overlap: lane 1/2 = the s33 `C9057` alone runs and the DeclTime pass (§ S37.4.3/4) ran at the same time in `zesuworkloads-s37lane.slice` (40 GiB, then 30 GiB) without the build lock.

## S37.7 Merge pipeline
### S37.7.1 Per-step timings
One run of each step on the built profile tree under the build lock, in this order (`pipeline.sh`; `make map` steps last); 2026-12-01, nothing else of this project running. peak = largest process of the step (GNU time).

| step | rc | wall s | user s | sys s | peak GiB |
|---|---|---|---|---|---|
| `lake_build_noop` | 0 | 0.45 | 0.4 | 0.1 | 0.81 |
| `verify_2_forbidden` | 0 | 0.16 | 0.1 | 0.2 | 0.01 |
| `verify_3_layering` | 0 | 0.00 | 0.0 | 0.0 | 0.01 |
| `verify_9_image` | 0 | 2.00 | 1.5 | 0.5 | 0.04 |
| `verify_fresh_build_exe` | 0 | 14.25 | 25.2 | 2.1 | 1.10 |
| `verify_fresh_run_exe` | 1 | 12.41 | 11.9 | 0.4 | 2.23 |
| `verify_zmap_check_cprofile` | 0 | 9.69 | 31.4 | 5.8 | 0.74 |
| `verify_sh_whole` | 1 | 8.45 | 29.8 | 6.4 | 0.74 |
| `imagecheck` | 0 | 2.46 | 1.2 | 0.7 | 0.78 |
| `zmap_test` | 0 | 110.99 | 104.0 | 9.2 | 0.95 |
| `map_static / map_names_gen / map_queue / map_varloc_build (each)` | 0 | 0.29 | 0.2 | 0.1 | 0.12 |
| `buildstat` | 143 | 281.93 | 2,910.3 | 502.4 | 26.40 |
| `buildstat_j8 (rerun, -j 8)` | 0 | 2,054.83 | 14,825.1 | 3,265.3 | 45.66 |
| `map_status_build` | 0 | 0.33 | 0.2 | 0.1 | 0.77 |
| `map_status_run` | 0 | 14.80 | 12.8 | 0.6 | 2.12 |
| `map_cost_backfill` | 0 | 1.50 | 1.1 | 0.2 | 0.06 |
| `map_merge` | 0 | 3.28 | 3.0 | 0.1 | 0.15 |
| `map_varloc_validate` | 0 | 11.04 | 7.4 | 3.6 | 0.36 |
| `map_site` | 0 | 23.78 | 19.9 | 3.9 | 0.47 |
| `map_costmodel` | 0 | 1.30 | 1.2 | 0.1 | 0.15 |
| `map_report` | 0 | 2.57 | 2.3 | 0.2 | 0.25 |
| `build_after_map` | 1 | 319.42 | 350.1 | 14.9 | 17.90 |

- `verify.sh` total 8.4 s here: forbidden, layering and image check are under 2 s each; its freshness item stopped at the mtime test in this tree; when it gets past it, it builds and runs `zesu-status` (14 + 12 s, rows above). `zmap check` takes 10 s; by item (cProfile cumulative): `metrics.py:go_check` 9.5 s, `snapcheck.py:failures` 4.9 s, `snapcheck.py:run` 4.8 s, `snapcheck.py:one` 4.8 s, `metrics.py:check` 3.9 s.
- rc 1 of freshness/`verify.sh`/`zmap check` on the profile tree: `map/map.json` is older than `status.json` (the profile tree is not the map's tree) and the profile tree's ledger has item 901 open for more than 24 hours.
- `buildstat.py` (16 `lake env lean` at a time over Fn/Compliance/Sail) was killed by the 140 GiB fence after 282 s; rerun at `-j 8` in the next row (571 modules, 0 failed, largest process 45.7 GiB; a 77 s DeclTime check of one module ran beside its last minutes).
- `make map`: `names gen` regenerates `Image/Names.lean` and `Test/AddrGen.lean`; the next `lake build +ZesuExec.Fn.Interp.Spec` fails: `Fn/Interp/Spec.lean:104:22: sym%: no entry interpreter.runDispatch__anon_13271.jt0 in the names table` (reproduced; 319 s spent rebuilding the importers of `Names` up to the error).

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
- Memory: 2026-11-30 runs at the 112 GiB slice cap (wave budget 100 GiB); 2026-12-01 scenario 5 at a 112 GiB fence, scenario 1 at 160 lowered to 140 GiB mid-run, all later scopes and the wave completion budget 140 GiB; second lane 40 then 30 GiB. Plain `lake build` first in each scenario; the wave build only after a memory kill.
- Dependency libraries one row each from wave-build durations. "Imports ZesuExec.Vc": all 19 `ZesuExec.Vc.*`. "A whole function": `Fn/TX/Proof`, `Fn/SortBlock/C10553/Proof`. perf without call graphs (paranoid 2).
- Per-command times from `DeclTime.lean` (trace.profiler names no declarations): frontend loop, async off, initializers enabled; five lane results whose commands took 0 s (imports rebuilt by a scenario at the time) rerun alone.
- Scenario edits: own-line comments for 1, 3a, 4; a same-line comment (6) and a message string (6b) in LeafCheck; scenario 2 adds the 32-instruction `HashMap([20]u8,…).deinit` via `gen_image.py`; 8 copies `Scratch/FreeProof` to `Fn/S37Free/Proof.lean` (namespace `Scratch.S37Free`) imported from the root.
- Pipeline: `imagecheck.py` with its fence minus its own `flock` (the run held the lock); `buildstat.py` killed at 140 GiB with 16 jobs, rerun at `-j 8`.

## After S38
Gate S38 (plan S38.9), measured 2026-12-02 18:31–19:43 UTC by S38Gate on `exec-spike` at `75cd50b0` (after S38.6), in the profile worktree detached at that commit. Method as the post-S38.2 re-measurement: `rm -rf .lake/build`, then `/usr/bin/time python3 tools/build.py --profile`; module wall, CPU and peak from `build.py`'s sampler (`map/build.json` rows of this commit), critical path from its lakeprof report. Differences: grant `--mem 90` (S38.2: 150 GiB), giving `N=6` (S38.2: 5); the CI clean build `ci-full8` (50 GiB grant) ran beside it from start to end; load 15.8 at the start (D-S38-gate-a). Scenarios: `build.py --profile --mem 90` from the fully built tree, edit reverted and the tree rebuilt between scenarios (D-S38-gate-e). Data: `map/buildprofile/75cd50b0/`.

| Measure | Target | Before S38 (S37) | After S38.2 | After S38 | met? |
|---|---|---|---|---|---|
| Clean full build, wall, within 150 GiB | ≤ 20 min | 89.6 min | 39.5 min (2,368 s) | 21.5 min (1,289 s; 1,231 jobs, `N=6` at 90 GiB, CPU 3.7 h) | no |
| Critical path | ≤ 6 min | 35.3 min | 8.3 min (497 s) | 5.6 min (336 s) | yes |
| Highest module peak | ≤ 8 GiB | 45.6 GiB | 24.1 GiB | 15.1 GiB (`SortBlock/C9057/Ip1Run/R8`) | no |
| Slowest module alone | ≤ 300 s | 1,486 s | 159 s | 118 s (`SortBlock/C9057/Ip1Run/R21`) | yes |
| Add one function: modules rebuilt outside it | ≤ 5 | 548 | – | 103 (and `Test.Decode` failed; cone 105) | no |
| Edit one leaf of `Fn/TX`: modules rebuilt outside `Fn/TX` | ≤ 5 | about 40 (54 in all) | – | 10 (20 in all) | no |
| Add a lemma to a family library: rebuilt outside the family | ≤ 5 | about 280 (297 in all) | – | 471 (508 in all) | no |
| `make map`: Lean files changed | 0 | 2 | – | 0 | yes |
| Branch ready to pushed, median | ≤ 15 min | hours | – | 239 min (35 branches); 123 min per merge (12 merges) | no |

Missed targets, measurement and modules responsible:
- *Clean build 21.5 min.* `build.py` runs `N` modules at once only if Lake's 1 GiB plus the `N` largest peaks fit the grant; at 90 GiB the ten modules above 8 GiB allow `N=6` (by this build's peaks, seven would need 96.6 GiB). Wall is CPU 3.7 h spread over 6 module slots plus each module's own threads; the scope peaked at 51.5 GiB. Not run at 150 GiB (D-S38-gate-a), so the number is for 90 GiB with a 50 GiB build beside it.
- *Peak 15.1 GiB.* Ten modules above 8 GiB: `SortBlock/C9057/Ip1Run/R8` 15.07, `R12` 14.96, `R23` 14.95, `R22` 14.95, `R21` 14.95, `SszRoot/Table` 11.23, `Interp/Lemmas` 9.46, `C9057/Ip1Run/R15` 9.18, `R13` 8.81, `C9057/IpRun/R2` 8.75. The `Ip1Run/R<k>` files are `sym_run` parts of S38.2 item 2 (R21, R22, R23 hold one `sym_run` each at 14.95 GiB, so one run alone is above 8 GiB; R8 holds six, R12 two).
- *Add one function: 103 outside.* `Image/All.lean` (`zesuImage`, imports every function's `Image.lean`) changes with every function added; its cone (108) holds the `Final.lean` files, `Fn/Common`, `Fn/GuestMain/Spec`, `Test/*` and their importers. `Image/Expected.lean` (decode table) and `Test/AddrGen.lean` change too. `Test/Decode` failed with "maximum recursion depth" (`Test/Decode.lean:49`), as in S37 scenario 2 (rule 26); `ZesuExec` was not reached.
- *TX leaf: 10 outside.* `Fn/TX/Leaves2` → `TX/Proof` → `TX/Final`, imported by `DTF/Final` and `Compliance/TX`; then `DTF/Sail`, `DTF/Axioms`, `Compliance/DTF`, `Compliance/DTFAgree`, `Axioms`, `Test/Vc`, `Test/Auto`, `ZesuExec`.
- *Family lemma: 471 outside.* `Fn/Rotate/Spec.lean` imports `Fn/Rotate/Model.lean`, which holds the definitions the contracts need and the lemmas together; `Rotate/Spec` is imported by `MergeInPlace/Spec`, `SortBlock/RotCuts`, `MemSwap/C9080/Final`, `AeLessThan/Final`, `BaLessThan/Final`, so the MergeInPlace and SortBlock trees rebuild (`build.py --cone`: 508; S37's `Model` cone was 297).
- *Ready to pushed 239 min.* Per branch: ready = committer time of its tip, pushed = first `origin/exec-spike` reflog push containing it (D-S38-gate-f; `merges.json`). The 25 `cv-*` branches waited 95–351 min for the `cv-all` integration (pushed 11:21 local); `s38-framework` 378 min (engine merge, whole-tree check); `s33` 264 min, `s38-hot1..4` 137–202 min. Fastest: the combined S34 merge 1.6 min, `s383` 9.5 min, `s38-globals` 22.8 min, `cv-sortblock` 26 min.

| scenario (from a fully built tree) | change | rebuilt | outside | wall s | scope peak GiB | critical path s | S37: rebuilt, wall s |
|---|---|---|---|---|---|---|---|
| 1 | comment line after the imports of `Image/All.lean` (`Image/Gen.lean` is gone; D-S38-gate-b) | 103 | 102 | 99 | 7.9 | 95 | 549, 2,566 |
| 2 | `HashMap([20]u8,…).deinit` added: `gen_image.sh`, `convert.json`, `zmap gen` (new `Fn/S38Hmd/Addr`, `Image`; D-S38-gate-c) | 105 + 1 failed | 103 | 102 | 8.2 | 98 | 548, 2,423 |
| 5 | `Fn/TX/Leaves2.lean` `common_keep`, +1 line (`skip`) | 20 | 10 | 95 | 2.1 | 92 | 54, 464 |
| 6b | error-message string in `Vc/LeafCheck.lean` | 48 | 47 | 100 | 2.5 | 95 | 127, 804 |
| 7 | lemma `SliceIs.refl_congr` added to `Fn/Rotate/Model.lean` | 508 | 471 | 997 | 53.0 | 321 | 297, 2,271 |
| 8 | new `Fn/S38Free/Proof.lean` (FS's leaves copied; D-S38-gate-d) + root import | 2 | 1 | 3.5 | 0.4 | 1.4 | 2, 5 |

Statements and axioms (`hashes.json`, `axiom_guards.json`):
- `lake exe zesu-status` (run by `make map` in the built tree; `map/status.json` regenerated byte-identical) against `d17d0b56`'s `map/status.json`: of the 31 functions with an end theorem there, `spec` differs for 31, `pre` for 23, `post` for 7. All of it happens at `78d8b3ee`, the S38.1 merge of the combined S34 branch (S34's machine model: compressed decoding, `next`, `Configured.misa`; `STATEMENTS.md` § S34); the hash covers every package definition a statement uses. From `78d8b3ee` to `75cd50b0`: 0 of 35 functions changed in `spec`, `pre` or `post`; `cuts`/`callees` changed with the conversion (D-S38-gate-g).
- `#guard_msgs` axiom guards: 162 theorems guarded at `d17d0b56`, all 162 present at `75cd50b0` with identical text (143 moved into `Fn/<F>/Axioms.lean`), 51 new; the clean build checks every guard.

Cost per step (`zmap cost agents`, session dollars after the baseline $3,058.80, reached 2026-12-01 15:20:56 UTC; coordinator split by the time windows of the steps; `cost_steps.json`; D-S38-gate-h):

| step | agents | $ |
|---|---|---|
| S38.1 land what is built | coordinator | 5.30 |
| S38.2 hot spots | S38Auto 18.20, S38Assemble 14.40, S38SymRun 10.44, S38Tables 8.33 | 51.37 |
| S38.3 build tool | S38Build | 8.84 |
| coordinator during S38.2, S38.3, S38.8 (merges, `ci_full.sh`) | coordinator | 10.74 |
| S38.4 framework | S38Frame 28.97, S38FrameF1 24.06, coordinator 3.19 | 56.22 |
| S38.5 conversion | 28 `Cv*` agents 232.69 (largest CvSortBlock 18.98, CvMIP 18.88, CvTX 16.94), coordinator 21.19 | 253.88 |
| S38.6 old globals | S38Globals 9.29, coordinator 0.33 | 9.62 |
| S38.7 probes | S38ProbeMod 12.65, S38ProbeTc 11.79 | 24.44 |
| S38.8 policies | coordinator only (row above) | – |
| gate | S38Gate 8.18, coordinator 0.77 | 8.95 |
| **S38** | | **429.36** |
| outside S38 after the baseline | S34BadResume | 18.70 |

Revision-4 spend by `zmap cost agents`: $3,506.88 at this writing, above rule 21's $3,500 checkpoint. The probes' ledger lines (`probes/ledger-probe-{mod,tc}.jsonl`) are appended to `map/ledger.jsonl`, so their dollars count as in items.
