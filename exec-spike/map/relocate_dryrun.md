# `zmap relocate` report (programme plan S31 step 4)

Files changed: 326.

## Literals by rule

- #guard_msgs expected output (unchanged): 26
- allowed (platform literal in Platform.lean, or no address): 14
- code: addr% (plan namespace): 9396
- code: addr% (registered namespace): 74
- code: plat% (platform constant): 542
- code: sym% (data name): 169
- comment: addr% (plan namespace): 1301
- comment: addr% (registered namespace): 5
- comment: plat% (platform constant): 128
- comment: sym% (data name): 39
- imports added: import ZesuExec.Image.Names: 295
- imports added: import ZesuExec.Platform: 43
- unclassified (unchanged): 1

## Item names renamed

- call_<pc>: 1
- cut_<pc>: 1706
- leaf_<pc>: 2529
- run_<pc>: 1276
- left (pc in no function): 0

## Namespaces registered (26)

- `_RINvNtCs9sX5DrS8I8v_4core9panicking13assert_failedjjEB4_` -> `core.panicking.assert_failed`
- `_RNvNtCs9sX5DrS8I8v_4core9panicking18panic_bounds_check` -> `core.panicking.panic_bounds_check`
- `_RNvNtCs9sX5DrS8I8v_4core9panicking18panic_nounwind_fmt` -> `core.panicking.panic_nounwind_fmt`
- `_RNvNtNtCs81YyRlSEfKv_17compiler_builtins3int19specialized_div_rem12u128_div_rem` -> `compiler_builtins.int.specialized_div_rem.u128_div_rem`
- `_RNvNtNtNtNtCs1r1jF4enR2T_6ziskos7zisklib3lib9bls12_3815twist26scalar_mul_twist_bls12_381` -> `ziskos.zisklib.lib.bls12_381.twist.scalar_mul_twist_bls12_381`
- `_RNvNtNtNtNtCs1r1jF4enR2T_6ziskos7zisklib3lib9secp256k13glv24glv_scalar_mul_secp256k1` -> `ziskos.zisklib.lib.secp256k1.glv.glv_scalar_mul_secp256k1`
- `_RNvNtNtNtNtCs1r1jF4enR2T_6ziskos7zisklib3lib9secp256k15field17sqrt_fp_secp256k1` -> `ziskos.zisklib.lib.secp256k1.field.sqrt_fp_secp256k1`
- `_zisk_main` -> `_zisk_main`
- `array_list.Aligned(bal.BalEntry,null).toOwnedSlice` -> `array_list.Aligned(bal.BalEntry,null).toOwnedSlice`
- `builder.buildNode__anon_4877` -> `builder.buildNode__anon_4877`
- `journal.JournalInner.loadAccountMutOptionalCode__anon_3183` -> `journal.JournalInner.loadAccountMutOptionalCode__anon_3183`
- `main` -> `main`
- `main.WitnessDatabase.codeByHash` -> `main.WitnessDatabase.codeByHash`
- `main.executeBlockStateless` -> `main.executeBlockStateless`
- `mainnet_builder.ExecuteEvm.execute__anon_3724` -> `mainnet_builder.ExecuteEvm.execute__anon_3724`
- `mainnet_builder.executeIterative` -> `mainnet_builder.executeIterative`
- `memcpy` -> `memcpy`
- `rlp_encode.encodeBytes` -> `rlp_encode.encodeBytes`
- `rlp_encode.encodeU128` -> `rlp_encode.encodeU128`
- `root.guestMain` -> `root.guestMain`
- `transition.BaTracker.computeHash__anon_5051` -> `transition.BaTracker.computeHash__anon_5051`
- `transition.transitionWithContext__anon_2321` -> `transition.transitionWithContext__anon_2321`
- `write_output` -> `write_output`
- `zkvm_bls12_map_fp_to_g1` -> `zkvm_bls12_map_fp_to_g1`
- `zkvm_ripemd160` -> `zkvm_ripemd160`
- `zkvm_secp256k1_ecrecover` -> `zkvm_secp256k1_ecrecover`

## Unclassified literals (1)

- nothing names it: 1

- ZesuExec/Fn/F2/Vc.lean:127: `0x80200000` (nothing names it): `have ha : a < 0x80200000 := by`

## Sample of 30 rewrites

- ZesuExec/Fn/AeLessThan/Leaves.lean:81: `0x80074ad8` -> `addr% Ae + 0x158` (code: addr% (plan namespace))
- ZesuExec/Fn/BaLessThan/Leaves.lean:110: `0x8007cfdc` -> `addr% L5392 + 0x220` (code: addr% (plan namespace))
- ZesuExec/Fn/DTF/AuthOwn.lean:166: `0x800022e4` -> `addr% DTF + 0x1dd8` (code: addr% (plan namespace))
- ZesuExec/Fn/DTF/Cuts.lean:1106: `0x80000db0` -> `addr% DTF + 0x8a4` (code: addr% (plan namespace))
- ZesuExec/Fn/DTF/LeavesGen.lean:35: `0x800005dc` -> `addr% DTF + 0xd0` (code: addr% (plan namespace))
- ZesuExec/Fn/DTF/LeavesGen.lean:423: `0x800013c8` -> `addr% DTF + 0xebc` (code: addr% (plan namespace))
- ZesuExec/Fn/DTF/LeavesGen.lean:811: `0x80002f90` -> `addr% DTF + 0x2a84` (code: addr% (plan namespace))
- ZesuExec/Fn/DTF/Runs.lean:77: `0x800013fc` -> `addr% DTF + 0xef0` (code: addr% (plan namespace))
- ZesuExec/Fn/DTF/Vc.lean:98: `0x800019dc` -> `addr% DTF + 0x14d0` (code: addr% (plan namespace))
- ZesuExec/Fn/F3/Spec.lean:100: `0xa0003000` -> `plat% ramAddr + 0x3000` (code: plat% (platform constant))
- ZesuExec/Fn/MergeInPlace/C10916/Leaves.lean:1162: `0x8008aab0` -> `addr% R10916 + 0x844` (code: addr% (plan namespace))
- ZesuExec/Fn/MergeInPlace/C9098/Runs.lean:33: `0x8007460c` -> `addr% R9098 + 0x4a0` (code: addr% (plan namespace))
- ZesuExec/Fn/Sha256/Tail.lean:115: `0x800ea29c` -> `addr% zkvm_sha256 + 0x11c` (code: addr% (plan namespace))
- ZesuExec/Fn/SortBlock/C10553/Ip3FormsB.lean:691: `0x8007b114` -> `addr% B10553 + 0x4244` (code: addr% (plan namespace))
- ZesuExec/Fn/SortBlock/C10553/Ip3Runs.lean:78: `0x8007ba10` -> `addr% B10553 + 0x4b40` (code: addr% (plan namespace))
- ZesuExec/Fn/SortBlock/C10553/NetLeaves4.lean:286: `0x80077e1c` -> `addr% B10553 + 0xf4c` (code: addr% (plan namespace))
- ZesuExec/Fn/SortBlock/C10553/NetLeaves7.lean:1557: `0x80077d24` -> `addr% B10553 + 0xe54` (code: addr% (plan namespace))
- ZesuExec/Fn/SortBlock/C10553/NetVc.lean:64: `0x80077218` -> `addr% B10553 + 0x348` (code: addr% (plan namespace))
- ZesuExec/Fn/SortBlock/C10553/NonVac.lean:72: `0x80000000` -> `addr% TX` (code: addr% (plan namespace))
- ZesuExec/Fn/SortBlock/C10553/QwLeavesA.lean:9: `0x80079420` -> `B10553+0x2550` (comment: addr% (plan namespace))
- ZesuExec/Fn/SortBlock/C10553/RunAliases.lean:555: `0x80078720` -> `addr% B10553 + 0x1850` (code: addr% (plan namespace))
- ZesuExec/Fn/SortBlock/C10553/Runs.lean:48: `0x800778f8` -> `addr% B10553 + 0xa28` (code: addr% (plan namespace))
- ZesuExec/Fn/SortBlock/C10553/Runs.lean:96: `0x8007c76c` -> `addr% B10553 + 0x589c` (code: addr% (plan namespace))
- ZesuExec/Fn/SortBlock/C9057/Ip1Leaves3.lean:8: `0x8006ede8` -> `B9057+0x3590` (comment: addr% (plan namespace))
- ZesuExec/Fn/SortBlock/C9057/LvLeaves.lean:199: `0x8006d218` -> `B9057+0x19c0` (comment: addr% (plan namespace))
- ZesuExec/Fn/SortBlock/C9057/NetLeaves7.lean:2886: `0x8006cef8` -> `addr% B9057 + 0x16a0` (code: addr% (plan namespace))
- ZesuExec/Fn/SortBlock/C9057/NetVc6.lean:98: `0x8006ca88` -> `addr% B9057 + 0x1230` (code: addr% (plan namespace))
- ZesuExec/Fn/SortBlock/C9057/QwForms.lean:286: `0x8006d4c8` -> `addr% B9057 + 0x1c70` (code: addr% (plan namespace))
- ZesuExec/Fn/SortBlock/C9057/Runs.lean:73: `0x8006d5d4` -> `addr% B9057 + 0x1d7c` (code: addr% (plan namespace))
- ZesuExec/Fn/TX/Grow.lean:1418: `0x8000025c` -> `addr% TX + 0x25c` (code: addr% (plan namespace))
