import ZesuExec.Fn.DTF.Cuts
import ZesuExec.Image.Names

/-!
# DTF plan and automation (programme plan S7 step 3)

`zesu_plan DTF`, the run equations under the names `zesu_assemble` takes (`DTF.run_<pc>`, the
`sym_run` theorems of `Runs.lean`; without them the kernel would re-evaluate all 161 runs in
`DTF.reach_from`), and `zesu_auto DTF`. Hand-written items are in `Leaves.lean`, the assembly in
`Reach.lean`.
-/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym ZesuExec.Vc

zesu_plan DTF := vcPlan

theorem DTF.run_0 : run zesuImage cutPcs 300 addr% DTF (stateAt addr% DTF) = some run_0_leaves := _root_.ZesuExec.Fn.DTF.run_0
theorem DTF.run_68 : run zesuImage cutPcs 300 addr% DTF + 0x68 (stateAt addr% DTF + 0x68) = some run_68_leaves := _root_.ZesuExec.Fn.DTF.run_68
theorem DTF.run_7c : run zesuImage cutPcs 300 addr% DTF + 0x7c (stateAt addr% DTF + 0x7c) = some run_7c_leaves := _root_.ZesuExec.Fn.DTF.run_7c
theorem DTF.run_90 : run zesuImage cutPcs 300 addr% DTF + 0x90 (stateAt addr% DTF + 0x90) = some run_90_leaves := _root_.ZesuExec.Fn.DTF.run_90
theorem DTF.run_d0 : run zesuImage cutPcs 300 addr% DTF + 0xd0 (stateAt addr% DTF + 0xd0) = some run_d0_leaves := _root_.ZesuExec.Fn.DTF.run_d0
theorem DTF.run_e4 : run zesuImage cutPcs 300 addr% DTF + 0xe4 (stateAt addr% DTF + 0xe4) = some run_e4_leaves := _root_.ZesuExec.Fn.DTF.run_e4
theorem DTF.run_128 : run zesuImage cutPcs 300 addr% DTF + 0x128 (stateAt addr% DTF + 0x128) = some run_128_leaves := _root_.ZesuExec.Fn.DTF.run_128
theorem DTF.run_150 : run zesuImage cutPcs 300 addr% DTF + 0x150 (stateAt addr% DTF + 0x150) = some run_150_leaves := _root_.ZesuExec.Fn.DTF.run_150
theorem DTF.run_190 : run zesuImage cutPcs 300 addr% DTF + 0x190 (stateAt addr% DTF + 0x190) = some run_190_leaves := _root_.ZesuExec.Fn.DTF.run_190
theorem DTF.run_1a4 : run zesuImage cutPcs 300 addr% DTF + 0x1a4 (stateAt addr% DTF + 0x1a4) = some run_1a4_leaves := _root_.ZesuExec.Fn.DTF.run_1a4
theorem DTF.run_1e8 : run zesuImage cutPcs 300 addr% DTF + 0x1e8 (stateAt addr% DTF + 0x1e8) = some run_1e8_leaves := _root_.ZesuExec.Fn.DTF.run_1e8
theorem DTF.run_210 : run zesuImage cutPcs 300 addr% DTF + 0x210 (stateAt addr% DTF + 0x210) = some run_210_leaves := _root_.ZesuExec.Fn.DTF.run_210
theorem DTF.run_250 : run zesuImage cutPcs 300 addr% DTF + 0x250 (stateAt addr% DTF + 0x250) = some run_250_leaves := _root_.ZesuExec.Fn.DTF.run_250
theorem DTF.run_264 : run zesuImage cutPcs 300 addr% DTF + 0x264 (stateAt addr% DTF + 0x264) = some run_264_leaves := _root_.ZesuExec.Fn.DTF.run_264
theorem DTF.run_2a8 : run zesuImage cutPcs 300 addr% DTF + 0x2a8 (stateAt addr% DTF + 0x2a8) = some run_2a8_leaves := _root_.ZesuExec.Fn.DTF.run_2a8
theorem DTF.run_2d0 : run zesuImage cutPcs 300 addr% DTF + 0x2d0 (stateAt addr% DTF + 0x2d0) = some run_2d0_leaves := _root_.ZesuExec.Fn.DTF.run_2d0
theorem DTF.run_310 : run zesuImage cutPcs 300 addr% DTF + 0x310 (stateAt addr% DTF + 0x310) = some run_310_leaves := _root_.ZesuExec.Fn.DTF.run_310
theorem DTF.run_324 : run zesuImage cutPcs 300 addr% DTF + 0x324 (stateAt addr% DTF + 0x324) = some run_324_leaves := _root_.ZesuExec.Fn.DTF.run_324
theorem DTF.run_368 : run zesuImage cutPcs 300 addr% DTF + 0x368 (stateAt addr% DTF + 0x368) = some run_368_leaves := _root_.ZesuExec.Fn.DTF.run_368
theorem DTF.run_390 : run zesuImage cutPcs 300 addr% DTF + 0x390 (stateAt addr% DTF + 0x390) = some run_390_leaves := _root_.ZesuExec.Fn.DTF.run_390
theorem DTF.run_3dc : run zesuImage cutPcs 300 addr% DTF + 0x3dc (stateAt addr% DTF + 0x3dc) = some run_3dc_leaves := _root_.ZesuExec.Fn.DTF.run_3dc
theorem DTF.run_404 : run zesuImage cutPcs 300 addr% DTF + 0x404 (stateAt addr% DTF + 0x404) = some run_404_leaves := _root_.ZesuExec.Fn.DTF.run_404
theorem DTF.run_454 : run zesuImage cutPcs 300 addr% DTF + 0x454 (stateAt addr% DTF + 0x454) = some run_454_leaves := _root_.ZesuExec.Fn.DTF.run_454
theorem DTF.run_488 : run zesuImage cutPcs 300 addr% DTF + 0x488 (stateAt addr% DTF + 0x488) = some run_488_leaves := _root_.ZesuExec.Fn.DTF.run_488
theorem DTF.run_4cc : run zesuImage cutPcs 300 addr% DTF + 0x4cc (stateAt addr% DTF + 0x4cc) = some run_4cc_leaves := _root_.ZesuExec.Fn.DTF.run_4cc
theorem DTF.run_4f4 : run zesuImage cutPcs 300 addr% DTF + 0x4f4 (stateAt addr% DTF + 0x4f4) = some run_4f4_leaves := _root_.ZesuExec.Fn.DTF.run_4f4
theorem DTF.run_53c : run zesuImage cutPcs 300 addr% DTF + 0x53c (stateAt addr% DTF + 0x53c) = some run_53c_leaves := _root_.ZesuExec.Fn.DTF.run_53c
theorem DTF.run_564 : run zesuImage cutPcs 300 addr% DTF + 0x564 (stateAt addr% DTF + 0x564) = some run_564_leaves := _root_.ZesuExec.Fn.DTF.run_564
theorem DTF.run_5b8 : run zesuImage cutPcs 300 addr% DTF + 0x5b8 (stateAt addr% DTF + 0x5b8) = some run_5b8_leaves := _root_.ZesuExec.Fn.DTF.run_5b8
theorem DTF.run_5ec : run zesuImage cutPcs 300 addr% DTF + 0x5ec (stateAt addr% DTF + 0x5ec) = some run_5ec_leaves := _root_.ZesuExec.Fn.DTF.run_5ec
theorem DTF.run_640 : run zesuImage cutPcs 300 addr% DTF + 0x640 (stateAt addr% DTF + 0x640) = some run_640_leaves := _root_.ZesuExec.Fn.DTF.run_640
theorem DTF.run_674 : run zesuImage cutPcs 300 addr% DTF + 0x674 (stateAt addr% DTF + 0x674) = some run_674_leaves := _root_.ZesuExec.Fn.DTF.run_674
theorem DTF.run_6b8 : run zesuImage cutPcs 300 addr% DTF + 0x6b8 (stateAt addr% DTF + 0x6b8) = some run_6b8_leaves := _root_.ZesuExec.Fn.DTF.run_6b8
theorem DTF.run_6e0 : run zesuImage cutPcs 300 addr% DTF + 0x6e0 (stateAt addr% DTF + 0x6e0) = some run_6e0_leaves := _root_.ZesuExec.Fn.DTF.run_6e0
theorem DTF.run_728 : run zesuImage cutPcs 300 addr% DTF + 0x728 (stateAt addr% DTF + 0x728) = some run_728_leaves := _root_.ZesuExec.Fn.DTF.run_728
theorem DTF.run_750 : run zesuImage cutPcs 300 addr% DTF + 0x750 (stateAt addr% DTF + 0x750) = some run_750_leaves := _root_.ZesuExec.Fn.DTF.run_750
theorem DTF.run_7a4 : run zesuImage cutPcs 300 addr% DTF + 0x7a4 (stateAt addr% DTF + 0x7a4) = some run_7a4_leaves := _root_.ZesuExec.Fn.DTF.run_7a4
theorem DTF.run_7d8 : run zesuImage cutPcs 300 addr% DTF + 0x7d8 (stateAt addr% DTF + 0x7d8) = some run_7d8_leaves := _root_.ZesuExec.Fn.DTF.run_7d8
theorem DTF.run_82c : run zesuImage cutPcs 300 addr% DTF + 0x82c (stateAt addr% DTF + 0x82c) = some run_82c_leaves := _root_.ZesuExec.Fn.DTF.run_82c
theorem DTF.run_860 : run zesuImage cutPcs 300 addr% DTF + 0x860 (stateAt addr% DTF + 0x860) = some run_860_leaves := _root_.ZesuExec.Fn.DTF.run_860
theorem DTF.run_8a4 : run zesuImage cutPcs 300 addr% DTF + 0x8a4 (stateAt addr% DTF + 0x8a4) = some run_8a4_leaves := _root_.ZesuExec.Fn.DTF.run_8a4
theorem DTF.run_8cc : run zesuImage cutPcs 300 addr% DTF + 0x8cc (stateAt addr% DTF + 0x8cc) = some run_8cc_leaves := _root_.ZesuExec.Fn.DTF.run_8cc
theorem DTF.run_914 : run zesuImage cutPcs 300 addr% DTF + 0x914 (stateAt addr% DTF + 0x914) = some run_914_leaves := _root_.ZesuExec.Fn.DTF.run_914
theorem DTF.run_93c : run zesuImage cutPcs 300 addr% DTF + 0x93c (stateAt addr% DTF + 0x93c) = some run_93c_leaves := _root_.ZesuExec.Fn.DTF.run_93c
theorem DTF.run_990 : run zesuImage cutPcs 300 addr% DTF + 0x990 (stateAt addr% DTF + 0x990) = some run_990_leaves := _root_.ZesuExec.Fn.DTF.run_990
theorem DTF.run_9c4 : run zesuImage cutPcs 300 addr% DTF + 0x9c4 (stateAt addr% DTF + 0x9c4) = some run_9c4_leaves := _root_.ZesuExec.Fn.DTF.run_9c4
theorem DTF.run_a18 : run zesuImage cutPcs 300 addr% DTF + 0xa18 (stateAt addr% DTF + 0xa18) = some run_a18_leaves := _root_.ZesuExec.Fn.DTF.run_a18
theorem DTF.run_a4c : run zesuImage cutPcs 300 addr% DTF + 0xa4c (stateAt addr% DTF + 0xa4c) = some run_a4c_leaves := _root_.ZesuExec.Fn.DTF.run_a4c
theorem DTF.run_a90 : run zesuImage cutPcs 300 addr% DTF + 0xa90 (stateAt addr% DTF + 0xa90) = some run_a90_leaves := _root_.ZesuExec.Fn.DTF.run_a90
theorem DTF.run_ab8 : run zesuImage cutPcs 300 addr% DTF + 0xab8 (stateAt addr% DTF + 0xab8) = some run_ab8_leaves := _root_.ZesuExec.Fn.DTF.run_ab8
theorem DTF.run_b00 : run zesuImage cutPcs 300 addr% DTF + 0xb00 (stateAt addr% DTF + 0xb00) = some run_b00_leaves := _root_.ZesuExec.Fn.DTF.run_b00
theorem DTF.run_b28 : run zesuImage cutPcs 300 addr% DTF + 0xb28 (stateAt addr% DTF + 0xb28) = some run_b28_leaves := _root_.ZesuExec.Fn.DTF.run_b28
theorem DTF.run_b78 : run zesuImage cutPcs 300 addr% DTF + 0xb78 (stateAt addr% DTF + 0xb78) = some run_b78_leaves := _root_.ZesuExec.Fn.DTF.run_b78
theorem DTF.run_bac : run zesuImage cutPcs 300 addr% DTF + 0xbac (stateAt addr% DTF + 0xbac) = some run_bac_leaves := _root_.ZesuExec.Fn.DTF.run_bac
theorem DTF.run_bf0 : run zesuImage cutPcs 300 addr% DTF + 0xbf0 (stateAt addr% DTF + 0xbf0) = some run_bf0_leaves := _root_.ZesuExec.Fn.DTF.run_bf0
theorem DTF.run_c18 : run zesuImage cutPcs 300 addr% DTF + 0xc18 (stateAt addr% DTF + 0xc18) = some run_c18_leaves := _root_.ZesuExec.Fn.DTF.run_c18
theorem DTF.run_ca8 : run zesuImage cutPcs 300 addr% DTF + 0xca8 (stateAt addr% DTF + 0xca8) = some run_ca8_leaves := _root_.ZesuExec.Fn.DTF.run_ca8
theorem DTF.run_ce4 : run zesuImage cutPcs 300 addr% DTF + 0xce4 (stateAt addr% DTF + 0xce4) = some run_ce4_leaves := _root_.ZesuExec.Fn.DTF.run_ce4
theorem DTF.run_cec : run zesuImage cutPcs 300 addr% DTF + 0xcec (stateAt addr% DTF + 0xcec) = some run_cec_leaves := _root_.ZesuExec.Fn.DTF.run_cec
theorem DTF.run_d48 : run zesuImage cutPcs 300 addr% DTF + 0xd48 (stateAt addr% DTF + 0xd48) = some run_d48_leaves := _root_.ZesuExec.Fn.DTF.run_d48
theorem DTF.run_de4 : run zesuImage cutPcs 300 addr% DTF + 0xde4 (stateAt addr% DTF + 0xde4) = some run_de4_leaves := _root_.ZesuExec.Fn.DTF.run_de4
theorem DTF.run_e40 : run zesuImage cutPcs 300 addr% DTF + 0xe40 (stateAt addr% DTF + 0xe40) = some run_e40_leaves := _root_.ZesuExec.Fn.DTF.run_e40
theorem DTF.run_ebc : run zesuImage cutPcs 300 addr% DTF + 0xebc (stateAt addr% DTF + 0xebc) = some run_ebc_leaves := _root_.ZesuExec.Fn.DTF.run_ebc
theorem DTF.run_ef0 : run zesuImage cutPcs 300 addr% DTF + 0xef0 (stateAt addr% DTF + 0xef0) = some run_ef0_leaves := _root_.ZesuExec.Fn.DTF.run_ef0
theorem DTF.run_ef4 : run zesuImage cutPcs 300 addr% DTF + 0xef4 (stateAt addr% DTF + 0xef4) = some run_ef4_leaves := _root_.ZesuExec.Fn.DTF.run_ef4
theorem DTF.run_f5c : run zesuImage cutPcs 300 addr% DTF + 0xf5c (stateAt addr% DTF + 0xf5c) = some run_f5c_leaves := _root_.ZesuExec.Fn.DTF.run_f5c
theorem DTF.run_fb0 : run zesuImage cutPcs 300 addr% DTF + 0xfb0 (stateAt addr% DTF + 0xfb0) = some run_fb0_leaves := _root_.ZesuExec.Fn.DTF.run_fb0
theorem DTF.run_1050 : run zesuImage cutPcs 300 addr% DTF + 0x1050 (stateAt addr% DTF + 0x1050) = some run_1050_leaves := _root_.ZesuExec.Fn.DTF.run_1050
theorem DTF.run_10a4 : run zesuImage cutPcs 300 addr% DTF + 0x10a4 (stateAt addr% DTF + 0x10a4) = some run_10a4_leaves := _root_.ZesuExec.Fn.DTF.run_10a4
theorem DTF.run_1144 : run zesuImage cutPcs 300 addr% DTF + 0x1144 (stateAt addr% DTF + 0x1144) = some run_1144_leaves := _root_.ZesuExec.Fn.DTF.run_1144
theorem DTF.run_1198 : run zesuImage cutPcs 300 addr% DTF + 0x1198 (stateAt addr% DTF + 0x1198) = some run_1198_leaves := _root_.ZesuExec.Fn.DTF.run_1198
theorem DTF.run_11fc : run zesuImage cutPcs 300 addr% DTF + 0x11fc (stateAt addr% DTF + 0x11fc) = some run_11fc_leaves := _root_.ZesuExec.Fn.DTF.run_11fc
theorem DTF.run_123c : run zesuImage cutPcs 300 addr% DTF + 0x123c (stateAt addr% DTF + 0x123c) = some run_123c_leaves := _root_.ZesuExec.Fn.DTF.run_123c
theorem DTF.run_1294 : run zesuImage cutPcs 300 addr% DTF + 0x1294 (stateAt addr% DTF + 0x1294) = some run_1294_leaves := _root_.ZesuExec.Fn.DTF.run_1294
theorem DTF.run_12b8 : run zesuImage cutPcs 300 addr% DTF + 0x12b8 (stateAt addr% DTF + 0x12b8) = some run_12b8_leaves := _root_.ZesuExec.Fn.DTF.run_12b8
theorem DTF.run_12cc : run zesuImage cutPcs 300 addr% DTF + 0x12cc (stateAt addr% DTF + 0x12cc) = some run_12cc_leaves := _root_.ZesuExec.Fn.DTF.run_12cc
theorem DTF.run_131c : run zesuImage cutPcs 300 addr% DTF + 0x131c (stateAt addr% DTF + 0x131c) = some run_131c_leaves := _root_.ZesuExec.Fn.DTF.run_131c
theorem DTF.run_1398 : run zesuImage cutPcs 300 addr% DTF + 0x1398 (stateAt addr% DTF + 0x1398) = some run_1398_leaves := _root_.ZesuExec.Fn.DTF.run_1398
theorem DTF.run_13f0 : run zesuImage cutPcs 300 addr% DTF + 0x13f0 (stateAt addr% DTF + 0x13f0) = some run_13f0_leaves := _root_.ZesuExec.Fn.DTF.run_13f0
theorem DTF.run_1434 : run zesuImage cutPcs 300 addr% DTF + 0x1434 (stateAt addr% DTF + 0x1434) = some run_1434_leaves := _root_.ZesuExec.Fn.DTF.run_1434
theorem DTF.run_148c : run zesuImage cutPcs 300 addr% DTF + 0x148c (stateAt addr% DTF + 0x148c) = some run_148c_leaves := _root_.ZesuExec.Fn.DTF.run_148c
theorem DTF.run_14d0 : run zesuImage cutPcs 300 addr% DTF + 0x14d0 (stateAt addr% DTF + 0x14d0) = some run_14d0_leaves := _root_.ZesuExec.Fn.DTF.run_14d0
theorem DTF.run_1528 : run zesuImage cutPcs 300 addr% DTF + 0x1528 (stateAt addr% DTF + 0x1528) = some run_1528_leaves := _root_.ZesuExec.Fn.DTF.run_1528
theorem DTF.run_1550 : run zesuImage cutPcs 300 addr% DTF + 0x1550 (stateAt addr% DTF + 0x1550) = some run_1550_leaves := _root_.ZesuExec.Fn.DTF.run_1550
theorem DTF.run_1564 : run zesuImage cutPcs 300 addr% DTF + 0x1564 (stateAt addr% DTF + 0x1564) = some run_1564_leaves := _root_.ZesuExec.Fn.DTF.run_1564
theorem DTF.run_1598 : run zesuImage cutPcs 300 addr% DTF + 0x1598 (stateAt addr% DTF + 0x1598) = some run_1598_leaves := _root_.ZesuExec.Fn.DTF.run_1598
theorem DTF.run_15dc : run zesuImage cutPcs 300 addr% DTF + 0x15dc (stateAt addr% DTF + 0x15dc) = some run_15dc_leaves := _root_.ZesuExec.Fn.DTF.run_15dc
theorem DTF.run_1604 : run zesuImage cutPcs 300 addr% DTF + 0x1604 (stateAt addr% DTF + 0x1604) = some run_1604_leaves := _root_.ZesuExec.Fn.DTF.run_1604
theorem DTF.run_1654 : run zesuImage cutPcs 300 addr% DTF + 0x1654 (stateAt addr% DTF + 0x1654) = some run_1654_leaves := _root_.ZesuExec.Fn.DTF.run_1654
theorem DTF.run_16c0 : run zesuImage cutPcs 300 addr% DTF + 0x16c0 (stateAt addr% DTF + 0x16c0) = some run_16c0_leaves := _root_.ZesuExec.Fn.DTF.run_16c0
theorem DTF.run_1718 : run zesuImage cutPcs 300 addr% DTF + 0x1718 (stateAt addr% DTF + 0x1718) = some run_1718_leaves := _root_.ZesuExec.Fn.DTF.run_1718
theorem DTF.run_1778 : run zesuImage cutPcs 300 addr% DTF + 0x1778 (stateAt addr% DTF + 0x1778) = some run_1778_leaves := _root_.ZesuExec.Fn.DTF.run_1778
theorem DTF.run_178c : run zesuImage cutPcs 300 addr% DTF + 0x178c (stateAt addr% DTF + 0x178c) = some run_178c_leaves := _root_.ZesuExec.Fn.DTF.run_178c
theorem DTF.run_17c0 : run zesuImage cutPcs 300 addr% DTF + 0x17c0 (stateAt addr% DTF + 0x17c0) = some run_17c0_leaves := _root_.ZesuExec.Fn.DTF.run_17c0
theorem DTF.run_1834 : run zesuImage cutPcs 300 addr% DTF + 0x1834 (stateAt addr% DTF + 0x1834) = some run_1834_leaves := _root_.ZesuExec.Fn.DTF.run_1834
theorem DTF.run_1848 : run zesuImage cutPcs 300 addr% DTF + 0x1848 (stateAt addr% DTF + 0x1848) = some run_1848_leaves := _root_.ZesuExec.Fn.DTF.run_1848
theorem DTF.run_187c : run zesuImage cutPcs 300 addr% DTF + 0x187c (stateAt addr% DTF + 0x187c) = some run_187c_leaves := _root_.ZesuExec.Fn.DTF.run_187c
theorem DTF.run_18c0 : run zesuImage cutPcs 300 addr% DTF + 0x18c0 (stateAt addr% DTF + 0x18c0) = some run_18c0_leaves := _root_.ZesuExec.Fn.DTF.run_18c0
theorem DTF.run_18e8 : run zesuImage cutPcs 300 addr% DTF + 0x18e8 (stateAt addr% DTF + 0x18e8) = some run_18e8_leaves := _root_.ZesuExec.Fn.DTF.run_18e8
theorem DTF.run_193c : run zesuImage cutPcs 300 addr% DTF + 0x193c (stateAt addr% DTF + 0x193c) = some run_193c_leaves := _root_.ZesuExec.Fn.DTF.run_193c
theorem DTF.run_19a4 : run zesuImage cutPcs 300 addr% DTF + 0x19a4 (stateAt addr% DTF + 0x19a4) = some run_19a4_leaves := _root_.ZesuExec.Fn.DTF.run_19a4
theorem DTF.run_19b8 : run zesuImage cutPcs 300 addr% DTF + 0x19b8 (stateAt addr% DTF + 0x19b8) = some run_19b8_leaves := _root_.ZesuExec.Fn.DTF.run_19b8
theorem DTF.run_19ec : run zesuImage cutPcs 300 addr% DTF + 0x19ec (stateAt addr% DTF + 0x19ec) = some run_19ec_leaves := _root_.ZesuExec.Fn.DTF.run_19ec
theorem DTF.run_1a48 : run zesuImage cutPcs 300 addr% DTF + 0x1a48 (stateAt addr% DTF + 0x1a48) = some run_1a48_leaves := _root_.ZesuExec.Fn.DTF.run_1a48
theorem DTF.run_1aa0 : run zesuImage cutPcs 300 addr% DTF + 0x1aa0 (stateAt addr% DTF + 0x1aa0) = some run_1aa0_leaves := _root_.ZesuExec.Fn.DTF.run_1aa0
theorem DTF.run_1af8 : run zesuImage cutPcs 300 addr% DTF + 0x1af8 (stateAt addr% DTF + 0x1af8) = some run_1af8_leaves := _root_.ZesuExec.Fn.DTF.run_1af8
theorem DTF.run_1b58 : run zesuImage cutPcs 300 addr% DTF + 0x1b58 (stateAt addr% DTF + 0x1b58) = some run_1b58_leaves := _root_.ZesuExec.Fn.DTF.run_1b58
theorem DTF.run_1ba0 : run zesuImage cutPcs 300 addr% DTF + 0x1ba0 (stateAt addr% DTF + 0x1ba0) = some run_1ba0_leaves := _root_.ZesuExec.Fn.DTF.run_1ba0
theorem DTF.run_1bb4 : run zesuImage cutPcs 300 addr% DTF + 0x1bb4 (stateAt addr% DTF + 0x1bb4) = some run_1bb4_leaves := _root_.ZesuExec.Fn.DTF.run_1bb4
theorem DTF.run_1c10 : run zesuImage cutPcs 300 addr% DTF + 0x1c10 (stateAt addr% DTF + 0x1c10) = some run_1c10_leaves := _root_.ZesuExec.Fn.DTF.run_1c10
theorem DTF.run_1c2c : run zesuImage cutPcs 300 addr% DTF + 0x1c2c (stateAt addr% DTF + 0x1c2c) = some run_1c2c_leaves := _root_.ZesuExec.Fn.DTF.run_1c2c
theorem DTF.run_1c74 : run zesuImage cutPcs 300 addr% DTF + 0x1c74 (stateAt addr% DTF + 0x1c74) = some run_1c74_leaves := _root_.ZesuExec.Fn.DTF.run_1c74
theorem DTF.run_1ca4 : run zesuImage cutPcs 300 addr% DTF + 0x1ca4 (stateAt addr% DTF + 0x1ca4) = some run_1ca4_leaves := _root_.ZesuExec.Fn.DTF.run_1ca4
theorem DTF.run_1ce8 : run zesuImage cutPcs 300 addr% DTF + 0x1ce8 (stateAt addr% DTF + 0x1ce8) = some run_1ce8_leaves := _root_.ZesuExec.Fn.DTF.run_1ce8
theorem DTF.run_1d10 : run zesuImage cutPcs 300 addr% DTF + 0x1d10 (stateAt addr% DTF + 0x1d10) = some run_1d10_leaves := _root_.ZesuExec.Fn.DTF.run_1d10
theorem DTF.run_1d68 : run zesuImage cutPcs 300 addr% DTF + 0x1d68 (stateAt addr% DTF + 0x1d68) = some run_1d68_leaves := _root_.ZesuExec.Fn.DTF.run_1d68
theorem DTF.run_1dd8 : run zesuImage cutPcs 300 addr% DTF + 0x1dd8 (stateAt addr% DTF + 0x1dd8) = some run_1dd8_leaves := _root_.ZesuExec.Fn.DTF.run_1dd8
theorem DTF.run_1de4 : run zesuImage cutPcs 300 addr% DTF + 0x1de4 (stateAt addr% DTF + 0x1de4) = some run_1de4_leaves := _root_.ZesuExec.Fn.DTF.run_1de4
theorem DTF.run_1e00 : run zesuImage cutPcs 300 addr% DTF + 0x1e00 (stateAt addr% DTF + 0x1e00) = some run_1e00_leaves := _root_.ZesuExec.Fn.DTF.run_1e00
theorem DTF.run_1e44 : run zesuImage cutPcs 300 addr% DTF + 0x1e44 (stateAt addr% DTF + 0x1e44) = some run_1e44_leaves := _root_.ZesuExec.Fn.DTF.run_1e44
theorem DTF.run_1e6c : run zesuImage cutPcs 300 addr% DTF + 0x1e6c (stateAt addr% DTF + 0x1e6c) = some run_1e6c_leaves := _root_.ZesuExec.Fn.DTF.run_1e6c
theorem DTF.run_1ec0 : run zesuImage cutPcs 300 addr% DTF + 0x1ec0 (stateAt addr% DTF + 0x1ec0) = some run_1ec0_leaves := _root_.ZesuExec.Fn.DTF.run_1ec0
theorem DTF.run_1f10 : run zesuImage cutPcs 300 addr% DTF + 0x1f10 (stateAt addr% DTF + 0x1f10) = some run_1f10_leaves := _root_.ZesuExec.Fn.DTF.run_1f10
theorem DTF.run_1f14 : run zesuImage cutPcs 300 addr% DTF + 0x1f14 (stateAt addr% DTF + 0x1f14) = some run_1f14_leaves := _root_.ZesuExec.Fn.DTF.run_1f14
theorem DTF.run_1f28 : run zesuImage cutPcs 300 addr% DTF + 0x1f28 (stateAt addr% DTF + 0x1f28) = some run_1f28_leaves := _root_.ZesuExec.Fn.DTF.run_1f28
theorem DTF.run_1fc4 : run zesuImage cutPcs 300 addr% DTF + 0x1fc4 (stateAt addr% DTF + 0x1fc4) = some run_1fc4_leaves := _root_.ZesuExec.Fn.DTF.run_1fc4
theorem DTF.run_1fe0 : run zesuImage cutPcs 300 addr% DTF + 0x1fe0 (stateAt addr% DTF + 0x1fe0) = some run_1fe0_leaves := _root_.ZesuExec.Fn.DTF.run_1fe0
theorem DTF.run_2020 : run zesuImage cutPcs 300 addr% DTF + 0x2020 (stateAt addr% DTF + 0x2020) = some run_2020_leaves := _root_.ZesuExec.Fn.DTF.run_2020
theorem DTF.run_2068 : run zesuImage cutPcs 300 addr% DTF + 0x2068 (stateAt addr% DTF + 0x2068) = some run_2068_leaves := _root_.ZesuExec.Fn.DTF.run_2068
theorem DTF.run_20f4 : run zesuImage cutPcs 300 addr% DTF + 0x20f4 (stateAt addr% DTF + 0x20f4) = some run_20f4_leaves := _root_.ZesuExec.Fn.DTF.run_20f4
theorem DTF.run_2148 : run zesuImage cutPcs 300 addr% DTF + 0x2148 (stateAt addr% DTF + 0x2148) = some run_2148_leaves := _root_.ZesuExec.Fn.DTF.run_2148
theorem DTF.run_2184 : run zesuImage cutPcs 300 addr% DTF + 0x2184 (stateAt addr% DTF + 0x2184) = some run_2184_leaves := _root_.ZesuExec.Fn.DTF.run_2184
theorem DTF.run_21c8 : run zesuImage cutPcs 300 addr% DTF + 0x21c8 (stateAt addr% DTF + 0x21c8) = some run_21c8_leaves := _root_.ZesuExec.Fn.DTF.run_21c8
theorem DTF.run_2204 : run zesuImage cutPcs 300 addr% DTF + 0x2204 (stateAt addr% DTF + 0x2204) = some run_2204_leaves := _root_.ZesuExec.Fn.DTF.run_2204
theorem DTF.run_2248 : run zesuImage cutPcs 300 addr% DTF + 0x2248 (stateAt addr% DTF + 0x2248) = some run_2248_leaves := _root_.ZesuExec.Fn.DTF.run_2248
theorem DTF.run_2290 : run zesuImage cutPcs 300 addr% DTF + 0x2290 (stateAt addr% DTF + 0x2290) = some run_2290_leaves := _root_.ZesuExec.Fn.DTF.run_2290
theorem DTF.run_2314 : run zesuImage cutPcs 300 addr% DTF + 0x2314 (stateAt addr% DTF + 0x2314) = some run_2314_leaves := _root_.ZesuExec.Fn.DTF.run_2314
theorem DTF.run_235c : run zesuImage cutPcs 300 addr% DTF + 0x235c (stateAt addr% DTF + 0x235c) = some run_235c_leaves := _root_.ZesuExec.Fn.DTF.run_235c
theorem DTF.run_249c : run zesuImage cutPcs 300 addr% DTF + 0x249c (stateAt addr% DTF + 0x249c) = some run_249c_leaves := _root_.ZesuExec.Fn.DTF.run_249c
theorem DTF.run_24b8 : run zesuImage cutPcs 300 addr% DTF + 0x24b8 (stateAt addr% DTF + 0x24b8) = some run_24b8_leaves := _root_.ZesuExec.Fn.DTF.run_24b8
theorem DTF.run_24bc : run zesuImage cutPcs 300 addr% DTF + 0x24bc (stateAt addr% DTF + 0x24bc) = some run_24bc_leaves := _root_.ZesuExec.Fn.DTF.run_24bc
theorem DTF.run_24fc : run zesuImage cutPcs 300 addr% DTF + 0x24fc (stateAt addr% DTF + 0x24fc) = some run_24fc_leaves := _root_.ZesuExec.Fn.DTF.run_24fc
theorem DTF.run_2510 : run zesuImage cutPcs 300 addr% DTF + 0x2510 (stateAt addr% DTF + 0x2510) = some run_2510_leaves := _root_.ZesuExec.Fn.DTF.run_2510
theorem DTF.run_252c : run zesuImage cutPcs 300 addr% DTF + 0x252c (stateAt addr% DTF + 0x252c) = some run_252c_leaves := _root_.ZesuExec.Fn.DTF.run_252c
theorem DTF.run_2560 : run zesuImage cutPcs 300 addr% DTF + 0x2560 (stateAt addr% DTF + 0x2560) = some run_2560_leaves := _root_.ZesuExec.Fn.DTF.run_2560
theorem DTF.run_2644 : run zesuImage cutPcs 300 addr% DTF + 0x2644 (stateAt addr% DTF + 0x2644) = some run_2644_leaves := _root_.ZesuExec.Fn.DTF.run_2644
theorem DTF.run_26a8 : run zesuImage cutPcs 300 addr% DTF + 0x26a8 (stateAt addr% DTF + 0x26a8) = some run_26a8_leaves := _root_.ZesuExec.Fn.DTF.run_26a8
theorem DTF.run_275c : run zesuImage cutPcs 300 addr% DTF + 0x275c (stateAt addr% DTF + 0x275c) = some run_275c_leaves := _root_.ZesuExec.Fn.DTF.run_275c
theorem DTF.run_2788 : run zesuImage cutPcs 300 addr% DTF + 0x2788 (stateAt addr% DTF + 0x2788) = some run_2788_leaves := _root_.ZesuExec.Fn.DTF.run_2788
theorem DTF.run_27f0 : run zesuImage cutPcs 300 addr% DTF + 0x27f0 (stateAt addr% DTF + 0x27f0) = some run_27f0_leaves := _root_.ZesuExec.Fn.DTF.run_27f0
theorem DTF.run_28ac : run zesuImage cutPcs 300 addr% DTF + 0x28ac (stateAt addr% DTF + 0x28ac) = some run_28ac_leaves := _root_.ZesuExec.Fn.DTF.run_28ac
theorem DTF.run_28b0 : run zesuImage cutPcs 300 addr% DTF + 0x28b0 (stateAt addr% DTF + 0x28b0) = some run_28b0_leaves := _root_.ZesuExec.Fn.DTF.run_28b0
theorem DTF.run_28b8 : run zesuImage cutPcs 300 addr% DTF + 0x28b8 (stateAt addr% DTF + 0x28b8) = some run_28b8_leaves := _root_.ZesuExec.Fn.DTF.run_28b8
theorem DTF.run_29c0 : run zesuImage cutPcs 300 addr% DTF + 0x29c0 (stateAt addr% DTF + 0x29c0) = some run_29c0_leaves := _root_.ZesuExec.Fn.DTF.run_29c0
theorem DTF.run_29d4 : run zesuImage cutPcs 300 addr% DTF + 0x29d4 (stateAt addr% DTF + 0x29d4) = some run_29d4_leaves := _root_.ZesuExec.Fn.DTF.run_29d4
theorem DTF.run_2a08 : run zesuImage cutPcs 300 addr% DTF + 0x2a08 (stateAt addr% DTF + 0x2a08) = some run_2a08_leaves := _root_.ZesuExec.Fn.DTF.run_2a08
theorem DTF.run_2a48 : run zesuImage cutPcs 300 addr% DTF + 0x2a48 (stateAt addr% DTF + 0x2a48) = some run_2a48_leaves := _root_.ZesuExec.Fn.DTF.run_2a48
theorem DTF.run_2a84 : run zesuImage cutPcs 300 addr% DTF + 0x2a84 (stateAt addr% DTF + 0x2a84) = some run_2a84_leaves := _root_.ZesuExec.Fn.DTF.run_2a84
theorem DTF.run_2ae4 : run zesuImage cutPcs 300 addr% DTF + 0x2ae4 (stateAt addr% DTF + 0x2ae4) = some run_2ae4_leaves := _root_.ZesuExec.Fn.DTF.run_2ae4
theorem DTF.run_2b58 : run zesuImage cutPcs 300 addr% DTF + 0x2b58 (stateAt addr% DTF + 0x2b58) = some run_2b58_leaves := _root_.ZesuExec.Fn.DTF.run_2b58
theorem DTF.run_2bc8 : run zesuImage cutPcs 300 addr% DTF + 0x2bc8 (stateAt addr% DTF + 0x2bc8) = some run_2bc8_leaves := _root_.ZesuExec.Fn.DTF.run_2bc8

-- `leaf_auto`'s `simp` on the 161-row cut table exceeds the default recursion depth (a runtime
-- exception `zesu_auto` cannot catch); 647 items take 262 s.
set_option maxRecDepth 20000 in
zesu_auto DTF

end ZesuExec.Fn.DTF
