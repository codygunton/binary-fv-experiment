import ZesuExec.Fn.SortBlock.C10553.NetVc5
import ZesuExec.Fn.SortBlock.C10553.NetVc6
import ZesuExec.Fn.SortBlock.C10553.NetVc7
import ZesuExec.Fn.SortBlock.C10553.NetVc8
import ZesuExec.Fn.SortBlock.C10553.LvForms
import ZesuExec.Fn.SortBlock.C10553.PwForms
import ZesuExec.Fn.SortBlock.C10553.QwForms
import ZesuExec.Fn.SortBlock.C10553.Ip4Cuts
import ZesuExec.Fn.SortBlock.C10553.Ip1Lib
import ZesuExec.Fn.SortBlock.C10553.Ip3Cuts
import ZesuExec.Fn.Rotate.C10572.Proof
import ZesuExec.Fn.Memmove.Proof

/-!
# `sort.block.block__anon_10553`: the plan `B10553` (programme plan S28)

The cuts in order (indices are stable: new cuts go at the end): the short input's ten
(`C10553/Vc.lean`), then the network loop's (`C10553/NetVc.lean`): the loop head, the jump-table
load, the five network entries, the range's end, then each network's cuts by address; the merge
levels' head and end; the 2-way cache branch; the 4-way cache branch; the in-place branch's
phases (P4 first: `Ip4List.lean`; then P1+P2: `Ip1Lib.lean`; then P3: `Ip3FormsB.lean`, whose
second cut at `0x8007b450` is alt `1`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc

/-- The cuts and their leaves. -/
def cutTable : List (Cut Machine × List Leaf) := [
  (cE, runE_leaves), (c50, run50_leaves), (c5c, run5c_leaves), (c88, run88_leaves),
  (c98, run98_leaves), (cc0, runc0_leaves), (ccc, runcc_leaves), (cc00, runcc00_leaves),
  (cc08, runcc08_leaves), (cEp, runEp_leaves),
  (cnL, runL_leaves), (cnT, runT_leaves), (cnA 0x800771f8 4, runA4_leaves),
  (cnA 0x8007735c 5, runA5_leaves), (cnA 0x80077294 6, runA6_leaves),
  (cnA 0x80077304 7, runA7_leaves), (cnA 0x8007723c 8, runA8_leaves), (cnB, runB_leaves),
  -- network of 4
  (cn8007720c, run8007720c_leaves), (cn80077218, run80077218_leaves), (cn80077e1c, run80077e1c_leaves), (cn80077e3c, run80077e3c_leaves), (cn80077e6c, run80077e6c_leaves), (cn80077f48, run80077f48_leaves), (cn80077f50, run80077f50_leaves), (cn80077f7c, run80077f7c_leaves), (cn80077fa4, run80077fa4_leaves), (cn80077fd0, run80077fd0_leaves), (cn80078004, run80078004_leaves), (cn800781ac, run800781ac_leaves),
  -- network of 5 (indices 30–58)
  (cn80077370, run80077370_leaves), (cn8007737c, run8007737c_leaves), (cn80077eac,
  run80077eac_leaves), (cn80077ed4, run80077ed4_leaves), (cn80077f08, run80077f08_leaves),
  (cn80077f24, run80077f24_leaves), (cn8007803c, run8007803c_leaves), (cn80078058,
  run80078058_leaves), (cn80078088, run80078088_leaves), (cn800780a4, run800780a4_leaves),
  (cn800780c4, run800780c4_leaves), (cn800780d4, run800780d4_leaves), (cn80078104,
  run80078104_leaves), (cn80078120, run80078120_leaves), (cn80078154, run80078154_leaves),
  (cn80078188, run80078188_leaves), (cn80078e50, run80078e50_leaves), (cn80078e68,
  run80078e68_leaves), (cn80078e80, run80078e80_leaves), (cn80078ebc, run80078ebc_leaves),
  (cn80078ed8, run80078ed8_leaves), (cn80078ee0, run80078ee0_leaves), (cn80078efc,
  run80078efc_leaves), (cn80078f0c, run80078f0c_leaves), (cn80078f24, run80078f24_leaves),
  (cn80078f6c, run80078f6c_leaves), (cn80078f84, run80078f84_leaves), (cn80078fb0,
  run80078fb0_leaves), (cn80078ff0, run80078ff0_leaves),
  -- network of 6 (indices 59–99)
  (cn800772ac, run800772ac_leaves), (cn800772e0, run800772e0_leaves), (cn80077874,
  run80077874_leaves), (cn8007789c, run8007789c_leaves), (cn800778cc, run800778cc_leaves),
  (cn800778f8, run800778f8_leaves), (cn80077914, run80077914_leaves), (cn80077938,
  run80077938_leaves), (cn80077944, run80077944_leaves), (cn8007797c, run8007797c_leaves),
  (cn800779a4, run800779a4_leaves), (cn800779d4, run800779d4_leaves), (cn800779fc,
  run800779fc_leaves), (cn80077a34, run80077a34_leaves), (cn80077a44, run80077a44_leaves),
  (cn80077a90, run80077a90_leaves), (cn800786d8, run800786d8_leaves), (cn800786f4,
  run800786f4_leaves), (cn80078714, run80078714_leaves), (cn80078720, run80078720_leaves),
  (cn80078724, run80078724_leaves), (cn80078754, run80078754_leaves), (cn8007877c,
  run8007877c_leaves), (cn800787b0, run800787b0_leaves), (cn800787d0, run800787d0_leaves),
  (cn800787e8, run800787e8_leaves), (cn800787f0, run800787f0_leaves), (cn80078824,
  run80078824_leaves), (cn80078854, run80078854_leaves), (cn80078870, run80078870_leaves),
  (cn80078888, run80078888_leaves), (cn800788c0, run800788c0_leaves), (cn800788e8,
  run800788e8_leaves), (cn800788f4, run800788f4_leaves), (cn80078918, run80078918_leaves),
  (cn80078928, run80078928_leaves), (cn80078944, run80078944_leaves), (cn80078978,
  run80078978_leaves), (cn80078990, run80078990_leaves), (cn800789bc, run800789bc_leaves),
  (cn800789fc, run800789fc_leaves),
  -- network of 7 (indices 100–149)
  (cn8007731c, run8007731c_leaves), (cn80077338, run80077338_leaves), (cn80077ac8,
  run80077ac8_leaves), (cn80077afc, run80077afc_leaves), (cn80077b58, run80077b58_leaves),
  (cn80077b80, run80077b80_leaves), (cn80077bbc, run80077bbc_leaves), (cn80077bd8,
  run80077bd8_leaves), (cn80077c14, run80077c14_leaves), (cn80077c20, run80077c20_leaves),
  (cn80077c60, run80077c60_leaves), (cn80077c6c, run80077c6c_leaves), (cn80077ca4,
  run80077ca4_leaves), (cn80077cd8, run80077cd8_leaves), (cn80077d24, run80077d24_leaves),
  (cn80077d4c, run80077d4c_leaves), (cn80077d74, run80077d74_leaves), (cn80077da0,
  run80077da0_leaves), (cn80077db0, run80077db0_leaves), (cn80077df0, run80077df0_leaves),
  (cn80078a40, run80078a40_leaves), (cn80078a5c, run80078a5c_leaves), (cn80078a64,
  run80078a64_leaves), (cn80078a6c, run80078a6c_leaves), (cn80078a70, run80078a70_leaves),
  (cn80078a90, run80078a90_leaves), (cn80078aac, run80078aac_leaves), (cn80078ad4,
  run80078ad4_leaves), (cn80078b14, run80078b14_leaves), (cn80078b20, run80078b20_leaves),
  (cn80078b54, run80078b54_leaves), (cn80078b78, run80078b78_leaves), (cn80078ba4,
  run80078ba4_leaves), (cn80078bb0, run80078bb0_leaves), (cn80078be8, run80078be8_leaves),
  (cn80078c10, run80078c10_leaves), (cn80078c18, run80078c18_leaves), (cn80078c3c,
  run80078c3c_leaves), (cn80078c4c, run80078c4c_leaves), (cn80078c64, run80078c64_leaves),
  (cn80078cac, run80078cac_leaves), (cn80078cc4, run80078cc4_leaves), (cn80078cec,
  run80078cec_leaves), (cn80078d20, run80078d20_leaves), (cn80078d38, run80078d38_leaves),
  (cn80078d50, run80078d50_leaves), (cn80078d98, run80078d98_leaves), (cn80078db0,
  run80078db0_leaves), (cn80078de0, run80078de0_leaves), (cn80078e14, run80078e14_leaves),
  -- network of 8 (indices 150–201)
  (cn80077250, run80077250_leaves), (cn8007725c, run8007725c_leaves),
  (cn800773e8, run800773e8_leaves), (cn80077404, run80077404_leaves),
  (cn80077454, run80077454_leaves), (cn8007747c, run8007747c_leaves),
  (cn800774e4, run800774e4_leaves), (cn80077500, run80077500_leaves),
  (cn80077560, run80077560_leaves), (cn8007756c, run8007756c_leaves),
  (cn800775c4, run800775c4_leaves), (cn80077600, run80077600_leaves),
  (cn8007764c, run8007764c_leaves), (cn80077658, run80077658_leaves),
  (cn800776a4, run800776a4_leaves), (cn800776b0, run800776b0_leaves),
  (cn80077708, run80077708_leaves), (cn80077730, run80077730_leaves),
  (cn80077798, run80077798_leaves), (cn800777a0, run800777a0_leaves),
  (cn80077824, run80077824_leaves), (cn800781f8, run800781f8_leaves),
  (cn80078210, run80078210_leaves), (cn8007825c, run8007825c_leaves),
  (cn80078288, run80078288_leaves), (cn800782ac, run800782ac_leaves),
  (cn800782b4, run800782b4_leaves), (cn800782f4, run800782f4_leaves),
  (cn8007830c, run8007830c_leaves), (cn8007831c, run8007831c_leaves),
  (cn8007836c, run8007836c_leaves), (cn80078388, run80078388_leaves),
  (cn800783bc, run800783bc_leaves), (cn800783ec, run800783ec_leaves),
  (cn800783f8, run800783f8_leaves), (cn80078444, run80078444_leaves),
  (cn8007846c, run8007846c_leaves), (cn80078494, run80078494_leaves),
  (cn800784a0, run800784a0_leaves), (cn800784c4, run800784c4_leaves),
  (cn800784d4, run800784d4_leaves), (cn800784f8, run800784f8_leaves),
  (cn80078540, run80078540_leaves), (cn80078558, run80078558_leaves),
  (cn80078570, run80078570_leaves), (cn800785a4, run800785a4_leaves),
  (cn800785bc, run800785bc_leaves), (cn800785d4, run800785d4_leaves),
  (cn80078608, run80078608_leaves), (cn80078620, run80078620_leaves),
  (cn80078658, run80078658_leaves), (cn8007868c, run8007868c_leaves),
  -- the merge levels (indices 202–): the level head, the level's end
  (cnLv, runLv_leaves), (cnLe, runLe_leaves),
  -- the 2-way cache branch (indices 204–215)
  (cpH, runPH_leaves), (cp30c, runP30c_leaves), (cp328, runP328_leaves), (cp35c, runP35c_leaves),
  (cp280, runP280_leaves), (cp394, runP394_leaves), (cp3cc, runP3cc_leaves), (cp3e0, runP3e0_leaves),
  (cp3fc, runP3fc_leaves), (cp420, runP420_leaves), (cp4e0, runP4e0_leaves), (cp518, runP518_leaves),
  -- the 4-way cache branch (indices 216–252)
  (cq913c, runQ913c_leaves), (cq922c, runQ922c_leaves), (cq9278, runQ9278_leaves),
  (cq9298, runQ9298_leaves), (cq92cc, runQ92cc_leaves), (cq933c, runQ933c_leaves),
  (cq9378, runQ9378_leaves), (cq9388, runQ9388_leaves), (cq93a8, runQ93a8_leaves),
  (cq93cc, runQ93cc_leaves), (cq9420, runQ9420_leaves), (cq9450, runQ9450_leaves),
  (cq9484, runQ9484_leaves), (cq94b8, runQ94b8_leaves), (cq94f0, runQ94f0_leaves),
  (cq9544, runQ9544_leaves), (cq9598, runQ9598_leaves), (cq95d0, runQ95d0_leaves),
  (cq96a0, runQ96a0_leaves), (cq96cc, runQ96cc_leaves), (cq96dc, runQ96dc_leaves),
  (cq96fc, runQ96fc_leaves), (cq9724, runQ9724_leaves), (cq97ac, runQ97ac_leaves),
  (cq97d0, runQ97d0_leaves), (cq97fc, runQ97fc_leaves), (cq9868, runQ9868_leaves),
  (cq98a0, runQ98a0_leaves), (cq98dc, runQ98dc_leaves), (cq9954, runQ9954_leaves),
  (cq9998, runQ9998_leaves), (cq99a8, runQ99a8_leaves), (cq99c8, runQ99c8_leaves),
  (cq99ec, runQ99ec_leaves), (cq9a50, runQ9a50_leaves), (cq9a6c, runQ9a6c_leaves),
  (cq9a98, runQ9a98_leaves)] ++
  -- the in-place branch: P4, insertion sort of buffer2 and redistribution (indices 253–294)
  ip4_cuts ++
  -- P1+P2: block size, buffer search, pull-out (indices 295–364)
  ip1_cuts ++
  -- P3: the pair loop (indices 365–471; index 399 is `0x8007b450` alt 1)
  ip3_cuts

/-- The comparator's return addresses. -/
def ltRets : List Nat :=
  [0x80076f50, 0x80076f88, 0x80076fc0, 0x8007cc00,
   0x8007720c, 0x80077e1c, 0x80077e6c, 0x80077f48, 0x80077f7c, 0x80077fd0, 0x800781ac,
   0x800772ac, 0x80077370, 0x80077874, 0x800778cc, 0x800778f8, 0x80077914, 0x80077938,
   0x8007797c, 0x800779d4, 0x800779fc, 0x80077a34, 0x80077a90, 0x80077eac, 0x80077f08,
   0x80077f24, 0x8007803c, 0x80078088, 0x800780a4, 0x800780c4, 0x80078104, 0x80078154,
   0x80078188, 0x800786d8, 0x800786f4, 0x80078714, 0x80078754, 0x800787b0, 0x800787d0,
   0x800787e8, 0x80078824, 0x80078854, 0x80078870, 0x800788c0, 0x800788e8, 0x80078928,
   0x80078978, 0x80078990, 0x800789fc, 0x80078e50, 0x80078e68, 0x80078ebc, 0x80078ed8,
   0x80078f0c, 0x80078f6c, 0x80078f84, 0x80078ff0, 0x8007731c, 0x80077250,
   0x80077ac8, 0x80077b58, 0x80077bbc, 0x80077bd8, 0x80077c14, 0x80077c60, 0x80077ca4,
   0x80077d24, 0x80077d4c, 0x80077d74, 0x80077da0, 0x80077df0, 0x80078a40, 0x80078a5c,
   0x80078aac, 0x80078b14, 0x80078b54, 0x80078b78, 0x80078ba4, 0x80078be8, 0x80078c10,
   0x80078c4c, 0x80078cac, 0x80078cc4, 0x80078d20, 0x80078d38, 0x80078d98, 0x80078db0,
   0x80078e14,
   0x800773e8, 0x80077454, 0x800774e4, 0x80077560, 0x800775c4, 0x80077600, 0x8007764c, 0x800776a4,
   0x80077708, 0x80077798, 0x80077824, 0x800781f8, 0x8007825c, 0x80078288, 0x800782ac, 0x800782f4,
   0x8007830c, 0x8007836c, 0x800783bc, 0x800783ec, 0x80078444, 0x8007846c, 0x80078494, 0x800784d4,
   0x80078540, 0x80078558, 0x800785a4, 0x800785bc, 0x80078608, 0x80078620, 0x8007868c,
   0x8007a30c, 0x8007a328, 0x8007a3e0,
   0x8007922c, 0x800792cc, 0x80079388, 0x80079420, 0x80079450, 0x80079544, 0x800795d0, 0x800796dc,
   0x80079868, 0x800798dc, 0x800799a8] ++ ip4LtRets

/-- `mem.rotate__anon_10572` (`Rotate.C10572.r10572_spec`), with `Preserved`. -/
def rotC : Callee Machine zesuImage where
  entry := Rotate.C10572.entry
  bound := Rotate.C10572.bound
  Pre _ _ m := Rotate.Pre Rotate.C10572.cfg m
  Post _ _ m m' := Rotate.Post Rotate.C10572.cfg m m' ∧ Fn.Preserved m m'
  spec _ _ := fun m hpc hpre => Fn.Reaches.preserve (Rotate.C10572.r10572_spec m hpc hpre)

/-- `memmove` (the `memcpy` service entered at `0x800e06d0`, `Memmove.memmove_spec`). -/
def memmoveC : Callee Machine zesuImage where
  entry := Memmove.entry
  bound := Memmove.bound
  Pre _ _ := MemcpyPre
  Post _ _ := MemcpyPost
  spec _ _ := Memmove.memmove_spec

/-- The `memcpy` calls' return addresses (2-way and 4-way cache branches). -/
def cpyRets : List Nat := [0x8007a35c, 0x8007a420, 0x8007a518,
  0x80079278, 0x80079298, 0x800793a8, 0x800793cc, 0x80079484, 0x800794b8, 0x800794f0, 0x80079598,
  0x800796fc, 0x80079724, 0x800797ac, 0x800797d0, 0x800797fc, 0x800798a0, 0x800799c8, 0x800799ec,
  0x80079a50, 0x80079a6c, 0x80079a98] ++ ip4CpyRets

/-- P3's comparator returns (the pair loop's tests, `binaryFirst`/`binaryLast`, the merges). -/
def ip3LtRets : List Nat :=
  [0x8007af6c, 0x8007af88, 0x8007b168, 0x8007b1fc, 0x8007b33c, 0x8007b3c0, 0x8007b554,
   0x8007b644, 0x8007b6f0, 0x8007b88c, 0x8007bc84, 0x8007c164, 0x8007c380]

/-- P3's `memcpy` returns (the cache and buffer copies). -/
def ip3CpyRets : List Nat :=
  [0x8007b048, 0x8007b134, 0x8007b1cc, 0x8007b380, 0x8007b594, 0x8007b6bc, 0x8007b85c,
   0x8007b958, 0x8007b9b8, 0x8007c1a4, 0x8007c280]

def vcPlan : Plan Machine zesuImage where
  cuts := cutTable.map (·.1)
  fuel := 400
  leaves := fun pc => ((cutTable.find? fun p => p.1.pc == pc).map (·.2)).getD []
  leavesAlt := fun pc k =>
    ((cutTable.find? fun p => p.1.pc == pc && p.1.alt.idx == k).map (·.2)).getD []
  callee := fun r => if r ∈ ltRets then some ltC else if r ∈ cpyRets then some (Callee.memcpy _ _)
    else if r = 0x8007a3fc then some memmoveC else if r = 0x8007a280 then some rotC
    else if r ∈ ip1LtRets ++ ip3LtRets then some ltC
    else if r ∈ ip1CpyRets ++ ip3CpyRets then some (Callee.memcpy _ _)
    else if r ∈ ip1SetRets then some memsetC
    else if r = 0x8007b570 ∨ r = 0x8007c180 then some memmoveC
    else if r = 0x8007adac ∨ r = 0x8007b19c then some rotC else none
  Post := Post cfg

zesu_plan B10553 := vcPlan

end ZesuExec.Fn.SortBlock.C10553
