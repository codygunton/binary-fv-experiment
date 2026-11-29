import ZesuExec.Fn.SortBlock.C10553.NetVc

/-!
# `sort.block.block__anon_10553`: the plan `B10553` (programme plan S28)

The cuts in order (indices are stable: new cuts go at the end): the short input's ten
(`C10553/Vc.lean`), then the network loop's (`C10553/NetVc.lean`): the loop head, the jump-table
load, the five network entries, the range's end, then each network's cuts by address.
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
  (cn8007720c, run8007720c_leaves), (cn80077218, run80077218_leaves), (cn80077e1c, run80077e1c_leaves), (cn80077e3c, run80077e3c_leaves), (cn80077e6c, run80077e6c_leaves), (cn80077f48, run80077f48_leaves), (cn80077f50, run80077f50_leaves), (cn80077f7c, run80077f7c_leaves), (cn80077fa4, run80077fa4_leaves), (cn80077fd0, run80077fd0_leaves), (cn80078004, run80078004_leaves), (cn800781ac, run800781ac_leaves)]

/-- The comparator's return addresses. -/
def ltRets : List Nat :=
  [0x80076f50, 0x80076f88, 0x80076fc0, 0x8007cc00,
   0x8007720c, 0x80077e1c, 0x80077e6c, 0x80077f48, 0x80077f7c, 0x80077fd0, 0x800781ac]

def vcPlan : Plan Machine zesuImage where
  cuts := cutTable.map (·.1)
  fuel := 400
  leaves := fun pc => ((cutTable.find? fun p => p.1.pc == pc).map (·.2)).getD []
  callee := fun r => if r ∈ ltRets then some ltC else none
  Post := Post cfg

zesu_plan B10553 := vcPlan

end ZesuExec.Fn.SortBlock.C10553
