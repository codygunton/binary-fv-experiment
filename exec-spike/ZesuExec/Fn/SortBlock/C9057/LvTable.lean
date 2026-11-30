import ZesuExec.Fn.SortBlock.C9057.Callees
import ZesuExec.Fn.SortBlock.C9057.QwForms

/-!
# `sort.block.block__anon_9057`: the merge levels' cuts in the plan

`lvTable` is the merge levels' cuts (level loop, 4-way and 2-way cache branches) and their
leaves, appended to the plan after the network loop's (`C9057/Plan.lean`), 49 cuts (plan indices
186–234):

| indices | cuts |
|---|---|
| 186–189 | the level's ends `B9057+0x19c0` (`endB`), `B9057+0x19cc` (`endA`), the level head `B9057+0x1a18`, the 4-way exit `B9057+0x349c` (`C9057/LvForms.lean`) |
| 190–221 | the 4-way cache branch `B9057+0x1a98` … `B9057+0x24b0` by address (`C9057/QwForms.lean`) |
| 222–234 | the 2-way cache branch `B9057+0x2c68` … `B9057+0x33d4` by address (`C9057/PwForms.lean`) |
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc

def lvTable : List (Cut Machine × List Leaf) := [
  -- the level loop (186–189)
  (cL218, runLd218_leaves), (cL224, runLd224_leaves), (cL270, runLd270_leaves),
  (cLecf4, runLecf4_leaves),
  -- the 4-way cache branch (190–221)
  (cQd2f0, runQd2f0_leaves), (cQd310, runQd310_leaves), (cQd354, runQd354_leaves),
  (cQd460, runQd460_leaves), (cQd4c8, runQd4c8_leaves), (cQd4f0, runQd4f0_leaves),
  (cQd52c, runQd52c_leaves), (cQd584, runQd584_leaves), (cQd5d4, runQd5d4_leaves),
  (cQd5e4, runQd5e4_leaves), (cQd66c, runQd66c_leaves), (cQd6a8, runQd6a8_leaves),
  (cQd6f0, runQd6f0_leaves), (cQd728, runQd728_leaves), (cQd758, runQd758_leaves),
  (cQd7cc, runQd7cc_leaves), (cQd824, runQd824_leaves), (cQd844, runQd844_leaves),
  (cQd888, runQd888_leaves), (cQd948, runQd948_leaves), (cQd990, runQd990_leaves),
  (cQd9a0, runQd9a0_leaves), (cQda6c, runQda6c_leaves), (cQda8c, runQda8c_leaves),
  (cQdad4, runQdad4_leaves), (cQdb48, runQdb48_leaves), (cQdb7c, runQdb7c_leaves),
  (cQdbe8, runQdbe8_leaves), (cQdc2c, runQdc2c_leaves), (cQdc3c, runQdc3c_leaves),
  (cQdcc4, runQdcc4_leaves), (cQdd08, runQdd08_leaves),
  -- the 2-way cache branch (222–234)
  (cPe4c0, runPe4c0_leaves), (cPe510, runPe510_leaves), (cPe51c, runPe51c_leaves),
  (cPe570, runPe570_leaves), (cPe61c, runPe61c_leaves), (cPe694, runPe694_leaves),
  (cPe854, runPe854_leaves), (cPea00, runPea00_leaves), (cPeb6c, runPeb6c_leaves),
  (cPeba8, runPeba8_leaves), (cPebc8, runPebc8_leaves), (cPec18, runPec18_leaves),
  (cPec2c, runPec2c_leaves)]

end ZesuExec.Fn.SortBlock.C9057
