import ZesuExec.Fn.Rotate.C8330.Spec
import ZesuExec.Fn.Rotate.C8330.Image
import ZesuExec.Fn.Rotate.Cuts

/-!
# `mem.rotate__anon_8330` (`R8330+0x0`, 88 instructions, 6 loops): runs over its own image

The map's eight cut points; the inner loops' byte pointers (`lo`, `hi`): `t4`/`t5`, `t3`/`t4`,
`t0`/`t1`. The runs are over `image` (`Image.lean`, programme plan S38.4).
-/

namespace ZesuExec.Fn.Rotate.C8330
open ZesuExec ZesuExec.Sym

def o1 : Nat := addr% R8330 + 0x3c
def i1 : Nat := addr% R8330 + 0x50
def o2 : Nat := addr% R8330 + 0xac
def i2 : Nat := addr% R8330 + 0xc0
def o3 : Nat := addr% R8330 + 0x10c
def i3 : Nat := addr% R8330 + 0x120
def epi : Nat := addr% R8330 + 0x14c
def cutPcs : List Nat := [entry, o1, i1, o2, i2, o3, i3, epi]

sym_run runE := run image cutPcs 200 entry (S0 cfg)
sym_run runO1 := run image cutPcs 200 o1 SO
sym_run runI1 := run image cutPcs 200 i1 (SI 29 30)
sym_run runO2 := run image cutPcs 200 o2 SO
sym_run runI2 := run image cutPcs 200 i2 (SI 28 29)
sym_run runO3 := run image cutPcs 200 o3 SO
sym_run runI3 := run image cutPcs 200 i3 (SI 5 6)
sym_run runEp := run image cutPcs 200 epi (SE cfg)

end ZesuExec.Fn.Rotate.C8330
