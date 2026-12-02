import ZesuExec.Fn.Rotate.C12629.Spec
import ZesuExec.Fn.Rotate.C12629.Image
import ZesuExec.Fn.Rotate.Cuts

/-!
# `mem.rotate__anon_12629` (`R12629+0x0`, 77 instructions, 6 loops): runs over its own image

The map's eight cut points; the inner loops' byte pointers (`lo`, `hi`): `t1`/`t2`, `t0`/`t1`,
`a7`/`t0`. The runs are over `image` (`Image.lean`, programme plan S38.4).
-/

namespace ZesuExec.Fn.Rotate.C12629
open ZesuExec ZesuExec.Sym

def o1 : Nat := addr% R12629 + 0x2c
def i1 : Nat := addr% R12629 + 0x40
def o2 : Nat := addr% R12629 + 0x8c
def i2 : Nat := addr% R12629 + 0xa0
def o3 : Nat := addr% R12629 + 0xe4
def i3 : Nat := addr% R12629 + 0xf8
def epi : Nat := addr% R12629 + 0x124
def cutPcs : List Nat := [entry, o1, i1, o2, i2, o3, i3, epi]

sym_run runE := run image cutPcs 200 entry (S0 cfg)
sym_run runO1 := run image cutPcs 200 o1 SO
sym_run runI1 := run image cutPcs 200 i1 (SI 6 7)
sym_run runO2 := run image cutPcs 200 o2 SO
sym_run runI2 := run image cutPcs 200 i2 (SI 5 6)
sym_run runO3 := run image cutPcs 200 o3 SO
sym_run runI3 := run image cutPcs 200 i3 (SI 17 5)
sym_run runEp := run image cutPcs 200 epi (SE cfg)

end ZesuExec.Fn.Rotate.C12629
