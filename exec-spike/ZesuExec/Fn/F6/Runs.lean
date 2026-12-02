import ZesuExec.Fn.F6.Regions
import ZesuExec.Fn.F6.Image

/-!
# F6 symbolic runs: from the entry, from every call-return point, from the three loop heads

Over `F6.image` (its code and the two read-only constants it reads; programme plan S38.5).
-/

namespace ZesuExec.Fn.F6
open ZesuExec ZesuExec.Sym

sym_run runE := run image cuts 400 entry S0
sym_run run0 := run image cuts 400 ret0 (SC xN)
sym_run runS0 := run image cuts 400 addr% F6 + 0x80 (SC xN)
sym_run runS1 := run image cuts 400 addr% F6 + 0x108 (SC xN)
sym_run runS2 := run image cuts 400 addr% F6 + 0x134 (SC xN)
sym_run runS3 := run image cuts 400 addr% F6 + 0x160 (SC xN)
sym_run runS4 := run image cuts 400 addr% F6 + 0x18c (SC xN)
sym_run runS5 := run image cuts 400 addr% F6 + 0x1b8 (SC xN)
sym_run runS6 := run image cuts 400 addr% F6 + 0x1e4 (SC xN)
sym_run runS7 := run image cuts 400 addr% F6 + 0x210 (SC xN)
sym_run runS8 := run image cuts 400 addr% F6 + 0x23c (SC xN)
sym_run run9 := run image cuts 400 ret9 (SC xN)
sym_run run10 := run image cuts 400 ret10 (SC xN)
sym_run run11 := run image cuts 400 ret11 (SC xN)
sym_run run12 := run image cuts 400 ret12 (SC xN)
sym_run run13 := run image cuts 400 ret13 (SC xN)
sym_run run14 := run image cuts 400 ret14 (SC xN)
sym_run run15 := run image cuts 400 ret15 (SC x15)
sym_run run16 := run image cuts 400 ret16 (SC x16)
sym_run run17 := run image cuts 400 ret17 (SC x16)
sym_run run18 := run image cuts 400 ret18 (SC x18)
sym_run runL9 := run image cuts 400 loop9 (SC xL)
sym_run runL10 := run image cuts 400 loop10 (SC xL)
sym_run runL11 := run image cuts 400 loop11 (SC xL)

end ZesuExec.Fn.F6
