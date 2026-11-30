import ZesuExec.Fn.F6.Spec
import ZesuExec.Image.Names

/-!
# F6 regions and cut states

Region 0: the 400-byte frame below the entry `sp` (saved `ra, s0..s8` at offsets 392..320; the
decodeItem outcomes at 8, 64, 104, 176, 280; the slice words at 48/56; the nextUint64 results
at 144, 216, 248; the optional words at 160, 232, 264). Region 1: the 80-byte result. Region 2:
the input (size left to `inBounds` obligations).

Entry: `sp = ptr 0 400`, `a0 = ptr 1 0`, `a1 = ptr 2 0`. At every cut (the 20 call-return
points and the three loop heads): `sp = ptr 0 0`, `s0 = ptr 0 400`, `s1 = ptr 1 0`; the frame
holds the saved `ra, s0..s8` as `var 33 .. var 42` (`knownR`); `var 32` is the loop cursor's
input offset. Some cuts also fix `s7`, `s8`, `s2` (the optional words' pointers) or the loop
cursor `a1 = ptr 2 0 + var 32`.
-/

namespace ZesuExec.Fn.F6
open ZesuExec ZesuExec.Sym

def frameR : Region := ⟨some 400, 16, true⟩
def resR : Region := ⟨some 80, 8, true⟩
def inputR : Region := ⟨none, 1, false⟩
def regionsR : List Region := [frameR, resR, inputR]

/-- Frame base, result, input base and length. -/
def shapeOf (fr res inp : Word) (len : Nat) : Shape :=
  [((fr, 400), frameR), ((res, 80), resR), ((inp, len), inputR)]

def shape (m : Machine) : Shape := shapeOf (m.reg 2 - 400) (m.reg 10) (m.reg 11) (m.reg 12).toNat

def ov (i : Nat) : Option Sym :=
  if i = 2 then some (.ptr 0 400) else if i = 10 then some (.ptr 1 0)
  else if i = 11 then some (.ptr 2 0) else none

def S0 : SState := entryState ov regionsR []

/-- The registers saved at frame offset `392 - 8 k`: `ra, s0, .., s8`. -/
def savedRegs : List Nat := [1, 8, 9, 18, 19, 20, 21, 22, 23, 24]

/-- The saved registers as `var 33 .. var 42`. -/
def knownR : List Write :=
  [⟨0, 392, 8, .var 33⟩, ⟨0, 384, 8, .var 34⟩, ⟨0, 376, 8, .var 35⟩, ⟨0, 368, 8, .var 36⟩,
   ⟨0, 360, 8, .var 37⟩, ⟨0, 352, 8, .var 38⟩, ⟨0, 344, 8, .var 39⟩, ⟨0, 336, 8, .var 40⟩,
   ⟨0, 328, 8, .var 41⟩, ⟨0, 320, 8, .var 42⟩]

def ovC (x : Nat → Option Sym) (i : Nat) : Option Sym :=
  if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 400)
  else if i = 9 then some (.ptr 1 0) else x i

def SC (x : Nat → Option Sym) : SState := entryState (ovC x) regionsR knownR

/-- The rodata `None` constant (`__anon_17344`, 16 zero bytes). -/
def noneConst : Nat := sym% __anon_17344
/-- The constant error union (`__anon_18759`). -/
def errConst : Nat := sym% __anon_18759

def xN : Nat → Option Sym := fun _ => none
def xL : Nat → Option Sym := fun i => if i = 11 then some (.bin .add (.ptr 2 0) (.var 32)) else none
def x15 : Nat → Option Sym := fun i => if i = 23 then some (.lit noneConst) else none
def x16 : Nat → Option Sym := fun i =>
  if i = 23 then some (.lit noneConst) else if i = 24 then some (.ptr 0 160) else none
def x18 : Nat → Option Sym := fun i =>
  if i = 23 then some (.lit noneConst) else if i = 24 then some (.ptr 0 160)
  else if i = 18 then some (.ptr 0 232) else none

/-! ## Cut points -/

def ret0 : Nat := addr% F6 + 0x40
def retS : List Nat := [addr% F6 + 0x80, addr% F6 + 0x108, addr% F6 + 0x134, addr% F6 + 0x160, addr% F6 + 0x18c, addr% F6 + 0x1b8,
  addr% F6 + 0x1e4, addr% F6 + 0x210, addr% F6 + 0x23c]
def ret9 : Nat := addr% F6 + 0x264
def ret10 : Nat := addr% F6 + 0x300
def ret11 : Nat := addr% F6 + 0x368
def ret12 : Nat := addr% F6 + 0x400
def ret13 : Nat := addr% F6 + 0x438
def ret14 : Nat := addr% F6 + 0x464
def ret15 : Nat := addr% F6 + 0x4a8
def ret16 : Nat := addr% F6 + 0x4e4
def ret17 : Nat := addr% F6 + 0x568
def ret18 : Nat := addr% F6 + 0x59c
def loop9 : Nat := addr% F6 + 0x2d0
def loop10 : Nat := addr% F6 + 0x334
def loop11 : Nat := addr% F6 + 0x39c

def cuts : List Nat :=
  ret0 :: retS ++ [ret9, ret10, ret11, ret12, ret13, ret14, ret15, ret16, ret17, ret18,
    loop9, loop10, loop11]

end ZesuExec.Fn.F6
