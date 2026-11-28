import ZesuExec.Fn.MergeInPlace.C10916.Runs
import ZesuExec.Fn.MergeInPlace.C10916.Gen
import ZesuExec.Vc.Tactics

/-!
# `sort.block.mergeInPlace__anon_10916` in the obligation framework

The assertions are the family's (`Round`, `First`, `MidR`, `JoinR`, `Last` over the items `G`
and the logical variables `as`, `ae`, `mid`, `curr`, `size`, `i`), as in `__anon_11564`. The
machine half — which register or frame slot holds which variable at each cut — is the generated
`Gen.lean` (`gR_<cut>`, `gS_<cut>`, `gS_common`; from the S23 table, the rest by hand, see
`famconf.json`). The searches' latches carry the comparison's result in `t1`.

Budgets as in `__anon_11564` with a probe costing at most `K` = 40 steps per unit of a search's
size; during the rotation and the last search `as` is read from frame slots (`QS`, `QL`).
-/

namespace ZesuExec.Fn.MergeInPlace.C10916
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Fn.MergeInPlace
open ZesuExec.Fn.Rotate (revAt rev)

abbrev f (m : Machine) : Word := frame cfg m

/-! ## Assertions -/

/-- What every cut after the prologue states. -/
def At (pc : Nat) (m mh : Machine) : Prop :=
  Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧ SlotsAre mh (f m) (gS_common m)

def FirstS (m : Machine) (G : Nat → Nat → Byte) (as ae curr size : Nat) : Prop :=
  Round cfg m G as ae ∧ as < ae ∧ First (cfg.key m) G (el G as) ae (bE m) curr size

def LastS (m : Machine) (G : Nat → Nat → Byte) (as ae curr size : Nat) : Prop :=
  JoinR cfg m G as ae ∧ ae < bE m ∧ Last (cfg.key m) G (el G as) as ae curr size

/-- A frame slot as a number. -/
def sl (mh : Machine) (off : Nat) : Nat := u64 mh (mh.reg 2) off

/-- The last search's `as` from the slots: `mid - ae + as` of the rotation. -/
def AsL (mh : Machine) (as : Nat) : Prop := sl mh 0x48 - sl mh 0x30 + sl mh 0x50 = as

def aOut (m mh : Machine) : Prop := At cOut m mh ∧ ∃ G as ae, Items m mh G ∧
  Round cfg m G as ae ∧ as < ae ∧ RegsAre mh (gR_cOut m as ae)

def aFv (m mh : Machine) : Prop := At cFv m mh ∧ ∃ G as ae, Items m mh G ∧
  Round cfg m G as ae ∧ as < ae ∧ ae < bE m ∧ SlotsAre mh (f m) (gS_cFv as) ∧
  RegsAre mh (gR_cFv m as ae)

def aF (m mh : Machine) : Prop := At cF m mh ∧ ∃ G as ae curr size, Items m mh G ∧
  FirstS m G as ae curr size ∧ 0 < size ∧ SlotsAre mh (f m) (gS_cF as) ∧
  RegsAre mh (gR_cF m G as ae curr size)

def aFp (m mh : Machine) : Prop := At cFp m mh ∧ ∃ G as ae curr size, Items m mh G ∧
  FirstS m G as ae curr size ∧ 0 < size ∧ SlotsAre mh (f m) (gS_cFp as) ∧
  RegsAre mh (gR_cFp m G as ae curr size)

def aFj (m mh : Machine) : Prop := At cFj m mh ∧ ∃ G as ae curr size, Items m mh G ∧
  FirstS m G as ae curr size ∧ 0 < size ∧ SlotsAre mh (f m) (gS_cFj as) ∧
  RegsAre mh (gR_cFj m G as ae curr size)

def aR0 (m mh : Machine) : Prop := At cR0 m mh ∧ ∃ G as ae mid, Items m mh G ∧
  MidR cfg m G as ae mid ∧ SlotsAre mh (f m) (gS_cR0 as) ∧ RegsAre mh (gR_cR0 as ae mid)

def aR1 (m mh : Machine) : Prop := At cR1 m mh ∧ ∃ G as ae mid i,
  Items m mh (revAt as (ae - as) i 0 G) ∧ MidR cfg m G as ae mid ∧ 2 * i + 2 ≤ ae - as ∧
  SlotsAre mh (f m) (gS_cR1 m as ae mid) ∧ RegsAre mh (gR_cR1 m as ae i)

def aS0 (m mh : Machine) : Prop := At cS0 m mh ∧ ∃ G as ae mid,
  Items m mh (rev as (ae - as) G) ∧ MidR cfg m G as ae mid ∧ SlotsAre mh (f m) (gS_cS0 as ae mid)

def aS1 (m mh : Machine) : Prop := At cS1 m mh ∧ ∃ G as ae mid i,
  Items m mh (revAt ae (mid - ae) i 0 (rev as (ae - as) G)) ∧ MidR cfg m G as ae mid ∧
  2 * i + 2 ≤ mid - ae ∧ SlotsAre mh (f m) (gS_cS1 m as ae mid) ∧ RegsAre mh (gR_cS1 m ae mid i)

def aT0 (m mh : Machine) : Prop := At cT0 m mh ∧ ∃ G as ae mid,
  Items m mh (rev ae (mid - ae) (rev as (ae - as) G)) ∧ MidR cfg m G as ae mid ∧
  SlotsAre mh (f m) (gS_cT0 as ae mid)

def aT1 (m mh : Machine) : Prop := At cT1 m mh ∧ ∃ G as ae mid i,
  Items m mh (revAt as (mid - as) i 0 (rev ae (mid - ae) (rev as (ae - as) G))) ∧
  MidR cfg m G as ae mid ∧ 2 * i + 2 ≤ mid - as ∧
  SlotsAre mh (f m) (gS_cT1 m as ae mid) ∧ RegsAre mh (gR_cT1 m as mid i)

def aJ (m mh : Machine) : Prop := At cJ m mh ∧ ∃ G as ae mid,
  Items m mh (R3 G as ae mid) ∧ MidR cfg m G as ae mid ∧ SlotsAre mh (f m) (gS_cJ as ae mid)

def aLv (m mh : Machine) : Prop := At cLv m mh ∧ ∃ G as ae, Items m mh G ∧
  JoinR cfg m G as ae ∧ ae < bE m ∧ AsL mh as ∧ SlotsAre mh (f m) (gS_cLv ae) ∧
  RegsAre mh (gR_cLv m as ae)

def aL (m mh : Machine) : Prop := At cL m mh ∧ ∃ G as ae curr size, Items m mh G ∧
  LastS m G as ae curr size ∧ 0 < size ∧ AsL mh as ∧ SlotsAre mh (f m) (gS_cL ae) ∧
  RegsAre mh (gR_cL m G as ae curr size)

def aLp (m mh : Machine) : Prop := At cLp m mh ∧ ∃ G as ae curr size, Items m mh G ∧
  LastS m G as ae curr size ∧ 0 < size ∧ AsL mh as ∧ SlotsAre mh (f m) (gS_cLp ae) ∧
  RegsAre mh (gR_cLp m G as ae curr size)

def aLj (m mh : Machine) : Prop := At cLj m mh ∧ ∃ G as ae curr size, Items m mh G ∧
  LastS m G as ae curr size ∧ 0 < size ∧ AsL mh as ∧ SlotsAre mh (f m) (gS_cLj ae) ∧
  RegsAre mh (gR_cLj m G as ae curr size)

def aEp (m mh : Machine) : Prop := Pre cfg m ∧ mh.pc.toNat = cEp ∧ Common cfg m mh ∧ ∃ G,
  Items m mh G ∧ MergeOf (cfg.key m) (X m) (Y m) (win G (aS m) (bE m))

/-! ## Budgets -/

def N (m : Machine) : Nat := bE m - aS m
/-- A probe's steps per unit of a search's size. -/
def K : Nat := 40
def ROT (m : Machine) : Nat := 140 * N m + 100
def LST (m : Machine) : Nat := K * N m + 100
def Rb (m : Machine) : Nat := K * N m + ROT m + LST m + 100
/-- The rounds after this one (`as` in `t5`). -/
def Q (m mh : Machine) : Nat := Qf (bE m) (ix mh 30) (Rb m)
/-- …during the rotation (`as` in slot `0x50`). -/
def QS (m mh : Machine) : Nat := Qf (bE m) (sl mh 0x50) (Rb m)
/-- …during `binaryLast`. -/
def QL (m mh : Machine) : Nat := Qf (bE m) (sl mh 0x48 - sl mh 0x30 + sl mh 0x50) (Rb m)

def bound : Nat := 2 ^ 100

def bOut (m mh : Machine) : Nat := Q m mh + Rb m + 20
def bFv (m mh : Machine) : Nat := Q m mh + ROT m + LST m + K * (ix mh 29 - ix mh 15) + 40
def bF (m mh : Machine) : Nat := Q m mh + ROT m + LST m + K * ix mh 14 + 30
def bFp (m mh : Machine) : Nat := Q m mh + ROT m + LST m + K * ix mh 14 + 25
def bFj (m mh : Machine) : Nat := Q m mh + ROT m + LST m + K * ix mh 15 + 40
def bR0 (m mh : Machine) : Nat := Q m mh + ROT m + LST m
def bR1 (m mh : Machine) : Nat := QS m mh + LST m + 140 * ((sl mh 0x60 - ix mh 7) / 32) +
  140 * ((sl mh 0x48 - sl mh 0x30) / 2) + 140 * ((sl mh 0x48 - sl mh 0x50) / 2) + 60
def bS0 (m mh : Machine) : Nat := QS m mh + LST m +
  140 * ((sl mh 0x48 - sl mh 0x30) / 2) + 140 * ((sl mh 0x48 - sl mh 0x50) / 2) + 60
def bS1 (m mh : Machine) : Nat := QS m mh + LST m + 140 * ((sl mh 0x60 - ix mh 28) / 32) +
  140 * (sl mh 0x28 / 2) + 40
def bT0 (m mh : Machine) : Nat := QS m mh + LST m + 140 * (sl mh 0x28 / 2) + 30
def bT1 (m mh : Machine) : Nat := QS m mh + LST m + 140 * ((sl mh 0x58 - ix mh 5) / 32) + 10
def bJ (m mh : Machine) : Nat := QS m mh + LST m
def bLv (m mh : Machine) : Nat := QL m mh + K * (ix mh 31 - ix mh 15) + 50
def bL (m mh : Machine) : Nat := QL m mh + K * ix mh 14 + 30
def bLp (m mh : Machine) : Nat := QL m mh + K * ix mh 14 + 25
def bLj (m mh : Machine) : Nat := QL m mh + K * ix mh 15 + 50

/-! ## The plan -/

def xE : Cut Machine where
  pc := entry
  S := S0 cfg
  A := fun m mh => mh = m ∧ mh.pc.toNat = entry ∧ Pre cfg m
  env := fun m _ => env0 cfg m
  budget := fun _ _ => bound

def xOut : Cut Machine := ⟨cOut, SF cfg, aOut, fun _ mh => envF cfg mh, bOut⟩
def xFv : Cut Machine := ⟨cFv, SP cfg 13 [], aFv, fun _ mh => envP cfg 13 mh, bFv⟩
def xF : Cut Machine := ⟨cF, SN, aF, fun _ mh => envN mh, bF⟩
def xFp : Cut Machine := ⟨cFp, SP cfg 6 [], aFp, fun _ mh => envP cfg 6 mh, bFp⟩
def xFj : Cut Machine := ⟨cFj, SN, aFj, fun _ mh => envN mh, bFj⟩
def xR0 : Cut Machine := ⟨cR0, SF cfg, aR0, fun _ mh => envF cfg mh, bR0⟩
def xR1 : Cut Machine := ⟨cR1, SR3 cfg 7 28, aR1, fun _ mh => envR3 cfg 7 28 mh, bR1⟩
def xS0 : Cut Machine := ⟨cS0, SF cfg, aS0, fun _ mh => envF cfg mh, bS0⟩
def xS1 : Cut Machine := ⟨cS1, SR3 cfg 28 29, aS1, fun _ mh => envR3 cfg 28 29 mh, bS1⟩
def xT0 : Cut Machine := ⟨cT0, SF cfg, aT0, fun _ mh => envF cfg mh, bT0⟩
def xT1 : Cut Machine := ⟨cT1, SR3 cfg 5 6, aT1, fun _ mh => envR3 cfg 5 6 mh, bT1⟩
def xJ : Cut Machine := ⟨cJ, SF cfg, aJ, fun _ mh => envF cfg mh, bJ⟩
def xLv : Cut Machine := ⟨cLv, SP cfg 13 [], aLv, fun _ mh => envP cfg 13 mh, bLv⟩
def xL : Cut Machine := ⟨cL, SN, aL, fun _ mh => envN mh, bL⟩
def xLp : Cut Machine := ⟨cLp, SP cfg 6 [], aLp, fun _ mh => envP cfg 6 mh, bLp⟩
def xLj : Cut Machine := ⟨cLj, SN, aLj, fun _ mh => envN mh, bLj⟩
def xEp : Cut Machine where
  pc := cEp
  S := SE cfg
  A := aEp
  env := fun m mh => envE cfg m mh
  budget := fun _ _ => 15

def vcPlan : Plan Machine zesuImage where
  cuts := [xE, xOut, xFv, xF, xFp, xFj, xR0, xR1, xS0, xS1, xT0, xT1, xJ, xLv, xL, xLp, xLj, xEp]
  fuel := 400
  leaves := fun pc =>
    if pc = entry then runE_leaves else if pc = cOut then runOut_leaves
    else if pc = cFv then runFv_leaves else if pc = cF then runF_leaves
    else if pc = cFp then runFp_leaves else if pc = cFj then runFj_leaves
    else if pc = cR0 then runR0_leaves else if pc = cR1 then runR1_leaves
    else if pc = cS0 then runS0_leaves else if pc = cS1 then runS1_leaves
    else if pc = cT0 then runT0_leaves else if pc = cT1 then runT1_leaves
    else if pc = cJ then runJ_leaves else if pc = cLv then runLv_leaves
    else if pc = cL then runL_leaves else if pc = cLp then runLp_leaves
    else if pc = cLj then runLj_leaves else if pc = cEp then runEp_leaves else []
  callee := fun _ => none
  Post := Post cfg

zesu_plan R10916 := vcPlan

zesu_auto R10916

end ZesuExec.Fn.MergeInPlace.C10916
