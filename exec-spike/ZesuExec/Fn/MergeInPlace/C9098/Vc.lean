import ZesuExec.Fn.MergeInPlace.C9098.Runs
import ZesuExec.Vc.Tactics

/-!
# `sort.block.mergeInPlace__anon_9098` in the obligation framework

Every assertion after the entry is `PreAt cfg img`, the pc, `Common` (which carries the
comparator's contract over `img` and `img.RoRange`), the four slots the entry spills
(`items + 11`, `items - 12`, `items`, `B.end`) and, for some items `G` and round `[as, ae)`:
`Items G`, the round's semantic state (`Round`, the searches' `First`/`Last`, `MidR` during the
rotation, `JoinR` after it), the registers (`RegsAre`), the live frame slots (`SlotsAre`) and
the search's copy of `A[0]` (`CopyAt`). At the comparator's return (`cFr`, `cLr`) `a0` is its
result on the probe and the copy.

The plan is over any image `img` (`zesu_plan R9098 (img) over image`; its runs are over `image`,
programme plan S38.5). The entry assertion carries the comparator's contract over `img` and
`img.RoRange`. The comparator (`ltC img`: its contract from the `PreAt img ∧ Contract img` it is
called with, and `Fn.Preserved`) returns to `cFr` and `cLr`.
Budgets: the rounds after this one (`Qf … Rb`) plus what is left of this one: `K` per unit of a
search's size (a probe is two short leaves and the comparator's `400`), `120` per swap of the
rotation, the last search `LST`. During the last search `as` is read from the slots
(`AsL`: `24·as₀`, `ae₀` and `mid` in `s6`; the round starts at `as₀ + mid - ae₀`).
-/

namespace ZesuExec.Fn.MergeInPlace.C9098
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.Rotate (revAt rev)

/-! ## The comparator -/

/-- `main.buildAccessedEntries__struct_5732.lt` over `img`: called where its `PreAt img` and its
contract over `img` hold (the caller's `Common`), it returns with `Post` and `Preserved`. -/
def ltC (img : Image) : Callee Machine img where
  entry := AeLessThan.entry
  bound := AeLessThan.bound
  Pre _ _ m := AeLessThan.PreAt img m ∧ AeLessThan.Contract img
  Post _ _ m m' := AeLessThan.Post m m' ∧ Fn.Preserved m m'
  spec _ _ := fun m hpc hpre => Fn.Reaches.preserve (hpre.2 m hpc hpre.1)

/-! ## Registers and slots (`p` = `a0` at the entry, `f` the frame) -/

abbrev f (m : Machine) : Word := frame cfg m

/-- The frame slots the entry writes: `p + 11`, `p - 12`, `p`, `B.end`. -/
def baseS (m : Machine) : List (Nat × Word) :=
  [(0x18, ptr m + w 11), (0x10, ptr m - w 12), (8, ptr m), (0, w (bE m))]

/-- The outer loop: `s2 = p`, `s3 = B.end`, `s5 = as`, `s1 = ae`. -/
def eqO (m : Machine) (as ae : Nat) : List (Nat × Word) :=
  [(18, ptr m), (19, w (bE m)), (21, w as), (9, w ae)]

/-- `binaryLast`: `s2 = p`, `s3 = B.end`, `s6 = ae`. -/
def eqL (m : Machine) (ae : Nat) : List (Nat × Word) :=
  [(18, ptr m), (19, w (bE m)), (22, w ae)]

/-- The rotation's slots: `24·as`, `ae`. -/
def rotS (as ae : Nat) : List (Nat × Word) := [(0x50, w (24 * as)), (0x28, w ae)]

/-- The 24 frame bytes at `d` are element `e` of `G`. -/
def CopyAt (mh : Machine) (fr : Word) (d : Nat) (G : Nat → Nat → Byte) (e : Nat) : Prop :=
  ∀ j < 24, mh.mem (fr + w (d + j)) = some (G e j)

/-- A frame slot as a number. -/
def sl (mh : Machine) (off : Nat) : Nat := u64 mh (mh.reg 2) off

/-- The last search's round start from the slots: `as₀ + mid - ae₀`. -/
def AsL (mh : Machine) (as : Nat) : Prop := sl mh 0x50 / 24 + ix mh 22 - sl mh 0x28 = as

/-! ## Assertions -/

section
variable (img : Image)

def At (pc : Nat) (m mh : Machine) : Prop :=
  PreAt cfg img m ∧ mh.pc.toNat = pc ∧ Common cfg img m mh ∧ SlotsAre mh (f m) (baseS m)

def FirstS (m : Machine) (G : Nat → Nat → Byte) (as ae curr size : Nat) : Prop :=
  Round cfg m G as ae ∧ as < ae ∧ First (cfg.key m) G (el G as) ae (bE m) curr size

def LastS (m : Machine) (G : Nat → Nat → Byte) (as ae curr size : Nat) : Prop :=
  JoinR cfg m G as ae ∧ ae < bE m ∧ Last (cfg.key m) G (el G as) as ae curr size

def aFv (m mh : Machine) : Prop := At img cFv m mh ∧ ∃ G as ae, Items m mh G ∧
  Round cfg m G as ae ∧ as < ae ∧ ae < bE m ∧ SlotsAre mh (f m) [(0x50, w (24 * as))] ∧
  RegsAre mh (eqO m as ae ++ [(10, w ae), (11, ptr m + w (24 * as))])

def aF (m mh : Machine) : Prop := At img cF m mh ∧ ∃ G as ae curr size, Items m mh G ∧
  FirstS m G as ae curr size ∧ 0 < size ∧ SlotsAre mh (f m) [(0x50, w (24 * as))] ∧
  CopyAt mh (f m) 0x58 G as ∧ RegsAre mh (eqO m as ae ++ [(22, w curr), (25, w size)])

def aFr (m mh : Machine) : Prop := At img cFr m mh ∧ ∃ G as ae curr size, Items m mh G ∧
  FirstS m G as ae curr size ∧ 0 < size ∧ SlotsAre mh (f m) [(0x50, w (24 * as))] ∧
  CopyAt mh (f m) 0x58 G as ∧
  RegsAre mh (eqO m as ae ++ [(22, w curr), (25, w size), (26, w (size / 2)),
    (10, AeLessThan.res (ltBy (cfg.key m) (el G (curr + size / 2)) (el G as)))])

def aR1 (m mh : Machine) : Prop := At img cR1 m mh ∧ ∃ G as ae mid i,
  Items m mh (revAt as (ae - as) i 0 G) ∧ MidR cfg m G as ae mid ∧ 2 * i + 2 ≤ ae - as ∧
  SlotsAre mh (f m) (rotS as ae ++ [(0x38, w (ae - as)), (0x48, w (8 * ae)), (0x40, w (32 * ae))]) ∧
  RegsAre mh [(21, w as), (22, w mid), (13, ptr m + w (24 * (as + i) + 11)),
    (14, ptr m + w (24 * (ae - 1 - i) + 12)), (15, ptr m + w (24 * (as + (ae - as) / 2) + 11))]

def aS1 (m mh : Machine) : Prop := At img cS1 m mh ∧ ∃ G as ae mid i,
  Items m mh (revAt ae (mid - ae) i 0 (rev as (ae - as) G)) ∧ MidR cfg m G as ae mid ∧
  2 * i + 2 ≤ mid - ae ∧
  SlotsAre mh (f m) (rotS as ae ++ [(0x20, w (mid - as)), (0x38, w (8 * mid)), (0x30, w (32 * mid))]) ∧
  RegsAre mh [(21, w as), (22, w mid), (10, ptr m + w (24 * (ae + i) + 11)),
    (11, ptr m + w (24 * (mid - 1 - i) + 12)), (15, ptr m + w (24 * (ae + (mid - ae) / 2) + 11))]

def aJ0 (m mh : Machine) : Prop := At img cJ0 m mh ∧ ∃ G as ae mid,
  Items m mh (rev ae (mid - ae) (rev as (ae - as) G)) ∧ MidR cfg m G as ae mid ∧
  SlotsAre mh (f m) (rotS as ae ++ [(0x20, w (mid - as)), (0x38, w (8 * mid)), (0x30, w (32 * mid))]) ∧
  RegsAre mh [(21, w as), (22, w mid)]

def aT1 (m mh : Machine) : Prop := At img cT1 m mh ∧ ∃ G as ae mid i,
  Items m mh (revAt as (mid - as) i 0 (rev ae (mid - ae) (rev as (ae - as) G))) ∧
  MidR cfg m G as ae mid ∧ 2 * i + 2 ≤ mid - as ∧ SlotsAre mh (f m) (rotS as ae) ∧
  RegsAre mh [(21, w as), (22, w mid), (10, ptr m + w (24 * (as + i) + 11)),
    (11, ptr m + w (24 * (mid - 1 - i) + 12)), (12, ptr m + w (24 * (as + (mid - as) / 2) + 11))]

def aJ (m mh : Machine) : Prop := At img cJ m mh ∧ ∃ G as ae mid,
  Items m mh (R3 G as ae mid) ∧ MidR cfg m G as ae mid ∧ SlotsAre mh (f m) (rotS as ae) ∧
  RegsAre mh [(21, w as), (22, w mid)]

def aLv (m mh : Machine) : Prop := At img cLv m mh ∧ ∃ G as ae, Items m mh G ∧
  JoinR cfg m G as ae ∧ ae < bE m ∧ AsL mh as ∧
  RegsAre mh (eqL m ae ++ [(10, w as), (12, ptr m + w (24 * as))])

def aL (m mh : Machine) : Prop := At img cL m mh ∧ ∃ G as ae curr size, Items m mh G ∧
  LastS m G as ae curr size ∧ 0 < size ∧ AsL mh as ∧ CopyAt mh (f m) 0x70 G as ∧
  RegsAre mh (eqL m ae ++ [(21, w curr), (23, w size)])

def aLr (m mh : Machine) : Prop := At img cLr m mh ∧ ∃ G as ae curr size, Items m mh G ∧
  LastS m G as ae curr size ∧ 0 < size ∧ AsL mh as ∧ CopyAt mh (f m) 0x70 G as ∧
  RegsAre mh (eqL m ae ++ [(21, w curr), (23, w size), (9, w (size / 2)),
    (10, AeLessThan.res (ltBy (cfg.key m) (el G as) (el G (curr + size / 2))))])

def aEp (m mh : Machine) : Prop := PreAt cfg img m ∧ mh.pc.toNat = cEp ∧ Common cfg img m mh ∧ ∃ G,
  Items m mh G ∧ MergeOf (cfg.key m) (X m) (Y m) (win G (aS m) (bE m))

end

/-! ## Budgets -/

def N (m : Machine) : Nat := bE m - aS m
/-- A probe's steps per unit of a search's size. -/
def K : Nat := 500
def ROT (m : Machine) : Nat := 120 * N m + 150
def LST (m : Machine) : Nat := K * N m + 100
def Rb (m : Machine) : Nat := K * N m + ROT m + LST m + 100
/-- The rounds after this one (`as` in `s5`). -/
def Q (m mh : Machine) : Nat := Qf (bE m) (ix mh 21) (Rb m)
/-- …during `binaryLast`. -/
def QL (m mh : Machine) : Nat := Qf (bE m) (sl mh 0x50 / 24 + ix mh 22 - sl mh 0x28) (Rb m)

def bFv (m mh : Machine) : Nat := Q m mh + ROT m + LST m + K * (ix mh 19 - ix mh 10) + 60
def bF (m mh : Machine) : Nat := Q m mh + ROT m + LST m + K * ix mh 25 + 30
def bFr (m mh : Machine) : Nat := Q m mh + ROT m + LST m + K * ix mh 26 + 80
def bR1 (m mh : Machine) : Nat := Q m mh + LST m + 120 * ((ix mh 15 - ix mh 13) / 24) +
  120 * ((ix mh 22 - sl mh 0x28) / 2) + 120 * ((ix mh 22 - ix mh 21) / 2) + 60
def bS1 (m mh : Machine) : Nat := Q m mh + LST m + 120 * ((ix mh 15 - ix mh 10) / 24) +
  120 * ((ix mh 22 - ix mh 21) / 2) + 50
def bJ0 (m mh : Machine) : Nat := Q m mh + LST m + 120 * ((ix mh 22 - ix mh 21) / 2) + 60
def bT1 (m mh : Machine) : Nat := Q m mh + LST m + 120 * ((ix mh 12 - ix mh 10) / 24) + 30
def bJ (m mh : Machine) : Nat := Q m mh + LST m + 40
def bLv (m mh : Machine) : Nat := QL m mh + K * (ix mh 22 - ix mh 10) + 60
def bL (m mh : Machine) : Nat := QL m mh + K * ix mh 23 + 30
def bLr (m mh : Machine) : Nat := QL m mh + K * ix mh 9 + 80

/-! ## The plan -/

section
variable (img : Image)

/-- The entry: `PreAt cfg img`, the comparator's contract over `img` and `img.RoRange`. -/
def xE : Cut Machine where
  pc := entry
  S := S0 cfg
  A := fun m mh => mh = m ∧ mh.pc.toNat = entry ∧ PreAt cfg img m ∧ AeLessThan.Contract img ∧
    img.RoRange
  env := fun m _ => env0 cfg m
  budget := fun _ _ => bound

def xFv : Cut Machine := ⟨cFv, SP cfg 11, aFv img, fun _ mh => envP cfg 11 mh, bFv⟩
def xF : Cut Machine := ⟨cF, SN, aF img, fun _ mh => envN mh, bF⟩
def xFr : Cut Machine := ⟨cFr, SF cfg, aFr img, fun _ mh => envF cfg mh, bFr⟩
def xR1 : Cut Machine := ⟨cR1, SR cfg 13 14, aR1 img, fun _ mh => envR cfg 13 14 mh, bR1⟩
def xS1 : Cut Machine := ⟨cS1, SR cfg 10 11, aS1 img, fun _ mh => envR cfg 10 11 mh, bS1⟩
def xJ0 : Cut Machine := ⟨cJ0, SF cfg, aJ0 img, fun _ mh => envF cfg mh, bJ0⟩
def xT1 : Cut Machine := ⟨cT1, SR cfg 10 11, aT1 img, fun _ mh => envR cfg 10 11 mh, bT1⟩
def xJ : Cut Machine := ⟨cJ, SF cfg, aJ img, fun _ mh => envF cfg mh, bJ⟩
def xLv : Cut Machine := ⟨cLv, SP cfg 12, aLv img, fun _ mh => envP cfg 12 mh, bLv⟩
def xL : Cut Machine := ⟨cL, SN, aL img, fun _ mh => envN mh, bL⟩
def xLr : Cut Machine := ⟨cLr, SF cfg, aLr img, fun _ mh => envF cfg mh, bLr⟩
def xEp : Cut Machine where
  pc := cEp
  S := SE cfg
  A := aEp img
  env := fun m mh => envE cfg m mh
  budget := fun _ _ => 20

def vcPlan : Plan Machine img where
  cuts := [xE img, xFv img, xF img, xFr img, xR1 img, xS1 img, xJ0 img, xT1 img, xJ img, xLv img,
    xL img, xLr img, xEp img]
  fuel := 400
  leaves := fun pc =>
    if pc = entry then runE_leaves else if pc = cFv then runFv_leaves
    else if pc = cF then runF_leaves else if pc = cFr then runFr_leaves
    else if pc = cR1 then runR1_leaves else if pc = cS1 then runS1_leaves
    else if pc = cJ0 then runJ0_leaves else if pc = cT1 then runT1_leaves
    else if pc = cJ then runJ_leaves else if pc = cLv then runLv_leaves
    else if pc = cL then runL_leaves else if pc = cLr then runLr_leaves
    else if pc = cEp then runEp_leaves else []
  callee := fun r => if r = cFr ∨ r = cLr then some (ltC img) else none
  Post := Post cfg

end

zesu_plan R9098 (img) over image := vcPlan img

end ZesuExec.Fn.MergeInPlace.C9098
