import ZesuExec.Fn.SortBlock.C10553.Ip3Items
import ZesuExec.Fn.SortBlock.C10553.Ip3Runs

/-!
# `sort.block.block__anon_10553`: the pair loop's interior forms (programme plan S28, phase P3)

Generated (`/tmp/ip3gen/gen.py` from the table `tab.py`; regenerate rather than edit by hand).
One phase per reachable interior cut point of the pair loop (`I3`; the head cuts `B10553+0x3f2c`,
`B10553+0x3f00`, `B10553+0x3edc` are `ihF` of `Ip3Forms.lean`): the setup (comparisons, tagging,
`firstA` into the cache or `buffer2`), the rolling loop (loop head, the drop: binary search,
`minA` scan, `blockSwap`, tag swap-back, `mergeExternal`/`mergeInternal`, copy, `B_remaining`;
the uneven last B block's three reversals; the roll), the final merge. `B10553+0x4580` has two
phases (`b450a`: `minA ≠ blockA.start`, two-region state; `b450b`: `minA = blockA.start`, one
region). The form `i3F ph` has 16 logical variables (`Ip3Items.lean`); its registers and frame
slots are the ones live at the cut (`~/.cache/zesu-tmp/s28/w/live.py`), its items `I3.P`.

Budgets (`I3.bud`): the pair's floor `bF e` (= `ihF`'s `done` budget at `e = B.end`, slot 192)
plus the pair's remaining work: the rolling potential `psi` (`2^14` per element from `lastA` and
from `blockA` to `B.end`, `2^14` more per element from `blockA` until the uneven rotation, `2^9`
per element of `lastB`), each sub-step's work left (`2^11` per element moved or merged, `2^9`
per `minA` comparison, `9`–`10` per byte of a byte loop), the merge's `2^11` per element left.

The 31 cut points of `mergeInPlace` (drop and final) and of the plain-rotation arm are unreachable
(`buffer2` exists whenever `lastA > 512`, slot 248 = 1): `cu3` with assertion `False`.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy Inv MergeOf Sorted)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

section
variable (m : Machine) (x : Vars)
abbrev xa : Nat := (xP m x).a
abbrev xmA : Nat := (xP m x).mA
abbrev xe : Nat := (xP m x).e
abbrev xK : Nat := (xP m x).K
abbrev xf : Nat := (xP m x).f
abbrev xn : Nat := (xP m x).n
abbrev xb2s : Nat := (xP m x).b2s
end

/-! ## Budget readers -/

/-- Register `r`, frame slot `o`, `−r`, `r − r'` as numbers. -/
def rN (r : Nat) (mh : Machine) : Nat := (mh.reg (Fin.ofNat 32 r)).toNat
def sN (o : Nat) (m mh : Machine) : Nat := MergeInPlace.u64 mh (frame cfg m) o
def tN (r : Nat) (mh : Machine) : Nat := (0 - mh.reg (Fin.ofNat 32 r)).toNat
def wd (r r' : Nat) (mh : Machine) : Nat := (mh.reg (Fin.ofNat 32 r) - mh.reg (Fin.ofNat 32 r')).toNat

/-- The pair's floor: `ihF`'s `done` budget with `B.end = eN`. -/
def bF (eN : Nat) (m mh : Machine) : Nat := bI0 m mh + 2 ^ 29 * (len m - eN) + 2 ^ 20 + 64

/-- The rolling potential: `lastA.start = la`, `blockA.start = bs`, `u` (the uneven rotation still
possible), `lastB`'s length. -/
def psi (e la bs : Nat) (u : Bool) (lbl : Nat) : Nat :=
  2 ^ 14 * (e - la) + 2 ^ 14 * (e - bs) + (if u then 2 ^ 14 * (e - bs) else 0) + 2 ^ 9 * lbl + 2 ^ 22

/-! ## Phases -/

inductive I3
  | aed0 | af2c | af6c | af88 | afd4 | afe4 | b020 | b048 | b07c | b09c | b0c8 | b258 | b29c | b300 | b33c | b380 | b3a0 | b3c0 | b62c | b644 | b410 | b43c | b450a | b450b | b48c | b4fc | b540 | b554 | b570 | b594 | b92c | b958 | b964 | b9b8 | baf4 | bb08 | bb50 | bb60 | b2b4 | bbe8 | bc64 | bc84 | bcac | bd28 | be50 | be64 | bef8 | bf10 | bf54 | bf64 | bf90 | bfa0 | bfb0 | bfdc | c050 | c064 | b0f0 | c0e4 | c120 | c150 | c164 | c180 | c1a4 | c254 | c280 | c2f0 | c360 | c380 | c39c | c430 | c500 | c540 | c554
  deriving DecidableEq, Repr

/-- The phase's cut point. -/
def I3.pc : I3 → Nat
  | .aed0 => addr% B10553 + 0x4000
  | .af2c => addr% B10553 + 0x405c
  | .af6c => addr% B10553 + 0x409c
  | .af88 => addr% B10553 + 0x40b8
  | .afd4 => addr% B10553 + 0x4104
  | .afe4 => addr% B10553 + 0x4114
  | .b020 => addr% B10553 + 0x4150
  | .b048 => addr% B10553 + 0x4178
  | .b07c => addr% B10553 + 0x41ac
  | .b09c => addr% B10553 + 0x41cc
  | .b0c8 => addr% B10553 + 0x41f8
  | .b258 => addr% B10553 + 0x4388
  | .b29c => addr% B10553 + 0x43cc
  | .b300 => addr% B10553 + 0x4430
  | .b33c => addr% B10553 + 0x446c
  | .b380 => addr% B10553 + 0x44b0
  | .b3a0 => addr% B10553 + 0x44d0
  | .b3c0 => addr% B10553 + 0x44f0
  | .b62c => addr% B10553 + 0x475c
  | .b644 => addr% B10553 + 0x4774
  | .b410 => addr% B10553 + 0x4540
  | .b43c => addr% B10553 + 0x456c
  | .b450a => addr% B10553 + 0x4580
  | .b450b => addr% B10553 + 0x4580
  | .b48c => addr% B10553 + 0x45bc
  | .b4fc => addr% B10553 + 0x462c
  | .b540 => addr% B10553 + 0x4670
  | .b554 => addr% B10553 + 0x4684
  | .b570 => addr% B10553 + 0x46a0
  | .b594 => addr% B10553 + 0x46c4
  | .b92c => addr% B10553 + 0x4a5c
  | .b958 => addr% B10553 + 0x4a88
  | .b964 => addr% B10553 + 0x4a94
  | .b9b8 => addr% B10553 + 0x4ae8
  | .baf4 => addr% B10553 + 0x4c24
  | .bb08 => addr% B10553 + 0x4c38
  | .bb50 => addr% B10553 + 0x4c80
  | .bb60 => addr% B10553 + 0x4c90
  | .b2b4 => addr% B10553 + 0x43e4
  | .bbe8 => addr% B10553 + 0x4d18
  | .bc64 => addr% B10553 + 0x4d94
  | .bc84 => addr% B10553 + 0x4db4
  | .bcac => addr% B10553 + 0x4ddc
  | .bd28 => addr% B10553 + 0x4e58
  | .be50 => addr% B10553 + 0x4f80
  | .be64 => addr% B10553 + 0x4f94
  | .bef8 => addr% B10553 + 0x5028
  | .bf10 => addr% B10553 + 0x5040
  | .bf54 => addr% B10553 + 0x5084
  | .bf64 => addr% B10553 + 0x5094
  | .bf90 => addr% B10553 + 0x50c0
  | .bfa0 => addr% B10553 + 0x50d0
  | .bfb0 => addr% B10553 + 0x50e0
  | .bfdc => addr% B10553 + 0x510c
  | .c050 => addr% B10553 + 0x5180
  | .c064 => addr% B10553 + 0x5194
  | .b0f0 => addr% B10553 + 0x4220
  | .c0e4 => addr% B10553 + 0x5214
  | .c120 => addr% B10553 + 0x5250
  | .c150 => addr% B10553 + 0x5280
  | .c164 => addr% B10553 + 0x5294
  | .c180 => addr% B10553 + 0x52b0
  | .c1a4 => addr% B10553 + 0x52d4
  | .c254 => addr% B10553 + 0x5384
  | .c280 => addr% B10553 + 0x53b0
  | .c2f0 => addr% B10553 + 0x5420
  | .c360 => addr% B10553 + 0x5490
  | .c380 => addr% B10553 + 0x54b0
  | .c39c => addr% B10553 + 0x54cc
  | .c430 => addr% B10553 + 0x5560
  | .c500 => addr% B10553 + 0x5630
  | .c540 => addr% B10553 + 0x5670
  | .c554 => addr% B10553 + 0x5684

/-- The phase's registers. -/
def I3.regs (m : Machine) (x : Vars) : I3 → List (Nat × Word)
  | .aed0 => [(7, w (xe m x)), (9, ptr m + w 0), (11, w (pa m (x 1) (x 0) (x 2))), (18, w (2 ^ 64 - 104)), (19, w (xa m x)), (22, w (xmA m x)), (23, w (xK m x)), (24, w (xe m x)), (25, pm m), (27, w 104), (28, w (pnn m (x 1) (x 0) (x 2))), (29, pfl m (x 1) (x 0) (x 2))]
  | .af2c => [(7, w (xe m x)), (9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xa m x)), (22, w (xmA m x)), (23, w (xK m x)), (24, w (xe m x)), (25, pm m), (27, w 104), (28, w (pnn m (x 1) (x 0) (x 2))), (29, pfl m (x 1) (x 0) (x 2))]
  | .af6c => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xa m x)), (20, ip m (xa m x)), (22, w (xmA m x)), (23, w (xK m x)), (24, w (xe m x)), (25, pm m), (27, w 104)]
  | .af88 => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xa m x)), (20, ip m (xa m x)), (22, w (xmA m x)), (23, w (xK m x)), (24, w (xe m x)), (25, pm m), (27, w 104)]
  | .afd4 => [(9, ptr m + w 0), (10, w (xf m x)), (11, ip m (x 10)), (12, w ((xa m x) + (xf m x) + x 10 * (xK m x))), (18, w (2 ^ 64 - 104)), (19, w (xa m x)), (20, ip m (xa m x)), (22, w (xmA m x)), (23, w (xK m x)), (24, w (xe m x)), (25, pm m), (26, w ((xmA m x) - (xa m x))), (27, w 104), (29, w ((xa m x) + (xf m x)))]
  | .afe4 => [(9, ptr m + w 0), (10, w (xf m x)), (11, ip m (x 10)), (12, w ((xa m x) + (xf m x) + x 10 * (xK m x))), (13, w (x 11)), (14, ip m ((xa m x) + (xf m x) + x 10 * (xK m x))), (15, ip m (x 10) + w (x 11)), (18, w (2 ^ 64 - 104)), (19, w (xa m x)), (20, ip m (xa m x)), (22, w (xmA m x)), (23, w (xK m x)), (24, w (xe m x)), (25, pm m), (26, w ((xmA m x) - (xa m x))), (27, w 104), (29, w ((xa m x) + (xf m x)))]
  | .b020 => [(9, ptr m + w 0), (10, w (xf m x)), (18, w (2 ^ 64 - 104)), (19, w (xa m x)), (20, ip m (xa m x)), (21, w (min (xK m x) ((xe m x) - (xmA m x)))), (22, w (xmA m x)), (23, w (xK m x)), (24, w (xe m x)), (25, pm m), (26, w ((xmA m x) - (xa m x))), (27, w 104), (29, w ((xa m x) + (xf m x)))]
  | .b048 => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xa m x)), (20, w ((xa m x) + (xf m x))), (21, w (min (xK m x) ((xe m x) - (xmA m x)))), (22, w (xmA m x)), (23, w (xK m x)), (24, w (xe m x)), (25, pm m), (26, w ((xmA m x) - (xa m x))), (27, w 104)]
  | .b07c => [(9, ptr m + w 0), (10, w (xf m x)), (11, w (x 10)), (12, ip m ((xb2s m x) + x 10)), (18, w (2 ^ 64 - 104)), (19, w (xa m x)), (20, ip m ((xa m x) + x 10)), (21, w (min (xK m x) ((xe m x) - (xmA m x)))), (22, w (xmA m x)), (23, w (xK m x)), (24, w (xe m x)), (25, pm m), (26, w ((xmA m x) - (xa m x))), (27, w 104), (29, w ((xa m x) + (xf m x)))]
  | .b09c => [(9, ptr m + w 0), (10, w (xf m x)), (11, w (x 10)), (12, ip m ((xb2s m x) + x 10)), (13, ip m ((xb2s m x) + x 10 + 1)), (14, ip m ((xa m x) + x 10) + w (x 11)), (15, ip m ((xb2s m x) + x 10) + w (x 11)), (18, w (2 ^ 64 - 104)), (19, w (xa m x)), (20, ip m ((xa m x) + x 10)), (21, w (min (xK m x) ((xe m x) - (xmA m x)))), (22, w (xmA m x)), (23, w (xK m x)), (24, w (xe m x)), (25, pm m), (26, w ((xmA m x) - (xa m x))), (27, w 104), (29, w ((xa m x) + (xf m x)))]
  | .b0c8 => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xa m x)), (21, w (min (xK m x) ((xe m x) - (xmA m x)))), (22, w (xmA m x)), (23, w (xK m x)), (24, w (xe m x)), (25, pm m), (26, w ((xmA m x) - (xa m x))), (27, w 104), (29, w ((xa m x) + (xf m x)))]
  | .b258 => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (21, w (x 8)), (22, w (x 6)), (24, w (x 9)), (25, pm m), (26, w (xlb1 m x)), (27, w 104), (29, w (xbs m x)), (30, w ((xla m x) + (xll m x))), (31, w (x 7))]
  | .b29c => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (22, w (xlb0 m x)), (24, w (x 9)), (25, pm m), (26, w (xlb1 m x)), (27, w 104), (29, w (xbs m x)), (30, w ((xla m x) + (xll m x)))]
  | .b300 => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (22, w (xlb0 m x)), (24, w (x 9)), (25, pm m), (26, w (xlb1 m x)), (27, w 104), (29, w (xbs m x)), (30, w ((xla m x) + (xll m x)))]
  | .b33c => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (20, w (104 * (xbs m x))), (21, w (x 5)), (22, w (xlb0 m x)), (23, w (104 * x 9)), (24, w (x 9)), (25, pm m), (26, w (xlb1 m x)), (27, w 104)]
  | .b380 => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (20, w (104 * (xbs m x))), (21, w (x 5)), (22, w (xlb0 m x)), (25, pm m), (26, w (xlb1 m x)), (27, w 104)]
  | .b3a0 => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (20, w (104 * (xbs m x))), (21, w (x 11)), (23, w (xK m x)), (24, w (x 10)), (25, pm m), (26, w (xbs m x)), (27, w 104)]
  | .b3c0 => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (20, w (104 * (xbs m x))), (21, w (x 11)), (22, w (x 11 / 2)), (23, w (xK m x)), (24, w (x 10)), (25, pm m), (26, w (xbs m x)), (27, w 104)]
  | .b62c => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (20, w (104 * (xbs m x))), (21, w (x 11)), (22, w ((xbs m x) + x 12 * (xK m x))), (23, w (xK m x)), (24, w (x 10)), (25, pm m), (26, w (xbs m x)), (27, w 104)]
  | .b644 => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (20, w (104 * (xbs m x))), (21, w (x 11)), (22, w ((xbs m x) + x 12 * (xK m x))), (23, w (xK m x)), (24, w (x 10)), (25, pm m), (26, w (xbs m x)), (27, w 104)]
  | .b410 => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (20, w (104 * (xbs m x))), (21, w (x 11)), (23, w (xK m x)), (24, w (x 10)), (25, pm m), (26, w (xbs m x)), (27, w 104)]
  | .b43c => [(5, w ((xla m x) + (xll m x))), (6, w ((xbs m x) - x 10)), (9, ptr m + w 0), (10, ip m (x 11 + x 12)), (13, w (x 12)), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (20, ip m (xbs m x)), (21, w ((xK m x) - 1)), (23, w (xK m x)), (24, w (x 10)), (25, pm m), (26, w (xbs m x)), (27, w 104)]
  | .b450a => [(5, w ((xla m x) + (xll m x))), (6, w ((xbs m x) - x 10)), (9, ptr m + w 0), (10, ip m (x 11 + x 12)), (11, w (x 12)), (12, w (x 13)), (13, ip m ((xbs m x) + x 12)), (14, ip m (x 11 + x 12) + w (x 13)), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (20, ip m (xbs m x)), (21, w ((xK m x) - 1)), (23, w (xK m x)), (24, w (x 10)), (25, pm m), (26, w (xbs m x)), (27, w 104)]
  | .b450b => [(5, w ((xla m x) + (xll m x))), (6, w ((xbs m x) - x 10)), (9, ptr m + w 0), (10, ip m (x 11 + x 12)), (11, w (x 12)), (12, w (x 13)), (13, ip m ((xbs m x) + x 12)), (14, ip m (x 11 + x 12) + w (x 13)), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (20, ip m (xbs m x)), (21, w ((xK m x) - 1)), (23, w (xK m x)), (24, w (x 10)), (25, pm m), (26, w (xbs m x)), (27, w 104)]
  | .b48c => [(5, w ((xla m x) + (xll m x))), (6, w ((xbs m x) - x 10)), (9, ptr m + w 0), (10, w (x 13)), (11, ip m (x 9) + w (x 13)), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (20, ip m (xbs m x)), (21, w ((xK m x) - 1)), (23, w (xK m x)), (24, w (x 10)), (25, pm m), (26, w (xbs m x)), (27, w 104)]
  | .b4fc => [(5, w ((xla m x) + (xll m x) + x 13)), (9, ptr m + w 0), (11, w (x 12)), (13, neg (x 10)), (18, w (2 ^ 64 - 104)), (19, w ((xla m x) + x 12 + x 13)), (20, ip m (xbs m x)), (24, w (x 10)), (27, w 104)]
  | .b540 => [(9, ptr m + w 0), (10, neg (x 14)), (18, w (2 ^ 64 - 104)), (19, w ((xla m x) + x 12 + x 13)), (20, ip m (xbs m x)), (21, cp m (x 12)), (22, ip m ((xla m x) + x 12 + x 13 + x 14)), (23, ip m ((xla m x) + (xll m x) + x 13 + x 14)), (24, w (x 10)), (26, w ((xla m x) + (xll m x) + x 13) - w (x 10)), (27, w 104)]
  | .b554 => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w ((xla m x) + x 12 + x 13)), (20, ip m (xbs m x)), (21, cp m (x 12)), (22, ip m ((xla m x) + x 12 + x 13 + x 14)), (23, ip m ((xla m x) + (xll m x) + x 13 + x 14)), (24, w (x 10)), (25, neg (x 14)), (26, w ((xla m x) + (xll m x) + x 13) - w (x 10)), (27, w 104)]
  | .b570 => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w ((xla m x) + x 12 + x 13)), (20, ip m (xbs m x)), (21, cp m (x 12)), (22, ip m ((xla m x) + x 12 + x 13 + x 14)), (23, ip m ((xla m x) + (xll m x) + x 13 + x 14)), (24, w (x 10)), (25, neg (x 14)), (26, w ((xla m x) + (xll m x) + x 13) - w (x 10)), (27, w 104)]
  | .b594 => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w ((xla m x) + x 12 + x 13)), (20, ip m (xbs m x)), (24, w (x 10)), (25, neg (x 14)), (27, w 104)]
  | .b92c => [(9, ptr m + w 0), (10, w (x 12)), (12, w (xll m x)), (18, w (2 ^ 64 - 104)), (19, w ((xla m x) + x 12 + x 13)), (20, ip m (xbs m x)), (21, w ((xK m x) - 1)), (23, w (xK m x)), (24, w (x 10)), (25, pm m), (26, w (xbs m x)), (27, w 104)]
  | .b958 => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (20, ip m (xbs m x)), (21, w ((xK m x) - 1)), (23, w (xK m x)), (24, w (x 10)), (25, pm m), (26, w (xbs m x)), (27, w 104)]
  | .b964 => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (20, ip m (xbs m x)), (21, w ((xK m x) - 1)), (23, w (xK m x)), (24, w (x 10)), (25, pm m), (26, w (xbs m x)), (27, w 104), (29, w ((xbs m x) + (xK m x)))]
  | .b9b8 => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xbs m x)), (22, w ((xbs m x) - x 10)), (23, w (xK m x)), (24, w (x 10)), (25, pm m), (26, w (xbs m x)), (27, w 104)]
  | .baf4 => [(9, ptr m + w 0), (10, ip m ((xb2s m x) + x 12)), (13, w (x 12)), (18, w (2 ^ 64 - 104)), (19, w (xbs m x)), (20, ip m (xbs m x)), (21, w ((xK m x) - 1)), (22, w ((xbs m x) - x 10)), (23, w (xK m x)), (24, w (x 10)), (25, pm m), (26, w (xbs m x)), (27, w 104), (29, w ((xbs m x) + (xK m x)))]
  | .bb08 => [(9, ptr m + w 0), (10, ip m ((xb2s m x) + x 12)), (11, w (x 12)), (12, w (x 13)), (13, ip m ((xbs m x) + x 12)), (14, ip m ((xb2s m x) + x 12) + w (x 13)), (18, w (2 ^ 64 - 104)), (19, w (xbs m x)), (20, ip m (xbs m x)), (21, w ((xK m x) - 1)), (22, w ((xbs m x) - x 10)), (23, w (xK m x)), (24, w (x 10)), (25, pm m), (26, w (xbs m x)), (27, w 104), (29, w ((xbs m x) + (xK m x)))]
  | .bb50 => [(9, ptr m + w 0), (10, w (x 12)), (11, ip m (x 10 + x 12)), (12, ip m ((xbs m x) + (xK m x) - ((xbs m x) - x 10))), (18, w (2 ^ 64 - 104)), (19, w (xbs m x)), (22, w ((xbs m x) - x 10)), (23, w (xK m x)), (25, pm m), (27, w 104), (29, w ((xbs m x) + (xK m x)))]
  | .bb60 => [(9, ptr m + w 0), (10, w (x 12)), (11, ip m (x 10 + x 12)), (12, ip m ((xbs m x) + (xK m x) - ((xbs m x) - x 10))), (13, w (x 13)), (14, ip m ((xbs m x) + (xK m x) - ((xbs m x) - x 10) + x 12)), (15, ip m (x 10 + x 12) + w (x 13)), (18, w (2 ^ 64 - 104)), (19, w (xbs m x)), (22, w ((xbs m x) - x 10)), (23, w (xK m x)), (25, pm m), (27, w 104), (29, w ((xbs m x) + (xK m x)))]
  | .b2b4 => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w ((xla m x) + x 4)), (22, w (x 4)), (23, w (xK m x)), (25, pm m), (27, w 104), (29, w (xbs m x))]
  | .bbe8 => [(9, ptr m + w 0), (13, ip m ((xb2s m x) + x 12)), (14, ip m (xla m x)), (15, w (x 12)), (16, ip m ((xla m x) + (xll m x))), (17, w (104 * ((xla m x) + (xll m x)) + 104)), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (20, ip m (xbs m x)), (22, w (x 12 + x 13)), (23, w (x 13)), (24, w (x 10)), (27, w 104)]
  | .bc64 => [(9, ptr m + w 0), (16, ip m ((xla m x) + (xll m x))), (19, w (xla m x)), (20, ip m (xbs m x)), (21, ip m ((xla m x) + (xll m x) + x 13 + x 14)), (22, w (x 12 + x 13 + x 14)), (23, w (x 13 + x 14)), (24, w (x 10)), (25, w (x 14)), (26, ip m ((xla m x) + x 12 + x 13 + x 14)), (27, w 104)]
  | .bc84 => [(9, ptr m + w 0), (18, ip m ((xla m x) + (xll m x))), (19, w (xla m x)), (20, ip m (xbs m x)), (21, ip m ((xla m x) + (xll m x) + x 13 + x 14)), (22, w (x 12 + x 13 + x 14)), (23, w (x 13 + x 14)), (24, w (x 10)), (25, w (x 14)), (26, ip m ((xla m x) + x 12 + x 13 + x 14)), (27, w 104)]
  | .bcac => [(9, ptr m + w 0), (10, ip m ((xla m x) + (xll m x) + x 13 + x 14 + 1)), (11, ip m ((xla m x) + x 12 + x 13 + x 14) + w (x 15)), (12, ip m ((xla m x) + (xll m x) + x 13 + x 14) + w (x 15)), (18, ip m ((xla m x) + (xll m x))), (19, w (xla m x)), (20, ip m (xbs m x)), (21, ip m ((xla m x) + (xll m x) + x 13 + x 14)), (22, w (x 12 + x 13 + x 14)), (23, w (x 13 + x 14)), (24, w (x 10)), (25, w (x 14)), (26, ip m ((xla m x) + x 12 + x 13 + x 14)), (27, w 104)]
  | .bd28 => [(5, w ((xla m x) + (xll m x))), (9, ptr m + w 0), (10, ip m ((xb2s m x) + x 12) + w (x 15)), (13, ip m ((xb2s m x) + x 12)), (14, ip m ((xb2s m x) + x 12 + 1)), (18, ip m ((xla m x) + (xll m x))), (19, w (xla m x)), (20, ip m (xbs m x)), (22, w (x 12 + x 13)), (23, w (x 13)), (24, w (x 10)), (26, ip m ((xla m x) + x 12 + x 13) + w (x 15)), (27, w 104), (29, w ((xbs m x) + (xK m x)))]
  | .be50 => [(9, ptr m + w 0), (10, w (x 14)), (11, w ((xll m x) - x 12)), (12, ip m ((xla m x) + x 12 + x 13 + x 14)), (13, ip m ((xb2s m x) + x 12 + x 14)), (14, w (104 * ((xla m x) + x 12 + x 13) + 104)), (18, w (2 ^ 64 - 104)), (20, ip m (xbs m x)), (21, w ((xK m x) - 1)), (23, w (xK m x)), (24, w (x 10)), (25, pm m), (26, w (xbs m x)), (27, w 104), (29, w ((xbs m x) + (xK m x)))]
  | .be64 => [(9, ptr m + w 0), (10, w (x 14)), (11, w ((xll m x) - x 12)), (12, ip m ((xla m x) + x 12 + x 13 + x 14)), (13, ip m ((xb2s m x) + x 12 + x 14)), (14, w (104 * ((xla m x) + x 12 + x 13) + 104)), (15, ip m ((xla m x) + x 12 + x 13 + x 14 + 1)), (16, ip m ((xb2s m x) + x 12 + x 14) + w (x 15)), (17, ip m ((xla m x) + x 12 + x 13 + x 14) + w (x 15)), (18, w (2 ^ 64 - 104)), (20, ip m (xbs m x)), (21, w ((xK m x) - 1)), (23, w (xK m x)), (24, w (x 10)), (25, pm m), (26, w (xbs m x)), (27, w 104), (29, w ((xbs m x) + (xK m x)))]
  | .bef8 => [(9, ptr m + w 0), (10, ip m (xbs m x)), (11, w (x 8 - x 7)), (12, w (x 7 - (xbs m x))), (13, w ((x 7 - (xbs m x)) / 2)), (14, w (x 12)), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (20, ip m (x 7)), (22, w (xbs m x)), (24, w (x 9)), (25, pm m), (27, w 104), (29, w (x 8)), (30, w (x 6)), (31, w (x 7))]
  | .bf10 => [(9, ptr m + w 0), (10, ip m (xbs m x)), (11, w (x 8 - x 7)), (12, w (x 7 - (xbs m x))), (13, w ((x 7 - (xbs m x)) / 2)), (14, w (x 12)), (15, w (x 13)), (16, ip m ((xbs m x) + x 12)), (17, ip m (x 7 - 1 - x 12)), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (20, ip m (x 7)), (22, w (xbs m x)), (24, w (x 9)), (25, pm m), (27, w 104), (29, w (x 8)), (30, w (x 6)), (31, w (x 7))]
  | .bf54 => [(9, ptr m + w 0), (10, ip m (xbs m x)), (11, w (x 8 - x 7)), (12, w (104 * x 8)), (13, w (x 8 - (xbs m x))), (14, w ((x 8 - x 7) / 2)), (15, w (x 12)), (16, ip m (x 8 - 1 - x 12)), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (20, ip m (x 7)), (22, w (xbs m x)), (24, w (x 9)), (25, pm m), (27, w 104), (30, w (x 6)), (31, w (x 7))]
  | .bf64 => [(5, ip m (x 7 + x 12)), (6, ip m (x 8 - 1 - x 12) + w (x 13)), (9, ptr m + w 0), (10, ip m (xbs m x)), (11, w (x 8 - x 7)), (12, w (104 * x 8)), (13, w (x 8 - (xbs m x))), (14, w ((x 8 - x 7) / 2)), (15, w (x 12)), (16, ip m (x 8 - 1 - x 12)), (17, w (x 13)), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (20, ip m (x 7)), (22, w (xbs m x)), (24, w (x 9)), (25, pm m), (27, w 104), (30, w (x 6)), (31, w (x 7))]
  | .bf90 => [(9, ptr m + w 0), (10, ip m (xbs m x)), (11, w (x 8 - x 7)), (12, w (104 * x 8)), (13, w (x 8 - (xbs m x))), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (22, w (xbs m x)), (24, w (x 9)), (25, pm m), (27, w 104), (30, w (x 6)), (31, w (x 7))]
  | .bfa0 => [(9, ptr m + w 0), (10, ip m (xbs m x)), (11, w (x 8 - x 7)), (12, ip m (x 8 - 1 - x 12)), (13, w ((x 8 - (xbs m x)) / 2)), (14, w (x 12)), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (22, w (xbs m x)), (24, w (x 9)), (25, pm m), (27, w 104), (30, w (x 6)), (31, w (x 7))]
  | .bfb0 => [(9, ptr m + w 0), (10, ip m (xbs m x)), (11, w (x 8 - x 7)), (12, ip m (x 8 - 1 - x 12)), (13, w ((x 8 - (xbs m x)) / 2)), (14, w (x 12)), (15, w (x 13)), (16, ip m ((xbs m x) + x 12)), (17, ip m (x 8 - 1 - x 12) + w (x 13)), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (22, w (xbs m x)), (24, w (x 9)), (25, pm m), (27, w 104), (30, w (x 6)), (31, w (x 7))]
  | .bfdc => [(9, ptr m + w 0), (11, w (x 5)), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (22, w ((xbs m x) - x 5)), (24, w (x 9)), (25, pm m), (27, w 104), (30, w (x 6 - x 5)), (31, w (x 7))]
  | .c050 => [(6, w ((xK m x) - 1)), (7, w (xK m x)), (9, ptr m + w 0), (10, ip m (xbs m x)), (13, w (x 12)), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (21, w (xe m x)), (22, w (x 6)), (24, w (x 9)), (25, pm m), (27, w 104), (28, ip m (x 7)), (29, w (x 8)), (30, w ((xla m x) + (xll m x))), (31, w (x 7))]
  | .c064 => [(6, w ((xK m x) - 1)), (7, w (xK m x)), (9, ptr m + w 0), (10, ip m (xbs m x)), (11, w (x 12)), (12, w (x 13)), (13, ip m ((xbs m x) + x 12)), (14, ip m (x 7 + x 12)), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (21, w (xe m x)), (22, w (x 6)), (24, w (x 9)), (25, pm m), (27, w 104), (28, ip m (x 7)), (29, w (x 8)), (30, w ((xla m x) + (xll m x))), (31, w (x 7))]
  | .b0f0 => [(9, ptr m + w 0), (11, w (xb2s m x)), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (23, w (xK m x)), (24, w (xe m x)), (25, pm m), (26, w (xll m x)), (27, w 104), (30, w ((xla m x) + (xll m x)))]
  | .c0e4 => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (23, w (xK m x)), (24, w (xe m x)), (25, pm m), (26, w (xll m x)), (27, w 104), (30, w ((xla m x) + (xll m x)))]
  | .c120 => [(9, ptr m + w 0), (11, neg (xe m x)), (18, w (2 ^ 64 - 104)), (19, w ((xla m x) + x 10 + x 11)), (24, w (x 10)), (27, w 104), (30, w ((xla m x) + (xll m x) + x 11))]
  | .c150 => [(9, ptr m + w 0), (10, neg (x 12)), (18, w (2 ^ 64 - 104)), (19, w ((xla m x) + x 10 + x 11)), (20, cp m (x 10)), (21, ip m ((xla m x) + x 10 + x 11 + x 12)), (22, ip m ((xla m x) + (xll m x) + x 11 + x 12)), (23, w ((xla m x) + (xll m x) + x 11)), (24, w (x 10)), (25, w ((xla m x) + (xll m x) + x 11) - w (xe m x)), (27, w 104)]
  | .c164 => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w ((xla m x) + x 10 + x 11)), (20, cp m (x 10)), (21, ip m ((xla m x) + x 10 + x 11 + x 12)), (22, ip m ((xla m x) + (xll m x) + x 11 + x 12)), (23, w ((xla m x) + (xll m x) + x 11)), (24, w (x 10)), (25, w ((xla m x) + (xll m x) + x 11) - w (xe m x)), (26, neg (x 12)), (27, w 104)]
  | .c180 => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w ((xla m x) + x 10 + x 11)), (20, cp m (x 10)), (21, ip m ((xla m x) + x 10 + x 11 + x 12)), (22, ip m ((xla m x) + (xll m x) + x 11 + x 12)), (23, w ((xla m x) + (xll m x) + x 11)), (24, w (x 10)), (25, w ((xla m x) + (xll m x) + x 11) - w (xe m x)), (26, neg (x 12)), (27, w 104)]
  | .c1a4 => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w ((xla m x) + x 10 + x 11)), (23, w ((xla m x) + (xll m x) + x 11)), (24, w (x 10)), (26, neg (x 12)), (27, w 104)]
  | .c254 => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w ((xla m x) + x 10 + x 11)), (23, w (xK m x)), (24, w (x 10)), (25, pm m), (26, w (xll m x)), (27, w 104)]
  | .c280 => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (23, w (xK m x)), (25, pm m), (27, w 104)]
  | .c2f0 => [(9, ptr m + w 0), (12, ip m ((xla m x) + (xll m x))), (13, ip m (xla m x)), (14, w (104 * ((xla m x) + (xll m x)) + 104)), (15, ip m ((xb2s m x) + x 10)), (16, w (x 10)), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (22, w (x 10 + x 11)), (24, w (x 11)), (27, w 104)]
  | .c360 => [(9, ptr m + w 0), (12, ip m ((xla m x) + (xll m x))), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (21, w (x 12)), (22, w (x 10 + x 11 + x 12)), (23, w (104 * ((xla m x) + (xll m x) + x 11) + 104)), (24, w (x 11 + x 12)), (25, ip m ((xla m x) + x 10 + x 11 + x 12)), (26, ip m ((xla m x) + (xll m x) + x 11 + x 12)), (27, w 104)]
  | .c380 => [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (20, ip m ((xla m x) + (xll m x))), (21, w (x 12)), (22, w (x 10 + x 11 + x 12)), (23, w (104 * ((xla m x) + (xll m x) + x 11) + 104)), (24, w (x 11 + x 12)), (25, ip m ((xla m x) + x 10 + x 11 + x 12)), (26, ip m ((xla m x) + (xll m x) + x 11 + x 12)), (27, w 104)]
  | .c39c => [(9, ptr m + w 0), (10, ip m ((xla m x) + (xll m x) + x 11 + x 12 + 1)), (11, ip m ((xla m x) + x 10 + x 11 + x 12) + w (x 13)), (12, ip m ((xla m x) + (xll m x) + x 11 + x 12) + w (x 13)), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (20, ip m ((xla m x) + (xll m x))), (21, w (x 12)), (22, w (x 10 + x 11 + x 12)), (23, w (104 * ((xla m x) + (xll m x) + x 11) + 104)), (24, w (x 11 + x 12)), (25, ip m ((xla m x) + x 10 + x 11 + x 12)), (26, ip m ((xla m x) + (xll m x) + x 11 + x 12)), (27, w 104)]
  | .c430 => [(7, w (pe m (x 1) (x 0) (x 2))), (9, ptr m + w 0), (10, ip m ((xb2s m x) + x 10) + w (x 13)), (13, ip m ((xb2s m x) + x 10 + 1)), (15, ip m ((xb2s m x) + x 10)), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (20, ip m ((xla m x) + (xll m x))), (22, w (x 10 + x 11)), (24, w (x 11)), (25, ip m ((xla m x) + x 10 + x 11) + w (x 13)), (27, w 104), (28, w (pnn m (x 1) (x 0) (x 2))), (29, pfl m (x 1) (x 0) (x 2)), (30, w ((xla m x) + (xll m x)))]
  | .c500 => [(7, w (pe m (x 1) (x 0) (x 2))), (9, ptr m + w 0), (16, w (x 10)), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (22, w (x 10 + x 11)), (23, w (xK m x)), (25, pm m), (27, w 104), (28, w (pnn m (x 1) (x 0) (x 2))), (29, pfl m (x 1) (x 0) (x 2)), (30, w ((xla m x) + (xll m x)))]
  | .c540 => [(7, w (pe m (x 1) (x 0) (x 2))), (9, ptr m + w 0), (10, w (x 12)), (11, w ((xll m x) - x 10)), (12, ip m ((xla m x) + x 10 + x 11 + x 12)), (13, ip m ((xb2s m x) + x 10 + x 12)), (14, w (104 * ((xla m x) + x 10 + x 11) + 104)), (18, w (2 ^ 64 - 104)), (23, w (xK m x)), (25, pm m), (27, w 104), (28, w (pnn m (x 1) (x 0) (x 2))), (29, pfl m (x 1) (x 0) (x 2))]
  | .c554 => [(7, w (pe m (x 1) (x 0) (x 2))), (9, ptr m + w 0), (10, w (x 12)), (11, w ((xll m x) - x 10)), (12, ip m ((xla m x) + x 10 + x 11 + x 12)), (13, ip m ((xb2s m x) + x 10 + x 12)), (14, w (104 * ((xla m x) + x 10 + x 11) + 104)), (15, ip m ((xla m x) + x 10 + x 11 + x 12 + 1)), (16, ip m ((xb2s m x) + x 10 + x 12) + w (x 13)), (17, ip m ((xla m x) + x 10 + x 11 + x 12) + w (x 13)), (18, w (2 ^ 64 - 104)), (23, w (xK m x)), (25, pm m), (27, w 104), (28, w (pnn m (x 1) (x 0) (x 2))), (29, pfl m (x 1) (x 0) (x 2))]

/-- The phase's frame slots beyond `ipSlots` and `ipPull`. -/
def I3.slots (m : Machine) (x : Vars) : I3 → List (Nat × Word)
  | .aed0 => []
  | .af2c => []
  | .af6c => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2)))]
  | .af88 => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2)))]
  | .afd4 => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2)))]
  | .afe4 => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2)))]
  | .b020 => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2)))]
  | .b048 => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2)))]
  | .b07c => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2)))]
  | .b09c => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2)))]
  | .b0c8 => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2)))]
  | .b258 => [(8, w ((xe m x) - (xK m x))), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (344, w (xlb0 m x))]
  | .b29c => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (408, w (x 6))]
  | .b300 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (328, ip m (x 9)), (408, w (x 6))]
  | .b33c => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (328, ip m (x 9)), (336, w ((xla m x) + (xll m x))), (344, w (xbs m x)), (408, w (x 6))]
  | .b380 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (312, w (x 9)), (328, ip m (x 9)), (336, w ((xla m x) + (xll m x))), (344, w (xbs m x)), (408, w (x 6))]
  | .b3a0 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (312, w (x 9)), (328, ip m (x 9)), (336, w ((xla m x) + (xll m x))), (344, w (xbs m x)), (408, w (x 6))]
  | .b3c0 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (312, w (x 9)), (328, ip m (x 9)), (336, w ((xla m x) + (xll m x))), (344, w (xbs m x)), (408, w (x 6))]
  | .b62c => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (312, w (x 9)), (320, w ((xbs m x) + (xK m x))), (328, ip m (x 9)), (336, w ((xla m x) + (xll m x))), (344, w (xbs m x)), (408, w (x 6))]
  | .b644 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (312, w (x 9)), (320, w ((xbs m x) + (xK m x))), (328, ip m (x 9)), (336, w ((xla m x) + (xll m x))), (344, w (xbs m x)), (408, w (x 6))]
  | .b410 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (312, w (x 9)), (320, w ((xbs m x) + (xK m x))), (328, ip m (x 9)), (336, w ((xla m x) + (xll m x))), (344, w (xbs m x)), (408, w (x 6))]
  | .b43c => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (312, w (x 9)), (320, w ((xbs m x) + (xK m x))), (328, ip m (x 9)), (336, w ((xla m x) + (xll m x))), (344, w (xbs m x)), (408, w (x 6))]
  | .b450a => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (312, w (x 9)), (320, w ((xbs m x) + (xK m x))), (328, ip m (x 9)), (336, w ((xla m x) + (xll m x))), (344, w (xbs m x)), (408, w (x 6))]
  | .b450b => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (312, w (x 9)), (320, w ((xbs m x) + (xK m x))), (328, ip m (x 9)), (336, w ((xla m x) + (xll m x))), (344, w (xbs m x)), (408, w (x 6))]
  | .b48c => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (312, w (x 9)), (320, w ((xbs m x) + (xK m x))), (328, ip m (x 9)), (336, w ((xla m x) + (xll m x))), (344, w (xbs m x)), (408, w (x 6))]
  | .b4fc => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (240, w (xll m x)), (304, w ((xbs m x) - x 10)), (312, w (x 9)), (320, w ((xbs m x) + (xK m x))), (328, ip m (x 9)), (344, w (xbs m x)), (352, w (xbs m x)), (392, neg (x 10)), (408, w (x 6))]
  | .b540 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (240, w (xll m x)), (304, w ((xbs m x) - x 10)), (312, w (x 9)), (320, w ((xbs m x) + (xK m x))), (328, ip m (x 9)), (336, w ((xla m x) + (xll m x) + x 13)), (344, w (xbs m x)), (352, w (xbs m x)), (392, neg (x 10)), (400, w (x 12)), (408, w (x 6))]
  | .b554 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (240, w (xll m x)), (304, w ((xbs m x) - x 10)), (312, w (x 9)), (320, w ((xbs m x) + (xK m x))), (328, ip m (x 9)), (336, w ((xla m x) + (xll m x) + x 13)), (344, w (xbs m x)), (352, w (xbs m x)), (392, neg (x 10)), (400, w (x 12)), (408, w (x 6))]
  | .b570 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (240, w (xll m x)), (304, w ((xbs m x) - x 10)), (312, w (x 9)), (320, w ((xbs m x) + (xK m x))), (328, ip m (x 9)), (336, w ((xla m x) + (xll m x) + x 13)), (344, w (xbs m x)), (352, w (xbs m x)), (392, neg (x 10)), (400, w (x 12)), (408, w (x 6))]
  | .b594 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (240, w (xll m x)), (304, w ((xbs m x) - x 10)), (312, w (x 9)), (320, w ((xbs m x) + (xK m x))), (328, ip m (x 9)), (336, w ((xla m x) + (xll m x) + x 13)), (344, w (xbs m x)), (352, w (xbs m x)), (392, neg (x 10)), (400, w (x 12)), (408, w (x 6))]
  | .b92c => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (304, w ((xbs m x) - x 10)), (312, w (x 9)), (320, w ((xbs m x) + (xK m x))), (328, ip m (x 9)), (344, w (xbs m x)), (408, w (x 6))]
  | .b958 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (304, w ((xbs m x) - x 10)), (312, w (x 9)), (320, w ((xbs m x) + (xK m x))), (328, ip m (x 9)), (344, w (xbs m x)), (408, w (x 6))]
  | .b964 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (304, w ((xbs m x) - x 10)), (312, w (x 9)), (320, w ((xbs m x) + (xK m x))), (328, ip m (x 9)), (344, w (xbs m x)), (408, w (x 6))]
  | .b9b8 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (312, w (x 9)), (320, w ((xbs m x) + (xK m x))), (328, ip m (x 9)), (408, w (x 6))]
  | .baf4 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (312, w (x 9)), (328, ip m (x 9)), (408, w (x 6))]
  | .bb08 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (312, w (x 9)), (328, ip m (x 9)), (408, w (x 6))]
  | .bb50 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (312, w (x 9)), (328, ip m (x 9)), (408, w (x 6))]
  | .bb60 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (312, w (x 9)), (328, ip m (x 9)), (408, w (x 6))]
  | .b2b4 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (312, w (x 9 - 1)), (328, ip m (x 9 - 1)), (408, w (x 6))]
  | .bbe8 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (96, w (104 * ((xla m x) + (xll m x)) + 104)), (104, ip m (xla m x)), (152, w (104 * (xla m x))), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (240, w (xll m x)), (304, w ((xbs m x) - x 10)), (312, w (x 9)), (320, w ((xbs m x) + (xK m x))), (328, ip m (x 9)), (336, w ((xla m x) + (xll m x))), (344, w (xbs m x)), (352, w (xbs m x)), (376, w (x 10 - ((xla m x) + (xll m x)))), (408, w (x 6))]
  | .bc64 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (96, w (104 * ((xla m x) + (xll m x)) + 104)), (104, ip m (xla m x)), (136, ip m ((xb2s m x) + x 12 + 1)), (144, ip m ((xb2s m x) + x 12)), (152, w (104 * (xla m x))), (160, w (x 12)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (240, w (xll m x)), (304, w ((xbs m x) - x 10)), (312, w (x 9)), (320, w ((xbs m x) + (xK m x))), (328, ip m (x 9)), (336, w ((xla m x) + (xll m x))), (344, w (xbs m x)), (352, w (xbs m x)), (376, w (x 10 - ((xla m x) + (xll m x)))), (392, w (104 * ((xla m x) + (xll m x) + x 13) + 104)), (400, ip m ((xb2s m x) + x 12)), (408, w (x 6))]
  | .bc84 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (96, w (104 * ((xla m x) + (xll m x)) + 104)), (104, ip m (xla m x)), (136, ip m ((xb2s m x) + x 12 + 1)), (144, ip m ((xb2s m x) + x 12)), (152, w (104 * (xla m x))), (160, w (x 12)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (240, w (xll m x)), (304, w ((xbs m x) - x 10)), (312, w (x 9)), (320, w ((xbs m x) + (xK m x))), (328, ip m (x 9)), (336, w ((xla m x) + (xll m x))), (344, w (xbs m x)), (352, w (xbs m x)), (376, w (x 10 - ((xla m x) + (xll m x)))), (392, w (104 * ((xla m x) + (xll m x) + x 13) + 104)), (400, ip m ((xb2s m x) + x 12)), (408, w (x 6))]
  | .bcac => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (96, w (104 * ((xla m x) + (xll m x)) + 104)), (104, ip m (xla m x)), (136, ip m ((xb2s m x) + x 12 + 1)), (144, ip m ((xb2s m x) + x 12)), (152, w (104 * (xla m x))), (160, w (x 12)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (240, w (xll m x)), (304, w ((xbs m x) - x 10)), (312, w (x 9)), (320, w ((xbs m x) + (xK m x))), (328, ip m (x 9)), (336, w ((xla m x) + (xll m x))), (344, w (xbs m x)), (352, w (xbs m x)), (376, w (x 10 - ((xla m x) + (xll m x)))), (392, w (104 * ((xla m x) + (xll m x) + x 13) + 104)), (400, ip m ((xb2s m x) + x 12)), (408, w (x 6))]
  | .bd28 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (96, w (104 * ((xla m x) + (xll m x)) + 104)), (104, ip m (xla m x)), (152, w (104 * (xla m x))), (160, w (x 12)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (240, w (xll m x)), (304, w ((xbs m x) - x 10)), (312, w (x 9)), (320, w ((xbs m x) + (xK m x))), (328, ip m (x 9)), (336, w ((xla m x) + (xll m x))), (344, w (xbs m x)), (352, w (xbs m x)), (376, w (x 10 - ((xla m x) + (xll m x)))), (408, w (x 6))]
  | .be50 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (304, w ((xbs m x) - x 10)), (312, w (x 9)), (320, w ((xbs m x) + (xK m x))), (328, ip m (x 9)), (344, w (xbs m x)), (408, w (x 6))]
  | .be64 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (208, w (x 8)), (304, w ((xbs m x) - x 10)), (312, w (x 9)), (320, w ((xbs m x) + (xK m x))), (328, ip m (x 9)), (344, w (xbs m x)), (408, w (x 6))]
  | .bef8 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (336, w ((xla m x) + (xll m x)))]
  | .bf10 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (336, w ((xla m x) + (xll m x)))]
  | .bf54 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (336, w ((xla m x) + (xll m x)))]
  | .bf64 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (336, w ((xla m x) + (xll m x)))]
  | .bf90 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (336, w ((xla m x) + (xll m x)))]
  | .bfa0 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (336, w ((xla m x) + (xll m x)))]
  | .bfb0 => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (336, w ((xla m x) + (xll m x)))]
  | .bfdc => [(8, w ((xe m x) - (xK m x))), (32, ip m (x 7)), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (200, w (x 7)), (336, w ((xla m x) + (xll m x)))]
  | .c050 => [(8, w ((xe m x) - (xK m x))), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (344, w (xbs m x))]
  | .c064 => [(8, w ((xe m x) - (xK m x))), (48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (344, w (xbs m x))]
  | .b0f0 => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2)))]
  | .c0e4 => [(48, w (xe m x)), (176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2)))]
  | .c120 => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (392, w (xll m x)), (408, neg (xe m x))]
  | .c150 => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (392, w (xll m x)), (408, neg (xe m x))]
  | .c164 => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (392, w (xll m x)), (408, neg (xe m x))]
  | .c180 => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (392, w (xll m x)), (408, neg (xe m x))]
  | .c1a4 => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (392, w (xll m x)), (408, neg (xe m x))]
  | .c254 => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2)))]
  | .c280 => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2)))]
  | .c2f0 => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (320, w (104 * ((xla m x) + (xll m x)) + 104)), (328, ip m (xla m x)), (336, w ((xla m x) + (xll m x))), (392, w (xll m x)), (400, w ((xe m x) - ((xla m x) + (xll m x))))]
  | .c360 => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (320, w (104 * ((xla m x) + (xll m x)) + 104)), (328, ip m (xla m x)), (336, w ((xla m x) + (xll m x))), (344, ip m ((xb2s m x) + x 10 + 1)), (352, ip m ((xb2s m x) + x 10)), (376, w (x 10)), (392, w (xll m x)), (400, w ((xe m x) - ((xla m x) + (xll m x)))), (408, ip m ((xb2s m x) + x 10))]
  | .c380 => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (320, w (104 * ((xla m x) + (xll m x)) + 104)), (328, ip m (xla m x)), (336, w ((xla m x) + (xll m x))), (344, ip m ((xb2s m x) + x 10 + 1)), (352, ip m ((xb2s m x) + x 10)), (376, w (x 10)), (392, w (xll m x)), (400, w ((xe m x) - ((xla m x) + (xll m x)))), (408, ip m ((xb2s m x) + x 10))]
  | .c39c => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (320, w (104 * ((xla m x) + (xll m x)) + 104)), (328, ip m (xla m x)), (336, w ((xla m x) + (xll m x))), (344, ip m ((xb2s m x) + x 10 + 1)), (352, ip m ((xb2s m x) + x 10)), (376, w (x 10)), (392, w (xll m x)), (400, w ((xe m x) - ((xla m x) + (xll m x)))), (408, ip m ((xb2s m x) + x 10))]
  | .c430 => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2))), (320, w (104 * ((xla m x) + (xll m x)) + 104)), (328, ip m (xla m x)), (336, w ((xla m x) + (xll m x))), (376, w (x 10)), (392, w (xll m x)), (400, w ((xe m x) - ((xla m x) + (xll m x))))]
  | .c500 => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2)))]
  | .c540 => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2)))]
  | .c554 => [(176, pfl m (x 1) (x 0) (x 2)), (184, w (pnn m (x 1) (x 0) (x 2))), (192, w (pe m (x 1) (x 0) (x 2)))]

/-- The phase's items. -/
def I3.P (m mh : Machine) (x : Vars) : I3 → Prop
  | .aed0 => XPre m mh x
  | .af2c => XPre m mh x
  | .af6c => XPreF m mh x (fun Gp => mh.reg 10 = BaLessThan.res (lt3 Gp ((xe m x) - 1) (xa m x)))
  | .af88 => XPreF m mh x (fun Gp => lt3 Gp ((xe m x) - 1) (xa m x) = false ∧ mh.reg 10 = BaLessThan.res (lt3 Gp (xmA m x) ((xmA m x) - 1)))
  | .afd4 => XTag m mh x (fun Gp G => G = tagG Gp ((xa m x) + (xf m x)) (xK m x) (x 10) ∧ x 10 < (xn m x))
  | .afe4 => XTag m mh x (fun Gp G => G = xchB (x 10) ((xa m x) + (xf m x) + x 10 * (xK m x)) (x 11) (tagG Gp ((xa m x) + (xf m x)) (xK m x) (x 10)) ∧ x 10 < (xn m x) ∧ x 11 < cfg.E)
  | .b020 => XTag m mh x (fun Gp G => G = tagG Gp ((xa m x) + (xf m x)) (xK m x) (xn m x))
  | .b048 => XRoll m mh x (fun _ _ _ => True) ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = (xmA m x) ∧ x 7 = (xmA m x) ∧ x 8 = min ((xmA m x) + (xK m x)) (xe m x) ∧ x 9 = 0
  | .b07c => XTag m mh x (fun Gp G => G = bswapG (tagG Gp ((xa m x) + (xf m x)) (xK m x) (xn m x)) (xa m x) (xb2s m x) (x 10) ∧ x 10 < (xf m x) ∧ 512 < (xf m x))
  | .b09c => XTag m mh x (fun Gp G => G = xchB ((xb2s m x) + x 10) ((xa m x) + x 10) (x 11) (bswapG (tagG Gp ((xa m x) + (xf m x)) (xK m x) (xn m x)) (xa m x) (xb2s m x) (x 10)) ∧ x 10 < (xf m x) ∧ 512 < (xf m x) ∧ x 11 < cfg.E)
  | .b0c8 => XRoll m mh x (fun _ _ _ => True) ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = (xmA m x) ∧ x 7 = (xmA m x) ∧ x 8 = min ((xmA m x) + (xK m x)) (xe m x) ∧ x 9 = 0
  | .b258 => XRoll m mh x (fun _ _ _ => x 9 < (xn m x))
  | .b29c => XRoll m mh x (fun _ _ _ => x 9 < (xn m x))
  | .b300 => XRoll m mh x (fun _ _ _ => x 9 < (xn m x))
  | .b33c => XRoll m mh x (fun _ _ G => x 9 < (xn m x) ∧ 0 < x 5 ∧ mh.reg 10 = BaLessThan.res (lt3 G ((xbs m x) - 1) (x 9)))
  | .b380 => XRoll m mh x (fun _ _ G => x 9 < (xn m x) ∧ DropCond cfg.E cfg.key (xP m x) G (x 4) (x 5) (x 6) (x 9) (x 7) (x 8) ∧ TmpIs m mh G (x 9))
  | .b3a0 => XRoll m mh x (fun _ _ G => x 9 < (xn m x) ∧ DropCond cfg.E cfg.key (xP m x) G (x 4) (x 5) (x 6) (x 9) (x 7) (x 8) ∧ TmpIs m mh G (x 9) ∧ Search cfg.E cfg.key (xP m x) G (x 4) (x 5) (x 6) (x 9) (x 10) (x 11) ∧ 0 < x 11)
  | .b3c0 => XRoll m mh x (fun _ _ G => x 9 < (xn m x) ∧ DropCond cfg.E cfg.key (xP m x) G (x 4) (x 5) (x 6) (x 9) (x 7) (x 8) ∧ TmpIs m mh G (x 9) ∧ Search cfg.E cfg.key (xP m x) G (x 4) (x 5) (x 6) (x 9) (x 10) (x 11) ∧ 0 < x 11 ∧ mh.reg 10 = BaLessThan.res (lt3 G (x 10 + x 11 / 2) (x 9)))
  | .b62c => XRoll m mh x (fun _ _ G => x 9 < (xn m x) ∧ DropCond cfg.E cfg.key (xP m x) G (x 4) (x 5) (x 6) (x 9) (x 7) (x 8) ∧ Split cfg.E cfg.key (xP m x) G (x 4) (x 5) (x 6) (x 9) (x 10) ∧ 1 ≤ x 12 ∧ x 12 < (xn m x) - x 9 ∧ MinTag cfg.E cfg.key (xP m x) G (xbs m x) (x 12) (x 11))
  | .b644 => XRoll m mh x (fun _ _ G => x 9 < (xn m x) ∧ DropCond cfg.E cfg.key (xP m x) G (x 4) (x 5) (x 6) (x 9) (x 7) (x 8) ∧ Split cfg.E cfg.key (xP m x) G (x 4) (x 5) (x 6) (x 9) (x 10) ∧ 1 ≤ x 12 ∧ x 12 < (xn m x) - x 9 ∧ MinTag cfg.E cfg.key (xP m x) G (xbs m x) (x 12) (x 11) ∧ mh.reg 10 = BaLessThan.res (lt3 G ((xbs m x) + x 12 * (xK m x)) (x 11)))
  | .b410 => XDrop m mh x (fun _ Chr Gr Ch G => G = Gr ∧ Ch = Chr)
  | .b43c => XDrop m mh x (fun _ Chr Gr Ch G => G = bswapG Gr (xbs m x) (x 11) (x 12) ∧ x 12 < (xK m x) ∧ Ch = Chr)
  | .b450a => XDrop m mh x (fun _ Chr Gr Ch G => G = xchB ((xbs m x) + x 12) (x 11 + x 12) (x 13) (bswapG Gr (xbs m x) (x 11) (x 12)) ∧ x 12 < (xK m x) ∧ x 13 < cfg.E ∧ x 11 ≠ (xbs m x) ∧ Ch = Chr)
  | .b450b => XDrop m mh x (fun _ Chr Gr Ch G => G = Gr ∧ x 12 < (xK m x) ∧ x 13 < cfg.E ∧ x 11 = (xbs m x) ∧ Ch = Chr)
  | .b48c => XDrop m mh x (fun _ Chr Gr Ch G => G = xchB (xbs m x) (x 9) (x 13) (bswapG Gr (xbs m x) (x 11) (xK m x)) ∧ x 13 < cfg.E ∧ Ch = Chr)
  | .b4fc => XDrop m mh x (fun Gp Chr Gr Ch G => (xll m x) ≤ 512 ∧ MergeAt cfg.E cfg.key (xP m x) (xG3 m x Gr) G (xla m x) (xll m x) (xL m x Gp) (xY m x (xG3 m x Gr)) (x 12) (x 13) ∧ MergeX cfg.E (xP m x) (xG3 m x Gr) G Ch (xll m x) (xL m x Gp) ∧ x 12 < (xll m x) ∧ x 13 < (xY m x (xG3 m x Gr)).length)
  | .b540 => XDrop m mh x (fun Gp Chr Gr Ch G => (xll m x) ≤ 512 ∧ MergeAt cfg.E cfg.key (xP m x) (xG3 m x Gr) G (xla m x) (xll m x) (xL m x Gp) (xY m x (xG3 m x Gr)) (x 12) (x 13 + x 14) ∧ MergeX cfg.E (xP m x) (xG3 m x Gr) G Ch (xll m x) (xL m x Gp) ∧ x 12 < (xll m x) ∧ x 13 + x 14 < (xY m x (xG3 m x Gr)).length)
  | .b554 => XDrop m mh x (fun Gp Chr Gr Ch G => (xll m x) ≤ 512 ∧ MergeAt cfg.E cfg.key (xP m x) (xG3 m x Gr) G (xla m x) (xll m x) (xL m x Gp) (xY m x (xG3 m x Gr)) (x 12) (x 13 + x 14) ∧ MergeX cfg.E (xP m x) (xG3 m x Gr) G Ch (xll m x) (xL m x Gp) ∧ x 12 < (xll m x) ∧ x 13 + x 14 < (xY m x (xG3 m x Gr)).length ∧ mh.reg 10 = BaLessThan.res (ltBy cfg.key (row cfg.E G ((xla m x) + (xll m x) + x 13 + x 14)) (row cfg.E Ch (x 12))))
  | .b570 => XDrop m mh x (fun Gp Chr Gr Ch G => (xll m x) ≤ 512 ∧ MergeAt cfg.E cfg.key (xP m x) (xG3 m x Gr) G (xla m x) (xll m x) (xL m x Gp) (xY m x (xG3 m x Gr)) (x 12) (x 13 + x 14 + 1) ∧ MergeX cfg.E (xP m x) (xG3 m x Gr) G Ch (xll m x) (xL m x Gp) ∧ x 12 < (xll m x))
  | .b594 => XDrop m mh x (fun Gp Chr Gr Ch G => (xll m x) ≤ 512 ∧ MergeAt cfg.E cfg.key (xP m x) (xG3 m x Gr) G (xla m x) (xll m x) (xL m x Gp) (xY m x (xG3 m x Gr)) (x 12 + 1) (x 13 + x 14) ∧ MergeX cfg.E (xP m x) (xG3 m x Gr) G Ch (xll m x) (xL m x Gp) ∧ x 13 + x 14 < (xY m x (xG3 m x Gr)).length)
  | .b92c => XDrop m mh x (fun Gp Chr Gr Ch G => (xll m x) ≤ 512 ∧ MergeAt cfg.E cfg.key (xP m x) (xG3 m x Gr) G (xla m x) (xll m x) (xL m x Gp) (xY m x (xG3 m x Gr)) (x 12) (x 13) ∧ MergeX cfg.E (xP m x) (xG3 m x Gr) G Ch (xll m x) (xL m x Gp) ∧ (x 12 = (xll m x) ∨ x 13 = (xY m x (xG3 m x Gr)).length))
  | .b958 => XDrop m mh x (fun Gp Chr Gr Ch G => (xll m x) ≤ 512 ∧ Merged m x Gp Gr G)
  | .b964 => XDrop m mh x (fun Gp Chr Gr Ch G => Merged m x Gp Gr G)
  | .b9b8 => XDrop m mh x (fun Gp Chr Gr Ch G => Copied m x Gp Gr G Ch ∧ (xK m x) ≤ 512)
  | .baf4 => XDrop m mh x (fun Gp Chr Gr Ch G => ∃ G4, Merged m x Gp Gr G4 ∧ G = bswapG G4 (xbs m x) (xb2s m x) (x 12) ∧ 512 < (xK m x) ∧ x 12 < (xK m x))
  | .bb08 => XDrop m mh x (fun Gp Chr Gr Ch G => ∃ G4, Merged m x Gp Gr G4 ∧ G = xchB ((xbs m x) + x 12) ((xb2s m x) + x 12) (x 13) (bswapG G4 (xbs m x) (xb2s m x) (x 12)) ∧ 512 < (xK m x) ∧ x 12 < (xK m x) ∧ x 13 < cfg.E)
  | .bb50 => XDrop m mh x (fun Gp Chr Gr Ch G => ∃ G5, Copied m x Gp Gr G5 Ch ∧ G = bswapG G5 (x 10) ((xbs m x) + (xK m x) - ((xbs m x) - x 10)) (x 12) ∧ x 12 < (xbs m x) - x 10)
  | .bb60 => XDrop m mh x (fun Gp Chr Gr Ch G => ∃ G5, Copied m x Gp Gr G5 Ch ∧ G = xchB (x 10 + x 12) ((xbs m x) + (xK m x) - ((xbs m x) - x 10) + x 12) (x 13) (bswapG G5 (x 10) ((xbs m x) + (xK m x) - ((xbs m x) - x 10)) (x 12)) ∧ x 12 < (xbs m x) - x 10 ∧ x 13 < cfg.E)
  | .b2b4 => XRoll m mh x (fun _ _ _ => 0 < x 9 ∧ x 5 = x 4)
  | .bbe8 => XDrop m mh x (fun Gp Chr Gr Ch G => 512 < (xll m x) ∧ MergeAt cfg.E cfg.key (xP m x) (xG3 m x Gr) G (xla m x) (xll m x) (xL m x Gp) (xY m x (xG3 m x Gr)) (x 12) (x 13) ∧ MergeI cfg.E (xP m x) (xG3 m x Gr) G (xla m x) (xll m x) (xL m x Gp) (x 12) (x 13) ∧ x 12 < (xll m x) ∧ x 13 < (xY m x (xG3 m x Gr)).length)
  | .bc64 => XDrop m mh x (fun Gp Chr Gr Ch G => 512 < (xll m x) ∧ MergeAt cfg.E cfg.key (xP m x) (xG3 m x Gr) G (xla m x) (xll m x) (xL m x Gp) (xY m x (xG3 m x Gr)) (x 12) (x 13 + x 14) ∧ MergeI cfg.E (xP m x) (xG3 m x Gr) G (xla m x) (xll m x) (xL m x Gp) (x 12) (x 13 + x 14) ∧ x 12 < (xll m x) ∧ x 13 + x 14 < (xY m x (xG3 m x Gr)).length)
  | .bc84 => XDrop m mh x (fun Gp Chr Gr Ch G => 512 < (xll m x) ∧ MergeAt cfg.E cfg.key (xP m x) (xG3 m x Gr) G (xla m x) (xll m x) (xL m x Gp) (xY m x (xG3 m x Gr)) (x 12) (x 13 + x 14) ∧ MergeI cfg.E (xP m x) (xG3 m x Gr) G (xla m x) (xll m x) (xL m x Gp) (x 12) (x 13 + x 14) ∧ x 12 < (xll m x) ∧ x 13 + x 14 < (xY m x (xG3 m x Gr)).length ∧ mh.reg 10 = BaLessThan.res (lt3 G ((xla m x) + (xll m x) + x 13 + x 14) ((xb2s m x) + x 12)))
  | .bcac => XDrop m mh x (fun Gp Chr Gr Ch G => 512 < (xll m x) ∧ ∃ Gm, MergeAt cfg.E cfg.key (xP m x) (xG3 m x Gr) Gm (xla m x) (xll m x) (xL m x Gp) (xY m x (xG3 m x Gr)) (x 12) (x 13 + x 14) ∧ MergeI cfg.E (xP m x) (xG3 m x Gr) Gm (xla m x) (xll m x) (xL m x Gp) (x 12) (x 13 + x 14) ∧ x 12 < (xll m x) ∧ x 13 + x 14 < (xY m x (xG3 m x Gr)).length ∧ lt3 Gm ((xla m x) + (xll m x) + x 13 + x 14) ((xb2s m x) + x 12) = true ∧ G = xchB ((xla m x) + x 12 + x 13 + x 14) ((xla m x) + (xll m x) + x 13 + x 14) (x 15) Gm ∧ x 15 < cfg.E)
  | .bd28 => XDrop m mh x (fun Gp Chr Gr Ch G => 512 < (xll m x) ∧ ∃ Gm, MergeAt cfg.E cfg.key (xP m x) (xG3 m x Gr) Gm (xla m x) (xll m x) (xL m x Gp) (xY m x (xG3 m x Gr)) (x 12) (x 13) ∧ MergeI cfg.E (xP m x) (xG3 m x Gr) Gm (xla m x) (xll m x) (xL m x Gp) (x 12) (x 13) ∧ x 12 < (xll m x) ∧ x 13 < (xY m x (xG3 m x Gr)).length ∧ lt3 Gm ((xla m x) + (xll m x) + x 13) ((xb2s m x) + x 12) = false ∧ G = xchB ((xla m x) + x 12 + x 13) ((xb2s m x) + x 12) (x 15) Gm ∧ x 15 < cfg.E)
  | .be50 => XDrop m mh x (fun Gp Chr Gr Ch G => 512 < (xll m x) ∧ ∃ Gm, MergeAt cfg.E cfg.key (xP m x) (xG3 m x Gr) Gm (xla m x) (xll m x) (xL m x Gp) (xY m x (xG3 m x Gr)) (x 12) (x 13) ∧ MergeI cfg.E (xP m x) (xG3 m x Gr) Gm (xla m x) (xll m x) (xL m x Gp) (x 12) (x 13) ∧ x 13 = (xY m x (xG3 m x Gr)).length ∧ x 14 < (xll m x) - x 12 ∧ G = bswapG Gm ((xla m x) + x 12 + x 13) ((xb2s m x) + x 12) (x 14))
  | .be64 => XDrop m mh x (fun Gp Chr Gr Ch G => 512 < (xll m x) ∧ ∃ Gm, MergeAt cfg.E cfg.key (xP m x) (xG3 m x Gr) Gm (xla m x) (xll m x) (xL m x Gp) (xY m x (xG3 m x Gr)) (x 12) (x 13) ∧ MergeI cfg.E (xP m x) (xG3 m x Gr) Gm (xla m x) (xll m x) (xL m x Gp) (x 12) (x 13) ∧ x 13 = (xY m x (xG3 m x Gr)).length ∧ x 14 < (xll m x) - x 12 ∧ G = xchB ((xla m x) + x 12 + x 13 + x 14) ((xb2s m x) + x 12 + x 14) (x 15) (bswapG Gm ((xla m x) + x 12 + x 13) ((xb2s m x) + x 12) (x 14)) ∧ x 15 < cfg.E)
  | .bef8 => XStep m mh x (fun _ Gr G => x 8 - x 7 < (xK m x) ∧ x 12 < (x 7 - (xbs m x)) / 2 ∧ G = revG Gr (xbs m x) (x 7 - (xbs m x)) (x 12))
  | .bf10 => XStep m mh x (fun _ Gr G => x 8 - x 7 < (xK m x) ∧ x 12 < (x 7 - (xbs m x)) / 2 ∧ x 13 < cfg.E ∧ G = xchB ((xbs m x) + x 12) (x 7 - 1 - x 12) (x 13) (revG Gr (xbs m x) (x 7 - (xbs m x)) (x 12)))
  | .bf54 => XStep m mh x (fun _ Gr G => x 8 - x 7 < (xK m x) ∧ x 12 < (x 8 - x 7) / 2 ∧ G = revG (revG Gr (xbs m x) (x 7 - (xbs m x)) ((x 7 - (xbs m x)) / 2)) (x 7) (x 8 - x 7) (x 12))
  | .bf64 => XStep m mh x (fun _ Gr G => x 8 - x 7 < (xK m x) ∧ x 12 < (x 8 - x 7) / 2 ∧ x 13 < cfg.E ∧ G = xchB (x 7 + x 12) (x 8 - 1 - x 12) (x 13) (revG (revG Gr (xbs m x) (x 7 - (xbs m x)) ((x 7 - (xbs m x)) / 2)) (x 7) (x 8 - x 7) (x 12)))
  | .bf90 => XStep m mh x (fun _ Gr G => x 8 - x 7 < (xK m x) ∧ G = revG (revG Gr (xbs m x) (x 7 - (xbs m x)) ((x 7 - (xbs m x)) / 2)) (x 7) (x 8 - x 7) ((x 8 - x 7) / 2))
  | .bfa0 => XStep m mh x (fun _ Gr G => x 8 - x 7 < (xK m x) ∧ x 12 < (x 8 - (xbs m x)) / 2 ∧ G = revG (revG (revG Gr (xbs m x) (x 7 - (xbs m x)) ((x 7 - (xbs m x)) / 2)) (x 7) (x 8 - x 7) ((x 8 - x 7) / 2)) (xbs m x) (x 8 - (xbs m x)) (x 12))
  | .bfb0 => XStep m mh x (fun _ Gr G => x 8 - x 7 < (xK m x) ∧ x 12 < (x 8 - (xbs m x)) / 2 ∧ x 13 < cfg.E ∧ G = xchB ((xbs m x) + x 12) (x 8 - 1 - x 12) (x 13) (revG (revG (revG Gr (xbs m x) (x 7 - (xbs m x)) ((x 7 - (xbs m x)) / 2)) (x 7) (x 8 - x 7) ((x 8 - x 7) / 2)) (xbs m x) (x 8 - (xbs m x)) (x 12)))
  | .bfdc => XRoll m mh x (fun _ _ _ => x 9 < (xn m x) ∧ x 7 = x 8 ∧ 0 < x 5)
  | .c050 => XStep m mh x (fun _ Gr G => (xK m x) ≤ x 8 - x 7 ∧ x 12 < (xK m x) ∧ G = bswapG Gr (xbs m x) (x 7) (x 12))
  | .c064 => XStep m mh x (fun _ Gr G => (xK m x) ≤ x 8 - x 7 ∧ x 12 < (xK m x) ∧ x 13 < cfg.E ∧ G = xchB ((xbs m x) + x 12) (x 7 + x 12) (x 13) (bswapG Gr (xbs m x) (x 7) (x 12)))
  | .b0f0 => XFin m mh x (fun Gp Chr Gr Ch G => G = Gr ∧ Ch = Chr ∧ 512 < (xll m x))
  | .c0e4 => XFin m mh x (fun Gp Chr Gr Ch G => G = Gr ∧ Ch = Chr ∧ (xll m x) ≤ 512)
  | .c120 => XFin m mh x (fun Gp Chr Gr Ch G => (xll m x) ≤ 512 ∧ MergeAt cfg.E cfg.key (xP m x) Gr G (xla m x) (xll m x) (xL m x Gp) (xYf m x Gr) (x 10) (x 11) ∧ MergeX cfg.E (xP m x) Gr G Ch (xll m x) (xL m x Gp) ∧ x 10 < (xll m x) ∧ x 11 < (xYf m x Gr).length)
  | .c150 => XFin m mh x (fun Gp Chr Gr Ch G => (xll m x) ≤ 512 ∧ MergeAt cfg.E cfg.key (xP m x) Gr G (xla m x) (xll m x) (xL m x Gp) (xYf m x Gr) (x 10) (x 11 + x 12) ∧ MergeX cfg.E (xP m x) Gr G Ch (xll m x) (xL m x Gp) ∧ x 10 < (xll m x) ∧ x 11 + x 12 < (xYf m x Gr).length)
  | .c164 => XFin m mh x (fun Gp Chr Gr Ch G => (xll m x) ≤ 512 ∧ MergeAt cfg.E cfg.key (xP m x) Gr G (xla m x) (xll m x) (xL m x Gp) (xYf m x Gr) (x 10) (x 11 + x 12) ∧ MergeX cfg.E (xP m x) Gr G Ch (xll m x) (xL m x Gp) ∧ x 10 < (xll m x) ∧ x 11 + x 12 < (xYf m x Gr).length ∧ mh.reg 10 = BaLessThan.res (ltBy cfg.key (row cfg.E G ((xla m x) + (xll m x) + x 11 + x 12)) (row cfg.E Ch (x 10))))
  | .c180 => XFin m mh x (fun Gp Chr Gr Ch G => (xll m x) ≤ 512 ∧ MergeAt cfg.E cfg.key (xP m x) Gr G (xla m x) (xll m x) (xL m x Gp) (xYf m x Gr) (x 10) (x 11 + x 12 + 1) ∧ MergeX cfg.E (xP m x) Gr G Ch (xll m x) (xL m x Gp) ∧ x 10 < (xll m x))
  | .c1a4 => XFin m mh x (fun Gp Chr Gr Ch G => (xll m x) ≤ 512 ∧ MergeAt cfg.E cfg.key (xP m x) Gr G (xla m x) (xll m x) (xL m x Gp) (xYf m x Gr) (x 10 + 1) (x 11 + x 12) ∧ MergeX cfg.E (xP m x) Gr G Ch (xll m x) (xL m x Gp) ∧ x 11 + x 12 < (xYf m x Gr).length)
  | .c254 => XFin m mh x (fun Gp Chr Gr Ch G => (xll m x) ≤ 512 ∧ MergeAt cfg.E cfg.key (xP m x) Gr G (xla m x) (xll m x) (xL m x Gp) (xYf m x Gr) (x 10) (x 11) ∧ MergeX cfg.E (xP m x) Gr G Ch (xll m x) (xL m x Gp) ∧ (x 10 = (xll m x) ∨ x 11 = (xYf m x Gr).length))
  | .c280 => IpIt m mh (x 0) (x 1) (x 3) (x 2 + 1)
  | .c2f0 => XFin m mh x (fun Gp Chr Gr Ch G => 512 < (xll m x) ∧ MergeAt cfg.E cfg.key (xP m x) Gr G (xla m x) (xll m x) (xL m x Gp) (xYf m x Gr) (x 10) (x 11) ∧ MergeI cfg.E (xP m x) Gr G (xla m x) (xll m x) (xL m x Gp) (x 10) (x 11) ∧ x 10 < (xll m x) ∧ x 11 < (xYf m x Gr).length)
  | .c360 => XFin m mh x (fun Gp Chr Gr Ch G => 512 < (xll m x) ∧ MergeAt cfg.E cfg.key (xP m x) Gr G (xla m x) (xll m x) (xL m x Gp) (xYf m x Gr) (x 10) (x 11 + x 12) ∧ MergeI cfg.E (xP m x) Gr G (xla m x) (xll m x) (xL m x Gp) (x 10) (x 11 + x 12) ∧ x 10 < (xll m x) ∧ x 11 + x 12 < (xYf m x Gr).length)
  | .c380 => XFin m mh x (fun Gp Chr Gr Ch G => 512 < (xll m x) ∧ MergeAt cfg.E cfg.key (xP m x) Gr G (xla m x) (xll m x) (xL m x Gp) (xYf m x Gr) (x 10) (x 11 + x 12) ∧ MergeI cfg.E (xP m x) Gr G (xla m x) (xll m x) (xL m x Gp) (x 10) (x 11 + x 12) ∧ x 10 < (xll m x) ∧ x 11 + x 12 < (xYf m x Gr).length ∧ mh.reg 10 = BaLessThan.res (lt3 G ((xla m x) + (xll m x) + x 11 + x 12) ((xb2s m x) + x 10)))
  | .c39c => XFin m mh x (fun Gp Chr Gr Ch G => 512 < (xll m x) ∧ ∃ Gm, MergeAt cfg.E cfg.key (xP m x) Gr Gm (xla m x) (xll m x) (xL m x Gp) (xYf m x Gr) (x 10) (x 11 + x 12) ∧ MergeI cfg.E (xP m x) Gr Gm (xla m x) (xll m x) (xL m x Gp) (x 10) (x 11 + x 12) ∧ x 10 < (xll m x) ∧ x 11 + x 12 < (xYf m x Gr).length ∧ lt3 Gm ((xla m x) + (xll m x) + x 11 + x 12) ((xb2s m x) + x 10) = true ∧ G = xchB ((xla m x) + x 10 + x 11 + x 12) ((xla m x) + (xll m x) + x 11 + x 12) (x 13) Gm ∧ x 13 < cfg.E)
  | .c430 => XFin m mh x (fun Gp Chr Gr Ch G => 512 < (xll m x) ∧ ∃ Gm, MergeAt cfg.E cfg.key (xP m x) Gr Gm (xla m x) (xll m x) (xL m x Gp) (xYf m x Gr) (x 10) (x 11) ∧ MergeI cfg.E (xP m x) Gr Gm (xla m x) (xll m x) (xL m x Gp) (x 10) (x 11) ∧ x 10 < (xll m x) ∧ x 11 < (xYf m x Gr).length ∧ lt3 Gm ((xla m x) + (xll m x) + x 11) ((xb2s m x) + x 10) = false ∧ G = xchB ((xla m x) + x 10 + x 11) ((xb2s m x) + x 10) (x 13) Gm ∧ x 13 < cfg.E)
  | .c500 => XFin m mh x (fun Gp Chr Gr Ch G => 512 < (xll m x) ∧ MergeAt cfg.E cfg.key (xP m x) Gr G (xla m x) (xll m x) (xL m x Gp) (xYf m x Gr) (x 10) (x 11) ∧ MergeI cfg.E (xP m x) Gr G (xla m x) (xll m x) (xL m x Gp) (x 10) (x 11) ∧ (x 10 = (xll m x) ∨ x 11 = (xYf m x Gr).length))
  | .c540 => XFin m mh x (fun Gp Chr Gr Ch G => 512 < (xll m x) ∧ ∃ Gm, MergeAt cfg.E cfg.key (xP m x) Gr Gm (xla m x) (xll m x) (xL m x Gp) (xYf m x Gr) (x 10) (x 11) ∧ MergeI cfg.E (xP m x) Gr Gm (xla m x) (xll m x) (xL m x Gp) (x 10) (x 11) ∧ x 11 = (xYf m x Gr).length ∧ x 12 < (xll m x) - x 10 ∧ G = bswapG Gm ((xla m x) + x 10 + x 11) ((xb2s m x) + x 10) (x 12))
  | .c554 => XFin m mh x (fun Gp Chr Gr Ch G => 512 < (xll m x) ∧ ∃ Gm, MergeAt cfg.E cfg.key (xP m x) Gr Gm (xla m x) (xll m x) (xL m x Gp) (xYf m x Gr) (x 10) (x 11) ∧ MergeI cfg.E (xP m x) Gr Gm (xla m x) (xll m x) (xL m x Gp) (x 10) (x 11) ∧ x 11 = (xYf m x Gr).length ∧ x 12 < (xll m x) - x 10 ∧ G = xchB ((xla m x) + x 10 + x 11 + x 12) ((xb2s m x) + x 10 + x 12) (x 13) (bswapG Gm ((xla m x) + x 10 + x 11) ((xb2s m x) + x 10) (x 12)) ∧ x 13 < cfg.E)

set_option maxHeartbeats 400000 in
/-- The phase's budget. -/
def I3.bud (m mh : Machine) : I3 → Nat
  | .aed0 => bF (rN 24 mh) m mh + 2 ^ 35 + 2 ^ 17 * (rN 24 mh - rN 19 mh) + 800
  | .af2c => bF (rN 24 mh) m mh + 2 ^ 35 + 2 ^ 17 * (rN 24 mh - rN 19 mh) + 700
  | .af6c => bF (sN 192 m mh) m mh + 2 ^ 35 + 2 ^ 17 * ((sN 192 m mh) - rN 19 mh) + 200
  | .af88 => bF (sN 192 m mh) m mh + 2 ^ 17 * ((sN 192 m mh) - rN 19 mh) + 2 ^ 25
  | .afd4 => bF (sN 192 m mh) m mh + 2 ^ 16 * ((sN 192 m mh) - rN 19 mh) + 2 ^ 24 + 2 ^ 12 * (rN 22 mh - rN 12 mh) + 2 ^ 20
  | .afe4 => bF (sN 192 m mh) m mh + 2 ^ 16 * ((sN 192 m mh) - rN 19 mh) + 2 ^ 24 + 2 ^ 12 * (rN 22 mh - rN 12 mh) + 2 ^ 20 - 10 * rN 13 mh - 10
  | .b020 => bF (sN 192 m mh) m mh + 2 ^ 16 * ((sN 192 m mh) - rN 19 mh) + 2 ^ 24 + 2 ^ 19 + 2 ^ 11 * rN 10 mh
  | .b048 => bF (sN 192 m mh) m mh + 2 ^ 16 * ((sN 192 m mh) - rN 19 mh) + 2 ^ 24 + 2 ^ 18
  | .b07c => bF (sN 192 m mh) m mh + 2 ^ 16 * ((sN 192 m mh) - rN 19 mh) + 2 ^ 24 + 2 ^ 18 + 2 ^ 11 * (rN 10 mh - rN 11 mh) + 2 ^ 10
  | .b09c => bF (sN 192 m mh) m mh + 2 ^ 16 * ((sN 192 m mh) - rN 19 mh) + 2 ^ 24 + 2 ^ 18 + 2 ^ 11 * (rN 10 mh - rN 11 mh) + 2 ^ 10 - 10 * wd 15 12 mh - 10
  | .b0c8 => bF (sN 192 m mh) m mh + 2 ^ 16 * ((sN 192 m mh) - rN 19 mh) + 2 ^ 23
  | .b258 => bF (sN 192 m mh) m mh + psi (sN 192 m mh) (rN 19 mh) (rN 29 mh) (rN 31 mh != rN 21 mh) (rN 26 mh - sN 344 m mh) + 3000
  | .b29c => bF (sN 192 m mh) m mh + psi (sN 192 m mh) (rN 19 mh) (rN 29 mh) (sN 200 m mh != sN 208 m mh) (rN 26 mh - rN 22 mh) + 2000
  | .b300 => bF (sN 192 m mh) m mh + psi (sN 192 m mh) (rN 19 mh) (rN 29 mh) (sN 200 m mh != sN 208 m mh) (rN 26 mh - rN 22 mh) + 1000
  | .b33c => bF (sN 192 m mh) m mh + psi (sN 192 m mh) (rN 19 mh) (rN 26 mh) (sN 200 m mh != sN 208 m mh) (rN 21 mh) + 500
  | .b380 => bF (sN 192 m mh) m mh + psi (sN 192 m mh) (rN 19 mh) (sN 344 m mh) (sN 200 m mh != sN 208 m mh) (rN 21 mh) + 400
  | .b3a0 => bF (sN 192 m mh) m mh + psi (sN 192 m mh) (rN 19 mh) (sN 344 m mh) (sN 200 m mh != sN 208 m mh) (rN 21 mh) + 300
  | .b3c0 => bF (sN 192 m mh) m mh + psi (sN 192 m mh) (rN 19 mh) (sN 344 m mh) (sN 200 m mh != sN 208 m mh) (rN 22 mh) + 356
  | .b62c => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 24 mh) (sN 344 m mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (sN 344 m mh - rN 24 mh) + 1100) + 2 ^ 11 * (rN 24 mh - rN 19 mh) + 3 * 2 ^ 11 * sN 296 m mh + 2 ^ 12 + 2 ^ 12 + 2 ^ 9 * ((sN 408 m mh - rN 22 mh) / sN 296 m mh) + 512
  | .b644 => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 24 mh) (sN 344 m mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (sN 344 m mh - rN 24 mh) + 1100) + 2 ^ 11 * (rN 24 mh - rN 19 mh) + 3 * 2 ^ 11 * sN 296 m mh + 2 ^ 12 + 2 ^ 12 + 2 ^ 9 * ((sN 408 m mh - rN 22 mh) / sN 296 m mh) + 64
  | .b410 => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 24 mh) (sN 344 m mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (sN 344 m mh - rN 24 mh) + 1100) + 2 ^ 11 * (rN 24 mh - rN 19 mh) + 3 * 2 ^ 11 * sN 296 m mh + 2 ^ 12 + 2 ^ 12 + 256
  | .b43c => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 24 mh) (sN 344 m mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (sN 344 m mh - rN 24 mh) + 1100) + 2 ^ 11 * (rN 24 mh - rN 19 mh) + 2 * 2 ^ 11 * sN 296 m mh + 2 ^ 12 + 2 ^ 12 + 2 ^ 11 * (sN 296 m mh - rN 13 mh) + 128
  | .b450a => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 24 mh) (sN 344 m mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (sN 344 m mh - rN 24 mh) + 1100) + 2 ^ 11 * (rN 24 mh - rN 19 mh) + 2 * 2 ^ 11 * sN 296 m mh + 2 ^ 12 + 2 ^ 12 + 2 ^ 11 * (sN 296 m mh - rN 11 mh) + 120 - 10 * rN 12 mh
  | .b450b => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 24 mh) (sN 344 m mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (sN 344 m mh - rN 24 mh) + 1100) + 2 ^ 11 * (rN 24 mh - rN 19 mh) + 2 * 2 ^ 11 * sN 296 m mh + 2 ^ 12 + 2 ^ 12 + 2 ^ 11 * (sN 296 m mh - rN 11 mh) + 120 - 10 * rN 12 mh
  | .b48c => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 24 mh) (sN 344 m mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (sN 344 m mh - rN 24 mh) + 1100) + 2 ^ 11 * (rN 24 mh - rN 19 mh) + 2 ^ 12 * sN 296 m mh + 2 ^ 12 + 2 ^ 12 - 10 * rN 10 mh
  | .b4fc => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 24 mh) (sN 344 m mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (sN 344 m mh - rN 24 mh) + 1100) + 2 ^ 12 * sN 296 m mh + 2 ^ 12 + 2 ^ 11 * (rN 24 mh - rN 19 mh) + 1024
  | .b540 => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 24 mh) (sN 344 m mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (sN 344 m mh - rN 24 mh) + 1100) + 2 ^ 12 * sN 296 m mh + 2 ^ 12 + 2 ^ 11 * (rN 24 mh - (rN 19 mh + tN 10 mh)) + 900
  | .b554 => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 24 mh) (sN 344 m mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (sN 344 m mh - rN 24 mh) + 1100) + 2 ^ 12 * sN 296 m mh + 2 ^ 12 + 2 ^ 11 * (rN 24 mh - (rN 19 mh + tN 25 mh)) + 400
  | .b570 => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 24 mh) (sN 344 m mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (sN 344 m mh - rN 24 mh) + 1100) + 2 ^ 12 * sN 296 m mh + 2 ^ 12 + 2 ^ 11 * (rN 24 mh - (rN 19 mh + tN 25 mh + 1)) + 1500
  | .b594 => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 24 mh) (sN 344 m mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (sN 344 m mh - rN 24 mh) + 1100) + 2 ^ 12 * sN 296 m mh + 2 ^ 12 + 2 ^ 11 * (rN 24 mh - (rN 19 mh + tN 25 mh + 1)) + 1500
  | .b92c => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 24 mh) (sN 344 m mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (sN 344 m mh - rN 24 mh) + 1100) + 2 ^ 12 * sN 296 m mh + 2 ^ 12 + 1024
  | .b958 => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 24 mh) (sN 344 m mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (sN 344 m mh - rN 24 mh) + 1100) + 2 ^ 12 * sN 296 m mh + 2 ^ 12 + 500
  | .b964 => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 24 mh) (sN 344 m mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (sN 344 m mh - rN 24 mh) + 1100) + 2 ^ 12 * sN 296 m mh + 2 ^ 12 + 400
  | .b9b8 => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 19 mh - rN 22 mh) (rN 19 mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (rN 22 mh) + 1100) + 2 ^ 11 * rN 22 mh + 1040
  | .baf4 => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 19 mh - rN 22 mh) (rN 19 mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (rN 22 mh) + 1100) + 2 ^ 11 * rN 22 mh + 2 ^ 11 * ((sN 296 m mh) - rN 13 mh) + 1024
  | .bb08 => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 19 mh - rN 22 mh) (rN 19 mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (rN 22 mh) + 1100) + 2 ^ 11 * rN 22 mh + 2 ^ 11 * ((sN 296 m mh) - rN 11 mh) + 1014 - 10 * rN 12 mh
  | .bb50 => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 19 mh - rN 22 mh) (rN 19 mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (rN 22 mh) + 1100) + 2 ^ 11 * (rN 22 mh - rN 10 mh) + 1024
  | .bb60 => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 19 mh - rN 22 mh) (rN 19 mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (rN 22 mh) + 1100) + 2 ^ 11 * (rN 22 mh - rN 10 mh) + 1014 - 10 * rN 13 mh
  | .b2b4 => bF (sN 192 m mh) m mh + psi (sN 192 m mh) (rN 19 mh - rN 22 mh) (rN 29 mh) (sN 200 m mh != sN 208 m mh) (rN 22 mh) + 1100
  | .bbe8 => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 24 mh) (sN 344 m mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (sN 344 m mh - rN 24 mh) + 1100) + 2 ^ 12 * sN 296 m mh + 2 ^ 12 + 2 ^ 11 * (rN 24 mh - (rN 19 mh + rN 22 mh)) + 2000
  | .bc64 => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 24 mh) (sN 344 m mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (sN 344 m mh - rN 24 mh) + 1100) + 2 ^ 12 * sN 296 m mh + 2 ^ 12 + 2 ^ 11 * (rN 24 mh - (rN 19 mh + rN 22 mh)) + 1900
  | .bc84 => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 24 mh) (sN 344 m mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (sN 344 m mh - rN 24 mh) + 1100) + 2 ^ 12 * sN 296 m mh + 2 ^ 12 + 2 ^ 11 * (rN 24 mh - (rN 19 mh + rN 22 mh)) + 1400
  | .bcac => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 24 mh) (sN 344 m mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (sN 344 m mh - rN 24 mh) + 1100) + 2 ^ 12 * sN 296 m mh + 2 ^ 12 + 2 ^ 11 * (rN 24 mh - (rN 19 mh + rN 22 mh + 1)) + 3000 - 9 * wd 12 21 mh
  | .bd28 => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 24 mh) (sN 344 m mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (sN 344 m mh - rN 24 mh) + 1100) + 2 ^ 12 * sN 296 m mh + 2 ^ 12 + 2 ^ 11 * (rN 24 mh - (rN 19 mh + rN 22 mh + 1)) + 3000 - 9 * wd 10 13 mh
  | .be50 => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 24 mh) (sN 344 m mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (sN 344 m mh - rN 24 mh) + 1100) + 2 ^ 12 * sN 296 m mh + 2 ^ 12 + 2 ^ 11 * (rN 11 mh - rN 10 mh) + 1024
  | .be64 => bF (sN 192 m mh) m mh + (psi (sN 192 m mh) (rN 24 mh) (sN 344 m mh + sN 296 m mh) (sN 200 m mh != sN 208 m mh) (sN 344 m mh - rN 24 mh) + 1100) + 2 ^ 12 * sN 296 m mh + 2 ^ 12 + 2 ^ 11 * (rN 11 mh - rN 10 mh) + 1014 - 9 * wd 16 13 mh
  | .bef8 => bF (sN 192 m mh) m mh + psi (sN 192 m mh) (rN 19 mh) (rN 22 mh + rN 11 mh) false (rN 11 mh) + 2100 + 2 ^ 11 + 2 ^ 11 * (rN 13 mh - rN 14 mh + rN 11 mh / 2 + (rN 12 mh + rN 11 mh) / 2)
  | .bf10 => bF (sN 192 m mh) m mh + psi (sN 192 m mh) (rN 19 mh) (rN 22 mh + rN 11 mh) false (rN 11 mh) + 2100 + 2 ^ 11 + 2 ^ 11 * (rN 13 mh - rN 14 mh + rN 11 mh / 2 + (rN 12 mh + rN 11 mh) / 2) - 9 * rN 15 mh - 10
  | .bf54 => bF (sN 192 m mh) m mh + psi (sN 192 m mh) (rN 19 mh) (rN 22 mh + rN 11 mh) false (rN 11 mh) + 2100 + 2 ^ 11 + 2 ^ 11 * (rN 14 mh - rN 15 mh + rN 13 mh / 2)
  | .bf64 => bF (sN 192 m mh) m mh + psi (sN 192 m mh) (rN 19 mh) (rN 22 mh + rN 11 mh) false (rN 11 mh) + 2100 + 2 ^ 11 + 2 ^ 11 * (rN 14 mh - rN 15 mh + rN 13 mh / 2) - 9 * rN 17 mh - 10
  | .bf90 => bF (sN 192 m mh) m mh + psi (sN 192 m mh) (rN 19 mh) (rN 22 mh + rN 11 mh) false (rN 11 mh) + 2100 + 2 ^ 11 + 2 ^ 11 * (rN 13 mh / 2)
  | .bfa0 => bF (sN 192 m mh) m mh + psi (sN 192 m mh) (rN 19 mh) (rN 22 mh + rN 11 mh) false (rN 11 mh) + 2100 + 2 ^ 11 + 2 ^ 11 * (rN 13 mh - rN 14 mh) - 16
  | .bfb0 => bF (sN 192 m mh) m mh + psi (sN 192 m mh) (rN 19 mh) (rN 22 mh + rN 11 mh) false (rN 11 mh) + 2100 + 2 ^ 11 + 2 ^ 11 * (rN 13 mh - rN 14 mh) - 9 * rN 15 mh - 10 - 16
  | .bfdc => bF (sN 192 m mh) m mh + psi (sN 192 m mh) (rN 19 mh) (rN 22 mh + rN 11 mh) false (rN 11 mh) + 2100
  | .c050 => bF (sN 192 m mh) m mh + psi (sN 192 m mh) (rN 19 mh) (sN 344 m mh + rN 7 mh) true (rN 7 mh) + 3000 + 2 ^ 11 + 2 ^ 11 * (rN 7 mh - rN 13 mh)
  | .c064 => bF (sN 192 m mh) m mh + psi (sN 192 m mh) (rN 19 mh) (sN 344 m mh + rN 7 mh) true (rN 7 mh) + 3000 + 2 ^ 11 + 2 ^ 11 * (rN 7 mh - rN 11 mh) - 9 * rN 12 mh - 10
  | .b0f0 => bF (sN 192 m mh) m mh + 2 ^ 11 * ((sN 192 m mh) - rN 19 mh) + 2 ^ 20
  | .c0e4 => bF (sN 192 m mh) m mh + 2 ^ 11 * ((sN 192 m mh) - rN 19 mh) + 2 ^ 20
  | .c120 => bF (sN 192 m mh) m mh + 2 ^ 11 * ((sN 192 m mh) - rN 19 mh) + 1024
  | .c150 => bF (sN 192 m mh) m mh + 2 ^ 11 * ((sN 192 m mh) - (rN 19 mh + tN 10 mh)) + 900
  | .c164 => bF (sN 192 m mh) m mh + 2 ^ 11 * ((sN 192 m mh) - (rN 19 mh + tN 26 mh)) + 400
  | .c180 => bF (sN 192 m mh) m mh + 2 ^ 11 * ((sN 192 m mh) - (rN 19 mh + tN 26 mh + 1)) + 1500
  | .c1a4 => bF (sN 192 m mh) m mh + 2 ^ 11 * ((sN 192 m mh) - (rN 19 mh + tN 26 mh + 1)) + 1500
  | .c254 => bF (sN 192 m mh) m mh + 200
  | .c280 => bF (sN 192 m mh) m mh + 100
  | .c2f0 => bF (sN 192 m mh) m mh + 2 ^ 11 * ((sN 192 m mh) - (rN 19 mh + rN 22 mh)) + 2000
  | .c360 => bF (sN 192 m mh) m mh + 2 ^ 11 * ((sN 192 m mh) - (rN 19 mh + rN 22 mh)) + 1900
  | .c380 => bF (sN 192 m mh) m mh + 2 ^ 11 * ((sN 192 m mh) - (rN 19 mh + rN 22 mh)) + 1400
  | .c39c => bF (sN 192 m mh) m mh + 2 ^ 11 * ((sN 192 m mh) - (rN 19 mh + rN 22 mh + 1)) + 3000 - 9 * wd 12 26 mh
  | .c430 => bF (sN 192 m mh) m mh + 2 ^ 11 * ((sN 192 m mh) - (rN 19 mh + rN 22 mh + 1)) + 3000 - 9 * wd 10 15 mh
  | .c500 => bF (sN 192 m mh) m mh + 2 ^ 11 * (rN 30 mh - rN 19 mh - rN 16 mh) + 1100
  | .c540 => bF (sN 192 m mh) m mh + 2 ^ 11 * (rN 11 mh - rN 10 mh) + 1024
  | .c554 => bF (sN 192 m mh) m mh + 2 ^ 11 * (rN 11 mh - rN 10 mh) + 1014 - 9 * wd 16 13 mh

/-- The phase's start state. -/
def I3.S : I3 → SState
  | .aed0 => (SF cfg)
  | .af2c => (SF cfg)
  | .af6c => (SF cfg)
  | .af88 => (SF cfg)
  | .afd4 => (SF cfg)
  | .afe4 => (SBK cfg 14 (some 13) 15 none)
  | .b020 => (SF cfg)
  | .b048 => (SF cfg)
  | .b07c => (SF cfg)
  | .b09c => (SBK cfg 15 none 14 none)
  | .b0c8 => (SF cfg)
  | .b258 => (SF cfg)
  | .b29c => (SF cfg)
  | .b300 => (SF cfg)
  | .b33c => (SF cfg)
  | .b380 => (SF cfg)
  | .b3a0 => (SF cfg)
  | .b3c0 => (SF cfg)
  | .b62c => (SF cfg)
  | .b644 => (SF cfg)
  | .b410 => (SF cfg)
  | .b43c => (SF cfg)
  | .b450a => (SBK cfg 13 (some 12) 14 none)
  | .b450b => (SB1 cfg 13 (some 12) 14)
  | .b48c => (SBK cfg 20 (some 10) 11 none)
  | .b4fc => (SF cfg)
  | .b540 => (SF cfg)
  | .b554 => (SF cfg)
  | .b570 => (SF cfg)
  | .b594 => (SF cfg)
  | .b92c => (SF cfg)
  | .b958 => (SF cfg)
  | .b964 => (SF cfg)
  | .b9b8 => (SF cfg)
  | .baf4 => (SF cfg)
  | .bb08 => (SBK cfg 13 (some 12) 14 none)
  | .bb50 => (SF cfg)
  | .bb60 => (SBK cfg 14 (some 13) 15 none)
  | .b2b4 => (SF cfg)
  | .bbe8 => (SF cfg)
  | .bc64 => (SF cfg)
  | .bc84 => (SF cfg)
  | .bcac => (SBK cfg 12 none 11 none)
  | .bd28 => (SBK cfg 10 none 26 none)
  | .be50 => (SF cfg)
  | .be64 => (SBK cfg 17 none 16 none)
  | .bef8 => (SF cfg)
  | .bf10 => (SBK cfg 16 (some 15) 17 (some 15))
  | .bf54 => (SF cfg)
  | .bf64 => (SBK cfg 5 (some 17) 6 none)
  | .bf90 => (SF cfg)
  | .bfa0 => (SF cfg)
  | .bfb0 => (SBK cfg 16 (some 15) 17 none)
  | .bfdc => (SF cfg)
  | .c050 => (SF cfg)
  | .c064 => (SBK cfg 13 (some 12) 14 (some 12))
  | .b0f0 => (SF cfg)
  | .c0e4 => (SF cfg)
  | .c120 => (SF cfg)
  | .c150 => (SF cfg)
  | .c164 => (SF cfg)
  | .c180 => (SF cfg)
  | .c1a4 => (SF cfg)
  | .c254 => (SF cfg)
  | .c280 => (SF cfg)
  | .c2f0 => (SF cfg)
  | .c360 => (SF cfg)
  | .c380 => (SF cfg)
  | .c39c => (SBK cfg 12 none 11 none)
  | .c430 => (SBK cfg 10 none 25 none)
  | .c500 => (SF cfg)
  | .c540 => (SF cfg)
  | .c554 => (SBK cfg 17 none 16 none)

/-- The phase's environment. -/
def I3.env (m mh : Machine) : I3 → Env
  | .aed0 => envF cfg m mh
  | .af2c => envF cfg m mh
  | .af6c => envF cfg m mh
  | .af88 => envF cfg m mh
  | .afd4 => envF cfg m mh
  | .afe4 => (envBK cfg 14 (some 13) 15 none m mh)
  | .b020 => envF cfg m mh
  | .b048 => envF cfg m mh
  | .b07c => envF cfg m mh
  | .b09c => (envBK cfg 15 none 14 none m mh)
  | .b0c8 => envF cfg m mh
  | .b258 => envF cfg m mh
  | .b29c => envF cfg m mh
  | .b300 => envF cfg m mh
  | .b33c => envF cfg m mh
  | .b380 => envF cfg m mh
  | .b3a0 => envF cfg m mh
  | .b3c0 => envF cfg m mh
  | .b62c => envF cfg m mh
  | .b644 => envF cfg m mh
  | .b410 => envF cfg m mh
  | .b43c => envF cfg m mh
  | .b450a => (envBK cfg 13 (some 12) 14 none m mh)
  | .b450b => (envB1 cfg 13 (some 12) m mh)
  | .b48c => (envBK cfg 20 (some 10) 11 none m mh)
  | .b4fc => envF cfg m mh
  | .b540 => envF cfg m mh
  | .b554 => envF cfg m mh
  | .b570 => envF cfg m mh
  | .b594 => envF cfg m mh
  | .b92c => envF cfg m mh
  | .b958 => envF cfg m mh
  | .b964 => envF cfg m mh
  | .b9b8 => envF cfg m mh
  | .baf4 => envF cfg m mh
  | .bb08 => (envBK cfg 13 (some 12) 14 none m mh)
  | .bb50 => envF cfg m mh
  | .bb60 => (envBK cfg 14 (some 13) 15 none m mh)
  | .b2b4 => envF cfg m mh
  | .bbe8 => envF cfg m mh
  | .bc64 => envF cfg m mh
  | .bc84 => envF cfg m mh
  | .bcac => (envBK cfg 12 none 11 none m mh)
  | .bd28 => (envBK cfg 10 none 26 none m mh)
  | .be50 => envF cfg m mh
  | .be64 => (envBK cfg 17 none 16 none m mh)
  | .bef8 => envF cfg m mh
  | .bf10 => (envBK cfg 16 (some 15) 17 (some 15) m mh)
  | .bf54 => envF cfg m mh
  | .bf64 => (envBK cfg 5 (some 17) 6 none m mh)
  | .bf90 => envF cfg m mh
  | .bfa0 => envF cfg m mh
  | .bfb0 => (envBK cfg 16 (some 15) 17 none m mh)
  | .bfdc => envF cfg m mh
  | .c050 => envF cfg m mh
  | .c064 => (envBK cfg 13 (some 12) 14 (some 12) m mh)
  | .b0f0 => envF cfg m mh
  | .c0e4 => envF cfg m mh
  | .c120 => envF cfg m mh
  | .c150 => envF cfg m mh
  | .c164 => envF cfg m mh
  | .c180 => envF cfg m mh
  | .c1a4 => envF cfg m mh
  | .c254 => envF cfg m mh
  | .c280 => envF cfg m mh
  | .c2f0 => envF cfg m mh
  | .c360 => envF cfg m mh
  | .c380 => envF cfg m mh
  | .c39c => (envBK cfg 12 none 11 none m mh)
  | .c430 => (envBK cfg 10 none 25 none m mh)
  | .c500 => envF cfg m mh
  | .c540 => envF cfg m mh
  | .c554 => (envBK cfg 17 none 16 none m mh)

/-! ## The form -/

/-- An interior pair-loop cut at phase `ph`. -/
def i3F (ph : I3) : Form Machine where
  pc := ph.pc
  nv := 16
  regs := fun m x => ph.regs m x
  facts := [preF, commonF,
    ⟨.lin, "level", fun m x _ => LvOk m (x 0) (x 1), none⟩,
    ⟨.lin, "inplace", fun m x _ => IpOk m (x 0) (x 1) (x 3) (x 2), none⟩,
    ⟨.mem, "slots", fun m x mh => SlotsAre mh (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ ph.slots m x), none⟩,
    ⟨.atom, "items", fun m x mh => ph.P m mh x, none⟩]

/-- What `i3F` says, as a proposition over the 16 variables. -/
def I3A (ph : I3) (m mh : Machine) : Prop :=
  ∃ x : Vars, Pre cfg m ∧ mh.pc.toNat = ph.pc ∧ Common cfg m mh ∧ LvOk m (x 0) (x 1) ∧
    IpOk m (x 0) (x 1) (x 3) (x 2) ∧
    SlotsAre mh (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ ph.slots m x) ∧
    ph.P m mh x ∧ RegsAre mh (ph.regs m x)

theorem exs_elim {n : Nat} {P : Vars → Prop} : ∀ {Q : Prop}, (∀ x, P x → Q) → Exs n P → Q := by
  induction n generalizing P with
  | zero => intro Q h hx; exact h _ hx
  | succ n ih => intro Q h ⟨a, hx⟩; exact ih (fun x hx' => h _ hx') hx

theorem i3F_A {ph : I3} {m mh : Machine} (h : (i3F ph).A m mh) : I3A ph m mh := by
  obtain ⟨hpc, hx⟩ := h
  refine exs_elim (fun x hb => ?_) hx
  simp only [Form.body, i3F, Facts, Slots] at hb
  obtain ⟨hr, -, hp, hc, hl, hi, hs, ht, -⟩ := hb
  exact ⟨x, hp, hpc, hc, hl, hi, hs, ht, regsAre_iff.mpr hr⟩

/-- `Exs n P` from a witness whose variables from `n` on are `0`. -/
theorem exs_intro : ∀ {n : Nat} {P : Vars → Prop} (x : Vars), (∀ j, n ≤ j → x j = 0) → P x → Exs n P
  | 0, P, x, h0, hx => by
    have : x = fun _ => 0 := funext fun j => h0 j (Nat.zero_le j)
    subst this; exact hx
  | n + 1, P, x, h0, hx => by
    refine ⟨x 0, exs_intro (fun j => x (j + 1)) (fun j hj => h0 (j + 1) (by omega)) ?_⟩
    have : Vars.cons (x 0) (fun j => x (j + 1)) = x := funext fun j => by cases j <;> rfl
    rw [this]; exact hx

/-- The first 16 variables of `x`, the rest `0` (a witness for `i3F_of`; `vars16 x j` reduces to
`x j` for a literal `j < 16` by `rfl`). -/
def vars16 (x : Vars) : Vars := fun j => if j < 16 then x j else 0

theorem vars16_tail (x : Vars) : ∀ j, 16 ≤ j → vars16 x j = 0 := fun j hj => by
  simp only [vars16]; rw [if_neg (by omega)]

/-- The converse of `i3F_A`: build the cut assertion from its parts at a witness `x` that vanishes
from `16` on (use `vars16`). -/
theorem i3F_of {ph : I3} {m mh : Machine} (x : Vars) (hx : ∀ j, 16 ≤ j → x j = 0)
    (hp : Pre cfg m) (hpc : mh.pc.toNat = ph.pc) (hc : Common cfg m mh) (hl : LvOk m (x 0) (x 1))
    (hi : IpOk m (x 0) (x 1) (x 3) (x 2))
    (hs : SlotsAre mh (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ ph.slots m x))
    (hP : ph.P m mh x) (hR : RegsAre mh (ph.regs m x)) : (i3F ph).A m mh := by
  refine ⟨hpc, exs_intro x hx ?_⟩
  simp only [Form.body, i3F, Facts, Slots]
  exact ⟨regsAre_iff.mp hR, trivial, hp, hc, hl, hi, hs, hP, trivial⟩

/-! ## The cuts -/

/-- An interior pair-loop cut. -/
def ci3 (ph : I3) : Cut Machine := ⟨ph.pc, ph.S, (i3F ph).A, fun m mh => ph.env m mh, fun m mh => ph.bud m mh⟩

/-- An unreachable cut point (assertion `False`; `unreachable (distinct keys)`: `mergeInPlace` and
the plain-rotation arm need `lastA > 512` without `buffer2`, or slot 248 = 0, which the distinct
keys' buffer extraction excludes). -/
def cu3 (pc : Nat) (S : SState) (env : Machine → Machine → Env) : Cut Machine :=
  ⟨pc, S, fun _ _ => False, env, fun _ _ => 0⟩

/-- The second cut at `B10553+0x4580` (`b450b`, `minA = blockA.start`): alt `1` of that pc. -/
def ci3_b450b : Cut Machine := { ci3 .b450b with alt := 1 }

/-- The pair loop's cuts and their leaves, in address order (`B10553+0x4580` twice, the second as
alt `1`). -/
def ip3_cuts : List (Cut Machine × List Leaf) := [
  (ci_adac, runI3_adac_leaves),
  (ci_add0, runI3_add0_leaves),
  (ci_adfc, runI3_adfc_leaves),
  (ci3 .aed0, runI3_aed0_leaves),
  (ci3 .af2c, runI3_af2c_leaves),
  (ci3 .af6c, runI3_af6c_leaves),
  (ci3 .af88, runI3_af88_leaves),
  (ci3 .afd4, runI3_afd4_leaves),
  (ci3 .afe4, runI3_afe4_leaves),
  (ci3 .b020, runI3_b020_leaves),
  (ci3 .b048, runI3_b048_leaves),
  (ci3 .b07c, runI3_b07c_leaves),
  (ci3 .b09c, runI3_b09c_leaves),
  (ci3 .b0c8, runI3_b0c8_leaves),
  (ci3 .b0f0, runI3_b0f0_leaves),
  (cu3 addr% B10553 + 0x4244 (SF cfg) (fun m mh => envF cfg m mh), runI3_b114_leaves),
  (cu3 addr% B10553 + 0x4264 (SF cfg) (fun m mh => envF cfg m mh), runI3_b134_leaves),
  (cu3 addr% B10553 + 0x4278 (SF cfg) (fun m mh => envF cfg m mh), runI3_b148_leaves),
  (cu3 addr% B10553 + 0x4298 (SF cfg) (fun m mh => envF cfg m mh), runI3_b168_leaves),
  (cu3 addr% B10553 + 0x42cc (SF cfg) (fun m mh => envF cfg m mh), runI3_b19c_leaves),
  (cu3 addr% B10553 + 0x42fc (SF cfg) (fun m mh => envF cfg m mh), runI3_b1cc_leaves),
  (cu3 addr% B10553 + 0x430c (SF cfg) (fun m mh => envF cfg m mh), runI3_b1dc_leaves),
  (cu3 addr% B10553 + 0x432c (SF cfg) (fun m mh => envF cfg m mh), runI3_b1fc_leaves),
  (ci3 .b258, runI3_b258_leaves),
  (ci3 .b29c, runI3_b29c_leaves),
  (ci3 .b2b4, runI3_b2b4_leaves),
  (ci3 .b300, runI3_b300_leaves),
  (ci3 .b33c, runI3_b33c_leaves),
  (ci3 .b380, runI3_b380_leaves),
  (ci3 .b3a0, runI3_b3a0_leaves),
  (ci3 .b3c0, runI3_b3c0_leaves),
  (ci3 .b410, runI3_b410_leaves),
  (ci3 .b43c, runI3_b43c_leaves),
  (ci3 .b450a, runI3_b450a_leaves),
  (ci3_b450b, runI3_b450b_leaves),
  (ci3 .b48c, runI3_b48c_leaves),
  (ci3 .b4fc, runI3_b4fc_leaves),
  (ci3 .b540, runI3_b540_leaves),
  (ci3 .b554, runI3_b554_leaves),
  (ci3 .b570, runI3_b570_leaves),
  (ci3 .b594, runI3_b594_leaves),
  (ci3 .b62c, runI3_b62c_leaves),
  (ci3 .b644, runI3_b644_leaves),
  (cu3 addr% B10553 + 0x47a8 (SF cfg) (fun m mh => envF cfg m mh), runI3_b678_leaves),
  (cu3 addr% B10553 + 0x47cc (SF cfg) (fun m mh => envF cfg m mh), runI3_b69c_leaves),
  (cu3 addr% B10553 + 0x47ec (SF cfg) (fun m mh => envF cfg m mh), runI3_b6bc_leaves),
  (cu3 addr% B10553 + 0x4800 (SF cfg) (fun m mh => envF cfg m mh), runI3_b6d0_leaves),
  (cu3 addr% B10553 + 0x4820 (SF cfg) (fun m mh => envF cfg m mh), runI3_b6f0_leaves),
  (cu3 addr% B10553 + 0x4878 (SF cfg) (fun m mh => envF cfg m mh), runI3_b748_leaves),
  (cu3 addr% B10553 + 0x488c (SBK cfg 5 none 17 none) (fun m mh => envBK cfg 5 none 17 none m mh), runI3_b75c_leaves),
  (cu3 addr% B10553 + 0x48d8 (SF cfg) (fun m mh => envF cfg m mh), runI3_b7a8_leaves),
  (cu3 addr% B10553 + 0x48ec (SBK cfg 5 none 17 none) (fun m mh => envBK cfg 5 none 17 none m mh), runI3_b7bc_leaves),
  (cu3 addr% B10553 + 0x4918 (SF cfg) (fun m mh => envF cfg m mh), runI3_b7e8_leaves),
  (cu3 addr% B10553 + 0x4928 (SF cfg) (fun m mh => envF cfg m mh), runI3_b7f8_leaves),
  (cu3 addr% B10553 + 0x493c (SBK cfg 16 none 15 none) (fun m mh => envBK cfg 16 none 15 none m mh), runI3_b80c_leaves),
  (cu3 addr% B10553 + 0x4968 (SF cfg) (fun m mh => envF cfg m mh), runI3_b838_leaves),
  (cu3 addr% B10553 + 0x498c (SF cfg) (fun m mh => envF cfg m mh), runI3_b85c_leaves),
  (cu3 addr% B10553 + 0x499c (SF cfg) (fun m mh => envF cfg m mh), runI3_b86c_leaves),
  (cu3 addr% B10553 + 0x49bc (SF cfg) (fun m mh => envF cfg m mh), runI3_b88c_leaves),
  (ci3 .b92c, runI3_b92c_leaves),
  (ci3 .b958, runI3_b958_leaves),
  (ci3 .b964, runI3_b964_leaves),
  (ci3 .b9b8, runI3_b9b8_leaves),
  (cu3 addr% B10553 + 0x4b2c (SF cfg) (fun m mh => envF cfg m mh), runI3_b9fc_leaves),
  (cu3 addr% B10553 + 0x4b40 (SBK cfg 16 (some 15) 17 none) (fun m mh => envBK cfg 16 (some 15) 17 none m mh), runI3_ba10_leaves),
  (cu3 addr% B10553 + 0x4b6c (SF cfg) (fun m mh => envF cfg m mh), runI3_ba3c_leaves),
  (cu3 addr% B10553 + 0x4b84 (SF cfg) (fun m mh => envF cfg m mh), runI3_ba54_leaves),
  (cu3 addr% B10553 + 0x4b9c (SBK cfg 16 (some 15) 17 (some 15)) (fun m mh => envBK cfg 16 (some 15) 17 (some 15) m mh), runI3_ba6c_leaves),
  (cu3 addr% B10553 + 0x4bd0 (SF cfg) (fun m mh => envF cfg m mh), runI3_baa0_leaves),
  (cu3 addr% B10553 + 0x4be4 (SBK cfg 15 (some 14) 16 none) (fun m mh => envBK cfg 15 (some 14) 16 none m mh), runI3_bab4_leaves),
  (ci3 .baf4, runI3_baf4_leaves),
  (ci3 .bb08, runI3_bb08_leaves),
  (ci3 .bb50, runI3_bb50_leaves),
  (ci3 .bb60, runI3_bb60_leaves),
  (ci3 .bbe8, runI3_bbe8_leaves),
  (ci3 .bc64, runI3_bc64_leaves),
  (ci3 .bc84, runI3_bc84_leaves),
  (ci3 .bcac, runI3_bcac_leaves),
  (ci3 .bd28, runI3_bd28_leaves),
  (ci3 .be50, runI3_be50_leaves),
  (ci3 .be64, runI3_be64_leaves),
  (ci3 .bef8, runI3_bef8_leaves),
  (ci3 .bf10, runI3_bf10_leaves),
  (ci3 .bf54, runI3_bf54_leaves),
  (ci3 .bf64, runI3_bf64_leaves),
  (ci3 .bf90, runI3_bf90_leaves),
  (ci3 .bfa0, runI3_bfa0_leaves),
  (ci3 .bfb0, runI3_bfb0_leaves),
  (ci3 .bfdc, runI3_bfdc_leaves),
  (ci3 .c050, runI3_c050_leaves),
  (ci3 .c064, runI3_c064_leaves),
  (ci3 .c0e4, runI3_c0e4_leaves),
  (ci3 .c120, runI3_c120_leaves),
  (ci3 .c150, runI3_c150_leaves),
  (ci3 .c164, runI3_c164_leaves),
  (ci3 .c180, runI3_c180_leaves),
  (ci3 .c1a4, runI3_c1a4_leaves),
  (ci3 .c254, runI3_c254_leaves),
  (ci3 .c280, runI3_c280_leaves),
  (ci3 .c2f0, runI3_c2f0_leaves),
  (ci3 .c360, runI3_c360_leaves),
  (ci3 .c380, runI3_c380_leaves),
  (ci3 .c39c, runI3_c39c_leaves),
  (ci3 .c430, runI3_c430_leaves),
  (ci3 .c500, runI3_c500_leaves),
  (ci3 .c540, runI3_c540_leaves),
  (ci3 .c554, runI3_c554_leaves)]

end ZesuExec.Fn.SortBlock.C10553
