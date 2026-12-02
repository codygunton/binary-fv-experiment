import ZesuExec.Fn.SortBlock.C9057.IpP3Forms
import ZesuExec.Fn.SortBlock.C9057.IpStates
import ZesuExec.Fn.SortBlock.C9057.QwForms
import ZesuExec.Fn.SortBlock.IpRoll

/-!
# `sort.block.block__anon_9057`: the drop's merges, copy and block swaps (S33 segment 3)

`block.zig` 628 (the `minA` scan), 644–662: inside a drop of the in-place pair merge's rolling
loop (pair `j`, `rp9`; the shared model of `Fn/SortBlock/IpRoll.lean`), as
`C10553/Ip3Items.lean`/`Ip3FormsB.lean` transcribed to this copy (24-byte elements, the cache at
`s0 − 0x31a8`, `mem.swap`/`blockSwap` inlined as 24-byte swap loops, `mergeInternal` swapping
elements). Logical variables as `C10553.i3F`: `x 0 = g`, `x 1 = D`, `x 2 = j`, `x 3 = s`, the
rolling state `x 4 = lr`, `x 5 = lbl`, `x 6 = bAe`, `x 7 = bBs`, `x 8 = bBe`, `x 9 = ix`, the
drop's split `x 10 = bsp` and minimum block `x 11 = mn`, the phase's own from `x 12`.

Phases (`S3`):
* `sc` `B9057+0x5b5c`, `sr` `B9057+0x5b84` (its comparator's return): the `minA` scan, `x 12`
  blocks scanned (`findA = bs + x12·K`), before the drop's `blockSwap` (`XRoll`);
* `mergeExternal` (`lastA ≤ 512`, `ai = x 12`, `bi = x 13`, `t = x 14`): `oh` `B9057+0x5a88`
  (outer head), `ih` `B9057+0x5ad0` (inner head, `t` B elements taken), `ir` `B9057+0x5ae4`
  (`lt(B[bi + t], cache[ai])` returned; `SEl 22 21 9`), `fin` `B9057+0x5c2c` (one side used
  up: `memcpy` of the cache's rest), `cr` `B9057+0x5c70` (after it);
* `md` `B9057+0x5c7c`: the merge done (`Merged`), all three merges join here;
* `cc` `B9057+0x5cc4`: block `ix` copied into the cache (`K ≤ 512`, `Copied`);
* `b2` `B9057+0x621c` (`K > 512`): `blockSwap(bs, buffer2.start, K)`, `x 12` elements swapped
  (`SBw 11 11 1 10`);
* `bb` `B9057+0x63f0`: `blockSwap(bsp, bs + K − (bs − bsp), bs − bsp)`, `x 12` swapped
  (`SBw 12 11 11 10`);
* `mergeInternal` (`lastA > 512`, `ai = x 12`, `bi = x 13`): `ih2` `B9057+0x65d4` (outer head),
  `im` `B9057+0x662c` (inner head), `ir2` `B9057+0x6648` (`lt(B[bi], buffer2[ai])` returned;
  `SIr`), `bs2` `B9057+0x6a0c` (the final `blockSwap` of the rest of `buffer2`, `x 14` swapped;
  `SSw 12 11 11 11`).

Frame slots (`s0 − k` is frame offset `0x3330 − k`): the pair loop's (`ip3S`, 216, 232, 208 =
`B.end`), the rolling loop's (184 = `B.end`, 8 = `B.end − K`, 264/272 = `blockB`, 24 =
`&items[blockB.start]`, 352 = `blockA.end`, 296 = `ix`, 328 = `lastA.start`, 304 = `lastA.end`), the
drop's (320 = `bs`, 336 = `bs + K`; from `B9057+0x572c` 344 = `bsp`, 288 = `lastB.end = bs`, 376 =
`B_remaining = bs − bsp`, 384 = `&items[bs]`) and `mergeInternal`'s (40, 48, 56, 168, 176, 192,
360, 368).

Budgets: `C10553.Ip3FormsB`'s with this copy's slots: the pair's floor `bF9` at `B.end` (slot
208), the potential after the drop `psi9` (`B.end`, `bsp`, `bs + K`, `blockB` nonempty,
`B_remaining`) plus `2^13 + 1100`, `2^11` per element of the merge, copy or swap left, `2^9` per
block of the scan left.
-/

namespace ZesuExec.Fn.SortBlock.C9057.S3
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy Inv MergeOf Sorted)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe pn0 pnn pfl neg)

/-! ## The pair and the drop's items -/

/-- Pair `j` of the in-place level: `A = [ia, pb)`, `B = [pb, pe)`, `block_size`, `buffer2`. -/
abbrev rp9 (m : Machine) (D g s j : Nat) : RPar :=
  ⟨ia m D g s j, pb m D g j, pe m D g j, ipBlk (lS m D g) s, b2s m g D s, b2e m g D s⟩

/-- The pair's start: the level's start items `G1`, the pair loop's invariant on `Gp`, the pair's
facts. -/
def PCtx9 (m : Machine) (g D s j : Nat) (G1 Gp : Nat → Nat → Byte) : Prop :=
  MInv cfg (G0 cfg m) (len m / D) (len m % D) D g G1 ∧
  IpPair cfg (G0 cfg m) (len m / D) (len m % D) D g (iF m D g s) (iB m D g s) j G1 Gp ∧
  PairOk cfg.E cfg.key Gp G1 (rp9 m D g s j)

section
variable (m mh : Machine) (x : Vars)

abbrev xP : RPar := rp9 m (x 1) (x 0) (x 3) (x 2)
abbrev xla : Nat := (xP m x).la (x 4) (x 6) (x 9)
abbrev xll : Nat := (xP m x).ll (x 9)
abbrev xbs : Nat := (xP m x).bs (x 4) (x 6) (x 9)
abbrev xK : Nat := (xP m x).K
abbrev xe : Nat := (xP m x).e
abbrev xn : Nat := (xP m x).n
abbrev xb2s : Nat := (xP m x).b2s

abbrev ItG (G : Nat → Nat → Byte) : Prop := SliceIs cfg.E (len m) (ptr m) mh G
abbrev ItC (Ch : Nat → Nat → Byte) : Prop := CacheIs m mh Ch
abbrev lt3 (G : Nat → Nat → Byte) (p q : Nat) : Bool := ltBy cfg.key (row cfg.E G p) (row cfg.E G q)

/-- The rolling state with one more fact. -/
def XRoll (F : (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop) : Prop :=
  ∃ G1 Gp Ch G, PCtx9 m (x 0) (x 1) (x 3) (x 2) G1 Gp ∧ ItG m mh G ∧ ItC m mh Ch ∧
    RollInv cfg.E cfg.key Gp G1 (xP m x) Ch G (x 4) (x 5) (x 6) (x 9) ∧
    BlkB (xP m x) (x 6) (x 7) (x 8) ∧ F Gp Ch G

/-- Inside a drop: `Gr`, `Chr` before it (`DropPre`), the split `x 10`, the minimum block `x 11`. -/
def XDrop (F : (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) →
    (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop) : Prop :=
  ∃ G1 Gp Chr Gr Ch G, PCtx9 m (x 0) (x 1) (x 3) (x 2) G1 Gp ∧ ItG m mh G ∧ ItC m mh Ch ∧
    DropPre cfg.E cfg.key Gp G1 (xP m x) Chr Gr (x 4) (x 5) (x 6) (x 9) (x 7) (x 8) ∧
    Split cfg.E cfg.key (xP m x) Gr (x 4) (x 5) (x 6) (x 9) (x 10) ∧
    MinTag cfg.E cfg.key (xP m x) Gr (xbs m x) ((xP m x).n - x 9) (x 11) ∧ F Gp Chr Gr Ch G

/-- The items after the drop's `blockSwap` and `swap`. -/
abbrev xG3 (Gr : Nat → Nat → Byte) : Nat → Nat → Byte := dropG Gr (xbs m x) (x 11) (x 9) (xP m x).K

/-- The B elements the drop merges: `[la + ll, bsp)`. -/
abbrev xY (G3 : Nat → Nat → Byte) : List (List Byte) :=
  rowsAt cfg.E G3 (xla m x + xll m x) (x 10 - (xla m x + xll m x))

/-- `lastA`'s contents. -/
abbrev xL (Gp : Nat → Nat → Byte) : List (List Byte) :=
  rowsAt cfg.E Gp ((xP m x).a + (xP m x).Ac (x 9)) (xll m x)

/-- The drop's merge done (`C10553.Merged`). -/
def Merged (Gp Gr G4 : Nat → Nat → Byte) : Prop :=
  MergeOf cfg.key (xL m x Gp) (xY m x (xG3 m x Gr)) (rowsAt cfg.E G4 (xla m x) (x 10 - xla m x)) ∧
    (∀ y, (y < xla m x ∨ x 10 ≤ y) ∧ ¬((xP m x).b2s ≤ y ∧ y < (xP m x).b2e) →
      row cfg.E G4 y = row cfg.E (xG3 m x Gr) y) ∧
    (xll m x ≤ 512 → ∀ y, (xP m x).b2s ≤ y → y < (xP m x).b2e →
      row cfg.E G4 y = row cfg.E (xG3 m x Gr) y) ∧
    (512 < xll m x →
      (rowsAt cfg.E G4 (xP m x).b2s (xll m x)).Perm (rowsAt cfg.E (xG3 m x Gr) (xla m x) (xll m x)) ∧
      ∀ y, (xP m x).b2s + xll m x ≤ y → y < (xP m x).b2e →
        row cfg.E G4 y = row cfg.E (xG3 m x Gr) y)

/-- The drop's copy done (`C10553.Copied`): block `ix` in the cache or swapped with `buffer2`. -/
def Copied (Gp Gr G5 Ch : Nat → Nat → Byte) : Prop :=
  ∃ G4, Merged m x Gp Gr G4 ∧
    ((xP m x).K ≤ 512 ∧ G5 = G4 ∧ rowsAt cfg.E Ch 0 (xP m x).K = rowsAt cfg.E G4 (xbs m x) (xP m x).K ∨
      512 < (xP m x).K ∧ G5 = bswapG G4 (xbs m x) (xP m x).b2s (xP m x).K)

/-- `mergeExternal`'s state: `ai` of `lastA` and `bi` of `Y` merged. -/
abbrev MX (Gp Gr Ch G : Nat → Nat → Byte) (ai bi : Nat) : Prop :=
  xll m x ≤ 512 ∧
    MergeAt cfg.E cfg.key (xP m x) (xG3 m x Gr) G (xla m x) (xll m x) (xL m x Gp) (xY m x (xG3 m x Gr)) ai bi ∧
    MergeX cfg.E (xP m x) (xG3 m x Gr) G Ch (xll m x) (xL m x Gp)

/-- `mergeInternal`'s state. -/
abbrev MI (Gp Gr G : Nat → Nat → Byte) (ai bi : Nat) : Prop :=
  512 < xll m x ∧
    MergeAt cfg.E cfg.key (xP m x) (xG3 m x Gr) G (xla m x) (xll m x) (xL m x Gp) (xY m x (xG3 m x Gr)) ai bi ∧
    MergeI cfg.E (xP m x) (xG3 m x Gr) G (xla m x) (xll m x) (xL m x Gp) ai bi

end

/-! ## Phases -/

inductive S3
  | sc | sr | oh | ih | ir | fin | cr | md | cc | b2 | bb | ih2 | im | ir2 | bs2
  deriving DecidableEq, Repr

def S3.pc : S3 → Nat
  | .sc => addr% B9057 + 0x5b5c
  | .sr => addr% B9057 + 0x5b84
  | .oh => addr% B9057 + 0x5a88
  | .ih => addr% B9057 + 0x5ad0
  | .ir => addr% B9057 + 0x5ae4
  | .fin => addr% B9057 + 0x5c2c
  | .cr => addr% B9057 + 0x5c70
  | .md => addr% B9057 + 0x5c7c
  | .cc => addr% B9057 + 0x5cc4
  | .b2 => addr% B9057 + 0x621c
  | .bb => addr% B9057 + 0x63f0
  | .ih2 => addr% B9057 + 0x65d4
  | .im => addr% B9057 + 0x662c
  | .ir2 => addr% B9057 + 0x6648
  | .bs2 => addr% B9057 + 0x6a0c

/-- The phase's registers. -/
def S3.regs (m : Machine) (x : Vars) : S3 → List (Nat × Word) :=
  let la := xla m x; let ll := xll m x; let bs := xbs m x; let K := xK m x
  fun
  | .sc | .sr => [(9, w (x 11)), (18, w (8 * bs)), (19, w (32 * bs)), (20, w (bs + x 12 * K)),
      (21, ip m (x 9)), (22, w (x 10)), (23, w K), (24, w (x 6)), (26, w bs), (27, ptr m)]
  | .oh => [(18, w (x 12)), (19, neg (x 10)), (20, ptr m), (24, w (la + ll + x 13)),
      (25, w (la + x 12 + x 13)), (27, w ll)]
  | .ih => [(9, ip m (la + x 12 + x 13 + x 14)), (10, neg (x 14)), (18, w (x 12)), (19, neg (x 10)),
      (20, ptr m), (21, cpk m (x 12)), (22, ip m (la + ll + x 13 + x 14)),
      (24, w (la + ll + x 13) - w (x 10)), (25, w (la + x 12 + x 13)), (26, w (la + ll + x 13)),
      (27, w ll)]
  | .ir => [(9, ip m (la + x 12 + x 13 + x 14)), (18, w (x 12)), (19, neg (x 10)),
      (20, ptr m), (21, cpk m (x 12)), (22, ip m (la + ll + x 13 + x 14)), (23, neg (x 14)),
      (24, w (la + ll + x 13) - w (x 10)), (25, w (la + x 12 + x 13)), (26, w (la + ll + x 13)),
      (27, w ll)]
  | .fin => [(18, w (x 12)), (20, ptr m), (25, w (la + x 12 + x 13)), (27, w ll)]
  | .cr | .cc => []
  | .bb => [(10, w (x 12)), (11, ip m (bs + K - (bs - x 10))), (12, ip m (x 10 + x 12) + w 11)]
  | .md => [(1, ip m bs)]
  | .b2 => [(1, ip m bs), (10, w (x 12)), (11, ip m (xb2s m x + x 12) + w 11), (12, w (K - x 12))]
  | .ih2 => [(16, ip m la + w 11), (17, ip m (la + ll)), (18, w (x 12 + x 13)), (19, w (x 13)),
      (30, w (x 12))]
  | .im => [(10, w (x 12 + x 13 + 1)), (19, w (x 13)), (22, ip m (la + ll + x 13)),
      (23, ip m (la + x 12 + x 13) + w 11)]
  | .ir2 => [(18, w (x 12 + x 13 + 1)), (19, w (x 13)), (22, ip m (la + ll + x 13)),
      (23, ip m (la + x 12 + x 13) + w 11)]
  | .bs2 => [(1, ip m bs), (10, w (ll - x 12 - x 14)), (11, ip m (xb2s m x + x 12 + x 14) + w 11),
      (12, ip m (la + x 12 + x 13 + x 14) + w 11)]

/-- The pair loop's and the body's slots (`IpS1Forms.ip9BS` without 384). -/
def pS (m : Machine) (x : Vars) : List (Nat × Word) :=
  ip3S m (x 0) (x 1) (x 3) ++ IpH9.slots m (x 0) (x 1) (x 2) .b0 ++ [(208, w (pe m (x 1) (x 0) (x 2)))]

/-- The rolling loop's slots inside a drop (before the split is stored). -/
def rS (m : Machine) (x : Vars) : List (Nat × Word) :=
  [(184, w (xe m x)), (8, w (xe m x - xK m x)), (264, w (x 7)), (272, w (x 8)), (24, ip m (x 7)),
    (352, w (x 6)), (296, w (x 9)), (328, w (xla m x)), (304, w (xla m x + xll m x)),
    (320, w (xbs m x)), (336, w (xbs m x + xK m x))]

/-- The drop's slots from `B9057+0x572c` on. -/
def dS (m : Machine) (x : Vars) : List (Nat × Word) :=
  rS m x ++ [(344, w (x 10)), (288, w (xbs m x)), (376, w (xbs m x - x 10)), (384, ip m (xbs m x))]

/-- `mergeInternal`'s slots. -/
def iS2 (m : Machine) (x : Vars) : List (Nat × Word) :=
  dS m x ++ [(40, ip m (xla m x + xll m x)), (48, ip m (xla m x) + w 11), (56, w (xll m x)),
    (168, w (32 * xla m x)), (176, w (8 * xla m x)),
    (360, w (x 10 - (xla m x + xll m x)))]

/-- The frame slots of a phase. The final `blockSwap` (`bs2`) keeps only the drop's: its runs read
no frame slot, and the entry from the drop's `blockSwap` loop with `Y` empty stores none of
`mergeInternal`'s (DECISIONS S33-21). -/
def S3.slots (m : Machine) (x : Vars) : S3 → List (Nat × Word)
  | .sc | .sr => pS m x ++ rS m x
  | .oh | .ih | .ir | .fin | .cr | .md | .cc | .b2 | .bb | .bs2 => pS m x ++ dS m x
  | .ih2 => pS m x ++ iS2 m x
  | .im | .ir2 => pS m x ++ iS2 m x ++ [(192, w (x 12)), (368, ip m (xb2s m x + x 12))]

/-- The phase's items and model facts. -/
def S3.P (m mh : Machine) (x : Vars) : S3 → Prop
  | .sc => XRoll m mh x fun _ _ G => x 9 < xn m x ∧
      DropCond cfg.E cfg.key (xP m x) G (x 4) (x 5) (x 6) (x 9) (x 7) (x 8) ∧
      Split cfg.E cfg.key (xP m x) G (x 4) (x 5) (x 6) (x 9) (x 10) ∧ 1 ≤ x 12 ∧
      x 12 < xn m x - x 9 ∧ MinTag cfg.E cfg.key (xP m x) G (xbs m x) (x 12) (x 11)
  | .sr => XRoll m mh x fun _ _ G => x 9 < xn m x ∧
      DropCond cfg.E cfg.key (xP m x) G (x 4) (x 5) (x 6) (x 9) (x 7) (x 8) ∧
      Split cfg.E cfg.key (xP m x) G (x 4) (x 5) (x 6) (x 9) (x 10) ∧ 1 ≤ x 12 ∧
      x 12 < xn m x - x 9 ∧ MinTag cfg.E cfg.key (xP m x) G (xbs m x) (x 12) (x 11) ∧
      mh.reg 10 = AeLessThan.res (lt3 G (xbs m x + x 12 * xK m x) (x 11))
  | .oh => XDrop m mh x fun Gp _ Gr Ch G => MX m x Gp Gr Ch G (x 12) (x 13) ∧ x 12 < xll m x ∧
      x 13 < (xY m x (xG3 m x Gr)).length
  | .ih => XDrop m mh x fun Gp _ Gr Ch G => MX m x Gp Gr Ch G (x 12) (x 13 + x 14) ∧ x 12 < xll m x ∧
      x 13 + x 14 < (xY m x (xG3 m x Gr)).length
  | .ir => XDrop m mh x fun Gp _ Gr Ch G => MX m x Gp Gr Ch G (x 12) (x 13 + x 14) ∧ x 12 < xll m x ∧
      x 13 + x 14 < (xY m x (xG3 m x Gr)).length ∧
      mh.reg 10 = AeLessThan.res (ltBy cfg.key (row cfg.E G (xla m x + xll m x + x 13 + x 14))
        (row cfg.E Ch (x 12)))
  | .fin => XDrop m mh x fun Gp _ Gr Ch G => MX m x Gp Gr Ch G (x 12) (x 13) ∧
      (x 12 = xll m x ∨ x 13 = (xY m x (xG3 m x Gr)).length)
  | .cr => XDrop m mh x fun Gp _ Gr _ G => xll m x ≤ 512 ∧ Merged m x Gp Gr G
  | .md => XDrop m mh x fun Gp _ Gr _ G => Merged m x Gp Gr G
  | .cc => XDrop m mh x fun Gp _ Gr Ch G => Copied m x Gp Gr G Ch ∧ xK m x ≤ 512
  | .b2 => XDrop m mh x fun Gp _ Gr _ G => ∃ G4, Merged m x Gp Gr G4 ∧
      G = bswapG G4 (xbs m x) (xb2s m x) (x 12) ∧ 512 < xK m x ∧ x 12 < xK m x
  | .bb => XDrop m mh x fun Gp _ Gr Ch G => ∃ G5, Copied m x Gp Gr G5 Ch ∧
      G = bswapG G5 (x 10) (xbs m x + xK m x - (xbs m x - x 10)) (x 12) ∧ x 12 < xbs m x - x 10
  | .ih2 => XDrop m mh x fun Gp _ Gr _ G => MI m x Gp Gr G (x 12) (x 13) ∧ x 12 < xll m x ∧
      x 13 < (xY m x (xG3 m x Gr)).length
  | .im => XDrop m mh x fun Gp _ Gr _ G => MI m x Gp Gr G (x 12) (x 13) ∧ x 12 < xll m x ∧
      x 13 < (xY m x (xG3 m x Gr)).length
  | .ir2 => XDrop m mh x fun Gp _ Gr _ G => MI m x Gp Gr G (x 12) (x 13) ∧ x 12 < xll m x ∧
      x 13 < (xY m x (xG3 m x Gr)).length ∧
      mh.reg 10 = AeLessThan.res (lt3 G (xla m x + xll m x + x 13) (xb2s m x + x 12))
  | .bs2 => XDrop m mh x fun Gp _ Gr _ G => 512 < xll m x ∧ ∃ Gm,
      MergeAt cfg.E cfg.key (xP m x) (xG3 m x Gr) Gm (xla m x) (xll m x) (xL m x Gp)
        (xY m x (xG3 m x Gr)) (x 12) (x 13) ∧
      MergeI cfg.E (xP m x) (xG3 m x Gr) Gm (xla m x) (xll m x) (xL m x Gp) (x 12) (x 13) ∧
      x 13 = (xY m x (xG3 m x Gr)).length ∧ x 14 < xll m x - x 12 ∧
      G = bswapG Gm (xla m x + x 12 + x 13) (xb2s m x + x 12) (x 14)

/-! ## Start states -/

/-- A `blockSwap` loop: region 0 the element at `rX − oX`, region 1 the element at
`rB + 24·rI` (`rB` the block's base, `rI` the loop's index), region 2 the frame. -/
def SBw (rX oX rB rI : Nat) : SState :=
  entryState (fun i => if i = rX then some (.ptr 0 (oX : Int))
    else if i = rB then some (.bin .sub (.ptr 1 0) (ix24 rI))
    else if i = 2 then some (.ptr 2 0) else if i = 8 then some (.ptr 2 cfg.fs) else none)
    [elemW, elemW, frameR cfg] []

def envBw (rX oX rB rI : Nat) (m mh : Machine) : Env :=
  entryEnv mh [(mh.reg (Fin.ofNat 32 rX) - w oX, 24),
    (mh.reg (Fin.ofNat 32 rB) + w (24 * (mh.reg (Fin.ofNat 32 rI)).toNat), 24), (frame cfg m, cfg.fs)]

/-- `mergeInternal`'s comparator return: region 0 `items[B]` (`s6`), region 1 `items[insert]`
(`s7 − 11`), region 2 the frame, region 3 `buffer2[ai]` (frame slot 368). -/
def SIr : SState :=
  entryState (fun i => if i = 22 then some (.ptr 0 0) else if i = 23 then some (.ptr 1 11)
    else if i = 2 then some (.ptr 2 0) else if i = 8 then some (.ptr 2 cfg.fs) else none)
    [elemW, elemW, frameR cfg, elemW] [⟨2, 368, 8, .ptr 3 0⟩]

def envIr (m mh : Machine) : Env :=
  entryEnv mh [(mh.reg 22, 24), (mh.reg 23 - w 11, 24), (frame cfg m, cfg.fs),
    (w (MergeInPlace.u64 mh (frame cfg m) 368), 24)]

def S3.S : S3 → SState
  | .ir => SEl 22 21 9
  | .b2 => SBw 11 11 1 10
  | .bb => SBw 12 11 11 10
  | .ir2 => SIr
  | .bs2 => SSw 12 11 11 11
  | _ => SF cfg

def S3.env (m mh : Machine) : S3 → Env
  | .ir => envEl 22 21 9 m mh
  | .b2 => envBw 11 11 1 10 m mh
  | .bb => envBw 12 11 11 10 m mh
  | .ir2 => envIr m mh
  | .bs2 => envSw 12 11 11 11 m mh
  | _ => envF cfg m mh

/-! ## The form -/

/-- `blockB.end ≤ B.end`: `BlkB`'s second case (`blockB` empty) leaves `x 8` free, and the
rolling head `B9057+0x5570` (`S2Roll`) needs it (DECISIONS S33-21). -/
abbrev xB8 (m : Machine) (x : Vars) : Prop := x 8 ≤ xe m x

def s3F (ph : S3) : Form Machine where
  pc := ph.pc
  nv := 16
  regs := fun m x => ph.regs m x
  facts := [preF, commonF,
    ⟨.lin, "level", fun m x _ => LvOk m (x 0) (x 1), none⟩,
    ⟨.lin, "inplace", fun m x _ => IpOk9 m (x 0) (x 1) (x 3) (x 2), none⟩,
    ⟨.mem, "slots", fun m x mh => SlotsAre mh (frame cfg m) (ph.slots m x), none⟩,
    ⟨.atom, "items", fun m x mh => ph.P m mh x, none⟩,
    ⟨.lin, "blockB", fun m x _ => xB8 m x, none⟩]

/-- What `s3F` says, as a proposition over the 16 variables. -/
def S3A (ph : S3) (m mh : Machine) : Prop :=
  ∃ x : Vars, Pre cfg m ∧ mh.pc.toNat = ph.pc ∧ Common cfg m mh ∧ LvOk m (x 0) (x 1) ∧
    IpOk9 m (x 0) (x 1) (x 3) (x 2) ∧ SlotsAre mh (frame cfg m) (ph.slots m x) ∧
    ph.P m mh x ∧ RegsAre mh (ph.regs m x)

theorem exs_elim {n : Nat} {P : Vars → Prop} : ∀ {Q : Prop}, (∀ x, P x → Q) → Exs n P → Q := by
  induction n generalizing P with
  | zero => intro Q h hx; exact h _ hx
  | succ n ih => intro Q h ⟨a, hx⟩; exact ih (fun x hx' => h _ hx') hx

/-- `Exs n P` from a witness whose variables from `n` on are `0`. -/
theorem exs_intro : ∀ {n : Nat} {P : Vars → Prop} (x : Vars), (∀ j, n ≤ j → x j = 0) → P x → Exs n P
  | 0, P, x, h0, hx => by
    have : x = fun _ => 0 := funext fun j => h0 j (Nat.zero_le j)
    subst this; exact hx
  | n + 1, P, x, h0, hx => by
    refine ⟨x 0, exs_intro (fun j => x (j + 1)) (fun j hj => h0 (j + 1) (by omega)) ?_⟩
    have : Vars.cons (x 0) (fun j => x (j + 1)) = x := funext fun j => by cases j <;> rfl
    rw [this]; exact hx

/-- `S3A` with `xB8`. -/
def S3A8 (ph : S3) (m mh : Machine) : Prop :=
  ∃ x : Vars, Pre cfg m ∧ mh.pc.toNat = ph.pc ∧ Common cfg m mh ∧ LvOk m (x 0) (x 1) ∧
    IpOk9 m (x 0) (x 1) (x 3) (x 2) ∧ SlotsAre mh (frame cfg m) (ph.slots m x) ∧
    ph.P m mh x ∧ RegsAre mh (ph.regs m x) ∧ xB8 m x

theorem s3F_A8 {ph : S3} {m mh : Machine} (h : (s3F ph).A m mh) : S3A8 ph m mh := by
  obtain ⟨hpc, hx⟩ := h
  refine exs_elim (fun x hb => ?_) hx
  simp only [Form.body, s3F, Facts, Slots] at hb
  obtain ⟨hr, -, hp, hc, hl, hi, hs, ht, h8, -⟩ := hb
  exact ⟨x, hp, hpc, hc, hl, hi, hs, ht, regsAre_iff.mpr hr, h8⟩

theorem s3F_A {ph : S3} {m mh : Machine} (h : (s3F ph).A m mh) : S3A ph m mh := by
  obtain ⟨x, hp, hpc, hc, hl, hi, hs, ht, hr, -⟩ := s3F_A8 h
  exact ⟨x, hp, hpc, hc, hl, hi, hs, ht, hr⟩

/-- The converse of `s3F_A8` at a witness vanishing from `16` on. -/
theorem s3F_of {ph : S3} {m mh : Machine} (x : Vars) (hx : ∀ j, 16 ≤ j → x j = 0)
    (hp : Pre cfg m) (hpc : mh.pc.toNat = ph.pc) (hc : Common cfg m mh) (hl : LvOk m (x 0) (x 1))
    (hi : IpOk9 m (x 0) (x 1) (x 3) (x 2)) (hs : SlotsAre mh (frame cfg m) (ph.slots m x))
    (hP : ph.P m mh x) (hR : RegsAre mh (ph.regs m x)) (h8 : xB8 m x) : (s3F ph).A m mh := by
  refine ⟨hpc, exs_intro x hx ?_⟩
  simp only [Form.body, s3F, Facts, Slots]
  exact ⟨regsAre_iff.mp hR, trivial, hp, hc, hl, hi, hs, hP, h8, trivial⟩

/-! ## Budgets -/

/-- Register `r`, frame slot `o`, `−r` as numbers. -/
def rN (r : Nat) (mh : Machine) : Nat := (mh.reg (Fin.ofNat 32 r)).toNat
def sN (o : Nat) (m mh : Machine) : Nat := MergeInPlace.u64 mh (frame cfg m) o
def tN (r : Nat) (mh : Machine) : Nat := (0 - mh.reg (Fin.ofNat 32 r)).toNat

/-- The pair's floor: `bPq 64` (the pair loop's `done`) at `B.end = eN`. -/
def bF9 (eN : Nat) (m mh : Machine) : Nat := bI0 m mh + 2 ^ 27 * (len m - eN) + 2 ^ 21 + 64

/-- The rolling potential (`C10553.psi`). -/
def psi9 (e la bs : Nat) (u : Bool) (lbl : Nat) : Nat :=
  2 ^ 14 * (e - la) + 2 ^ 14 * (e - bs) + (if u then 2 ^ 14 * (e - bs) else 0) + 2 ^ 9 * lbl + 2 ^ 22

/-- The potential after the drop: `lastA = [bsp, bsp + K)`, `blockA.start = bs + K`,
`lastB = B_remaining`; from the slots (`B9057+0x572c` on). -/
def pD (m mh : Machine) : Nat :=
  psi9 (sN 208 m mh) (sN 344 m mh) (sN 336 m mh) (sN 264 m mh != sN 272 m mh) (sN 376 m mh) + 2 ^ 13 + 1100

/-- The same during the scan: `bsp = s6`, `bs = s10`. -/
def pS9 (m mh : Machine) : Nat :=
  psi9 (sN 208 m mh) (rN 22 mh) (sN 336 m mh) (sN 264 m mh != sN 272 m mh) (rN 26 mh - rN 22 mh) +
    2 ^ 13 + 1100

/-- After the merge: the copy and the final `blockSwap` (`2^12·K`). -/
def bM (wk K : Nat) (m mh : Machine) : Nat :=
  bF9 (sN 208 m mh) m mh + pD m mh + 2 ^ 12 * sN 312 m mh + 2 ^ 11 * wk + K

def S3.bud (m mh : Machine) : S3 → Nat
  | .sc => bF9 (sN 208 m mh) m mh + pS9 m mh + 2 ^ 11 * (rN 22 mh - sN 328 m mh) + 3 * 2 ^ 11 * rN 23 mh +
      2 ^ 13 + 2 ^ 9 * ((rN 24 mh - rN 20 mh) / rN 23 mh) + 512
  | .sr => bF9 (sN 208 m mh) m mh + pS9 m mh + 2 ^ 11 * (rN 22 mh - sN 328 m mh) + 3 * 2 ^ 11 * rN 23 mh +
      2 ^ 13 + 2 ^ 9 * ((rN 24 mh - rN 20 mh) / rN 23 mh) + 64
  | .oh => bM (sN 344 m mh - rN 25 mh) 1024 m mh
  | .ih => bM (sN 344 m mh - (rN 25 mh + tN 10 mh)) 900 m mh
  | .ir => bM (sN 344 m mh - (rN 25 mh + tN 23 mh)) 400 m mh
  | .fin => bM 0 300 m mh
  | .cr => bM 0 200 m mh
  | .md => bM 0 100 m mh
  | .cc => bF9 (sN 208 m mh) m mh + pD m mh + 2 ^ 11 * sN 376 m mh + 1100
  | .b2 => bF9 (sN 208 m mh) m mh + pD m mh + 2 ^ 11 * sN 376 m mh + 2 ^ 11 * (sN 312 m mh - rN 10 mh) + 64
  | .bb => bF9 (sN 208 m mh) m mh + pD m mh + 2 ^ 11 * (sN 376 m mh - rN 10 mh) + 1024
  | .ih2 => bM (sN 344 m mh - (sN 328 m mh + rN 18 mh)) 1940 m mh
  | .im => bM (sN 344 m mh + 1 - (sN 328 m mh + rN 10 mh)) 1900 m mh
  | .ir2 => bM (sN 344 m mh + 1 - (sN 328 m mh + rN 18 mh)) 1400 m mh
  | .bs2 => bM (rN 10 mh) 1024 m mh

/-! ## The cuts -/

def c3 (ph : S3) : Cut Machine := ⟨ph.pc, ph.S, (s3F ph).A, fun m mh => ph.env m mh, fun m mh => ph.bud m mh⟩

def c712e0 : Cut Machine := c3 .oh
def c71328 : Cut Machine := c3 .ih
def c7133c : Cut Machine := c3 .ir
def c713b4 : Cut Machine := c3 .sc
def c713dc : Cut Machine := c3 .sr
def c71484 : Cut Machine := c3 .fin
def c714c8 : Cut Machine := c3 .cr
def c714d4 : Cut Machine := c3 .md
def c7151c : Cut Machine := c3 .cc
def c71a74 : Cut Machine := c3 .b2
def c71c48 : Cut Machine := c3 .bb
def c71e2c : Cut Machine := c3 .ih2
def c71e84 : Cut Machine := c3 .im
def c71ea0 : Cut Machine := c3 .ir2
def c72264 : Cut Machine := c3 .bs2

/-- A cut in `SF`. -/
theorem s3_cut {ph : S3} (hS : ph.S = SF cfg) (hE : ∀ m mh, ph.env m mh = envF cfg m mh) {m mh : Machine}
    (hA : (s3F ph).A m mh) :
    Env.WF (ph.env m mh) ph.S ∧ Match (ph.env m mh) ph.S mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = ph.pc := by
  obtain ⟨_, hp, hpc, hc, -⟩ := s3F_A hA
  rw [hS, hE]
  exact ⟨(cutF_facts hp hc).1, (cutF_facts hp hc).2, hc.1, hpc⟩

end ZesuExec.Fn.SortBlock.C9057.S3
