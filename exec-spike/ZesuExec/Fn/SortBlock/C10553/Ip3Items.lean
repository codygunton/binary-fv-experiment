import ZesuExec.Fn.SortBlock.C10553.Ip3Forms
import ZesuExec.Fn.SortBlock.IpRoll

/-!
# `sort.block.block__anon_10553`: the pair loop's items (programme plan S28, phase P3)

The items facts of the pair loop's forms, over the logical variables `x` (`x 0 = g`, `x 1 = D`,
`x 2 = j`, `x 3 = s`; the rolling state `x 4 = lr`, `x 5 = lbl`, `x 6 = bAe`, `x 7 = bBs`,
`x 8 = bBe`, `x 9 = ix`; the phase's own from `x 10`). `rp` is pair `j` as an `RPar`
(`A = [ia, pb)`, `B = [pb, pe)`, `block_size`, `buffer2`); `PCtx` the pair's start (`MInv g G1`,
`IpPair j G1 Gp`, `PairOk`). Every phase's items are stated over `Gp` (and, inside a drop, the
items `Gr` before it); the current items `G` are what `mh` holds (`SliceIs`), the cache `Ch` the
frame's 512 elements at `cbase`.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy Inv MergeOf Sorted)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

/-- Pair `j` of the in-place level. -/
abbrev rp (m : Machine) (D g s j : Nat) : RPar :=
  ⟨ia m D g s j, pb m D g j, pe m D g j, iK m D g s, b2s m D g s, b2e m D g s⟩

/-- The pair's start: the level's start items `G1`, the pair loop's invariant on `Gp`, the pair's
facts. -/
def PCtx (m : Machine) (g D s j : Nat) (G1 Gp : Nat → Nat → Byte) : Prop :=
  MInv cfg (G0 cfg m) (sS m D) (sR m D) D g G1 ∧
  IpPair cfg (G0 cfg m) (sS m D) (sR m D) D g (iF m D g s) (iB m D g s) j G1 Gp ∧
  PairOk cfg.E cfg.key Gp G1 (rp m D g s j)

section
variable (m mh : Machine) (x : Vars)

/-- The pair of the variables. -/
abbrev xP : RPar := rp m (x 1) (x 0) (x 3) (x 2)
/-- `lastA.start`, `lastA`'s length, `blockA.start` of the rolling state. -/
abbrev xla : Nat := (xP m x).la (x 4) (x 6) (x 9)
abbrev xll : Nat := (xP m x).ll (x 9)
abbrev xbs : Nat := (xP m x).bs (x 4) (x 6) (x 9)
/-- `lastB.start`/`lastB.end` as the registers hold them (`0` before the first roll or drop). -/
abbrev xlb0 : Nat := if x 9 = 0 ∧ x 4 = 0 then 0 else xbs m x - x 5
abbrev xlb1 : Nat := if x 9 = 0 ∧ x 4 = 0 then 0 else xbs m x

/-- The current items `G` and the cache `Ch`. -/
abbrev ItG (G : Nat → Nat → Byte) : Prop := SliceIs cfg.E (len m) (ptr m) mh G
abbrev ItC (Ch : Nat → Nat → Byte) : Prop := CacheIs m mh Ch

/-- `lt` on rows of `G`. -/
abbrev lt3 (G : Nat → Nat → Byte) (p q : Nat) : Bool := ltBy cfg.key (row cfg.E G p) (row cfg.E G q)

/-- The frame's temporary element (`s0 − 0x278`, frame `+54168`) holds row `p` of `G`. -/
abbrev TmpIs (G : Nat → Nat → Byte) (p : Nat) : Prop :=
  SliceIs cfg.E 1 (frame cfg m + w 54168) mh (fun _ o => G p o)

/-- At the pair's start (items `Gp`). -/
def XPre : Prop := ∃ G1 Gp, PCtx m (x 0) (x 1) (x 3) (x 2) G1 Gp ∧ ItG m mh Gp

/-- The pair's start and one more fact `F` about `Gp`. -/
def XPreF (F : (Nat → Nat → Byte) → Prop) : Prop :=
  ∃ G1 Gp, PCtx m (x 0) (x 1) (x 3) (x 2) G1 Gp ∧ ItG m mh Gp ∧ F Gp

/-- The merge is needed: `lt(B.last, A.first)` false, `lt(B.first, A.last)` true. -/
abbrev Need (Gp : Nat → Nat → Byte) : Prop :=
  lt3 Gp ((xP m x).e - 1) (xP m x).a = false ∧ lt3 Gp (xP m x).mA ((xP m x).mA - 1) = true

/-- The tagging loop: `k = x 10` tags swapped, the current items `G` (`F` relates them). -/
def XTag (F : (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop) : Prop :=
  ∃ G1 Gp G, PCtx m (x 0) (x 1) (x 3) (x 2) G1 Gp ∧ ItG m mh G ∧ Need m x Gp ∧ F Gp G

/-- The rolling state over `Gp`, `G1`, the cache and the current items, with one more fact. -/
def XRoll (F : (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop) : Prop :=
  ∃ G1 Gp Ch G, PCtx m (x 0) (x 1) (x 3) (x 2) G1 Gp ∧ ItG m mh G ∧ ItC m mh Ch ∧
    RollInv cfg.E cfg.key Gp G1 (xP m x) Ch G (x 4) (x 5) (x 6) (x 9) ∧
    BlkB (xP m x) (x 6) (x 7) (x 8) ∧ F Gp Ch G

/-- Inside a drop: `Gr`, `Chr` the items and cache before it (`DropPre`), `bsp = x 10` the split,
`mn = x 11` the minimum block's slot (`MinTag` over all remaining blocks), the current items `G`
and cache `Ch` (`F` relates them, with `Chr`). -/
def XDrop (F : (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) →
    (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop) : Prop :=
  ∃ G1 Gp Chr Gr Ch G, PCtx m (x 0) (x 1) (x 3) (x 2) G1 Gp ∧ ItG m mh G ∧ ItC m mh Ch ∧
    DropPre cfg.E cfg.key Gp G1 (xP m x) Chr Gr (x 4) (x 5) (x 6) (x 9) (x 7) (x 8) ∧
    Split cfg.E cfg.key (xP m x) Gr (x 4) (x 5) (x 6) (x 9) (x 10) ∧
    MinTag cfg.E cfg.key (xP m x) Gr (xbs m x) ((xP m x).n - x 9) (x 11) ∧ F Gp Chr Gr Ch G

/-- The items after the drop's `blockSwap` and `swap` (`dropG`). -/
abbrev xG3 (Gr : Nat → Nat → Byte) : Nat → Nat → Byte :=
  dropG Gr (xbs m x) (x 11) (x 9) (xP m x).K

/-- The B elements the drop merges: `[la + ll, bsp)`. -/
abbrev xY (G3 : Nat → Nat → Byte) : List (List Byte) :=
  rowsAt cfg.E G3 (xla m x + xll m x) (x 10 - (xla m x + xll m x))

/-- `lastA`'s contents. -/
abbrev xL (Gp : Nat → Nat → Byte) : List (List Byte) :=
  rowsAt cfg.E Gp ((xP m x).a + (xP m x).Ac (x 9)) (xll m x)

/-- The drop's merge done: `[la, bsp)` a merge of `lastA` and the B elements, the rest of `G3`
kept (`buffer2` permuted by `mergeInternal` as in `MergeI` at its end). -/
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

/-- The final merge (`blockA` empty): the rolling state with `ix = n`, the current items `G`
(`F` relates them). -/
def XFin (F : (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) →
    (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop) : Prop :=
  ∃ G1 Gp Chr Gr Ch G, PCtx m (x 0) (x 1) (x 3) (x 2) G1 Gp ∧ ItG m mh G ∧ ItC m mh Ch ∧
    RollInv cfg.E cfg.key Gp G1 (xP m x) Chr Gr (x 4) (x 5) (x 6) (x 9) ∧ x 9 = (xP m x).n ∧
    F Gp Chr Gr Ch G

/-- The final merge's B elements: `[la + ll, e)`. -/
abbrev xYf (Gr : Nat → Nat → Byte) : List (List Byte) :=
  rowsAt cfg.E Gr (xla m x + xll m x) ((xP m x).e - (xla m x + xll m x))

/-- A roll or the uneven rotation in progress: `Gr`, `Chr` before it (the rolling state, a
remaining A block, `blockB` nonempty, `lastB` empty or below `v`), the current items `G`. -/
def XStep (F : (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop) : Prop :=
  ∃ G1 Gp Chr Gr Ch G, PCtx m (x 0) (x 1) (x 3) (x 2) G1 Gp ∧ ItG m mh G ∧ ItC m mh Ch ∧
    RollInv cfg.E cfg.key Gp G1 (xP m x) Chr Gr (x 4) (x 5) (x 6) (x 9) ∧
    BlkB (xP m x) (x 6) (x 7) (x 8) ∧ x 9 < (xP m x).n ∧ x 7 < x 8 ∧
    (x 5 = 0 ∨ lt3 Gr (xbs m x - 1) (x 9) = true) ∧ Ch = Chr ∧ F Gp Gr G

/-- The drop's copy step done: the merged items `G4` (`Merged`), then block `ix` copied into the
cache (`K ≤ 512`) or block-swapped with `buffer2`: `G5`. -/
def Copied (Gp Gr G5 Ch : Nat → Nat → Byte) : Prop :=
  ∃ G4, Merged m x Gp Gr G4 ∧
    ((xP m x).K ≤ 512 ∧ G5 = G4 ∧ rowsAt cfg.E Ch 0 (xP m x).K = rowsAt cfg.E G4 (xbs m x) (xP m x).K ∨
      512 < (xP m x).K ∧ G5 = bswapG G4 (xbs m x) (xP m x).b2s (xP m x).K)

end

end ZesuExec.Fn.SortBlock.C10553
