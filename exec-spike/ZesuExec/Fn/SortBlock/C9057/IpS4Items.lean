import ZesuExec.Fn.SortBlock.C9057.IpP3Forms
import ZesuExec.Fn.SortBlock.IpRoll

/-!
# `sort.block.block__anon_9057`: the pair's items in the rolling loop's tail (S33 segment 4)

As `C10553/Ip3Items.lean`, over the logical variables `x` (`x 0 = g`, `x 1 = D`, `x 2 = j`,
`x 3 = s`; the rolling state `x 4 = lr`, `x 5 = lbl`, `x 6 = bAe`, `x 7 = bBs`, `x 8 = bBe`,
`x 9 = ix`; a phase's own from `x 10`): `s4P` is pair `j` as an `RPar` (`A = [ia, pb)`,
`B = [pb, pe)`, `block_size`, `buffer2`), `S4Ctx` the pair's start (`MInv g G1`, `IpPair j G1 Gp`,
`PairOk`). The current items `G` are what `mh` holds (`SliceIs`), the cache `Ch` the frame's 512
elements at `cbase` (`CacheIs`).
-/

namespace ZesuExec.Fn.SortBlock.C9057.S4
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy Inv MergeOf Sorted)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe pn0 pnn pfl)

/-- Pair `j` of the in-place level. -/
abbrev s4P (m : Machine) (g D s j : Nat) : RPar :=
  ⟨ia m D g s j, pb m D g j, pe m D g j, ipBlk (lS m D g) s, b2s m g D s, b2e m g D s⟩

/-- The pair's start: the level's start items `G1`, the pair loop's invariant on `Gp`, the pair's
facts. -/
def S4Ctx (m : Machine) (g D s j : Nat) (G1 Gp : Nat → Nat → Byte) : Prop :=
  MInv cfg (G0 cfg m) (len m / D) (len m % D) D g G1 ∧
  IpPair cfg (G0 cfg m) (len m / D) (len m % D) D g (iF m D g s) (iB m D g s) j G1 Gp ∧
  PairOk cfg.E cfg.key Gp G1 (s4P m g D s j)

section
variable (m mh : Machine) (x : Vars)

/-- The pair of the variables. -/
abbrev yP : RPar := s4P m (x 0) (x 1) (x 3) (x 2)
abbrev ye : Nat := (yP m x).e
abbrev yK : Nat := (yP m x).K
abbrev yn : Nat := (yP m x).n
abbrev yb2s : Nat := (yP m x).b2s
/-- `lastA.start`, `lastA`'s length, `blockA.start` of the rolling state. -/
abbrev yla : Nat := (yP m x).la (x 4) (x 6) (x 9)
abbrev yll : Nat := (yP m x).ll (x 9)
abbrev ybs : Nat := (yP m x).bs (x 4) (x 6) (x 9)

/-- The current items `G` and the cache `Ch`. -/
abbrev YG (G : Nat → Nat → Byte) : Prop := SliceIs cfg.E (len m) (ptr m) mh G
abbrev YC (Ch : Nat → Nat → Byte) : Prop := SliceIs cfg.E 512 (cbase m) mh Ch

/-- `lt` on rows of `G`. -/
abbrev lt4 (G : Nat → Nat → Byte) (p q : Nat) : Bool := ltBy cfg.key (row cfg.E G p) (row cfg.E G q)

/-- The rolling state over `Gp`, `G1`, the cache and the current items, with one more fact. -/
def YRoll (F : (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop) : Prop :=
  ∃ G1 Gp Ch G, S4Ctx m (x 0) (x 1) (x 3) (x 2) G1 Gp ∧ YG m mh G ∧ YC m mh Ch ∧
    RollInv cfg.E cfg.key Gp G1 (yP m x) Ch G (x 4) (x 5) (x 6) (x 9) ∧
    BlkB (yP m x) (x 6) (x 7) (x 8) ∧ F Gp Ch G

/-- A roll or the uneven rotation in progress: `Gr`, `Chr` before it (the rolling state, a
remaining A block, `blockB` nonempty, `lastB` empty or below `v`), the current items `G`. -/
def YStep (F : (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop) : Prop :=
  ∃ G1 Gp Chr Gr Ch G, S4Ctx m (x 0) (x 1) (x 3) (x 2) G1 Gp ∧ YG m mh G ∧ YC m mh Ch ∧
    RollInv cfg.E cfg.key Gp G1 (yP m x) Chr Gr (x 4) (x 5) (x 6) (x 9) ∧
    BlkB (yP m x) (x 6) (x 7) (x 8) ∧ x 9 < (yP m x).n ∧ x 7 < x 8 ∧
    (x 5 = 0 ∨ lt4 Gr (ybs m x - 1) (x 9) = true) ∧ Ch = Chr ∧ F Gp Gr G

/-- The final merge (`blockA` empty): the rolling state with `ix = n`, the current items `G`
(`F` relates them). -/
def YFin (F : (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) →
    (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop) : Prop :=
  ∃ G1 Gp Chr Gr Ch G, S4Ctx m (x 0) (x 1) (x 3) (x 2) G1 Gp ∧ YG m mh G ∧ YC m mh Ch ∧
    RollInv cfg.E cfg.key Gp G1 (yP m x) Chr Gr (x 4) (x 5) (x 6) (x 9) ∧ x 9 = (yP m x).n ∧
    F Gp Chr Gr Ch G

/-- `lastA`'s contents. -/
abbrev yL (Gp : Nat → Nat → Byte) : List (List Byte) :=
  rowsAt cfg.E Gp ((yP m x).a + (yP m x).Ac (x 9)) (yll m x)

/-- The final merge's B elements: `[la + ll, e)`. -/
abbrev yYf (Gr : Nat → Nat → Byte) : List (List Byte) :=
  rowsAt cfg.E Gr (yla m x + yll m x) ((yP m x).e - (yla m x + yll m x))

end

end ZesuExec.Fn.SortBlock.C9057.S4
