import ZesuExec.Fn.SortBlock.C10553.Ip3Forms
import ZesuExec.Fn.SortBlock.C10553.Ip1Runs
import ZesuExec.Fn.SortBlock.Ip1Model

/-!
# `sort.block.block__anon_10553`: the in-place level's buffer search and pull-out (S28, P1/P2)

The in-place level of group size `g` (`L = decimal_step = lS m D g ≥ 512`, `block.zig` 329–535),
with distinct keys (`InPlace.lean`), from the level head's leaf 0 (`B10553+0x2c5c`) to the pair
loop's head (`B10553+0x3f2c`, `Ip3Forms.lean`):

1. `math.sqrt(L)` (two loops, `sq0`, `sq1`): `s` with `IsSqrt L s`, `bs = L / s + 1`,
   `F = find` (`ipFind`), `memset(pull, 0, 80)` (`ms`);
2. the buffer search in range 0 = `[0, L)` (`it` … `fe`): `count` runs `1 … F`, each step one
   `findLastForward` from `last = count - 1` (the frame copy of `items[last]` at `+53752`), whose
   first comparison `lt(value, items[count + skip - 1])` is true and whose `binaryLast` over
   `[count, count + skip)` compares true throughout (`sz` halving); then
   `pull[0] = {F - 1, 0, F, 0, lv (2g) 1}`, `buffer1 = [0, bs)`, `buffer2 = [b2s, b2e)` (`sd`);
3. the pull-out of `pull[0]` (`ph`, `pe` … `pd`, `pp`): `count = 1 … F - 1`, each step one
   `findFirstBackward` (frame copy of `items[F - count - 1]` at `+53960`; result `F - count - 1`)
   and a rotation by zero of `[F - count, F)`: the inlined `mem.rotate`'s first reversal is empty,
   the second and third reverse the range (`revG1`; byte loops `r2b`, `r3b`), together the
   identity (`revG_rev`); `pull[1]` is all zero (`ph` with `p = 1`, then `pn`).

Unreachable cuts (assertion `False`): the search's `binaryLast` over `[index, end)`, every B-side
search and buffer bookkeeping arm, the pull-out's `binaryFirst` over `[start, index)` and first
reversal, and the whole right pull (`B10553+0x3aac` … `B10553+0x3d48`).

A form `i1F pc ph` has six variables: `x 0 = g`, `x 1 = D`, `x 2 = s`, `x 3 = a` (`j`/`k` of the
square root loops, `count`, or `p`), `x 4 = b` (the root `R`, `sz`, or the swap `i`), `x 5 = kb`
(the byte of the swap).

Budgets: on top of P3's head (`bI0 + 2^29·len + 2^21`), the square root `2^53 + 2^51…`, the search
`2^53 + 2^16` per count left, the pull loop `2^47 + 2^31` per count left, the pull heads
`2^44 … 2^51`.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

/-! ## Sizes -/

section
variable (m : Machine) (D g s : Nat)

/-- `findLastForward`'s `skip` at `count = c`: `(L - c) / (F - c)` (`≥ 1`). -/
abbrev skp (c : Nat) : Nat := (lS m D g - c) / (iF m D g s - c)

end

/-- A frame address. -/
abbrev fp (m : Machine) (off : Nat) : Word := frame cfg m + w off

/-- `s ≤ 512` as a flag word. -/
abbrev fl512 (s : Nat) : Word := if s ≤ 512 then 1 else 0

/-! ## Phases -/

inductive I1
  | sq0 | sq1 | ms | it | fc | fm | fl | fr | bl | br | fd | fe | sd | sd2
  | ph | pn | pe | pv | pl | pr | pb | pq | r2h | r2o | r2b | r3s | r3o | r3b | pd | pp
  deriving DecidableEq, Repr

section
variable (m : Machine) (g D s a b kb : Nat)

/-- The registers of a phase (beyond `pwBase`: `items.ptr`, `-104`, `104`). -/
def I1.regs : I1 → List (Nat × Word)
  | .sq0 => [(11, w (4 ^ a)), (15, w (lS m D g)), (25, pm m)]
  | .sq1 => [(10, w (4 ^ a)), (11, w (lS m D g - b * b)), (13, w (b * 2 ^ (a + 1))), (25, pm m)]
  | .ms => [(19, w (2 * iB m D g s)), (20, fl512 s), (21, fl512 s), (22, w 0), (23, w (iB m D g s)),
      (25, pm m)]
  | .it => [(5, w 0), (10, w 0), (14, w (2 * iB m D g s)), (15, w D), (19, w (iF m D g s)), (23, w 0),
      (25, pm m)]
  | .fc | .fm => [(19, w (iF m D g s)), (20, w (lS m D g)), (23, w (a - 1)), (24, w a)]
  | .fl => [(19, w (iF m D g s)), (20, w (lS m D g)), (21, w (skp m D g s a)),
      (22, w (lS m D g - skp m D g s a)), (23, w (a - 1)), (24, w a), (26, w a)]
  | .fr => [(19, w (iF m D g s)), (20, w (lS m D g)), (21, w (skp m D g s a)),
      (22, w (lS m D g - skp m D g s a)), (23, w (a - 1)), (24, w a), (25, w (a + skp m D g s a)),
      (26, w a)]
  | .bl => [(19, w (iF m D g s)), (20, w (lS m D g)), (21, w b), (23, w (a - 1)), (24, w a), (25, w a)]
  | .br => [(19, w (iF m D g s)), (20, w (lS m D g)), (21, w b), (22, w (b / 2)), (23, w (a - 1)),
      (24, w a), (25, w a)]
  | .fd => [(19, w (iF m D g s)), (20, w (lS m D g)), (23, w (iF m D g s - 1)), (24, w (iF m D g s))]
  | .fe => [(5, w 0), (11, w 1), (14, w (2 * iB m D g s)), (16, w (lR m D g)), (19, w (iF m D g s)),
      (20, w (lS m D g)), (23, w (iF m D g s - 1)), (24, w (iF m D g s)), (25, pm m)]
  | .sd => [(11, w (b2s m D g s)), (23, w (b2e m D g s)), (25, pm m)]
  | .sd2 => [(11, w (b2s m D g s)), (15, w D), (23, w (b2e m D g s)), (25, pm m)]
  | .ph => [(11, w (1 - a)), (12, fp m (53672 + 40 * a)), (15, w D), (23, w (b2e m D g s)), (25, pm m)]
  | .pn => [(11, w (1 - a)), (15, w D), (23, w (b2e m D g s)), (25, pm m)]
  | .pe | .pv => [(19, w a), (20, w (iF m D g s - a)), (23, w 0), (24, w (iF m D g s - 1)), (25, pm m),
      (26, neg a)]
  | .pl => [(19, w a), (20, w 1), (21, w 1), (22, w (iF m D g s - a)), (23, w 0),
      (24, w (iF m D g s - 1)), (25, pm m), (26, neg a)]
  | .pr => [(19, w a), (20, w 1), (21, w 1), (22, w (iF m D g s - a - 1)), (23, w 0),
      (24, w (iF m D g s - 1)), (25, pm m), (26, neg a)]
  | .pb => [(19, w a), (20, w (iF m D g s - a - 1)), (21, w 1), (23, w 0), (24, w (iF m D g s - 1)),
      (25, pm m), (26, neg a)]
  | .pq => [(19, w a), (20, w (iF m D g s - a - 1)), (21, w 1), (22, w 0), (23, w 0),
      (24, w (iF m D g s - 1)), (25, pm m), (26, neg a)]
  | .r2h => [(10, ip m (iF m D g s - a)), (11, w a), (12, w (iF m D g s - 1 - a)), (19, w a),
      (20, w (iF m D g s - a - 1)), (23, w 0), (24, w (iF m D g s - 1)), (25, pm m), (26, neg a)]
  | .r2o => [(10, ip m (iF m D g s - a)), (11, w a), (12, ip m (iF m D g s - a + b)),
      (13, w (104 * (iF m D g s - 1))), (14, w (a / 2)), (15, w b), (16, ip m (iF m D g s - 1 - b)),
      (17, w (104 * iF m D g s)), (19, w a), (20, w (iF m D g s - a - 1)), (23, w 0),
      (24, w (iF m D g s - 1)), (25, pm m), (26, neg a)]
  | .r2b => [(5, ip m (iF m D g s - b)), (6, ip m (iF m D g s - a + b) + w kb),
      (7, ip m (iF m D g s - 1 - b) + w kb), (10, ip m (iF m D g s - a)), (11, w a),
      (12, ip m (iF m D g s - a + b)), (13, w (104 * (iF m D g s - 1))), (14, w (a / 2)), (15, w b),
      (16, ip m (iF m D g s - 1 - b)), (17, w (104 * iF m D g s)), (19, w a),
      (20, w (iF m D g s - a - 1)), (23, w 0), (24, w (iF m D g s - 1)), (25, pm m), (26, neg a)]
  | .r3s => [(10, ip m (iF m D g s - a)), (11, w a), (13, w (104 * (iF m D g s - 1))), (19, w a),
      (20, w (iF m D g s - a - 1)), (23, w 0), (24, w (iF m D g s - 1)), (25, pm m), (26, neg a)]
  | .r3o => [(10, ip m (iF m D g s - a + b)), (11, w (a / 2)), (12, w b), (13, w (104 * iF m D g s)),
      (14, ip m (iF m D g s - 1 - b)), (19, w a), (20, w (iF m D g s - a - 1)), (23, w 0),
      (24, w (iF m D g s - 1)), (25, pm m), (26, neg a)]
  | .r3b => [(10, ip m (iF m D g s - a + b)), (11, w (a / 2)), (12, w b), (13, w (104 * iF m D g s)),
      (14, ip m (iF m D g s - 1 - b)), (15, ip m (iF m D g s - b)),
      (16, ip m (iF m D g s - a + b) + w kb), (17, ip m (iF m D g s - 1 - b) + w kb), (19, w a),
      (20, w (iF m D g s - a - 1)), (23, w 0), (24, w (iF m D g s - 1)), (25, pm m), (26, neg a)]
  | .pd => [(19, w a), (20, w (iF m D g s - a - 1)), (23, w 0), (25, pm m), (26, neg a)]
  | .pp => [(19, w (iF m D g s)), (24, w (iF m D g s - 1)), (25, pm m)]

/-- The level's slots and `numerator_step` (264), `decimal_step` (280). -/
def i1B : List (Nat × Word) := lvSlots m D ++ [(264, w (lR m D g)), (280, w (lS m D g))]
/-- After `math.sqrt`: `L / s` (408), `s` (328). -/
def i1M : List (Nat × Word) := i1B m g D ++ [(408, w (lS m D g / s)), (328, w s)]
/-- The search's: `bs` (336), `buffer1` (352, 120), `find_separately` (344), `2·bs` (400). -/
def i1I : List (Nat × Word) :=
  i1M m g D s ++ [(336, w (iB m D g s)), (352, w 0), (120, w 0), (344, w 0), (400, w (2 * iB m D g s))]
/-- Inside the range: `A.start` (216), the carry flag (368), the `numerator` (376), `pull_index` (392). -/
def i1S : List (Nat × Word) := i1I m g D s ++ [(216, w 0), (368, w 1), (376, w (lR m D g)), (392, w 0)]
/-- After the search: `buffer1 = [0, bs)` (120, 352). -/
def i1D : List (Nat × Word) := i1B m g D ++ [(120, w 0), (352, w (iB m D g s))]
/-- The pull loop: `buffer2` (216, 256). -/
def i1P : List (Nat × Word) := i1D m g D s ++ [(216, w (b2s m D g s)), (256, w (b2e m D g s))]
/-- Pulling `pull[0]` out: `&pull[0]` (368), the loop flag (376), `to` (400), `count` (408). -/
def i1L : List (Nat × Word) := i1P m g D s ++ [(368, fp m 53672), (376, w 1), (400, w 0), (408, w (iF m D g s))]

/-- `pull` all zero (after `memset`). -/
def pull0 : List (Nat × Word) := (List.range 10).map fun i => (53672 + 8 * i, w 0)

/-- The frame slots of a phase. -/
def I1.slots : I1 → List (Nat × Word)
  | .sq0 | .sq1 => i1B m g D
  | .ms => i1M m g D s ++ pull0
  | .it => i1I m g D s ++ pull0
  | .fc | .fm | .fl | .fr | .bl | .br | .fd | .fe => i1S m g D s ++ pull0
  | .sd | .sd2 => i1D m g D s ++ ipPull m g D s
  | .ph | .pn => i1P m g D s ++ ipPull m g D s
  | .pe | .pv | .pl | .pr | .pb | .pq | .r2h | .r2o | .r2b | .r3s | .r3o | .r3b | .pd | .pp =>
      i1L m g D s ++ ipPull m g D s

end

/-! ## Items -/

section
variable (m mh : Machine) (g D s a b kb : Nat)

/-- The level's items `G1` (`MInv g`), the current items `Gt G1` and a fact on `G1`. -/
def I1It (Gt : (Nat → Nat → Byte) → Nat → Nat → Byte) (Q : (Nat → Nat → Byte) → Prop) : Prop :=
  ∃ G1, MInv cfg (G0 cfg m) (sS m D) (sR m D) D g G1 ∧ SliceIs cfg.E (len m) (ptr m) mh (Gt G1) ∧ Q G1

/-- The frame copy of element `x` at offset `off`. -/
def VCopy (off x : Nat) (G1 : Nat → Nat → Byte) : Prop :=
  SliceIs cfg.E 1 (fp m off) mh (fun _ o => G1 x o)

/-- The range `[F - c, F)` reversed by its first `i` pairs. -/
abbrev rv2 (c i : Nat) (G1 : Nat → Nat → Byte) : Nat → Nat → Byte := revG1 (iF m D g s - c) c i G1
/-- Fully reversed, then its first `i` pairs reversed back. -/
abbrev rv3 (c i : Nat) (G1 : Nat → Nat → Byte) : Nat → Nat → Byte :=
  revG1 (iF m D g s - c) c i (revG1 (iF m D g s - c) c (c / 2) G1)

/-- The phase's items and frame copies. -/
def I1.P : I1 → Prop
  | .sq0 | .sq1 | .ms | .it | .fc | .fd | .fe | .sd | .sd2 | .ph | .pn | .pe | .r2h | .pd | .pp =>
      I1It m mh g D id fun _ => True
  | .fm | .fl | .bl => I1It m mh g D id fun G1 => VCopy m mh 53752 (a - 1) G1
  | .fr => I1It m mh g D id fun G1 => VCopy m mh 53752 (a - 1) G1 ∧
      mh.reg 10 = BaLessThan.res (ltR G1 (a - 1) (a + skp m D g s a - 1))
  | .br => I1It m mh g D id fun G1 => VCopy m mh 53752 (a - 1) G1 ∧
      mh.reg 10 = BaLessThan.res (ltR G1 (a - 1) (a + b / 2))
  | .pv | .pl | .pb => I1It m mh g D id fun G1 => VCopy m mh 53960 (iF m D g s - a - 1) G1
  | .pr => I1It m mh g D id fun G1 => VCopy m mh 53960 (iF m D g s - a - 1) G1 ∧
      mh.reg 10 = BaLessThan.res (ltR G1 (iF m D g s - a - 2) (iF m D g s - a - 1))
  | .pq => I1It m mh g D id fun G1 => VCopy m mh 53960 (iF m D g s - a - 1) G1 ∧
      mh.reg 10 = BaLessThan.res (ltR G1 (iF m D g s - a - 1) (iF m D g s - a - 1))
  | .r2o => I1It m mh g D (rv2 m g D s a b) fun _ => True
  | .r2b => I1It m mh g D (fun G1 => xchB (iF m D g s - a + b) (iF m D g s - 1 - b) kb (rv2 m g D s a b G1))
      fun _ => True
  | .r3s => I1It m mh g D (rv2 m g D s a (a / 2)) fun _ => True
  | .r3o => I1It m mh g D (rv3 m g D s a b) fun _ => True
  | .r3b => I1It m mh g D (fun G1 => xchB (iF m D g s - a + b) (iF m D g s - 1 - b) kb (rv3 m g D s a b G1))
      fun _ => True

/-- The phase's arithmetic facts (`a`, `b`, `kb` and the level). -/
def I1.L : I1 → Prop
  | .sq0 => 512 ≤ lS m D g ∧ lS m D g < 4 ^ (a + 1) ∧ a < 32
  | .sq1 => 512 ≤ lS m D g ∧ b * b ≤ lS m D g ∧
      lS m D g < (b + 2 ^ (a + 1)) * (b + 2 ^ (a + 1)) ∧ a < 32
  | .ms | .it | .fd | .fe | .sd | .sd2 | .pp => 512 ≤ lS m D g ∧ IsSqrt (lS m D g) s
  | .fc | .fm | .fl | .fr | .pe | .pv | .pl | .pb | .pq | .r2h | .r3s | .pd =>
      512 ≤ lS m D g ∧ IsSqrt (lS m D g) s ∧ 1 ≤ a ∧ a < iF m D g s
  | .bl | .br => 512 ≤ lS m D g ∧ IsSqrt (lS m D g) s ∧ 1 ≤ a ∧ a < iF m D g s ∧ 1 ≤ b ∧
      b ≤ skp m D g s a
  | .pr => 512 ≤ lS m D g ∧ IsSqrt (lS m D g) s ∧ 1 ≤ a ∧ a + 1 < iF m D g s
  | .r2o | .r3o => 512 ≤ lS m D g ∧ IsSqrt (lS m D g) s ∧ 1 ≤ a ∧ a < iF m D g s ∧ 2 * (b + 1) ≤ a
  | .r2b | .r3b => 512 ≤ lS m D g ∧ IsSqrt (lS m D g) s ∧ 1 ≤ a ∧ a < iF m D g s ∧
      2 * (b + 1) ≤ a ∧ kb < 104
  | .ph | .pn => 512 ≤ lS m D g ∧ IsSqrt (lS m D g) s ∧ a ≤ 1

end

/-! ## The form -/

/-- A cut of the in-place level's buffer search or pull-out at phase `ph`. -/
def i1F (pc : Nat) (ph : I1) : Form Machine where
  pc := pc
  nv := 6
  regs := fun m x => pwBase m ++ ph.regs m (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  facts := [preF, commonF,
    ⟨.lin, "level", fun m x _ => LvOk m (x 0) (x 1), none⟩,
    ⟨.lin, "inplace", fun m x _ => ph.L m (x 0) (x 1) (x 2) (x 3) (x 4) (x 5), none⟩,
    ⟨.mem, "slots", fun m x mh => SlotsAre mh (frame cfg m) (ph.slots m (x 0) (x 1) (x 2)), none⟩,
    ⟨.atom, "items", fun m x mh => ph.P m mh (x 0) (x 1) (x 2) (x 3) (x 4) (x 5), none⟩]

/-- What `i1F` says, as a proposition. -/
def I1A (pc : Nat) (ph : I1) (m mh : Machine) : Prop :=
  ∃ g D s a b kb, Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧ LvOk m g D ∧
    ph.L m g D s a b kb ∧ SlotsAre mh (frame cfg m) (ph.slots m g D s) ∧ ph.P m mh g D s a b kb ∧
    RegsAre mh (pwBase m) ∧ RegsAre mh (ph.regs m g D s a b kb)

theorem i1F_iff {pc : Nat} {ph : I1} {m mh : Machine} :
    (i1F pc ph).A m mh ↔ I1A pc ph m mh := by
  simp only [Form.A, i1F, Exs, Form.body, Facts, Slots, I1A, ← regsAre_iff, regsAre_append]
  constructor
  · rintro ⟨hpc, g, D, s, a, b, kb, ⟨hr1, hr2⟩, -, hp, hc, hl, hi, hs, ht, -⟩
    exact ⟨g, D, s, a, b, kb, hp, hpc, hc, hl, hi, hs, ht, hr1, hr2⟩
  · rintro ⟨g, D, s, a, b, kb, hp, hpc, hc, hl, hi, hs, ht, hr1, hr2⟩
    exact ⟨hpc, g, D, s, a, b, kb, ⟨hr1, hr2⟩, trivial, hp, hc, hl, hi, hs, ht, trivial⟩

/-! ## Budgets -/

/-- P3's head floor plus `2^21`: `bI0 + 2^29·len + 2^21`. -/
def bI1 (m mh : Machine) : Nat := bI0 m mh + 2 ^ 29 * len m + 2 ^ 21

/-- A register as a number. -/
abbrev rN1 (mh : Machine) (r : Nat) : Nat := (mh.reg (Fin.ofNat 32 r)).toNat

/-- The square root's first loop: `2^40·log2 one` (`one` in `a1`). -/
def bSq0 (K : Nat) (m mh : Machine) : Nat := bI1 m mh + 2 ^ 53 + 2 ^ 52 + 2 ^ 40 * Nat.log2 (rN1 mh 11) + K
/-- The second loop: `2^40·log2 one` (`one` in `a0`). -/
def bSq1 (K : Nat) (m mh : Machine) : Nat := bI1 m mh + 2 ^ 53 + 2 ^ 51 + 2 ^ 40 * Nat.log2 (rN1 mh 10) + K
/-- Between the square root and the search. -/
def bMs (K : Nat) (m mh : Machine) : Nat := bI1 m mh + 2 ^ 53 + 2 ^ 50 + K
/-- The search: `2^16` per count left (`s3 - s8`), `2^10·log2 sz` (`s5`, `rs`) inside a count. -/
def bSr (rs : Option Nat) (K : Nat) (m mh : Machine) : Nat :=
  bI1 m mh + 2 ^ 53 + 2 ^ 16 * (rN1 mh 19 - rN1 mh 24) + (match rs with
    | some r => 2 ^ 10 * Nat.log2 (rN1 mh r) | none => 0) + K
/-- After the search and at the pull loop's end: `bI1 + K`. -/
def bPh (K : Nat) (m mh : Machine) : Nat := bI1 m mh + K
/-- The pull heads reading the flag `a1`: `bI1 + 2^Lo + 2^Hi·a1 + K`. -/
def bPf (lo hi K : Nat) (m mh : Machine) : Nat := bI1 m mh + 2 ^ lo + 2 ^ hi * rN1 mh 11 + K
/-- The pull loop of `pull[0]`: `2^31` per count left (slot 408 `- s3`), the swaps inside. -/
def bPl (inner : Machine → Nat) (m mh : Machine) : Nat :=
  bI1 m mh + 2 ^ 47 + 2 ^ 31 * (MergeInPlace.u64 mh (frame cfg m) 408 - rN1 mh 19) + inner mh

/-- Inner budgets of a count: before the reversals; the second reversal (`2^10` per pair left of
both reversals, `8` per byte left of the pair `t0 - t2`); the third. -/
def inPre (K : Nat) (_ : Machine) : Nat := 2 ^ 27 + K
/-- A count done (`B10553+0x37fc`). -/
def inDone (_ : Machine) : Nat := 50
def inR2h (K : Nat) (mh : Machine) : Nat := 2 ^ 10 * (rN1 mh 19 / 2 + 2) + 2 ^ 10 * (rN1 mh 19 / 2) + K
def inR2 (K : Nat) (mh : Machine) : Nat :=
  2 ^ 10 * (rN1 mh 19 / 2 + 2) + 2 ^ 10 * (rN1 mh 14 - rN1 mh 15) + K
def inR2b (K : Nat) (mh : Machine) : Nat :=
  2 ^ 10 * (rN1 mh 19 / 2 + 2) + 2 ^ 10 * (rN1 mh 14 - rN1 mh 15) + 8 * (mh.reg 5 - mh.reg 7).toNat + K
def inR3s (K : Nat) (mh : Machine) : Nat := 2 ^ 10 * (rN1 mh 19 / 2) + K
def inR3 (K : Nat) (mh : Machine) : Nat := 2 ^ 10 * (rN1 mh 11 - rN1 mh 12) + K
def inR3b (K : Nat) (mh : Machine) : Nat :=
  2 ^ 10 * (rN1 mh 11 - rN1 mh 12) + 8 * (mh.reg 15 - mh.reg 17).toNat + K

/-! ## Cuts -/

/-- A reachable cut in a frame state (`SF`, `SFt`, `SFk`). -/
def i1C (pc : Nat) (st : SState) (ph : I1) (b : Machine → Machine → Nat) : Cut Machine :=
  ⟨pc, st, (i1F pc ph).A, fun m mh => envF cfg m mh, b⟩

/-- The pull loop's head (`SPl`): region 0 `pull[p]` at `a2`, region 1 the frame below `pull`. -/
def envPl (m mh : Machine) : Env := entryEnv mh [(mh.reg 12, 40), (frame cfg m, 53672)]

/-- A reverse byte loop (`SBK cfg rA none rB none`). -/
def i1W (pc rA rB : Nat) (ph : I1) (b : Machine → Machine → Nat) : Cut Machine :=
  ⟨pc, SBK cfg rA none rB none, (i1F pc ph).A, fun m mh => envBK cfg rA none rB none m mh, b⟩

/-- An unreachable cut: assertion `False`. -/
def i1X (pc : Nat) (st : SState) : Cut Machine :=
  ⟨pc, st, fun _ _ => False, fun m mh => envF cfg m mh, fun _ _ => 0⟩

-- P1: `math.sqrt`, `memset`, the search
def c1b2c : Cut Machine := i1C addr% B10553 + 0x2c5c (SF cfg) .sq0 (bSq0 100)
def c1b40 : Cut Machine := i1C addr% B10553 + 0x2c70 (SF cfg) .sq1 (bSq1 100)
def c1bb8 : Cut Machine := i1C addr% B10553 + 0x2ce8 (SF cfg) .ms (bMs 200)
/-- unreachable (distinct keys): the next range's search (the first range supplies the buffer). -/
def c1c48 : Cut Machine := i1X addr% B10553 + 0x2d78 (SF cfg)
/-- unreachable (distinct keys): the iterator's next range. -/
def c1c54 : Cut Machine := i1X addr% B10553 + 0x2d84 (SF cfg)
def c1c70 : Cut Machine := i1C addr% B10553 + 0x2da0 (SF cfg) .it (bMs 100)
def c1cd8 : Cut Machine := i1C addr% B10553 + 0x2e08 (SF cfg) .fc (bSr none (2 ^ 15))
def c1cf0 : Cut Machine := i1C addr% B10553 + 0x2e20 (SF cfg) .fm (bSr none (2 ^ 15 - 100))
def c1d10 : Cut Machine := i1C addr% B10553 + 0x2e40 (SF cfg) .fl (bSr (some 21) 3400)
def c1d34 : Cut Machine := i1C addr% B10553 + 0x2e64 (SF cfg) .fr (bSr (some 21) 2900)
/-- unreachable (distinct keys): `binaryLast` over `[index, end)` (the first comparison is true). -/
def c1d4c : Cut Machine := i1X addr% B10553 + 0x2e7c (SF cfg)
/-- unreachable (distinct keys): its comparison's return. -/
def c1d6c : Cut Machine := i1X addr% B10553 + 0x2e9c (SF cfg)
def c1d94 : Cut Machine := i1C addr% B10553 + 0x2ec4 (SF cfg) .bl (bSr (some 21) 1600)
def c1db4 : Cut Machine := i1C addr% B10553 + 0x2ee4 (SF cfg) .br (bSr (some 21) 1100)
def c1dec : Cut Machine := i1C addr% B10553 + 0x2f1c (SF cfg) .fd (bSr none 200)
def c1e30 : Cut Machine := i1C addr% B10553 + 0x2f60 SFt .fe (bSr none 100)
/-- unreachable (distinct keys): the B-side search (the A side found `find` values). -/
def c1f2c : Cut Machine := i1X addr% B10553 + 0x305c (SF cfg)
/-- unreachable (distinct keys): the B-side search's head. -/
def c1f48 : Cut Machine := i1X addr% B10553 + 0x3078 (SF cfg)
/-- unreachable (distinct keys): the B-side `findFirstBackward`'s copy. -/
def c1f88 : Cut Machine := i1X addr% B10553 + 0x30b8 (SF cfg)
/-- unreachable (distinct keys): its return. -/
def c1fa0 : Cut Machine := i1X addr% B10553 + 0x30d0 (SF cfg)
/-- unreachable (distinct keys): its linear scan. -/
def c1fc0 : Cut Machine := i1X addr% B10553 + 0x30f0 (SF cfg)
/-- unreachable (distinct keys): its comparison's return. -/
def c1fe8 : Cut Machine := i1X addr% B10553 + 0x3118 (SF cfg)
/-- unreachable (distinct keys): its `binaryFirst` (first arm). -/
def c1ffc : Cut Machine := i1X addr% B10553 + 0x312c (SF cfg)
/-- unreachable (distinct keys): its comparison's return. -/
def c201c : Cut Machine := i1X addr% B10553 + 0x314c (SF cfg)
/-- unreachable (distinct keys): its `binaryFirst` (second arm). -/
def c2040 : Cut Machine := i1X addr% B10553 + 0x3170 (SF cfg)
/-- unreachable (distinct keys): its comparison's return. -/
def c2060 : Cut Machine := i1X addr% B10553 + 0x3190 (SF cfg)
/-- unreachable (distinct keys): the B-side search's end. -/
def c2120 : Cut Machine := i1X addr% B10553 + 0x3250 (SF cfg)
/-- unreachable (distinct keys): the B-side buffer bookkeeping. -/
def c215c : Cut Machine := i1X addr% B10553 + 0x328c SFp
/-- unreachable (distinct keys): the largest-buffer arm. -/
def c2250 : Cut Machine := i1X addr% B10553 + 0x3380 (SF cfg)
def c25f4 : Cut Machine := i1C addr% B10553 + 0x3724 (SF cfg) .sd (bPh (2 ^ 51 + 200))
def c2600 : Cut Machine := i1C addr% B10553 + 0x3730 (SF cfg) .sd2 (bPh (2 ^ 51 + 100))
/-- unreachable (distinct keys): buffer2 pulled from a B range. -/
def c4be4 : Cut Machine := i1X addr% B10553 + 0x5d14 (SF cfg)

-- P2: the pull-out loops
def c2624 : Cut Machine := i1C addr% B10553 + 0x3754 SFk .pp (bPh (2 ^ 47 + 100))
/-- `B10553+0x3788`: after `pull[0]` (`a1 = 1`) or `pull[1]` (`a1 = 0`). -/
def c2658 : Cut Machine := i1C addr% B10553 + 0x3788 (SF cfg) .pn (bPf 44 46 50)
def c2668 : Cut Machine := ⟨addr% B10553 + 0x3798, SPl, (i1F addr% B10553 + 0x3798 .ph).A, envPl, bPf 45 50 100⟩
def c26cc : Cut Machine := i1C addr% B10553 + 0x37fc (SF cfg) .pd (bPl inDone)
def c26e8 : Cut Machine := i1C addr% B10553 + 0x3818 (SF cfg) .pe (bPl (inPre 2000))
def c2700 : Cut Machine := i1C addr% B10553 + 0x3830 (SF cfg) .pv (bPl (inPre 1900))
def c2734 : Cut Machine := i1C addr% B10553 + 0x3864 (SF cfg) .pl (bPl (inPre 1800))
def c2750 : Cut Machine := i1C addr% B10553 + 0x3880 (SF cfg) .pr (bPl (inPre 1300))
/-- unreachable (distinct keys): `binaryFirst` over `[start, index)` (the comparison is true). -/
def c2764 : Cut Machine := i1X addr% B10553 + 0x3894 (SF cfg)
/-- unreachable (distinct keys): its comparison's return. -/
def c2784 : Cut Machine := i1X addr% B10553 + 0x38b4 (SF cfg)
def c27ac : Cut Machine := i1C addr% B10553 + 0x38dc (SF cfg) .pb (bPl (inPre 1200))
def c27cc : Cut Machine := i1C addr% B10553 + 0x38fc (SF cfg) .pq (bPl (inPre 700))
/-- unreachable (distinct keys): the rotation's first reversal (the amount is zero). -/
def c2828 : Cut Machine := i1X addr% B10553 + 0x3958 (SF cfg)
/-- unreachable (distinct keys): its byte loop. -/
def c283c : Cut Machine := i1X addr% B10553 + 0x396c (SBK cfg 7 none 6 none)
def c2868 : Cut Machine := i1C addr% B10553 + 0x3998 (SF cfg) .r2h (bPl (inR2h 1100))
def c2894 : Cut Machine := i1C addr% B10553 + 0x39c4 (SF cfg) .r2o (bPl (inR2 900))
def c28a8 : Cut Machine := i1W addr% B10553 + 0x39d8 7 6 .r2b (bPl (inR2b 10))
def c28d4 : Cut Machine := i1C addr% B10553 + 0x3a04 (SF cfg) .r3s (bPl (inR3s 1000))
def c28e8 : Cut Machine := i1C addr% B10553 + 0x3a18 (SF cfg) .r3o (bPl (inR3 900))
def c28fc : Cut Machine := i1W addr% B10553 + 0x3a2c 17 16 .r3b (bPl (inR3b 10))
/-- unreachable (distinct keys): the right pull (`pull[1]` is empty, `pull[0]` pulls left). -/
def c297c : Cut Machine := i1X addr% B10553 + 0x3aac (SF cfg)
/-- unreachable (distinct keys): right pull, `findLastForward`'s copy. -/
def c29a4 : Cut Machine := i1X addr% B10553 + 0x3ad4 (SF cfg)
/-- unreachable (distinct keys): right pull, its return. -/
def c29c8 : Cut Machine := i1X addr% B10553 + 0x3af8 (SF cfg)
/-- unreachable (distinct keys): right pull, the linear scan. -/
def c2a00 : Cut Machine := i1X addr% B10553 + 0x3b30 (SF cfg)
/-- unreachable (distinct keys): right pull, its comparison's return. -/
def c2a24 : Cut Machine := i1X addr% B10553 + 0x3b54 (SF cfg)
/-- unreachable (distinct keys): right pull, `binaryLast` (first arm). -/
def c2a5c : Cut Machine := i1X addr% B10553 + 0x3b8c (SF cfg)
/-- unreachable (distinct keys): right pull, its comparison's return. -/
def c2a7c : Cut Machine := i1X addr% B10553 + 0x3bac (SF cfg)
/-- unreachable (distinct keys): right pull, `binaryLast` (second arm). -/
def c2aa4 : Cut Machine := i1X addr% B10553 + 0x3bd4 (SF cfg)
/-- unreachable (distinct keys): right pull, its comparison's return. -/
def c2ac4 : Cut Machine := i1X addr% B10553 + 0x3bf4 (SF cfg)
/-- unreachable (distinct keys): right pull, the rotation. -/
def c2ae4 : Cut Machine := i1X addr% B10553 + 0x3c14 (SF cfg)
/-- unreachable (distinct keys): right pull, first reversal. -/
def c2b24 : Cut Machine := i1X addr% B10553 + 0x3c54 (SF cfg)
/-- unreachable (distinct keys): right pull, first reversal's byte loop. -/
def c2b38 : Cut Machine := i1X addr% B10553 + 0x3c68 (SBK cfg 6 none 5 none)
/-- unreachable (distinct keys): right pull, second reversal. -/
def c2b64 : Cut Machine := i1X addr% B10553 + 0x3c94 (SF cfg)
/-- unreachable (distinct keys): right pull, second reversal's pairs. -/
def c2ba4 : Cut Machine := i1X addr% B10553 + 0x3cd4 (SF cfg)
/-- unreachable (distinct keys): right pull, second reversal's byte loop. -/
def c2bb8 : Cut Machine := i1X addr% B10553 + 0x3ce8 (SBK cfg 28 none 7 none)
/-- unreachable (distinct keys): right pull, third reversal. -/
def c2be4 : Cut Machine := i1X addr% B10553 + 0x3d14 (SF cfg)
/-- unreachable (distinct keys): right pull, third reversal's pairs. -/
def c2c04 : Cut Machine := i1X addr% B10553 + 0x3d34 (SF cfg)
/-- unreachable (distinct keys): right pull, third reversal's byte loop. -/
def c2c18 : Cut Machine := i1X addr% B10553 + 0x3d48 (SBK cfg 5 none 17 none)

end ZesuExec.Fn.SortBlock.C10553
