import ZesuExec.Fn.SortBlock.C10553.QwForms
import ZesuExec.Fn.SortBlock.InPlace

/-!
# `sort.block.block__anon_10553`: the in-place pair loop's head forms (programme plan S28, phase P3)

The in-place level (`decimal_step = L ≥ 512`, `block.zig` 551–751) merges pair `j` (ranges `2j`,
`2j + 1` of group size `g`: `A = [pa, pb)`, `B = [pb, pe)`, `Fn/SortBlock/C10553/PwForms.lean`)
after the buffer extraction (phases P1/P2). With distinct keys (`InPlace.lean`) the buffers are
`buffer1 = [0, bs)`, `buffer2 = [bs, F)` with `bs = ipBuf L s`, `F = ipFind L s`, `IsSqrt L s`;
`block_size = ipBlk L s`; `pull[0] = {from = F - 1, to = 0, count = F, range = [0, lv (2g) 1)}`,
`pull[1] = 0`. Pair 0's `A` starts at `F` (the pulled-out values), every other pair's at `pa`.

The pair-loop head family `ihF pc ph` (four logical variables `x 0 = g`, `x 1 = D`, `x 2 = j`,
`x 3 = s`):

* `head` (`B10553+0x3f2c`, boundary B23 from P2 for `j = 0`): pair `j` about to start; registers
  `t2 = pa` (the iterator's `decimal`), `a0 = pn0` (its `numerator`), `a5 = D`;
* `done` (`B10553+0x3f00`): pair `j` finished; `t2 = pe`, `t3 = pnn` (unreduced `numerator`),
  `t4 = pfl` (no-carry flag); the exits to P4 (`B10553+0x5700`, `B10553+0x5784`, boundary B34) leave
  from here when `pe ≥ len`;
* `rdone` (`B10553+0x3edc`, after the reverse-order `mem.rotate`): pair `j` finished, the iterator in
  frame slots 192/184/176.

Every phase keeps the base registers (`items.ptr`, `-104`, `block_size`, `items.ptr - 104`, `104`),
the 27 frame slots the loop reads (the level's, `numerator_step`/`decimal_step`, the hoisted
`pull` fields and buffer bounds: `ipSlots`) and the `pull` array (frame `+53672`, `ipPull`).
The items: `IpIt j` = `MInv g G1` for the level's start items `G1` and `IpPair … j G1 Gc`.

Budgets (`bI0` = the level's end `bLe` read off slot 280, plus `2^53` reserved for P4): at the
head `bI0 + 2^29·(len − t2) + 2^20`; a pair's work fits in `2^29·(pe − pa)` (`pe − pa ≥ 1024`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

/-! ## Sizes of the level -/

section
variable (m : Machine) (D g s : Nat)

/-- `F = find`: the values pulled out. -/
abbrev iF : Nat := ipFind (lS m D g) s
/-- `buffer_size` (`buffer1 = [0, iB)`, `buffer2 = [iB, iF)`). -/
abbrev iB : Nat := ipBuf (lS m D g) s
/-- `block_size` after the pull-out. -/
abbrev iK : Nat := ipBlk (lS m D g) s
/-- `buffer2 = [b2s, b2e)`: empty (`Range.init(0, 0)`) when `s ≤ 512`, else `[iB, iF)`. -/
abbrev b2s : Nat := if s ≤ 512 then 0 else ipBuf (lS m D g) s
abbrev b2e : Nat := if s ≤ 512 then 0 else ipFind (lS m D g) s

end

/-- The in-place level: `decimal_step ≥ 512`, `s = ⌊√decimal_step⌋`, pair `j` exists. -/
def IpOk (m : Machine) (g D s j : Nat) : Prop :=
  512 ≤ lS m D g ∧ IsSqrt (lS m D g) s ∧ 2 * j * g < D

/-- The start of pair `j`'s `A` after the buffer is removed. -/
abbrev ia (m : Machine) (D g s j : Nat) : Nat := if j = 0 then iF m D g s else pa m D g j

/-! ## Registers and frame -/

/-- Registers every pair-loop phase keeps: `items.ptr` (9), `-104` (18), `block_size` (23),
`items.ptr - 104` (25), `104` (27). -/
def ipBase (m : Machine) (g D s : Nat) : List (Nat × Word) :=
  pwBase m ++ [(23, w (iK m D g s)), (25, pm m)]

/-- The frame slots the pair loop reads: the level's (0, 232, 272, 360, 384, 416),
`numerator_step` (264), `decimal_step` (280) and the hoisted ones written at
`B10553+0x3d78 … B10553+0x3ec4`: `&items[buffer1.start]` (16), `pull[0].count` (24),
`pull[0].range.start + count` (40), `pull[1].count/to/from` (56, 64, 72), `pull[0].to/from`
(80, 88), `block_size·104` (112), `buffer1.start` (120), `pull[1].range.start` (128),
`pull[0].range.start` (168), `buffer2.start` (216), `104·buffer2.start + 104` (224),
`buffer2.length > 0 or block_size ≤ 512` (248), `buffer2.end` (256), `block_size − 1` (288),
`block_size` (296), `&items[buffer2.start]` (368). -/
def ipSlots (m : Machine) (g D s : Nat) : List (Nat × Word) :=
  lvSlots m D ++ [(16, ip m 0), (24, w (iF m D g s)), (40, w (iF m D g s)), (56, w 0), (64, w 0),
    (72, w 0), (80, w 0), (88, w (iF m D g s - 1)), (112, w (104 * iK m D g s)), (120, w 0),
    (128, w 0), (168, w 0), (216, w (b2s m D g s)), (224, w (104 * (b2s m D g s + 1))), (248, w 1),
    (256, w (b2e m D g s)), (264, w (lR m D g)), (280, w (lS m D g)), (288, w (iK m D g s - 1)),
    (296, w (iK m D g s)), (368, ip m (b2s m D g s))]

/-- The `pull` array (frame `+53672` = `s0 − 0x468`, two `Pull`s of five words: `from`, `to`,
`count`, `range.start`, `range.end`). -/
def ipPull (m : Machine) (g D s : Nat) : List (Nat × Word) :=
  [(53672, w (iF m D g s - 1)), (53680, w 0), (53688, w (iF m D g s)), (53696, w 0),
    (53704, w (lv (sS m D) (sR m D) D (2 * g) 1)),
    (53712, w 0), (53720, w 0), (53728, w 0), (53736, w 0), (53744, w 0)]

/-! ## Items -/

/-- The items at the pair loop's head after `j` pairs: `G1` the level's start items (`MInv g`),
`Gc` the current ones (`IpPair`). -/
def IpIt (m mh : Machine) (g D s j : Nat) : Prop :=
  ∃ G1 Gc, MInv cfg (G0 cfg m) (sS m D) (sR m D) D g G1 ∧
    IpPair cfg (G0 cfg m) (sS m D) (sR m D) D g (iF m D g s) (iB m D g s) j G1 Gc ∧
    SliceIs cfg.E (len m) (ptr m) mh Gc

/-! ## The head family -/

inductive IpH
  | head | done | rdone
  deriving DecidableEq, Repr

/-- The phase's registers (`x`: g, D, j, s). -/
def IpH.regs (m : Machine) (g D j : Nat) : IpH → List (Nat × Word)
  | .head => [(7, w (pa m D g j)), (10, w (pn0 m D g j)), (15, w D)]
  | .done => [(7, w (pe m D g j)), (28, w (pnn m D g j)), (29, pfl m D g j)]
  | .rdone => []

/-- The phase's frame slots beyond `ipSlots` and `ipPull`: the iterator saved before the first
comparison (`rdone`). -/
def IpH.slots (m : Machine) (g D j : Nat) : IpH → List (Nat × Word)
  | .head | .done => []
  | .rdone => [(176, pfl m D g j), (184, w (pnn m D g j)), (192, w (pe m D g j))]

/-- The pairs done: `j` at the head, `j + 1` after pair `j`. -/
def IpH.pairs (j : Nat) : IpH → Nat
  | .head => j
  | .done | .rdone => j + 1

/-- A pair-loop head cut at phase `ph`. -/
def ihF (pc : Nat) (ph : IpH) : Form Machine where
  pc := pc
  nv := 4
  regs := fun m x => ipBase m (x 0) (x 1) (x 3) ++ ph.regs m (x 0) (x 1) (x 2)
  facts := [preF, commonF,
    ⟨.lin, "level", fun m x _ => LvOk m (x 0) (x 1), none⟩,
    ⟨.lin, "inplace", fun m x _ => IpOk m (x 0) (x 1) (x 3) (x 2), none⟩,
    ⟨.mem, "slots", fun m x mh => SlotsAre mh (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ ph.slots m (x 0) (x 1) (x 2)), none⟩,
    ⟨.atom, "items", fun m x mh => IpIt m mh (x 0) (x 1) (x 3) (ph.pairs (x 2)), none⟩]

/-- What `ihF` says, as a proposition. -/
def IhA (pc : Nat) (ph : IpH) (m mh : Machine) : Prop :=
  ∃ g D j s, Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧ LvOk m g D ∧ IpOk m g D s j ∧
    SlotsAre mh (frame cfg m) (ipSlots m g D s ++ ipPull m g D s ++ ph.slots m g D j) ∧
    IpIt m mh g D s (ph.pairs j) ∧ RegsAre mh (ipBase m g D s) ∧ RegsAre mh (ph.regs m g D j)

theorem ihF_iff {pc : Nat} {ph : IpH} {m mh : Machine} :
    (ihF pc ph).A m mh ↔ IhA pc ph m mh := by
  simp only [Form.A, ihF, Exs, Form.body, Facts, Slots, IhA, ← regsAre_iff, regsAre_append]
  constructor
  · rintro ⟨hpc, g, D, j, s, ⟨hr1, hr2⟩, -, hp, hc, hl, hi, hs, ht, -⟩
    exact ⟨g, D, j, s, hp, hpc, hc, hl, hi, hs, ht, hr1, hr2⟩
  · rintro ⟨g, D, j, s, hp, hpc, hc, hl, hi, hs, ht, hr1, hr2⟩
    exact ⟨hpc, g, D, j, s, ⟨hr1, hr2⟩, trivial, hp, hc, hl, hi, hs, ht, trivial⟩

/-! ## Budgets -/

/-- The in-place level's floor: the level's end (`bLe`, `decimal_step` from slot 280) plus `2^53`
for P4 (insertion sort of `buffer2`, redistribution). -/
def bI0 (m mh : Machine) : Nat := 2 ^ 56 * (31 - Nat.log2 (slS m mh)) + 2 ^ 20 + 2 ^ 53

/-- At the pair loop's head: `2^29` per element from `t2` (register 7). -/
def bIh (K : Nat) (m mh : Machine) : Nat := bI0 m mh + 2 ^ 29 * (len m - (mh.reg 7).toNat) + K

/-- After the rotation: `2^29` per element from the saved `t2` (slot 192). -/
def bIr (K : Nat) (m mh : Machine) : Nat :=
  bI0 m mh + 2 ^ 29 * (len m - MergeInPlace.u64 mh (frame cfg m) 192) + K

/-- A pair-loop head cut. -/
def ihC (pc : Nat) (ph : IpH) (b : Machine → Machine → Nat) : Cut Machine :=
  ⟨pc, SF cfg, (ihF pc ph).A, fun m mh => envF cfg m mh, b⟩

def ci_adfc : Cut Machine := ihC addr% B10553 + 0x3f2c .head (bIh (2 ^ 20))
def ci_add0 : Cut Machine := ihC addr% B10553 + 0x3f00 .done (bIh (2 ^ 20 + 64))
def ci_adac : Cut Machine := ihC addr% B10553 + 0x3edc .rdone (bIr (2 ^ 20 + 128))

end ZesuExec.Fn.SortBlock.C10553
