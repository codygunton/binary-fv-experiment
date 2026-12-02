import ZesuExec.Fn.SortBlock.C9057.IpRotForms

/-!
# `sort.block.block__anon_9057`: the in-place pair loop's head (S28, P3)

As `C10553/Ip3Forms.lean`: after the pull-out the in-place level merges pair `j` (ranges `2j`,
`2j + 1` of group size `g`, `A = [pa, pb)`, `B = [pb, pe)`), the items `IpPair` (`InPlace.lean`)
of the level's start items `G1` (`MInv g`) after `j` pairs.

* `head` (`B9057+0x4a00`, from `B9057+0x35b4` with `j = 0`): pair `j` about to start; registers
  `ra = pa` (the iterator's `decimal`), `a1 = pn0` (its `numerator`), `a5 = D`;
* `done` (`B9057+0x49bc`): pair `j` finished; `ra = pe`, and the frame slots 232 = `pnn` (`numerator`
  after the pair, unreduced) and 216 = `pfl` (`pnn < D`) the head stored; the exits to the
  redistribution (`B9057+0x7924`, `B9057+0x7804`) leave from here when `pe ≥ len`;
* `b0` (`B9057+0x4ab4`, the pair's body after `pull[0]`'s check): `ra = s1 = pe` (the iterator
  advanced), `a0 = pa`, `s3 = A.start` (`ia`: `F` for pair 0, else `pa`), `s6 = pb`, slots 232/216
  as at `done`.

The frame slots: the level's (`i1B`, `decimal_step` in 112, `numerator_step` in 128), the `pull`
array (`ipPull`), the buffers' bounds (72, 88, 96) and the values hoisted at `B9057+0x35b4` …
`B9057+0x4a00`: `24·block_size` (64), `&items[buffer1.start] + 11` (16), `&items[buffer2.start] + 11`
(32, 80), `&items[buffer2.start]` (160), `decimal_step / buffer_size` (200), `buffer2.length > 0 or
block_size ≤ 512` (280, always true), `block_size` (312).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe pn0 pnn pfl)

/-- The in-place level: `decimal_step ≥ 512`, `s = ⌊√decimal_step⌋`, pair `j` exists. -/
def IpOk9 (m : Machine) (g D s j : Nat) : Prop :=
  512 ≤ lS m D g ∧ IsSqrt (lS m D g) s ∧ 2 * j * g < D

/-- The pair loop's frame slots. -/
def ip3S (m : Machine) (g D s : Nat) : List (Nat × Word) :=
  i1B m g D ++ [(64, w (24 * ipBlk (lS m D g) s)), (72, w 0)] ++ ipPull m g D s ++
    [(88, w (b2e m g D s)), (96, w (b2s m g D s)), (16, ip m 0 + w 11), (32, ip m (b2s m g D s) + w 11),
      (80, ip m (b2s m g D s) + w 11), (160, ip m (b2s m g D s)), (200, w (lS m D g / iB m D g s)),
      (280, w 1), (312, w (ipBlk (lS m D g) s))]

/-- The items at the pair loop's head after `j` pairs: `G1` the level's start items (`MInv g`),
`Gc` the current ones (`IpPair`). -/
def IpIt9 (m mh : Machine) (g D s j : Nat) : Prop :=
  ∃ G1 Gc, MInv cfg (G0 cfg m) (len m / D) (len m % D) D g G1 ∧
    IpPair cfg (G0 cfg m) (len m / D) (len m % D) D g (iF m D g s) (iB m D g s) j G1 Gc ∧
    SliceIs cfg.E (len m) (ptr m) mh Gc

inductive IpH9
  | head | done | b0
  deriving DecidableEq, Repr

/-- The start of pair `j`'s `A` after the buffer is removed. -/
abbrev ia (m : Machine) (D g s j : Nat) : Nat := if j = 0 then iF m D g s else pa m D g j

/-- The phase's registers (`x`: g, D, j, s); `s11 = items.ptr` throughout (the body's comparisons
address the items through it). -/
def IpH9.regs (m : Machine) (g D j s : Nat) : IpH9 → List (Nat × Word)
  | .head => [(1, w (pa m D g j)), (11, w (pn0 m D g j)), (15, w D), (27, ptr m)]
  | .done => [(1, w (pe m D g j)), (27, ptr m)]
  | .b0 => [(1, w (pe m D g j)), (9, w (pe m D g j)), (10, w (pa m D g j)), (19, w (ia m D g s j)),
      (22, w (pb m D g j)), (27, ptr m)]

/-- The phase's frame slots beyond `ip3S`. -/
def IpH9.slots (m : Machine) (g D j : Nat) : IpH9 → List (Nat × Word)
  | .head => []
  | .done | .b0 => [(232, w (pnn m D g j)), (216, pfl m D g j)]

/-- The pairs done: `j` at the head and in the body, `j + 1` after pair `j`. -/
def IpH9.pairs (j : Nat) : IpH9 → Nat
  | .head | .b0 => j
  | .done => j + 1

/-- A pair-loop head cut at phase `ph`. -/
def ih9F (pc : Nat) (ph : IpH9) : Form Machine where
  pc := pc
  nv := 4
  regs := fun m x => ph.regs m (x 0) (x 1) (x 2) (x 3)
  facts := [preF, commonF,
    ⟨.lin, "level", fun m x _ => LvOk m (x 0) (x 1), none⟩,
    ⟨.lin, "inplace", fun m x _ => IpOk9 m (x 0) (x 1) (x 3) (x 2), none⟩,
    ⟨.mem, "slots", fun m x mh => SlotsAre mh (frame cfg m)
      (ip3S m (x 0) (x 1) (x 3) ++ ph.slots m (x 0) (x 1) (x 2)), none⟩,
    ⟨.atom, "items", fun m x mh => IpIt9 m mh (x 0) (x 1) (x 3) (ph.pairs (x 2)), none⟩]

/-- What `ih9F` says, as a proposition. -/
def Ih9A (pc : Nat) (ph : IpH9) (m mh : Machine) : Prop :=
  ∃ g D j s, Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧ LvOk m g D ∧ IpOk9 m g D s j ∧
    SlotsAre mh (frame cfg m) (ip3S m g D s ++ ph.slots m g D j) ∧ IpIt9 m mh g D s (ph.pairs j) ∧
    RegsAre mh (ph.regs m g D j s)

theorem ih9F_iff {pc : Nat} {ph : IpH9} {m mh : Machine} :
    (ih9F pc ph).A m mh ↔ Ih9A pc ph m mh := by
  simp only [Form.A, ih9F, Exs, Form.body, Facts, Slots, Ih9A, ← regsAre_iff]
  constructor
  · rintro ⟨hpc, g, D, j, s, hr, -, hp, hc, hl, hi, hs, ht, -⟩
    exact ⟨g, D, j, s, hp, hpc, hc, hl, hi, hs, ht, hr⟩
  · rintro ⟨g, D, j, s, hp, hpc, hc, hl, hi, hs, ht, hr⟩
    exact ⟨hpc, g, D, j, s, hr, trivial, hp, hc, hl, hi, hs, ht, trivial⟩

/-! ## Budget and cut -/

/-- At the pair loop's head cuts: the level's floor `bI0` plus `2^27` per element from `ra` (as
`bI1` reserves) and `2^21 + K`. -/
def bPq (K : Nat) (m mh : Machine) : Nat := bI0 m mh + 2 ^ 27 * (len m - (mh.reg 1).toNat) + 2 ^ 21 + K

def c6_70258 : Cut Machine :=
  ⟨addr% B9057 + 0x4a00, SF cfg, (ih9F addr% B9057 + 0x4a00 .head).A, fun m mh => envF cfg m mh, bPq 0⟩
def c6_70214 : Cut Machine :=
  ⟨addr% B9057 + 0x49bc, SF cfg, (ih9F addr% B9057 + 0x49bc .done).A, fun m mh => envF cfg m mh, bPq 64⟩

/-- In the pair's body: `2^27` per element from `a0 = pa` and `2^20 + K`. -/
def bPb (K : Nat) (m mh : Machine) : Nat :=
  bI0 m mh + 2 ^ 27 * (len m - (mh.reg (Fin.ofNat 32 10)).toNat) + 2 ^ 20 + K

def c6_7030c : Cut Machine :=
  ⟨addr% B9057 + 0x4ab4, SF cfg, (ih9F addr% B9057 + 0x4ab4 .b0).A, fun m mh => envF cfg m mh, bPb 100⟩

/-- A pair-loop head cut in `SF`. -/
theorem i6_cut {pc : Nat} {ph : IpH9} {m mh : Machine} (hA : (ih9F pc ph).A m mh) :
    Env.WF (envF cfg m mh) (SF cfg) ∧ Match (envF cfg m mh) (SF cfg) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨_, _, _, _, hp, hpc, hc, -⟩ := ih9F_iff.mp hA
  exact ⟨(cutF_facts hp hc).1, (cutF_facts hp hc).2, hc.1, hpc⟩

end ZesuExec.Fn.SortBlock.C9057
