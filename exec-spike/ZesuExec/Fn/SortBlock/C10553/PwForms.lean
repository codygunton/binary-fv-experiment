import ZesuExec.Fn.SortBlock.C10553.LvForms
import ZesuExec.Fn.SortBlock.C10553.PwRuns
import ZesuExec.Fn.SortBlock.Cache

/-!
# `sort.block.block__anon_10553`: the 2-way cache branch in the assertion form (programme plan S28)

The level of group size `g` with `decimal_step ≥ 128` or `4·decimal_step > len` (and
`decimal_step < 512`) merges the pairs of ranges `A = [pa, pb)`, `B = [pb, pe)` (ranges `2j`,
`2j + 1` of the level, `Fn/SortBlock/Level.lean`) one by one (`block.zig`, the `else` arm of the
cache branch): `lt(B.last, A.first)` → `mem.rotate(items[A.start..B.end], A.length)`; else
`lt(B.first, A.last)` → copy `A` into the frame's 512-element `cache` (`memcpy`) and
`mergeExternal` (an element at a time: `memmove` from `B`, `memcpy` from the cache, the rest of
the cache by one `memcpy`); else nothing.

A cut's form `pwF pc ph` has six logical variables: `x 0 = g`, `x 1 = D`, `x 2 = j` (the pair),
`x 3 = ai` (elements of `A` merged), `x 4 = bi` (of `B`), `x 5 = t` (elements of `B` taken in the
inner loop since its start). The phase `ph` gives the registers and the items:

* `head` (`B10553+0x33e8`), `r1`/`r2` (after the two comparisons), `cp` (after `A` was copied into the
  cache), `done` (`B10553+0x33b0`, `B10553+0x3648`: the pair merged): `PInv g j` (`PInv g (j+1)`);
* `oh` (`B10553+0x34c4`, the merge loop), `ih` (`B10553+0x34fc`, its run of `B` elements), `ir` (after
  the comparison), `mv` (after the `memmove`), `cpy` (after the `memcpy` of a cache element),
  `fin` (`B10553+0x3610`, one run used up): `MS ai bi`, the merge's state over the pair.

Budgets: `bLe` (the level's end) plus `2^30` per element from the pair's start (`pa` at the head,
`pe` for the merge and after it), the merge `2^12` per element of the pair left.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Inv)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

/-! ## The pair -/

section
variable (m : Machine) (D g j : Nat)

/-- The pair's start, middle and end: ranges `2j`, `2j + 1` of group size `g`. -/
abbrev pa : Nat := lv (sS m D) (sR m D) D g (2 * j)
abbrev pb : Nat := lv (sS m D) (sR m D) D g (2 * j + 1)
abbrev pe : Nat := lv (sS m D) (sR m D) D g (2 * j + 2)
/-- `numerator` at the pair's start, and `numerator + numerator_step` after `A` (`s5`). -/
abbrev pn0 : Nat := numAt (sR m D) D (2 * j * g)
abbrev pnn : Nat := numAt (sR m D) D ((2 * j + 1) * g) + lR m D g
/-- `s7 = (s5 < D)`. -/
abbrev pfl : Word := if pnn m D g j < D then 1 else 0

end

/-- The frame's 512-element `cache` (`s0 - 0xd468`). -/
def cbase (m : Machine) : Word := frame cfg m + w 424

/-! ## Items -/

section
variable (m mh : Machine) (D g j : Nat)

/-- The level's invariant inside the level of group size `g`, after `j` pairs. -/
def PI (j : Nat) : Prop :=
  ∃ Gc, PInv cfg (G0 cfg m) (sS m D) (sR m D) D g j Gc ∧ SliceIs cfg.E (len m) (ptr m) mh Gc

/-- After the first comparison `lt(items[B.end - 1], items[A.start])`. -/
def PI1 : Prop :=
  ∃ Gc, PInv cfg (G0 cfg m) (sS m D) (sR m D) D g j Gc ∧ SliceIs cfg.E (len m) (ptr m) mh Gc ∧
    mh.reg 10 = BaLessThan.res (ltBy cfg.key (row cfg.E Gc (pe m D g j - 1)) (row cfg.E Gc (pa m D g j)))

/-- After the second comparison `lt(items[B.start], items[A.end - 1])`, the first one false. -/
def PI2 : Prop :=
  ∃ Gc, PInv cfg (G0 cfg m) (sS m D) (sR m D) D g j Gc ∧ SliceIs cfg.E (len m) (ptr m) mh Gc ∧
    ltBy cfg.key (row cfg.E Gc (pe m D g j - 1)) (row cfg.E Gc (pa m D g j)) = false ∧
    mh.reg 10 = BaLessThan.res (ltBy cfg.key (row cfg.E Gc (pb m D g j)) (row cfg.E Gc (pb m D g j - 1)))

/-- `A` copied into the cache. -/
def PIc : Prop :=
  ∃ Gc, PInv cfg (G0 cfg m) (sS m D) (sR m D) D g j Gc ∧ SliceIs cfg.E (len m) (ptr m) mh Gc ∧
    SliceIs cfg.E (pb m D g j - pa m D g j) (cbase m) mh (fun i o => Gc (pa m D g j + i) o)

/-- The merge's state: `ai` elements of `A` (from the cache) and `bi` of `B` merged into
`[pa, pa + ai + bi)`; the rest of the items as before the pair; `Inv` of `Fn/MergeInPlace`. -/
def MS (ai bi : Nat) : Prop :=
  ∃ Gc Gm, PInv cfg (G0 cfg m) (sS m D) (sR m D) D g j Gc ∧ SliceIs cfg.E (len m) (ptr m) mh Gm ∧
    SliceIs cfg.E (pb m D g j - pa m D g j) (cbase m) mh (fun i o => Gc (pa m D g j + i) o) ∧
    (∀ e o, (e < pa m D g j ∨ pa m D g j + ai + bi ≤ e) → Gm e o = Gc e o) ∧
    Inv cfg.key (lvRows cfg.E Gc (sS m D) (sR m D) D g (2 * j))
      (lvRows cfg.E Gc (sS m D) (sR m D) D g (2 * j + 1)) (rowsAt cfg.E Gm (pa m D g j) (ai + bi))
      ((lvRows cfg.E Gc (sS m D) (sR m D) D g (2 * j)).drop ai)
      ((lvRows cfg.E Gc (sS m D) (sR m D) D g (2 * j + 1)).drop bi) ∧
    ai ≤ pb m D g j - pa m D g j ∧ bi ≤ pe m D g j - pb m D g j

/-- After the comparison in the merge loop: `a0 = lt(B[bi], A[ai])`. -/
def MSr (ai bi : Nat) : Prop :=
  ∃ Gc Gm, PInv cfg (G0 cfg m) (sS m D) (sR m D) D g j Gc ∧ SliceIs cfg.E (len m) (ptr m) mh Gm ∧
    SliceIs cfg.E (pb m D g j - pa m D g j) (cbase m) mh (fun i o => Gc (pa m D g j + i) o) ∧
    (∀ e o, (e < pa m D g j ∨ pa m D g j + ai + bi ≤ e) → Gm e o = Gc e o) ∧
    Inv cfg.key (lvRows cfg.E Gc (sS m D) (sR m D) D g (2 * j))
      (lvRows cfg.E Gc (sS m D) (sR m D) D g (2 * j + 1)) (rowsAt cfg.E Gm (pa m D g j) (ai + bi))
      ((lvRows cfg.E Gc (sS m D) (sR m D) D g (2 * j)).drop ai)
      ((lvRows cfg.E Gc (sS m D) (sR m D) D g (2 * j + 1)).drop bi) ∧
    ai ≤ pb m D g j - pa m D g j ∧ bi ≤ pe m D g j - pb m D g j ∧
    mh.reg 10 = BaLessThan.res (ltBy cfg.key (row cfg.E Gc (pb m D g j + bi)) (row cfg.E Gc (pa m D g j + ai)))

end

/-! ## Phases -/

inductive Pw
  | head | r1 | r2 | cp | done
  | oh | ih | ir | mv | cpy | fin
  deriving DecidableEq, Repr

/-- `-x` as a word. -/
abbrev neg (x : Nat) : Word := w (2 ^ 64 - x)

/-- Registers every phase keeps: `items.ptr`, `-104`, `104`. -/
def pwBase (m : Machine) : List (Nat × Word) := [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (27, w 104)]

/-- The phase's registers (`x`: g, D, j, ai, bi, t). -/
def Pw.regs (m : Machine) (g D j ai bi t : Nat) : Pw → List (Nat × Word)
  | .head => [(10, w (pn0 m D g j)), (14, w (lR m D g)), (15, w (lS m D g)), (20, w D),
      (22, w (pa m D g j)), (25, ptr m + w (2 ^ 64 - 104))]
  | .r1 | .r2 => [(19, ptr m + w (104 * pa m D g j)), (20, w D), (21, w (pnn m D g j)),
      (22, w (pe m D g j)), (23, pfl m D g j), (24, w (pa m D g j)), (25, ptr m + w (2 ^ 64 - 104)),
      (26, w (pb m D g j))]
  | .cp => [(20, w D), (21, w (pnn m D g j)), (22, w (pe m D g j)), (23, pfl m D g j),
      (24, w (pa m D g j)), (25, ptr m + w (2 ^ 64 - 104)), (26, w (pb m D g j))]
  | .done => [(20, w D), (21, w (pnn m D g j)), (22, w (pe m D g j)), (23, pfl m D g j),
      (25, ptr m + w (2 ^ 64 - 104))]
  | .oh => [(12, w ai), (13, neg (pe m D g j)), (22, w (pe m D g j)), (24, w (pa m D g j + ai + bi)),
      (26, w (pb m D g j + bi))]
  | .ih => [(10, neg t), (19, cbase m + w (104 * ai)), (20, ptr m + w (104 * (pa m D g j + ai + bi + t))),
      (21, ptr m + w (104 * (pb m D g j + bi + t))), (22, w (pe m D g j)),
      (23, w (pb m D g j + bi) - w (pe m D g j)), (24, w (pa m D g j + ai + bi)), (26, w (pb m D g j + bi))]
  | .ir | .mv => [(19, cbase m + w (104 * ai)), (20, ptr m + w (104 * (pa m D g j + ai + bi + t))),
      (21, ptr m + w (104 * (pb m D g j + bi + t))), (22, w (pe m D g j)),
      (23, w (pb m D g j + bi) - w (pe m D g j)), (24, w (pa m D g j + ai + bi)), (25, neg t),
      (26, w (pb m D g j + bi))]
  | .cpy => [(22, w (pe m D g j)), (24, w (pa m D g j + ai + bi)), (25, neg t), (26, w (pb m D g j + bi))]
  | .fin => [(12, w ai), (20, w D), (21, w (pnn m D g j)), (22, w (pe m D g j)), (23, pfl m D g j),
      (24, w (pa m D g j + ai + bi)), (25, ptr m + w (2 ^ 64 - 104))]

/-- The frame slots: the level's, `numerator_step`/`decimal_step` (264, 280), and the merge's
(`-B.end` 368, `s7` 376, `s5` 392, `A_index` 400, `A.length` 408). -/
def Pw.slots (m : Machine) (g D j ai : Nat) : Pw → List (Nat × Word)
  | .head | .r1 | .r2 | .done => lvSlots m D ++ [(264, w (lR m D g)), (280, w (lS m D g))]
  | .cp | .fin => lvSlots m D ++ [(264, w (lR m D g)), (280, w (lS m D g)),
      (408, w (pb m D g j - pa m D g j))]
  | .oh => lvSlots m D ++ [(264, w (lR m D g)), (280, w (lS m D g)), (368, neg (pe m D g j)),
      (376, pfl m D g j), (392, w (pnn m D g j)), (408, w (pb m D g j - pa m D g j))]
  | .ih | .ir | .mv | .cpy => lvSlots m D ++ [(264, w (lR m D g)), (280, w (lS m D g)), (368, neg (pe m D g j)),
      (376, pfl m D g j), (392, w (pnn m D g j)), (400, w ai), (408, w (pb m D g j - pa m D g j))]

/-- The phase's items and model facts. -/
def Pw.P (m mh : Machine) (g D j ai bi t : Nat) : Pw → Prop
  | .head => PI m mh D g j ∧ 2 * j * g < D
  | .r1 => PI1 m mh D g j ∧ 2 * j * g < D
  | .r2 => PI2 m mh D g j ∧ 2 * j * g < D
  | .cp => PIc m mh D g j ∧ 2 * j * g < D
  | .done => PI m mh D g (j + 1) ∧ 2 * j * g < D
  | .oh => MS m mh D g j ai bi ∧ 2 * j * g < D ∧ ai < pb m D g j - pa m D g j ∧ bi < pe m D g j - pb m D g j
  | .ih => MS m mh D g j ai (bi + t) ∧ 2 * j * g < D ∧ ai < pb m D g j - pa m D g j ∧
      bi + t < pe m D g j - pb m D g j
  | .ir => MSr m mh D g j ai (bi + t) ∧ 2 * j * g < D ∧ ai < pb m D g j - pa m D g j ∧
      bi + t < pe m D g j - pb m D g j
  | .mv => MS m mh D g j ai (bi + t + 1) ∧ 2 * j * g < D ∧ ai < pb m D g j - pa m D g j
  | .cpy => MS m mh D g j (ai + 1) (bi + t) ∧ 2 * j * g < D ∧ bi + t < pe m D g j - pb m D g j
  | .fin => MS m mh D g j ai bi ∧ 2 * j * g < D ∧
      (ai = pb m D g j - pa m D g j ∨ bi = pe m D g j - pb m D g j)

/-! ## The form -/

/-- A 2-way cache-branch cut at phase `ph`. -/
def pwF (pc : Nat) (ph : Pw) : Form Machine where
  pc := pc
  nv := 6
  regs := fun m x => pwBase m ++ ph.regs m (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  facts := [preF, commonF,
    ⟨.lin, "level", fun m x _ => LvOk m (x 0) (x 1), none⟩,
    ⟨.lin, "cache", fun m x _ => lS m (x 1) (x 0) < 512, none⟩,
    ⟨.mem, "slots", fun m x mh => SlotsAre mh (frame cfg m) (ph.slots m (x 0) (x 1) (x 2) (x 3)), none⟩,
    ⟨.atom, "items", fun m x mh => ph.P m mh (x 0) (x 1) (x 2) (x 3) (x 4) (x 5), none⟩]

/-- What `pwF` says, as a proposition. -/
def PwA (pc : Nat) (ph : Pw) (m mh : Machine) : Prop :=
  ∃ g D j ai bi t, Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧ LvOk m g D ∧ lS m D g < 512 ∧
    SlotsAre mh (frame cfg m) (ph.slots m g D j ai) ∧ ph.P m mh g D j ai bi t ∧
    RegsAre mh (pwBase m) ∧ RegsAre mh (ph.regs m g D j ai bi t)

theorem pwF_iff {pc : Nat} {ph : Pw} {m mh : Machine} :
    (pwF pc ph).A m mh ↔ PwA pc ph m mh := by
  simp only [Form.A, pwF, Exs, Form.body, Facts, Slots, PwA, ← regsAre_iff, regsAre_append]
  constructor
  · rintro ⟨hpc, g, D, j, ai, bi, t, ⟨hr1, hr2⟩, -, hp, hc, hl, h5, hs, hi, -⟩
    exact ⟨g, D, j, ai, bi, t, hp, hpc, hc, hl, h5, hs, hi, hr1, hr2⟩
  · rintro ⟨g, D, j, ai, bi, t, hp, hpc, hc, hl, h5, hs, hi, hr1, hr2⟩
    exact ⟨hpc, g, D, j, ai, bi, t, ⟨hr1, hr2⟩, trivial, hp, hc, hl, h5, hs, hi, trivial⟩

/-! ## Budgets -/

/-- `decimal_step` read off its frame slot. -/
def slS (m mh : Machine) : Nat := MergeInPlace.u64 mh (frame cfg m) 280

/-- The level's end (`bLe` with `decimal_step` from its slot) plus `2^30` per element from `p`
(register `rp`) and `K`. -/
def bP (rp K : Nat) (m mh : Machine) : Nat :=
  2 ^ 56 * (31 - Nat.log2 (slS m mh)) + 2 ^ 20 + 2 ^ 30 * (len m - (mh.reg (Fin.ofNat 32 rp)).toNat) + K

/-- Inside the merge: `2^30` per element after the pair's end (register 22), `2^12` per element of
the pair left after the insertion point (register `ri` plus `rt` taken, `rt = 0`: none). -/
def bM (ri : Nat) (rt : Option Nat) (K : Nat) (m mh : Machine) : Nat :=
  2 ^ 56 * (31 - Nat.log2 (slS m mh)) + 2 ^ 20 + 2 ^ 30 * (len m - (mh.reg 22).toNat) +
    2 ^ 12 * ((mh.reg 22).toNat - ((mh.reg (Fin.ofNat 32 ri)).toNat +
      (match rt with | none => 0 | some r => (0 - mh.reg (Fin.ofNat 32 r)).toNat))) + K

def cpH : Cut Machine := ⟨addr% B10553 + 0x33e8, SF cfg, (pwF addr% B10553 + 0x33e8 .head).A, fun m mh => envF cfg m mh, bP 22 1100⟩
def cp30c : Cut Machine := ⟨addr% B10553 + 0x343c, SF cfg, (pwF addr% B10553 + 0x343c .r1).A, fun m mh => envF cfg m mh, bP 24 600⟩
def cp328 : Cut Machine := ⟨addr% B10553 + 0x3458, SF cfg, (pwF addr% B10553 + 0x3458 .r2).A, fun m mh => envF cfg m mh, bP 24 100⟩
def cp35c : Cut Machine := ⟨addr% B10553 + 0x348c, SF cfg, (pwF addr% B10553 + 0x348c .cp).A, fun m mh => envF cfg m mh, bM 24 none 5200⟩
def cp280 : Cut Machine := ⟨addr% B10553 + 0x33b0, SF cfg, (pwF addr% B10553 + 0x33b0 .done).A, fun m mh => envF cfg m mh, bP 22 1200⟩
def cp394 : Cut Machine := ⟨addr% B10553 + 0x34c4, SF cfg, (pwF addr% B10553 + 0x34c4 .oh).A, fun m mh => envF cfg m mh, bM 24 none 5100⟩
def cp3cc : Cut Machine := ⟨addr% B10553 + 0x34fc, SF cfg, (pwF addr% B10553 + 0x34fc .ih).A, fun m mh => envF cfg m mh, bM 24 (some 10) 5000⟩
def cp3e0 : Cut Machine := ⟨addr% B10553 + 0x3510, SF cfg, (pwF addr% B10553 + 0x3510 .ir).A, fun m mh => envF cfg m mh, bM 24 (some 25) 4500⟩
def cp3fc : Cut Machine := ⟨addr% B10553 + 0x352c, SF cfg, (pwF addr% B10553 + 0x352c .mv).A, fun m mh => envF cfg m mh, bM 24 (some 25) 1000⟩
def cp420 : Cut Machine := ⟨addr% B10553 + 0x3550, SF cfg, (pwF addr% B10553 + 0x3550 .cpy).A, fun m mh => envF cfg m mh, bM 24 (some 25) 1100⟩
def cp4e0 : Cut Machine := ⟨addr% B10553 + 0x3610, SF cfg, (pwF addr% B10553 + 0x3610 .fin).A, fun m mh => envF cfg m mh, bM 24 none 4000⟩
def cp518 : Cut Machine := ⟨addr% B10553 + 0x3648, SF cfg, (pwF addr% B10553 + 0x3648 .done).A, fun m mh => envF cfg m mh, bP 22 1300⟩

end ZesuExec.Fn.SortBlock.C10553
