import ZesuExec.Fn.SortBlock.C9057.LvForms
import ZesuExec.Fn.SortBlock.C9057.PwRuns
import ZesuExec.Fn.SortBlock.C10553.PwForms

/-!
# `sort.block.block__anon_9057`: the 2-way cache branch in the assertion form (programme plan S28)

The branch of `C10553/PwForms.lean` (the level of group size `g` with `decimal_step ≥ 128` or
`4·decimal_step > len`, `decimal_step < 512`; pairs `A = [pa, pb)`, `B = [pb, pe)`, 10553's `pa`,
`pb`, `pe`, `pn0`, `pnn`, `pfl`, which name no copy data) with this copy's registers and slots.
The differences: `mem.rotate` is inlined (three `mem.reverse` loops swapping two elements per
iteration: `rvA` over `A`, `rvB` over `B`, `rvC` over the pair, `revAt` of `Fn/Rotate`), and
`mergeExternal` copies an element by three `ld`/`sd` pairs (no `memmove`/`memcpy` per element).

Logical variables: `x 0 = g`, `x 1 = D`, `x 2 = j` (the pair), `x 3 = ai`, `x 4 = bi` (elements
of `A`, `B` merged), `x 5 = t` (elements of `B` taken in the inner loop, or the swaps of a
reversal loop). Every phase has the slots `pwS0` (the level's, `decimal_step` 112,
`numerator_step` 128).

Budgets: the level's end plus `2^20` per element from the pair's start (`head`) or end (inside
the pair), `2^19` for the pair, `2^12` per element of the merge or per swap left.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Inv)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre)
open ZesuExec.Fn.Rotate (SliceIs revAt rev)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe pn0 pnn pfl neg)

/-- The frame's 512-element `cache` (`s0 - 0x31a8`). -/
def cbase (m : Machine) : Word := frame cfg m + w 392

/-- `&items[k]`, `&cache[k]`. -/
abbrev ip (m : Machine) (k : Nat) : Word := ptr m + w (24 * k)
abbrev cpk (m : Machine) (k : Nat) : Word := cbase m + w (24 * k)

/-! ## Items -/

section
variable (m mh : Machine) (D g j : Nat)

/-- `lt` on two elements of `G`. -/
abbrev ltR (G : Nat → Nat → Byte) (x y : Nat) : Bool := ltBy cfg.key (row cfg.E G x) (row cfg.E G y)

/-- The level's invariant inside the level of group size `g`, after `j` pairs. -/
def PI (j : Nat) : Prop :=
  ∃ Gc, PInv cfg (G0 cfg m) (len m / D) (len m % D) D g j Gc ∧ SliceIs cfg.E (len m) (ptr m) mh Gc

/-- After the first comparison `lt(items[B.end - 1], items[A.start])`. -/
def PI1 : Prop :=
  ∃ Gc, PInv cfg (G0 cfg m) (len m / D) (len m % D) D g j Gc ∧ SliceIs cfg.E (len m) (ptr m) mh Gc ∧
    mh.reg 10 = AeLessThan.res (ltR Gc (pe m D g j - 1) (pa m D g j))

/-- After the second comparison `lt(items[B.start], items[A.end - 1])`, the first one false. -/
def PI2 : Prop :=
  ∃ Gc, PInv cfg (G0 cfg m) (len m / D) (len m % D) D g j Gc ∧ SliceIs cfg.E (len m) (ptr m) mh Gc ∧
    ltR Gc (pe m D g j - 1) (pa m D g j) = false ∧
    mh.reg 10 = AeLessThan.res (ltR Gc (pb m D g j) (pb m D g j - 1))

/-- `A` copied into the cache. -/
def PIc : Prop :=
  ∃ Gc, PInv cfg (G0 cfg m) (len m / D) (len m % D) D g j Gc ∧ SliceIs cfg.E (len m) (ptr m) mh Gc ∧
    SliceIs cfg.E (pb m D g j - pa m D g j) (cbase m) mh (fun i o => Gc (pa m D g j + i) o)

/-- The rotation's reversals: `G` is the pair's items `Gc` after `rv` (`lt(B.last, A.first)`). -/
def PIr (rv : (Nat → Nat → Byte) → Nat → Nat → Byte) : Prop :=
  ∃ Gc, PInv cfg (G0 cfg m) (len m / D) (len m % D) D g j Gc ∧ SliceIs cfg.E (len m) (ptr m) mh (rv Gc) ∧
    ltR Gc (pe m D g j - 1) (pa m D g j) = true

/-- The merge's state: `ai` elements of `A` (from the cache) and `bi` of `B` merged into
`[pa, pa + ai + bi)`; the rest of the items as before the pair (`Inv` of `Fn/MergeInPlace`). -/
def MS (ai bi : Nat) : Prop :=
  ∃ Gc Gm, PInv cfg (G0 cfg m) (len m / D) (len m % D) D g j Gc ∧ SliceIs cfg.E (len m) (ptr m) mh Gm ∧
    SliceIs cfg.E (pb m D g j - pa m D g j) (cbase m) mh (fun i o => Gc (pa m D g j + i) o) ∧
    (∀ e o, (e < pa m D g j ∨ pa m D g j + ai + bi ≤ e) → Gm e o = Gc e o) ∧
    Inv cfg.key (lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j))
      (lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j + 1)) (rowsAt cfg.E Gm (pa m D g j) (ai + bi))
      ((lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j)).drop ai)
      ((lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j + 1)).drop bi) ∧
    ai ≤ pb m D g j - pa m D g j ∧ bi ≤ pe m D g j - pb m D g j

/-- After the comparison in the merge loop: `a0 = lt(B[bi], A[ai])`. -/
def MSr (ai bi : Nat) : Prop :=
  ∃ Gc Gm, PInv cfg (G0 cfg m) (len m / D) (len m % D) D g j Gc ∧ SliceIs cfg.E (len m) (ptr m) mh Gm ∧
    SliceIs cfg.E (pb m D g j - pa m D g j) (cbase m) mh (fun i o => Gc (pa m D g j + i) o) ∧
    (∀ e o, (e < pa m D g j ∨ pa m D g j + ai + bi ≤ e) → Gm e o = Gc e o) ∧
    Inv cfg.key (lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j))
      (lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j + 1)) (rowsAt cfg.E Gm (pa m D g j) (ai + bi))
      ((lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j)).drop ai)
      ((lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j + 1)).drop bi) ∧
    ai ≤ pb m D g j - pa m D g j ∧ bi ≤ pe m D g j - pb m D g j ∧
    mh.reg 10 = AeLessThan.res (ltR Gc (pb m D g j + bi) (pa m D g j + ai))

end

/-! ## Phases -/

/-- `head` `B9057+0x2d18`; `r1` `B9057+0x2dc4`, `r2` `B9057+0x3314` (after the two comparisons); `rvA`
`B9057+0x2e3c`, `rvB` `B9057+0x2ffc`, `rvC` `B9057+0x31a8` (the reversals); `cp` `B9057+0x3350` (`A` in
the cache); `oh` `B9057+0x3370`, `ih` `B9057+0x33c0`, `ir` `B9057+0x33d4` (the merge); `fin`
`B9057+0x2c68` (one run used up: the rest of the cache by `memcpy`), `cpd` `B9057+0x2cb8` (after it),
`done` `B9057+0x2cc4` (the pair merged). -/
inductive Pw
  | head | r1 | r2 | rvA | rvB | rvC | cp | oh | ih | ir | fin | cpd | done
  deriving DecidableEq, Repr

/-- The phase's registers (`x`: g, D, j, ai, bi, t). -/
def Pw.regs (m : Machine) (g D j ai bi t : Nat) : Pw → List (Nat × Word) :=
  let a := pa m D g j; let b := pb m D g j; let e := pe m D g j
  let hA := (b - a) / 2; let hB := (e - b) / 2; let hC := (e - a) / 2
  fun
  | .head => [(1, w a), (9, pmk m 24), (10, w (pn0 m D g j)), (22, w D), (27, ptr m)]
  | .r1 => [(9, pmk m 24), (18, w (24 * e)), (19, ip m a), (21, w b), (23, w a), (27, ptr m)]
  | .r2 => [(19, ip m a), (21, w b), (23, w a), (27, ptr m)]
  | .rvA => [(10, ip m (a + t) + w 11), (12, ip m (b - 1 - t) + w 12), (13, ip m (a + hA) + w 11),
      (21, w b), (23, w a)]
  | .rvB => [(1, w e), (10, w (e - a)), (11, ip m (e - 1 - t) + w 12), (12, ip m (b + t) + w 11),
      (13, ip m (b + hB) + w 11)]
  | .rvC => [(1, w e), (10, ip m (a + t) + w 11), (11, ip m (a + hC) + w 11),
      (25, ip m (e - 1 - t) + w 12), (27, ptr m)]
  | .cp => [(21, w b), (23, w a), (25, w (b - a))]
  | .oh => [(18, neg e), (21, w (b + bi)), (23, w (a + ai + bi)), (25, w (b - a)), (27, w ai)]
  | .ih => [(9, ip m (a + ai + bi + t)), (10, neg t), (18, neg e), (19, cpk m ai), (20, ip m (b + bi + t)),
      (21, w (b + bi)), (23, w (a + ai + bi)), (25, w (b - a)), (26, w (b + bi) - w e), (27, w ai)]
  | .ir => [(9, ip m (a + ai + bi + t)), (18, neg e), (19, cpk m ai), (20, ip m (b + bi + t)),
      (21, w (b + bi)), (23, w (a + ai + bi)), (24, neg t), (25, w (b - a)), (26, w (b + bi) - w e),
      (27, w ai)]
  | .fin => [(23, w (a + ai + bi)), (25, w (b - a)), (27, w ai)]
  | .cpd => [(27, ptr m)]
  | .done => [(1, w e), (27, ptr m)]

/-- The level's slots, `decimal_step` (112) and `numerator_step` (128). -/
def pwS0 (m : Machine) (g D : Nat) : List (Nat × Word) :=
  lvBase m D ++ [(112, w (lS m D g)), (128, w (lR m D g))]

/-- The pair's slots: `s7 < D` (368), `s5` (376), the pair's end (384). -/
def pwS1 (m : Machine) (g D j : Nat) : List (Nat × Word) :=
  pwS0 m g D ++ [(368, pfl m D g j), (376, w (pnn m D g j)), (384, w (pe m D g j))]

/-- The frame slots of a phase. -/
def Pw.slots (m : Machine) (g D j : Nat) : Pw → List (Nat × Word) :=
  let a := pa m D g j; let b := pb m D g j; let e := pe m D g j
  fun
  | .head => pwS0 m g D
  | .r1 => pwS1 m g D j ++ [(360, w (24 * a))]
  | .rvA => pwS1 m g D j ++ [(344, w (b - a)), (352, w (24 * e)), (360, w (24 * a))]
  | .rvB => pwS0 m g D ++ [(352, w (24 * e)), (360, w (24 * a)), (368, pfl m D g j),
      (376, w (pnn m D g j))]
  | .rvC | .done => pwS0 m g D ++ [(368, pfl m D g j), (376, w (pnn m D g j))]
  | .r2 | .cp | .oh | .ih | .ir | .fin | .cpd => pwS1 m g D j

/-- The phase's items and model facts. -/
def Pw.P (m mh : Machine) (g D j ai bi t : Nat) : Pw → Prop :=
  let a := pa m D g j; let b := pb m D g j; let e := pe m D g j
  fun
  | .head => PI m mh D g j ∧ 2 * j * g < D
  | .r1 => PI1 m mh D g j ∧ 2 * j * g < D
  | .r2 => PI2 m mh D g j ∧ 2 * j * g < D
  | .rvA => PIr m mh D g j (revAt a (b - a) t 0) ∧ 2 * j * g < D ∧ 2 * t + 2 ≤ b - a
  | .rvB => PIr m mh D g j (fun G => revAt b (e - b) t 0 (rev a (b - a) G)) ∧ 2 * j * g < D ∧
      2 * t + 2 ≤ e - b
  | .rvC => PIr m mh D g j (fun G => revAt a (e - a) t 0 (rev b (e - b) (rev a (b - a) G))) ∧
      2 * j * g < D ∧ 2 * t + 2 ≤ e - a
  | .cp => PIc m mh D g j ∧ 2 * j * g < D
  | .oh => MS m mh D g j ai bi ∧ 2 * j * g < D ∧ ai < b - a ∧ bi < e - b
  | .ih => MS m mh D g j ai (bi + t) ∧ 2 * j * g < D ∧ ai < b - a ∧ bi + t < e - b
  | .ir => MSr m mh D g j ai (bi + t) ∧ 2 * j * g < D ∧ ai < b - a ∧ bi + t < e - b
  | .fin => MS m mh D g j ai bi ∧ 2 * j * g < D ∧ (ai = b - a ∨ bi = e - b)
  | .cpd | .done => PI m mh D g (j + 1) ∧ 2 * j * g < D

/-! ## The form -/

/-- A 2-way cache-branch cut at phase `ph`. -/
def pwF (pc : Nat) (ph : Pw) : Form Machine where
  pc := pc
  nv := 6
  regs := fun m x => ph.regs m (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  facts := [preF, commonF,
    ⟨.lin, "level", fun m x _ => LvOk m (x 0) (x 1), none⟩,
    ⟨.lin, "cache", fun m x _ => lS m (x 1) (x 0) < 512, none⟩,
    ⟨.mem, "slots", fun m x mh => SlotsAre mh (frame cfg m) (ph.slots m (x 0) (x 1) (x 2)), none⟩,
    ⟨.atom, "items", fun m x mh => ph.P m mh (x 0) (x 1) (x 2) (x 3) (x 4) (x 5), none⟩]

/-- What `pwF` says, as a proposition. -/
def PwA (pc : Nat) (ph : Pw) (m mh : Machine) : Prop :=
  ∃ g D j ai bi t, Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧ LvOk m g D ∧ lS m D g < 512 ∧
    SlotsAre mh (frame cfg m) (ph.slots m g D j) ∧ ph.P m mh g D j ai bi t ∧
    RegsAre mh (ph.regs m g D j ai bi t)

theorem pwF_iff {pc : Nat} {ph : Pw} {m mh : Machine} :
    (pwF pc ph).A m mh ↔ PwA pc ph m mh := by
  simp only [Form.A, pwF, Exs, Form.body, Facts, Slots, PwA, ← regsAre_iff]
  constructor
  · rintro ⟨hpc, g, D, j, ai, bi, t, hr, -, hp, hc, hl, h5, hs, hi, -⟩
    exact ⟨g, D, j, ai, bi, t, hp, hpc, hc, hl, h5, hs, hi, hr⟩
  · rintro ⟨g, D, j, ai, bi, t, hp, hpc, hc, hl, h5, hs, hi, hr⟩
    exact ⟨hpc, g, D, j, ai, bi, t, hr, trivial, hp, hc, hl, h5, hs, hi, trivial⟩

/-! ## Budgets -/

/-- The level's end plus `2^20` per element from index `i` plus `K`. -/
def bPw (i : Machine → Machine → Nat) (K : Nat) (m mh : Machine) : Nat :=
  2 ^ 56 * (31 - Nat.log2 (slS m mh)) + 2 ^ 20 + 2 ^ 20 * (len m - i m mh) + K

/-- A register's value, a slot's value. -/
def iR (r : Nat) (_ mh : Machine) : Nat := (mh.reg (Fin.ofNat 32 r)).toNat
def iS (off : Nat) (m mh : Machine) : Nat := MergeInPlace.u64 mh (frame cfg m) off

/-- Inside the pair: from its end (slot 384 or `ra`), `2^19`, plus `2^12` per unit of `w` left. -/
def bIn (i : Machine → Machine → Nat) (wl : Machine → Machine → Nat) (K : Nat) (m mh : Machine) : Nat :=
  bPw i (2 ^ 19 + 2 ^ 12 * wl m mh + K) m mh

/-- Merge work left: the pair's end minus the destination index (`s7`) and `t` (`neg t` in `r`). -/
def wM (rt : Option Nat) (m mh : Machine) : Nat :=
  iS 384 m mh - (iR 23 m mh + match rt with | none => 0 | some r => (0 - mh.reg (Fin.ofNat 32 r)).toNat)

/-- Reversal work left: the loop's swaps left (end pointer `re` minus current `rc`, by 24) plus
`more` (the later loops' bound). -/
def wR (re rc : Nat) (more : Machine → Machine → Nat) (m mh : Machine) : Nat :=
  (mh.reg (Fin.ofNat 32 re) - mh.reg (Fin.ofNat 32 rc)).toNat / 24 + more m mh

def pwC (pc : Nat) (ph : Pw) (b : Machine → Machine → Nat) : Cut Machine :=
  ⟨pc, SF cfg, (pwF pc ph).A, fun m mh => envF cfg m mh, b⟩

def cPe4c0 : Cut Machine := pwC addr% B9057 + 0x2c68 .fin (bIn (iS 384) (fun _ _ => 0) 400)
def cPe510 : Cut Machine := pwC addr% B9057 + 0x2cb8 .cpd (bIn (iS 384) (fun _ _ => 0) 200)
def cPe51c : Cut Machine := pwC addr% B9057 + 0x2cc4 .done (bPw (iR 1) 2000)
def cPe570 : Cut Machine := pwC addr% B9057 + 0x2d18 .head (bPw (iR 1) 1000)
def cPe61c : Cut Machine := pwC addr% B9057 + 0x2dc4 .r1 (bIn (iS 384) (fun m mh => 3 * (iS 384 m mh - iR 23 m mh)) 900)
def cPe694 : Cut Machine :=
  ⟨addr% B9057 + 0x2e3c, SSw 12 12 10 11, (pwF addr% B9057 + 0x2e3c .rvA).A, fun m mh => envSw 12 12 10 11 m mh,
    bIn (iS 384) (wR 13 10 fun m mh => 2 * (iS 384 m mh - iR 23 m mh)) 300⟩
def cPe854 : Cut Machine :=
  ⟨addr% B9057 + 0x2ffc, SSw 11 12 12 11, (pwF addr% B9057 + 0x2ffc .rvB).A, fun m mh => envSw 11 12 12 11 m mh,
    bIn (iR 1) (wR 13 12 fun _ mh => (mh.reg 10).toNat) 300⟩
def cPea00 : Cut Machine :=
  ⟨addr% B9057 + 0x31a8, SSw 25 12 10 11, (pwF addr% B9057 + 0x31a8 .rvC).A, fun m mh => envSw 25 12 10 11 m mh,
    bIn (iR 1) (wR 11 10 fun _ _ => 0) 300⟩
def cPeb6c : Cut Machine := pwC addr% B9057 + 0x3314 .r2 (bIn (iS 384) (fun m mh => iS 384 m mh - iR 23 m mh) 900)
def cPeba8 : Cut Machine := pwC addr% B9057 + 0x3350 .cp (bIn (iS 384) (fun m mh => iS 384 m mh - iR 23 m mh) 800)
def cPebc8 : Cut Machine := pwC addr% B9057 + 0x3370 .oh (bIn (iS 384) (wM none) 700)
def cPec18 : Cut Machine := pwC addr% B9057 + 0x33c0 .ih (bIn (iS 384) (wM (some 10)) 600)
def cPec2c : Cut Machine :=
  ⟨addr% B9057 + 0x33d4, SEl 20 19 9, (pwF addr% B9057 + 0x33d4 .ir).A, fun m mh => envEl 20 19 9 m mh,
    bIn (iS 384) (wM (some 24)) 100⟩

end ZesuExec.Fn.SortBlock.C9057
