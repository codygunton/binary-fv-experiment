import ZesuExec.Fn.SortBlock.C10553.PwForms
import ZesuExec.Fn.SortBlock.C10553.QwRuns
import ZesuExec.Fn.SortBlock.Quad

/-!
# `sort.block.block__anon_10553`: the 4-way cache branch in the assertion form (programme plan S28)

The level of group size `g` with `decimal_step ≤ 127` and `4·decimal_step ≤ len` merges quad `j`,
ranges `A1 = 4j`, `B1 = 4j+1`, `A2 = 4j+2`, `B2 = 4j+3` of group size `g` (starts `a ≤ b ≤ c ≤ d`,
end `e`), in three stages (`block.zig`):

1. `A1 B1` into `cache[0, c-a)`: reversed (`lt(B1.last, A1.first)`, two `memcpy`), in order
   (`lt(B1.first, A1.last)` false: if also `A2 ≤ B2` and `B1 ≤ A2` the quad is skipped, else two
   `memcpy`) or `mergeInto`;
2. `A2 B2` into `cache[c-a, e-a)` alike (no skip);
3. the two halves of the cache back into `items[a, e)` alike.

A cut's form `qwF pc ph` has six logical variables: `x 0 = g`, `x 1 = D`, `x 2 = j`, and inside a
`mergeInto` `x 3 = ai`, `x 4 = bi` (elements of the two runs merged) and `x 5 = t` (elements of the
second run taken since the outer loop's head). The phase `ph` gives the registers, frame slots and
the items and cache (`Qw.P`): `QInv g j` for the items at the quad's start (`Gc`), the cache's
contents `Ch` (512 elements at `cbase`), the items `Gm` in stage 3.

Budgets: at the quad head `2^30` per element from `a`; inside the quad `2^30` per element from `e`,
`2^28` per stage left, `2^12` per element of the stage's merge left.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Inv MergeOf)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

/-! ## The quad -/

section
variable (m : Machine) (D g j : Nat)

/-- The start of range `4j + k` of group size `g` (`k = 4`: the quad's end). -/
abbrev qv (k : Nat) : Nat := lv (sS m D) (sR m D) D g (4 * j + k)
/-- `numerator` at range `4j + k`. -/
abbrev qn (k : Nat) : Nat := numAt (sR m D) D ((4 * j + k) * g)
/-- The carry of range `4j + k` (`1`: one element more than `decimal_step`). -/
abbrev qf (k : Nat) : Nat := if qn m D g j k + lR m D g < D then 0 else 1
/-- `numerator` of range `4j + 3` plus `numerator_step` (`s7`), and its no-carry flag. -/
abbrev qs7 : Nat := qn m D g j 3 + lR m D g
abbrev qfl : Word := if qs7 m D g j < D then 1 else 0

end

/-- `&items[k]` and `&cache[k]`. -/
abbrev ip (m : Machine) (k : Nat) : Word := ptr m + w (104 * k)
abbrev cp (m : Machine) (k : Nat) : Word := cbase m + w (104 * k)
/-- `items.ptr - 104`. -/
abbrev pm (m : Machine) : Word := ptr m + w (2 ^ 64 - 104)

/-! ## Items and cache -/

section
variable (m mh : Machine) (D g j : Nat)

/-- The rows of range `4j + k`. -/
abbrev qr (G : Nat → Nat → Byte) (k : Nat) : List (List Byte) :=
  rowsAt cfg.E G (qv m D g j k) (qv m D g j (k + 1) - qv m D g j k)

/-- The quad's invariant on the items `Gc`, which `mh` holds. -/
abbrev QIt (Gc : Nat → Nat → Byte) : Prop :=
  QInv cfg (G0 cfg m) (sS m D) (sR m D) D g j Gc ∧ SliceIs cfg.E (len m) (ptr m) mh Gc

/-- The cache (512 elements) holds `Ch`. -/
abbrev CacheIs (Ch : Nat → Nat → Byte) : Prop := SliceIs cfg.E 512 (cbase m) mh Ch

/-- `lt` on two elements of `G`. -/
abbrev ltR (G : Nat → Nat → Byte) (x y : Nat) : Bool := ltBy cfg.key (row cfg.E G x) (row cfg.E G y)

/-- Stage 1 done: `cache[0, c-a)` a sorted permutation of `A1 ++ B1`. -/
abbrev St1 (Gc Ch : Nat → Nat → Byte) : Prop :=
  MergeOf cfg.key (qr m D g j Gc 0) (qr m D g j Gc 1) (rowsAt cfg.E Ch 0 (qv m D g j 2 - qv m D g j 0))

/-- Stage 2 done: `cache[c-a, e-a)` a sorted permutation of `A2 ++ B2`. -/
abbrev St2 (Gc Ch : Nat → Nat → Byte) : Prop :=
  MergeOf cfg.key (qr m D g j Gc 2) (qr m D g j Gc 3)
    (rowsAt cfg.E Ch (qv m D g j 2 - qv m D g j 0) (qv m D g j 4 - qv m D g j 2))

/-- The halves of the cache after stage 2. -/
abbrev qC1 (Ch : Nat → Nat → Byte) : List (List Byte) := rowsAt cfg.E Ch 0 (qv m D g j 2 - qv m D g j 0)
abbrev qC2 (Ch : Nat → Nat → Byte) : List (List Byte) :=
  rowsAt cfg.E Ch (qv m D g j 2 - qv m D g j 0) (qv m D g j 4 - qv m D g j 2)

/-- Stage 1's `mergeInto`: `ai` of `A1` and `bi` of `B1` in `cache[0, ai+bi)`. -/
abbrev M1 (Gc Ch : Nat → Nat → Byte) (ai bi : Nat) : Prop :=
  Inv cfg.key (qr m D g j Gc 0) (qr m D g j Gc 1) (rowsAt cfg.E Ch 0 (ai + bi))
    ((qr m D g j Gc 0).drop ai) ((qr m D g j Gc 1).drop bi) ∧
  ai ≤ qv m D g j 1 - qv m D g j 0 ∧ bi ≤ qv m D g j 2 - qv m D g j 1

/-- Stage 2's `mergeInto`: into `cache[c-a, c-a+ai+bi)`. -/
abbrev M2 (Gc Ch : Nat → Nat → Byte) (ai bi : Nat) : Prop :=
  Inv cfg.key (qr m D g j Gc 2) (qr m D g j Gc 3)
    (rowsAt cfg.E Ch (qv m D g j 2 - qv m D g j 0) (ai + bi))
    ((qr m D g j Gc 2).drop ai) ((qr m D g j Gc 3).drop bi) ∧
  ai ≤ qv m D g j 3 - qv m D g j 2 ∧ bi ≤ qv m D g j 4 - qv m D g j 3

/-- Stage 3's `mergeInto`: the cache's halves into `items[a, a+ai+bi)`, the rest of the items as
at the quad's start. -/
abbrev M3 (Gc Ch Gm : Nat → Nat → Byte) (ai bi : Nat) : Prop :=
  (∀ x o, (x < qv m D g j 0 ∨ qv m D g j 0 + (ai + bi) ≤ x) → Gm x o = Gc x o) ∧
  Inv cfg.key (qC1 m D g j Ch) (qC2 m D g j Ch) (rowsAt cfg.E Gm (qv m D g j 0) (ai + bi))
    ((qC1 m D g j Ch).drop ai) ((qC2 m D g j Ch).drop bi) ∧
  ai ≤ qv m D g j 2 - qv m D g j 0 ∧ bi ≤ qv m D g j 4 - qv m D g j 2

end

/-! ## Phases -/

inductive Qw
  | head | r1 | rv1 | s1r | r2 | r3 | r4 | k1 | s1k
  | m1o | m1i | m1r | m1b | m1a | s1m
  | r5 | rv2 | s2 | r6 | k2 | m2o | m2i | m2r | m2b | m2a | s2m
  | r7 | rv3 | r8 | k3 | m3o | m3i | m3r | m3b | m3a | qd | qdm
  deriving DecidableEq, Repr

/-- The phase's registers (`x`: g, D, j, ai, bi, t). Names: `a … e` the quad's starts. -/
def Qw.regs (m : Machine) (g D j ai bi t : Nat) : Qw → List (Nat × Word) :=
  let a := qv m D g j 0; let b := qv m D g j 1; let c := qv m D g j 2
  let d := qv m D g j 3; let e := qv m D g j 4
  fun
  | .head => [(10, w (qn m D g j 0)), (14, w (lR m D g)), (15, w (lS m D g)), (20, w D), (24, w a),
      (25, pm m)]
  | .r1 => [(19, w d), (20, ip m (c - 1)), (21, w c), (22, w a), (23, w (qs7 m D g j)), (24, ip m a),
      (25, pm m), (26, w b)]
  | .rv1 => [(19, w d), (20, w (104 * (c - b))), (21, w c), (22, w a), (25, pm m), (26, w b)]
  | .s1r => [(19, w d), (21, w c), (22, w a), (25, pm m)]
  | .r2 | .r3 => [(19, w d), (20, ip m (c - 1)), (21, ip m b), (22, w a), (23, w (qs7 m D g j)),
      (25, pm m), (26, w b)]
  | .r4 => [(19, w d), (20, ip m (c - 1)), (21, ip m b), (22, w a), (23, w (qs7 m D g j)), (24, w e),
      (25, pm m), (26, w b)]
  | .k1 => [(19, w d), (20, w (104 * (b - a))), (21, ip m b), (22, w a), (24, w e), (25, pm m), (26, w b)]
  | .s1k => [(19, w d), (21, w c), (22, w a), (24, w e), (25, pm m)]
  | .m1o => [(10, w c), (12, w (ai + bi)), (19, w (b + bi)), (22, w (a + ai))]
  | .m1i | .m1r => [(19, w (b + bi)), (20, ip m (b + bi + t)), (22, ip m (a + ai)), (23, cp m (ai + bi + t)),
      (24, w t), (25, w (c - (b + bi))), (26, w (a + ai))]
  | .m1b | .m1a => [(19, w (b + bi)), (20, ip m (b + bi + t)), (21, cp m (ai + bi + t + 1)),
      (22, ip m (a + ai)), (24, w t), (25, w (c - (b + bi))), (26, w (a + ai))]
  | .s1m => [(25, pm m)]
  | .r5 => [(19, w d), (20, ip m c), (21, w c), (22, w a), (24, w e), (25, pm m)]
  | .rv2 => [(19, w d), (20, w a), (21, w (104 * (e - d))), (22, cp m (c - a)), (23, w (c - a)), (24, w e),
      (25, pm m), (26, w c)]
  | .s2 => [(20, w a), (23, w (c - a)), (24, w e), (25, pm m), (26, w c)]
  | .r6 => [(19, w d), (20, w d), (21, ip m d), (22, w a), (23, w (c - a)), (24, w e), (25, pm m), (26, w c)]
  | .k2 => [(19, w (104 * (d - c))), (20, w a), (21, ip m d), (22, cp m (c - a)), (23, w (c - a)),
      (24, w e), (25, pm m), (26, w c)]
  | .m2o => [(11, cp m (c - a)), (12, w e), (13, w (ai + bi)), (19, w (c + ai)), (20, w (d + bi))]
  | .m2i | .m2r => [(19, w (c + ai)), (20, w (d + bi)), (21, ip m (d + bi + t)), (23, ip m (c + ai)),
      (24, cp m (c - a + (ai + bi + t))), (25, w (e - (d + bi))), (26, neg t)]
  | .m2b | .m2a => [(19, w (c + ai)), (20, w (d + bi)), (21, ip m (d + bi + t)),
      (22, cp m (c - a + (ai + bi + t + 1))), (23, ip m (c + ai)), (25, w (e - (d + bi))), (26, neg t)]
  | .s2m => []
  | .r7 => [(19, w (e - c)), (20, w a), (23, w (c - a)), (24, w e), (25, pm m), (26, w c)]
  | .rv3 => [(19, ip m a), (20, w (104 * (e - c))), (21, w (104 * (c - a))), (24, w e), (25, pm m)]
  | .r8 => [(19, w (e - c)), (21, w (104 * (c - a))), (22, cp m (c - a)), (23, w (c - a)), (24, w e),
      (25, pm m)]
  | .k3 => [(19, w (e - c)), (22, cp m (c - a)), (24, w e), (25, pm m)]
  | .m3o => [(11, w (e - a)), (12, w (ai + bi)), (19, w ai), (25, w (c - a + bi))]
  | .m3i | .m3r => [(19, w ai), (20, cp m (c - a + bi + t)), (22, cp m ai), (23, ip m (a + (ai + bi + t))),
      (24, w (e - c - bi)), (25, w (c - a + bi)), (26, w t)]
  | .m3b | .m3a => [(19, w ai), (20, cp m (c - a + bi + t)), (21, ip m (a + (ai + bi + t + 1))),
      (22, cp m ai), (24, w (e - c - bi)), (25, w (c - a + bi)), (26, w t)]
  | .qd => [(24, w e), (25, pm m)]
  | .qdm => []

/-- The level's slots and the branch's: `4·decimal_step` (248), `2·decimal_step` (256),
`numerator_step` (264), `decimal_step` (280). -/
def qBase (m : Machine) (g D : Nat) : List (Nat × Word) :=
  lvSlots m D ++ [(248, w (4 * lS m D g)), (256, w (2 * lS m D g)), (264, w (lR m D g)), (280, w (lS m D g))]

/-- The quad's carries (`f2`, `f3`, `f4` at 344, 328, 320), `s7 < D` (376) and its end (408). -/
def qGeo (m : Machine) (g D j : Nat) : List (Nat × Word) :=
  [(320, w (qf m D g j 3)), (328, w (qf m D g j 2)), (344, w (qf m D g j 1)), (376, qfl m D g j),
    (408, w (qv m D g j 4))]

/-- The frame slots of a phase. -/
def Qw.slots (m : Machine) (g D j ai bi : Nat) : Qw → List (Nat × Word) :=
  let a := qv m D g j 0; let b := qv m D g j 1; let c := qv m D g j 2
  let d := qv m D g j 3; let e := qv m D g j 4
  let s1 := qBase m g D ++ qGeo m g D j ++ [(352, w (qf m D g j 0))]
  let s1a := s1 ++ [(392, w (104 * c)), (400, ip m a), (368, w (qs7 m D g j))]
  let s1b := s1a ++ [(312, w c)]
  let s1c := s1b ++ [(288, w b), (240, w c), (296, w a), (336, w d)]
  let s2a := s1 ++ [(392, ip m c), (400, ip m a), (368, w (qs7 m D g j))]
  let s2c := s2a ++ [(224, cp m (c - a)), (240, w e), (312, w c), (296, w a), (304, w (c - a)), (336, w d)]
  let s3c := qBase m g D ++ qGeo m g D j ++ [(400, ip m a), (368, w (qs7 m D g j)), (352, w (e - a)),
    (304, w (c - a))]
  fun
  | .head => qBase m g D
  | .r1 => s1 ++ [(392, w (104 * c))]
  | .rv1 | .s1r | .r5 => s1a
  | .r2 | .r3 | .r4 | .k1 | .s1k => s1b
  | .m1o | .s1m => s1c
  | .m1i | .m1r | .m1b | .m1a => s1c ++ [(304, w (ai + bi))]
  | .rv2 | .r6 | .s2 | .r7 | .rv3 | .r8 | .k3 | .qd => s2a
  | .k2 => s2a ++ [(336, w d)]
  | .m2o | .s2m => s2c
  | .m2i | .m2r | .m2b | .m2a => s2c ++ [(288, w (ai + bi))]
  | .m3o | .qdm => s3c
  | .m3i | .m3r | .m3b | .m3a => s3c ++ [(392, w (ai + bi))]

/-- The phase's items, cache and model facts. -/
def Qw.P (m mh : Machine) (g D j ai bi t : Nat) : Qw → Prop :=
  let a := qv m D g j 0; let b := qv m D g j 1; let c := qv m D g j 2
  let d := qv m D g j 3; let e := qv m D g j 4
  let IC := fun (Gc Ch : Nat → Nat → Byte) => QIt m mh D g j Gc ∧ CacheIs m mh Ch
  let S3 := fun (Gc Ch Gm : Nat → Nat → Byte) =>
    QInv cfg (G0 cfg m) (sS m D) (sR m D) D g j Gc ∧ SliceIs cfg.E (len m) (ptr m) mh Gm ∧
      CacheIs m mh Ch ∧ St1 m D g j Gc Ch ∧ St2 m D g j Gc Ch
  fun
  | .head => ∃ Gc, QIt m mh D g j Gc
  | .r1 => ∃ Gc, QIt m mh D g j Gc ∧ mh.reg 10 = BaLessThan.res (ltR Gc (c - 1) a)
  | .rv1 => ∃ Gc Ch, IC Gc Ch ∧ ltR Gc (c - 1) a = true ∧ rowsAt cfg.E Ch (c - b) (b - a) = qr m D g j Gc 0
  | .s1r | .s1k | .s1m => ∃ Gc Ch, IC Gc Ch ∧ St1 m D g j Gc Ch
  | .r2 => ∃ Gc, QIt m mh D g j Gc ∧ ltR Gc (c - 1) a = false ∧
      mh.reg 10 = BaLessThan.res (ltR Gc b (b - 1))
  | .r3 => ∃ Gc, QIt m mh D g j Gc ∧ ltR Gc (c - 1) a = false ∧ ltR Gc b (b - 1) = false ∧
      mh.reg 10 = BaLessThan.res (ltR Gc d (d - 1))
  | .r4 => ∃ Gc, QIt m mh D g j Gc ∧ ltR Gc (c - 1) a = false ∧ ltR Gc b (b - 1) = false ∧
      ltR Gc d (d - 1) = false ∧ mh.reg 10 = BaLessThan.res (ltR Gc c (c - 1))
  | .k1 => ∃ Gc Ch, IC Gc Ch ∧ ltR Gc (c - 1) a = false ∧ ltR Gc b (b - 1) = false ∧
      rowsAt cfg.E Ch 0 (b - a) = qr m D g j Gc 0
  | .m1o => ∃ Gc Ch, IC Gc Ch ∧ M1 m D g j Gc Ch ai bi ∧ ai < b - a ∧ bi < c - b
  | .m1i => ∃ Gc Ch, IC Gc Ch ∧ M1 m D g j Gc Ch ai (bi + t) ∧ ai < b - a ∧ bi + t < c - b
  | .m1r => ∃ Gc Ch, IC Gc Ch ∧ M1 m D g j Gc Ch ai (bi + t) ∧ ai < b - a ∧ bi + t < c - b ∧
      mh.reg 10 = BaLessThan.res (ltR Gc (b + bi + t) (a + ai))
  | .m1b => ∃ Gc Ch, IC Gc Ch ∧ M1 m D g j Gc Ch ai (bi + t + 1) ∧ ai < b - a
  | .m1a => ∃ Gc Ch, IC Gc Ch ∧ M1 m D g j Gc Ch (ai + 1) (bi + t) ∧ bi + t < c - b
  | .r5 => ∃ Gc Ch, IC Gc Ch ∧ St1 m D g j Gc Ch ∧ mh.reg 10 = BaLessThan.res (ltR Gc (e - 1) c)
  | .rv2 => ∃ Gc Ch, IC Gc Ch ∧ St1 m D g j Gc Ch ∧ ltR Gc (e - 1) c = true ∧
      rowsAt cfg.E Ch (c - a + (e - d)) (d - c) = qr m D g j Gc 2
  | .s2 | .s2m => ∃ Gc Ch, IC Gc Ch ∧ St1 m D g j Gc Ch ∧ St2 m D g j Gc Ch
  | .r6 => ∃ Gc Ch, IC Gc Ch ∧ St1 m D g j Gc Ch ∧ ltR Gc (e - 1) c = false ∧
      mh.reg 10 = BaLessThan.res (ltR Gc d (d - 1))
  | .k2 => ∃ Gc Ch, IC Gc Ch ∧ St1 m D g j Gc Ch ∧ ltR Gc (e - 1) c = false ∧ ltR Gc d (d - 1) = false ∧
      rowsAt cfg.E Ch (c - a) (d - c) = qr m D g j Gc 2
  | .m2o => ∃ Gc Ch, IC Gc Ch ∧ St1 m D g j Gc Ch ∧ M2 m D g j Gc Ch ai bi ∧ ai < d - c ∧ bi < e - d
  | .m2i => ∃ Gc Ch, IC Gc Ch ∧ St1 m D g j Gc Ch ∧ M2 m D g j Gc Ch ai (bi + t) ∧ ai < d - c ∧
      bi + t < e - d
  | .m2r => ∃ Gc Ch, IC Gc Ch ∧ St1 m D g j Gc Ch ∧ M2 m D g j Gc Ch ai (bi + t) ∧ ai < d - c ∧
      bi + t < e - d ∧ mh.reg 10 = BaLessThan.res (ltR Gc (d + bi + t) (c + ai))
  | .m2b => ∃ Gc Ch, IC Gc Ch ∧ St1 m D g j Gc Ch ∧ M2 m D g j Gc Ch ai (bi + t + 1) ∧ ai < d - c
  | .m2a => ∃ Gc Ch, IC Gc Ch ∧ St1 m D g j Gc Ch ∧ M2 m D g j Gc Ch (ai + 1) (bi + t) ∧ bi + t < e - d
  | .r7 => ∃ Gc Ch, IC Gc Ch ∧ St1 m D g j Gc Ch ∧ St2 m D g j Gc Ch ∧
      mh.reg 10 = BaLessThan.res (ltR Ch (e - a - 1) 0)
  | .rv3 => ∃ Gc Ch Gm, S3 Gc Ch Gm ∧ ltR Ch (e - a - 1) 0 = true ∧
      (∀ x o, (x < a + (e - c) ∨ e ≤ x) → Gm x o = Gc x o) ∧
      rowsAt cfg.E Gm (a + (e - c)) (c - a) = qC1 m D g j Ch
  | .r8 => ∃ Gc Ch, IC Gc Ch ∧ St1 m D g j Gc Ch ∧ St2 m D g j Gc Ch ∧ ltR Ch (e - a - 1) 0 = false ∧
      mh.reg 10 = BaLessThan.res (ltR Ch (c - a) (c - a - 1))
  | .k3 => ∃ Gc Ch Gm, S3 Gc Ch Gm ∧ ltR Ch (e - a - 1) 0 = false ∧ ltR Ch (c - a) (c - a - 1) = false ∧
      (∀ x o, (x < a ∨ c ≤ x) → Gm x o = Gc x o) ∧ rowsAt cfg.E Gm a (c - a) = qC1 m D g j Ch
  | .m3o => ∃ Gc Ch Gm, S3 Gc Ch Gm ∧ M3 m D g j Gc Ch Gm ai bi ∧ ai < c - a ∧ bi < e - c
  | .m3i => ∃ Gc Ch Gm, S3 Gc Ch Gm ∧ M3 m D g j Gc Ch Gm ai (bi + t) ∧ ai < c - a ∧ bi + t < e - c
  | .m3r => ∃ Gc Ch Gm, S3 Gc Ch Gm ∧ M3 m D g j Gc Ch Gm ai (bi + t) ∧ ai < c - a ∧ bi + t < e - c ∧
      mh.reg 10 = BaLessThan.res (ltR Ch (c - a + (bi + t)) ai)
  | .m3b => ∃ Gc Ch Gm, S3 Gc Ch Gm ∧ M3 m D g j Gc Ch Gm ai (bi + t + 1) ∧ ai < c - a
  | .m3a => ∃ Gc Ch Gm, S3 Gc Ch Gm ∧ M3 m D g j Gc Ch Gm (ai + 1) (bi + t) ∧ bi + t < e - c
  | .qd | .qdm => ∃ Gc, QInv cfg (G0 cfg m) (sS m D) (sR m D) D g (j + 1) Gc ∧
      SliceIs cfg.E (len m) (ptr m) mh Gc

/-! ## The form -/

/-- The 4-way level: `decimal_step ≤ 127`, `4·decimal_step ≤ len`. -/
def QwOk (m : Machine) (g D : Nat) : Prop := lS m D g < 128 ∧ 4 * lS m D g ≤ len m

/-- A 4-way cache-branch cut at phase `ph`. -/
def qwF (pc : Nat) (ph : Qw) : Form Machine where
  pc := pc
  nv := 6
  regs := fun m x => pwBase m ++ ph.regs m (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  facts := [preF, commonF,
    ⟨.lin, "level", fun m x _ => LvOk m (x 0) (x 1), none⟩,
    ⟨.lin, "four", fun m x _ => QwOk m (x 0) (x 1) ∧ 4 * x 2 * x 0 < x 1, none⟩,
    ⟨.mem, "slots", fun m x mh => SlotsAre mh (frame cfg m) (ph.slots m (x 0) (x 1) (x 2) (x 3) (x 4)), none⟩,
    ⟨.atom, "items", fun m x mh => ph.P m mh (x 0) (x 1) (x 2) (x 3) (x 4) (x 5), none⟩]

/-- What `qwF` says, as a proposition. -/
def QwA (pc : Nat) (ph : Qw) (m mh : Machine) : Prop :=
  ∃ g D j ai bi t, Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧ LvOk m g D ∧
    (QwOk m g D ∧ 4 * j * g < D) ∧ SlotsAre mh (frame cfg m) (ph.slots m g D j ai bi) ∧
    ph.P m mh g D j ai bi t ∧ RegsAre mh (pwBase m) ∧ RegsAre mh (ph.regs m g D j ai bi t)

theorem qwF_iff {pc : Nat} {ph : Qw} {m mh : Machine} :
    (qwF pc ph).A m mh ↔ QwA pc ph m mh := by
  simp only [Form.A, qwF, Exs, Form.body, Facts, Slots, QwA, ← regsAre_iff, regsAre_append]
  constructor
  · rintro ⟨hpc, g, D, j, ai, bi, t, ⟨hr1, hr2⟩, -, hp, hc, hl, h4, hs, hi, -⟩
    exact ⟨g, D, j, ai, bi, t, hp, hpc, hc, hl, h4, hs, hi, hr1, hr2⟩
  · rintro ⟨g, D, j, ai, bi, t, hp, hpc, hc, hl, h4, hs, hi, hr1, hr2⟩
    exact ⟨hpc, g, D, j, ai, bi, t, ⟨hr1, hr2⟩, trivial, hp, hc, hl, h4, hs, hi, trivial⟩

/-! ## Budgets -/

/-- The quad head: the level's end plus `2^30` per element from the quad's start (register 24). -/
def bQh (K : Nat) (m mh : Machine) : Nat :=
  2 ^ 56 * (31 - Nat.log2 (slS m mh)) + 2 ^ 20 + 2 ^ 30 * (len m - (mh.reg 24).toNat) + K

/-- Inside the quad: `2^30` per element from its end (slot 408), `2^28` per stage left (`W`),
`2^12` per element of the stage's merge left (`pr`: elements done). -/
def bQ (W : Nat) (pr : Machine → Machine → Nat) (K : Nat) (m mh : Machine) : Nat :=
  2 ^ 56 * (31 - Nat.log2 (slS m mh)) + 2 ^ 20 +
    2 ^ 30 * (len m - MergeInPlace.u64 mh (frame cfg m) 408) + 2 ^ 28 * W + 2 ^ 12 * (512 - pr m mh) + K

/-- Merge progress: none; a register; a slot plus a register (or minus it) plus `k`. -/
def prZ (_ _ : Machine) : Nat := 0
def prR (r : Nat) (_ mh : Machine) : Nat := (mh.reg (Fin.ofNat 32 r)).toNat
def prSR (off r k : Nat) (m mh : Machine) : Nat :=
  MergeInPlace.u64 mh (frame cfg m) off + (mh.reg (Fin.ofNat 32 r)).toNat + k
def prSN (off r k : Nat) (m mh : Machine) : Nat :=
  MergeInPlace.u64 mh (frame cfg m) off + (0 - mh.reg (Fin.ofNat 32 r)).toNat + k

/-- A 4-way cut. -/
def qwC (pc : Nat) (ph : Qw) (b : Machine → Machine → Nat) : Cut Machine :=
  ⟨pc, SF cfg, (qwF pc ph).A, fun m mh => envF cfg m mh, b⟩

def cq913c : Cut Machine := qwC addr% B10553 + 0x226c .head (bQh (2 ^ 20))
def cq922c : Cut Machine := qwC addr% B10553 + 0x235c .r1 (bQ 3 prZ 5000)
def cq9278 : Cut Machine := qwC addr% B10553 + 0x23a8 .rv1 (bQ 3 prZ 4000)
def cq9298 : Cut Machine := qwC addr% B10553 + 0x23c8 .s1r (bQ 2 prZ 5000)
def cq92cc : Cut Machine := qwC addr% B10553 + 0x23fc .r2 (bQ 3 prZ 4500)
def cq933c : Cut Machine := qwC addr% B10553 + 0x246c .m1o (bQ 3 (prR 12) 3400)
def cq9378 : Cut Machine := qwC addr% B10553 + 0x24a8 .m1i (bQ 3 (prSR 304 24 0) 2900)
def cq9388 : Cut Machine := qwC addr% B10553 + 0x24b8 .m1r (bQ 3 (prSR 304 24 0) 2400)
def cq93a8 : Cut Machine := qwC addr% B10553 + 0x24d8 .m1b (bQ 3 (prSR 304 24 1) 3000)
def cq93cc : Cut Machine := qwC addr% B10553 + 0x24fc .m1a (bQ 3 (prSR 304 24 1) 3500)
def cq9420 : Cut Machine := qwC addr% B10553 + 0x2550 .r3 (bQ 3 prZ 4000)
def cq9450 : Cut Machine := qwC addr% B10553 + 0x2580 .r4 (bQ 3 prZ 3500)
def cq9484 : Cut Machine := qwC addr% B10553 + 0x25b4 .k1 (bQ 3 prZ 3000)
def cq94b8 : Cut Machine := qwC addr% B10553 + 0x25e8 .s1k (bQ 2 prZ 5000)
def cq94f0 : Cut Machine := qwC addr% B10553 + 0x2620 .s1m (bQ 2 prZ 5000)
def cq9544 : Cut Machine := qwC addr% B10553 + 0x2674 .r5 (bQ 2 prZ 4500)
def cq9598 : Cut Machine := qwC addr% B10553 + 0x26c8 .rv2 (bQ 2 prZ 4000)
def cq95d0 : Cut Machine := qwC addr% B10553 + 0x2700 .r6 (bQ 2 prZ 4000)
def cq96a0 : Cut Machine := qwC addr% B10553 + 0x27d0 .m2o (bQ 2 (prR 13) 3400)
def cq96cc : Cut Machine := qwC addr% B10553 + 0x27fc .m2i (bQ 2 (prSN 288 26 0) 2900)
def cq96dc : Cut Machine := qwC addr% B10553 + 0x280c .m2r (bQ 2 (prSN 288 26 0) 2400)
def cq96fc : Cut Machine := qwC addr% B10553 + 0x282c .m2b (bQ 2 (prSN 288 26 1) 3000)
def cq9724 : Cut Machine := qwC addr% B10553 + 0x2854 .m2a (bQ 2 (prSN 288 26 1) 3500)
def cq97ac : Cut Machine := qwC addr% B10553 + 0x28dc .k2 (bQ 2 prZ 3000)
def cq97d0 : Cut Machine := qwC addr% B10553 + 0x2900 .s2 (bQ 1 prZ 5000)
def cq97fc : Cut Machine := qwC addr% B10553 + 0x292c .s2m (bQ 1 prZ 5000)
def cq9868 : Cut Machine := qwC addr% B10553 + 0x2998 .r7 (bQ 1 prZ 4500)
def cq98a0 : Cut Machine := qwC addr% B10553 + 0x29d0 .rv3 (bQ 1 prZ 4000)
def cq98dc : Cut Machine := qwC addr% B10553 + 0x2a0c .r8 (bQ 1 prZ 4000)
def cq9954 : Cut Machine := qwC addr% B10553 + 0x2a84 .m3o (bQ 1 (prR 12) 3400)
def cq9998 : Cut Machine := qwC addr% B10553 + 0x2ac8 .m3i (bQ 1 (prSR 392 26 0) 2900)
def cq99a8 : Cut Machine := qwC addr% B10553 + 0x2ad8 .m3r (bQ 1 (prSR 392 26 0) 2400)
def cq99c8 : Cut Machine := qwC addr% B10553 + 0x2af8 .m3b (bQ 1 (prSR 392 26 1) 3000)
def cq99ec : Cut Machine := qwC addr% B10553 + 0x2b1c .m3a (bQ 1 (prSR 392 26 1) 3500)
def cq9a50 : Cut Machine := qwC addr% B10553 + 0x2b80 .k3 (bQ 1 prZ 3000)
def cq9a6c : Cut Machine := qwC addr% B10553 + 0x2b9c .qd (bQ 0 prZ 5000)
def cq9a98 : Cut Machine := qwC addr% B10553 + 0x2bc8 .qdm (bQ 0 prZ 5000)

end ZesuExec.Fn.SortBlock.C10553
