import ZesuExec.Fn.SortBlock.C9057.PwForms
import ZesuExec.Fn.SortBlock.C9057.QwRuns
import ZesuExec.Fn.SortBlock.C10553.QwForms

/-!
# `sort.block.block__anon_9057`: the 4-way cache branch in the assertion form (programme plan S28)

The branch of `C10553/QwForms.lean` (the level of group size `g` with `decimal_step ≤ 127` and
`4·decimal_step ≤ len`: quad `j`, ranges `A1 B1 A2 B2` with starts `a ≤ b ≤ c ≤ d`, end `e`,
10553's `qv`, `qn`, `qf`, `qs7`, `qfl`, `QwOk`, which name no copy data; three stages: `A1 B1`
into `cache[0, c-a)`, `A2 B2` into `cache[c-a, e-a)`, the halves back into `items[a, e)`) with
this copy's registers and slots. The differences: `mergeInto` copies an element by three
`ld`/`sd` pairs (no `memcpy` per element: the phases `m1r`, `m2r`, `m3r` after the comparator
start in `SEl`), and the cuts fall elsewhere (`s2k` after stage 2 in order, no element-copy
returns).

Logical variables: `x 0 = g`, `x 1 = D`, `x 2 = j`, `x 3 = ai`, `x 4 = bi`, `x 5 = t` (as 10553).

Budgets: the head `2^20` per element from the quad's start; inside the quad `2^20` per element
from its end (register `s9` or slot 312), `2^22` per stage left, `2^12` per element of the stage's
merge left (of 512).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Inv MergeOf)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR qv qn qf qs7 qfl QwOk neg)

/-! ## Items and cache -/

section
variable (m mh : Machine) (D g j : Nat)

/-- The rows of range `4j + k`. -/
abbrev qr (G : Nat → Nat → Byte) (k : Nat) : List (List Byte) :=
  rowsAt cfg.E G (qv m D g j k) (qv m D g j (k + 1) - qv m D g j k)

/-- The quad's invariant on the items `Gc`, which `mh` holds. -/
abbrev QIt (Gc : Nat → Nat → Byte) : Prop :=
  QInv cfg (G0 cfg m) (len m / D) (len m % D) D g j Gc ∧ SliceIs cfg.E (len m) (ptr m) mh Gc

/-- The cache (512 elements) holds `Ch`. -/
abbrev CacheIs (Ch : Nat → Nat → Byte) : Prop := SliceIs cfg.E 512 (cbase m) mh Ch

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

/-- The cuts in order: `head` `B9057+0x1afc`; stage 1: `r1` `B9057+0x1c08`, `rv1` `B9057+0x1c70`, `s1r`
`B9057+0x1c98`, `r2` `B9057+0x1cd4`, `r3` `B9057+0x1e14`, `r4` `B9057+0x1e50`, `k1` `B9057+0x1e98`, `s1k`
`B9057+0x1ed0`, `m1o` `B9057+0x1d2c`, `m1i` `B9057+0x1d7c`, `m1r` `B9057+0x1d8c`, `s1m` `B9057+0x1f00`;
stage 2: `r5` `B9057+0x1f74`, `rv2` `B9057+0x1fcc`, `s2` `B9057+0x1fec`, `r6` `B9057+0x2030`, `k2`
`B9057+0x2214`, `s2k` `B9057+0x2234`, `m2o` `B9057+0x20f0`, `m2i` `B9057+0x2138`, `m2r` `B9057+0x2148`,
`s2m` `B9057+0x227c`; stage 3: `r7` `B9057+0x22f0`, `rv3` `B9057+0x1a98`, `r8` `B9057+0x2324`, `k3`
`B9057+0x246c`, `m3o` `B9057+0x2390`, `m3i` `B9057+0x23d4`, `m3r` `B9057+0x23e4`; the quad merged: `qd`
`B9057+0x1ab8`, `qdm` `B9057+0x24b0`. -/
inductive Qw
  | head | r1 | rv1 | s1r | r2 | r3 | r4 | k1 | s1k | m1o | m1i | m1r | s1m
  | r5 | rv2 | s2 | r6 | k2 | s2k | m2o | m2i | m2r | s2m
  | r7 | rv3 | r8 | k3 | m3o | m3i | m3r | qd | qdm
  deriving DecidableEq, Repr

/-- The phase's registers (`x`: g, D, j, ai, bi, t). -/
def Qw.regs (m : Machine) (g D j ai bi t : Nat) : Qw → List (Nat × Word) :=
  let a := qv m D g j 0; let b := qv m D g j 1; let c := qv m D g j 2
  let d := qv m D g j 3; let e := qv m D g j 4
  fun
  | .head => [(10, w (qn m D g j 0)), (22, w D), (24, w (lS m D g)), (25, w a)]
  | .r1 => [(9, ip m a), (18, w c), (19, pmk m 24), (20, ip m (c - 1)), (21, w (qs7 m D g j)), (22, w b),
      (23, qfl m D g j), (24, ptr m), (25, w e), (26, w a), (27, w d)]
  | .rv1 => [(18, w c), (20, w (24 * (c - b))), (22, w b), (23, qfl m D g j), (24, ptr m), (25, w e),
      (26, w a), (27, w d)]
  | .s1r => [(18, w c), (23, qfl m D g j), (24, ptr m), (25, w e), (26, w a), (27, w d)]
  | .r2 => [(9, ip m b), (19, pmk m 24), (20, ip m (c - 1)), (21, w (qs7 m D g j)), (22, w b),
      (23, qfl m D g j), (24, ptr m), (25, w e), (27, w d)]
  | .r3 => [(9, ip m b), (20, ip m (c - 1)), (21, w (qs7 m D g j)), (22, w b), (23, qfl m D g j),
      (25, w e), (27, w d)]
  | .r4 => [(9, ip m b), (18, w (len m)), (19, w (24 * c)), (21, w (qs7 m D g j)), (22, w b),
      (23, qfl m D g j), (25, w e), (27, w d)]
  | .k1 => [(9, ip m b), (19, w (24 * c)), (21, w (24 * (b - a))), (22, w b), (23, qfl m D g j),
      (25, w e), (26, w a), (27, w d)]
  | .s1k => [(18, w c), (19, w (24 * c)), (23, qfl m D g j), (25, w e), (26, w a), (27, w d)]
  | .m1o => [(9, w (b + bi)), (18, w (ai + bi)), (22, w b), (25, w c), (26, w (a + ai)), (27, w d)]
  | .m1i | .m1r => [(9, w (b + bi)), (18, w (ai + bi)), (19, cpk m (ai + bi + t)), (20, ip m (b + bi + t)),
      (21, ip m (a + ai)), (22, w b), (23, w (c - (b + bi))), (24, w t), (25, w c), (26, w (a + ai)),
      (27, w d)]
  | .s1m => [(27, w d)]
  | .r5 => [(18, w c), (20, pmk m 24), (21, ip m c), (23, qfl m D g j), (24, ptr m), (25, w e), (26, w a),
      (27, w d)]
  | .rv2 => [(9, w (24 * (e - d))), (18, w c), (19, w (c - a)), (21, ip m c), (22, cpk m (c - a)),
      (23, qfl m D g j), (24, ptr m), (25, w e), (26, w a), (27, w d)]
  | .s2 => [(18, w c), (19, w (c - a)), (21, ip m c), (23, qfl m D g j), (25, w e), (26, w a)]
  | .r6 => [(18, w c), (19, w (c - a)), (21, ip m d), (25, w e), (26, w a), (27, w d)]
  | .k2 => [(18, w c), (19, w (c - a)), (20, ip m c), (21, ip m d), (22, cpk m (c - a)),
      (23, w (24 * (d - c))), (25, w e), (26, w a), (27, w d)]
  | .s2k => [(18, w c), (19, w (c - a)), (20, ip m c), (25, w e), (26, w a)]
  | .m2o => [(14, cpk m (c - a)), (15, w e), (18, w (c + ai)), (19, w (c - a)), (23, w (ai + bi)),
      (26, w (d + bi)), (27, w d)]
  | .m2i | .m2r => [(9, neg t), (18, w (c + ai)), (19, w (c - a)), (20, cpk m (c - a + (ai + bi + t))),
      (21, ip m (d + bi + t)), (22, ip m (c + ai)), (23, w (ai + bi)), (24, w (e - (d + bi))),
      (25, cpk m (c - a)), (26, w (d + bi)), (27, w d)]
  | .s2m => [(19, w (c - a)), (20, ip m c)]
  | .r7 => [(9, w (e - c)), (19, w (c - a)), (20, ip m c), (23, qfl m D g j), (25, w e), (27, ip m a)]
  | .rv3 => [(20, w (24 * (e - c))), (21, w (24 * (c - a))), (23, qfl m D g j), (25, w e), (27, ip m a)]
  | .r8 => [(9, w (e - c)), (19, w (c - a)), (20, ip m c), (21, cpk m (c - a)), (22, w (24 * (c - a))),
      (23, qfl m D g j), (25, w e), (27, ip m a)]
  | .k3 => [(9, w (e - c)), (20, ip m c), (21, cpk m (c - a)), (23, qfl m D g j), (25, w e)]
  | .m3o => [(9, w (c - a + bi)), (18, w ai), (19, w (c - a)), (22, w (e - a)), (23, w (ai + bi)),
      (27, ip m a)]
  | .m3i | .m3r => [(9, w (c - a + bi)), (18, w ai), (19, w (c - a)), (20, cpk m (c - a + (bi + t))),
      (21, cpk m ai), (22, w (e - a)), (23, w (ai + bi)), (24, w t), (25, w (e - c - bi)),
      (26, ip m (a + (ai + bi + t))), (27, ip m a)]
  | .qd => [(23, qfl m D g j), (25, w e)]
  | .qdm => [(18, w (len m))]

/-- The level's slots and the branch's: `4·decimal_step` (288), `2·decimal_step` (296). -/
def qB (m : Machine) (g D : Nat) : List (Nat × Word) :=
  pwS0 m g D ++ [(288, w (4 * lS m D g)), (296, w (2 * lS m D g))]

/-- The quad's carries (`f3`, `f2`, `f1`, `f0` at 320, 328, 344, 352), `s5` (360), `s7` (368). -/
def qG (m : Machine) (g D j : Nat) : List (Nat × Word) :=
  qB m g D ++ [(320, w (qf m D g j 3)), (328, w (qf m D g j 2)), (344, w (qf m D g j 1)),
    (352, w (qf m D g j 0))]

/-- The frame slots of a phase. -/
def Qw.slots (m : Machine) (g D j : Nat) : Qw → List (Nat × Word) :=
  let a := qv m D g j 0; let c := qv m D g j 2; let e := qv m D g j 4
  let s0 := qG m g D j ++ [(360, w (qs7 m D g j)), (368, qfl m D g j)]
  let s1 := s0 ++ [(376, w (24 * c)), (384, ip m a)]
  let s1c := s0 ++ [(376, ip m c), (384, ip m a)]
  let s2 := s1 ++ [(304, w c), (336, w a)]
  fun
  | .head => qB m g D
  | .r1 => qG m g D j ++ [(376, w (24 * c))]
  | .rv1 | .s1r | .r5 | .rv2 | .s2 => s1
  | .r2 | .r3 | .r4 | .k1 | .s1k => s2
  | .m1o | .m1i | .m1r | .s1m => s2 ++ [(312, w e)]
  | .r6 | .k2 | .s2k => s1c
  | .m2o | .m2i | .m2r | .s2m => s1c ++ [(280, w e), (304, w c), (312, w e), (336, w a)]
  | .r7 | .rv3 | .r8 | .k3 | .qd => s0
  | .m3o | .m3i | .m3r | .qdm => s0 ++ [(312, w e)]

/-- The phase's items, cache and model facts. -/
def Qw.P (m mh : Machine) (g D j ai bi t : Nat) : Qw → Prop :=
  let a := qv m D g j 0; let b := qv m D g j 1; let c := qv m D g j 2
  let d := qv m D g j 3; let e := qv m D g j 4
  let IC := fun (Gc Ch : Nat → Nat → Byte) => QIt m mh D g j Gc ∧ CacheIs m mh Ch
  let S3 := fun (Gc Ch Gm : Nat → Nat → Byte) =>
    QInv cfg (G0 cfg m) (len m / D) (len m % D) D g j Gc ∧ SliceIs cfg.E (len m) (ptr m) mh Gm ∧
      CacheIs m mh Ch ∧ St1 m D g j Gc Ch ∧ St2 m D g j Gc Ch
  fun
  | .head => ∃ Gc, QIt m mh D g j Gc
  | .r1 => ∃ Gc, QIt m mh D g j Gc ∧ mh.reg 10 = AeLessThan.res (ltR Gc (c - 1) a)
  | .rv1 => ∃ Gc Ch, IC Gc Ch ∧ ltR Gc (c - 1) a = true ∧ rowsAt cfg.E Ch (c - b) (b - a) = qr m D g j Gc 0
  | .s1r | .s1k | .s1m => ∃ Gc Ch, IC Gc Ch ∧ St1 m D g j Gc Ch
  | .r2 => ∃ Gc, QIt m mh D g j Gc ∧ ltR Gc (c - 1) a = false ∧
      mh.reg 10 = AeLessThan.res (ltR Gc b (b - 1))
  | .r3 => ∃ Gc, QIt m mh D g j Gc ∧ ltR Gc (c - 1) a = false ∧ ltR Gc b (b - 1) = false ∧
      mh.reg 10 = AeLessThan.res (ltR Gc d (d - 1))
  | .r4 => ∃ Gc, QIt m mh D g j Gc ∧ ltR Gc (c - 1) a = false ∧ ltR Gc b (b - 1) = false ∧
      ltR Gc d (d - 1) = false ∧ mh.reg 10 = AeLessThan.res (ltR Gc c (c - 1))
  | .k1 => ∃ Gc Ch, IC Gc Ch ∧ ltR Gc (c - 1) a = false ∧ ltR Gc b (b - 1) = false ∧
      rowsAt cfg.E Ch 0 (b - a) = qr m D g j Gc 0
  | .m1o => ∃ Gc Ch, IC Gc Ch ∧ M1 m D g j Gc Ch ai bi ∧ ai < b - a ∧ bi < c - b
  | .m1i => ∃ Gc Ch, IC Gc Ch ∧ M1 m D g j Gc Ch ai (bi + t) ∧ ai < b - a ∧ bi + t < c - b
  | .m1r => ∃ Gc Ch, IC Gc Ch ∧ M1 m D g j Gc Ch ai (bi + t) ∧ ai < b - a ∧ bi + t < c - b ∧
      mh.reg 10 = AeLessThan.res (ltR Gc (b + bi + t) (a + ai))
  | .r5 => ∃ Gc Ch, IC Gc Ch ∧ St1 m D g j Gc Ch ∧ mh.reg 10 = AeLessThan.res (ltR Gc (e - 1) c)
  | .rv2 => ∃ Gc Ch, IC Gc Ch ∧ St1 m D g j Gc Ch ∧ ltR Gc (e - 1) c = true ∧
      rowsAt cfg.E Ch (c - a + (e - d)) (d - c) = qr m D g j Gc 2
  | .s2 | .s2k | .s2m => ∃ Gc Ch, IC Gc Ch ∧ St1 m D g j Gc Ch ∧ St2 m D g j Gc Ch
  | .r6 => ∃ Gc Ch, IC Gc Ch ∧ St1 m D g j Gc Ch ∧ ltR Gc (e - 1) c = false ∧
      mh.reg 10 = AeLessThan.res (ltR Gc d (d - 1))
  | .k2 => ∃ Gc Ch, IC Gc Ch ∧ St1 m D g j Gc Ch ∧ ltR Gc (e - 1) c = false ∧ ltR Gc d (d - 1) = false ∧
      rowsAt cfg.E Ch (c - a) (d - c) = qr m D g j Gc 2
  | .m2o => ∃ Gc Ch, IC Gc Ch ∧ St1 m D g j Gc Ch ∧ M2 m D g j Gc Ch ai bi ∧ ai < d - c ∧ bi < e - d
  | .m2i => ∃ Gc Ch, IC Gc Ch ∧ St1 m D g j Gc Ch ∧ M2 m D g j Gc Ch ai (bi + t) ∧ ai < d - c ∧
      bi + t < e - d
  | .m2r => ∃ Gc Ch, IC Gc Ch ∧ St1 m D g j Gc Ch ∧ M2 m D g j Gc Ch ai (bi + t) ∧ ai < d - c ∧
      bi + t < e - d ∧ mh.reg 10 = AeLessThan.res (ltR Gc (d + bi + t) (c + ai))
  | .r7 => ∃ Gc Ch, IC Gc Ch ∧ St1 m D g j Gc Ch ∧ St2 m D g j Gc Ch ∧
      mh.reg 10 = AeLessThan.res (ltR Ch (e - a - 1) 0)
  | .rv3 => ∃ Gc Ch Gm, S3 Gc Ch Gm ∧ ltR Ch (e - a - 1) 0 = true ∧
      (∀ x o, (x < a + (e - c) ∨ e ≤ x) → Gm x o = Gc x o) ∧
      rowsAt cfg.E Gm (a + (e - c)) (c - a) = qC1 m D g j Ch
  | .r8 => ∃ Gc Ch, IC Gc Ch ∧ St1 m D g j Gc Ch ∧ St2 m D g j Gc Ch ∧ ltR Ch (e - a - 1) 0 = false ∧
      mh.reg 10 = AeLessThan.res (ltR Ch (c - a) (c - a - 1))
  | .k3 => ∃ Gc Ch Gm, S3 Gc Ch Gm ∧ ltR Ch (e - a - 1) 0 = false ∧ ltR Ch (c - a) (c - a - 1) = false ∧
      (∀ x o, (x < a ∨ c ≤ x) → Gm x o = Gc x o) ∧ rowsAt cfg.E Gm a (c - a) = qC1 m D g j Ch
  | .m3o => ∃ Gc Ch Gm, S3 Gc Ch Gm ∧ M3 m D g j Gc Ch Gm ai bi ∧ ai < c - a ∧ bi < e - c
  | .m3i => ∃ Gc Ch Gm, S3 Gc Ch Gm ∧ M3 m D g j Gc Ch Gm ai (bi + t) ∧ ai < c - a ∧ bi + t < e - c
  | .m3r => ∃ Gc Ch Gm, S3 Gc Ch Gm ∧ M3 m D g j Gc Ch Gm ai (bi + t) ∧ ai < c - a ∧ bi + t < e - c ∧
      mh.reg 10 = AeLessThan.res (ltR Ch (c - a + (bi + t)) ai)
  | .qd | .qdm => ∃ Gc, QInv cfg (G0 cfg m) (len m / D) (len m % D) D g (j + 1) Gc ∧
      SliceIs cfg.E (len m) (ptr m) mh Gc

/-! ## The form -/

/-- A 4-way cache-branch cut at phase `ph`. -/
def qwF (pc : Nat) (ph : Qw) : Form Machine where
  pc := pc
  nv := 6
  regs := fun m x => ph.regs m (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  facts := [preF, commonF,
    ⟨.lin, "level", fun m x _ => LvOk m (x 0) (x 1), none⟩,
    ⟨.lin, "four", fun m x _ => QwOk m (x 0) (x 1) ∧ 4 * x 2 * x 0 < x 1, none⟩,
    ⟨.mem, "slots", fun m x mh => SlotsAre mh (frame cfg m) (ph.slots m (x 0) (x 1) (x 2)), none⟩,
    ⟨.atom, "items", fun m x mh => ph.P m mh (x 0) (x 1) (x 2) (x 3) (x 4) (x 5), none⟩]

/-- What `qwF` says, as a proposition. -/
def QwA (pc : Nat) (ph : Qw) (m mh : Machine) : Prop :=
  ∃ g D j ai bi t, Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧ LvOk m g D ∧
    (QwOk m g D ∧ 4 * j * g < D) ∧ SlotsAre mh (frame cfg m) (ph.slots m g D j) ∧
    ph.P m mh g D j ai bi t ∧ RegsAre mh (ph.regs m g D j ai bi t)

theorem qwF_iff {pc : Nat} {ph : Qw} {m mh : Machine} :
    (qwF pc ph).A m mh ↔ QwA pc ph m mh := by
  simp only [Form.A, qwF, Exs, Form.body, Facts, Slots, QwA, ← regsAre_iff]
  constructor
  · rintro ⟨hpc, g, D, j, ai, bi, t, hr, -, hp, hc, hl, h4, hs, hi, -⟩
    exact ⟨g, D, j, ai, bi, t, hp, hpc, hc, hl, h4, hs, hi, hr⟩
  · rintro ⟨g, D, j, ai, bi, t, hp, hpc, hc, hl, h4, hs, hi, hr⟩
    exact ⟨hpc, g, D, j, ai, bi, t, hr, trivial, hp, hc, hl, h4, hs, hi, trivial⟩

/-! ## Budgets -/

/-- The quad head: the level's end plus `2^20` per element from the quad's start (`s9`). -/
def bQh (K : Nat) (m mh : Machine) : Nat :=
  2 ^ 56 * (31 - Nat.log2 (slS m mh)) + 2 ^ 20 + 2 ^ 20 * (len m - iR 25 m mh) + K

/-- Inside the quad: `2^20` per element from its end (`ie`), `2^22` per stage left (`W`), `2^12`
per element of the stage's merge left (`pr`: elements done, of 512). -/
def bQ (ie : Machine → Machine → Nat) (W : Nat) (pr : Machine → Machine → Nat) (K : Nat)
    (m mh : Machine) : Nat :=
  2 ^ 56 * (31 - Nat.log2 (slS m mh)) + 2 ^ 20 + 2 ^ 20 * (len m - ie m mh) + 2 ^ 22 * W +
    2 ^ 12 * (512 - pr m mh) + K

/-- Merge progress: none; a register; a register plus a register (or minus it). -/
def prZ (_ _ : Machine) : Nat := 0
def prRR (r r' : Nat) (_ mh : Machine) : Nat := iR r mh mh + iR r' mh mh
def prRN (r r' : Nat) (_ mh : Machine) : Nat := iR r mh mh + (0 - mh.reg (Fin.ofNat 32 r')).toNat

def qwC (pc : Nat) (ph : Qw) (b : Machine → Machine → Nat) : Cut Machine :=
  ⟨pc, SF cfg, (qwF pc ph).A, fun m mh => envF cfg m mh, b⟩

def cQd2f0 : Cut Machine := qwC addr% B9057 + 0x1a98 .rv3 (bQ (iR 25) 0 prZ 3000)
def cQd310 : Cut Machine := qwC addr% B9057 + 0x1ab8 .qd (bQ (iR 25) 0 prZ 2000)
def cQd354 : Cut Machine := qwC addr% B9057 + 0x1afc .head (bQh 2000)
def cQd460 : Cut Machine := qwC addr% B9057 + 0x1c08 .r1 (bQ (iR 25) 3 prZ 6000)
def cQd4c8 : Cut Machine := qwC addr% B9057 + 0x1c70 .rv1 (bQ (iR 25) 3 prZ 5000)
def cQd4f0 : Cut Machine := qwC addr% B9057 + 0x1c98 .s1r (bQ (iR 25) 2 prZ 8000)
def cQd52c : Cut Machine := qwC addr% B9057 + 0x1cd4 .r2 (bQ (iR 25) 3 prZ 5500)
def cQd584 : Cut Machine := qwC addr% B9057 + 0x1d2c .m1o (bQ (iS 312) 3 (prRR 18 0) 3000)
def cQd5d4 : Cut Machine := qwC addr% B9057 + 0x1d7c .m1i (bQ (iS 312) 3 (prRR 18 24) 2500)
def cQd5e4 : Cut Machine :=
  ⟨addr% B9057 + 0x1d8c, SEl 20 21 19, (qwF addr% B9057 + 0x1d8c .m1r).A, fun m mh => envEl 20 21 19 m mh,
    bQ (iS 312) 3 (prRR 18 24) 2000⟩
def cQd66c : Cut Machine := qwC addr% B9057 + 0x1e14 .r3 (bQ (iR 25) 3 prZ 5000)
def cQd6a8 : Cut Machine := qwC addr% B9057 + 0x1e50 .r4 (bQ (iR 25) 3 prZ 4500)
def cQd6f0 : Cut Machine := qwC addr% B9057 + 0x1e98 .k1 (bQ (iR 25) 3 prZ 4000)
def cQd728 : Cut Machine := qwC addr% B9057 + 0x1ed0 .s1k (bQ (iR 25) 2 prZ 8000)
def cQd758 : Cut Machine := qwC addr% B9057 + 0x1f00 .s1m (bQ (iS 312) 2 prZ 8000)
def cQd7cc : Cut Machine := qwC addr% B9057 + 0x1f74 .r5 (bQ (iR 25) 2 prZ 7000)
def cQd824 : Cut Machine := qwC addr% B9057 + 0x1fcc .rv2 (bQ (iR 25) 2 prZ 6000)
def cQd844 : Cut Machine := qwC addr% B9057 + 0x1fec .s2 (bQ (iR 25) 1 prZ 8000)
def cQd888 : Cut Machine := qwC addr% B9057 + 0x2030 .r6 (bQ (iR 25) 2 prZ 6000)
def cQd948 : Cut Machine := qwC addr% B9057 + 0x20f0 .m2o (bQ (iS 312) 2 (prRR 23 0) 3000)
def cQd990 : Cut Machine := qwC addr% B9057 + 0x2138 .m2i (bQ (iS 312) 2 (prRN 23 9) 2500)
def cQd9a0 : Cut Machine :=
  ⟨addr% B9057 + 0x2148, SEl 21 22 20, (qwF addr% B9057 + 0x2148 .m2r).A, fun m mh => envEl 21 22 20 m mh,
    bQ (iS 312) 2 (prRN 23 9) 2000⟩
def cQda6c : Cut Machine := qwC addr% B9057 + 0x2214 .k2 (bQ (iR 25) 2 prZ 5000)
def cQda8c : Cut Machine := qwC addr% B9057 + 0x2234 .s2k (bQ (iR 25) 1 prZ 8000)
def cQdad4 : Cut Machine := qwC addr% B9057 + 0x227c .s2m (bQ (iS 312) 1 prZ 8000)
def cQdb48 : Cut Machine := qwC addr% B9057 + 0x22f0 .r7 (bQ (iR 25) 1 prZ 7000)
def cQdb7c : Cut Machine := qwC addr% B9057 + 0x2324 .r8 (bQ (iR 25) 1 prZ 6000)
def cQdbe8 : Cut Machine := qwC addr% B9057 + 0x2390 .m3o (bQ (iS 312) 1 (prRR 23 0) 3000)
def cQdc2c : Cut Machine := qwC addr% B9057 + 0x23d4 .m3i (bQ (iS 312) 1 (prRR 23 24) 2500)
def cQdc3c : Cut Machine :=
  ⟨addr% B9057 + 0x23e4, SEl 20 21 26, (qwF addr% B9057 + 0x23e4 .m3r).A, fun m mh => envEl 20 21 26 m mh,
    bQ (iS 312) 1 (prRR 23 24) 2000⟩
def cQdcc4 : Cut Machine := qwC addr% B9057 + 0x246c .k3 (bQ (iR 25) 0 prZ 3000)
def cQdd08 : Cut Machine := qwC addr% B9057 + 0x24b0 .qdm (bQ (iS 312) 0 prZ 2000)

end ZesuExec.Fn.SortBlock.C9057
