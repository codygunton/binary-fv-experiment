import ZesuExec.Fn.SortBlock.C9057.IpS4Forms

/-!
# `sort.block.block__anon_9057`: the end of the last merge (S33 wave 2, W4)

The two cuts of the pair loop's body that close the final `mergeExternal` (block.zig 704–706), as
`C10553/Ip3FormsB.lean`'s `c254` and `c280`:

* `cp` (`B9057+0x496c`): `mergeExternal`'s loop done (`lastA` used up, `x 10 = ll`, or `B` used up,
  `x 11 = |Y|`); next the `memcpy` of the cache's rest `[x 10, ll)` to `items[la + x 10 + x 11 ..]`.
  Registers `s2 = la + x 10 + x 11`, `s3 = x 10`, `s10 = ll`, `s11 = items.ptr`; reached from the
  merge's choice `f0` (`B9057+0x7390`, nothing merged) and its loop (`e2`, `B9057+0x7428`).
* `dn` (`B9057+0x49b0`): the `memcpy` returned, pair `j` finished (`IpIt9 (j + 1)`); next `ra = B.end`
  (slot 208) and the pair loop's `done` cut (`B9057+0x49bc`).

Variables as segment 4's (`IpS4Items.lean`, `x 0 = g`, `x 1 = D`, `x 2 = j`, `x 3 = s`, the rolling
state `x 4` … `x 9`, `x 10 = ai`, `x 11 = bi`). Frame slots: `ip3S`, the pair body's (232, 216) and
208 = `B.end`. Budgets: the pair's floor `bF9` plus `200` and `100` (`memcpy`'s bound is 3).
-/

namespace ZesuExec.Fn.SortBlock.C9057.W4
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk)
open ZesuExec.Fn.SortBlock.C9057.S4

inductive Ph
  | cp | dn
  deriving DecidableEq, Repr

/-- The phase's cut point. -/
def Ph.pc : Ph → Nat
  | .cp => addr% B9057 + 0x496c
  | .dn => addr% B9057 + 0x49b0

section
variable (m : Machine) (x : Vars)

/-- The phase's registers. -/
def Ph.regs : Ph → List (Nat × Word)
  | .cp => [(18, w (yla m x + x 10 + x 11)), (19, w (x 10)), (26, w (yll m x)), (27, ptr m)]
  | .dn => [(27, ptr m)]

/-- The frame slots beyond `ip3S`. -/
def w4S : List (Nat × Word) := IpH9.slots m (x 0) (x 1) (x 2) .b0 ++ [(208, w (ye m x))]

end

/-- The phase's items. -/
def Ph.P (m mh : Machine) (x : Vars) : Ph → Prop
  | .cp => YFin m mh x (fun Gp _ Gr Ch G => YMx m x Gp Gr G Ch (x 10) (x 11) ∧
      (x 10 = yll m x ∨ x 11 = (yYf m x Gr).length))
  | .dn => IpIt9 m mh (x 0) (x 1) (x 3) (x 2 + 1)

/-- A cut at phase `ph`. -/
def w4F (ph : Ph) : Form Machine where
  pc := ph.pc
  nv := 13
  regs := fun m x => ph.regs m x
  facts := [preF, commonF,
    ⟨.lin, "level", fun m x _ => LvOk m (x 0) (x 1), none⟩,
    ⟨.lin, "inplace", fun m x _ => IpOk9 m (x 0) (x 1) (x 3) (x 2), none⟩,
    ⟨.mem, "slots", fun m x mh => SlotsAre mh (frame cfg m) (ip3S m (x 0) (x 1) (x 3) ++ w4S m x),
      none⟩,
    ⟨.atom, "items", fun m x mh => ph.P m mh x, none⟩]

/-- What `w4F` says, as a proposition over the 13 variables. -/
def W4A (ph : Ph) (m mh : Machine) : Prop :=
  ∃ x : Vars, Pre cfg m ∧ mh.pc.toNat = ph.pc ∧ Common cfg m mh ∧ LvOk m (x 0) (x 1) ∧
    IpOk9 m (x 0) (x 1) (x 3) (x 2) ∧
    SlotsAre mh (frame cfg m) (ip3S m (x 0) (x 1) (x 3) ++ w4S m x) ∧
    ph.P m mh x ∧ RegsAre mh (ph.regs m x)

theorem w4F_A {ph : Ph} {m mh : Machine} (h : (w4F ph).A m mh) : W4A ph m mh := by
  obtain ⟨hpc, hx⟩ := h
  refine s4_exs_elim (fun x hb => ?_) hx
  simp only [Form.body, w4F, Facts, Slots] at hb
  obtain ⟨hr, -, hp, hc, hl, hi, hs, ht, -⟩ := hb
  exact ⟨x, hp, hpc, hc, hl, hi, hs, ht, regsAre_iff.mpr hr⟩

/-- The converse of `w4F_A`, at a witness that vanishes from `13` on (use `vars13`). -/
theorem w4F_of {ph : Ph} {m mh : Machine} (x : Vars) (hx : ∀ j, 13 ≤ j → x j = 0)
    (hp : Pre cfg m) (hpc : mh.pc.toNat = ph.pc) (hc : Common cfg m mh) (hl : LvOk m (x 0) (x 1))
    (hi : IpOk9 m (x 0) (x 1) (x 3) (x 2))
    (hs : SlotsAre mh (frame cfg m) (ip3S m (x 0) (x 1) (x 3) ++ w4S m x))
    (hP : ph.P m mh x) (hR : RegsAre mh (ph.regs m x)) : (w4F ph).A m mh := by
  refine ⟨hpc, s4_exs_intro x hx ?_⟩
  simp only [Form.body, w4F, Facts, Slots]
  exact ⟨regsAre_iff.mp hR, trivial, hp, hc, hl, hi, hs, hP, trivial⟩

/-- The phase's budget. -/
def Ph.bud (m mh : Machine) : Ph → Nat
  | .cp => bF9 (sN4 208 m mh) m mh + 200
  | .dn => bF9 (sN4 208 m mh) m mh + 100

/-- A cut of the merge's end. -/
def c4w (ph : Ph) : Cut Machine :=
  ⟨ph.pc, SF cfg, (w4F ph).A, fun m mh => envF cfg m mh, fun m mh => ph.bud m mh⟩

/-- The cut fact (state `SF`). -/
theorem w4_cut {ph : Ph} {m mh : Machine} (hA : (w4F ph).A m mh) :
    Env.WF (envF cfg m mh) (SF cfg) ∧ Match (envF cfg m mh) (SF cfg) mh ∧ RodataLoaded imageC mh ∧
      mh.pc.toNat = ph.pc := by
  obtain ⟨x, hp, hpc, hc, -⟩ := w4F_A hA
  exact ⟨(cutF_facts hp hc).1, (cutF_facts hp hc).2, hc.1, hpc⟩

end ZesuExec.Fn.SortBlock.C9057.W4
