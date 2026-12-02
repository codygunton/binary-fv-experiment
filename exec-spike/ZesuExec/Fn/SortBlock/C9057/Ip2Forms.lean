import ZesuExec.Fn.SortBlock.C9057.Ip1Forms
import ZesuExec.Fn.SortBlock.C9057.IpLib
import ZesuExec.Fn.SortBlock.C9057.PwForms

/-!
# `sort.block.block__anon_9057`: the in-place level's buffer search (S28, P1)

The search in range 0 = `[0, L)` after the frame copy of `items[last]` (`B9057+0x2640`, phase `.fc`
of `Ip1Forms.lean`), as `C10553/Ip1Forms.lean` (phases `fl` … `fe`) with this copy's registers
(`s1` = skip or `sz`, `s4` = `L - skip` or `sz / 2`, `s5` = `last = a - 1`, `s6` = `count = a`,
`s8` = `index = a` or `items.ptr`, `s9` = `L`, `s11` = `index + skip` or `index`; `s2 = s`,
`s3 = find`, `s7 = numerator_step`, `s10 = 1` throughout) and the frame copy of `items[a - 1]` at
frame offset 12760 (`VCp`):

* `fl` at `B9057+0x2694` (`findLastForward`'s linear step: `lt(value, items[a + skip - 1])`);
* `fr` at `B9057+0x26c0` (its return: the comparison, true with distinct keys);
* `bl` at `B9057+0x2748` (`binaryLast` over `[a, a + skip)`, `sz = b`);
* `br` at `B9057+0x2778` (its return: `lt(value, items[a + b / 2])`, true);
* `fd` at `B9057+0x27b0` (the search done: `count = find`, `last = find - 1`);
* `fe` at `B9057+0x27bc` (`s8 = decimal_step`; started in `SX [] [] [] [376]`, slot 376 zero).

Every phase keeps the frame slots of `.fc`. A form `i2F pc ph` has the five variables of `i1F`
(`g`, `D`, `s`, `a`, `b`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR)

/-- `findLastForward`'s `skip` at `count = c`: `(L - c) / (F - c)` (`≥ 1`). -/
abbrev iSk (m : Machine) (D g s c : Nat) : Nat := (lS m D g - c) / (iF m D g s - c)

inductive I2
  | fl | fr | bl | br | fd | fe
  deriving DecidableEq, Repr

section
variable (m : Machine) (g D s a b : Nat)

/-- The registers of a phase. -/
def I2.regs : I2 → List (Nat × Word)
  | .fl => [(9, w (iSk m D g s a)), (18, w s), (19, w (iF m D g s)), (20, w (lS m D g - iSk m D g s a)),
      (21, w (a - 1)), (22, w a), (23, w (lR m D g)), (24, w a), (25, w (lS m D g)), (26, w 1)]
  | .fr => [(9, w (iSk m D g s a)), (18, w s), (19, w (iF m D g s)), (20, w (lS m D g - iSk m D g s a)),
      (21, w (a - 1)), (22, w a), (23, w (lR m D g)), (24, w a), (25, w (lS m D g)), (26, w 1),
      (27, w (a + iSk m D g s a))]
  | .bl => [(9, w b), (18, w s), (19, w (iF m D g s)), (21, w (a - 1)), (22, w a), (23, w (lR m D g)),
      (24, ptr m), (25, w (lS m D g)), (26, w 1), (27, w a)]
  | .br => [(9, w b), (18, w s), (19, w (iF m D g s)), (20, w (b / 2)), (21, w (a - 1)), (22, w a),
      (23, w (lR m D g)), (24, ptr m), (25, w (lS m D g)), (26, w 1), (27, w a)]
  | .fd => [(18, w s), (19, w (iF m D g s)), (21, w (iF m D g s - 1)), (22, w (iF m D g s)),
      (23, w (lR m D g)), (25, w (lS m D g)), (26, w 1)]
  | .fe => [(18, w s), (19, w (iF m D g s)), (21, w (iF m D g s - 1)), (22, w (iF m D g s)),
      (23, w (lR m D g)), (24, w (lS m D g)), (25, w (lS m D g)), (26, w 1)]

/-- The phase's arithmetic facts. -/
def I2.L : I2 → Prop
  | .fl | .fr => 512 ≤ lS m D g ∧ IsSqrt (lS m D g) s ∧ 1 ≤ a ∧ a < iF m D g s
  | .bl | .br => 512 ≤ lS m D g ∧ IsSqrt (lS m D g) s ∧ 1 ≤ a ∧ a < iF m D g s ∧ 1 ≤ b ∧
      b ≤ iSk m D g s a
  | .fd | .fe => 512 ≤ lS m D g ∧ IsSqrt (lS m D g) s

end

section
variable (m mh : Machine) (g D s a b : Nat)

/-- The frame copy of element `x` of `Gc` at frame offset 12760 (`-0x158(s0)`). -/
def VCp (Gc : Nat → Nat → Byte) (x : Nat) : Prop :=
  SliceIs cfg.E 1 (frame cfg m + w 12760) mh (fun _ o => Gc x o)

/-- The level's items `Gc` (`MInv g`) and a fact `Q` on them. -/
def I2It (Q : (Nat → Nat → Byte) → Prop) : Prop :=
  ∃ Gc, MInv cfg (G0 cfg m) (len m / D) (len m % D) D g Gc ∧ SliceIs cfg.E (len m) (ptr m) mh Gc ∧ Q Gc

/-- The phase's items, frame copy and comparison result. -/
def I2.P : I2 → Prop
  | .fl | .bl => I2It m mh g D fun Gc => VCp m mh Gc (a - 1)
  | .fr => I2It m mh g D fun Gc => VCp m mh Gc (a - 1) ∧
      mh.reg 10 = AeLessThan.res (ltR Gc (a - 1) (a + iSk m D g s a - 1))
  | .br => I2It m mh g D fun Gc => VCp m mh Gc (a - 1) ∧
      mh.reg 10 = AeLessThan.res (ltR Gc (a - 1) (a + b / 2))
  | .fd | .fe => LvItems m mh g D

end

/-- A cut of the buffer search at phase `ph`. -/
def i2F (pc : Nat) (ph : I2) : Form Machine where
  pc := pc
  nv := 5
  regs := fun m x => ph.regs m (x 0) (x 1) (x 2) (x 3) (x 4)
  facts := [preF, commonF,
    ⟨.lin, "level", fun m x _ => LvOk m (x 0) (x 1), none⟩,
    ⟨.lin, "inplace", fun m x _ => ph.L m (x 0) (x 1) (x 2) (x 3) (x 4), none⟩,
    ⟨.mem, "slots", fun m x mh => SlotsAre mh (frame cfg m) (I1.slots m (x 0) (x 1) (x 2) .fc), none⟩,
    ⟨.atom, "items", fun m x mh => ph.P m mh (x 0) (x 1) (x 2) (x 3) (x 4), none⟩]

/-- What `i2F` says, as a proposition. -/
def I2A (pc : Nat) (ph : I2) (m mh : Machine) : Prop :=
  ∃ g D s a b, Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧ LvOk m g D ∧
    ph.L m g D s a b ∧ SlotsAre mh (frame cfg m) (I1.slots m g D s .fc) ∧ ph.P m mh g D s a b ∧
    RegsAre mh (ph.regs m g D s a b)

theorem i2F_iff {pc : Nat} {ph : I2} {m mh : Machine} :
    (i2F pc ph).A m mh ↔ I2A pc ph m mh := by
  simp only [Form.A, i2F, Exs, Form.body, Facts, Slots, I2A, ← regsAre_iff]
  constructor
  · rintro ⟨hpc, g, D, s, a, b, hr, -, hp, hc, hl, hi, hs, ht, -⟩
    exact ⟨g, D, s, a, b, hp, hpc, hc, hl, hi, hs, ht, hr⟩
  · rintro ⟨g, D, s, a, b, hp, hpc, hc, hl, hi, hs, ht, hr⟩
    exact ⟨hpc, g, D, s, a, b, hr, trivial, hp, hc, hl, hi, hs, ht, trivial⟩

/-! ## Cuts -/

/-- A cut of the search in `SF`. -/
def i2C (pc : Nat) (ph : I2) (b : Machine → Machine → Nat) : Cut Machine :=
  ⟨pc, SF cfg, (i2F pc ph).A, fun m mh => envF cfg m mh, b⟩

def c2deec : Cut Machine := i2C addr% B9057 + 0x2694 .fl (bSr (some 9) 3400)
def c2df18 : Cut Machine := i2C addr% B9057 + 0x26c0 .fr (bSr (some 9) 2900)
def c2dfa0 : Cut Machine := i2C addr% B9057 + 0x2748 .bl (bSr (some 9) 1600)
def c2dfd0 : Cut Machine := i2C addr% B9057 + 0x2778 .br (bSr (some 9) 1100)
def c2e008 : Cut Machine := i2C addr% B9057 + 0x27b0 .fd (bSr none 200)
def c2e014 : Cut Machine :=
  ⟨addr% B9057 + 0x27bc, SX [] [] [] [376], (i2F addr% B9057 + 0x27bc .fe).A, fun m mh => envF cfg m mh, bSr none 100⟩

/-- A search cut in `SF`: the facts its cut lemma needs. -/
theorem i2_cut {pc : Nat} {ph : I2} {m mh : Machine} (hA : (i2F pc ph).A m mh) :
    Env.WF (envF cfg m mh) (SF cfg) ∧ Match (envF cfg m mh) (SF cfg) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨_, _, _, _, _, hp, hpc, hc, -⟩ := i2F_iff.mp hA
  exact ⟨(cutF_facts hp hc).1, (cutF_facts hp hc).2, hc.1, hpc⟩

/-- `B9057+0x27bc` in `SX [] [] [] [376]`: slot 376 (`pull_index`) is zero. -/
theorem i2z_cut {pc : Nat} {m mh : Machine} (hA : (i2F pc .fe).A m mh) :
    Env.WF (envF cfg m mh) (SX [] [] [] [376]) ∧ Match (envF cfg m mh) (SX [] [] [] [376]) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨g, D, s, a, b, hp, hpc, hc, -, -, hsl, -, -⟩ := i2F_iff.mp hA
  have h376 : FrameU64 mh (frame cfg m) 376 (w 0) := hsl.get (by simp [I1.slots])
  have hfs := cfg.fs_le
  have hrod := hc.1
  obtain ⟨-, h2, h8, -, hpres, -⟩ := hc
  refine ⟨entry_wf (m := mh) [((frame cfg m, cfg.fs), frameR cfg)] (by
    simp only [List.mem_singleton]; rintro p rfl; exact frame_regionOk hp) (by simp), ?_, hrod, hpc⟩
  refine entry_match (fun i _ s hs => ?_) (fun r j hr hj => ?_) ?_
  · by_cases e2 : i.val = 2
    · simp only [e2, if_true, Option.some.injEq] at hs; subst hs
      have : i = 2 := Fin.ext e2
      subst this
      simp [Sym.eval, entryEnv, Env.base, h2]
    · by_cases e8 : i.val = 8
      · simp only [e8, if_true, if_false, show (8 : Nat) ≠ 2 by decide, Option.some.injEq] at hs
        subst hs
        have : i = 8 := Fin.ext e8
        subst this
        simp only [Sym.eval_ptr, entryEnv, Env.base, List.getD_cons_zero]
        rw [show mh.reg 8 = m.reg 2 from h8]; unfold frame; exact ofInt_cancel _ _
      · simp [e2, e8] at hs
  · simp [SX, entryState] at hr; subst hr
    have hj' : j < cfg.fs := by simpa [entryEnv, Env.size] using hj
    simp only [entryEnv, Env.base, List.getD_cons_zero]
    rw [frame_eq_low hp hj']; exact hpres _ (by omega)
  · intro k hk t ht
    simp [SX] at hk; subst hk
    simp only [Env.byte0, entryEnv, List.getD_cons_zero, Env.base] at ht ⊢
    rw [h376 t ht]; rfl

end ZesuExec.Fn.SortBlock.C9057
