import ZesuExec.Fn.SortBlock.C9057.IpStates
import ZesuExec.Fn.SortBlock.C9057.Ip1Runs
import ZesuExec.Fn.SortBlock.C9057.IpRuns
import ZesuExec.Fn.SortBlock.C9057.LvForms
import ZesuExec.Fn.SortBlock.Ip1Model
import ZesuExec.Fn.SortBlock.C9057.Lemmas

/-!
# `sort.block.block__anon_9057`: the in-place level's square root and `memset` (S28, P1)

The in-place level of group size `g` (`L = decimal_step = lS m D g ≥ 512`, block.zig 329–354),
from the level head's leaf 0 (`B9057+0x1a18` → `B9057+0x24e4`), as `C10553/Ip1Forms.lean` (phases
`sq0`, `sq1`, `ms`) with this copy's registers and frame slots:

1. `math.sqrt(L)` (two loops): `sq0` at `B9057+0x24e4` (`a1 = 4^a`, `L < 4^(a+1)`), `sq1` at
   `B9057+0x24f8` (`a0 = 4^a`, `a1 = L - b²`, `s2 = b·2^(a+1)`, `L < (b + 2^(a+1))²`);
2. `ms` at `B9057+0x2558` (after `memset(pull, 0, 80)`): `s2 = s` with `IsSqrt L s`,
   `s3 = buffer_size`, `s7 = 2·buffer_size`, `s1 = s4 = (s ≤ 512)`, `s5 = 0` (`L < 2·bs` is false),
   `L / s` in slot 384, `pull` (frame 12680, 80 bytes) zero.

Every phase keeps `s6 = D`, `s8 = L`, the level head's slots and `decimal_step` in slot 112
(written by the head's leaf 0); the items are the level's (`LvItems`, `MInv g`).

A form `i1F pc ph` has five variables: `x 0 = g`, `x 1 = D`, `x 2 = s`, `x 3 = a`, `x 4 = b`.

Budgets: P3's head floor as in 10553 (`bI0`: `2^56` per level left after this one, `2^20`, `2^53`)
plus `2^27·len + 2^21` (`bI1`), then the square root `2^53 + 2^52…` (`log2 one` in `2^40`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR)

/-! ## Sizes -/

/-- `buffer_size = L / s + 1`. -/
abbrev iB (m : Machine) (D g s : Nat) : Nat := ipBuf (lS m D g) s

/-- `find`, the number of values the level pulls out (`ipFind`). -/
abbrev iF (m : Machine) (D g s : Nat) : Nat := ipFind (lS m D g) s

/-- `s ≤ 512` as a flag word. -/
abbrev fl512 (s : Nat) : Word := if s ≤ 512 then 1 else 0

/-! ## Phases -/

inductive I1
  | sq0 | sq1 | ms | it | fc
  deriving DecidableEq, Repr

section
variable (m : Machine) (g D s a b : Nat)

/-- The registers of a phase. -/
def I1.regs : I1 → List (Nat × Word)
  | .sq0 => [(11, w (4 ^ a)), (22, w D), (24, w (lS m D g))]
  | .sq1 => [(10, w (4 ^ a)), (11, w (lS m D g - b * b)), (18, w (b * 2 ^ (a + 1))), (22, w D),
      (24, w (lS m D g))]
  | .ms => [(9, fl512 s), (18, w s), (19, w (iB m D g s)), (20, fl512 s), (21, w 0), (22, w D),
      (23, w (2 * iB m D g s)), (24, w (lS m D g))]
  | .it => [(12, w 0), (14, w 0), (18, w s), (19, w (iF m D g s)), (22, w D), (23, w 0),
      (24, w (lS m D g))]
  | .fc => [(18, w s), (19, w (iF m D g s)), (21, w (a - 1)), (22, w a), (23, w (lR m D g)),
      (25, w (lS m D g)), (26, w 1)]

/-- The level head's slots and `decimal_step` (112). -/
def i1B : List (Nat × Word) := Lv.slots m g D .head ++ [(112, w (lS m D g))]

/-- `pull` all zero (after `memset`). -/
def pull0 : List (Nat × Word) := (List.range 10).map fun i => (12680 + 8 * i, w 0)

/-- The frame slots of a phase. -/
def I1.slots : I1 → List (Nat × Word)
  | .sq0 | .sq1 => i1B m g D
  | .ms => i1B m g D ++ [(384, w (lS m D g / s))] ++ pull0
  | .it => i1B m g D ++ [(384, w (lS m D g / s))] ++ pull0 ++
      [(344, w (iB m D g s)), (360, w (2 * iB m D g s)), (64, w 0), (72, w 0), (352, w 0)]
  | .fc => i1B m g D ++ [(384, w (lS m D g / s))] ++ pull0 ++
      [(344, w (iB m D g s)), (360, w (2 * iB m D g s)), (64, w 0), (72, w 0), (352, w 0)] ++
      [(376, w 0), (96, w 0)]

/-- The phase's arithmetic facts. -/
def I1.L : I1 → Prop
  | .sq0 => 512 ≤ lS m D g ∧ lS m D g < 4 ^ (a + 1) ∧ a < 32
  | .sq1 => 512 ≤ lS m D g ∧ b * b ≤ lS m D g ∧
      lS m D g < (b + 2 ^ (a + 1)) * (b + 2 ^ (a + 1)) ∧ a < 32
  | .ms | .it => 512 ≤ lS m D g ∧ IsSqrt (lS m D g) s
  | .fc => 512 ≤ lS m D g ∧ IsSqrt (lS m D g) s ∧ 1 ≤ a ∧ a < iF m D g s

end

/-! ## The form -/

/-- A cut of the in-place level's square root or `memset` at phase `ph`. -/
def i1F (pc : Nat) (ph : I1) : Form Machine where
  pc := pc
  nv := 5
  regs := fun m x => ph.regs m (x 0) (x 1) (x 2) (x 3) (x 4)
  facts := [preF, commonF,
    ⟨.lin, "level", fun m x _ => LvOk m (x 0) (x 1), none⟩,
    ⟨.lin, "inplace", fun m x _ => ph.L m (x 0) (x 1) (x 2) (x 3) (x 4), none⟩,
    ⟨.mem, "slots", fun m x mh => SlotsAre mh (frame cfg m) (ph.slots m (x 0) (x 1) (x 2)), none⟩,
    ⟨.atom, "items", fun m x mh => LvItems m mh (x 0) (x 1), none⟩]

/-- What `i1F` says, as a proposition. -/
def I1A (pc : Nat) (ph : I1) (m mh : Machine) : Prop :=
  ∃ g D s a b, Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧ LvOk m g D ∧
    ph.L m g D s a b ∧ SlotsAre mh (frame cfg m) (ph.slots m g D s) ∧ LvItems m mh g D ∧
    RegsAre mh (ph.regs m g D s a b)

theorem i1F_iff {pc : Nat} {ph : I1} {m mh : Machine} :
    (i1F pc ph).A m mh ↔ I1A pc ph m mh := by
  simp only [Form.A, i1F, Exs, Form.body, Facts, Slots, I1A, ← regsAre_iff]
  constructor
  · rintro ⟨hpc, g, D, s, a, b, hr, -, hp, hc, hl, hi, hs, ht, -⟩
    exact ⟨g, D, s, a, b, hp, hpc, hc, hl, hi, hs, ht, hr⟩
  · rintro ⟨g, D, s, a, b, hp, hpc, hc, hl, hi, hs, ht, hr⟩
    exact ⟨hpc, g, D, s, a, b, hr, trivial, hp, hc, hl, hi, hs, ht, trivial⟩

/-! ## Budgets -/

/-- P3's head floor: the levels after this one, the level's end, `2^53`. -/
def bI0 (m mh : Machine) : Nat := 2 ^ 56 * (31 - Nat.log2 (slS m mh)) + 2 ^ 20 + 2 ^ 53

/-- The floor plus `2^27` per element and `2^21`. -/
def bI1 (m mh : Machine) : Nat := bI0 m mh + 2 ^ 27 * len m + 2 ^ 21

/-- A register as a number. -/
abbrev rN1 (mh : Machine) (r : Nat) : Nat := (mh.reg (Fin.ofNat 32 r)).toNat

/-- The square root's first loop: `2^40·log2 one` (`one` in `a1`). -/
def bSq0 (K : Nat) (m mh : Machine) : Nat := bI1 m mh + 2 ^ 53 + 2 ^ 52 + 2 ^ 40 * Nat.log2 (rN1 mh 11) + K
/-- The second loop: `2^40·log2 one` (`one` in `a0`). -/
def bSq1 (K : Nat) (m mh : Machine) : Nat := bI1 m mh + 2 ^ 53 + 2 ^ 51 + 2 ^ 40 * Nat.log2 (rN1 mh 10) + K
/-- Between the square root and the search. -/
def bMs (K : Nat) (m mh : Machine) : Nat := bI1 m mh + 2 ^ 53 + 2 ^ 50 + K
/-- The search: `2^16` per count left (`s3 - s6`), `2^10·log2 sz` (`rs`) inside a count. -/
def bSr (rs : Option Nat) (K : Nat) (m mh : Machine) : Nat :=
  bI1 m mh + 2 ^ 53 + 2 ^ 16 * (rN1 mh 19 - rN1 mh 22) + (match rs with
    | some r => 2 ^ 10 * Nat.log2 (rN1 mh r) | none => 0) + K

/-! ## The search's element copy (`B9057+0x2640`) -/

/-- The environment of `SEi` (`IpLib.lean`): region 1 the element `items[s5]`. -/
def envEi (m mh : Machine) : Env :=
  entryEnv mh [(frame cfg m, cfg.fs), (ptr m + w (24 * (mh.reg (Fin.ofNat 32 21)).toNat), 24)]

/-! ## Cuts -/

/-- A reachable cut in `SF`. -/
def i1C (pc : Nat) (ph : I1) (b : Machine → Machine → Nat) : Cut Machine :=
  ⟨pc, SF cfg, (i1F pc ph).A, fun m mh => envF cfg m mh, b⟩

def c1dd3c : Cut Machine := i1C addr% B9057 + 0x24e4 .sq0 (bSq0 100)
def c1dd50 : Cut Machine := i1C addr% B9057 + 0x24f8 .sq1 (bSq1 100)
def c1ddb0 : Cut Machine := i1C addr% B9057 + 0x2558 .ms (bMs 200)
def c1de50 : Cut Machine := i1C addr% B9057 + 0x25f8 .it (bMs 100)
def c1de98 : Cut Machine := ⟨addr% B9057 + 0x2640, SEi, (i1F addr% B9057 + 0x2640 .fc).A, envEi, bSr none (2 ^ 15)⟩

/-- A cut in `SF`: the facts its cut lemma needs. -/
theorem i1_cut {pc : Nat} {ph : I1} {m mh : Machine} (hA : (i1F pc ph).A m mh) :
    Env.WF (envF cfg m mh) (SF cfg) ∧ Match (envF cfg m mh) (SF cfg) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨_, _, _, _, _, hp, hpc, hc, -⟩ := i1F_iff.mp hA
  exact ⟨(cutF_facts hp hc).1, (cutF_facts hp hc).2, hc.1, hpc⟩

theorem ix24_eval (x : Word) :
    x <<< ((BitVec.ofNat 64 5).toNat % 64) - x <<< ((BitVec.ofNat 64 3).toNat % 64) = w (24 * x.toNat) := by
  rw [show (BitVec.ofNat 64 5).toNat % 64 = 5 from rfl, show (BitVec.ofNat 64 3).toNat % 64 = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, w, BitVec.toNat_ofNat]
  have := x.isLt
  omega

/-- `B9057+0x2640` in `SEi`: the element `items[a - 1]` and the frame. -/
theorem i1e_cut {pc : Nat} {m mh : Machine} (hA : (i1F pc .fc).A m mh) :
    Env.WF (envEi m mh) SEi ∧ Match (envEi m mh) SEi mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨g, D, s, a, b, hp, hpc, hc, hlv, hL, hsl, hit, hr⟩ := i1F_iff.mp hA
  have r21 : mh.reg (Fin.ofNat 32 21) = w (a - 1) := hr.2.2.1
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hFL : iF m D g s ≤ lS m D g := ipFind_le hsq hL5
  have hLn := (C10553.lS_bounds hlv).2
  have hl28 : len m < 2 ^ 28 := by have := hp.2.2.2.1; simp only [cfgE] at this; omega
  have he : a - 1 < len m := by omega
  have t21 : (mh.reg (Fin.ofNat 32 21)).toNat = a - 1 := by
    rw [r21]; simp only [w, BitVec.toNat_ofNat]; omega
  have hia : ∀ j < 24, (ptr m + w (24 * (a - 1) + j)).toNat = (ptr m).toNat + (24 * (a - 1) + j) :=
    fun j hj => item_addr hp he (by simp only [cfgE]; omega)
  have hbase : ptr m + w (24 * (mh.reg (Fin.ofNat 32 21)).toNat) = ptr m + w (24 * (a - 1)) := by rw [t21]
  have hb0 := hia 0 (by decide)
  rw [Nat.add_zero] at hb0
  have hfs := cfg.fs_le
  have hrod := hc.1
  obtain ⟨-, h2, h8, -, hpres, -⟩ := hc
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack hp
  have hram := pre_ram hp
  have hd := hp.2.2.2.2.2.2.1
  simp only [cfgE] at hram hd
  refine ⟨?_, ?_, hrod, hpc⟩
  · unfold envEi SEi
    rw [hbase]
    refine entry_wf (m := mh) [((frame cfg m, cfg.fs), frameR cfg), ((ptr m + w (24 * (a - 1)), 24), elemR)]
      ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl)
      · exact frame_regionOk hp
      · refine ⟨by simp [elemR], by simp [elemR, Nat.mod_one], ?_⟩
        simp only [elemR, Bool.false_eq_true, if_false, Machine.readable, Machine.inRange, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq]
        refine .inr ⟨by omega, ?_⟩
        have : 24 * (a - 1) + 24 ≤ 24 * len m := by omega
        omega
    · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_singleton, forall_eq,
        List.not_mem_nil, List.Pairwise.nil, and_true, Disjoint]
      refine ⟨?_, fun _ h => h.elim⟩
      unfold Disjoint at hd; simp only at hd
      have : 24 * (a - 1) + 24 ≤ 24 * len m := by omega
      omega
  · refine entry_match (fun i _ s hs' => ?_) (fun r' j hr' hj => ?_) ?_
    · by_cases e2 : i.val = 2
      · simp only [e2, if_true, Option.some.injEq] at hs'; subst hs'
        have : i = 2 := Fin.ext e2
        subst this; simp [Sym.eval, envEi, entryEnv, Env.base, h2]
      by_cases e8 : i.val = 8
      · simp only [e2, e8, if_true, if_false, Option.some.injEq, show (8 : Nat) ≠ 2 by decide] at hs'
        subst hs'
        have : i = 8 := Fin.ext e8
        subst this
        simp only [Sym.eval_ptr, envEi, entryEnv, Env.base, List.getD_cons_zero]
        rw [show mh.reg 8 = m.reg 2 from h8]; unfold frame; exact ofInt_cancel _ _
      · simp [e2, e8] at hs'
    · simp at hr'
      rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl
      · have hj' : j < cfg.fs := by simpa [entryEnv, Env.size] using hj
        simp only [entryEnv, Env.base, List.getD_cons_zero]
        rw [frame_eq_low hp hj']; exact hpres _ (by omega)
      · have hj' : j < 24 := by simpa [entryEnv, Env.size] using hj
        obtain ⟨Gc, -, hs⟩ := hit
        have := hs (a - 1) he j (by simp only [cfgE]; omega)
        simp only [cfgE] at this
        simp only [entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero, hbase, add_w_add, this]
        rfl
    · intro k hk t ht
      simp only [List.mem_singleton] at hk; subst hk
      have h248 : FrameU64 mh (frame cfg m) 248 (ptr m) := hsl.get (by simp [I1.slots, i1B, Lv.slots, lvBase])
      have hv : (Sym.bin .sub (.ptr 1 0) (ix24 21)).eval (envEi m mh) = ptr m := by
        simp only [ix24, Sym.eval_bin, Sym.eval_ptr, Sym.eval_var, Sym.eval_lit, BinOp.eval, envEi, entryEnv,
          Env.base, List.getD_cons_succ, List.getD_cons_zero]
        rw [ix24_eval]
        rw [show BitVec.ofInt 64 0 = (0 : Word) from rfl]
        rw [show ∀ x y : Word, x + y + 0 - y = x from fun x y => by
          show x + y + 0#64 - y = x; rw [BitVec.add_zero, BitVec.add_sub_cancel]]
      unfold envEi at hv
      rw [hv]
      simp only [Env.byte0, entryEnv, List.getD_cons_zero, Env.base] at ht ⊢
      rw [h248 t ht]; rfl
end ZesuExec.Fn.SortBlock.C9057
