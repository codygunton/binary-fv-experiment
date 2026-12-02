import ZesuExec.Fn.SortBlock.C9057.Ip2Forms

/-!
# `sort.block.block__anon_9057`: the in-place level's pull-out head (S28, P2)

After the buffer search (`Ip2Forms.lean`, `B9057+0x27bc`), as `C10553/Ip1Forms.lean` (phases `sd`,
`sd2`, `pn`, `ph`) with this copy's frame: `buffer1 = [0, bs)` (slots 64, 72), `pull[0] =
{find - 1, 0, find, 0, decimal_step(2g)}` and `pull[1]` zero (frame 12680 … 12760), `buffer2 =
[b2s, b2e)` (`b2s = b2e = 0` when `s ≤ 512`, else `[bs, find)`):

* `sd` at `B9057+0x3578` (`a1 = b2s`, `a2 = b2e`);
* `se` at `B9057+0x3590` (the same; `s11`, `s8` reloaded);
* `pn` at `B9057+0x35b4` (after `pull[p]`: the flag `1 - p` in slot 80);
* `ph` at `B9057+0x35d4` (`pull[p]` at `a2`, `a1 = 1 - p`; started in `SPl`).

`B9057+0x3564` (the largest-buffer and B-side arms' join into `buffer2`) is reached only through the
duplicate-key cuts `B9057+0x2a88`/`B9057+0x2aa8` (`B9057+0x2ae4`, `B9057+0x2b94`): its assertion is
`False` (`ipX`). A form `i3F pc ph` has the variables `g`, `D`, `s`, `a = p`.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR)

section
variable (m : Machine) (g D s : Nat)

/-- `buffer2.start`: `0` when `s ≤ 512`, else `bs`. -/
abbrev b2s : Nat := if s ≤ 512 then 0 else iB m D g s
/-- `buffer2.end`: `0` when `s ≤ 512`, else `find`. -/
abbrev b2e : Nat := if s ≤ 512 then 0 else iF m D g s

/-- `pull[0]` and `pull[1]` after the search. -/
def ipPull : List (Nat × Word) :=
  [(12680, w (iF m D g s - 1)), (12688, w 0), (12696, w (iF m D g s)), (12704, w 0),
    (12712, w (lS m D (2 * g))), (12720, w 0), (12728, w 0), (12736, w 0), (12744, w 0), (12752, w 0)]

/-- After the search: the level's slots, `buffer1 = [0, bs)` (64, 72), `pull`. -/
def i3D : List (Nat × Word) := i1B m g D ++ [(64, w (iB m D g s)), (72, w 0)] ++ ipPull m g D s

/-- With `buffer2` (88, 96). -/
def i3P : List (Nat × Word) := i3D m g D s ++ [(88, w (b2e m g D s)), (96, w (b2s m g D s))]

end

inductive P2
  | sd | se | pn | ph
  deriving DecidableEq, Repr

section
variable (m : Machine) (g D s a : Nat)

def P2.regs : P2 → List (Nat × Word)
  | .sd => [(11, w (b2s m g D s)), (12, w (b2e m g D s))]
  | .se => [(11, w (b2s m g D s)), (12, w (b2e m g D s)), (24, pmk m 24), (27, ptr m)]
  | .pn => [(24, pmk m 24), (27, ptr m)]
  | .ph => [(11, w (1 - a)), (12, frame cfg m + w (12680 + 40 * a)), (24, pmk m 24), (27, ptr m)]

def P2.slots : P2 → List (Nat × Word)
  | .sd | .se => i3D m g D s
  | .pn => i3P m g D s ++ [(80, w (1 - a))]
  | .ph => i3P m g D s

def P2.L : P2 → Prop
  | .sd | .se => 512 ≤ lS m D g ∧ IsSqrt (lS m D g) s
  | .pn | .ph => 512 ≤ lS m D g ∧ IsSqrt (lS m D g) s ∧ a ≤ 1

end

/-- A cut of the pull-out head at phase `ph`. -/
def i3F (pc : Nat) (ph : P2) : Form Machine where
  pc := pc
  nv := 4
  regs := fun m x => ph.regs m (x 0) (x 1) (x 2) (x 3)
  facts := [preF, commonF,
    ⟨.lin, "level", fun m x _ => LvOk m (x 0) (x 1), none⟩,
    ⟨.lin, "inplace", fun m x _ => ph.L m (x 0) (x 1) (x 2) (x 3), none⟩,
    ⟨.mem, "slots", fun m x mh => SlotsAre mh (frame cfg m) (ph.slots m (x 0) (x 1) (x 2) (x 3)), none⟩,
    ⟨.atom, "items", fun m x mh => LvItems m mh (x 0) (x 1), none⟩]

/-- What `i3F` says, as a proposition. -/
def I3A (pc : Nat) (ph : P2) (m mh : Machine) : Prop :=
  ∃ g D s a, Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧ LvOk m g D ∧
    ph.L m g D s a ∧ SlotsAre mh (frame cfg m) (ph.slots m g D s a) ∧ LvItems m mh g D ∧
    RegsAre mh (ph.regs m g D s a)

theorem i3F_iff {pc : Nat} {ph : P2} {m mh : Machine} :
    (i3F pc ph).A m mh ↔ I3A pc ph m mh := by
  simp only [Form.A, i3F, Exs, Form.body, Facts, Slots, I3A, ← regsAre_iff]
  constructor
  · rintro ⟨hpc, g, D, s, a, hr, -, hp, hc, hl, hi, hs, ht, -⟩
    exact ⟨g, D, s, a, hp, hpc, hc, hl, hi, hs, ht, hr⟩
  · rintro ⟨g, D, s, a, hp, hpc, hc, hl, hi, hs, ht, hr⟩
    exact ⟨hpc, g, D, s, a, hr, trivial, hp, hc, hl, hi, hs, ht, trivial⟩

/-! ## Budgets and cuts -/

/-- After the search: `bI1 + K`. -/
def bPh (K : Nat) (m mh : Machine) : Nat := bI1 m mh + K
/-- The pull heads: `bI1 + 2^lo + 2^hi·a1` (`a1` the flag `1 - p`) `+ K`. -/
def bPf (lo hi K : Nat) (m mh : Machine) : Nat := bI1 m mh + 2 ^ lo + 2 ^ hi * rN1 mh 11 + K
/-- `B9057+0x35b4`: the flag in slot 80. -/
def bPn (K : Nat) (m mh : Machine) : Nat :=
  bI1 m mh + 2 ^ 44 + 2 ^ 46 * MergeInPlace.u64 mh (frame cfg m) 80 + K

/-- The pull loop's head (`SPl`): region 0 `pull[p]` at `a2`, region 1 the frame below `pull`. -/
def envPl (m mh : Machine) : Env := entryEnv mh [(mh.reg 12, 40), (frame cfg m, 12680)]

def i3C (pc : Nat) (ph : P2) (b : Machine → Machine → Nat) : Cut Machine :=
  ⟨pc, SF cfg, (i3F pc ph).A, fun m mh => envF cfg m mh, b⟩

def c3edd0 : Cut Machine := i3C addr% B9057 + 0x3578 .sd (bPh (2 ^ 51 + 200))
def c3ede8 : Cut Machine := i3C addr% B9057 + 0x3590 .se (bPh (2 ^ 51 + 100))
def c3ee0c : Cut Machine := i3C addr% B9057 + 0x35b4 .pn (bPn 50)
def c3ee2c : Cut Machine := ⟨addr% B9057 + 0x35d4, SPl, (i3F addr% B9057 + 0x35d4 .ph).A, envPl, bPf 45 50 100⟩

/-- A pull-head cut in `SF`: the facts its cut lemma needs. -/
theorem i3_cut {pc : Nat} {ph : P2} {m mh : Machine} (hA : (i3F pc ph).A m mh) :
    Env.WF (envF cfg m mh) (SF cfg) ∧ Match (envF cfg m mh) (SF cfg) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨_, _, _, _, hp, hpc, hc, -⟩ := i3F_iff.mp hA
  exact ⟨(cutF_facts hp hc).1, (cutF_facts hp hc).2, hc.1, hpc⟩

/-- `B9057+0x35d4` in `SPl`: `a2 = &pull[p]` (40 bytes) and the frame below `pull`. -/
theorem i3p_cut {pc : Nat} {m mh : Machine} (hA : (i3F pc .ph).A m mh) :
    Env.WF (envPl m mh) SPl ∧ Match (envPl m mh) SPl mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨g, D, s, a, hp, hpc, hc, -, hL, -, -, hr⟩ := i3F_iff.mp hA
  have h12 : mh.reg 12 = frame cfg m + w (12680 + 40 * a) := hr.2.1
  have ha : a ≤ 1 := hL.2.2
  have hfs : cfg.fs = 13104 := rfl
  obtain ⟨hl, hf, hlo, hhi, hal⟩ := pre_stack hp
  have hfa : (frame cfg m + w (12680 + 40 * a)).toNat = (frame cfg m).toNat + (12680 + 40 * a) :=
    frame_addr hp (by rw [hfs]; omega)
  have hrod := hc.1
  obtain ⟨-, h2, h8, -, hpres, -⟩ := hc
  refine ⟨entry_wf (m := mh) [((mh.reg 12, 40), pullR), ((frame cfg m, 12680), framePlR)] ?_ ?_,
    ?_, hrod, hpc⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    · refine ⟨by simp [pullR], ?_, ?_⟩
      · show (mh.reg 12).toNat % 8 = 0
        rw [h12, hfa]; have := cfg.fs_align; rw [hfs] at this hf; omega
      · show Machine.writable (mh.reg 12).toNat 40 = true
        rw [h12, hfa]; simp [Machine.writable, Machine.inRange]
        unfold Layout.ramLo Layout.ramHi at *; rw [hfs] at hf; have := cfg.fs_le; omega
    · refine ⟨by simp [framePlR], ?_, ?_⟩
      · show (frame cfg m).toNat % 16 = 0
        have := cfg.fs_align; rw [hfs] at this hf; omega
      · show Machine.writable (frame cfg m).toNat 12680 = true
        simp [Machine.writable, Machine.inRange]; unfold Layout.ramLo Layout.ramHi at *
        rw [hfs] at hf; have := cfg.fs_le; omega
  · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_singleton, forall_eq,
      List.not_mem_nil, List.Pairwise.nil, and_true, Disjoint, false_implies, implies_true]
    rw [h12, hfa]; omega
  · refine entry_match (fun i _ s hs => ?_) (fun r j hr' hj => ?_) (by simp)
    · by_cases e12 : i.val = 12
      · simp only [e12, if_true, Option.some.injEq] at hs; subst hs
        have : i = 12 := Fin.ext e12
        subst this
        simp [Sym.eval, envPl, entryEnv, Env.base]
      · by_cases e2 : i.val = 2
        · simp only [e12, e2, if_true, if_false, show (2 : Nat) ≠ 12 by decide, Option.some.injEq] at hs
          subst hs
          have : i = 2 := Fin.ext e2
          subst this
          simp [Sym.eval, envPl, entryEnv, Env.base, h2]
        · by_cases e8 : i.val = 8
          · simp only [e12, e2, e8, if_true, if_false, show (8 : Nat) ≠ 12 by decide,
              show (8 : Nat) ≠ 2 by decide, Option.some.injEq] at hs
            subst hs
            have : i = 8 := Fin.ext e8
            subst this
            simp only [Sym.eval_ptr, envPl, entryEnv, Env.base, List.getD_cons_zero,
              List.getD_cons_succ]
            rw [show mh.reg 8 = m.reg 2 from h8]; unfold frame; exact ofInt_cancel _ _
          · simp [e12, e2, e8] at hs
    · simp [SPl, entryState] at hr'
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · have hj' : j < 40 := by simpa [envPl, entryEnv, Env.size] using hj
        simp only [envPl, entryEnv, Env.base, List.getD_cons_zero]
        rw [h12, add_w_add, frame_eq_low hp (by rw [hfs]; omega)]
        exact hpres _ (by have := cfg.fs_le; rw [hfs] at *; omega)
      · have hj' : j < 12680 := by simpa [envPl, entryEnv, Env.size] using hj
        simp only [envPl, entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
        rw [frame_eq_low hp (by rw [hfs]; omega)]
        exact hpres _ (by have := cfg.fs_le; rw [hfs] at *; omega)

end ZesuExec.Fn.SortBlock.C9057
