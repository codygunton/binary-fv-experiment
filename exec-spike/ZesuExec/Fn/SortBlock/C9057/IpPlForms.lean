import ZesuExec.Fn.SortBlock.C9057.IpP2Forms

/-!
# `sort.block.block__anon_9057`: the pull loop of `pull[0]` (S28, P2)

The pull-out of `pull[0] = {find - 1, 0, find, …}` (`block.zig` 479–496), as `C10553/Ip1Forms.lean`
(phases `pd`, `pe`, `pl`, `pr`, `pb`, `pq`) with this copy's frame: `count = a = 1 … find - 1`, each
step one `findFirstBackward` from the frame copy of `items[find - a - 1]` at frame offset 12808
(`-0x128(s0)`, `VCq`), whose linear step compares `lt(items[find - a - 2], value)` (true with
distinct keys) and whose `binaryFirst` compares `lt(items[find - a - 1], value)` (false), giving
`index = find - a - 1`; then the rotation (`B9057+0x3c40` …, not here) leaves the items as they were.

* `pd` at `B9057+0x362c` (count `a` done: slots 216 = `a`, 200 = `index`; started in `SPd`);
* `pe` at `B9057+0x36a0` (count `a`: `a1 = find - a`, `s4 = a`, `s7 = find - 1`, `a2 = &pull[0]`,
  `a3 = find`; started in `SEj`);
* `pl` at `B9057+0x36f0` (`s1 = skip = 1`, `s2 = find - a`, `s3 = 1`, `s5 = to = 0`);
* `pr` at `B9057+0x3714` (its comparison's return);
* `pb` at `B9057+0x377c` (`binaryFirst`: `s5 = index = find - a - 1`);
* `pq` at `B9057+0x37ac` (its comparison's return).

Every phase keeps `s7 = find - 1`, `s8 = items.ptr - 24`, `s11 = items.ptr` and the slots of the
pull-out head with the flag (80), `pull[0].count` (184), `&pull[0]` (192) and `-a` (208).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR)

section
variable (m : Machine) (g D s a : Nat)

/-- The pull loop's slots at count `a`. -/
def i3L : List (Nat × Word) :=
  i3P m g D s ++ [(80, w 1), (184, w (iF m D g s)), (192, frame cfg m + w 12680), (208, w (2 ^ 64 - a))]

end

inductive P3
  | pd | pe | pl | pr | pb | pq
  deriving DecidableEq, Repr

section
variable (m : Machine) (g D s a : Nat)

def P3.regs : P3 → List (Nat × Word)
  | .pd => []
  | .pe => [(11, w (iF m D g s - a)), (12, frame cfg m + w 12680), (13, w (iF m D g s)), (20, w a),
      (23, w (iF m D g s - 1)), (24, pmk m 24), (27, ptr m)]
  | .pl => [(9, w 1), (18, w (iF m D g s - a)), (19, w 1), (20, w a), (21, w 0), (23, w (iF m D g s - 1)),
      (24, pmk m 24), (27, ptr m)]
  | .pr => [(9, w 1), (18, w (iF m D g s - a - 1)), (19, w 1), (20, w a), (21, w 0),
      (23, w (iF m D g s - 1)), (24, pmk m 24), (27, ptr m)]
  | .pb => [(9, w 1), (20, w a), (21, w (iF m D g s - a - 1)), (23, w (iF m D g s - 1)), (24, pmk m 24),
      (27, ptr m)]
  | .pq => [(9, w 1), (18, w 0), (20, w a), (21, w (iF m D g s - a - 1)), (23, w (iF m D g s - 1)),
      (24, pmk m 24), (27, ptr m)]

def P3.slots : P3 → List (Nat × Word)
  | .pd => i3L m g D s a ++ [(216, w a), (200, w (iF m D g s - a - 1))]
  | .pe | .pl | .pr | .pb | .pq => i3L m g D s a

def P3.L : P3 → Prop
  | .pr => 512 ≤ lS m D g ∧ IsSqrt (lS m D g) s ∧ 1 ≤ a ∧ a + 1 < iF m D g s
  | .pd | .pe | .pl | .pb | .pq => 512 ≤ lS m D g ∧ IsSqrt (lS m D g) s ∧ 1 ≤ a ∧ a < iF m D g s

end

section
variable (m mh : Machine) (g D s a : Nat)

/-- The frame copy of element `x` of `Gc` at frame offset 12808 (`-0x128(s0)`). -/
def VCq (Gc : Nat → Nat → Byte) (x : Nat) : Prop :=
  SliceIs cfg.E 1 (frame cfg m + w 12808) mh (fun _ o => Gc x o)

def P3.P : P3 → Prop
  | .pd | .pe => LvItems m mh g D
  | .pl | .pb => I2It m mh g D fun Gc => VCq m mh Gc (iF m D g s - a - 1)
  | .pr => I2It m mh g D fun Gc => VCq m mh Gc (iF m D g s - a - 1) ∧
      mh.reg 10 = AeLessThan.res (ltR Gc (iF m D g s - a - 2) (iF m D g s - a - 1))
  | .pq => I2It m mh g D fun Gc => VCq m mh Gc (iF m D g s - a - 1) ∧
      mh.reg 10 = AeLessThan.res (ltR Gc (iF m D g s - a - 1) (iF m D g s - a - 1))

end

/-- A cut of the pull loop at phase `ph`. -/
def i4F (pc : Nat) (ph : P3) : Form Machine where
  pc := pc
  nv := 4
  regs := fun m x => ph.regs m (x 0) (x 1) (x 2) (x 3)
  facts := [preF, commonF,
    ⟨.lin, "level", fun m x _ => LvOk m (x 0) (x 1), none⟩,
    ⟨.lin, "inplace", fun m x _ => ph.L m (x 0) (x 1) (x 2) (x 3), none⟩,
    ⟨.mem, "slots", fun m x mh => SlotsAre mh (frame cfg m) (ph.slots m (x 0) (x 1) (x 2) (x 3)), none⟩,
    ⟨.atom, "items", fun m x mh => ph.P m mh (x 0) (x 1) (x 2) (x 3), none⟩]

/-- What `i4F` says, as a proposition. -/
def I4A (pc : Nat) (ph : P3) (m mh : Machine) : Prop :=
  ∃ g D s a, Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧ LvOk m g D ∧
    ph.L m g D s a ∧ SlotsAre mh (frame cfg m) (ph.slots m g D s a) ∧ ph.P m mh g D s a ∧
    RegsAre mh (ph.regs m g D s a)

theorem i4F_iff {pc : Nat} {ph : P3} {m mh : Machine} :
    (i4F pc ph).A m mh ↔ I4A pc ph m mh := by
  simp only [Form.A, i4F, Exs, Form.body, Facts, Slots, I4A, ← regsAre_iff]
  constructor
  · rintro ⟨hpc, g, D, s, a, hr, -, hp, hc, hl, hi, hs, ht, -⟩
    exact ⟨g, D, s, a, hp, hpc, hc, hl, hi, hs, ht, hr⟩
  · rintro ⟨g, D, s, a, hp, hpc, hc, hl, hi, hs, ht, hr⟩
    exact ⟨hpc, g, D, s, a, hr, trivial, hp, hc, hl, hi, hs, ht, trivial⟩

/-! ## Budgets and cuts -/

/-- The pull loop: `2^31` per count left (`pull[0].count` in slot 184 less `s4`), `2^27` for the
count's rotation, `K` inside the count. -/
def bPl (K : Nat) (m mh : Machine) : Nat :=
  bI1 m mh + 2 ^ 47 + 2 ^ 31 * (MergeInPlace.u64 mh (frame cfg m) 184 - rN1 mh 20) + 2 ^ 27 + K
/-- A count done (`B9057+0x362c`): the count in slot 216. -/
def bPd (K : Nat) (m mh : Machine) : Nat :=
  bI1 m mh + 2 ^ 47 + 2 ^ 31 * (MergeInPlace.u64 mh (frame cfg m) 184 - MergeInPlace.u64 mh (frame cfg m) 216) + K

/-- The element copy's environment: region 1 the element at `s8 + 24·a1`. -/
def envEj (m mh : Machine) : Env :=
  entryEnv mh [(frame cfg m, cfg.fs),
    (mh.reg (Fin.ofNat 32 24) + w (24 * (mh.reg (Fin.ofNat 32 11)).toNat), 24)]

def i4C (pc : Nat) (ph : P3) (b : Machine → Machine → Nat) : Cut Machine :=
  ⟨pc, SF cfg, (i4F pc ph).A, fun m mh => envF cfg m mh, b⟩

def c4ee84 : Cut Machine := ⟨addr% B9057 + 0x362c, SPd, (i4F addr% B9057 + 0x362c .pd).A, fun m mh => envF cfg m mh, bPd 50⟩
def c4eef8 : Cut Machine := ⟨addr% B9057 + 0x36a0, SEj, (i4F addr% B9057 + 0x36a0 .pe).A, envEj, bPl 2000⟩
def c4ef48 : Cut Machine := i4C addr% B9057 + 0x36f0 .pl (bPl 1800)
def c4ef6c : Cut Machine := i4C addr% B9057 + 0x3714 .pr (bPl 1300)
def c4efd4 : Cut Machine := i4C addr% B9057 + 0x377c .pb (bPl 1200)
def c4f004 : Cut Machine := i4C addr% B9057 + 0x37ac .pq (bPl 700)

/-- A pull-loop cut in `SF`. -/
theorem i4_cut {pc : Nat} {ph : P3} {m mh : Machine} (hA : (i4F pc ph).A m mh) :
    Env.WF (envF cfg m mh) (SF cfg) ∧ Match (envF cfg m mh) (SF cfg) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨_, _, _, _, hp, hpc, hc, -⟩ := i4F_iff.mp hA
  exact ⟨(cutF_facts hp hc).1, (cutF_facts hp hc).2, hc.1, hpc⟩

/-- `B9057+0x362c` in `SPd`: slot 192 is `&pull[0]`. -/
theorem i4d_cut {pc : Nat} {m mh : Machine} (hA : (i4F pc .pd).A m mh) :
    Env.WF (envF cfg m mh) SPd ∧ Match (envF cfg m mh) SPd mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨g, D, s, a, hp, hpc, hc, -, -, hsl, -, -⟩ := i4F_iff.mp hA
  have h192 : FrameU64 mh (frame cfg m) 192 (frame cfg m + w 12680) :=
    hsl.get (by simp [P3.slots, i3L])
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
  · simp [SPd, entryState] at hr; subst hr
    have hj' : j < cfg.fs := by simpa [entryEnv, Env.size] using hj
    simp only [entryEnv, Env.base, List.getD_cons_zero]
    rw [frame_eq_low hp hj']; exact hpres _ (by omega)
  · intro k hk t ht
    simp only [SPd, entryState, List.mem_singleton] at hk; subst hk
    simp only [Env.byte0, entryEnv, List.getD_cons_zero, Sym.eval_ptr, Env.base] at ht ⊢
    rw [h192 t ht]; rfl

/-- `B9057+0x36a0` in `SEj`: the element `items[find - a - 1]` and the frame. -/
theorem i4e_cut {pc : Nat} {m mh : Machine} (hA : (i4F pc .pe).A m mh) :
    Env.WF (envEj m mh) SEj ∧ Match (envEj m mh) SEj mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨g, D, s, a, hp, hpc, hc, hlv, hL, hsl, hit, hr⟩ := i4F_iff.mp hA
  have r11 : mh.reg (Fin.ofNat 32 11) = w (iF m D g s - a) := hr.1
  have r12 : mh.reg (Fin.ofNat 32 12) = frame cfg m + w 12680 := hr.2.1
  have r24 : mh.reg (Fin.ofNat 32 24) = pmk m 24 := hr.2.2.2.2.2.1
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hFL : iF m D g s ≤ lS m D g := ipFind_le hsq hL5
  have hLn := (C10553.lS_bounds hlv).2
  have hl28 : len m < 2 ^ 28 := by have := hp.2.2.2.1; simp only [cfgE] at this; omega
  have he : iF m D g s - a - 1 < len m := by omega
  have t11 : (mh.reg (Fin.ofNat 32 11)).toNat = iF m D g s - a := by
    rw [r11]; simp only [w, BitVec.toNat_ofNat]; omega
  have hbase : mh.reg (Fin.ofNat 32 24) + w (24 * (mh.reg (Fin.ofNat 32 11)).toNat) =
      ptr m + w (24 * (iF m D g s - a - 1)) := by
    rw [r24, t11]
    obtain ⟨k, hk⟩ : ∃ k, iF m D g s - a = k + 1 := ⟨iF m D g s - a - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel]
    have e : w (2 ^ 64 - 24) + w (24 * (k + 1)) = w (24 * k) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat]
      omega
    rw [pmk, BitVec.add_assoc, e]
  have hia : ∀ j < 24, (ptr m + w (24 * (iF m D g s - a - 1) + j)).toNat =
      (ptr m).toNat + (24 * (iF m D g s - a - 1) + j) :=
    fun j hj => item_addr hp he (by simp only [cfgE]; omega)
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
  · unfold envEj SEj
    rw [hbase]
    refine entry_wf (m := mh)
      [((frame cfg m, cfg.fs), frameR cfg), ((ptr m + w (24 * (iF m D g s - a - 1)), 24), elemR)] ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl)
      · exact frame_regionOk hp
      · refine ⟨by simp [elemR], by simp [elemR, Nat.mod_one], ?_⟩
        simp only [elemR, Bool.false_eq_true, if_false, Machine.readable, Machine.inRange, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq]
        refine .inr ⟨by omega, ?_⟩
        have : 24 * (iF m D g s - a - 1) + 24 ≤ 24 * len m := by omega
        omega
    · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_singleton, forall_eq,
        List.not_mem_nil, List.Pairwise.nil, and_true, Disjoint]
      refine ⟨?_, fun _ h => h.elim⟩
      unfold Disjoint at hd; simp only at hd
      have : 24 * (iF m D g s - a - 1) + 24 ≤ 24 * len m := by omega
      omega
  · refine entry_match (fun i _ s hs' => ?_) (fun r' j hr' hj => ?_) (by simp)
    · by_cases e2 : i.val = 2
      · simp only [e2, if_true, Option.some.injEq] at hs'; subst hs'
        have : i = 2 := Fin.ext e2
        subst this; simp [Sym.eval, envEj, entryEnv, Env.base, h2]
      by_cases e8 : i.val = 8
      · simp only [e2, e8, if_true, if_false, Option.some.injEq, show (8 : Nat) ≠ 2 by decide] at hs'
        subst hs'
        have : i = 8 := Fin.ext e8
        subst this
        simp only [Sym.eval_ptr, envEj, entryEnv, Env.base, List.getD_cons_zero]
        rw [show mh.reg 8 = m.reg 2 from h8]; unfold frame; exact ofInt_cancel _ _
      by_cases e12 : i.val = 12
      · simp only [e2, e8, e12, if_true, if_false, Option.some.injEq, show (12 : Nat) ≠ 2 by decide,
          show (12 : Nat) ≠ 8 by decide] at hs'
        subst hs'
        have : i = 12 := Fin.ext e12
        subst this
        simp only [Sym.eval_ptr, envEj, entryEnv, Env.base, List.getD_cons_zero]
        rw [show mh.reg 12 = mh.reg (Fin.ofNat 32 12) from rfl, r12]; rfl
      by_cases e24 : i.val = 24
      · simp only [e2, e8, e12, e24, if_true, if_false, Option.some.injEq, show (24 : Nat) ≠ 2 by decide,
          show (24 : Nat) ≠ 8 by decide, show (24 : Nat) ≠ 12 by decide] at hs'
        subst hs'
        have : i = 24 := Fin.ext e24
        subst this
        simp only [ix24, Sym.eval_bin, Sym.eval_ptr, Sym.eval_var, Sym.eval_lit, BinOp.eval, envEj, entryEnv,
          Env.base, List.getD_cons_succ, List.getD_cons_zero]
        rw [ix24_eval, show BitVec.ofInt 64 0 = (0 : Word) from rfl,
          show ∀ x y : Word, x + y + 0 - y = x from fun x y => by
            show x + y + 0#64 - y = x; rw [BitVec.add_zero, BitVec.add_sub_cancel]]
        rfl
      · simp [e2, e8, e12, e24] at hs'
    · simp at hr'
      rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl
      · have hj' : j < cfg.fs := by simpa [envEj, entryEnv, Env.size] using hj
        simp only [envEj, entryEnv, Env.base, List.getD_cons_zero]
        rw [frame_eq_low hp hj']; exact hpres _ (by omega)
      · have hj' : j < 24 := by simpa [envEj, entryEnv, Env.size] using hj
        obtain ⟨Gc, -, hs⟩ := hit
        have := hs (iF m D g s - a - 1) he j (by simp only [cfgE]; omega)
        simp only [cfgE] at this
        simp only [envEj, entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero, hbase, add_w_add,
          this]
        rfl

end ZesuExec.Fn.SortBlock.C9057
