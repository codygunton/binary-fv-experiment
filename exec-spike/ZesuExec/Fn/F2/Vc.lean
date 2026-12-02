import ZesuExec.Fn.F2.Lemmas
import ZesuExec.Fn.F2.Image
import ZesuExec.Vc.Tactics

/-!
# F2 in the obligation framework (programme plan S4 benchmark), over its own image

Plan `F2` over `image` (programme plan S38.5): cut points at the entry (`cE`) and the two loop
heads (`cL1`, `cL2`), the map's cut
points. Three `sym_run`s with the plan's cut list: from the entry (`runE`, 11 leaves: 8 returns,
1 return on empty input, 2 loop entries) and from each loop head (`runL1`, `runL2`, 3 leaves
each: back edge, error return, success return). The loops read the 1..8 big-endian length
bytes; the loop-head assertion is `Inv` after `j` of `w` bytes, with `w` and `j` read off the
machine (`wOf`, `jOf`), and budget `(w - 1 - j) * 5 + 17`; the entry budget is
23 + 7 * 5 + 17 = 75. `entry_leaves` (`Fn/F2/Entry.lean`) and `loop_leaves` (`Fn/F2/Loop.lean`)
prove every leaf goal; `zesu_assemble F2` (in `Fn/F2/Proof.lean`) gives `F2.reach`, from which
`Fn/F2/Proof.lean` derives `f2_spec_of`.
-/

namespace ZesuExec.Fn.F2
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

sym_run runE := run image [entry, loopHead1, loopHead2] 100 entry S0
sym_run runL1 := run image [entry, loopHead1, loopHead2] 100 loopHead1 SL
sym_run runL2 := run image [entry, loopHead1, loopHead2] 100 loopHead2 SL

set_option linter.unusedSimpArgs false

set_option hygiene false in
/-- A word computed from the first input byte, as a `Nat` equation. -/
macro "f2_word" : tactic => `(tactic| (
  apply BitVec.eq_of_toNat_eq
  simp only [↓eval_and_sext_init, Sym.eval, BinOp.eval, hb0]
  try simp [BitVec.toNat_and, BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide : 256 < 2 ^ 64))]
  try simp only [land_255, land_127]
  try omega))

set_option hygiene false in
/-- `decode` of the input under the leaf's facts on the first byte and the length. -/
macro "f2_decode" : tactic => `(tactic| (
  rw [input_cons m (by omega)]
  simp (disch := omega) only [decode, checkedPayload, if_pos, if_neg, List.length_drop,
    bytesOf_length]))

set_option hygiene false in
/-- The obligations of a return leaf: the first byte is in bounds, the return is aligned. -/
macro "f2_obligs" : tactic => `(tactic| (
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Oblig.holds, hs1]
  first | exact hal1 | exact ⟨by simp [Sym.eval]; omega, hal1⟩ | (simp [Sym.eval]; omega)))

/-! ## Facts from `PreAt image` -/

def envE (m : Machine) : Env := entryEnv m ((shape m).map (·.1))

theorem pre_sp {m : Machine} (hpre : PreAt image m) :
    (m.reg 2 - 16).toNat = (m.reg 2).toNat - 16 := by
  obtain ⟨-, ⟨-, hlo, -, -⟩, -⟩ := hpre
  have h16 : (16 : Word).toNat = 16 := rfl
  rw [BitVec.toNat_sub, h16]; unfold Layout.ramLo at hlo; omega

theorem pre_wf {m : Machine} (hpre : PreAt image m) (mh : Machine) (ov : Nat → Option Sym)
    (ks : List Write) : Env.WF (entryEnv mh ((shape m).map (·.1))) (entryState ov regionsR ks) := by
  have hsp := pre_sp hpre
  obtain ⟨-, ⟨hal, hlo, hhi, -⟩, -, hrd, -, hwr, hal8, -, hd1, hd2, hd3⟩ := hpre
  refine entry_wf (shape m) ?_ ?_
  · simp only [shape, shapeOf, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl)
    · refine ⟨by simp [frameR], by simp [frameR]; omega, ?_⟩
      simp [frameR, Machine.writable, Machine.inRange]
      simp [Layout.ramLo, Layout.ramHi] at hlo hhi ⊢; omega
    · exact ⟨by simp [inputR], by simp [inputR, Nat.mod_one], by simpa [inputR] using hrd⟩
    · exact ⟨by simp [outR], by simpa [outR] using hal8, by simpa [outR] using hwr⟩
  · unfold Fn.Disjoint at hd1 hd2 hd3
    simp only [hsp] at hd1 hd2 hd3
    simp only [shape, shapeOf, List.map_cons, List.map_nil, List.pairwise_cons,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true, Fn.Disjoint, hsp]
    exact ⟨⟨by omega, by omega⟩, by omega, fun _ h => h.elim⟩

theorem pre_fit {m : Machine} (hpre : PreAt image m) :
    ∀ p ∈ shape m, p.1.1.toNat + p.1.2 < 2 ^ 64 := by
  have hsp := pre_sp hpre
  obtain ⟨-, ⟨-, hlo, hhi, -⟩, -, hrd, -, hwr, -⟩ := hpre
  simp only [shape, shapeOf, List.mem_cons, List.not_mem_nil, or_false]
  simp [Machine.readable, Machine.writable, Machine.inRange, Layout.rodataLo, Layout.rodataHi,
    Layout.inputLo, Layout.inputHi, Layout.ramLo, Layout.ramHi] at hrd hwr hhi hlo
  rintro p (rfl | rfl | rfl) <;> simp <;> omega

/-- The writable regions are the outcome struct and the frame. -/
theorem pre_writable {m mh : Machine} (hpre : PreAt image m) {ov : Nat → Option Sym}
    {ks : List Write}
    {a : Word} (ha : InWritable (entryEnv mh ((shape m).map (·.1))) (entryState ov regionsR ks) a) :
    InRange (m.reg 10) 40 a ∨ InRange (m.reg 2 - 16) 16 a := by
  obtain ⟨p, hp, hw, hin⟩ := inWritable_entry (shape := shape m) ha (pre_fit hpre)
  simp only [shape, shapeOf, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact .inr hin
  · simp [inputR] at hw
  · exact .inl hin

theorem pre_notFrame_in {m : Machine} (hpre : PreAt image m) {j : Nat}
    (hj : j < (m.reg 12).toNat) :
    ¬ InRange (m.reg 2 - 16) 16 (m.reg 11 + BitVec.ofNat 64 j) := by
  have hsp := pre_sp hpre
  have hfit := pre_fit hpre ((m.reg 11, (m.reg 12).toNat), inputR) (by simp [shape, shapeOf])
  obtain ⟨-, ⟨-, hlo, -, -⟩, -, -, -, -, -, -, -, hd2, -⟩ := hpre
  unfold Fn.Disjoint at hd2
  simp only at hd2 hfit
  unfold InRange
  rw [hsp, toNat_add_ofNat (by omega)]
  rw [hsp] at hd2
  unfold Layout.ramLo at hlo
  omega

theorem pre_notFrame_out {m : Machine} (hpre : PreAt image m) {j : Nat} (hj : j < 40) :
    ¬ InRange (m.reg 2 - 16) 16 (m.reg 10 + BitVec.ofNat 64 j) := by
  have hsp := pre_sp hpre
  have hfit := pre_fit hpre ((m.reg 10, 40), outR) (by simp [shape, shapeOf])
  obtain ⟨-, ⟨-, hlo, -, -⟩, -, -, -, -, -, -, -, -, hd3⟩ := hpre
  unfold Fn.Disjoint at hd3
  simp only at hd3 hfit
  unfold InRange
  rw [hsp, toNat_add_ofNat (by omega)]
  rw [hsp] at hd3
  unfold Layout.ramLo at hlo
  omega

theorem pre_rodata {m : Machine} (hpre : PreAt image m) {a b : Nat}
    (h : image.rodataByte? a = some b) :
    ¬ InRange (m.reg 2 - 16) 16 (BitVec.ofNat 64 a) := by
  have hsp := pre_sp hpre
  obtain ⟨-, ⟨-, hlo, -, -⟩, -⟩ := hpre
  have ha : a < Layout.rodataHi := (Image.RoRange.range h).2
  unfold Layout.rodataHi at ha
  simp only [InRange, hsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
  unfold Layout.ramLo at hlo
  omega

/-! ## Loops

Invariant at a loop head after `j` of the `w` length bytes: registers as the entry run leaves
them, the accumulator `a3` is the big-endian value of the first `j` length bytes, the cursor
`a5` points at length byte `j`, the frame holds the saved `ra` and `s0`, and memory outside
the frame is the entry memory. -/

def keepRegs : List Nat := [1, 9, 10, 12, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- Registers a loop run leaves as their own variables. -/
def varRegs : List Nat := [1, 9, 12, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def Inv (m : Machine) (pre head w j : Nat) (mh : Machine) : Prop :=
  mh.pc.toNat = head ∧ j < w ∧ w ≤ 8 ∧ w < (m.reg 12).toNat ∧ (firstByte m).toNat = pre + w ∧
  (∀ i : Fin 32, i.val ∈ keepRegs → mh.reg i = m.reg i) ∧
  mh.reg 2 = m.reg 2 - 16 ∧ mh.reg 8 = m.reg 2 ∧
  mh.reg 11 = m.reg 11 + BitVec.ofNat 64 (w + 1) ∧ mh.reg 14 = BitVec.ofNat 64 (w + 1) ∧
  mh.reg 15 = m.reg 11 + BitVec.ofNat 64 (1 + j) ∧
  mh.reg 13 = BitVec.ofNat 64
    (bigEndian (((bytesOf m (m.reg 11) (m.reg 12).toNat).drop 1).take j)) ∧
  (∀ t < 8, mh.mem (m.reg 2 - 16 + BitVec.ofNat 64 (8 + t)) = some (byteOf (m.reg 1) t)) ∧
  (∀ t < 8, mh.mem (m.reg 2 - 16 + BitVec.ofNat 64 t) = some (byteOf (m.reg 8) t)) ∧
  SameOutside (InRange (m.reg 2 - 16) 16) m mh

/-- The loop-head environment: `var 32 = j`, `var 33` = the caller's `s0`. -/
def envL (m mh : Machine) (j : Nat) : Env :=
  (entryEnv mh ((shape m).map (·.1))).setVars 32
    fun k => if k = 0 then BitVec.ofNat 64 j else m.reg 8

def accSym : Sym := .bin .or (.bin .sll (.var 13) (.lit 8)) (.initx 1 1 (.var 32) 1 1)
def retT : Sym := .bin .and (.var 1) (.lit 18446744073709551614)
def endSym : Sym := .bin .add (.ptr 1 2) (.var 32)

/-- The back edge of a loop run. -/
abbrev BackOK (head : Nat) (l : Leaf) : Prop :=
  l.exit = .at head ∧ l.conds = [.ne endSym (.var 11)] ∧
  l.obligs = [.inBounds 1 1 (.var 32) 1 1] ∧ l.S.steps = 5 ∧ l.S.mem = [] ∧
  l.S.regions = regionsR ∧ l.S.reg 2 = .ptr 0 0 ∧ l.S.reg 8 = .ptr 0 16 ∧
  l.S.reg 10 = .ptr 2 0 ∧ l.S.reg 11 = .var 11 ∧ l.S.reg 14 = .var 14 ∧ l.S.reg 15 = endSym ∧
  l.S.reg 13 = accSym ∧ ∀ i ∈ varRegs, l.S.reg i = .var i

/-- A return of a loop run, with its last condition and outcome view. -/
abbrev ExitOK (l : Leaf) (c : SBool) (v : Nat → Option (Sym × Nat)) : Prop :=
  l.exit = .ret retT ∧ l.conds = [.eq endSym (.var 11), c] ∧
  l.obligs = [.inBounds 1 1 (.var 32) 1 1, .aligned retT 4] ∧ l.S.steps ≤ 17 ∧
  l.S.regions = regionsR ∧ savedOK l.S (.var 33) = true ∧ viewOK l.S.mem v = true

abbrev LoopLeaf (head : Nat) (lst : Bool) (l : Leaf) : Prop :=
  BackOK head l ∨ ExitOK l (.ltu (.var 12) (.bin .add accSym (.var 14))) errView ∨
  ExitOK l (.geu (.var 12) (.bin .add accSym (.var 14)))
    (succView (.var 11) accSym (.lit (if lst then 1 else 0)) (.bin .add accSym (.var 14)))

theorem leavesL1 : ∀ l ∈ runL1_leaves, LoopLeaf loopHead1 false l := by decide
theorem leavesL2 : ∀ l ∈ runL2_leaves, LoopLeaf loopHead2 true l := by decide

theorem envL_var {m mh : Machine} {j : Nat} (i : Fin 32) : (envL m mh j).vars i.val = mh.reg i := by
  simp only [envL, Env.setVars]
  rw [if_neg (by omega)]
  exact entryEnv_var mh _ i

theorem inv_init {m mh : Machine} (hpre : PreAt image m) {pre head w j : Nat}
    (hI : Inv m pre head w j mh) :
    ∀ r k, r < regionsR.length → k < (envL m mh j).size r →
      mh.mem ((envL m mh j).base r + BitVec.ofNat 64 k) = some ((envL m mh j).byte0 r k) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hfra, hfrs, hso⟩ := hI
  have hinp := hpre.2.2.2.2.1
  have hout := hpre.2.2.2.2.2.2.2.1
  intro r k hr hk
  have hb : ∀ x, mh.mem ((envL m mh j).base r + BitVec.ofNat 64 k) = some x →
      mh.mem ((envL m mh j).base r + BitVec.ofNat 64 k) = some ((envL m mh j).byte0 r k) := by
    intro x hx
    rw [hx]
    simp [envL, Env.setVars, Env.byte0, Env.base, entryEnv] at hx ⊢
    simp [hx]
  simp only [regionsR, List.length_cons, List.length_nil] at hr
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr3 with rfl | rfl | rfl
  · have hk : k < 16 := by simpa [envL, Env.setVars, Env.size, entryEnv, shape, shapeOf] using hk
    have hb0 : (envL m mh j).base 0 = m.reg 2 - 16 := by
      simp [envL, Env.setVars, Env.base, entryEnv, shape, shapeOf]
    rw [hb0] at hb ⊢
    by_cases h8 : k < 8
    · exact hb _ (hfrs k h8)
    · have := hfra (k - 8) (by omega)
      rw [show 8 + (k - 8) = k by omega] at this
      exact hb _ this
  · have hk : k < (m.reg 12).toNat := by
      simpa [envL, Env.setVars, Env.size, entryEnv, shape, shapeOf] using hk
    have hb1 : (envL m mh j).base 1 = m.reg 11 := by
      simp [envL, Env.setVars, Env.base, entryEnv, shape, shapeOf]
    rw [hb1] at hb ⊢
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hinp k hk)
    exact hb x (by rw [hso _ (pre_notFrame_in hpre hk)]; exact hx)
  · have hk : k < 40 := by simpa [envL, Env.setVars, Env.size, entryEnv, shape, shapeOf] using hk
    have hb2 : (envL m mh j).base 2 = m.reg 10 := by
      simp [envL, Env.setVars, Env.base, entryEnv, shape, shapeOf]
    rw [hb2] at hb ⊢
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hout k hk)
    exact hb x (by rw [hso _ (pre_notFrame_out hpre hk)]; exact hx)

theorem inv_match {m mh : Machine} (hpre : PreAt image m) {pre head w j : Nat}
    (hI : Inv m pre head w j mh) : Match (envL m mh j) SL mh := by
  have hinit := inv_init hpre hI
  obtain ⟨-, -, -, -, -, hkeep, h2, h8, -, -, h15, -, hfra, hfrs, -⟩ := hI
  refine entry_match_vars (by decide) (fun i hi s hs => ?_) (fun r k hr hk => ?_)
    (fun kw hkw t ht => ?_)
  · simp only [ovL] at hs
    by_cases e2 : i.val = 2
    · simp [e2] at hs; subst hs
      have : i = 2 := Fin.ext e2
      subst this
      rw [h2]; simp [Sym.eval, Env.setVars, Env.base, entryEnv, shape, shapeOf]
    by_cases e8 : i.val = 8
    · simp [e8] at hs; subst hs
      have : i = 8 := Fin.ext e8
      subst this
      rw [h8]; simp [Sym.eval, Env.setVars, Env.base, entryEnv, shape, shapeOf, BitVec.sub_add_cancel]
    by_cases e10 : i.val = 10
    · simp [e10] at hs; subst hs
      have : i = 10 := Fin.ext e10
      subst this
      rw [hkeep 10 (by decide)]; simp [Sym.eval, Env.setVars, Env.base, entryEnv, shape, shapeOf]
    by_cases e15 : i.val = 15
    · simp [e15] at hs; subst hs
      have : i = 15 := Fin.ext e15
      subst this
      rw [h15]
      simp only [Sym.eval, BinOp.eval, Env.setVars, Env.base, entryEnv, shape, shapeOf]
      simp only [Nat.le_refl, if_true, Nat.sub_self, List.map_cons, List.map_nil, List.getD_cons_succ,
        List.getD_cons_zero]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add]; omega
    simp [e2, e8, e10, e15] at hs
  · exact Option.isSome_iff_exists.mpr ⟨_, hinit r k hr hk⟩
  · simp only [knownL, List.mem_cons, List.not_mem_nil, or_false] at hkw
    rcases hkw with rfl | rfl
    · have := hfra t ht
      have e1 : mh.reg (Fin.ofNat 32 1) = m.reg 1 := hkeep 1 (by decide)
      simp only [Sym.eval, Env.setVars, Env.byte0, entryEnv, Env.base] at this ⊢
      rw [if_neg (by omega), e1]
      simp [shape, shapeOf] at this ⊢
      simp [this]
    · have := hfrs t ht
      simp only [Sym.eval, Env.setVars, Env.byte0, entryEnv, Env.base] at this ⊢
      simp [shape, shapeOf] at this ⊢
      simp [this]


theorem envL_facts {m mh : Machine} {j : Nat} :
    (envL m mh j).vars 32 = BitVec.ofNat 64 j ∧ (envL m mh j).vars 33 = m.reg 8 ∧
    (envL m mh j).base 0 = m.reg 2 - 16 ∧ (envL m mh j).base 1 = m.reg 11 ∧
    (envL m mh j).base 2 = m.reg 10 ∧ (envL m mh j).size 1 = (m.reg 12).toNat ∧
    (envL m mh j).size 2 = 40 := by
  simp [envL, Env.setVars, Env.base, Env.size, entryEnv, shape, shapeOf]

/-! ## The plan -/

/-- The length bytes `w` and the bytes read `j` at a loop head, off the machine
(`a4 = w + 1`, `a5 = a1 + 1 + j`). -/
def wOf (mh : Machine) : Nat := (mh.reg 14).toNat - 1
def jOf (m mh : Machine) : Nat := (mh.reg 15 - m.reg 11).toNat - 1

theorem inv_ofs {m mh : Machine} {pre head w j : Nat} (hI : Inv m pre head w j mh) :
    wOf mh = w ∧ jOf m mh = j := by
  obtain ⟨-, hjw, hw8, -, -, -, -, -, -, h14, h15, -⟩ := hI
  refine ⟨?_, ?_⟩
  · simp only [wOf, h14, BitVec.toNat_ofNat]; omega
  · rw [jOf, h15, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega

/-- Loop-head assertion: `PreAt image` of the entry machine `m` and `Inv` with `w`, `j` from
`mh`. -/
def AL (pre head : Nat) (m mh : Machine) : Prop :=
  PreAt image m ∧ Inv m pre head (wOf mh) (jOf m mh) mh

def cutL (pre head : Nat) : Cut Machine where
  pc := head
  S := SL
  A := AL pre head
  env := fun m mh => envL m mh (jOf m mh)
  budget := fun m mh => (wOf mh - 1 - jOf m mh) * 5 + 17

/-- The entry: `σ` is the entry machine itself. -/
def cE : Cut Machine where
  pc := entry
  S := S0
  A := fun m mh => mh = m ∧ mh.pc.toNat = entry ∧ PreAt image m
  env := fun _ mh => envE mh
  budget := fun _ _ => bound

def cL1 : Cut Machine := cutL 183 loopHead1
def cL2 : Cut Machine := cutL 247 loopHead2

def vcPlan : Plan Machine image where
  cuts := [cE, cL1, cL2]
  fuel := 100
  leaves := fun pc =>
    if pc = entry then runE_leaves else if pc = loopHead1 then runL1_leaves
    else if pc = loopHead2 then runL2_leaves else []
  callee := fun _ => none
  Post := Post

/-! ## Obligation lemmas and normal forms for `leaf_auto` -/

/-- The return alignment at the entry cut's returns. -/
@[zesu_oblig] theorem ra_oblig {m mh : Machine}
    (h : mh = m ∧ mh.pc.toNat = entry ∧ PreAt image m) :
    (Oblig.aligned retT 4).holds (envE mh) := by
  obtain ⟨rfl, -, hpre⟩ := h
  simpa [Oblig.holds, retT, Sym.eval, BinOp.eval, notOne] using hpre.2.2.1

@[zesu_simp] theorem envE_size1 (m : Machine) : (envE m).size 1 = (m.reg 12).toNat := rfl

@[zesu_simp] theorem envE_vars (m : Machine) (i : Nat) :
    (envE m).vars i = m.reg (Fin.ofNat 32 i) := rfl

/-- The next length byte is in bounds at a loop head: `j < w < len`. -/
@[zesu_oblig] theorem loop_inb_oblig {pre head : Nat} {m mh : Machine}
    (h : AL pre head m mh) :
    (Oblig.inBounds 1 1 (.var 32) 1 1).holds (envL m mh (jOf m mh)) := by
  obtain ⟨-, hjw, hw8, hwl, -⟩ := h.2
  obtain ⟨hv32, -, -, -, -, hs1, -⟩ := envL_facts (m := m) (mh := mh) (j := jOf m mh)
  simp only [Oblig.holds, Sym.eval, hv32, hs1, BitVec.toNat_ofNat]
  omega

/-- The return alignment at a loop exit: `ra` is kept. -/
@[zesu_oblig] theorem loop_ra_oblig {pre head : Nat} {m mh : Machine} {j : Nat}
    (h : AL pre head m mh) : (Oblig.aligned retT 4).holds (envL m mh j) := by
  have hk := h.2.2.2.2.2.2.1 1 (by decide)
  have hra := h.1.2.2.1
  unfold RetAligned at hra
  simp only [Oblig.holds, retT, Sym.eval, BinOp.eval, notOne]
  rw [show (envL m mh j).vars 1 = mh.reg 1 from envL_var 1, hk]
  exact hra

zesu_plan F2 := vcPlan

end ZesuExec.Fn.F2
