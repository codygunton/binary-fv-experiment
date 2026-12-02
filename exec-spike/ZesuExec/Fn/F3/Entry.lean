import ZesuExec.Fn.F3.Lemmas
import ZesuExec.Fn.F3.Image
import ZesuExec.Vc.Tactics
import ZesuExec.Vc.RunWith

/-!
# F3 proof, part 1: the runs, the entry facts, the call of `rlp.decodeItem`

Runs over F3's own image `image` (programme plan S38.5): from the entry through the call of
`rlp.decodeItem` to the returns and the loop head (`runW`, `runWith` with decodeItem's `Summary`:
three error returns, the empty-payload return, the loop entry, at most 118 steps of which 75 are
decodeItem's bound); the loop over the payload bytes (`runL`: back edge 5, exit 20). They are
used over any image `img` that contains `image` (`run_reaches_of_sub`, `runWith_reaches_of_sub`).
The call is discharged in `Proof.lean` by decodeItem's contract over `img` (`F2.Contract img`),
whose precondition `pre_call` gives; `call_state` records the machine after the call
(`CallState`).
-/

namespace ZesuExec.Fn.F3
open ZesuExec ZesuExec.Sym ZesuExec.Machine

/-- `rlp.decodeItem` (F2): at most `F2.bound` instructions; writes the 40-byte outcome `a0`
points to. -/
def decodeItemSum : Summary := ⟨F2.bound, abiClobbers, none, [(10, 40)]⟩

def sums (t : Nat) : Option Summary := if t = F2.entry then some decodeItemSum else none

/-- What the callee leaves outside the caller's regions: decodeItem's frame below F3's. -/
def X (m : Machine) : Word → Prop := InRange (m.reg 2 - 112) 112

sym_runw runW := runWith image sums [loopHead] 64 100 entry S0
sym_run runL := run image [loopHead] 100 loopHead SL

set_option linter.unusedSimpArgs false

/-! ## Runs over a sub-image as `Reaches` steps -/

/-- `run_reaches` for a run evaluated over `ev`, for a machine over any `img` that contains `ev`
(`run_sound_of_sub`). -/
theorem run_reaches_of_sub {ev img : Image} (hev : ev.Sub img) {cuts : List Nat} {fuel pc : Nat}
    {S : SState} {ls : List Leaf} {env : Env} {m : Machine} {b : Nat} {Q : Machine → Prop}
    (h : run ev cuts fuel pc S = some ls) (hwf : Env.WF env S) (hm : Match env S m)
    (hpc : m.pc.toNat = pc) (hro : RodataLoaded img m)
    (hleaf : ∀ l ∈ ls, (∀ c ∈ l.conds, c.eval env = true) →
      (∀ o ∈ l.obligs, o.holds env) ∧ l.S.steps - S.steps ≤ b ∧
      ∀ m', Match env l.S m' → ExitOk env l.exit m' → SameOutside (InWritable env S) m m' →
        Reaches img (b - (l.S.steps - S.steps)) Q m') :
    Reaches img b Q m := by
  obtain ⟨l, hl, hc, hr⟩ := run_sound_of_sub hev h hwf hm hpc hro
  obtain ⟨hob, hb, hk⟩ := hleaf l hl hc
  obtain ⟨m', hrun, hm', hex, hfr⟩ := hr hob
  obtain ⟨k, m'', hk', hrun', hQ⟩ := hk m' hm' hex hfr
  exact ⟨_, m'', by omega, hrun.trans hrun', hQ⟩

/-- `runWith_reaches` for a run evaluated over `ev`, for a machine over any `img` that contains
`ev` (`runWith_sound_of_sub`). -/
theorem runWith_reaches_of_sub {ev img : Image} (hev : ev.Sub img) {sums : Nat → Option Summary}
    {cuts : List Nat} {F0 fuel pc : Nat} {X : Word → Prop}
    {Qc : CallRec → Machine → Machine → Prop} {S : SState} {ls : List LeafW} {env : Env}
    {m : Machine} {b : Nat} {Q : Machine → Prop}
    (h : runWith ev sums cuts F0 fuel pc S = some ls)
    (hcall : ∀ l ∈ ls, ∀ c ∈ l.calls, CallHyp img X Qc env S m F0 c)
    (hwf : Env.WF env S) (hm : Match env S m) (hpc : m.pc.toNat = pc) (hro : RodataLoaded img m)
    (hleaf : ∀ l ∈ ls, ∀ env', Env.Agree env env' F0 l.wr →
      (∀ c ∈ l.leaf.conds, c.eval env' = true) →
      (∀ o ∈ l.leaf.obligs, o.holds env') ∧ l.leaf.S.steps - S.steps ≤ b ∧
      ((∀ c ∈ l.calls, CallFact img X Qc env F0 env' l.wr c) → ∀ m', Match env' l.leaf.S m' →
        ExitOk env' l.leaf.exit m' → SameOutside (FootW env S X) m m' →
        Reaches img (b - (l.leaf.S.steps - S.steps)) Q m')) :
    Reaches img b Q m := by
  obtain ⟨l, hl, env', hag, -, hc, himp⟩ := runWith_sound_of_sub hev h hcall hwf hm hpc hro
  obtain ⟨hob, hb, hk⟩ := hleaf l hl env' hag hc
  obtain ⟨hf, k, m', hkle, hr, hm', he, hfo, -⟩ := himp hob
  obtain ⟨k₂, m'', hk₂, hr₂, hQ⟩ := hk hf m' hm' he hfo
  exact ⟨k + k₂, m'', by omega, hr.trans hr₂, hQ⟩

/-! ## Facts from `Pre` -/

/-- The entry facts of `PreAt img` but `RodataLoaded img`, with names. -/
structure Entry (m : Machine) : Prop where
  stack : StackOk m 112
  ra : RetAligned m
  resW : Machine.writable (m.reg 10).toNat 16 = true
  resA : (m.reg 10).toNat % 8 = 0
  resP : ∀ j < 16, (m.mem (m.reg 10 + BitVec.ofNat 64 j)).isSome
  slW : Machine.writable (m.reg 11).toNat 16 = true
  slA : (m.reg 11).toNat % 8 = 0
  slP : ∀ j < 16, (m.mem (m.reg 11 + BitVec.ofNat 64 j)).isSome
  inR : Machine.readable (wordAt m (m.reg 11)).toNat (wordAt m (m.reg 11 + 8)).toNat = true
  inP : ∀ j < (wordAt m (m.reg 11 + 8)).toNat,
    (m.mem (wordAt m (m.reg 11) + BitVec.ofNat 64 j)).isSome
  d1 : Disjoint (wordAt m (m.reg 11), (wordAt m (m.reg 11 + 8)).toNat) (m.reg 10, 16)
  d2 : Disjoint (wordAt m (m.reg 11), (wordAt m (m.reg 11 + 8)).toNat) (m.reg 11, 16)
  d3 : Disjoint (wordAt m (m.reg 11), (wordAt m (m.reg 11 + 8)).toNat) (m.reg 2 - 112, 112)
  d4 : Disjoint (m.reg 10, 16) (m.reg 11, 16)
  d5 : Disjoint (m.reg 10, 16) (m.reg 2 - 112, 112)
  d6 : Disjoint (m.reg 11, 16) (m.reg 2 - 112, 112)

theorem Entry.of_pre {img : Image} {m : Machine} (h : PreAt img m) : Entry m := by
  obtain ⟨-, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  exact ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

/-- Stack addresses as numbers. -/
theorem Entry.sp {m : Machine} (e : Entry m) {k : Nat} (hk : k ≤ 112) :
    (m.reg 2 - BitVec.ofNat 64 k).toNat = (m.reg 2).toNat - k := by
  have := e.stack.2.1
  unfold Layout.ramLo at this
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem Entry.sp112 {m : Machine} (e : Entry m) : (m.reg 2 - 112).toNat = (m.reg 2).toNat - 112 :=
  e.sp (k := 112) (by decide)

theorem Entry.sp96 {m : Machine} (e : Entry m) : (m.reg 2 - 96).toNat = (m.reg 2).toNat - 96 :=
  e.sp (k := 96) (by decide)

theorem Entry.ram {m : Machine} (e : Entry m) :
    Layout.ramLo + 112 ≤ (m.reg 2).toNat ∧ (m.reg 2).toNat ≤ Layout.ramHi ∧ (m.reg 2).toNat % 16 = 0 :=
  ⟨e.stack.2.1, e.stack.2.2.1, e.stack.1⟩

theorem Entry.slLoad {m : Machine} (e : Entry m) (k : Nat) (hk : k = 0 ∨ k = 8) :
    m.load (m.reg 11 + BitVec.ofNat 64 k) 8 = some (wordAt m (m.reg 11 + BitVec.ofNat 64 k)) := by
  have hw := e.slW
  simp [Machine.writable, Machine.inRange, Layout.ramLo, Layout.ramHi] at hw
  have ha : (m.reg 11 + BitVec.ofNat 64 k).toNat = (m.reg 11).toNat + k := toNat_add_ofNat (by omega)
  obtain ⟨v, hv⟩ := load_some (m := m) (a := m.reg 11 + BitVec.ofNat 64 k) (n := 8)
    (by rw [ha]; have := e.slA; omega)
    (by rw [ha]; simp [Machine.readable, Machine.inRange, Layout.ramLo, Layout.ramHi]; omega)
    (fun t ht => by
      rw [ofNat_add_ofNat]; exact e.slP (k + t) (by omega))
  simp [wordAt, hv]

theorem Entry.wf {m : Machine} (e : Entry m) (mh : Machine) (ov : Nat → Option Sym) (ks : List Write) :
    Env.WF (entryEnv mh ((shape m).map (·.1))) (entryState ov regionsR ks) := by
  have h96 := e.sp96
  have h112 := e.sp112
  obtain ⟨hlo, hhi, hal⟩ := e.ram
  have hrw := e.resW; have hsw := e.slW; have hrd := e.inR
  have hd1 := e.d1; have hd2 := e.d2; have hd3 := e.d3; have hd4 := e.d4; have hd5 := e.d5
  have hd6 := e.d6
  unfold Fn.Disjoint at hd1 hd2 hd3 hd4 hd5 hd6
  simp only [h112] at hd1 hd2 hd3 hd4 hd5 hd6
  refine entry_wf (shape m) ?_ ?_
  · simp only [shape, shapeOf, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl)
    · refine ⟨by simp [frameR], by simp [frameR, h96]; omega, ?_⟩
      simp [frameR, Machine.writable, Machine.inRange, h96]
      simp [Layout.ramLo, Layout.ramHi] at hlo hhi ⊢; omega
    · exact ⟨by simp [sliceR], by simpa [sliceR] using e.slA, by simpa [sliceR] using hsw⟩
    · exact ⟨by simp [resR], by simpa [resR] using e.resA, by simpa [resR] using hrw⟩
    · exact ⟨by simp [inputR], by simp [inputR, Nat.mod_one], by simpa [inputR] using hrd⟩
  · simp only [shape, shapeOf, List.map_cons, List.map_nil, List.pairwise_cons,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true, Fn.Disjoint, h96]
    simp [Machine.writable, Machine.inRange, Layout.ramLo, Layout.ramHi] at hrw hsw
    refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, ?_⟩
    intro _ h; exact h.elim

theorem Entry.fit {m : Machine} (e : Entry m) : ∀ p ∈ shape m, p.1.1.toNat + p.1.2 < 2 ^ 64 := by
  have h96 := e.sp96
  obtain ⟨hlo, hhi, -⟩ := e.ram
  have hrw := e.resW; have hsw := e.slW; have hrd := e.inR
  simp only [shape, shapeOf, List.mem_cons, List.not_mem_nil, or_false]
  simp [Machine.readable, Machine.writable, Machine.inRange, Layout.rodataLo, Layout.rodataHi,
    Layout.inputLo, Layout.inputHi, Layout.ramLo, Layout.ramHi] at hrd hsw hrw hlo hhi
  rintro p (rfl | rfl | rfl | rfl) <;> simp [h96] <;> omega

/-- The writable regions are the frame, the slice and the result. -/
theorem Entry.writable {m mh : Machine} (e : Entry m) {ov : Nat → Option Sym} {ks : List Write}
    {a : Word} (ha : InWritable (entryEnv mh ((shape m).map (·.1))) (entryState ov regionsR ks) a) :
    InRange (m.reg 10) 16 a ∨ InRange (m.reg 11) 16 a ∨ InRange (m.reg 2 - 112) 112 a := by
  obtain ⟨p, hp, hw, hin⟩ := inWritable_entry (shape := shape m) ha e.fit
  simp only [shape, shapeOf, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · right; right
    simp only [InRange, e.sp96, e.sp112] at hin ⊢; omega
  · exact .inr (.inl hin)
  · exact .inl hin
  · simp [inputR] at hw

/-- Two region addresses are equal when their sums are, without wrap. -/
theorem addr_eq {a b : Word} {i j : Nat} (ha : a.toNat + i < 2 ^ 64) (hb : b.toNat + j < 2 ^ 64)
    (h : a.toNat + i = b.toNat + j) : a + BitVec.ofNat 64 i = b + BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat ha, toNat_add_ofNat hb, h]

def envE (m : Machine) : Env := entryEnv m ((shape m).map (·.1))

theorem envE_facts (m : Machine) :
    (envE m).base 0 = m.reg 2 - 96 ∧ (envE m).base 1 = m.reg 11 ∧ (envE m).base 2 = m.reg 10 ∧
    (envE m).base 3 = wordAt m (m.reg 11) ∧ (envE m).size 0 = 96 ∧ (envE m).size 1 = 16 ∧
    (envE m).size 2 = 16 ∧ (envE m).size 3 = (wordAt m (m.reg 11 + 8)).toNat := by
  simp [envE, Env.base, Env.size, entryEnv, shape, shapeOf]

/-- Frame byte `k` is stack byte `16 + k` of `StackOk m 112`. -/
theorem Entry.frameP {m : Machine} (e : Entry m) {k : Nat} (hk : k < 96) :
    (m.mem (m.reg 2 - 96 + BitVec.ofNat 64 k)).isSome := by
  have h := e.stack.2.2.2 (16 + k) (by omega)
  obtain ⟨hlo, hhi, -⟩ := e.ram
  unfold Layout.ramLo at hlo; unfold Layout.ramHi at hhi
  rwa [addr_eq (a := m.reg 2 - BitVec.ofNat 64 112) (b := m.reg 2 - 96) (i := 16 + k) (j := k)
    (by rw [e.sp (by decide)]; omega) (by rw [e.sp96]; omega)
    (by rw [e.sp (by decide), e.sp96]; omega)] at h

theorem Entry.match0 {m : Machine} (e : Entry m) : Match (envE m) S0 m := by
  obtain ⟨hb0, hb1, hb2, hb3, hs0, hs1, hs2, hs3⟩ := envE_facts m
  refine entry_match (fun i hi s hs => ?_) (fun r j hr hj => ?_) ?_
  · simp only [ov] at hs
    by_cases h2 : i.val = 2
    · simp only [h2, if_true, Option.some.injEq] at hs
      subst hs
      have : i = 2 := Fin.ext h2
      subst this
      show (Sym.ptr 0 96).eval (envE m) = _
      simp [Sym.eval, hb0, BitVec.sub_add_cancel]
    by_cases h11 : i.val = 11
    · simp [h11] at hs
      subst hs
      have : i = 11 := Fin.ext h11
      subst this
      show (Sym.ptr 1 0).eval (envE m) = _
      simp [Sym.eval, hb1]
    by_cases h10 : i.val = 10
    · simp [h10] at hs
      subst hs
      have : i = 10 := Fin.ext h10
      subst this
      show (Sym.ptr 2 0).eval (envE m) = _
      simp [Sym.eval, hb2]
    simp [h2, h11, h10] at hs
  · show (m.mem ((envE m).base r + BitVec.ofNat 64 j)).isSome
    simp only [regionsR, List.length_cons, List.length_nil] at hr
    have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    change j < (envE m).size r at hj
    rcases hr4 with rfl | rfl | rfl | rfl
    · rw [hb0]; rw [hs0] at hj; exact e.frameP hj
    · rw [hb1]; rw [hs1] at hj; exact e.slP j hj
    · rw [hb2]; rw [hs2] at hj; exact e.resP j hj
    · rw [hb3]; rw [hs3] at hj; exact e.inP j hj
  · intro w hw t ht
    simp only [List.mem_singleton] at hw
    subst hw
    have hl := load_bytes (e.slLoad 0 (.inl rfl)) (by decide) t ht
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hl
    change ((m.mem ((envE m).base 1 + BitVec.ofNat 64 (0 + t))).getD 0) = _
    rw [hb1, Nat.zero_add, hl]
    simp only [Option.getD_some, Sym.eval]
    rw [show (entryEnv m ((shape m).map (·.1))).base 3 = wordAt m (m.reg 11) from hb3]
    simp

/-! ## The call of `rlp.decodeItem` -/

/-- The read-only bytes of an image with `Image.RoRange` lie below RAM. -/
theorem rodata_lt {img : Image} [Image.RoRange img] :
    ∀ a b, img.rodataByte? a = some b → a < Layout.ramLo := by
  intro a b h
  have := (Image.RoRange.range h).2; unfold Layout.rodataHi at this; unfold Layout.ramLo; omega

def calleeVars : List Nat := [21, 22, 23, 24, 25, 26, 27]

/-- The leaf of `runE` at the call. -/
abbrev CallLeaf (lS : SState) : Prop :=
  lS.reg 1 = .lit addr% F3 + 0x44 ∧ lS.reg 2 = .ptr 0 0 ∧ lS.reg 8 = .ptr 0 96 ∧
  lS.reg 9 = .ptr 2 0 ∧ lS.reg 10 = .ptr 0 8 ∧ lS.reg 11 = .ptr 3 0 ∧ lS.reg 12 = .init 1 8 8 ∧
  lS.reg 18 = .ptr 1 0 ∧ lS.reg 19 = .ptr 3 0 ∧ lS.reg 20 = .init 1 8 8 ∧
  (∀ i ∈ calleeVars, lS.reg i = .var i) ∧
  lS.mem = [⟨0, 48, 8, .var 20⟩, ⟨0, 56, 8, .var 19⟩, ⟨0, 64, 8, .var 18⟩, ⟨0, 72, 8, .var 9⟩,
    ⟨0, 80, 8, .var 8⟩, ⟨0, 88, 8, .var 1⟩] ∧ lS.regions = regionsR

theorem callsW₁ : ∀ l ∈ runW_leaves, ∀ c ∈ l.calls, CallLeaf c.S ∧ c.target = F2.entry ∧
    c.ret = retPc ∧ c.conds = [] ∧ c.prevWr = [] := by decide

theorem callsW₂ : ∀ l ∈ runW_leaves, ∀ c ∈ l.calls, c.wr = [(0, 8, 40)] ∧ c.F = 64 ∧
    c.bound = F2.bound ∧ c.result = none ∧ c.S.okB 64 [] = true ∧ c.keptB = true := by decide

/-- The one summarised call on every path of `runW`: its state is the legacy call leaf's. -/
theorem callsW : ∀ l ∈ runW_leaves, ∀ c ∈ l.calls, CallLeaf c.S ∧ c.target = F2.entry ∧
    c.ret = retPc ∧ c.conds = [] ∧ c.prevWr = [] ∧ c.wr = [(0, 8, 40)] ∧ c.F = 64 ∧
    c.bound = F2.bound ∧ c.result = none ∧ c.S.okB 64 [] = true ∧ c.keptB = true :=
  fun l hl c hc =>
    let ⟨a1, a2, a3, a4, a5⟩ := callsW₁ l hl c hc
    let ⟨b1, b2, b3, b4, b5, b6⟩ := callsW₂ l hl c hc
    ⟨a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, b6⟩

theorem len_eval {m : Machine} (e : Entry m) :
    (Sym.init 1 8 8).eval (envE m) = wordAt m (m.reg 11 + 8) := by
  have hsw := e.slW
  simp only [Machine.writable, Machine.inRange, Layout.ramLo, Layout.ramHi, Bool.and_eq_true,
    decide_eq_true_eq] at hsw
  have hl : m.load (m.reg 11 + BitVec.ofNat 64 8) 8 = some (wordAt m (m.reg 11 + 8)) :=
    e.slLoad 8 (.inr rfl)
  have h1 : 1 < ((shape m).map (·.1)).length := by simp [shape, shapeOf]
  have hreg : (((shape m).map (·.1))[1]'h1).1 = m.reg 11 := by simp [shape, shapeOf]
  have := init_eval_load (regs := (shape m).map (·.1)) (r := 1) (off := 8) (n := 8) h1
    (by rw [hreg]; exact hl) (by rw [hreg]; omega)
  unfold envE; exact this

/-- Registers at the call. -/
theorem call_regs {m m1 : Machine} (e : Entry m) {lS : SState} (hm1 : Match (envE m) lS m1)
    (hok : CallLeaf lS) :
    m1.reg 1 = BitVec.ofNat 64 addr% F3 + 0x44 ∧ m1.reg 2 = m.reg 2 - 96 ∧ m1.reg 8 = m.reg 2 ∧
    m1.reg 9 = m.reg 10 ∧ m1.reg 10 = m.reg 2 - 96 + BitVec.ofNat 64 8 ∧
    m1.reg 11 = wordAt m (m.reg 11) ∧ m1.reg 12 = wordAt m (m.reg 11 + 8) ∧
    m1.reg 18 = m.reg 11 ∧ m1.reg 19 = wordAt m (m.reg 11) ∧ m1.reg 20 = wordAt m (m.reg 11 + 8) ∧
    ∀ i : Fin 32, i.val ∈ calleeVars → m1.reg i = m.reg i := by
  obtain ⟨r1, r2, r8, r9, r10, r11, r12, r18, r19, r20, rv, -⟩ := hok
  obtain ⟨hb0, hb1, hb2, hb3, -⟩ := envE_facts m
  have g : ∀ i : Fin 32, m1.reg i = (lS.reg i.val).eval (envE m) := fun i => (hm1.regs i).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_⟩
  · rw [g 1]; show (lS.reg 1).eval _ = _; rw [r1]; rfl
  · rw [g 2]; show (lS.reg 2).eval _ = _; rw [r2]; simp [Sym.eval, hb0]
  · rw [g 8]; show (lS.reg 8).eval _ = _; rw [r8]; simp [Sym.eval, hb0, BitVec.sub_add_cancel]
  · rw [g 9]; show (lS.reg 9).eval _ = _; rw [r9]; simp [Sym.eval, hb2]
  · rw [g 10]; show (lS.reg 10).eval _ = _; rw [r10]; simp [Sym.eval, hb0]
  · rw [g 11]; show (lS.reg 11).eval _ = _; rw [r11]; simp [Sym.eval, hb3]
  · rw [g 12]; show (lS.reg 12).eval _ = _; rw [r12]; exact len_eval e
  · rw [g 18]; show (lS.reg 18).eval _ = _; rw [r18]; simp [Sym.eval, hb1]
  · rw [g 19]; show (lS.reg 19).eval _ = _; rw [r19]; simp [Sym.eval, hb3]
  · rw [g 20]; show (lS.reg 20).eval _ = _; rw [r20]; exact len_eval e
  · rw [g i, rv i.val hi]; exact entryEnv_var m _ i

theorem Entry.inputFit {m : Machine} (e : Entry m) :
    (wordAt m (m.reg 11)).toNat + (wordAt m (m.reg 11 + 8)).toNat < 2 ^ 64 := by
  have := e.fit _ (show ((wordAt m (m.reg 11), (wordAt m (m.reg 11 + 8)).toNat), inputR) ∈ shape m
    by simp [shape, shapeOf])
  simpa using this

/-- decodeItem's precondition at the call, over any image `img`. -/
theorem pre_call {img : Image} [Image.RoRange img] {m m1 : Machine} (e : Entry m)
    (hro : RodataLoaded img m) {lS : SState} (hm1 : Match (envE m) lS m1)
    (hok : CallLeaf lS) (hp1 : Preserved m m1) : F2.PreAt img m1 := by
  obtain ⟨r1, r2, -, -, r10, r11, r12, -⟩ := call_regs e hm1 hok
  have h96 := e.sp96
  have h112 := e.sp112
  obtain ⟨hlo, hhi, hal⟩ := e.ram
  unfold Layout.ramLo at hlo; unfold Layout.ramHi at hhi
  have hout : (m1.reg 10).toNat = (m.reg 2).toNat - 88 := by
    rw [r10, toNat_add_ofNat (by rw [h96]; omega), h96]; omega
  have hfr : (m1.reg 2 - 16).toNat = (m.reg 2).toNat - 112 := by
    rw [r2, BitVec.toNat_sub, h96]; simp; omega
  have hd3 := e.d3
  unfold Fn.Disjoint at hd3; simp only [h112] at hd3
  have hfit := e.inputFit
  refine ⟨RodataLoaded.preserved hro hp1 rodata_lt, ⟨?_, ?_, ?_, fun j hj => ?_⟩, ?_, ?_, fun j hj => ?_, ?_, ?_,
    fun j hj => ?_, ?_, ?_, ?_⟩
  · rw [r2, h96]; omega
  · rw [r2, h96]; unfold Layout.ramLo; omega
  · rw [r2, h96]; unfold Layout.ramHi; omega
  · apply hp1.1
    have := e.stack.2.2.2 j (by omega)
    rwa [addr_eq (a := m.reg 2 - BitVec.ofNat 64 112) (b := m1.reg 2 - BitVec.ofNat 64 16)
      (i := j) (j := j) (by rw [e.sp (by decide)]; omega)
      (by rw [r2]; rw [show (m.reg 2 - 96 - BitVec.ofNat 64 16).toNat = (m.reg 2).toNat - 112 by
        rw [BitVec.toNat_sub, h96]; simp; omega]; omega)
      (by rw [e.sp (by decide), r2, show (m.reg 2 - 96 - BitVec.ofNat 64 16).toNat =
        (m.reg 2).toNat - 112 by rw [BitVec.toNat_sub, h96]; simp; omega])] at this
  · unfold RetAligned; rw [r1]; decide
  · rw [r11, r12]; exact e.inR
  · rw [r11]; rw [r12] at hj; exact hp1.1 _ (e.inP j hj)
  · simp [Machine.writable, Machine.inRange, hout, Layout.ramLo, Layout.ramHi]; omega
  · rw [hout]; omega
  · apply hp1.1
    have := e.frameP (k := 8 + j) (by omega)
    rwa [addr_eq (a := m.reg 2 - 96) (b := m1.reg 10) (i := 8 + j) (j := j)
      (by rw [h96]; omega) (by rw [hout]; omega) (by rw [h96, hout]; omega)] at this
  · unfold Fn.Disjoint; simp only [r11, r12, hout]; omega
  · unfold Fn.Disjoint; simp only [r11, r12, hfr]; omega
  · unfold Fn.Disjoint; simp only [hout, hfr]; omega

/-- The caller's register saved at frame offset `off`. -/
def savedOf (m : Machine) (off : Nat) : Word :=
  if off = 88 then m.reg 1 else if off = 80 then m.reg 8 else if off = 72 then m.reg 9
  else if off = 64 then m.reg 18 else if off = 56 then m.reg 19 else m.reg 20

/-- The input bytes. -/
abbrev inputOf (m : Machine) : List Byte :=
  bytesOf m (wordAt m (m.reg 11)) (wordAt m (m.reg 11 + 8)).toNat

/-- The machine after decodeItem returned: registers, the saved frame words, decodeItem's
outcome at frame offset 8, the frame present, memory outside the stack as at entry. -/
def CallState (m mh : Machine) : Prop :=
  (∀ i : Fin 32, i.val ∈ calleeVars → mh.reg i = m.reg i) ∧
  mh.reg 2 = m.reg 2 - 96 ∧ mh.reg 8 = m.reg 2 ∧ mh.reg 9 = m.reg 10 ∧ mh.reg 18 = m.reg 11 ∧
  mh.reg 19 = wordAt m (m.reg 11) ∧ mh.reg 20 = wordAt m (m.reg 11 + 8) ∧
  (∀ w ∈ knownR, ∀ t < 8,
    mh.mem (m.reg 2 - 96 + BitVec.ofNat 64 (w.off + t)) = some (byteOf (savedOf m w.off) t)) ∧
  (∃ before : List Byte, before.length = 40 ∧ ∀ k < 40,
    mh.mem (m.reg 2 - 96 + BitVec.ofNat 64 (8 + k)) =
      some (F2.resultByte (wordAt m (m.reg 11)) (inputOf m) before k)) ∧
  (∀ k < 96, (mh.mem (m.reg 2 - 96 + BitVec.ofNat 64 k)).isSome) ∧
  SameOutside (InRange (m.reg 2 - 112) 112) m mh

theorem Entry.init {m : Machine} (e : Entry m) :
    ∀ r j, r < regionsR.length → j < (envE m).size r →
      m.mem ((envE m).base r + BitVec.ofNat 64 j) = some ((envE m).byte0 r j) := by
  intro r j hr hj
  rw [e.match0.mem r j hr hj]
  rfl

theorem bytesOf_congr {m m' : Machine} {a : Word} {n : Nat}
    (h : ∀ j < n, m'.mem (a + BitVec.ofNat 64 j) = m.mem (a + BitVec.ofNat 64 j)) :
    bytesOf m' a n = bytesOf m a n := by
  unfold bytesOf
  apply List.map_congr_left
  intro j hj
  rw [h j (List.mem_range.mp hj)]

/-- Memory after a leaf differs from the start only inside written regions, which `R` covers, and
inside `X ⊆ R`. -/
theorem so_of_leafW {env : Env} {S lS : SState} {m m' : Machine} {R X : Word → Prop}
    (hfr : SameOutside (FootW env S X) m m') (hX : ∀ a, X a → R a) (hm' : Match env lS m')
    (hreg : lS.regions = S.regions)
    (hinit : ∀ r j, r < S.regions.length → j < env.size r → lS.mem.all (·.r != r) = true →
      m.mem (env.base r + BitVec.ofNat 64 j) = some (env.byte0 r j))
    (hR : ∀ r j, r < S.regions.length → j < env.size r → lS.mem.all (·.r != r) = false →
      R (env.base r + BitVec.ofNat 64 j)) :
    SameOutside R m m' := by
  intro a ha
  by_cases hw : InWritable env S a
  · obtain ⟨r, R', j, hR', -, hj, rfl⟩ := hw
    have hr := (List.getElem?_eq_some_iff.mp hR').1
    by_cases hn : lS.mem.all (·.r != r) = true
    · rw [match_nowrite hm' (by rw [hreg]; exact hr) hn hj, hinit r j hr hj hn]
    · exact absurd (hR r j hr hj (by simpa using hn)) ha
  · exact hfr a fun h => h.elim hw fun hx => ha (hX a hx)

/-- From the call leaf over decodeItem's contract to the return point. -/
theorem call_state {m m1 m2 : Machine} (e : Entry m) {lS : SState} (hm1 : Match (envE m) lS m1)
    (hok : CallLeaf lS) (hfr1 : SameOutside (FootW (envE m) S0 (X m)) m m1) (hp1 : Preserved m m1)
    (hpost : F2.Post m1 m2) (hp2 : Preserved m1 m2) :
    CallState m m2 ∧ m2.pc.toNat = retPc := by
  obtain ⟨r1, r2, r8, r9, r10, r11, r12, r18, r19, r20, rv⟩ := call_regs e hm1 hok
  obtain ⟨hret, hso2, hres⟩ := hpost
  have hmem := hok.2.2.2.2.2.2.2.2.2.2.2.1
  have hreg := hok.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hb0, hb1, hb2, hb3, hs0, hs1, hs2, hs3⟩ := envE_facts m
  have h96 := e.sp96
  have h112 := e.sp112
  obtain ⟨hlo, hhi, hal⟩ := e.ram
  unfold Layout.ramLo at hlo; unfold Layout.ramHi at hhi
  have hout : (m1.reg 10).toNat = (m.reg 2).toNat - 88 := by
    rw [r10, toNat_add_ofNat (by rw [h96]; omega), h96]; omega
  have hfr : (m1.reg 2 - 16).toNat = (m.reg 2).toNat - 112 := by
    rw [r2, BitVec.toNat_sub, h96]; simp; omega
  -- m → m1: only the frame changed
  have hso1 : SameOutside (InRange (m.reg 2 - 112) 112) m m1 := by
    refine so_of_leafW hfr1 (fun _ h => h) hm1 hreg (fun r j hr hj _ => e.init r j hr hj)
      fun r j hr hj hn => ?_
    rw [hmem] at hn
    simp only [S0, entryState, regionsR, List.length_cons, List.length_nil] at hr
    have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr4 with rfl | rfl | rfl | rfl
    · rw [hs0] at hj; rw [hb0]
      unfold InRange; rw [toNat_add_ofNat (by rw [h96]; omega), h96, h112]; omega
    all_goals simp at hn
  -- m1 → m2: decodeItem wrote its outcome and its frame
  have hso12 : ∀ a, ¬ InRange (m.reg 2 - 112) 112 a → m2.mem a = m1.mem a := by
    intro a ha
    refine hso2 a fun h => ha ?_
    simp only [InRange, h112] at ha ⊢
    rcases h with h | h <;> simp only [InRange, hout, hfr] at h <;> omega
  -- the input is the same in m1
  have hin1 : bytesOf m1 (wordAt m (m.reg 11)) (wordAt m (m.reg 11 + 8)).toNat = inputOf m := by
    apply bytesOf_congr
    intro j hj
    apply hso1
    have hd3 := e.d3
    have hfit := e.inputFit
    unfold Fn.Disjoint at hd3
    simp only [InRange, h112] at hd3 ⊢
    rw [toNat_add_ofNat (by omega)]; omega
  refine ⟨⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun w hw t ht => ?_, ?_, fun k hk => ?_, ?_⟩, ?_⟩
  · have hcs : i ∈ calleeSaved := by
      simp only [calleeVars, List.mem_cons, List.not_mem_nil, or_false] at hi
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false]
      omega
    rw [hret.2 i hcs]; exact rv i hi
  · rw [hret.2 2 (by decide), r2]
  · rw [hret.2 8 (by decide), r8]
  · rw [hret.2 9 (by decide), r9]
  · rw [hret.2 18 (by decide), r18]
  · rw [hret.2 19 (by decide), r19]
  · rw [hret.2 20 (by decide), r20]
  · -- saved words: outside decodeItem's writes, as the leaf stored them
    have hm0 : ∀ j < 96, m1.mem (m.reg 2 - 96 + BitVec.ofNat 64 j) =
        some (memByte (envE m) lS.mem 0 j) := fun j hj => by
      have := hm1.mem 0 j (by rw [hreg]; decide) (by rw [hs0]; exact hj)
      rwa [hb0] at this
    have hm2 : ∀ j, 48 ≤ j → j < 96 →
        m2.mem (m.reg 2 - 96 + BitVec.ofNat 64 j) = m1.mem (m.reg 2 - 96 + BitVec.ofNat 64 j) := by
      intro j h1 h2
      apply hso2
      rintro (h | h) <;> simp only [InRange, hout, hfr] at h <;>
        rw [toNat_add_ofNat (by rw [h96]; omega), h96] at h <;> omega
    simp only [knownR, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
      rw [hm2 _ (by omega) (by omega), hm0 _ (by omega), hmem] <;>
      simp [memByte_cons, Write.covers, savedOf, Sym.eval, envE, entryEnv] <;>
      simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_cancel_left] <;>
      intro h <;> omega
  · -- decodeItem's outcome
    have hb := hres (inputOf m) (bytesOf m1 (m1.reg 10) 40)
      (by rw [r11, ← hin1]; exact bytesAt_bytesOf fun j hj => hp1.1 _ (by
        exact e.inP j hj))
      (by rw [r12]; simp [bytesOf])
      (bytesAt_bytesOf fun j hj => hp1.1 _ (by
        have := e.frameP (k := 8 + j) (by omega)
        rwa [addr_eq (a := m.reg 2 - 96) (b := m1.reg 10) (i := 8 + j) (j := j)
          (by rw [h96]; omega) (by rw [hout]; omega) (by rw [h96, hout]; omega)] at this))
      (by simp [bytesOf])
    refine ⟨bytesOf m1 (m1.reg 10) 40, by simp [bytesOf], fun k hk => ?_⟩
    have := hb k (by simp [F2.result40]; exact hk)
    rw [addr_eq (a := m.reg 2 - 96) (b := m1.reg 10) (i := 8 + k) (j := k)
      (by rw [h96]; omega) (by rw [hout]; omega) (by rw [h96, hout]; omega), this, r11]
    simp [F2.result40]
  · exact hp2.1 _ (hp1.1 _ (e.frameP hk))
  · intro a ha
    rw [hso12 a ha, hso1 a ha]
  · rw [hret.1, r1]; decide

end ZesuExec.Fn.F3
