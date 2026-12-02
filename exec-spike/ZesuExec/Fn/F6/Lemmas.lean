import ZesuExec.Fn.F6.Regions
import ZesuExec.Fn.F6.Image
import ZesuExec.Fn.F6.Shared
import ZesuExec.Platform

/-!
# Lemmas for the F6 proof

The entry facts (`Entry`), the frame invariant every cut keeps (`Fr`), the environment of a cut
(`envC`), the step from a leaf back to `Fr` (`Fr.of_leaf`), the two callees as machine-level
steps (`dcall` for decodeItem, `ncall` for nextUint64). Reading their results back, the exits and
the walk's one-field steps are in `Exits.lean`.

Over any image `img` containing `F6.image` whose read-only bytes lie in `.rodata` (programme plan
S38.5): `Entry img m` holds `PreAt img m` and those two facts about `img`.
-/

namespace ZesuExec.Fn.F6
open ZesuExec ZesuExec.Sym ZesuExec.Machine

set_option linter.unusedSimpArgs false

variable {img : Image}

/-! ## Entry facts -/

structure Entry (img : Image) (m : Machine) : Prop where
  ro : RodataLoaded img m
  stack : StackOk m 512
  ra : RetAligned m
  inLo : Layout.inputLo ≤ (m.reg 11).toNat
  inHi : (m.reg 11).toNat + (m.reg 12).toNat ≤ Layout.inputHi
  inP : ∀ j < (m.reg 12).toNat, (m.mem (m.reg 11 + BitVec.ofNat 64 j)).isSome
  resW : Machine.writable (m.reg 10).toNat 80 = true
  resA : (m.reg 10).toNat % 8 = 0
  resP : ∀ j < 80, (m.mem (m.reg 10 + BitVec.ofNat 64 j)).isSome
  scrP : ∀ j < 8, (m.mem (BitVec.ofNat 64 Layout.extraParams + BitVec.ofNat 64 j)).isSome
  d1 : Disjoint (m.reg 10, 80) (m.reg 2 - 512, 512)
  d2 : Disjoint (BitVec.ofNat 64 Layout.extraParams, 8) (m.reg 10, 80)
  d3 : Disjoint (BitVec.ofNat 64 Layout.extraParams, 8) (m.reg 2 - 512, 512)
  fits : ∀ input, BytesAt m (m.reg 11) input → input.length = (m.reg 12).toNat → headerFits input
  /-- the read-only bytes of `img` lie in `.rodata` -/
  rr : img.RoRange
  /-- `img` contains F6's code and the constants it reads -/
  sub : image.Sub img

theorem Entry.of_pre {m : Machine} (rr : img.RoRange) (sub : image.Sub img) (h : PreAt img m) :
    Entry img m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, rr, sub⟩

/-- The input bytes. -/
abbrev inputOf (m : Machine) : List Byte := F2.bytesOf m (m.reg 11) (m.reg 12).toNat

/-- The `r` input bytes from offset `o`. -/
def sl (m : Machine) (o r : Nat) : List Byte := ((inputOf m).drop o).take r

/-- Numeric facts of the entry. -/
structure Nums (m : Machine) : Prop where
  spLo : Layout.ramLo + 512 ≤ (m.reg 2).toNat
  spHi : (m.reg 2).toNat ≤ Layout.ramHi
  spA : (m.reg 2).toNat % 16 = 0
  inLo : Layout.inputLo ≤ (m.reg 11).toNat
  inHi : (m.reg 11).toNat + (m.reg 12).toNat ≤ Layout.inputHi
  resLo : Layout.ramLo ≤ (m.reg 10).toNat
  resHi : (m.reg 10).toNat + 80 ≤ Layout.ramHi
  resA : (m.reg 10).toNat % 8 = 0
  d1 : (m.reg 10).toNat + 80 ≤ (m.reg 2).toNat - 512 ∨ (m.reg 2).toNat ≤ (m.reg 10).toNat
  d2 : Layout.extraParams + 8 ≤ (m.reg 10).toNat ∨ (m.reg 10).toNat + 80 ≤ Layout.extraParams
  d3 : Layout.extraParams + 8 ≤ (m.reg 2).toNat - 512 ∨ (m.reg 2).toNat ≤ Layout.extraParams

theorem Entry.sp {m : Machine} (e : Entry img m) {k : Nat} (hk : k ≤ 512) :
    (m.reg 2 - BitVec.ofNat 64 k).toNat = (m.reg 2).toNat - k := by
  have := e.stack.2.1
  unfold Layout.ramLo at this
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem Entry.nums {m : Machine} (e : Entry img m) : Nums m := by
  have hw := e.resW
  simp only [Machine.writable, Machine.inRange, Bool.and_eq_true, decide_eq_true_eq] at hw
  have h1 := e.d1; have h2 := e.d2; have h3 := e.d3
  unfold Fn.Disjoint at h1 h2 h3
  dsimp only at h1 h2 h3
  have hs : (m.reg 2 - 512 : Word).toNat = (m.reg 2).toNat - 512 := e.sp (by decide)
  rw [hs] at h1 h3
  simp only [BitVec.toNat_ofNat, Layout.extraParams] at h2 h3
  refine ⟨e.stack.2.1, e.stack.2.2.1, e.stack.1, e.inLo, e.inHi, hw.1, hw.2, e.resA, ?_, ?_, ?_⟩
  · omega
  · simp only [Layout.extraParams]; omega
  · simp only [Layout.extraParams]; omega

/-- The frame base. -/
abbrev frB (m : Machine) : Word := m.reg 2 - 400

theorem Nums.fr {m : Machine} (n : Nums m) : (frB m).toNat = (m.reg 2).toNat - 400 := by
  have := n.spLo; unfold Layout.ramLo at this
  show (m.reg 2 - BitVec.ofNat 64 400).toNat = _
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem Nums.sp512 {m : Machine} (n : Nums m) : (m.reg 2 - 512).toNat = (m.reg 2).toNat - 512 := by
  have := n.spLo; unfold Layout.ramLo at this
  show (m.reg 2 - BitVec.ofNat 64 512).toNat = _
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem Nums.frj {m : Machine} (n : Nums m) {j : Nat} (hj : j ≤ 512) :
    (frB m + BitVec.ofNat 64 j).toNat = (m.reg 2).toNat - 400 + j := by
  have := n.spLo; have := n.spHi; unfold Layout.ramLo at *; unfold Layout.ramHi at *
  rw [toNat_add_ofNat (by rw [n.fr]; omega), n.fr]

theorem Nums.inj {m : Machine} (n : Nums m) {j : Nat} (hj : j ≤ (m.reg 12).toNat) :
    (m.reg 11 + BitVec.ofNat 64 j).toNat = (m.reg 11).toNat + j := by
  have := n.inHi; unfold Layout.inputHi at this
  exact toNat_add_ofNat (by omega)

theorem Nums.resj {m : Machine} (n : Nums m) {j : Nat} (hj : j ≤ 80) :
    (m.reg 10 + BitVec.ofNat 64 j).toNat = (m.reg 10).toNat + j := by
  have := n.resHi; unfold Layout.ramHi at this
  exact toNat_add_ofNat (by omega)

/-- An input address is not on the stack. -/
theorem Nums.in_not_stack {m : Machine} (n : Nums m) {j : Nat} (hj : j < (m.reg 12).toNat) :
    ¬ InRange (m.reg 2 - 512) 512 (m.reg 11 + BitVec.ofNat 64 j) := by
  have := n.inHi; have := n.spLo
  unfold Layout.inputHi at *; unfold Layout.ramLo at *
  unfold InRange; rw [n.sp512, n.inj (by omega)]; omega

theorem Nums.res_not_stack {m : Machine} (n : Nums m) {j : Nat} (hj : j < 80) :
    ¬ InRange (m.reg 2 - 512) 512 (m.reg 10 + BitVec.ofNat 64 j) := by
  have := n.d1; have := n.spLo; unfold Layout.ramLo at *
  unfold InRange; rw [n.sp512, n.resj (by omega)]; omega

/-- Two addresses are equal when their sums are, without wrap. -/
theorem addr_eq {a b : Word} {i j : Nat} (ha : a.toNat + i < 2 ^ 64) (hb : b.toNat + j < 2 ^ 64)
    (h : a.toNat + i = b.toNat + j) : a + BitVec.ofNat 64 i = b + BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat ha, toNat_add_ofNat hb, h]

/-- Frame byte `k` is stack byte `112 + k`. -/
theorem Nums.fr_stack {m : Machine} (n : Nums m) {k : Nat} (hk : k < 400) :
    frB m + BitVec.ofNat 64 k = m.reg 2 - 512 + BitVec.ofNat 64 (112 + k) := by
  have := n.spLo; have := n.spHi; unfold Layout.ramLo at *; unfold Layout.ramHi at *
  exact addr_eq (by rw [n.fr]; omega) (by rw [n.sp512]; omega) (by rw [n.fr, n.sp512]; omega)

theorem Nums.fr_in_stack {m : Machine} (n : Nums m) {k : Nat} (hk : k < 400) :
    InRange (m.reg 2 - 512) 512 (frB m + BitVec.ofNat 64 k) := by
  unfold InRange; rw [n.frj (by omega), n.sp512]; have := n.spLo; unfold Layout.ramLo at this
  omega

/-! ## Input slices -/

theorem inputOf_length (m : Machine) : (inputOf m).length = (m.reg 12).toNat := by
  simp [F2.bytesOf]

theorem sl_getElem? (m : Machine) {o r t : Nat} (hor : o + r ≤ (m.reg 12).toNat) (ht : t < r) :
    (sl m o r)[t]? = some ((m.mem (m.reg 11 + BitVec.ofNat 64 (o + t))).getD 0) := by
  simp [sl, F2.bytesOf, ht, show o + t < (m.reg 12).toNat by omega, List.getElem?_take]

theorem sl_length (m : Machine) {o r : Nat} (hor : o + r ≤ (m.reg 12).toNat) :
    (sl m o r).length = r := by
  simp [sl, inputOf_length]; omega

/-- A slice of the input read at its address. -/
theorem bytesOf_sl {m m' : Machine} {o r : Nat} (hor : o + r ≤ (m.reg 12).toNat)
    (hsame : ∀ j < (m.reg 12).toNat,
      m'.mem (m.reg 11 + BitVec.ofNat 64 j) = m.mem (m.reg 11 + BitVec.ofNat 64 j)) :
    F2.bytesOf m' (m.reg 11 + BitVec.ofNat 64 o) r = sl m o r := by
  apply List.ext_getElem?
  intro t
  by_cases ht : t < r
  · rw [sl_getElem? m hor ht]
    simp only [F2.bytesOf, List.getElem?_map, List.getElem?_range ht, Option.map_some]
    rw [ofNat_add_ofNat, hsame _ (by omega)]
  · rw [List.getElem?_eq_none (by simp [F2.bytesOf]; omega),
      List.getElem?_eq_none (by rw [sl_length m hor]; omega)]

theorem sl_drop (m : Machine) (o r c : Nat) : (sl m o r).drop c = sl m (o + c) (r - c) := by
  simp [sl, List.drop_take, List.drop_drop, Nat.add_comm]

theorem sl_nil {m : Machine} {o r : Nat} (hor : o + r ≤ (m.reg 12).toNat) :
    sl m o r = [] ↔ r = 0 := by
  rw [← List.length_eq_zero_iff, sl_length m hor]

/-! ## The environment at a cut -/

/-- The caller's register saved at frame offset `392 - 8 k`. -/
def savedVal (m : Machine) (k : Nat) : Word := m.reg (Fin.ofNat 32 (savedRegs.getD k 0))

/-- Environment at a cut: `var 32 = c`, `var (33 + k)` the saved registers. -/
def envC (m mh : Machine) (c : Word) : Env :=
  (entryEnv mh ((shape m).map (·.1))).setVars 32 fun k => if k = 0 then c else savedVal m (k - 1)

structure EnvFacts (m mh : Machine) (c : Word) : Prop where
  b0 : (envC m mh c).base 0 = frB m
  b1 : (envC m mh c).base 1 = m.reg 10
  b2 : (envC m mh c).base 2 = m.reg 11
  s0 : (envC m mh c).size 0 = 400
  s1 : (envC m mh c).size 1 = 80
  s2 : (envC m mh c).size 2 = (m.reg 12).toNat
  v32 : (envC m mh c).vars 32 = c
  vs : ∀ k < 10, (envC m mh c).vars (33 + k) = savedVal m k
  v : ∀ i : Fin 32, (envC m mh c).vars i.val = mh.reg i
  by0 : ∀ r j, (envC m mh c).byte0 r j = (mh.mem ((envC m mh c).base r + BitVec.ofNat 64 j)).getD 0

theorem envC_facts (m mh : Machine) (c : Word) : EnvFacts m mh c := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k hk => ?_, fun i => ?_, fun r j => rfl⟩
  · simp [envC, Env.setVars, Env.base, entryEnv, shape, shapeOf]
  · simp [envC, Env.setVars, Env.base, entryEnv, shape, shapeOf]
  · simp [envC, Env.setVars, Env.base, entryEnv, shape, shapeOf]
  · simp [envC, Env.setVars, Env.size, entryEnv, shape, shapeOf]
  · simp [envC, Env.setVars, Env.size, entryEnv, shape, shapeOf]
  · simp [envC, Env.setVars, Env.size, entryEnv, shape, shapeOf]
  · simp [envC, Env.setVars]
  · simp only [envC, Env.setVars]
    rw [if_pos (by omega), if_neg (by omega)]
    congr 1; omega
  · simp only [envC, Env.setVars]
    rw [if_neg (by omega)]
    exact entryEnv_var mh _ i

theorem eval_var_saved (m mh : Machine) (c : Word) (k : Nat) (hk : k < 10) :
    (Sym.var (33 + k)).eval (envC m mh c) = savedVal m k := (envC_facts m mh c).vs k hk

/-! ## Well-formedness -/

theorem Nums.wf {m : Machine} (n : Nums m) (mh : Machine) (c : Word) (ov : Nat → Option Sym)
    (ks : List Write) : Env.WF (envC m mh c) (entryState ov regionsR ks) := by
  have hf := n.fr
  have := n.spLo; have := n.spHi; have := n.inLo; have := n.inHi; have := n.resLo
  have := n.resHi; have := n.resA; have := n.spA; have := n.d1
  refine F2.setVars_wf (entry_wf (shape m) ?_ ?_) _ _
  · simp only [shape, shapeOf, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl)
    · refine ⟨by simp [frameR], by simp [frameR, hf]; omega, ?_⟩
      simp [frameR, Machine.writable, Machine.inRange, hf]
      simp [Layout.ramLo, Layout.ramHi] at *; omega
    · refine ⟨by simp [resR], by simpa [resR] using n.resA, ?_⟩
      simp [resR, Machine.writable, Machine.inRange]; simp [Layout.ramLo, Layout.ramHi] at *; omega
    · refine ⟨by simp [inputR], by simp [inputR, Nat.mod_one], ?_⟩
      simp [inputR, Machine.readable, Machine.inRange]
      simp [Layout.inputLo, Layout.inputHi] at *; omega
  · simp only [shape, shapeOf, List.map_cons, List.map_nil, List.pairwise_cons,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true, Fn.Disjoint, hf]
    simp [Layout.ramLo, Layout.ramHi, Layout.inputLo, Layout.inputHi] at *
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega

theorem Nums.fit {m : Machine} (n : Nums m) : ∀ p ∈ shape m, p.1.1.toNat + p.1.2 < 2 ^ 64 := by
  have hf := n.fr
  have h1 := n.spHi; have h2 := n.inHi; have h3 := n.resHi; have h0 := n.spLo
  simp only [Layout.ramHi, Layout.inputHi, Layout.ramLo] at h0 h1 h2 h3
  simp only [shape, shapeOf, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl) <;> simp [hf] <;> omega

/-- The writable regions are the frame and the result. -/
theorem Nums.writable {m mh : Machine} (n : Nums m) {c : Word} {ov : Nat → Option Sym}
    {ks : List Write} {a : Word}
    (ha : InWritable (envC m mh c) (entryState ov regionsR ks) a) :
    InRange (frB m) 400 a ∨ InRange (m.reg 10) 80 a := by
  have ha' : InWritable (entryEnv mh ((shape m).map (·.1))) (entryState ov regionsR ks) a := by
    obtain ⟨r, R, j, h1, h2, h3, h4⟩ := ha
    exact ⟨r, R, j, h1, h2, h3, h4⟩
  obtain ⟨p, hp, hw, hin⟩ := inWritable_entry (shape := shape m) ha' n.fit
  simp only [shape, shapeOf, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact .inl hin
  · exact .inr hin
  · simp [inputR] at hw

/-! ## The frame invariant -/

/-- Offset of `knownR`'s `k`-th word. -/
theorem knownR_get (w : Write) (hw : w ∈ knownR) :
    ∃ k < 10, w = ⟨0, 392 - 8 * k, 8, .var (33 + k)⟩ := by
  simp only [knownR, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨2, by decide, rfl⟩
  · exact ⟨3, by decide, rfl⟩
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨5, by decide, rfl⟩
  · exact ⟨6, by decide, rfl⟩
  · exact ⟨7, by decide, rfl⟩
  · exact ⟨8, by decide, rfl⟩
  · exact ⟨9, by decide, rfl⟩

def calleeVars : List Nat := [25, 26, 27]

/-- What every cut keeps: `sp`, `s0`, `s1`, `s9..s11`, the saved registers in the frame, the
stack present, memory outside the stack as at entry. -/
structure Fr (m mh : Machine) : Prop where
  r2 : mh.reg 2 = frB m
  r8 : mh.reg 8 = m.reg 2
  r9 : mh.reg 9 = m.reg 10
  rk : ∀ i : Fin 32, i.val ∈ calleeVars → mh.reg i = m.reg i
  saved : ∀ k < 10, ∀ t < 8,
    mh.mem (frB m + BitVec.ofNat 64 (392 - 8 * k + t)) = some (byteOf (savedVal m k) t)
  pres : ∀ j < 512, (mh.mem (m.reg 2 - 512 + BitVec.ofNat 64 j)).isSome
  so : SameOutside (InRange (m.reg 2 - 512) 512) m mh

theorem Fr.frP {m mh : Machine} (n : Nums m) (hc : Fr m mh) {k : Nat} (hk : k < 400) :
    (mh.mem (frB m + BitVec.ofNat 64 k)).isSome := by
  rw [n.fr_stack hk]; exact hc.pres _ (by omega)

theorem Fr.init {m mh : Machine} (n : Nums m) (e : Entry img m) (hc : Fr m mh) (c : Word) :
    ∀ r j, r < regionsR.length → j < (envC m mh c).size r →
      mh.mem ((envC m mh c).base r + BitVec.ofNat 64 j) = some ((envC m mh c).byte0 r j) := by
  have ef := envC_facts m mh c
  intro r j hr hj
  rw [ef.by0]
  suffices h : (mh.mem ((envC m mh c).base r + BitVec.ofNat 64 j)).isSome by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
    rw [hx]; rfl
  simp only [regionsR, List.length_cons, List.length_nil] at hr
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr3 with rfl | rfl | rfl
  · rw [ef.b0]; rw [ef.s0] at hj; exact hc.frP n hj
  · rw [ef.b1]; rw [ef.s1] at hj
    rw [hc.so _ (n.res_not_stack hj)]; exact e.resP j hj
  · rw [ef.b2]; rw [ef.s2] at hj
    rw [hc.so _ (n.in_not_stack hj)]; exact e.inP j hj

/-- The cut's symbolic state matches the machine. -/
theorem Fr.match {m mh : Machine} (n : Nums m) (e : Entry img m) (hc : Fr m mh) {c : Word}
    {x : Nat → Option Sym}
    (hx : ∀ i : Fin 32, i.val ≠ 2 → i.val ≠ 8 → i.val ≠ 9 → ∀ s, x i.val = some s →
      s.eval (envC m mh c) = mh.reg i) :
    Match (envC m mh c) (SC x) mh := by
  have hinit := hc.init n e c
  have ef := envC_facts m mh c
  refine F2.entry_match_vars (by decide) (fun i hi s hs => ?_)
    (fun r j hr hj => Option.isSome_iff_exists.mpr ⟨_, hinit r j hr hj⟩) (fun w hw t ht => ?_)
  · simp only [ovC] at hs
    by_cases e2 : i.val = 2
    · simp only [e2, if_true, Option.some.injEq] at hs; subst hs
      have : i = 2 := Fin.ext e2
      subst this
      show (Sym.ptr 0 0).eval (envC m mh c) = _
      simp [Sym.eval, ef.b0, hc.r2]
    by_cases e8 : i.val = 8
    · simp [e8] at hs; subst hs
      have : i = 8 := Fin.ext e8
      subst this
      show (Sym.ptr 0 400).eval (envC m mh c) = _
      simp [Sym.eval, ef.b0, hc.r8, frB, BitVec.sub_add_cancel]
    by_cases e9 : i.val = 9
    · simp [e9] at hs; subst hs
      have : i = 9 := Fin.ext e9
      subst this
      show (Sym.ptr 1 0).eval (envC m mh c) = _
      simp [Sym.eval, ef.b1, hc.r9]
    simp only [e2, e8, e9, if_false] at hs
    exact hx i e2 e8 e9 s hs
  · obtain ⟨k, hk, rfl⟩ := knownR_get w hw
    have hb0 : (entryEnv mh ((shape m).map (·.1))).base 0 = frB m := ef.b0
    show (mh.mem ((entryEnv mh ((shape m).map (·.1))).base 0 +
      BitVec.ofNat 64 (392 - 8 * k + t))).getD 0 = _
    rw [hb0, hc.saved k hk t ht]
    show _ = byteOf ((envC m mh c).vars (33 + k)) t
    rw [ef.vs k hk]; rfl

/-! ## Leaves -/

/-- No write of the list covers byte `j` of region `r`. -/
theorem memByte_nowrite {env : Env} {ws : List Write} {r j : Nat}
    (h : ∀ w ∈ ws, w.covers r j = false) : memByte env ws r j = env.byte0 r j := by
  have : ws.find? (·.covers r j) = none := List.find?_eq_none.mpr fun w hw => by simp [h w hw]
  simp [memByte, this]

/-- A leaf keeps the frame shape: `sp`, `s0`, `s1`, `s9..s11`, and writes only the frame below
the saved registers. -/
def keepOK (lS : SState) : Bool :=
  lS.reg 2 == .ptr 0 0 && lS.reg 8 == .ptr 0 400 && lS.reg 9 == .ptr 1 0 &&
    calleeVars.all (fun i => lS.reg i == .var i) &&
    lS.mem.all (fun w => w.r == 0 && w.off + w.n ≤ 320) && lS.regions == regionsR

theorem keepOK_regions {lS : SState} (h : keepOK lS = true) : lS.regions = regionsR := by
  simp only [keepOK, Bool.and_eq_true, beq_iff_eq] at h; exact h.2

theorem keepOK_nowrite {lS : SState} (h : keepOK lS = true) {r j : Nat} (hr : r ≠ 0 ∨ 320 ≤ j) :
    ∀ w ∈ lS.mem, w.covers r j = false := by
  simp only [keepOK, Bool.and_eq_true, beq_iff_eq] at h
  intro w hw
  have := List.all_eq_true.mp h.1.2 w hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  simp only [Write.covers, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
    decide_eq_false_iff_not, Nat.not_le, Nat.not_lt]
  omega

/-- After a leaf that keeps the frame shape. -/
theorem Fr.of_leaf {m mh m' : Machine} (n : Nums m) (e : Entry img m) (hc : Fr m mh) {c : Word}
    {x : Nat → Option Sym} {lS : SState} (hm' : Match (envC m mh c) lS m')
    (hfr : SameOutside (InWritable (envC m mh c) (SC x)) mh m') (hk : keepOK lS = true) :
    Fr m m' ∧ (∀ j < 400, m'.mem (frB m + BitVec.ofNat 64 j) =
      some (memByte (envC m mh c) lS.mem 0 j)) ∧
    (∀ a, ¬ InRange (frB m) 400 a → m'.mem a = mh.mem a) := by
  have ef := envC_facts m mh c
  have hreg := keepOK_regions hk
  have hk' := hk
  simp only [keepOK, Bool.and_eq_true, beq_iff_eq] at hk'
  obtain ⟨⟨⟨⟨⟨k2, k8⟩, k9⟩, kv⟩, -⟩, -⟩ := hk'
  have g : ∀ i : Fin 32, m'.reg i = (lS.reg i.val).eval (envC m mh c) := fun i => (hm'.regs i).symm
  have hfm : ∀ j < 400, m'.mem (frB m + BitVec.ofNat 64 j) =
      some (memByte (envC m mh c) lS.mem 0 j) := fun j hj => by
    have := hm'.mem 0 j (by rw [hreg]; decide) (by rw [ef.s0]; exact hj)
    rwa [ef.b0] at this
  -- outside the frame, memory is as at `mh`
  have hout : ∀ a, ¬ InRange (frB m) 400 a → m'.mem a = mh.mem a := by
    intro a ha
    by_cases hw : InWritable (envC m mh c) (SC x) a
    · rcases n.writable hw with h | h
      · exact absurd h ha
      · obtain ⟨r, R, j, hR, -, hj, rfl⟩ := hw
        have hr := (List.getElem?_eq_some_iff.mp hR).1
        simp only [SC, entryState, regionsR, List.length_cons, List.length_nil] at hr
        rw [hm'.mem r j (by rw [hreg]; simp [regionsR]; omega) hj,
          memByte_nowrite (keepOK_nowrite hk (r := r) (j := j) (by
            rcases Nat.eq_zero_or_pos r with rfl | hr0
            · exfalso; apply ha
              rw [ef.b0]; rw [ef.s0] at hj
              unfold InRange; rw [n.frj (by omega), n.fr]; omega
            · exact .inl (by omega))),
          hc.init n e c r j (by simp [regionsR]; omega) hj]
    · exact hfr a hw
  refine ⟨⟨?_, ?_, ?_, fun i hi => ?_, fun k hk10 t ht => ?_, fun j hj => ?_, ?_⟩, hfm, hout⟩
  · rw [g 2]; show (lS.reg 2).eval _ = _; rw [k2]; simp [Sym.eval, ef.b0]
  · rw [g 8]; show (lS.reg 8).eval _ = _; rw [k8]; simp [Sym.eval, ef.b0, frB, BitVec.sub_add_cancel]
  · rw [g 9]; show (lS.reg 9).eval _ = _; rw [k9]; simp [Sym.eval, ef.b1]
  · rw [g i, eq_of_beq (List.all_eq_true.mp kv i.val hi)]
    exact (ef.v i).trans (hc.rk i hi)
  · rw [hfm _ (by omega), memByte_nowrite (keepOK_nowrite hk (.inr (by omega))), ef.by0, ef.b0,
      hc.saved k hk10 t ht]
    rfl
  · by_cases hj' : 112 ≤ j
    · have he : m.reg 2 - 512 + BitVec.ofNat 64 j = frB m + BitVec.ofNat 64 (j - 112) := by
        rw [n.fr_stack (by omega), show 112 + (j - 112) = j by omega]
      rw [he, hfm _ (by omega)]; rfl
    · have hhi := n.spHi; unfold Layout.ramHi at hhi
      have hlo := n.spLo; unfold Layout.ramLo at hlo
      have hj2 : (m.reg 2 - 512 + BitVec.ofNat 64 j).toNat = (m.reg 2).toNat - 512 + j := by
        rw [toNat_add_ofNat (by rw [n.sp512]; omega), n.sp512]
      have hf := n.fr
      rw [hout _ (by simp only [InRange, hf, hj2]; omega)]
      exact hc.pres j hj
  · intro a ha
    by_cases hf : InRange (frB m) 400 a
    · exfalso; apply ha
      unfold InRange at hf ⊢
      have h1 := n.fr; have h2 := n.sp512; have h3 := n.spLo; unfold Layout.ramLo at h3
      omega
    · rw [hout a hf]; exact hc.so a ha


/-! ## Rodata, presence, words -/

theorem rodata_lt (rr : img.RoRange) : ∀ a b, img.rodataByte? a = some b → a < Layout.ramLo := by
  intro a b h
  have := rr.range h; unfold Layout.rodataHi at this; unfold Layout.ramLo; omega

theorem Fr.ro {m mh : Machine} (n : Nums m) (e : Entry img m) (hc : Fr m mh) :
    RodataLoaded img mh := by
  intro a b hab
  have ha := rodata_lt e.rr a b hab
  have hlo := n.spLo
  unfold Layout.ramLo at ha hlo
  rw [hc.so _ (by
    unfold InRange; rw [n.sp512, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
  exact e.ro a b hab

/-- An input byte is as at entry. -/
theorem Fr.inMem {m mh : Machine} (n : Nums m) (hc : Fr m mh) {j : Nat} (hj : j < (m.reg 12).toNat) :
    mh.mem (m.reg 11 + BitVec.ofNat 64 j) = m.mem (m.reg 11 + BitVec.ofNat 64 j) :=
  hc.so _ (n.in_not_stack hj)

/-- A word read back from its bytes. -/
theorem wordAt_of_bytes {m : Machine} {a w : Word} (_ha : a.toNat % 8 = 0)
    (hr : Machine.readable a.toNat 8 = true)
    (h : ∀ t < 8, m.mem (a + BitVec.ofNat 64 t) = some (byteOf w t)) : F3.wordAt m a = w := by
  have hb : readBytes m.mem a.toNat 8 = some (byteList (byteOf w) 0 8) :=
    readBytes_of fun t ht => by rw [ofNat_toNat_add, Nat.zero_add]; exact h t ht
  unfold F3.wordAt Machine.load
  rw [if_pos hr, hb]
  simp only [Option.map_some, Option.getD_some]
  exact F3.word_of_bytes fun t _ => by simp

/-! ## decodeItem from a cut -/

/-- A decodeItem call from the frame: outcome at frame offset `off`, input slice `(o, r)`. -/
theorem dcall {m m1 : Machine} (n : Nums m) (e : Entry img m) (hc : Fr m m1)
    {off o r : Nat} (hoff : off + 40 ≤ 320) (hal : off % 8 = 0)
    (hor : o + r ≤ (m.reg 12).toNat)
    (h10 : m1.reg 10 = frB m + BitVec.ofNat 64 off) (h11 : m1.reg 11 = m.reg 11 + BitVec.ofNat 64 o)
    (h12 : m1.reg 12 = BitVec.ofNat 64 r) (h1 : RetAligned m1) :
    F2.PreAt img m1 ∧ ∀ m2, F2.Post m1 m2 → Preserved m1 m2 →
      Fr m m2 ∧ m2.pc = (m1.reg 1 &&& ~~~(1 : Word)) ∧ (∀ i ∈ calleeSaved, m2.reg i = m1.reg i) ∧
      (∃ before : List Byte, ∀ k < 40, m2.mem (frB m + BitVec.ofNat 64 (off + k)) =
        some (F2.resultByte (m.reg 11 + BitVec.ofNat 64 o) (sl m o r) before k)) ∧
      (∀ j < 400, (j < off ∨ off + 40 ≤ j) →
        m2.mem (frB m + BitVec.ofNat 64 j) = m1.mem (frB m + BitVec.ofNat 64 j)) := by
  have hf := n.fr; have h512 := n.sp512
  have hlo := n.spLo; have hhi := n.spHi; have hal16 := n.spA
  have hil := n.inLo; have hih := n.inHi
  unfold Layout.ramLo at hlo; unfold Layout.ramHi at hhi
  unfold Layout.inputLo at hil; unfold Layout.inputHi at hih
  have hr12 : (BitVec.ofNat 64 r).toNat = r := by rw [BitVec.toNat_ofNat]; omega
  have hout : (m1.reg 10).toNat = (m.reg 2).toNat - 400 + off := by rw [h10, n.frj (by omega)]
  have hfr16 : (m1.reg 2 - 16).toNat = (m.reg 2).toNat - 416 := by
    rw [hc.r2]; show (frB m - BitVec.ofNat 64 16).toNat = _
    rw [BitVec.toNat_sub, hf]; simp; omega
  have hfr16' : (m1.reg 2 - BitVec.ofNat 64 16).toNat = (m.reg 2).toNat - 416 := hfr16
  have hin : (m1.reg 11).toNat = (m.reg 11).toNat + o := by rw [h11, n.inj (by omega)]
  have hsame : ∀ j < (m.reg 12).toNat,
      m1.mem (m.reg 11 + BitVec.ofNat 64 j) = m.mem (m.reg 11 + BitVec.ofNat 64 j) :=
    fun j hj => hc.inMem n hj
  refine ⟨⟨hc.ro n e, ⟨?_, ?_, ?_, fun j hj => ?_⟩, h1, ?_, fun j hj => ?_, ?_, ?_,
    fun j hj => ?_, ?_, ?_, ?_⟩, fun m2 hpost hp2 => ?_⟩
  · rw [hc.r2, hf]; omega
  · rw [hc.r2, hf]; unfold Layout.ramLo; omega
  · rw [hc.r2, hf]; unfold Layout.ramHi; omega
  · have := hc.pres (96 + j) (by omega)
    rwa [addr_eq (a := m.reg 2 - 512) (b := m1.reg 2 - BitVec.ofNat 64 16) (i := 96 + j) (j := j)
      (by rw [h512]; omega) (by rw [hfr16']; omega) (by rw [h512, hfr16']; omega)] at this
  · rw [hin, h12, hr12]
    simp [Machine.readable, Machine.inRange, Layout.inputLo, Layout.inputHi]; omega
  · rw [h11, ofNat_add_ofNat, hsame _ (by rw [h12, hr12] at hj; omega)]
    exact e.inP _ (by rw [h12, hr12] at hj; omega)
  · simp [Machine.writable, Machine.inRange, hout, Layout.ramLo, Layout.ramHi]; omega
  · rw [hout]; omega
  · rw [h10, ofNat_add_ofNat]; exact hc.frP n (by omega)
  · unfold Fn.Disjoint; simp only [hin, h12, hr12, hout]; omega
  · unfold Fn.Disjoint; simp only [hin, h12, hr12, hfr16]; omega
  · unfold Fn.Disjoint; simp only [hout, hfr16]; omega
  -- after the call
  obtain ⟨hret, hso2, hres⟩ := hpost
  have hso2' : ∀ j < 400, (j < off ∨ off + 40 ≤ j) →
      m2.mem (frB m + BitVec.ofNat 64 j) = m1.mem (frB m + BitVec.ofNat 64 j) := by
    intro j hj hj'
    apply hso2
    rintro (h | h) <;> simp only [InRange, hout, hfr16, n.frj (show j ≤ 512 by omega)] at h <;> omega
  have hcs : ∀ i ∈ calleeSaved, m2.reg i = m1.reg i := hret.2
  refine ⟨⟨?_, ?_, ?_, fun i hi => ?_, fun k hk t ht => ?_, fun j hj => hp2.1 _ (hc.pres j hj),
    fun a ha => ?_⟩, hret.1, hcs, ?_, hso2'⟩
  · rw [hcs 2 (by decide), hc.r2]
  · rw [hcs 8 (by decide), hc.r8]
  · rw [hcs 9 (by decide), hc.r9]
  · have : i ∈ calleeSaved := by
      simp only [calleeVars, List.mem_cons, List.not_mem_nil, or_false] at hi
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false]
      omega
    rw [hcs i this]; exact hc.rk i hi
  · rw [hso2' _ (by omega) (by omega)]; exact hc.saved k hk t ht
  · have hn : ¬ (InRange (m1.reg 10) 40 a ∨ InRange (m1.reg 2 - 16) 16 a) := by
      rintro (h | h) <;> apply ha <;> unfold InRange at h ⊢ <;> omega
    rw [hso2 a hn]; exact hc.so a ha
  · have hb := hres (sl m o r) (F2.bytesOf m1 (m1.reg 10) 40)
      (by rw [h11, ← bytesOf_sl hor hsame]
          exact F3.bytesAt_bytesOf fun j hj => by
            rw [ofNat_add_ofNat, hsame _ (by omega)]; exact e.inP _ (by omega))
      (by rw [sl_length m hor, h12, hr12])
      (F3.bytesAt_bytesOf fun j hj => by rw [h10, ofNat_add_ofNat]; exact hc.frP n (by omega))
      (by simp [F2.bytesOf])
    refine ⟨F2.bytesOf m1 (m1.reg 10) 40, fun k hk => ?_⟩
    have := hb k (by simp [F2.result40]; exact hk)
    rw [← ofNat_add_ofNat, ← h10, this, h11]
    simp [F2.result40]

/-! ## nextUint64 from a cut -/

/-- A nextUint64 call from the frame: result at frame offset `roff`, slice at frame offset 48
holding `(inp + o, r)`. -/
theorem ncall {m m1 : Machine} (n : Nums m) (e : Entry img m) (hc : Fr m m1)
    {roff o r : Nat} (hr1 : 64 ≤ roff) (hr2 : roff + 16 ≤ 320) (hal : roff % 8 = 0)
    (hor : o + r ≤ (m.reg 12).toNat)
    (h10 : m1.reg 10 = frB m + BitVec.ofNat 64 roff) (h11 : m1.reg 11 = frB m + BitVec.ofNat 64 48)
    (hs0 : ∀ t < 8, m1.mem (frB m + BitVec.ofNat 64 (48 + t)) =
      some (byteOf (m.reg 11 + BitVec.ofNat 64 o) t))
    (hs1 : ∀ t < 8, m1.mem (frB m + BitVec.ofNat 64 (56 + t)) = some (byteOf (BitVec.ofNat 64 r) t))
    (h1 : RetAligned m1) :
    F3.PreAt img m1 ∧ ∀ m2, F3.Post m1 m2 → Preserved m1 m2 →
      Fr m m2 ∧ m2.pc = (m1.reg 1 &&& ~~~(1 : Word)) ∧ (∀ i ∈ calleeSaved, m2.reg i = m1.reg i) ∧
      (∀ j < 16, m2.mem (frB m + BitVec.ofNat 64 (roff + j)) =
        some (F3.resultByte (sl m o r) ((m1.mem (frB m + BitVec.ofNat 64 (roff + j))).getD 0) j)) ∧
      (∀ j < 16, m2.mem (frB m + BitVec.ofNat 64 (48 + j)) =
        some (F3.sliceByte (m.reg 11 + BitVec.ofNat 64 o) (BitVec.ofNat 64 r) (sl m o r)
          ((m1.mem (frB m + BitVec.ofNat 64 (48 + j))).getD 0) j)) ∧
      (∀ j < 400, (j < 48 ∨ (64 ≤ j ∧ j < roff) ∨ roff + 16 ≤ j) →
        m2.mem (frB m + BitVec.ofNat 64 j) = m1.mem (frB m + BitVec.ofNat 64 j)) := by
  have hf := n.fr; have h512 := n.sp512
  have hlo := n.spLo; have hhi := n.spHi; have hal16 := n.spA
  have hil := n.inLo; have hih := n.inHi
  unfold Layout.ramLo at hlo; unfold Layout.ramHi at hhi
  unfold Layout.inputLo at hil; unfold Layout.inputHi at hih
  have hr12 : (BitVec.ofNat 64 r).toNat = r := by rw [BitVec.toNat_ofNat]; omega
  have hres : (m1.reg 10).toNat = (m.reg 2).toNat - 400 + roff := by rw [h10, n.frj (by omega)]
  have hsl : (m1.reg 11).toNat = (m.reg 2).toNat - 400 + 48 := by rw [h11, n.frj (by omega)]
  have hst : (m1.reg 2 - 112).toNat = (m.reg 2).toNat - 512 := by
    rw [hc.r2]; show (frB m - BitVec.ofNat 64 112).toNat = _
    rw [BitVec.toNat_sub, hf]; simp; omega
  have hst' : (m1.reg 2 - BitVec.ofNat 64 112).toNat = (m.reg 2).toNat - 512 := hst
  have hsame : ∀ j < (m.reg 12).toNat,
      m1.mem (m.reg 11 + BitVec.ofNat 64 j) = m.mem (m.reg 11 + BitVec.ofNat 64 j) :=
    fun j hj => hc.inMem n hj
  have hw0 : F3.wordAt m1 (m1.reg 11) = m.reg 11 + BitVec.ofNat 64 o := by
    refine wordAt_of_bytes (by rw [hsl]; omega)
      (by rw [hsl]; simp [Machine.readable, Machine.inRange, Layout.ramLo, Layout.ramHi]; omega)
      fun t ht => ?_
    rw [h11, ofNat_add_ofNat]; exact hs0 t ht
  have h56 : m1.reg 11 + 8 = frB m + BitVec.ofNat 64 56 := by
    rw [h11, show (8 : Word) = BitVec.ofNat 64 8 from rfl, ofNat_add_ofNat]
  have hw1 : F3.wordAt m1 (m1.reg 11 + 8) = BitVec.ofNat 64 r := by
    rw [h56]
    refine wordAt_of_bytes (by rw [n.frj (by omega)]; omega)
      (by rw [n.frj (by omega)]; simp [Machine.readable, Machine.inRange, Layout.ramLo,
        Layout.ramHi]; omega) fun t ht => ?_
    rw [ofNat_add_ofNat]; exact hs1 t ht
  have hin : (m.reg 11 + BitVec.ofNat 64 o).toNat = (m.reg 11).toNat + o := n.inj (by omega)
  refine ⟨⟨hc.ro n e, ⟨?_, ?_, ?_, fun j hj => ?_⟩, h1, ?_, ?_, fun j hj => ?_, ?_, ?_,
    fun j hj => ?_, ?_, fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun m2 hpost hp2 => ?_⟩
  · rw [hc.r2, hf]; omega
  · rw [hc.r2, hf]; unfold Layout.ramLo; omega
  · rw [hc.r2, hf]; unfold Layout.ramHi; omega
  · have := hc.pres j (by omega)
    rwa [addr_eq (a := m.reg 2 - 512) (b := m1.reg 2 - BitVec.ofNat 64 112) (i := j) (j := j)
      (by rw [h512]; omega) (by rw [hst']; omega) (by rw [h512, hst'])] at this
  · simp [Machine.writable, Machine.inRange, hres, Layout.ramLo, Layout.ramHi]; omega
  · rw [hres]; omega
  · rw [h10, ofNat_add_ofNat]; exact hc.frP n (by omega)
  · simp [Machine.writable, Machine.inRange, hsl, Layout.ramLo, Layout.ramHi]; omega
  · rw [hsl]; omega
  · rw [h11, ofNat_add_ofNat]; exact hc.frP n (by omega)
  · show Machine.readable (F3.wordAt m1 (m1.reg 11)).toNat (F3.wordAt m1 (m1.reg 11 + 8)).toNat = true
    rw [hw0, hw1, hin, hr12]
    simp [Machine.readable, Machine.inRange, Layout.inputLo, Layout.inputHi]; omega
  · show (m1.mem (F3.wordAt m1 (m1.reg 11) + BitVec.ofNat 64 j)).isSome
    have hj' : j < r := by
      have : j < (F3.wordAt m1 (m1.reg 11 + 8)).toNat := hj
      rwa [hw1, hr12] at this
    rw [hw0, ofNat_add_ofNat, hsame _ (by omega)]; exact e.inP _ (by omega)
  all_goals try (unfold Fn.Disjoint; simp only [hw0, hw1, hin, hr12, hres, hsl, hst]; omega)
  -- after the call
  obtain ⟨hret, hso2, hrs⟩ := hpost
  have hso2' : ∀ j < 400, (j < 48 ∨ (64 ≤ j ∧ j < roff) ∨ roff + 16 ≤ j) →
      m2.mem (frB m + BitVec.ofNat 64 j) = m1.mem (frB m + BitVec.ofNat 64 j) := by
    intro j hj hj'
    apply hso2
    rintro (h | h | h) <;> simp only [InRange, hres, hsl, hst, n.frj (show j ≤ 512 by omega)] at h <;>
      omega
  have hcs : ∀ i ∈ calleeSaved, m2.reg i = m1.reg i := hret.2
  have hb := hrs (sl m o r)
    (by rw [hw0, ← bytesOf_sl hor hsame]
        exact F3.bytesAt_bytesOf fun j hj => by
          rw [ofNat_add_ofNat, hsame _ (by omega)]; exact e.inP _ (by omega))
    (by rw [sl_length m hor, hw1, hr12])
  rw [hw0, hw1] at hb
  refine ⟨⟨?_, ?_, ?_, fun i hi => ?_, fun k hk t ht => ?_, fun j hj => hp2.1 _ (hc.pres j hj),
    fun a ha => ?_⟩, hret.1, hcs, fun j hj => ?_, fun j hj => ?_, hso2'⟩
  · rw [hcs 2 (by decide), hc.r2]
  · rw [hcs 8 (by decide), hc.r8]
  · rw [hcs 9 (by decide), hc.r9]
  · have : i ∈ calleeSaved := by
      simp only [calleeVars, List.mem_cons, List.not_mem_nil, or_false] at hi
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false]
      omega
    rw [hcs i this]; exact hc.rk i hi
  · rw [hso2' _ (by omega) (by omega)]; exact hc.saved k hk t ht
  · have hn : ¬ (InRange (m1.reg 10) 16 a ∨ InRange (m1.reg 11) 16 a ∨
        InRange (m1.reg 2 - 112) 112 a) := by
      rintro (h | h | h) <;> apply ha <;> unfold InRange at h ⊢ <;> omega
    rw [hso2 a hn]; exact hc.so a ha
  · have := hb.1 j hj
    rwa [h10, ofNat_add_ofNat] at this
  · have := hb.2 j hj
    rwa [h11, ofNat_add_ofNat] at this

end ZesuExec.Fn.F6
