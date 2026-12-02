import ZesuExec.Fn.F3.Entry

/-!
# F3 proof, part 2: the returns, decodeItem's outcome read back, the loop over the payload

The state after the call as a symbolic state (`envR`, `CallState.match`), the return leaves
(`res_err`, `res_ok`, `sl_kept`, `sl_ok`), and the loop head re-entered as a fresh symbolic state
(`Inv`, `loop_reaches`, over any image `img` that contains `image`).
-/

namespace ZesuExec.Fn.F3
open ZesuExec ZesuExec.Sym ZesuExec.Machine

set_option linter.unusedSimpArgs false

/-! ## The state after the call, as a symbolic state -/

/-- Environment at the return point and the loop head: `var 32 = c`, `var 33 .. var 38` the
caller's `ra, s0 .. s4`. -/
def envR (m mh : Machine) (c : Word) : Env :=
  (entryEnv mh ((shape m).map (·.1))).setVars 32
    fun k => if k = 0 then c else savedOf m (96 - 8 * k)

theorem envR_facts (m mh : Machine) (c : Word) :
    (envR m mh c).base 0 = m.reg 2 - 96 ∧ (envR m mh c).base 1 = m.reg 11 ∧
    (envR m mh c).base 2 = m.reg 10 ∧ (envR m mh c).base 3 = wordAt m (m.reg 11) ∧
    (envR m mh c).size 0 = 96 ∧ (envR m mh c).size 1 = 16 ∧ (envR m mh c).size 2 = 16 ∧
    (envR m mh c).size 3 = (wordAt m (m.reg 11 + 8)).toNat ∧ (envR m mh c).vars 32 = c ∧
    (∀ i : Fin 32, (envR m mh c).vars i.val = mh.reg i) ∧
    (∀ r j, (envR m mh c).byte0 r j = (mh.mem ((envR m mh c).base r + BitVec.ofNat 64 j)).getD 0) := by
  have hv : ∀ i : Fin 32, (envR m mh c).vars i.val = mh.reg i := fun i => by
    simp only [envR, Env.setVars]
    rw [if_neg (by omega)]
    exact entryEnv_var mh _ i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hv, fun r j => rfl⟩
  all_goals simp [envR, Env.setVars, Env.base, Env.size, entryEnv, shape, shapeOf]

theorem Entry.notStack {m : Machine} (e : Entry m) {a : Word} {n j : Nat}
    (hd : Disjoint (a, n) (m.reg 2 - 112, 112)) (hfit : a.toNat + n < 2 ^ 64) (hj : j < n) :
    ¬ InRange (m.reg 2 - 112) 112 (a + BitVec.ofNat 64 j) := by
  unfold Fn.Disjoint at hd
  simp only [e.sp112] at hd
  unfold InRange; rw [e.sp112, toNat_add_ofNat (by omega)]; omega

theorem Entry.resFit {m : Machine} (e : Entry m) : (m.reg 10).toNat + 16 < 2 ^ 64 := by
  have := e.resW; simp [Machine.writable, Machine.inRange, Layout.ramHi] at this; omega

theorem Entry.slFit {m : Machine} (e : Entry m) : (m.reg 11).toNat + 16 < 2 ^ 64 := by
  have := e.slW; simp [Machine.writable, Machine.inRange, Layout.ramHi] at this; omega

theorem CallState.init {m mh : Machine} (e : Entry m) (hc : CallState m mh) (c : Word) :
    ∀ r j, r < regionsR.length → j < (envR m mh c).size r →
      mh.mem ((envR m mh c).base r + BitVec.ofNat 64 j) = some ((envR m mh c).byte0 r j) := by
  obtain ⟨hb0, hb1, hb2, hb3, hs0, hs1, hs2, hs3, -, -, hby⟩ := envR_facts m mh c
  obtain ⟨-, -, -, -, -, -, -, -, -, hpres, hso⟩ := hc
  intro r j hr hj
  rw [hby]
  suffices h : (mh.mem ((envR m mh c).base r + BitVec.ofNat 64 j)).isSome by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
    rw [hx]; rfl
  simp only [regionsR, List.length_cons, List.length_nil] at hr
  have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr4 with rfl | rfl | rfl | rfl
  · rw [hb0]; rw [hs0] at hj; exact hpres j hj
  · rw [hb1]; rw [hs1] at hj
    rw [hso _ (e.notStack e.d6 e.slFit hj)]; exact e.slP j hj
  · rw [hb2]; rw [hs2] at hj
    rw [hso _ (e.notStack e.d5 e.resFit hj)]; exact e.resP j hj
  · rw [hb3]; rw [hs3] at hj
    rw [hso _ (e.notStack e.d3 e.inputFit hj)]; exact e.inP j hj

theorem CallState.match {m mh : Machine} (e : Entry m) (hc : CallState m mh) {c : Word}
    {ov : Nat → Option Sym} (hov : ∀ i, i ≠ 12 → ov i = ovR i)
    (h12 : ∀ s, ov 12 = some s → s.eval (envR m mh c) = mh.reg 12) :
    Match (envR m mh c) (entryState ov regionsR knownR) mh := by
  have hinit := hc.init e c
  obtain ⟨hb0, hb1, hb2, hb3, -, -, -, -, -, -, hby⟩ := envR_facts m mh c
  obtain ⟨-, r2, r8, r9, r18, r19, -, hsaved, -⟩ := hc
  refine entry_match_vars (by decide) (fun i hi s hs => ?_)
    (fun r j hr hj => Option.isSome_iff_exists.mpr ⟨_, hinit r j hr hj⟩) (fun w hw t ht => ?_)
  · by_cases h12' : i.val = 12
    · have : i = 12 := Fin.ext h12'
      subst this; exact h12 s hs
    rw [hov _ h12'] at hs
    simp only [ovR] at hs
    by_cases e2 : i.val = 2
    · simp only [e2, if_true, Option.some.injEq] at hs; subst hs
      have : i = 2 := Fin.ext e2
      subst this
      show (Sym.ptr 0 0).eval (envR m mh c) = _
      simp [Sym.eval, hb0, r2]
    by_cases e8 : i.val = 8
    · simp [e8] at hs; subst hs
      have : i = 8 := Fin.ext e8
      subst this
      show (Sym.ptr 0 96).eval (envR m mh c) = _
      simp [Sym.eval, hb0, r8, BitVec.sub_add_cancel]
    by_cases e9 : i.val = 9
    · simp [e9] at hs; subst hs
      have : i = 9 := Fin.ext e9
      subst this
      show (Sym.ptr 2 0).eval (envR m mh c) = _
      simp [Sym.eval, hb2, r9]
    by_cases e18 : i.val = 18
    · simp [e18] at hs; subst hs
      have : i = 18 := Fin.ext e18
      subst this
      show (Sym.ptr 1 0).eval (envR m mh c) = _
      simp [Sym.eval, hb1, r18]
    by_cases e19 : i.val = 19
    · simp [e19] at hs; subst hs
      have : i = 19 := Fin.ext e19
      subst this
      show (Sym.ptr 3 0).eval (envR m mh c) = _
      simp [Sym.eval, hb3, r19]
    simp [e2, e8, e9, e18, e19] at hs
  · have hb0' : (entryEnv mh ((shape m).map (·.1))).base 0 = m.reg 2 - 96 := hb0
    show (mh.mem ((entryEnv mh ((shape m).map (·.1))).base w.r + BitVec.ofNat 64 (w.off + t))).getD 0 = _
    have hw' := hw
    simp only [knownR, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at ht ⊢ <;>
      rw [hb0', hsaved _ hw t ht] <;> simp [Sym.eval, Env.setVars, savedOf]

/-! ## Returns -/

def retT : Sym := .bin .and (.var 33) (.lit 18446744073709551614)

/-- Callee-saved registers at a return leaf: `sp = ptr 0 96`, `s0 .. s4` reloaded from the
frame, `s5 .. s11` their own variables. -/
def savedOK (lS : SState) : Bool :=
  lS.reg 2 == .ptr 0 96 && lS.reg 8 == .var 34 && lS.reg 9 == .var 35 && lS.reg 18 == .var 36 &&
    lS.reg 19 == .var 37 && lS.reg 20 == .var 38 && calleeVars.all fun i => lS.reg i == .var i

theorem ret_returns {m mh mf : Machine} (hc : CallState m mh) {c : Word} {lS : SState}
    (hm' : Match (envR m mh c) lS mf) (hex : mf.pc = retT.eval (envR m mh c))
    (hsv : savedOK lS = true) : Returns m mf := by
  obtain ⟨hb0, -, -, -, -, -, -, -, -, hv, -⟩ := envR_facts m mh c
  have hk := hc.1
  unfold savedOK at hsv
  simp only [Bool.and_eq_true, beq_iff_eq] at hsv
  obtain ⟨⟨⟨⟨⟨⟨e2, e8⟩, e9⟩, e18⟩, e19⟩, e20⟩, eall⟩ := hsv
  have ev : ∀ k ∈ calleeVars, lS.reg k = .var k :=
    fun k hk' => eq_of_beq (List.all_eq_true.mp eall k hk')
  have hvar : ∀ k, (Sym.var (32 + k)).eval (envR m mh c) = if k = 0 then c else savedOf m (96 - 8 * k) := by
    intro k; simp [Sym.eval, envR, Env.setVars]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [hex]
    simp only [retT, Sym.eval, BinOp.eval, notOne]
    have := hvar 1; simp only [Sym.eval] at this; rw [this]; rfl
  · rw [← hm'.regs i]
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show (lS.reg 2).eval _ = _; rw [e2]; simp [Sym.eval, hb0, BitVec.sub_add_cancel]
    · show (lS.reg 8).eval _ = _; rw [e8]; exact (hvar 2).trans (by simp [savedOf])
    · show (lS.reg 9).eval _ = _; rw [e9]; exact (hvar 3).trans (by simp [savedOf])
    · show (lS.reg 18).eval _ = _; rw [e18]; exact (hvar 4).trans (by simp [savedOf])
    · show (lS.reg 19).eval _ = _; rw [e19]; exact (hvar 5).trans (by simp [savedOf])
    · show (lS.reg 20).eval _ = _; rw [e20]; exact (hvar 6).trans (by simp [savedOf])
    all_goals
      rw [ev _ (by decide)]
      exact (hv _).trans (hk _ (by decide))

theorem post_of {m mf : Machine} (hret : Returns m mf)
    (hso : SameOutside (fun a => InRange (m.reg 10) 16 a ∨ InRange (m.reg 11) 16 a ∨
      InRange (m.reg 2 - 112) 112 a) m mf)
    (hres : ∀ j < 16, mf.mem (m.reg 10 + BitVec.ofNat 64 j) =
      some (resultByte (inputOf m) ((m.mem (m.reg 10 + BitVec.ofNat 64 j)).getD 0) j))
    (hsl : ∀ j < 16, mf.mem (m.reg 11 + BitVec.ofNat 64 j) =
      some (sliceByte (wordAt m (m.reg 11)) (wordAt m (m.reg 11 + 8)) (inputOf m)
        ((m.mem (m.reg 11 + BitVec.ofNat 64 j)).getD 0) j)) : Post m mf := by
  refine ⟨hret, hso, fun input hi hl => ?_⟩
  have : input = inputOf m := by rw [eq_bytesOf hi, hl]
  subst this
  exact ⟨hres, hsl⟩

/-- Memory after a return leaf, outside the result and the slice. -/
theorem ret_so {m mh mf : Machine} (e : Entry m) (hc : CallState m mh) {c : Word}
    {ov : Nat → Option Sym}
    (hfr : SameOutside (InWritable (envR m mh c) (entryState ov regionsR knownR)) mh mf) :
    SameOutside (fun a => InRange (m.reg 10) 16 a ∨ InRange (m.reg 11) 16 a ∨
      InRange (m.reg 2 - 112) 112 a) m mf := by
  intro a ha
  have hso := hc.2.2.2.2.2.2.2.2.2.2
  rw [hfr a fun h => ha (e.writable (mh := mh) (ov := ov) (ks := knownR) h)]
  exact hso a fun h => ha (.inr (.inr h))

/-- What a leaf after the call knows about its environment `env`, `mh` being the machine right
after decodeItem returned: the region bases and sizes, the result and slice bytes as at entry,
decodeItem's outcome as in `mh`. -/
structure RetEnv (m mh : Machine) (env : Env) : Prop where
  b0 : env.base 0 = m.reg 2 - 96
  b1 : env.base 1 = m.reg 11
  b2 : env.base 2 = m.reg 10
  b3 : env.base 3 = wordAt m (m.reg 11)
  s0 : env.size 0 = 96
  s1 : env.size 1 = 16
  s2 : env.size 2 = 16
  s3 : env.size 3 = (wordAt m (m.reg 11 + 8)).toNat
  kept : ∀ r j, (r = 1 ∨ r = 2) → j < 16 →
    env.byte0 r j = (m.mem (env.base r + BitVec.ofNat 64 j)).getD 0
  out : ∀ k < 40, env.byte0 0 (8 + k) = (mh.mem (m.reg 2 - 96 + BitVec.ofNat 64 (8 + k))).getD 0
  call : CallState m mh

theorem CallState.retEnv {m mh : Machine} (e : Entry m) (hc : CallState m mh) (c : Word) :
    RetEnv m mh (envR m mh c) := by
  obtain ⟨hb0, hb1, hb2, hb3, hs0, hs1, hs2, hs3, -, -, hby⟩ := envR_facts m mh c
  have hso := hc.2.2.2.2.2.2.2.2.2.2
  refine ⟨hb0, hb1, hb2, hb3, hs0, hs1, hs2, hs3, fun r j hr hj => ?_,
    fun k _ => by rw [hby, hb0], hc⟩
  rw [hby]
  rcases hr with rfl | rfl
  · rw [hb1, hso _ (e.notStack e.d6 e.slFit hj)]
  · rw [hb2, hso _ (e.notStack e.d5 e.resFit hj)]

/-- A region's byte after a leaf, through the leaf's view of it. -/
theorem leaf_byte {env : Env} {mf : Machine} {lS : SState} (hm' : Match env lS mf)
    (hreg : lS.regions = regionsR) {r n : Nat} {v : Nat → Option (Sym × Nat)}
    (hv : viewOK lS.mem r n v = true) (hr : r < 4) {j : Nat} (hj : j < n)
    (hjs : j < env.size r) :
    mf.mem (env.base r + BitVec.ofNat 64 j) = some (match v j with
      | some (s, k) => byteOf (s.eval env) k
      | none => env.byte0 r j) := by
  rw [hm'.mem r j (by rw [hreg]; exact hr) hjs, memByte_view hv hj]; rfl

theorem res_err {m mh mf : Machine} {env : Env} {lS : SState} (he : RetEnv m mh env)
    (hm' : Match env lS mf) (hreg : lS.regions = regionsR)
    (hv : viewOK lS.mem 2 16 (twoWords (.lit 0) (.lit 3)) = true)
    (hn : nextUint64 (inputOf m) = none) :
    ∀ j < 16, mf.mem (m.reg 10 + BitVec.ofNat 64 j) =
      some (resultByte (inputOf m) ((m.mem (m.reg 10 + BitVec.ofNat 64 j)).getD 0) j) := by
  intro j hj
  have := leaf_byte hm' hreg hv (by decide) hj (by rw [he.s2]; exact hj)
  rw [he.b2] at this
  rw [this, resultByte, hn]
  unfold twoWords
  by_cases h8 : j < 8
  · simp [h8, Sym.eval, Nat.mod_eq_of_lt h8]
  · simp only [h8, if_false, Sym.eval]
    congr 2; omega

theorem res_ok {m mh mf : Machine} {env : Env} {lS : SState} (he : RetEnv m mh env)
    (hm' : Match env lS mf) (hreg : lS.regions = regionsR) {a : Sym} {v : Word}
    {n : Nat} (hv : viewOK lS.mem 2 16 (wordTag a) = true) (ha : a.eval env = v)
    (hs : nextUint64 (inputOf m) = some (v, n)) :
    ∀ j < 16, mf.mem (m.reg 10 + BitVec.ofNat 64 j) =
      some (resultByte (inputOf m) ((m.mem (m.reg 10 + BitVec.ofNat 64 j)).getD 0) j) := by
  intro j hj
  have := leaf_byte hm' hreg hv (by decide) hj (by rw [he.s2]; exact hj)
  rw [he.kept 2 j (.inr rfl) hj, he.b2] at this
  rw [this, resultByte, hs]
  unfold wordTag
  by_cases h8 : j < 8
  · simp [h8, ha]
  · by_cases h10 : j < 10
    · simp [h8, h10, Sym.eval]
    · simp [h8, h10]

theorem sl_kept {m mh mf : Machine} {env : Env} {lS : SState} (he : RetEnv m mh env)
    (hm' : Match env lS mf) (hreg : lS.regions = regionsR)
    (hv : viewOK lS.mem 1 16 (fun _ => none) = true) (hn : nextUint64 (inputOf m) = none) :
    ∀ j < 16, mf.mem (m.reg 11 + BitVec.ofNat 64 j) =
      some (sliceByte (wordAt m (m.reg 11)) (wordAt m (m.reg 11 + 8)) (inputOf m)
        ((m.mem (m.reg 11 + BitVec.ofNat 64 j)).getD 0) j) := by
  intro j hj
  have := leaf_byte hm' hreg hv (by decide) hj (by rw [he.s1]; exact hj)
  rw [he.kept 1 j (.inl rfl) hj, he.b1] at this
  rw [this, sliceByte, hn]

theorem sl_ok {m mh mf : Machine} {env : Env} {lS : SState} (he : RetEnv m mh env)
    (hm' : Match env lS mf) (hreg : lS.regions = regionsR) {p q : Sym} {v : Word} {n : Nat}
    (hv : viewOK lS.mem 1 16 (twoWords p q) = true)
    (hp : p.eval env = wordAt m (m.reg 11) + BitVec.ofNat 64 n)
    (hq : q.eval env = wordAt m (m.reg 11 + 8) - BitVec.ofNat 64 n)
    (hs : nextUint64 (inputOf m) = some (v, n)) :
    ∀ j < 16, mf.mem (m.reg 11 + BitVec.ofNat 64 j) =
      some (sliceByte (wordAt m (m.reg 11)) (wordAt m (m.reg 11 + 8)) (inputOf m)
        ((m.mem (m.reg 11 + BitVec.ofNat 64 j)).getD 0) j) := by
  intro j hj
  have := leaf_byte hm' hreg hv (by decide) hj (by rw [he.s1]; exact hj)
  rw [he.b1] at this
  rw [this, sliceByte, hs]
  unfold twoWords
  by_cases h8 : j < 8
  · simp [h8, hp]
  · simp [h8, hq]

/-! ## decodeItem's outcome, read back -/

theorem outcome_bytes {m mh : Machine} {env : Env} (he : RetEnv m mh env) :
    ∃ before : List Byte, ∀ k < 40, env.byte0 0 (8 + k) =
      F2.resultByte (wordAt m (m.reg 11)) (inputOf m) before k := by
  obtain ⟨before, -, hb⟩ := he.call.2.2.2.2.2.2.2.2.1
  exact ⟨before, fun k hk => by rw [he.out k hk, hb k hk]; rfl⟩

theorem init_word {env : Env} {off : Nat} {w : Word} (h : ∀ t < 8, env.byte0 0 (off + t) = byteOf w t) :
    (Sym.init 0 off 8).eval env = w := by
  simp only [Sym.eval]
  exact word_of_bytes h

theorem outcome_err {m mh : Machine} {env : Env} (he : RetEnv m mh env)
    (hd : F2.decode (inputOf m) = .error) :
    (Sym.init 0 40 2).eval env = BitVec.ofNat 64 4 := by
  obtain ⟨before, hb⟩ := outcome_bytes he
  have h0 := hb 32 (by decide)
  have h1 := hb 33 (by decide)
  simp only [F2.resultByte, hd, F2.errorByte] at h0 h1
  simp only [Sym.eval, byteList]
  rw [show 40 = 8 + 32 from rfl, h0, show 40 + 1 = 8 + 33 from rfl, h1]
  decide

theorem outcome_ok {m mh : Machine} {env : Env} (he : RetEnv m mh env) {b : Bool} {h p : Nat}
    (hd : F2.decode (inputOf m) = .success b h p) :
    (Sym.init 0 40 2).eval env = BitVec.ofNat 64 0 ∧
    (Sym.bin .and (.init 0 24 1) (.lit 1)).eval env = BitVec.ofNat 64 (if b then 1 else 0) ∧
    (Sym.init 0 16 8).eval env = BitVec.ofNat 64 p ∧
    (Sym.init 0 32 8).eval env = BitVec.ofNat 64 (h + p) ∧
    (Sym.init 0 8 8).eval env =
      (if (inputOf m).head? = some 128 then 1 else wordAt m (m.reg 11) + BitVec.ofNat 64 h) := by
  obtain ⟨before, hb⟩ := outcome_bytes he
  have hr : ∀ k < 40, env.byte0 0 (8 + k) = F2.successByte
      (if (inputOf m).head? = some 128 then 1 else wordAt m (m.reg 11) + BitVec.ofNat 64 h)
      (BitVec.ofNat 64 p) (BitVec.ofNat 64 (h + p)) b before k := fun k hk => by
    rw [hb k hk, F2.resultByte, hd]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h0 := hr 32 (by decide)
    have h1 := hr 33 (by decide)
    simp [F2.successByte] at h0 h1
    simp only [Sym.eval, byteList]
    rw [show 40 = 8 + 32 from rfl, h0, show 40 + 1 = 8 + 33 from rfl, h1]
    decide
  · have h0 := hr 16 (by decide)
    simp [F2.successByte] at h0
    simp only [Sym.eval, byteList, BinOp.eval]
    rw [show 24 = 8 + 16 from rfl, h0]
    cases b <;> decide
  · exact init_word fun t ht => by
      rw [show 16 + t = 8 + (8 + t) by omega, hr _ (by omega)]
      simp only [F2.successByte]
      rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
  · exact init_word fun t ht => by
      rw [show 32 + t = 8 + (24 + t) by omega, hr _ (by omega)]
      simp only [F2.successByte]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]; congr 1; omega
  · exact init_word fun t ht => by
      rw [show 8 + t = 8 + t from rfl, hr _ (by omega)]
      simp only [F2.successByte]
      rw [if_pos (by omega)]

/-! ## Leaves that keep the call state -/

/-- Registers a leaf keeps in the shape of `SR`. -/
abbrev KeepRegs (lS : SState) : Prop :=
  lS.reg 2 = .ptr 0 0 ∧ lS.reg 8 = .ptr 0 96 ∧ lS.reg 9 = .ptr 2 0 ∧ lS.reg 18 = .ptr 1 0 ∧
  lS.reg 19 = .ptr 3 0 ∧ lS.reg 20 = .var 20 ∧ ∀ i ∈ calleeVars, lS.reg i = .var i

theorem CallState.of_leaf {m mh mf : Machine} (hc : CallState m mh) {c : Word} {lS : SState}
    (hm' : Match (envR m mh c) lS mf) (hk : KeepRegs lS) (hmem : mf.mem = mh.mem) :
    CallState m mf := by
  obtain ⟨hb0, hb1, hb2, hb3, -, -, -, -, -, hv, -⟩ := envR_facts m mh c
  obtain ⟨k2, k8, k9, k18, k19, k20, kv⟩ := hk
  obtain ⟨hcv, -, r8, -, -, -, r20, hsaved, hout, hpres, hso⟩ := hc
  have g : ∀ i : Fin 32, mf.reg i = (lS.reg i.val).eval (envR m mh c) := fun i => (hm'.regs i).symm
  refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g i, kv _ hi]; exact (hv i).trans (hcv i hi)
  · rw [g 2]; show (lS.reg 2).eval _ = _; rw [k2]; simp [Sym.eval, hb0]
  · rw [g 8]; show (lS.reg 8).eval _ = _; rw [k8]; simp [Sym.eval, hb0, BitVec.sub_add_cancel]
  · rw [g 9]; show (lS.reg 9).eval _ = _; rw [k9]; simp [Sym.eval, hb2]
  · rw [g 18]; show (lS.reg 18).eval _ = _; rw [k18]; simp [Sym.eval, hb1]
  · rw [g 19]; show (lS.reg 19).eval _ = _; rw [k19]; simp [Sym.eval, hb3]
  · rw [g 20]; show (lS.reg 20).eval _ = _; rw [k20]; exact (hv 20).trans r20
  · rw [hmem]; exact hsaved
  · rw [hmem]; exact hout
  · rw [hmem]; exact hpres
  · intro a ha; rw [hmem]; exact hso a ha

/-! ## The loop over the payload bytes -/

def accSym : Sym := .bin .or (.bin .sll (.var 11) (.lit 8)) (.initx 3 0 (.var 32) 1 1)
def curSym : Sym := .bin .add (.ptr 3 1) (.var 32)

abbrev BackOK (l : Leaf) : Prop :=
  l.exit = .at loopHead ∧ l.conds = [.ne curSym (.var 13)] ∧
  l.obligs = [.inBounds 3 0 (.var 32) 1 1] ∧ l.S.steps = 5 ∧ l.S.mem = [] ∧
  l.S.regions = regionsR ∧ KeepRegs l.S ∧ l.S.reg 10 = .var 10 ∧ l.S.reg 11 = accSym ∧
  l.S.reg 12 = curSym ∧ l.S.reg 13 = .var 13

abbrev ExitOK (l : Leaf) : Prop :=
  l.exit = .ret retT ∧ l.conds = [.eq curSym (.var 13)] ∧
  l.obligs = [.inBounds 3 0 (.var 32) 1 1, .aligned retT 4] ∧ l.S.steps = 20 ∧
  l.S.regions = regionsR ∧ savedOK l.S = true ∧ viewOK l.S.mem 2 16 (wordTag accSym) = true ∧
  viewOK l.S.mem 1 16 (twoWords (.bin .add (.ptr 3 0) (.var 10)) (.bin .sub (.var 20) (.var 10))) = true

theorem leavesL : ∀ l ∈ runL_leaves, BackOK l ∨ ExitOK l := by decide

/-- Loop head after `j` of the `p` payload bytes at input offset `h`. -/
def Inv (m : Machine) (h p j : Nat) (mh : Machine) : Prop :=
  CallState m mh ∧ mh.pc.toNat = loopHead ∧ F2.decode (inputOf m) = .success false h p ∧
  1 ≤ p ∧ p ≤ 8 ∧ j < p ∧ h + p ≤ (wordAt m (m.reg 11 + 8)).toNat ∧
  mh.reg 10 = BitVec.ofNat 64 (h + p) ∧
  mh.reg 11 = BitVec.ofNat 64 (F2.bigEndian (((inputOf m).drop h).take j)) ∧
  mh.reg 12 = wordAt m (m.reg 11) + BitVec.ofNat 64 (h + j) ∧
  mh.reg 13 = wordAt m (m.reg 11) + BitVec.ofNat 64 (h + p)

theorem nextUint64_ok {m : Machine} {h p : Nat} (hd : F2.decode (inputOf m) = .success false h p)
    (hp : p ≤ 8) : nextUint64 (inputOf m) =
      some (BitVec.ofNat 64 (F2.bigEndian (((inputOf m).drop h).take p)), h + p) := by
  simp only [nextUint64, hd, if_pos hp]

theorem Entry.ro_of {img : Image} [Image.RoRange img] {m mh : Machine} (e : Entry m)
    (hro : RodataLoaded img m) (hso : SameOutside (InRange (m.reg 2 - 112) 112) m mh) :
    RodataLoaded img mh := by
  intro a b hab
  have ha := rodata_lt a b hab
  obtain ⟨hlo, -, -⟩ := e.ram
  unfold Layout.ramLo at ha hlo
  rw [hso _ (by
    unfold InRange; rw [e.sp112, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
  exact hro a b hab

/-- Two cursor words are equal only at the same small offset. -/
theorem add_small_inj {a : Word} {x y : Nat} (hx : x < 64) (hy : y < 64)
    (h : a + BitVec.ofNat 64 x = a + BitVec.ofNat 64 y) : x = y := by
  have := congrArg BitVec.toNat h
  simp [BitVec.toNat_add] at this
  have := a.isLt
  omega

theorem loop_step {img : Image} [Image.RoRange img] (hsub : image.Sub img) {m : Machine}
    (e : Entry m) (hro : RodataLoaded img m) {h p j : Nat} {mh : Machine} {b : Nat}
    (hI : Inv m h p j mh) (hb : 20 ≤ b)
    (hnext : j + 1 < p → ∀ mh', Inv m h p (j + 1) mh' → Reaches img (b - 5) (Post m) mh') :
    Reaches img b (Post m) mh := by
  have hI' := hI
  obtain ⟨hc, hpc, hd, hp1, hp8, hjp, hhp, r10, r11, r12, r13⟩ := hI'
  obtain ⟨hb0, hb1, hb2, hb3, hs0, hs1, hs2, hs3, hv32, hv, hby⟩ :=
    envR_facts m mh (BitVec.ofNat 64 (h + j))
  have hh9 := (decode_success hd).1
  have hfit := e.inputFit
  have hm : Match (envR m mh (BitVec.ofNat 64 (h + j))) SL mh :=
    hc.match e (ov := ovL) (fun i hi => by simp [ovL, hi])
      (fun s hs => by
        simp only [ovL, if_true, Option.some.injEq] at hs; subst hs
        simp only [Sym.eval, BinOp.eval, hb3, hv32, r12]; simp)
  have hwf : Env.WF (envR m mh (BitVec.ofNat 64 (h + j))) SL := setVars_wf (e.wf mh ovL knownR) _ _
  have hso := hc.2.2.2.2.2.2.2.2.2.2
  have hv11 : (envR m mh (BitVec.ofNat 64 (h + j))).vars 11 = mh.reg 11 := hv 11
  have hv10 : (envR m mh (BitVec.ofNat 64 (h + j))).vars 10 = mh.reg 10 := hv 10
  have hv13 : (envR m mh (BitVec.ofNat 64 (h + j))).vars 13 = mh.reg 13 := hv 13
  have hv20 : (envR m mh (BitVec.ofNat 64 (h + j))).vars 20 = wordAt m (m.reg 11 + 8) :=
    (hv 20).trans hc.2.2.2.2.2.2.1
  have hlen : (inputOf m).length = (wordAt m (m.reg 11 + 8)).toNat := by simp [bytesOf]
  have hdl : j < ((inputOf m).drop h).length := by rw [List.length_drop, hlen]; omega
  have hhj : (BitVec.ofNat 64 (h + j)).toNat = h + j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbyte : (envR m mh (BitVec.ofNat 64 (h + j))).byte0 3 (0 + 1 * (h + j)) =
      ((inputOf m).drop h)[j] := by
    rw [hby, hb3, Nat.zero_add, Nat.one_mul, hso _ (e.notStack e.d3 hfit (by omega))]
    simp [bytesOf, Nat.add_comm, show h + j < (wordAt m (m.reg 11 + 8)).toNat by omega]
  have hacc : accSym.eval (envR m mh (BitVec.ofNat 64 (h + j))) =
      BitVec.ofNat 64 (F2.bigEndian (((inputOf m).drop h).take (j + 1))) := by
    rw [List.take_add_one, List.getElem?_eq_getElem hdl, Option.toList_some, bigEndian_append]
    have hlt : F2.bigEndian (((inputOf m).drop h).take j) < 2 ^ 56 := by
      refine Nat.lt_of_lt_of_le (bigEndian_lt _) ?_
      have : (((inputOf m).drop h).take j).length ≤ 7 := by simp; omega
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) this) (by decide)
    simp only [accSym, Sym.eval, BinOp.eval, ofBytes1, hv11, r11, hv32, hhj]
    try simp only [Nat.reduceMod, Nat.reducePow]
    rw [hbyte]
    exact shl_or _ _ hlt
  have hcur : curSym.eval (envR m mh (BitVec.ofNat 64 (h + j))) =
      wordAt m (m.reg 11) + BitVec.ofNat 64 (h + j + 1) := by
    simp only [curSym, Sym.eval, BinOp.eval, hb3, hv32]
    rw [show BitVec.ofInt 64 1 = BitVec.ofNat 64 1 from rfl, ofNat_add_ofNat]
    congr 2; omega
  refine run_reaches_of_sub hsub runL hwf hm hpc (e.ro_of hro hso) fun l hl hcs => ?_
  rcases leavesL l hl with
    ⟨hex, hcd, hob, hst, hmem, hreg, hk, l10, l11, l12, l13⟩ |
    ⟨hex, hcd, hob, hst, hreg, hsv, hvr, hvs⟩
  · -- back edge
    rw [hcd] at hcs
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, SBool.eval, hcur] at hcs
    simp only [Sym.eval, hv13, r13, bne_iff_ne, ne_eq] at hcs
    have hne : j + 1 ≠ p := fun h' => hcs (by rw [show h + j + 1 = h + p by omega])
    refine ⟨?_, by rw [hst]; show 5 - 0 ≤ b; omega, fun m' hm' hex' hfr => ?_⟩
    · rw [hob]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Oblig.holds, Sym.eval, hv32,
        hs3, hhj]
      omega
    · have hm'' : m'.mem = mh.mem :=
        mem_eq_of_nowrite hm' hfr hmem (by rw [hreg]; rfl) (hc.init e _)
      rw [hst]
      refine hnext (by omega) m' ⟨hc.of_leaf hm' hk hm'', ?_, hd, hp1, hp8, by omega, hhp, ?_, ?_, ?_, ?_⟩
      · rw [hex] at hex'; exact hex'
      · rw [← hm'.regs 10]; show (l.S.reg 10).eval _ = _; rw [l10]; exact hv10.trans r10
      · rw [← hm'.regs 11]; show (l.S.reg 11).eval _ = _; rw [l11]; exact hacc
      · rw [← hm'.regs 12]; show (l.S.reg 12).eval _ = _; rw [l12, hcur, Nat.add_assoc]
      · rw [← hm'.regs 13]; show (l.S.reg 13).eval _ = _; rw [l13]; exact hv13.trans r13
  · -- exit
    rw [hcd] at hcs
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, SBool.eval, hcur] at hcs
    simp only [Sym.eval, hv13, r13, beq_iff_eq] at hcs
    have hjp' : j + 1 = p := by have := add_small_inj (by omega) (by omega) hcs; omega
    refine ⟨?_, by show l.S.steps - 0 ≤ b; omega, fun m' hm' hex' hfr => ?_⟩
    · rw [hob]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        Oblig.holds]
      refine ⟨?_, ?_⟩
      · simp only [Sym.eval, hv32, hs3, hhj]; omega
      · simpa [retT, Sym.eval, BinOp.eval, notOne, Env.setVars, envR, savedOf] using e.ra
    · rw [hex] at hex'
      have hs := nextUint64_ok hd hp8
      refine Reaches.done (post_of (ret_returns hc hm' hex' hsv) (ret_so e hc hfr)
        (res_ok (hc.retEnv e _) hm' hreg hvr (hacc.trans (by rw [hjp'])) hs)
        (sl_ok (hc.retEnv e _) hm' hreg hvs ?_ ?_ hs))
      · simp only [Sym.eval, BinOp.eval, hb3, hv10, r10]; simp
      · simp only [Sym.eval, BinOp.eval, hv20, hv10, r10]

theorem loop_reaches {img : Image} [Image.RoRange img] (hsub : image.Sub img) {m : Machine}
    (e : Entry m) (hro : RodataLoaded img m) {h p : Nat} :
    ∀ μ j mh, j + μ + 1 = p → Inv m h p j mh → Reaches img (μ * 5 + 20) (Post m) mh := by
  intro μ
  induction μ with
  | zero =>
    intro j mh hj hI
    exact loop_step hsub e hro hI (by omega) fun h' => absurd h' (by omega)
  | succ μ ih =>
    intro j mh hj hI
    refine loop_step hsub e hro hI (by omega) fun _ mh' hI' => ?_
    rw [show (μ + 1) * 5 + 20 - 5 = μ * 5 + 20 by omega]
    exact ih (j + 1) mh' (by omega) hI'

end ZesuExec.Fn.F3
