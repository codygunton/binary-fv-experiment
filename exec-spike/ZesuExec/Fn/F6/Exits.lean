import ZesuExec.Fn.F6.Lemmas

/-!
# Exits for the F6 proof

Reading a decodeItem outcome or a nextUint64 result back from the frame, the return leaves (an
error code, the `memcpy` tail with the constant error union, a success), the walk's one-field
steps, the cursor's word arithmetic, and the two callees' call leaves (`call_d`, `call_n`).
-/

namespace ZesuExec.Fn.F6
open ZesuExec ZesuExec.Sym ZesuExec.Machine

set_option linter.unusedSimpArgs false

variable {img : Image}

/-! ## Reading callee results back from the frame -/

theorem byte0_of {m mh : Machine} {c : Word} {k : Nat} {b : Byte}
    (h : mh.mem (frB m + BitVec.ofNat 64 k) = some b) : (envC m mh c).byte0 0 k = b := by
  have ef := envC_facts m mh c
  rw [ef.by0, ef.b0, h]; rfl

/-- decodeItem's outcome for input `I` at `P` lies at offset `off` of the frame. -/
def Out (env : Env) (off : Nat) (P : Word) (I : List Byte) : Prop :=
  ∃ before : List Byte, ∀ k < 40, env.byte0 0 (off + k) = F2.resultByte P I before k

theorem out_of {m mh : Machine} {c : Word} {off : Nat} {P : Word} {I : List Byte}
    (h : ∃ before : List Byte, ∀ k < 40, mh.mem (frB m + BitVec.ofNat 64 (off + k)) =
      some (F2.resultByte P I before k)) : Out (envC m mh c) off P I := by
  obtain ⟨before, hb⟩ := h
  exact ⟨before, fun k hk => byte0_of (hb k hk)⟩

theorem init_word {env : Env} {r off : Nat} {w : Word}
    (h : ∀ t < 8, env.byte0 r (off + t) = byteOf w t) : (Sym.init r off 8).eval env = w := by
  simp only [Sym.eval]
  exact F3.word_of_bytes h

theorem out_err {env : Env} {off : Nat} {P : Word} {I : List Byte} (h : Out env off P I)
    (hd : F2.decode I = .error) : (Sym.init 0 (off + 32) 2).eval env = BitVec.ofNat 64 4 := by
  obtain ⟨before, hb⟩ := h
  have h0 := hb 32 (by decide)
  have h1 := hb 33 (by decide)
  simp only [F2.resultByte, hd, F2.errorByte] at h0 h1
  simp only [Sym.eval, byteList]
  rw [h0, show off + 32 + 1 = off + 33 by omega, h1]
  decide

theorem out_ok {env : Env} {off : Nat} {P : Word} {I : List Byte} (h : Out env off P I)
    {b : Bool} {hh p : Nat} (hd : F2.decode I = .success b hh p) :
    (Sym.init 0 (off + 32) 2).eval env = BitVec.ofNat 64 0 ∧
    (Sym.bin .and (.init 0 (off + 16) 1) (.lit 1)).eval env = BitVec.ofNat 64 (if b then 1 else 0) ∧
    (Sym.init 0 (off + 8) 8).eval env = BitVec.ofNat 64 p ∧
    (Sym.init 0 (off + 24) 8).eval env = BitVec.ofNat 64 (hh + p) ∧
    (Sym.init 0 off 8).eval env = (if I.head? = some 128 then 1 else P + BitVec.ofNat 64 hh) := by
  obtain ⟨before, hb⟩ := h
  have hr : ∀ k < 40, env.byte0 0 (off + k) = F2.successByte
      (if I.head? = some 128 then 1 else P + BitVec.ofNat 64 hh)
      (BitVec.ofNat 64 p) (BitVec.ofNat 64 (hh + p)) b before k := fun k hk => by
    rw [hb k hk, F2.resultByte, hd]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h0 := hr 32 (by decide)
    have h1 := hr 33 (by decide)
    simp [F2.successByte] at h0 h1
    simp only [Sym.eval, byteList]
    rw [h0, show off + 32 + 1 = off + 33 by omega, h1]
    decide
  · have h0 := hr 16 (by decide)
    simp [F2.successByte] at h0
    simp only [Sym.eval, byteList, BinOp.eval]
    rw [h0]
    cases b <;> decide
  · exact init_word fun t ht => by
      rw [show off + 8 + t = off + (8 + t) by omega, hr _ (by omega)]
      simp only [F2.successByte]
      rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
  · exact init_word fun t ht => by
      rw [show off + 24 + t = off + (24 + t) by omega, hr _ (by omega)]
      simp only [F2.successByte]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]; congr 1; omega
  · exact init_word fun t ht => by
      rw [hr _ (by omega)]
      simp only [F2.successByte]
      rw [if_pos (by omega)]

/-- nextUint64's result for input `I` lies at offset `roff` of the frame. -/
def NOut (env : Env) (roff : Nat) (I : List Byte) : Prop :=
  ∃ old : Nat → Byte, ∀ j < 16, env.byte0 0 (roff + j) = F3.resultByte I (old j) j

theorem nout_err {env : Env} {roff : Nat} {I : List Byte} (h : NOut env roff I)
    (hn : F3.nextUint64 I = none) : (Sym.init 0 (roff + 8) 2).eval env = BitVec.ofNat 64 3 := by
  obtain ⟨old, hb⟩ := h
  have h0 := hb 8 (by decide)
  have h1 := hb 9 (by decide)
  simp only [F3.resultByte, hn] at h0 h1
  simp only [Sym.eval, byteList]
  rw [h0, show roff + 8 + 1 = roff + 9 by omega, h1]
  decide

theorem nout_ok {env : Env} {roff : Nat} {I : List Byte} (h : NOut env roff I) {v : Word} {c : Nat}
    (hn : F3.nextUint64 I = some (v, c)) :
    (Sym.init 0 (roff + 8) 2).eval env = BitVec.ofNat 64 0 ∧ (Sym.init 0 roff 8).eval env = v := by
  obtain ⟨old, hb⟩ := h
  refine ⟨?_, init_word fun t ht => ?_⟩
  · have h0 := hb 8 (by decide)
    have h1 := hb 9 (by decide)
    simp [F3.resultByte, hn] at h0 h1
    simp only [Sym.eval, byteList]
    rw [h0, show roff + 8 + 1 = roff + 9 by omega, h1]
    decide
  · rw [hb t (by omega)]; simp only [F3.resultByte, hn, if_pos ht]

/-- The slice words after nextUint64 lie at offset 48 of the frame. -/
def SOut (env : Env) (P R : Word) (I : List Byte) : Prop :=
  ∃ old : Nat → Byte, ∀ j < 16, env.byte0 0 (48 + j) = F3.sliceByte P R I (old j) j

theorem sout_ok {env : Env} {P R : Word} {I : List Byte} (h : SOut env P R I) {v : Word} {c : Nat}
    (hn : F3.nextUint64 I = some (v, c)) :
    (Sym.init 0 48 8).eval env = P + BitVec.ofNat 64 c ∧
    (Sym.init 0 56 8).eval env = R - BitVec.ofNat 64 c := by
  obtain ⟨old, hb⟩ := h
  refine ⟨init_word fun t ht => ?_, init_word fun t ht => ?_⟩
  · rw [hb t (by omega)]; simp only [F3.sliceByte, hn, if_pos ht]
  · rw [show 56 + t = 48 + (8 + t) by omega, hb (8 + t) (by omega)]
    simp only [F3.sliceByte, hn, if_neg (show ¬ 8 + t < 8 by omega)]
    congr 1; omega

/-! ## Returns -/

def retT : Sym := .bin .and (.var 33) (.lit 18446744073709551614)

/-- Callee-saved registers at a return leaf: `sp = ptr 0 400`, `s0 .. s8` reloaded from the frame,
`s9 .. s11` their own variables. -/
def savedOK (lS : SState) : Bool :=
  lS.reg 2 == .ptr 0 400 && lS.reg 8 == .var 34 && lS.reg 9 == .var 35 && lS.reg 18 == .var 36 &&
    lS.reg 19 == .var 37 && lS.reg 20 == .var 38 && lS.reg 21 == .var 39 &&
    lS.reg 22 == .var 40 && lS.reg 23 == .var 41 && lS.reg 24 == .var 42 &&
    calleeVars.all (fun i => lS.reg i == .var i) && lS.regions == regionsR

theorem savedOK_regions {lS : SState} (h : savedOK lS = true) : lS.regions = regionsR := by
  simp only [savedOK, Bool.and_eq_true, beq_iff_eq] at h; exact h.2

theorem regs_saved {m mh mf : Machine} (hc : Fr m mh) {c : Word} {lS : SState}
    (hm' : Match (envC m mh c) lS mf) (hsv : savedOK lS = true) :
    ∀ i ∈ calleeSaved, mf.reg i = m.reg i := by
  have ef := envC_facts m mh c
  simp only [savedOK, Bool.and_eq_true, beq_iff_eq] at hsv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e2, e8⟩, e9⟩, e18⟩, e19⟩, e20⟩, e21⟩, e22⟩, e23⟩, e24⟩, eall⟩, -⟩ := hsv
  have ev : ∀ k ∈ calleeVars, lS.reg k = .var k :=
    fun k hk' => eq_of_beq (List.all_eq_true.mp eall k hk')
  have hv : ∀ k < 10, (Sym.var (33 + k)).eval (envC m mh c) = savedVal m k := ef.vs
  intro i hi
  rw [← hm'.regs i]
  simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show (lS.reg 2).eval _ = _; rw [e2]; simp [Sym.eval, ef.b0, frB, BitVec.sub_add_cancel]
  · show (lS.reg 8).eval _ = _; rw [e8]; exact hv 1 (by decide)
  · show (lS.reg 9).eval _ = _; rw [e9]; exact hv 2 (by decide)
  · show (lS.reg 18).eval _ = _; rw [e18]; exact hv 3 (by decide)
  · show (lS.reg 19).eval _ = _; rw [e19]; exact hv 4 (by decide)
  · show (lS.reg 20).eval _ = _; rw [e20]; exact hv 5 (by decide)
  · show (lS.reg 21).eval _ = _; rw [e21]; exact hv 6 (by decide)
  · show (lS.reg 22).eval _ = _; rw [e22]; exact hv 7 (by decide)
  · show (lS.reg 23).eval _ = _; rw [e23]; exact hv 8 (by decide)
  · show (lS.reg 24).eval _ = _; rw [e24]; exact hv 9 (by decide)
  all_goals
    rw [ev _ (by decide)]
    exact (ef.v _).trans (hc.rk _ (by decide))

theorem retT_eval (m mh : Machine) (c : Word) :
    retT.eval (envC m mh c) = (m.reg 1 &&& ~~~(1 : Word)) := by
  simp only [retT, Sym.eval, BinOp.eval, F2.notOne]
  rw [show (33 : Nat) = 33 + 0 from rfl, (envC_facts m mh c).vs 0 (by decide)]
  rfl

theorem retT_aligned {m : Machine} (e : Entry img m) (mh : Machine) (c : Word) :
    Oblig.holds (envC m mh c) (.aligned retT 4) := by
  show (retT.eval (envC m mh c)).toNat % 4 = 0
  rw [retT_eval]; exact e.ra

/-- Memory after a leaf, outside the frame and the result. -/
theorem leaf_so {m mh mf : Machine} (n : Nums m) (hc : Fr m mh) {c : Word} {x : Nat → Option Sym}
    (hfr : SameOutside (InWritable (envC m mh c) (SC x)) mh mf) :
    SameOutside (fun a => InRange (m.reg 10) 80 a ∨ InRange (m.reg 2 - 512) 512 a ∨
      InRange (BitVec.ofNat 64 Layout.extraParams) 8 a) m mf := by
  intro a ha
  rw [hfr a fun h => ha (by
    rcases n.writable h with h | h
    · right; left
      have h1 := n.fr; have h2 := n.sp512; have h3 := n.spLo; unfold Layout.ramLo at h3
      unfold InRange at h ⊢; omega
    · exact .inl h)]
  exact hc.so a fun h => ha (.inr (.inl h))

theorem post_of {m mf : Machine} (hret : Returns m mf)
    (hso : SameOutside (fun a => InRange (m.reg 10) 80 a ∨ InRange (m.reg 2 - 512) 512 a ∨
      InRange (BitVec.ofNat 64 Layout.extraParams) 8 a) m mf)
    (hres : match walk (inputOf m) with
      | none => ErrorOK mf (m.reg 10)
      | some vals => ResultOK mf (m.reg 10) vals) : Post m mf := by
  refine ⟨hret, hso, fun input hi hl => ?_⟩
  have : input = inputOf m := by rw [F2.eq_bytesOf hi, hl]
  subst this
  exact hres

/-- A result byte the leaf wrote. -/
theorem res_byte {m mh mf : Machine} {c : Word} {lS : SState} (hm' : Match (envC m mh c) lS mf)
    (hreg : lS.regions = regionsR) {j k : Nat} {v : Sym} (hj : j < 80)
    (hv : F2.wview lS.mem 1 j = some (v, k)) :
    mf.mem (m.reg 10 + BitVec.ofNat 64 j) = some (byteOf (v.eval (envC m mh c)) k) := by
  have ef := envC_facts m mh c
  have := hm'.mem 1 j (by rw [hreg]; decide) (by rw [ef.s1]; exact hj)
  rw [ef.b1, F2.memByte_wview, hv] at this
  exact this

/-- A direct error return: tag `v = 3` written at result byte 72. -/
theorem err_exit {m mh mf : Machine} (n : Nums m) (hc : Fr m mh) {c : Word} {x : Nat → Option Sym}
    {lS : SState} (hm' : Match (envC m mh c) lS mf)
    (hfr : SameOutside (InWritable (envC m mh c) (SC x)) mh mf)
    (hex : mf.pc = retT.eval (envC m mh c)) (hsv : savedOK lS = true) {v : Sym}
    (h72 : F2.wview lS.mem 1 72 = some (v, 0)) (h73 : F2.wview lS.mem 1 73 = some (v, 1))
    (hv : v.eval (envC m mh c) = BitVec.ofNat 64 3) (hw : walk (inputOf m) = none) : Post m mf := by
  have hreg := savedOK_regions hsv
  refine post_of ⟨by rw [hex, retT_eval], regs_saved hc hm' hsv⟩ (leaf_so n hc hfr) ?_
  rw [hw]
  refine ⟨?_, ?_⟩
  · have := res_byte hm' hreg (by decide) h72
    rw [hv] at this; exact this
  · have := res_byte hm' hreg (by decide) h73
    rw [hv] at this; exact this

/-! ## The memcpy tail -/

def memcpyOK (lS : SState) : Bool :=
  savedOK lS && lS.reg 1 == .var 33 && lS.reg 10 == .ptr 1 0 && lS.reg 11 == .lit errConst &&
    lS.reg 12 == .lit 80 && lS.mem.all (fun w => w.r == 0)

theorem errConst_72 : image.rodataByte? (errConst + 72) = some 3 := by decide
theorem errConst_73 : image.rodataByte? (errConst + 73) = some 0 := by decide

theorem errConst_src : ∀ t < 80, (image.rodataByte? (errConst + t)).isSome := by decide

/-- The `memcpy` tail: its precondition at the jump, and `Post` for its result. -/
theorem memcpy_exit {m mh mf : Machine} (n : Nums m) (e : Entry img m) (hc : Fr m mh) {c : Word}
    {x : Nat → Option Sym} {lS : SState} (hm' : Match (envC m mh c) lS mf)
    (hfr : SameOutside (InWritable (envC m mh c) (SC x)) mh mf) (hk : memcpyOK lS = true)
    (hw : walk (inputOf m) = none) : MemcpyPre mf ∧ ∀ m2, MemcpyPost mf m2 → Post m m2 := by
  have ef := envC_facts m mh c
  have hk' := hk
  simp only [memcpyOK, Bool.and_eq_true, beq_iff_eq] at hk'
  obtain ⟨⟨⟨⟨⟨hsv, r1⟩, r10⟩, r11⟩, r12⟩, hw0⟩ := hk'
  have hreg := savedOK_regions hsv
  have g : ∀ i : Fin 32, mf.reg i = (lS.reg i.val).eval (envC m mh c) := fun i => (hm'.regs i).symm
  have g1 : mf.reg 1 = m.reg 1 := by
    rw [g 1]; show (lS.reg 1).eval _ = _; rw [r1]
    exact (envC_facts m mh c).vs 0 (by decide)
  have g10 : mf.reg 10 = m.reg 10 := by
    rw [g 10]; show (lS.reg 10).eval _ = _; rw [r10]; simp [Sym.eval, ef.b1]
  have g11 : mf.reg 11 = BitVec.ofNat 64 errConst := by
    rw [g 11]; show (lS.reg 11).eval _ = _; rw [r11]; rfl
  have g12 : mf.reg 12 = BitVec.ofNat 64 80 := by
    rw [g 12]; show (lS.reg 12).eval _ = _; rw [r12]; rfl
  -- the result region was not written
  have hres : ∀ j < 80, mf.mem (m.reg 10 + BitVec.ofNat 64 j) = mh.mem (m.reg 10 + BitVec.ofNat 64 j) := by
    intro j hj
    have := hm'.mem 1 j (by rw [hreg]; decide) (by rw [ef.s1]; exact hj)
    rw [ef.b1, memByte_nowrite (fun w hw => by
      have := List.all_eq_true.mp hw0 w hw; simp only [beq_iff_eq] at this
      simp [Write.covers, this])] at this
    rw [this]
    have h2 := hc.init n e c 1 j (by decide) (by rw [ef.s1]; exact hj)
    rw [ef.b1] at h2; exact h2.symm
  have hso := leaf_so n hc hfr
  have hlo := n.resLo; have hhi := n.resHi; have hslo := n.spLo; have hd2 := n.d2; have hd3 := n.d3
  have h512 := n.sp512
  unfold Layout.ramLo at hlo hslo; unfold Layout.ramHi at hhi; unfold Layout.extraParams at hd2 hd3
  have hro : RodataLoaded img mf := by
    intro a b hab
    have ha := rodata_lt e.rr a b hab
    unfold Layout.ramLo at ha
    have hn : ¬ (InRange (m.reg 10) 80 (BitVec.ofNat 64 a) ∨ InRange (m.reg 2 - 512) 512 (BitVec.ofNat 64 a) ∨
        InRange (BitVec.ofNat 64 Layout.extraParams) 8 (BitVec.ofNat 64 a)) := by
      have : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat]; omega
      simp only [InRange, this, h512, BitVec.toNat_ofNat, Layout.extraParams]; omega
    rw [hso _ hn]
    exact e.ro a b hab
  have hscr : ∀ t < 8, ¬ (InRange (m.reg 10) 80 (BitVec.ofNat 64 Layout.extraParams + BitVec.ofNat 64 t) ∨
      InRange (m.reg 2 - 512) 512 (BitVec.ofNat 64 Layout.extraParams + BitVec.ofNat 64 t)) := by
    intro t ht
    have : (BitVec.ofNat 64 Layout.extraParams + BitVec.ofNat 64 t).toNat = plat% extraParamsAddr + 0x0 + t := by
      simp [BitVec.toNat_add, Layout.extraParams]; omega
    simp only [InRange, this, h512]; omega
  have hdom : MemcpyPre mf := by
    unfold MemcpyPre ziskMemcpyDomain
    simp only [g1, g10, g11, g12, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true]
    refine ⟨⟨⟨e.ra, by decide⟩, ?_⟩, .inr ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · refine readBytes_isSome_of fun t ht => ?_
      rw [BitVec.ofNat_add]
      have hf := n.fr
      rw [hfr _ (fun h => by
        rcases n.writable h with h | h
        · exact hscr t ht (.inr (by unfold InRange at h ⊢; omega))
        · exact hscr t ht (.inl h))]
      rw [hc.so _ (fun h => hscr t ht (.inr h))]
      exact e.scrP t ht
    · decide
    · refine readBytes_isSome_of fun t ht => ?_
      have ht' : t < 80 := by simpa using ht
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (errConst_src t ht')
      have : (BitVec.ofNat 64 errConst).toNat = errConst := by decide
      rw [this, hro _ _ (e.sub.rodata _ _ hb)]; rfl
    · simp [Machine.writable, Machine.inRange, Layout.ramLo, Layout.ramHi]; omega
    · refine readBytes_isSome_of fun t ht => ?_
      have ht' : t < 80 := by simpa using ht
      rw [ofNat_toNat_add, hres t ht']
      rw [hc.so _ (n.res_not_stack ht')]; exact e.resP t ht'
  refine ⟨hdom, fun m2 hm2 => ?_⟩
  have hz : ziskMemcpy mf = some m2 := hm2
  have hcs := regs_saved hc hm' hsv
  have hres2 : ∀ j, j = 72 ∨ j = 73 → m2.mem (m.reg 10 + BitVec.ofNat 64 j) =
      some (BitVec.ofNat 8 (if j = 72 then 3 else 0)) := by
    intro j hj
    have hj80 : j < 80 := by omega
    have := memcpy_dst hz (i := j) (by rw [g12]; simp; omega)
      (by rw [g10, g11]; intro h; have := congrArg BitVec.toNat h; simp [errConst] at this; omega)
      (by rw [g10, g12]; simp; omega) (by rw [g11, g12]; decide)
      (by rw [g11]; simp only [InRange, BitVec.toNat_add, BitVec.toNat_ofNat, Layout.extraParams,
        errConst]; omega)
    rw [g10] at this
    rw [this, g11, ← BitVec.ofNat_add]
    rcases hj with rfl | rfl
    · exact hro _ _ (e.sub.rodata _ _ errConst_72)
    · exact hro _ _ (e.sub.rodata _ _ errConst_73)
  refine post_of ⟨?_, fun i hi => ?_⟩ (fun a ha => ?_) ?_
  · rw [memcpy_eq hz]; simp only [g1]
  · rw [memcpy_reg hz]; exact hcs i hi
  · rw [memcpy_out hz (fun h => ha (.inl (by rwa [g10, g12] at h)))
      (fun h => ha (.inr (.inr h)))]
    exact hso a ha
  · rw [hw]
    exact ⟨hres2 72 (.inl rfl), hres2 73 (.inr rfl)⟩

/-! ## Success returns -/

/-- The result view of a success return: words `ws` at 0, 8, .., 64, the zero halfword at 72. -/
def succView (ws : List Sym) (j : Nat) : Option (Sym × Nat) :=
  if j < 72 then some (ws.getD (j / 8) (.lit 0), j % 8) else some (.lit 0, j - 72)

def succOK (lS : SState) (ws : List Sym) : Bool :=
  savedOK lS && (List.range 74).all (fun j => F2.wview lS.mem 1 j == succView ws j)

/-- An optional field's two words: tag byte and, when present, the value. -/
def OptSym (env : Env) (vs ts : Sym) (v : Option Nat) : Prop :=
  byteOf (ts.eval env) 0 = (if v.isSome then 1 else 0) ∧ ∀ k, v = some k → vs.eval env = BitVec.ofNat 64 k

theorem succ_exit {m mh mf : Machine} (n : Nums m) (hc : Fr m mh) {c : Word}
    {x : Nat → Option Sym} {lS : SState} (hm' : Match (envC m mh c) lS mf)
    (hfr : SameOutside (InWritable (envC m mh c) (SC x)) mh mf)
    (hex : mf.pc = retT.eval (envC m mh c)) {ws : List Sym} (hk : succOK lS ws = true)
    {vals : List Nat} (hw : walk (inputOf m) = some vals)
    (h0 : (ws.getD 0 (.lit 0)).eval (envC m mh c) = BitVec.ofNat 64 (vals.getD 0 0))
    (h1 : (ws.getD 1 (.lit 0)).eval (envC m mh c) = BitVec.ofNat 64 (vals.getD 1 0))
    (h2 : (ws.getD 2 (.lit 0)).eval (envC m mh c) = BitVec.ofNat 64 (vals.getD 2 0))
    (h3 : OptSym (envC m mh c) (ws.getD 3 (.lit 0)) (ws.getD 4 (.lit 0)) vals[3]?)
    (h4 : OptSym (envC m mh c) (ws.getD 5 (.lit 0)) (ws.getD 6 (.lit 0)) vals[4]?)
    (h5 : OptSym (envC m mh c) (ws.getD 7 (.lit 0)) (ws.getD 8 (.lit 0)) vals[5]?) :
    Post m mf := by
  simp only [succOK, Bool.and_eq_true] at hk
  obtain ⟨hsv, hv⟩ := hk
  have hreg := savedOK_regions hsv
  have hv' : ∀ j < 74, F2.wview lS.mem 1 j = succView ws j := fun j hj => by
    have := List.all_eq_true.mp hv j (List.mem_range.mpr hj); simpa using this
  have hb : ∀ j < 74, mf.mem (m.reg 10 + BitVec.ofNat 64 j) =
      some (if j < 72 then byteOf ((ws.getD (j / 8) (.lit 0)).eval (envC m mh c)) (j % 8) else 0) := by
    intro j hj
    by_cases h72 : j < 72
    · rw [if_pos h72]
      exact res_byte hm' hreg (by omega) ((hv' j hj).trans (by simp [succView, h72]))
    · rw [if_neg h72]
      have hvj : F2.wview lS.mem 1 j = some (.lit 0, j - 72) := (hv' j hj).trans (by simp [succView, h72])
      rw [res_byte hm' hreg (by omega) hvj]
      simp [Sym.eval]
  have word : ∀ q < 9, ∀ v : Nat, (ws.getD q (.lit 0)).eval (envC m mh c) = BitVec.ofNat 64 v →
      WordIs mf (m.reg 10 + BitVec.ofNat 64 (8 * q)) v := by
    intro q hq v hv t ht
    rw [ofNat_add_ofNat, hb _ (by omega), if_pos (by omega)]
    rw [show (8 * q + t) / 8 = q by omega, show (8 * q + t) % 8 = t by omega, hv]
  have tag : ∀ q < 9, ∀ b : Byte, byteOf ((ws.getD q (.lit 0)).eval (envC m mh c)) 0 = b →
      mf.mem (m.reg 10 + BitVec.ofNat 64 (8 * q)) = some b := by
    intro q hq b hb'
    rw [hb _ (by omega), if_pos (by omega), show 8 * q / 8 = q by omega,
      show 8 * q % 8 = 0 by omega, hb']
  refine post_of ⟨by rw [hex, retT_eval], regs_saved hc hm' hsv⟩ (leaf_so n hc hfr) ?_
  rw [hw]
  refine ⟨?_, ?_, ?_, ⟨tag 4 (by decide) _ h3.1, fun k hk => word 3 (by decide) k (h3.2 k hk)⟩,
    ⟨tag 6 (by decide) _ h4.1, fun k hk => word 5 (by decide) k (h4.2 k hk)⟩,
    ⟨tag 8 (by decide) _ h5.1, fun k hk => word 7 (by decide) k (h5.2 k hk)⟩, ?_, ?_⟩
  · have := word 0 (by decide) _ h0
    simpa using this
  · exact word 1 (by decide) _ h1
  · exact word 2 (by decide) _ h2
  · exact hb 72 (by decide)
  · exact hb 73 (by decide)

/-! ## Byte facts for optional tags -/

/-- Byte 0 of `cat lo hi 1` is byte 0 of `lo`. -/
theorem byteOf_cat1 (lo hi : Word) :
    byteOf ((lo &&& BitVec.ofNat 64 (2 ^ (8 * 1) - 1)) ||| (hi <<< (8 * 1))) 0 = byteOf lo 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [byteOf, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
  have : (BitVec.ofNat 64 (2 ^ (8 * 1) - 1)).getLsbD (8 * 0 + k) = true := by
    revert k; decide
  rw [this]
  simp; omega

theorem byteOf_init {env : Env} {r off n : Nat} (hn : n ≤ 8) (h0 : 0 < n) :
    byteOf ((Sym.init r off n).eval env) 0 = env.byte0 r off := by
  simp only [Sym.eval]
  rw [byteOf_ofBytesLE _ (by rw [byteList_length]; exact hn) 0 (by rw [byteList_length]; exact h0)]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rfl

/-! ## The walk, one field at a time -/

theorem fw_err {k : Kind} {later : List Kind} {rem : List Byte} {vals : List Nat} (hne : rem ≠ [])
    (hd : F2.decode rem = .error) : fieldWalk (k :: later) rem vals = none := by
  cases rem with
  | nil => exact absurd rfl hne
  | cons a l => simp only [fieldWalk]; rw [hd]

theorem fw_ok {k : Kind} {later : List Kind} {rem : List Byte} {vals : List Nat} (hne : rem ≠ [])
    {b : Bool} {h p : Nat} (hd : F2.decode rem = .success b h p) :
    fieldWalk (k :: later) rem vals =
      if k.isInt then
        (if b || 8 < p then none
         else fieldWalk later (rem.drop ((h + p) % 2 ^ 64)) (vals ++ [F2.bigEndian ((rem.drop h).take p)]))
      else fieldWalk later (rem.drop ((h + p) % 2 ^ 64)) vals := by
  cases rem with
  | nil => exact absurd rfl hne
  | cons a l => simp only [fieldWalk]; rw [hd]

theorem fw_nil (k : Kind) (later : List Kind) (vals : List Nat) :
    fieldWalk (k :: later) [] vals = if k.required then none else some vals := rfl

/-- `headerFits` bounds a decoded item inside the input. -/
theorem decode_fits {I : List Byte} (hf : headerFits I) {b : Bool} {h p : Nat}
    (hd : F2.decode I = .success b h p) : h + p ≤ I.length := by
  cases I with
  | nil => simp [F2.decode] at hd
  | cons c rest =>
    have hc := c.isLt
    simp only [headerFits] at hf
    simp only [F2.decode] at hd
    simp only [List.length_cons]
    have hmod : ∀ x y : Nat, x < 2 ^ 64 → x % 2 ^ 64 ≤ y → x ≤ y := fun x y hx h => by
      rwa [Nat.mod_eq_of_lt hx] at h
    by_cases h1 : c.toNat ≤ 127
    · rw [if_pos h1] at hd; cases hd; omega
    rw [if_neg h1] at hd
    by_cases h2 : c.toNat = 128
    · rw [if_pos h2] at hd; cases hd; omega
    rw [if_neg h2] at hd
    by_cases h3 : c.toNat ≤ 183
    · rw [if_pos h3] at hd
      obtain ⟨e1, e2, hl⟩ := F3.checked_success hd
      clear hd; rw [e1, e2]; exact hmod _ _ (by omega) hl
    rw [if_neg h3] at hd
    by_cases h4 : c.toNat ≤ 191
    · rw [if_pos h4] at hd
      have hw : longWidth c.toNat = c.toNat - 183 := by unfold longWidth; rw [if_pos ⟨by omega, h4⟩]
      rw [hw] at hf
      split at hd
      · obtain ⟨e1, e2, hl⟩ := F3.checked_success hd
        clear hd; rw [e1, e2]
        rcases hf with hf | hf | hf
        · omega
        · omega
        · exact hmod _ _ (by omega) hl
      · cases hd
    rw [if_neg h4] at hd
    by_cases h5 : c.toNat ≤ 247
    · rw [if_pos h5] at hd
      obtain ⟨e1, e2, hl⟩ := F3.checked_success hd
      clear hd; rw [e1, e2]; exact hmod _ _ (by omega) hl
    rw [if_neg h5] at hd
    have hw : longWidth c.toNat = c.toNat - 247 := by
      unfold longWidth; rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩]
    rw [hw] at hf
    split at hd
    · obtain ⟨e1, e2, hl⟩ := F3.checked_success hd
      clear hd; rw [e1, e2]
      rcases hf with hf | hf | hf
      · omega
      · omega
      · exact hmod _ _ (by omega) hl
    · cases hd

theorem walk_outer {I : List Byte} {h p : Nat} (hd : F2.decode I = .success true h p) (hp : 0 < p)
    (hfit : h + p ≤ I.length) : walk I = fieldWalk schedule ((I.drop h).take p) [] := by
  simp only [walk, hd]; rw [if_pos ⟨hp, hfit⟩]

theorem walk_outer_err {I : List Byte} (hd : F2.decode I = .error ∨
    (∃ h p, F2.decode I = .success false h p) ∨ ∃ h, F2.decode I = .success true h 0) :
    walk I = none := by
  rcases hd with hd | ⟨h, p, hd⟩ | ⟨h, hd⟩ <;> simp [walk, hd]

/-! ## Word arithmetic of the cursor -/

theorem adv_ptr (a : Word) (o x : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 x = a + BitVec.ofNat 64 (o + x % 2 ^ 64) := by
  rw [ofNat_add_ofNat]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

theorem adv_len {r x : Nat} (hr : r < 2 ^ 64) (hx : x % 2 ^ 64 ≤ r) :
    BitVec.ofNat 64 r - BitVec.ofNat 64 x = BitVec.ofNat 64 (r - x % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := Nat.mod_lt x (show 0 < 2 ^ 64 by decide)
  rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (show r - x % 2 ^ 64 < 2 ^ 64 by omega)]
  omega

theorem len_eq {r x : Nat} (hr : r < 2 ^ 64) :
    (BitVec.ofNat 64 r = BitVec.ofNat 64 x) ↔ r = x % 2 ^ 64 := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; simpa [Nat.mod_eq_of_lt hr] using this
  · intro h; apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hr, h]

/-! ## Calls -/

/-- After decodeItem returned: the frame invariant and the outcome at `off` for the slice
`(o, r)`. -/
structure DSt (m mh : Machine) (off o r : Nat) : Prop where
  fr : Fr m mh
  fit : o + r ≤ (m.reg 12).toNat
  out : ∃ before : List Byte, ∀ k < 40, mh.mem (frB m + BitVec.ofNat 64 (off + k)) =
    some (F2.resultByte (m.reg 11 + BitVec.ofNat 64 o) (sl m o r) before k)

/-- A decodeItem call leaf: decodeItem's precondition, and the continuation at the return point
for every result. -/
theorem call_d {m mh m1 : Machine} (n : Nums m) (e : Entry img m) (hc : Fr m mh) {c : Word}
    {x : Nat → Option Sym} {lS : SState} (hm' : Match (envC m mh c) lS m1)
    (hfr : SameOutside (InWritable (envC m mh c) (SC x)) mh m1) (hk : keepOK lS = true)
    {off o r ret : Nat} (hoff : off + 40 ≤ 320) (hal : off % 8 = 0)
    (hor : o + r ≤ (m.reg 12).toNat) (h1 : lS.reg 1 = .lit ret)
    (hra : (BitVec.ofNat 64 ret &&& ~~~(1 : Word)).toNat % 4 = 0)
    (hrp : (BitVec.ofNat 64 ret &&& ~~~(1 : Word)).toNat = ret)
    (h10 : (lS.reg 10).eval (envC m mh c) = frB m + BitVec.ofNat 64 off)
    (h11 : (lS.reg 11).eval (envC m mh c) = m.reg 11 + BitVec.ofNat 64 o)
    (h12 : (lS.reg 12).eval (envC m mh c) = BitVec.ofNat 64 r) {Q : Machine → Prop}
    (K : ∀ m2, DSt m m2 off o r → m2.pc.toNat = ret →
      (∀ i : Fin 32, i ∈ calleeSaved → m2.reg i = (lS.reg i.val).eval (envC m mh c)) →
      (∀ j < 400, (j < off ∨ off + 40 ≤ j) →
        m2.mem (frB m + BitVec.ofNat 64 j) = some (memByte (envC m mh c) lS.mem 0 j)) → Q m2) :
    F2.PreAt img m1 ∧ ∀ m2, F2.Post m1 m2 ∧ Preserved m1 m2 → Q m2 := by
  obtain ⟨hc1, hfm, -⟩ := Fr.of_leaf n e hc hm' hfr hk
  have g : ∀ i : Fin 32, m1.reg i = (lS.reg i.val).eval (envC m mh c) := fun i => (hm'.regs i).symm
  have g1 : m1.reg 1 = BitVec.ofNat 64 ret := by rw [g 1]; show (lS.reg 1).eval _ = _; rw [h1]; rfl
  obtain ⟨hpre, hpost⟩ := dcall n e hc1 hoff hal hor (by rw [g 10]; exact h10)
    (by rw [g 11]; exact h11) (by rw [g 12]; exact h12) (by unfold RetAligned; rw [g1]; exact hra)
  refine ⟨hpre, fun m2 ⟨hp, hpr⟩ => ?_⟩
  obtain ⟨hfr2, hpc2, hcs, hout, hsame⟩ := hpost m2 hp hpr
  exact K m2 ⟨hfr2, hor, hout⟩ (by rw [hpc2, g1]; exact hrp) (fun i hi => (hcs i hi).trans (g i))
    (fun j hj hj' => (hsame j hj hj').trans (hfm j hj))

/-- After nextUint64 returned: the frame invariant, its result at `roff` and the slice at 48 for
the input slice `(o, r)`. -/
structure NSt (m mh : Machine) (roff o r : Nat) : Prop where
  fr : Fr m mh
  fit : o + r ≤ (m.reg 12).toNat
  res : ∃ old : Nat → Byte, ∀ j < 16, mh.mem (frB m + BitVec.ofNat 64 (roff + j)) =
    some (F3.resultByte (sl m o r) (old j) j)
  slc : ∃ old : Nat → Byte, ∀ j < 16, mh.mem (frB m + BitVec.ofNat 64 (48 + j)) =
    some (F3.sliceByte (m.reg 11 + BitVec.ofNat 64 o) (BitVec.ofNat 64 r) (sl m o r) (old j) j)

/-- A nextUint64 call leaf: nextUint64's precondition, and the continuation at the return point
for every result. -/
theorem call_n {m mh m1 : Machine} (n : Nums m) (e : Entry img m) (hc : Fr m mh) {c : Word}
    {x : Nat → Option Sym} {lS : SState} (hm' : Match (envC m mh c) lS m1)
    (hfr : SameOutside (InWritable (envC m mh c) (SC x)) mh m1) (hk : keepOK lS = true)
    {roff o r ret : Nat} (hr1 : 64 ≤ roff) (hr2 : roff + 16 ≤ 320)
    (hal : roff % 8 = 0) (hor : o + r ≤ (m.reg 12).toNat) (h1 : lS.reg 1 = .lit ret)
    (hra : (BitVec.ofNat 64 ret &&& ~~~(1 : Word)).toNat % 4 = 0)
    (hrp : (BitVec.ofNat 64 ret &&& ~~~(1 : Word)).toNat = ret)
    (h10 : lS.reg 10 = .ptr 0 roff) (h11 : lS.reg 11 = .ptr 0 48)
    (hs0 : ∀ t < 8, memByte (envC m mh c) lS.mem 0 (48 + t) = byteOf (m.reg 11 + BitVec.ofNat 64 o) t)
    (hs1 : ∀ t < 8, memByte (envC m mh c) lS.mem 0 (56 + t) = byteOf (BitVec.ofNat 64 r) t)
    {Q : Machine → Prop}
    (K : ∀ m2, NSt m m2 roff o r → m2.pc.toNat = ret →
      (∀ i : Fin 32, i ∈ calleeSaved → m2.reg i = (lS.reg i.val).eval (envC m mh c)) →
      (∀ j < 400, (j < 48 ∨ (64 ≤ j ∧ j < roff) ∨ roff + 16 ≤ j) →
        m2.mem (frB m + BitVec.ofNat 64 j) = some (memByte (envC m mh c) lS.mem 0 j)) → Q m2) :
    F3.PreAt img m1 ∧ ∀ m2, F3.Post m1 m2 ∧ Preserved m1 m2 → Q m2 := by
  have ef := envC_facts m mh c
  obtain ⟨hc1, hfm, -⟩ := Fr.of_leaf n e hc hm' hfr hk
  have g : ∀ i : Fin 32, m1.reg i = (lS.reg i.val).eval (envC m mh c) := fun i => (hm'.regs i).symm
  have g1 : m1.reg 1 = BitVec.ofNat 64 ret := by rw [g 1]; show (lS.reg 1).eval _ = _; rw [h1]; rfl
  have g10 : m1.reg 10 = frB m + BitVec.ofNat 64 roff := by
    rw [g 10]; show (lS.reg 10).eval _ = _; rw [h10]; simp [Sym.eval, ef.b0]
  have g11 : m1.reg 11 = frB m + BitVec.ofNat 64 48 := by
    rw [g 11]; show (lS.reg 11).eval _ = _; rw [h11]; simp [Sym.eval, ef.b0]
  obtain ⟨hpre, hpost⟩ := ncall n e hc1 hr1 hr2 hal hor g10 g11
    (fun t ht => by rw [hfm _ (by omega), hs0 t ht])
    (fun t ht => by rw [hfm _ (by omega), hs1 t ht])
    (by unfold RetAligned; rw [g1]; exact hra)
  refine ⟨hpre, fun m2 ⟨hp, hpr⟩ => ?_⟩
  obtain ⟨hfr2, hpc2, hcs, hres, hslc, hsame⟩ := hpost m2 hp hpr
  exact K m2 ⟨hfr2, hor, ⟨_, hres⟩, ⟨_, hslc⟩⟩ (by rw [hpc2, g1]; exact hrp)
    (fun i hi => (hcs i hi).trans (g i)) (fun j hj hj' => (hsame j hj hj').trans (hfm j hj))

end ZesuExec.Fn.F6
