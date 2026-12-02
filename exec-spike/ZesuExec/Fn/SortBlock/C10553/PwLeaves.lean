import ZesuExec.Fn.SortBlock.C10553.LvLeaves

/-!
# `sort.block.block__anon_10553`: the 2-way cache branch's leaves (programme plan S28)

* The level head `B10553+0x2204` → the pair loop's head `B10553+0x33e8` (`j = 0`, `pinv_start`), its
  two leaves (`decimal_step ≥ 128`; `decimal_step < 128` with `4·decimal_step > len`).
* The cut lemmas of the branch's twelve cuts (`pwF_iff`, `cutF_facts`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Inv)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 4000

/-! ## Frame slots after a run from `SF` -/

/-- Slot `off` untouched by the writes, inside the frame. -/
def keepB (ws : List Write) (off : Nat) : Bool :=
  (match slotR 0 off ws with | .keep => true | _ => false) && decide (off + 8 ≤ 54800)

section
variable {m mh m' : Machine} {ss : SState}

theorem frameU64_keep (hm : Match (envF cfg m mh) ss m') (hr : 0 < ss.regions.length)
    {off : Nat} {v : Word} (hk : keepB ss.mem off = true) (h : FrameU64 mh (frame cfg m) off v) :
    FrameU64 m' (frame cfg m) off v := by
  simp only [keepB, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨hk, hfs⟩ := hk
  have hsl : slotR 0 off ss.mem = .keep := by split at hk <;> simp_all
  intro t ht
  have hb : (envF cfg m mh).base 0 = frame cfg m := by simp [envF, entryEnv, Env.base]
  have hb0 : ∀ x, (envF cfg m mh).byte0 0 x = (mh.mem (frame cfg m + w x)).getD 0 := fun _ => rfl
  rw [← hb, hm.mem 0 (off + t) hr (by simp [envF, entryEnv, Env.size, cfg_fs]; omega),
    slotR_keep hsl ht, hb0, h t ht]
  rfl

theorem slotsAre_keep (hm : Match (envF cfg m mh) ss m') (hr : 0 < ss.regions.length) :
    ∀ {L : List (Nat × Word)}, (L.all fun p => keepB ss.mem p.1) = true →
      SlotsAre mh (frame cfg m) L → SlotsAre m' (frame cfg m) L
  | [], _, _ => trivial
  | (o, v) :: L, hk, ⟨h1, h2⟩ => by
    simp only [List.all_cons, Bool.and_eq_true] at hk
    exact ⟨frameU64_keep hm hr hk.1 h1, slotsAre_keep hm hr hk.2 h2⟩

theorem frameU64_val (hm : Match (envF cfg m mh) ss m') (hr : 0 < ss.regions.length)
    {off : Nat} {sv : Sym} {v : Word} (hsl : slotR 0 off ss.mem = .val sv) (hfs : off + 8 ≤ 54800)
    (hv : sv.eval (envF cfg m mh) = v) : FrameU64 m' (frame cfg m) off v := by
  intro t ht
  have hb : (envF cfg m mh).base 0 = frame cfg m := by simp [envF, entryEnv, Env.base]
  rw [← hb, hm.mem 0 (off + t) hr (by simp [envF, entryEnv, Env.size, cfg_fs]; omega),
    slotR_val hsl ht, hv]

end

/-! ## Facts of the pair -/

section
variable {m : Machine} {g D j : Nat}

theorem pa_zero : pa m D g 0 = 0 := by simp [pa, lv, decAt]
theorem pn0_zero : pn0 m D g 0 = 0 := by simp [pn0, numAt]

/-- The pair's middle and end, and `numerator` after `A`, from its start (`lv_succ`). -/
theorem pair_succ (hD : 0 < D) :
    pb m D g j = pa m D g j + lS m D g + (if pn0 m D g j + lR m D g < D then 0 else 1) ∧
    numAt (sR m D) D ((2 * j + 1) * g) = (if pn0 m D g j + lR m D g < D then pn0 m D g j + lR m D g
      else pn0 m D g j + lR m D g - D) ∧
    pe m D g j = pb m D g j + lS m D g + (if pnn m D g j < D then 0 else 1) ∧
    numAt (sR m D) D ((2 * j + 2) * g) = (if pnn m D g j < D then pnn m D g j else pnn m D g j - D) := by
  have h1 := lv_succ (S := sS m D) (R := sR m D) hD g (2 * j)
  have h2 := lv_succ (S := sS m D) (R := sR m D) hD g (2 * j + 1)
  exact ⟨h1.1, h1.2, h2.1, by rw [show 2 * j + 2 = 2 * j + 1 + 1 by omega]; exact h2.2⟩

/-- A pair of the level: both ranges at least `4` long, inside the items. -/
theorem pair_bounds (hlv : LvOk m g D) (hj : 2 * j * g < D) :
    pa m D g j + 4 ≤ pb m D g j ∧ pb m D g j + 4 ≤ pe m D g j ∧ pe m D g j ≤ len m ∧
    (2 * j + 2) * g ≤ D := by
  obtain ⟨hD0, hD4, hD8, hDp, hg0, hgD, hgp⟩ := hlv
  have hR : sR m D < D := Nat.mod_lt _ hD0
  have hS : 4 ≤ sS m D := (Nat.le_div_iff_mul_le hD0).2 (by omega)
  have hle := pair_le hDp hgp hgD hj
  have m1 := decAt_mono (S := sS m D) hR (show 2 * j * g + 1 ≤ (2 * j + 1) * g by rw [Nat.add_mul]; omega)
  have m2 := decAt_mono (S := sS m D) hR (show (2 * j + 1) * g + 1 ≤ (2 * j + 2) * g by
    rw [show 2 * j + 2 = 2 * j + 1 + 1 by omega, Nat.add_mul (2 * j + 1)]; omega)
  have m3 := decAt_mono (S := sS m D) hR hle
  rw [decAt_succ hR] at m1 m2
  rw [decAt_D hR] at m3
  have hl : len m = D * sS m D + sR m D := (Nat.div_add_mod _ _).symm
  simp only [pa, pb, pe, lv]
  refine ⟨by omega, by omega, by omega, hle⟩

end

/-! ## Words -/

section

theorem w_add (a b : Nat) : w a + w b = w (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [w, BitVec.toNat_add]

theorem w_mul (a b : Nat) : w a * w b = w (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [w, BitVec.toNat_mul, Nat.mul_mod]

theorem w_ult {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (w a).ult (w b) = decide (a < b) := by
  simp only [BitVec.ult, w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem w_sltu {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if (w a).ult (w b) then (1 : Word) else 0) = w (if a < b then 1 else 0) := by
  rw [w_ult ha hb]; by_cases h : a < b <;> simp [h]

theorem w_flip (c : Prop) [Decidable c] : w (if c then 1 else 0) ^^^ 1#64 = w (if c then 0 else 1) := by
  by_cases h : c <;> simp [h] <;> decide

/-- `x - ((flag - 1) & D)`: the carry's subtraction of `D`. -/
theorem w_subcarry {x D : Nat} (c : Prop) [Decidable c] (hx : x < 2 ^ 64) (hD : D < 2 ^ 64)
    (hc : ¬ c → D ≤ x) :
    w x - (w ((if c then 1 else 0) + 18446744073709551615) &&& w D) =
      w (x - if c then 0 else D) := by
  by_cases h : c
  · simp only [h, if_true]
    rw [show w (1 + 18446744073709551615) = 0#64 by decide, BitVec.zero_and]
    simp
  · simp only [h, if_false]
    rw [show w (0 + 18446744073709551615) = BitVec.allOnes 64 by decide, BitVec.allOnes_and]
    have := hc h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, w, BitVec.toNat_ofNat]
    omega

end

/-! ## The level head → the pair loop -/

/-- The level's items at group size `g` are `PI … 0` (no pair merged yet). -/
theorem pi_start {m mh : Machine} {g D : Nat} (h : LvItems m mh g D) : PI m mh D g 0 := by
  obtain ⟨Gc, hi, hs⟩ := h; exact ⟨Gc, pinv_start hi, hs⟩

theorem pi_keep {m mh m' : Machine} {g D j : Nat}
    (hk : ∀ e < len m, ∀ o < cfg.E,
      m'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)))
    (h : PI m mh D g j) : PI m m' D g j := by
  obtain ⟨Gc, hi, hs⟩ := h; exact ⟨Gc, hi, hs.keep hk⟩

/-- The two leaves from the level head into the 2-way branch end alike. -/
theorem lv_to_pw {m mh m' : Machine} {ss : SState} (hA : (lvF addr% B10553 + 0x2204 false).A m mh)
    (hm' : Match (envF cfg m mh) ss m')
    (hso : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m')
    (hpc : m'.pc.toNat = addr% B10553 + 0x33e8)
    (hchk : ss.regions.length = 1 ∧ noCover ss.mem 0 (savedOffs cfg) = true ∧
      ss.reg 2 = .ptr 0 0 ∧ ss.reg 8 = .ptr 0 cfg.fs)
    (hkeep : ((lvSlots m 0).all fun p => keepB ss.mem p.1) = true)
    (h264 : slotR 0 264 ss.mem = .val (.var 14)) (h280 : slotR 0 280 ss.mem = .val (.var 15))
    (r10 : ss.reg 10 = .lit 0) (r22 : ss.reg 22 = .lit 0)
    (rk : ∀ r ∈ [9, 14, 15, 18, 20, 25, 27], ss.reg r = .var r) (h512 : (mh.reg 15).ult (w 512) = true) :
    (pwF addr% B10553 + 0x33e8 .head).A m m' ∧ bP 22 1100 m m' + 22 ≤ bLv m mh := by
  obtain ⟨g, D, hpre, -, hcom, hlv, hsl, hit, hr⟩ := lvF_iff.mp hA
  simp only [Bool.false_eq_true, if_false] at hit
  have hR0 := hr
  simp only [lvRegs, RegsAre] at hR0
  obtain ⟨g9, g14, g15, g18, g20, g25, g27, -⟩ := hR0
  have hst := stepF_net hpre hcom hm' hso hchk
  have hrl : 0 < ss.regions.length := by rw [hchk.1]; decide
  have rv : ∀ r ∈ [9, 14, 15, 18, 20, 25, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr'; omega), rk r hr', Sym.eval_var,
      envF_vars cfg m mh r (by simp at hr'; omega)]
  have hk' : ((lvSlots m D).all fun p => keepB ss.mem p.1) = true := hkeep
  have s280 : FrameU64 m' (frame cfg m) 280 (w (lS m D g)) :=
    frameU64_val hm' hrl h280 (by decide) (by rw [Sym.eval_var, envF_vars cfg m mh 15 (by decide)]; exact g15)
  have s264 : FrameU64 m' (frame cfg m) 264 (w (lR m D g)) :=
    frameU64_val hm' hrl h264 (by decide) (by rw [Sym.eval_var, envF_vars cfg m mh 14 (by decide)]; exact g14)
  have hl26 := len_lt hpre
  have hb := lS_bounds hlv
  have hlg := log2_lS_lt hlv hl26
  have hu : MergeInPlace.u64 m' (frame cfg m) 280 = lS m D g := by
    rw [MergeInPlace.u64_frame s280, lv_reg15 hlv hl26]
  have h22 : m'.reg (Fin.ofNat 32 22) = 0 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 22, r22]; rfl
  have hl512 : lS m D g < 512 := by
    rw [show mh.reg 15 = mh.reg (Fin.ofNat 32 15) from rfl, g15, w_ult (by omega) (by decide)] at h512
    simpa using h512
  refine ⟨pwF_iff.mpr ⟨g, D, 0, 0, 0, 0, hpre, hpc, hst.1, hlv, hl512, ?_, ⟨?_, by have := hlv.1; simp; omega⟩, ?_, ?_⟩, ?_⟩
  · simp only [Pw.slots]
    exact SlotsAre.append (slotsAre_keep hm' hrl hk' hsl) ⟨s264, s280, trivial⟩
  · exact pi_keep hst.2 (pi_start hit)
  · simp only [pwBase, RegsAre]
    exact ⟨(rv 9 (by simp)).trans g9, (rv 18 (by simp)).trans g18, (rv 27 (by simp)).trans g27, trivial⟩
  · simp only [Pw.regs, RegsAre, pa_zero, pn0_zero]
    refine ⟨?_, (rv 14 (by simp)).trans g14, (rv 15 (by simp)).trans g15, (rv 20 (by simp)).trans g20,
      ?_, (rv 25 (by simp)).trans g25, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 10, r10]; rfl
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 22, r22]; rfl
  · unfold bP bLv slS
    rw [hu, h22, show mh.reg 15 = mh.reg (Fin.ofNat 32 15) from rfl, g15, lv_reg15 hlv hl26]
    rw [show (0 : Word).toNat = 0 from rfl, Nat.sub_zero]
    have : 2 ^ 30 * len m < 2 ^ 56 - 2 ^ 21 := by omega
    omega

theorem bLv_ge {m mh : Machine} (hA : (lvF addr% B10553 + 0x2204 false).A m mh) : 2 ^ 56 ≤ bLv m mh := by
  obtain ⟨g, D, hpre, -, -, hlv, -, -, hr⟩ := lvF_iff.mp hA
  have g15 : mh.reg (Fin.ofNat 32 15) = w (lS m D g) := hr.2.2.1
  have := log2_lS_lt hlv (len_lt hpre)
  unfold bLv
  rw [show mh.reg 15 = mh.reg (Fin.ofNat 32 15) from rfl, g15, lv_reg15 hlv (len_lt hpre)]
  omega

theorem B10553.leaf_2204_2 : LeafGoal B10553.plan B10553.plan.cuts[202]! (B10553.plan.leaves addr% B10553 + 0x2204)[2]! := by
  leaf_intro
  intro m mh hA hc
  refine ⟨by simp, by dsimp only; have := bLv_ge hA; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨h1, h2⟩ := lv_to_pw hA hm' hso he ⟨rfl, by decide, rfl, rfl⟩ rfl rfl rfl rfl rfl (by decide)
    (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact h1
  · omega

theorem B10553.leaf_2204_3 : LeafGoal B10553.plan B10553.plan.cuts[202]! (B10553.plan.leaves addr% B10553 + 0x2204)[3]! := by
  leaf_intro
  intro m mh hA hc
  refine ⟨by simp, by dsimp only; have := bLv_ge hA; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨h1, h2⟩ := lv_to_pw hA hm' hso he ⟨rfl, by decide, rfl, rfl⟩ rfl rfl rfl rfl rfl (by decide)
    (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact h1
  · omega

/-! ## The pair loop's head → the first comparison -/

/-- The head's symbolic words: `numerator + numerator_step`, its no-carry flag, `A.end` (`s10`),
`numerator` after `A` plus `numerator_step` (`s5`), its flag (`s7`), `B.end` (`s6`), `&items[B.end-1]`
(`a0`), `&items[A.start]` (`s3`). -/
def eN1 : Sym := .bin .add (.var 10) (.var 14)
def eC1 : Sym := .bin .sltu eN1 (.var 20)
def eS10 : Sym := .bin .add (.bin .add (.var 22) (.var 15)) (.bin .xor eC1 (.lit 1))
def eS5 : Sym := .bin .sub (.bin .add eN1 (.var 14)) (.bin .and (.bin .add eC1 (.lit 18446744073709551615)) (.var 20))
def eS7 : Sym := .bin .sltu eS5 (.var 20)
def eS6 : Sym := .bin .add (.bin .add eS10 (.var 15)) (.bin .xor eS7 (.lit 1))
def eA0 : Sym := .bin .add (.var 25) (.bin .mul eS6 (.var 27))
def eS3 : Sym := .bin .add (.var 9) (.bin .mul (.var 22) (.var 27))

section
variable {m mh : Machine} {g D j : Nat}

/-- `decimal_step` read off slot 280. -/
theorem slS_eq {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L)
    (hm : (280, w (lS m D g)) ∈ L) (hlv : LvOk m g D) (hl : len m < 2 ^ 26) : slS m mh = lS m D g := by
  unfold slS; rw [MergeInPlace.u64_frame (SlotsAre.get hs hm), lv_reg15 hlv hl]

theorem head_words (hpre : Pre cfg m) (hlv : LvOk m g D) (hj : 2 * j * g < D)
    (hr : RegsAre mh (pwBase m)) (hh : RegsAre mh (Pw.regs m g D j 0 0 0 .head)) :
    eS10.eval (envF cfg m mh) = w (pb m D g j) ∧ eS5.eval (envF cfg m mh) = w (pnn m D g j) ∧
    eS7.eval (envF cfg m mh) = pfl m D g j ∧ eS6.eval (envF cfg m mh) = w (pe m D g j) ∧
    eA0.eval (envF cfg m mh) = ptr m + w (cfg.E * (pe m D g j - 1)) ∧
    eS3.eval (envF cfg m mh) = ptr m + w (cfg.E * pa m D g j) := by
  simp only [pwBase, Pw.regs, RegsAre] at hr hh
  obtain ⟨r9, r18, r27, -⟩ := hr
  obtain ⟨r10, r14, r15, r20, r22, r25, -⟩ := hh
  have hl26 := len_lt hpre
  have hD := hlv.1
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; omega
  have hn0 : pn0 m D g j < D := numAt_lt hD _
  have hlR : lR m D g < D := numAt_lt hD _
  have hb := lS_bounds hlv
  obtain ⟨hab, hbe, hel, -⟩ := pair_bounds hlv hj
  obtain ⟨e1, -, e3, -⟩ := pair_succ (m := m) (g := g) (j := j) hD
  have hnn : pnn m D g j < 2 * D := by
    have := numAt_lt (R := sR m D) hD ((2 * j + 1) * g); simp only [pnn]; omega
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 : eC1.eval (envF cfg m mh) = w (if pn0 m D g j + lR m D g < D then 1 else 0) := by
    simp only [eC1, eN1, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 10 (by decide), v 14 (by decide),
      v 20 (by decide), r10, r14, r20, w_add]
    exact w_sltu (by omega) (by omega)
  have s10 : eS10.eval (envF cfg m mh) = w (pb m D g j) := by
    simp only [eS10, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, c1, v 22 (by decide),
      v 15 (by decide), r22, r15, w_flip, w_add, e1]
  have s5 : eS5.eval (envF cfg m mh) = w (pnn m D g j) := by
    simp only [eS5, eN1, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, c1, v 10 (by decide),
      v 14 (by decide), v 20 (by decide), r10, r14, r20, w_add]
    rw [w_subcarry _ (by omega) (by omega) (fun h => by omega)]
    have := (pair_succ (m := m) (g := g) (j := j) hD).2.1
    simp only [pnn, this]
    by_cases h : pn0 m D g j + lR m D g < D <;> simp only [h, if_true, if_false] <;> congr 1 <;> omega
  have s7 : eS7.eval (envF cfg m mh) = pfl m D g j := by
    simp only [eS7, Sym.eval_bin, Sym.eval_var, BinOp.eval, s5, v 20 (by decide), r20,
      w_ult (show pnn m D g j < 2 ^ 64 by omega) (show D < 2 ^ 64 by omega), pfl]
    by_cases h : pnn m D g j < D <;> simp [h]
  have s6 : eS6.eval (envF cfg m mh) = w (pe m D g j) := by
    simp only [eS6, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, s10, s7, v 15 (by decide), r15, pfl]
    rw [show (if pnn m D g j < D then (1 : Word) else 0) = w (if pnn m D g j < D then 1 else 0) by
      by_cases h : pnn m D g j < D <;> simp [h], w_flip, w_add, w_add, e3]
  refine ⟨s10, s5, s7, s6, ?_, ?_⟩
  · simp only [eA0, Sym.eval_bin, Sym.eval_var, BinOp.eval, s6, v 25 (by decide), v 27 (by decide), r25,
      r27, w_mul, BitVec.add_assoc, w_add, cfgE]
    congr 1; apply BitVec.eq_of_toNat_eq; simp only [w, BitVec.toNat_ofNat]; omega
  · simp only [eS3, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 22 (by decide),
      v 27 (by decide), r9, r22, r27, w_mul, cfgE]
    rw [BitVec.add_assoc, w_add, Nat.zero_add, Nat.mul_comm]

/-- Frame slots across a comparator call. -/
theorem slotsW_call {m'' : Machine} {L : List (Nat × Word)} (h : Pre cfg m)
    (hc : Common cfg m mh) (hp : BaLessThan.Post mh m'' ∧ Fn.Preserved mh m'')
    (hs : SlotsAre mh (frame cfg m) L) (hL : (L.all fun p => decide (p.1 + 8 ≤ 54800)) = true) :
    SlotsAre m'' (frame cfg m) L := by
  have hso := hp.1.2.1
  have h2 := hc.2.1
  have hfr : BaLessThan.frame mh = low cfg m := by
    unfold BaLessThan.frame; rw [h2]; exact low_eq h
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  have keep : ∀ j < cfg.fs, m''.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
    intro j hj
    apply hso
    rw [hfr]; unfold InRange
    rw [frame_addr h hj]
    simp only [BaLessThan.fs, cfg_fs, cfg_stack] at *
    omega
  induction L with
  | nil => trivial
  | cons p L ih =>
    obtain ⟨o, v⟩ := p
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs hL
    obtain ⟨h1, h2'⟩ := hs
    exact ⟨h1.keep fun t ht => keep _ (by rw [cfg_fs]; omega), ih h2' hL.2⟩

/-- Registers across a call that keeps the callee-saved ones. -/
theorem regsW_call {m'' : Machine} {l : List (Nat × Word)}
    (hcs : ∀ i ∈ calleeSaved, m''.reg i = mh.reg i)
    (hs : (l.all fun p => decide (p.1 ∈ [9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27])) = true)
    (h : RegsAre mh l) : RegsAre m'' l := by
  induction l with
  | nil => trivial
  | cons p l ih =>
    obtain ⟨r, v⟩ := p
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ih hs.2 h2⟩
    rw [← h1]
    apply hcs
    have := hs.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

end

theorem B10553.leaf_33e8_0 : LeafGoal B10553.plan B10553.plan.cuts[204]! (B10553.plan.leaves addr% B10553 + 0x33e8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨⟨Gc, hinv, hs⟩, hj⟩, hb, hr⟩ := pwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, -⟩ := pair_bounds hlv hj
  obtain ⟨w10, w5, w7, w6, wa0, wa1⟩ := head_words hpre hlv hj hb hr
  have hr' := hr
  simp only [Pw.regs, RegsAre] at hr'
  obtain ⟨r10, r14, r15, r20, r22, r25, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hS := slS_eq hsl (by simp [Pw.slots]) hlv hl26
  have hb0 : bP 22 1100 m mh = 2 ^ 56 * (31 - Nat.log2 (lS m D g)) + 2 ^ 20 +
      2 ^ 30 * (len m - pa m D g j) + 1100 := by
    unfold bP; rw [hS, r22]; simp only [w, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x343c := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (pe m D g j - 1)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]; exact wa0
  have g11 : m'.reg 11 = ptr m + w (cfg.E * pa m D g j) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]; exact wa1
  have hR : RegsAre m' (pwBase m ++ [(19, ptr m + w (104 * pa m D g j)), (20, w D), (21, w (pnn m D g j)),
      (22, w (pe m D g j)), (23, pfl m D g j), (24, w (pa m D g j)), (25, ptr m + w (2 ^ 64 - 104)),
      (26, w (pb m D g j))]) := by
    simp only [pwBase, List.cons_append, List.nil_append, RegsAre]
    refine ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, ?_, (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20,
      ?_, ?_, ?_, ?_, (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, ?_, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 19]; exact wa1
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 21]; exact w5
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 22]; exact w6
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 23]; exact w7
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 24]; exact r22
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 26]; exact w10
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hs' (by omega) (by omega) (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq := call_post hpre hst.1 hs' (e1 := pe m D g j - 1) (e0 := pa m D g j) (by omega) (by omega) g10 g11 hpost
  · rw [hq.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hR'' := regsW_call hq.2.2.2.2 rfl hR
    rw [regsAre_append] at hR''
    refine pwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, by rw [hq.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hq.1, hlv, h512, slotsW_call hpre hst.1 hpost hsl' rfl, ⟨⟨Gc, hinv, hq.2.1, ?_⟩, hj⟩, hR''.1, hR''.2⟩
    exact hq.2.2.1
  · have hS'' : slS m m'' = lS m D g :=
      slS_eq (slotsW_call hpre hst.1 hpost hsl' rfl) (by simp [Pw.slots]) hlv hl26
    have h24 : (m''.reg (Fin.ofNat 32 24)).toNat = pa m D g j := by
      rw [show m''.reg (Fin.ofNat 32 24) = m''.reg 24 from rfl, hq.2.2.2.2 24 (by decide),
        show m'.reg 24 = m'.reg (Fin.ofNat 32 24) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 24]
      show (mh.reg (Fin.ofNat 32 22)).toNat = _
      rw [r22]; simp only [w, BitVec.toNat_ofNat]; omega
    unfold bP at hb0 ⊢; rw [hS'', h24, hb0]; simp only [ltC, BaLessThan.bound]; omega

/-! ## After the first comparison -/

def eB0 : Sym := .bin .add (.var 9) (.bin .mul (.var 26) (.var 27))
def eB1 : Sym := .bin .add (.var 25) (.bin .mul (.var 26) (.var 27))

/-- The registers of the comparison phases, as a list. -/
def rRegs (m : Machine) (D g j : Nat) : List (Nat × Word) :=
  [(19, ptr m + w (104 * pa m D g j)), (20, w D), (21, w (pnn m D g j)), (22, w (pe m D g j)),
    (23, pfl m D g j), (24, w (pa m D g j)), (25, ptr m + w (2 ^ 64 - 104)), (26, w (pb m D g j))]

theorem B10553.leaf_343c_1 : LeafGoal B10553.plan B10553.plan.cuts[205]! (B10553.plan.leaves addr% B10553 + 0x343c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨⟨Gc, hinv, hs, h10⟩, hj⟩, hb, hr⟩ := pwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, -⟩ := pair_bounds hlv hj
  have hr' := hr
  simp only [Pw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hS := slS_eq hsl (by simp [Pw.slots]) hlv hl26
  have hb0 : bP 24 600 m mh = 2 ^ 56 * (31 - Nat.log2 (lS m D g)) + 2 ^ 20 +
      2 ^ 30 * (len m - pa m D g j) + 600 := by
    unfold bP; rw [hS, r24]; simp only [w, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x3458 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ptr m + w (cfg.E * pb m D g j) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show eB0.eval _ = _
    simp only [eB0, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 26 (by decide),
      v 27 (by decide), r9, r26, r27, w_mul, cfgE]
    rw [BitVec.add_assoc, w_add, Nat.zero_add, Nat.mul_comm]
  have g11 : m'.reg 11 = ptr m + w (cfg.E * (pb m D g j - 1)) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show eB1.eval _ = _
    simp only [eB1, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 25 (by decide), v 26 (by decide),
      v 27 (by decide), r25, r26, r27, w_mul, BitVec.add_assoc, w_add, cfgE]
    congr 1; apply BitVec.eq_of_toNat_eq; simp only [w, BitVec.toNat_ofNat]; omega
  have hR : RegsAre m' (pwBase m ++ rRegs m D g j) := by
    simp only [pwBase, rRegs, List.cons_append, List.nil_append, RegsAre]
    exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19,
      (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20, (ZesuExec.Fn.Rotate.reg_at hm' 21).trans r21,
      (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22, (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23,
      (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24, (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25,
      (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hs' (by omega) (by omega) (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq := call_post hpre hst.1 hs' (e1 := pb m D g j) (e0 := pb m D g j - 1) (by omega) (by omega) g10 g11 hpost
  · rw [hq.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hR'' := regsW_call hq.2.2.2.2 rfl hR
    rw [regsAre_append] at hR''
    exact pwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, by rw [hq.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hq.1, hlv, h512, slotsW_call hpre hst.1 hpost hsl' rfl, ⟨⟨Gc, hinv, hq.2.1, hlt, hq.2.2.1⟩, hj⟩, hR''.1, hR''.2⟩
  · have hS'' : slS m m'' = lS m D g :=
      slS_eq (slotsW_call hpre hst.1 hpost hsl' rfl) (by simp [Pw.slots]) hlv hl26
    have h24 : (m''.reg (Fin.ofNat 32 24)).toNat = pa m D g j := by
      rw [show m''.reg (Fin.ofNat 32 24) = m''.reg 24 from rfl, hq.2.2.2.2 24 (by decide),
        show m'.reg 24 = m'.reg (Fin.ofNat 32 24) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 24]
      show (mh.reg (Fin.ofNat 32 24)).toNat = _
      rw [r24]; simp only [w, BitVec.toNat_ofNat]; omega
    unfold bP at hb0 ⊢; rw [hS'', h24, hb0]; simp only [ltC, BaLessThan.bound]; omega

/-! ## Cut lemmas -/

theorem pw_cut {pc : Nat} {ph : Pw} {m mh : Machine} (hA : (pwF pc ph).A m mh) :
    Env.WF (envF cfg m mh) (SF cfg) ∧ Match (envF cfg m mh) (SF cfg) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨_, _, _, _, _, _, hpre, hpc, hcom, -⟩ := pwF_iff.mp hA
  exact ⟨(cutF_facts hpre hcom).1, (cutF_facts hpre hcom).2, hcom.1, hpc⟩

theorem B10553.cut_33e8 : CutOK B10553.plan B10553.plan.cuts[204]! := by
  cut_intro; intro m mh hA; exact pw_cut hA
theorem B10553.cut_343c : CutOK B10553.plan B10553.plan.cuts[205]! := by
  cut_intro; intro m mh hA; exact pw_cut hA
theorem B10553.cut_3458 : CutOK B10553.plan B10553.plan.cuts[206]! := by
  cut_intro; intro m mh hA; exact pw_cut hA
theorem B10553.cut_348c : CutOK B10553.plan B10553.plan.cuts[207]! := by
  cut_intro; intro m mh hA; exact pw_cut hA
theorem B10553.cut_33b0 : CutOK B10553.plan B10553.plan.cuts[208]! := by
  cut_intro; intro m mh hA; exact pw_cut hA
theorem B10553.cut_34c4 : CutOK B10553.plan B10553.plan.cuts[209]! := by
  cut_intro; intro m mh hA; exact pw_cut hA
theorem B10553.cut_34fc : CutOK B10553.plan B10553.plan.cuts[210]! := by
  cut_intro; intro m mh hA; exact pw_cut hA
theorem B10553.cut_3510 : CutOK B10553.plan B10553.plan.cuts[211]! := by
  cut_intro; intro m mh hA; exact pw_cut hA
theorem B10553.cut_352c : CutOK B10553.plan B10553.plan.cuts[212]! := by
  cut_intro; intro m mh hA; exact pw_cut hA
theorem B10553.cut_3550 : CutOK B10553.plan B10553.plan.cuts[213]! := by
  cut_intro; intro m mh hA; exact pw_cut hA
theorem B10553.cut_3610 : CutOK B10553.plan B10553.plan.cuts[214]! := by
  cut_intro; intro m mh hA; exact pw_cut hA
theorem B10553.cut_3648 : CutOK B10553.plan B10553.plan.cuts[215]! := by
  cut_intro; intro m mh hA; exact pw_cut hA

end ZesuExec.Fn.SortBlock.C10553
