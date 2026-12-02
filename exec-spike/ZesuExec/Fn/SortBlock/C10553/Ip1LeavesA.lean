import ZesuExec.Fn.SortBlock.C10553.IpLeafLib

/-!
# `sort.block.block__anon_10553`: the in-place level's head, square root, buffer search leaves (S28, P1; plan 202, 295–310)
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy Inv MergeOf Sorted)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

/-! ## Helpers -/

section
variable {m : Machine} {g D s : Nat}

/-- The sizes of the search. -/
private theorem i1_sizes (hp : Pre cfg m) (hl : LvOk m g D) (hL : 512 ≤ lS m D g) (hs : IsSqrt (lS m D g) s) :
    21 < s ∧ 2 ≤ iB m D g s ∧ iB m D g s = lS m D g / s + 1 ∧ 2 * iB m D g s ≤ lS m D g ∧
    iF m D g s = (if s ≤ 512 then iB m D g s else 2 * iB m D g s) ∧ iB m D g s ≤ iF m D g s ∧
    iF m D g s ≤ lS m D g ∧ lS m D g < len m ∧ len m < 2 ^ 26 ∧ s ≤ lS m D g := by
  have h21 := sqrt_ge hs hL
  have h2 := two_buf_le hs hL
  have hb := lS_bounds hl
  have hlen := len_lt hp
  have hss : s ≤ s * s := Nat.le_mul_self s
  have hd : 1 ≤ lS m D g / s := (Nat.le_div_iff_mul_le (by omega)).2 (by have := hs.1; omega)
  refine ⟨h21, by simp only [iB, ipBuf]; omega, rfl, h2, rfl, ipBuf_le_find, ipFind_le hs hL, hb.2,
    hlen, by have := hs.1; omega⟩

/-- Every phase's slots contain the level's. -/
private theorem i1B_sub {q : I1} : ∀ p ∈ i1B m g D, p ∈ q.slots m g D s := by
  intro p hp
  cases q <;> simp only [I1.slots, i1M, i1I, i1S, i1D, i1P, i1L, List.mem_append] <;> simp [hp]

/-- `bI1` read off slot 280. -/
private theorem bI1_of {mh : Machine} {q : I1} (hs : SlotsAre mh (frame cfg m) (q.slots m g D s))
    (hlv : LvOk m g D) (hl : len m < 2 ^ 26) :
    bI1 m mh = 2 ^ 56 * (31 - Nat.log2 (lS m D g)) + 2 ^ 20 + 2 ^ 53 + 2 ^ 29 * len m + 2 ^ 21 := by
  unfold bI1 bI0
  rw [slS_eq hs (i1B_sub _ (by simp [i1B])) hlv hl]

/-- The items across a step that keeps them. -/
private theorem it_keep {mh m' : Machine} {Q : (Nat → Nat → Byte) → Prop}
    (h : I1It m mh g D id Q)
    (hk : ∀ e < len m, ∀ o < cfg.E, m'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o))) :
    I1It m m' g D id Q := by
  obtain ⟨G1, h1, h2, h3⟩ := h
  exact ⟨G1, h1, h2.keep hk, h3⟩

end

private theorem w_beq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (w a == w b) = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro e; have := congrArg BitVec.toNat e
    simpa [w, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
  · rintro rfl; rfl

private theorem w_bne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (w a != w b) = !decide (a = b) := by
  rw [bne, w_beq ha hb]

/-- `skip` at count `a`: at least one, at most `L - a`. -/
private theorem skp_bounds {m : Machine} {g D s a : Nat} (ha : a < iF m D g s) (hF : iF m D g s ≤ lS m D g) :
    1 ≤ skp m D g s a ∧ skp m D g s a ≤ lS m D g - a :=
  ⟨skip_pos (by omega) (by omega), Nat.div_le_self _ _⟩

/-- At `B10553+0x2e64` the comparison `lt(value, items[a + skip - 1])` returned true (distinct keys). -/
private theorem fr_res {pc : Nat} {m mh : Machine} (hA : (i1F pc .fr).A m mh) : mh.reg 10 = 1 := by
  obtain ⟨g, D, s, a, b, kb, hpre, -, -, hlv, hL, -, hP, -, -⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hz := i1_sizes hpre hlv hL5 hsq
  have hk := skp_bounds haF hz.2.2.2.2.2.2.1
  obtain ⟨G1, hi, -, -, h10⟩ := hP
  rw [h10, ip_strict hpre hlv hi (by omega) (by omega)]; rfl

/-- At `B10553+0x2ee4` the comparison `lt(value, items[a + b/2])` returned true (distinct keys). -/
private theorem br_res {pc : Nat} {m mh : Machine} (hA : (i1F pc .br).A m mh) : mh.reg 10 = 1 := by
  obtain ⟨g, D, s, a, b, kb, hpre, -, -, hlv, hL, -, hP, -, -⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, hb1, hbk⟩ := hL
  have hz := i1_sizes hpre hlv hL5 hsq
  have hk := skp_bounds haF hz.2.2.2.2.2.2.1
  obtain ⟨G1, hi, -, -, h10⟩ := hP
  rw [h10, ip_strict hpre hlv hi (by omega) (by omega)]; rfl

/-! ## Infeasible leaves -/

theorem B10553.leaf_2da0_0 : LeafGoal B10553.plan B10553.plan.cuts[300]! (B10553.plan.leaves addr% B10553 + 0x2da0)[0]! := by
  -- infeasible (arithmetic)
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  have hz := i1_sizes hpre hlv hL.1 hL.2
  have hc0 := hc _ List.mem_cons_self
  simp only [I1.regs, RegsAre] at hr
  exfalso
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, envF_vars cfg m mh 19 (by decide),
    hr.2.2.2.2.1] at hc0
  rw [w_ult (by omega) (by decide)] at hc0; simp at hc0; omega

theorem B10553.leaf_2e20_0 : LeafGoal B10553.plan B10553.plan.cuts[302]! (B10553.plan.leaves addr% B10553 + 0x2e20)[0]! := by
  -- infeasible (arithmetic)
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hz := i1_sizes hpre hlv hL5 hsq
  have hc0 := hc _ List.mem_cons_self
  simp only [I1.regs, RegsAre] at hr
  exfalso
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, Sym.eval_bin, BinOp.eval,
    envF_vars cfg m mh 20 (by decide), envF_vars cfg m mh 23 (by decide), hr.2.1, hr.2.2.1] at hc0
  rw [show (1#64 : Word) = w 1 from rfl, w_add, w_beq (by omega) (by omega)] at hc0
  simp at hc0; omega

theorem B10553.leaf_2f60_0 : LeafGoal B10553.plan B10553.plan.cuts[310]! (B10553.plan.leaves addr% B10553 + 0x2f60)[0]! := by
  -- infeasible (arithmetic)
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  have hz := i1_sizes hpre hlv hL.1 hL.2
  have hc0 := hc _ List.mem_cons_self
  simp only [I1.regs, RegsAre] at hr
  have s408 : (Sym.init 0 408 8).eval (envF cfg m mh) = w (lS m D g / s) :=
    slot_init hsl (by simp [I1.slots, i1S, i1I, i1M])
  exfalso
  simp only [SBool.eval, Sym.eval_var, envF_vars cfg m mh 24 (by decide), hr.2.2.2.2.2.2.2.1] at hc0
  rw [s408, w_ult (by omega) (by omega)] at hc0; simp at hc0; omega

theorem B10553.leaf_2f60_1 : LeafGoal B10553.plan B10553.plan.cuts[310]! (B10553.plan.leaves addr% B10553 + 0x2f60)[1]! := by
  -- infeasible (arithmetic)
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  have hz := i1_sizes hpre hlv hL.1 hL.2
  have hc0 := hc _ List.mem_cons_self
  simp only [I1.regs, RegsAre] at hr
  have s408 : (Sym.init 0 408 8).eval (envF cfg m mh) = w (lS m D g / s) :=
    slot_init hsl (by simp [I1.slots, i1S, i1I, i1M])
  exfalso
  simp only [SBool.eval, Sym.eval_var, envF_vars cfg m mh 24 (by decide), hr.2.2.2.2.2.2.2.1] at hc0
  rw [s408, w_ult (by omega) (by omega)] at hc0; simp at hc0; omega

theorem B10553.leaf_2f60_4 : LeafGoal B10553.plan B10553.plan.cuts[310]! (B10553.plan.leaves addr% B10553 + 0x2f60)[4]! := by
  -- infeasible (arithmetic)
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  have hz := i1_sizes hpre hlv hL.1 hL.2
  have c1 := hc (.ne (.var 24) (.var 14)) (by decide)
  have c3 := hc (.geu (.init 0 328 8) (.lit 513)) (by decide)
  simp only [I1.regs, RegsAre] at hr
  have s328 : (Sym.init 0 328 8).eval (envF cfg m mh) = w s :=
    slot_init hsl (by simp [I1.slots, i1S, i1I, i1M])
  exfalso
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, envF_vars cfg m mh 24 (by decide),
    envF_vars cfg m mh 14 (by decide), hr.2.2.1, hr.2.2.2.2.2.2.2.1] at c1 c3
  rw [w_bne (by omega) (by omega)] at c1
  rw [s328, show (513#64 : Word) = w 513 from rfl, w_ult (by omega) (by omega)] at c3
  simp at c1 c3; rw [if_neg (by omega)] at hz; omega

theorem B10553.leaf_2f60_5 : LeafGoal B10553.plan B10553.plan.cuts[310]! (B10553.plan.leaves addr% B10553 + 0x2f60)[5]! := by
  -- infeasible (arithmetic)
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  have hz := i1_sizes hpre hlv hL.1 hL.2
  have c1 := hc (.ne (.var 24) (.var 14)) (by decide)
  have c3 := hc (.geu (.init 0 328 8) (.lit 513)) (by decide)
  simp only [I1.regs, RegsAre] at hr
  have s328 : (Sym.init 0 328 8).eval (envF cfg m mh) = w s :=
    slot_init hsl (by simp [I1.slots, i1S, i1I, i1M])
  exfalso
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, envF_vars cfg m mh 24 (by decide),
    envF_vars cfg m mh 14 (by decide), hr.2.2.1, hr.2.2.2.2.2.2.2.1] at c1 c3
  rw [w_bne (by omega) (by omega)] at c1
  rw [s328, show (513#64 : Word) = w 513 from rfl, w_ult (by omega) (by omega)] at c3
  simp at c1 c3; rw [if_neg (by omega)] at hz; omega

theorem B10553.leaf_2f60_6 : LeafGoal B10553.plan B10553.plan.cuts[310]! (B10553.plan.leaves addr% B10553 + 0x2f60)[6]! := by
  -- infeasible (arithmetic)
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  have c1 := hc (.ne (.var 24) (.var 14)) (by decide)
  have c2 := hc (.eq (.var 19) (.var 14)) (by decide)
  simp only [I1.regs, RegsAre] at hr
  exfalso
  simp only [SBool.eval, Sym.eval_var, envF_vars cfg m mh 24 (by decide),
    envF_vars cfg m mh 19 (by decide), envF_vars cfg m mh 14 (by decide), hr.2.2.2.2.1,
    hr.2.2.2.2.2.2.2.1] at c1 c2
  simp only [bne, c2, Bool.not_true] at c1
  exact Bool.false_ne_true c1

theorem B10553.leaf_2e64_1 : LeafGoal B10553.plan B10553.plan.cuts[304]! (B10553.plan.leaves addr% B10553 + 0x2e64)[1]! := by
  -- infeasible (distinct keys)
  leaf_intro
  intro m mh hA hc
  have h10 := fr_res hA
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, Sym.eval_bin, BinOp.eval,
    envF_vars cfg m mh 10 (by decide)] at hc0
  rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10] at hc0
  exact absurd hc0 (by decide)

theorem B10553.leaf_2e64_2 : LeafGoal B10553.plan B10553.plan.cuts[304]! (B10553.plan.leaves addr% B10553 + 0x2e64)[2]! := by
  -- infeasible (distinct keys)
  leaf_intro
  intro m mh hA hc
  have h10 := fr_res hA
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, Sym.eval_bin, BinOp.eval,
    envF_vars cfg m mh 10 (by decide)] at hc0
  rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10] at hc0
  exact absurd hc0 (by decide)

theorem B10553.leaf_2e64_3 : LeafGoal B10553.plan B10553.plan.cuts[304]! (B10553.plan.leaves addr% B10553 + 0x2e64)[3]! := by
  -- infeasible (distinct keys)
  leaf_intro
  intro m mh hA hc
  have h10 := fr_res hA
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, Sym.eval_bin, BinOp.eval,
    envF_vars cfg m mh 10 (by decide)] at hc0
  rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10] at hc0
  exact absurd hc0 (by decide)

theorem B10553.leaf_2ee4_1 : LeafGoal B10553.plan B10553.plan.cuts[308]! (B10553.plan.leaves addr% B10553 + 0x2ee4)[1]! := by
  -- infeasible (distinct keys)
  leaf_intro
  intro m mh hA hc
  have h10 := br_res hA
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, hb1, hbk⟩ := hL
  have hz := i1_sizes hpre hlv hL5 hsq
  simp only [I1.regs, RegsAre] at hr
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, Sym.eval_bin, BinOp.eval,
    envF_vars cfg m mh 10 (by decide), envF_vars cfg m mh 25 (by decide),
    envF_vars cfg m mh 20 (by decide), hr.2.1, hr.2.2.2.2.2.2.1] at hc1
  rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10,
    show ((1 : Word) &&& 1#64) + 18446744073709551615#64 = 0#64 by decide, BitVec.zero_and,
    BitVec.zero_add, w_beq (by omega) (by omega)] at hc1
  simp at hc1; omega

/-! ## The level head → the square root -/

theorem B10553.leaf_2204_0 : LeafGoal B10553.plan B10553.plan.cuts[202]! (B10553.plan.leaves addr% B10553 + 0x2204)[0]! := by
  leaf_intro
  intro m mh hA hc
  have hbl := bLv_ge hA
  obtain ⟨g, D, hpre, -, hcom, hlv, hsl, hit, hr⟩ := lvF_iff.mp hA
  simp only [Bool.false_eq_true, if_false] at hit
  have hR0 := hr
  simp only [lvRegs, RegsAre] at hR0
  obtain ⟨g9, g14, g15, g18, g20, g25, g27, -⟩ := hR0
  have hl26 := len_lt hpre
  have hb := lS_bounds hlv
  have v := envF_vars cfg m mh
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, v 15 (by decide), g15] at hc0
  have h512 : 512 ≤ lS m D g := by
    rw [show (512#64 : Word) = w 512 from rfl, w_ult (by omega) (by omega)] at hc0; simp at hc0; omega
  refine ⟨by simp, by dsimp only; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have s264 : FrameU64 m' (frame cfg m) 264 (w (lR m D g)) :=
    frameU64_val hm' (by decide) (sv := .var 14) rfl (by decide) (by rw [Sym.eval_var, v 14 (by decide), g14])
  have s280 : FrameU64 m' (frame cfg m) 280 (w (lS m D g)) :=
    frameU64_val hm' (by decide) (sv := .var 15) rfl (by decide) (by rw [Sym.eval_var, v 15 (by decide), g15])
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D 0 .sq0) := by
    simp only [I1.slots, i1B]
    exact SlotsAre.append (slotsAre_keep hm' (by decide) (by rfl) hsl) ⟨s264, s280, trivial⟩
  have hB' := bI1_of hsl' hlv hl26
  have g11 : m'.reg (Fin.ofNat 32 11) = w (4 ^ 31) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; show (Sym.init 0 0 8).eval _ = _
    exact slot_init hsl (by simp [lvSlots])
  have hpb : RegsAre mh (pwBase m) := ⟨g9, g18, g27, trivial⟩
  have hk := regs_run_keep hm' (l := [(15, w (lS m D g)), (25, pm m)]) (by rfl) ⟨g15, g25, trivial⟩
  obtain ⟨Gc, hi, hs⟩ := hit
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, 0, 31, 0, 0, hpre, he, hst.1, hlv,
      ⟨h512, by rw [show (4 : Nat) ^ (31 + 1) = 2 ^ 64 from rfl]; omega, by decide⟩, hsl',
      ⟨Gc, hi, hs.keep hst.2, trivial⟩, regs_run_keep hm' (by rfl) hpb, ⟨g11, hk⟩⟩
  · have h11 : rN1 m' 11 = 2 ^ 62 := by unfold rN1; rw [g11]; rfl
    have := log2_lS_lt hlv hl26
    unfold bSq0 bLv
    rw [hB', h11, Nat.log2_two_pow, show mh.reg 15 = mh.reg (Fin.ofNat 32 15) from rfl, g15,
      lv_reg15 hlv hl26]
    have : 2 ^ 29 * len m < 2 ^ 55 := by omega
    omega

/-! ## `math.sqrt` -/

private theorem log2_four (k : Nat) : Nat.log2 (4 ^ k) = 2 * k := by
  rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul, Nat.log2_two_pow]

private theorem four_lt {k : Nat} (h : k < 32) : 4 ^ k < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ h)) (by decide)

private theorem w_shr2 {x : Nat} (hx : x < 2 ^ 64) : w x >>> ((BitVec.ofNat 64 2).toNat % 64) = w (x / 4) := by
  rw [show (BitVec.ofNat 64 2).toNat % 64 = 2 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, w, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hx]
  have : x / 2 ^ 2 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  rw [Nat.mod_eq_of_lt (by simpa using this)]

theorem B10553.leaf_2c5c_0 : LeafGoal B10553.plan B10553.plan.cuts[295]! (B10553.plan.leaves addr% B10553 + 0x2c5c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hLa, ha32⟩ := hL
  have hl26 := len_lt hpre
  have hbd := lS_bounds hlv
  have hB := bI1_of hsl hlv hl26
  have h4 := four_lt ha32
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g11, g15, g25, -⟩ := hr'
  have v := envF_vars cfg m mh
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, v 15 (by decide), v 11 (by decide), g15, g11] at hc0
  have hlt : lS m D g < 4 ^ a := by rw [w_ult (by omega) h4] at hc0; simpa using hc0
  obtain ⟨ha0, hLa'⟩ := sqp_step hlt (by omega)
  have h11 : rN1 mh 11 = 4 ^ a := by unfold rN1; rw [g11]; simp [w, Nat.mod_eq_of_lt h4]
  refine ⟨by simp, by dsimp only; unfold bSq0; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .sq0) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hB' := bI1_of hsl' hlv hl26
  have e4 : 4 ^ a / 4 = 4 ^ (a - 1) := by
    rw [show a = a - 1 + 1 by omega, four_div, Nat.add_sub_cancel]
  have g11' : m'.reg (Fin.ofNat 32 11) = w (4 ^ (a - 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; show (Sym.bin .srl (.var 11) (.lit 2)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 11 (by decide), g11]
    rw [w_shr2 h4, e4]
  have hk := regs_run_keep hm' (l := [(15, w (lS m D g)), (25, pm m)]) (by rfl) ⟨g15, g25, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i1F_iff.mpr ⟨g, D, s, a - 1, b, kb, hpre, he, hst.1, hlv, ⟨hL5, hLa', by omega⟩, hsl',
      it_keep hP hst.2, regs_run_keep hm' (by rfl) hb, ⟨g11', hk⟩⟩
  · have h11' : rN1 m' 11 = 4 ^ (a - 1) := by
      unfold rN1; rw [g11']; simp [w, Nat.mod_eq_of_lt (four_lt (k := a - 1) (by omega))]
    unfold bSq0
    rw [hB', hB, h11', h11, log2_four, log2_four]
    omega

theorem B10553.leaf_2c5c_1 : LeafGoal B10553.plan B10553.plan.cuts[295]! (B10553.plan.leaves addr% B10553 + 0x2c5c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hLa, ha32⟩ := hL
  have hl26 := len_lt hpre
  have hbd := lS_bounds hlv
  have hB := bI1_of hsl hlv hl26
  have h4 := four_lt ha32
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g11, g15, g25, -⟩ := hr'
  have v := envF_vars cfg m mh
  have h11 : rN1 mh 11 = 4 ^ a := by unfold rN1; rw [g11]; simp [w, Nat.mod_eq_of_lt h4]
  refine ⟨by simp, by dsimp only; unfold bSq0; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .sq1) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hB' := bI1_of hsl' hlv hl26
  have g10' : m'.reg (Fin.ofNat 32 10) = w (4 ^ a) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 10]; show (Sym.var 11).eval _ = _
    simp only [Sym.eval_var, v 11 (by decide), g11]
  have g11' : m'.reg (Fin.ofNat 32 11) = w (lS m D g - 0 * 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; show (Sym.var 15).eval _ = _
    simp only [Sym.eval_var, v 15 (by decide), g15]; rfl
  have g13' : m'.reg (Fin.ofNat 32 13) = w (0 * 2 ^ (a + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 13]; show (Sym.lit 0).eval _ = _
    simp [Sym.eval_lit, w]
  have hk := regs_run_keep hm' (l := [(25, pm m)]) (by rfl) ⟨g25, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, 0, kb, hpre, he, hst.1, hlv, ⟨hL5, by simp, ?_, ha32⟩, hsl',
      it_keep hP hst.2, regs_run_keep hm' (by rfl) hb, ⟨g10', g11', g13', hk⟩⟩
    rw [Nat.zero_add, ← Nat.pow_two, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]; exact hLa
  · have h10' : rN1 m' 10 = 4 ^ a := by unfold rN1; rw [g10']; simp [w, Nat.mod_eq_of_lt h4]
    unfold bSq0 bSq1
    rw [hB', hB, h10', h11, log2_four]
    omega

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

private theorem w_mask {op X : Nat} (ho : op < 2 ^ 64) (hX : X < 2 ^ 64) (Y : Word) :
    ((if (w op).ult (w X) then (1 : Word) else 0) + BitVec.ofNat 64 18446744073709551615) &&& Y =
      if X ≤ op then Y else 0 := by
  rw [w_ult ho hX]
  by_cases h : op < X
  · simp only [h, decide_true, if_true, show ¬ X ≤ op by omega, if_false]
    rw [show (1 : Word) + BitVec.ofNat 64 18446744073709551615 = 0#64 by decide, BitVec.zero_and]; rfl
  · simp only [h, decide_false, Bool.false_eq_true, if_false, show X ≤ op by omega, if_true]
    rw [show (0 : Word) + BitVec.ofNat 64 18446744073709551615 = BitVec.allOnes 64 by decide,
      BitVec.allOnes_and]

private theorem w_sub_le {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 64) : w a - w b = w (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [w, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h ha)]
  omega

private theorem w_shr1 {x : Nat} (hx : x < 2 ^ 64) : w x >>> ((BitVec.ofNat 64 1).toNat % 64) = w (x / 2) := by
  rw [show (BitVec.ofNat 64 1).toNat % 64 = 1 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, w, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hx]
  have : x / 2 ^ 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  rw [Nat.mod_eq_of_lt (by simpa using this)]

private theorem lt_sq {b L : Nat} (h : b * b ≤ L) (hL : L < 2 ^ 26) : b < 2 ^ 13 := by
  rcases Nat.lt_or_ge b (2 ^ 13) with h' | h'
  · exact h'
  · have := Nat.mul_le_mul h' h'; omega

theorem B10553.leaf_2c70_0 : LeafGoal B10553.plan B10553.plan.cuts[296]! (B10553.plan.leaves addr% B10553 + 0x2c70)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hbb, hLt, ha32⟩ := hL
  have hl26 := len_lt hpre
  have hbd := lS_bounds hlv
  have hB := bI1_of hsl hlv hl26
  have h4 := four_lt ha32
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g10, g11, g13, g25, -⟩ := hr'
  have v := envF_vars cfg m mh
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), g10,
    w_shr2 h4] at hc0
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · exact absurd hc0 (by decide)
    · exact h
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have h10 : rN1 mh 10 = 4 ^ (k + 1) := by unfold rN1; rw [g10]; simp [w, Nat.mod_eq_of_lt h4]
  refine ⟨by simp, by dsimp only; unfold bSq1; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .sq1) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hB' := bI1_of hsl' hlv hl26
  -- the step's arithmetic
  have hb13 := lt_sq hbb (by omega)
  have hp : 2 ^ (k + 1 + 1) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
  have hres : b * 2 ^ (k + 1 + 1) < 2 ^ 45 := by
    have := Nat.mul_lt_mul_of_lt_of_le hb13 hp (Nat.two_pow_pos 32); omega
  have h4' : 4 ^ (k + 1) ≤ 4 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show (4 : Nat) ^ 31 = 2 ^ 62 from rfl] at h4'
  have hsq := sq_step (L := lS m D g) (k := k) (res := b * 2 ^ (k + 1 + 1)) (op := lS m D g - b * b)
    ⟨b, rfl, Nat.sub_add_cancel hbb, hLt⟩
  obtain ⟨R, hres', hop', hlt'⟩ := hsq
  have e10 : w (4 ^ (k + 1)) + w (b * 2 ^ (k + 1 + 1)) = w (b * 2 ^ (k + 1 + 1) + 4 ^ (k + 1)) := by
    rw [w_add, Nat.add_comm]
  have g10' : m'.reg (Fin.ofNat 32 10) = w (4 ^ k) := by
    rd hm' 10
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), g10]
    rw [w_shr2 h4, four_div]
  have g11' : m'.reg (Fin.ofNat 32 11) = w (lS m D g - R * R) := by
    rd hm' 11
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), g10,
      v 11 (by decide), g11, v 13 (by decide), g13, e10]
    rw [w_mask (by omega) (by omega)]
    have e : lS m D g - R * R = lS m D g - b * b -
        (if b * 2 ^ (k + 1 + 1) + 4 ^ (k + 1) ≤ lS m D g - b * b then
          b * 2 ^ (k + 1 + 1) + 4 ^ (k + 1) else 0) := by omega
    rw [e]; split
    · exact w_sub_le (by assumption) (by omega)
    · simp
  have g13' : m'.reg (Fin.ofNat 32 13) = w (R * 2 ^ (k + 1)) := by
    rd hm' 13
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), g10,
      v 11 (by decide), g11, v 13 (by decide), g13, e10]
    rw [w_mask (by omega) (by omega), w_shr1 (by omega), ← hres']
    split
    · rw [w_add, Nat.add_comm]
    · simp
  have hk := regs_run_keep hm' (l := [(25, pm m)]) (by rfl) ⟨g25, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i1F_iff.mpr ⟨g, D, s, k, R, kb, hpre, he, hst.1, hlv, ⟨hL5, by omega, hlt', by omega⟩, hsl',
      it_keep hP hst.2, regs_run_keep hm' (by rfl) hb, ⟨g10', g11', g13', hk⟩⟩
  · have h10' : rN1 m' 10 = 4 ^ k := by
      unfold rN1; rw [g10']; simp [w, Nat.mod_eq_of_lt (four_lt (k := k) (by omega))]
    unfold bSq1
    rw [hB', hB, h10', h10, log2_four, log2_four]
    omega

/-! ## `memset` of `pull` (`frame + 53672`, 80 bytes of zero) -/

section
variable {m mh m'' : Machine}

/-- An address in `[frame + 53672, frame + 53752)` is a frame byte there. -/
private theorem set_addr (h : Pre cfg m) {x : Word}
    (hx : (frame cfg m).toNat + 53672 ≤ x.toNat ∧ x.toNat < (frame cfg m).toNat + 53672 + 80) :
    ∃ j, 53672 ≤ j ∧ j < 53752 ∧ x = frame cfg m + w j := by
  refine ⟨x.toNat - (frame cfg m).toNat, by omega, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [frame_addr h (by simp only [cfg_fs]; omega)]; omega

/-- `memset`'s `Pre` on `pull`. -/
private theorem set_pre (h : Pre cfg m) (hc : Common cfg m mh)
    (h10 : mh.reg 10 = frame cfg m + w 53672) (h12 : mh.reg 12 = w 80) (hra : RetAligned mh) :
    Fn.Memset.Pre mh ∧ Ctx := by
  refine ⟨?_, h.ctx⟩
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  simp only [cfg_fs, cfg_stack] at hf hlo
  have t10 : (mh.reg 10).toNat = (frame cfg m).toNat + 53672 := by
    rw [h10]; exact frame_addr h (by simp only [cfg_fs]; omega)
  refine ⟨hra, .inr ?_⟩
  rw [t10, h12, show (w 80).toNat = 80 from rfl]
  simp only [Machine.dstOk, Bool.and_eq_true]
  refine ⟨by simp [Machine.writable, Machine.inRange]; unfold Layout.ramLo Layout.ramHi at *; omega, ?_⟩
  apply readBytes_isSome_of
  intro t ht
  have e : BitVec.ofNat 64 ((frame cfg m).toNat + 53672 + t) = frame cfg m + w (53672 + t) := by
    apply BitVec.eq_of_toNat_eq
    rw [frame_addr h (by simp only [cfg_fs]; omega)]
    simp only [BitVec.toNat_ofNat]; unfold Layout.ramHi at hhi; omega
  rw [e, frame_eq_low h (by simp only [cfg_fs]; omega)]
  exact hc.2.2.2.2.1 _ (by simp only [cfg_fs, cfg_stack]; omega)

section
variable (h : Pre cfg m) (h10 : mh.reg 10 = frame cfg m + w 53672) (h11 : mh.reg 11 = 0)
  (h12 : mh.reg 12 = w 80) (hp : Fn.Memset.Post mh m'')
include h h10 h11 h12 hp

/-- The memory after `memset` of `pull`. -/
private theorem set_mem (x : Word) :
    m''.mem x = if (frame cfg m).toNat + 53672 ≤ x.toNat ∧ x.toNat < (frame cfg m).toNat + 53672 + 80
      then some 0 else mh.mem x := by
  have t10 : (mh.reg 10).toNat = (frame cfg m).toNat + 53672 := by
    rw [h10]; exact frame_addr h (by simp only [cfg_fs]; omega)
  rw [hp.1, t10, h12, h11]; rfl

private theorem set_keep {x : Word} (hx : ¬ ∃ j, 53672 ≤ j ∧ j < 53752 ∧ x = frame cfg m + w j) :
    m''.mem x = mh.mem x := by
  rw [set_mem h h10 h11 h12 hp, if_neg fun hr => hx (set_addr h hr)]

private theorem set_zero {j : Nat} (hj : 53672 ≤ j) (hj' : j < 53752) :
    m''.mem (frame cfg m + w j) = some 0 := by
  rw [set_mem h h10 h11 h12 hp, if_pos (by rw [frame_addr h (by simp only [cfg_fs]; omega)]; omega)]

private theorem set_common (hc : Common cfg m mh) : Common cfg m m'' := by
  refine common_frame h hc (fun a hne => .inl ?_) (fun j hj => ?_) (hp.2.2 2 (by decide) (by decide))
    (hp.2.2 8 (by decide) (by decide))
  · by_cases hx : ∃ j, 53672 ≤ j ∧ j < 53752 ∧ a = frame cfg m + w j
    · obtain ⟨j, h1, h2, rfl⟩ := hx
      exact ⟨j, by simp only [cfg_fs]; omega, rfl, fun hs => by have := savedOffs_hi j hs; omega⟩
    · exact absurd (set_keep h h10 h11 h12 hp hx) hne
  · by_cases hr : 53672 ≤ j ∧ j < 53752
    · rw [set_zero h h10 h11 h12 hp hr.1 hr.2]; rfl
    · rw [set_keep h h10 h11 h12 hp ?_]
      · rw [frame_eq_low h hj]; exact hc.2.2.2.2.1 _ (by simp only [cfg_fs, cfg_stack] at *; omega)
      · rintro ⟨j', h1, h2, he⟩
        have := congrArg BitVec.toNat he
        rw [frame_addr h hj, frame_addr h (by simp only [cfg_fs]; omega)] at this; omega

private theorem set_slots {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L)
    (hL : (L.all fun p => decide (p.1 + 8 ≤ 53672)) = true) : SlotsAre m'' (frame cfg m) L := by
  induction L with
  | nil => trivial
  | cons p L ih =>
    obtain ⟨o, v⟩ := p
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hL
    obtain ⟨hs1, hs2⟩ := hs
    refine ⟨hs1.keep fun t ht => set_keep h h10 h11 h12 hp ?_, ih hs2 hL.2⟩
    rintro ⟨j', h1', h2', he⟩
    have := congrArg BitVec.toNat he
    rw [frame_addr h (by simp only [cfg_fs]; omega), frame_addr h (by simp only [cfg_fs]; omega)] at this
    omega

private theorem set_pull0 : SlotsAre m'' (frame cfg m) pull0 := by
  have hz : ∀ L : List Nat, (∀ i ∈ L, i < 10) →
      SlotsAre m'' (frame cfg m) (L.map fun i => (53672 + 8 * i, w 0)) := by
    intro L hL
    induction L with
    | nil => trivial
    | cons i L ih =>
      have hi := hL i List.mem_cons_self
      refine ⟨fun t ht => ?_, ih fun j hj => hL j (List.mem_cons_of_mem _ hj)⟩
      rw [set_zero h h10 h11 h12 hp (by omega) (by omega)]; simp [byteOf]
  exact hz _ fun i hi => List.mem_range.mp hi

private theorem set_items : ∀ e < len m, ∀ o < cfg.E,
    m''.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)) := by
  intro e he o ho
  refine set_keep h h10 h11 h12 hp ?_
  rintro ⟨j, h1, h2, he'⟩
  exact items_not_stack h (in_items h he ho) (by rw [he']; exact frame_in_stack h (by simp only [cfg_fs]; omega))

end

/-- Registers across `memset` (all but `t0`, `a1` kept). -/
private theorem regsW_set {mh m'' : Machine} {l : List (Nat × Word)}
    (hk : ∀ i : Fin 32, i ≠ 5 → i ≠ 11 → m''.reg i = mh.reg i)
    (hs : (l.all fun p => decide (p.1 < 32 ∧ p.1 ≠ 5 ∧ p.1 ≠ 11)) = true) (h : RegsAre mh l) :
    RegsAre m'' l := by
  induction l with
  | nil => trivial
  | cons p l ih =>
    obtain ⟨r, v⟩ := p
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨h1, h2⟩ := h
    refine ⟨(hk _ ?_ ?_).trans h1, ih hs.2 h2⟩
    · intro e; have := congrArg Fin.val e; simp at this; omega
    · intro e; have := congrArg Fin.val e; simp at this; omega

private theorem w_shl1 {x : Nat} (hx : 2 * x < 2 ^ 64) : w x <<< ((BitVec.ofNat 64 1).toNat % 64) = w (2 * x) := by
  rw [show (BitVec.ofNat 64 1).toNat % 64 = 1 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, w, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega)]
  omega

private theorem i1a_wdiv {x u : Nat} (hx : x < 2 ^ 64) (hu : u < 2 ^ 64) : w x / w u = w (x / u) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_udiv, w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hu]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]

end

theorem B10553.leaf_2c70_1 : LeafGoal B10553.plan B10553.plan.cuts[296]! (B10553.plan.leaves addr% B10553 + 0x2c70)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hbb, hLt, ha32⟩ := hL
  have hl26 := len_lt hpre
  have hbd := lS_bounds hlv
  have hB := bI1_of hsl hlv hl26
  have h4 := four_lt ha32
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g10, g11, g13, g25, -⟩ := hr'
  have v := envF_vars cfg m mh
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), g10,
    w_shr2 h4] at hc0
  have ha0 : a = 0 := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · exact h0
    · obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
      rw [four_div] at hc0
      have h4k := four_lt (k := k) (by omega)
      have := congrArg BitVec.toNat (beq_iff_eq.mp hc0)
      simp only [w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4k] at this
      have hp : 0 < 4 ^ k := Nat.pow_pos (by decide)
      simp at this
  subst ha0
  have h10 : rN1 mh 10 = 1 := by unfold rN1; rw [g10]; rfl
  -- the last step and `s`
  have hb13 := lt_sq hbb (by omega)
  have hsq := sq_done (L := lS m D g) (res := b * 2 ^ (0 + 1)) (op := lS m D g - b * b)
    ⟨b, rfl, Nat.sub_add_cancel hbb, hLt⟩
  have es : b * 2 ^ (0 + 1) / 2 + (if b * 2 ^ (0 + 1) + 1 ≤ lS m D g - b * b then 1 else 0) =
      b + (if 2 * b + 1 ≤ lS m D g - b * b then 1 else 0) := by
    rw [show b * 2 ^ (0 + 1) = 2 * b by omega]; omega
  rw [es] at hsq
  generalize hS : b + (if 2 * b + 1 ≤ lS m D g - b * b then 1 else 0) = S at hsq
  have hz := i1_sizes hpre hlv hL5 hsq
  have hS0 : 0 < S := by omega
  have hSL : S ≤ lS m D g := hz.2.2.2.2.2.2.2.2.2
  have s280 : (Sym.init 0 280 8).eval (envF cfg m mh) = w (lS m D g) :=
    slot_init hsl (by simp [I1.slots, i1B])
  have e13 : ((if (w (lS m D g - b * b)).ult (w 1 + w (b * 2 ^ (0 + 1))) then (1 : Word) else 0) +
      BitVec.ofNat 64 18446744073709551615 &&& w 1) + w (b * 2 ^ (0 + 1)) >>> ((BitVec.ofNat 64 1).toNat % 64) =
      w S := by
    rw [w_add, w_mask (by omega) (by omega), w_shr1 (by omega), ← hS]
    split
    · rw [if_pos (by omega), w_add]; congr 1; omega
    · rw [if_neg (by omega)]; simp
  have hSw : w S ≠ 0 := by
    intro h0; have := congrArg BitVec.toNat h0
    simp only [w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show S < 2 ^ 64 by omega)] at this; simp at this; omega
  have eD : (if w S = 0 then -1 else w (lS m D g) / w S) = w (lS m D g / S) := by
    rw [if_neg hSw]; exact i1a_wdiv (by omega) (by omega)
  have hbuf := hz.2.2.2.1
  have eB : ((if w S = 0 then -1 else w (lS m D g) / w S) + 1#64) <<< ((1#64).toNat % 64) =
      w (2 * iB m D g S) := by
    rw [eD, show (1#64 : Word) = w 1 from rfl, w_add, w_shl1 (by omega), hz.2.2.1]
  have eF : (if BitVec.ult (w (lS m D g)) (w (2 * iB m D g S)) = true then (1 : Word) else 0) = 0 := by
    rw [w_ult (by omega) (by omega)]
    simp only [decide_eq_true_eq, show ¬ lS m D g < 2 * iB m D g S by omega, if_false]
  have eS : (if BitVec.ult (w S) 513#64 = true then (1 : Word) else 0) = fl512 S := by
    rw [show (513#64 : Word) = w 513 from rfl, w_ult (by omega) (by omega)]
    simp only [decide_eq_true_eq]; unfold fl512
    by_cases h5 : S ≤ 512
    · rw [if_pos (by omega), if_pos h5]
    · rw [if_neg (by omega), if_neg h5]
  refine ⟨by simp, by dsimp only; unfold bSq1; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hk0 := slotsAre_keep hm' (by decide) (by rfl) hsl
  have s328 : FrameU64 m' (frame cfg m) 328 (w S) := frameU64_val hm' (by decide) rfl (by decide) (by
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 11 (by decide),
      v 13 (by decide), g10, g11, g13]
    exact e13)
  have s408 : FrameU64 m' (frame cfg m) 408 (w (lS m D g / S)) := frameU64_val hm' (by decide) rfl (by decide) (by
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 11 (by decide),
      v 13 (by decide), g10, g11, g13, s280]
    rw [e13, eD])
  have hsl' : SlotsAre m' (frame cfg m) (i1M m g D S) := SlotsAre.append hk0 ⟨s408, s328, trivial⟩
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2ce8 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10' : m'.reg 10 = frame cfg m + w 53672 := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl]
    rd hm' 10; simp [Sym.eval, envF, entryEnv, Env.base]
  have g11' : m'.reg 11 = 0 := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl]; rd hm' 11; rfl
  have g12' : m'.reg 12 = w 80 := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl]; rd hm' 12; rfl
  have q19 : m'.reg (Fin.ofNat 32 19) = w (2 * iB m D g S) := by
    rd hm' 19
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 11 (by decide),
      v 13 (by decide), g10, g11, g13, s280]
    rw [e13, eB]
  have q20 : m'.reg (Fin.ofNat 32 20) = fl512 S := by
    rd hm' 20
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 11 (by decide),
      v 13 (by decide), g10, g11, g13, s280]
    rw [e13, eB, eF, eS]; exact BitVec.or_zero
  have q21 : m'.reg (Fin.ofNat 32 21) = fl512 S := by
    rd hm' 21
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 11 (by decide),
      v 13 (by decide), g10, g11, g13]
    rw [e13, eS]
  have q22 : m'.reg (Fin.ofNat 32 22) = w 0 := by
    rd hm' 22
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 11 (by decide),
      v 13 (by decide), g10, g11, g13, s280]
    rw [e13, eB, eF]; rfl
  have q23 : m'.reg (Fin.ofNat 32 23) = w (iB m D g S) := by
    rd hm' 23
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 11 (by decide),
      v 13 (by decide), g10, g11, g13, s280]
    rw [e13, eD, show (1#64 : Word) = w 1 from rfl, w_add, hz.2.2.1]
  have hkb := regs_run_keep hm' (by rfl) hb
  have hk25 := regs_run_keep hm' (l := [(25, pm m)]) (by rfl) ⟨g25, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact set_pre hpre hst.1 g10' g12'
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change Fn.Memset.Post m' m'' at hpost
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x2ce8 := by rw [hpost.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' : SlotsAre m'' (frame cfg m) (I1.slots m g D S .ms) := SlotsAre.append (set_slots hpre g10' g11' g12' hpost hsl' (by simp [i1M, i1B, lvSlots])) (set_pull0 hpre g10' g11' g12' hpost)
  · exact hpc''
  · exact i1F_iff.mpr ⟨g, D, S, 0, b, kb, hpre, hpc'', set_common hpre g10' g11' g12' hpost hst.1, hlv,
      ⟨hL5, hsq⟩, hS'', it_keep (it_keep hP hst.2) (set_items hpre g10' g11' g12' hpost),
      regsW_set hpost.2.2 (by simp [pwBase]) hkb,
      regsW_set hpost.2.2 (by simp [I1.regs]) ⟨q19, q20, q21, q22, q23, hk25⟩⟩
  · unfold bMs bSq1
    simp only [memsetC, Fn.Memset.bound]
    rw [bI1_of hS'' hlv hl26, hB, h10]
    rw [show Nat.log2 1 = 0 by simpa using log2_four 0]
    omega


/-! ## After `memset`: the iterator's first range -/

theorem B10553.leaf_2ce8_0 : LeafGoal B10553.plan B10553.plan.cuts[297]! (B10553.plan.leaves addr% B10553 + 0x2ce8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq⟩ := hL
  have hz := i1_sizes hpre hlv hL5 hsq
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g19, g20, g21, g22, g23, g25, -⟩ := hr'
  have v := envF_vars cfg m mh
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, v 20 (by decide), g20] at hc0
  have hs512 : s ≤ 512 := by
    by_cases h : s ≤ 512
    · exact h
    · simp only [fl512, h, if_false] at hc0; exact absurd hc0 (by decide)
  rw [if_pos hs512] at hz
  refine ⟨by simp, by dsimp only; unfold bMs; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hk0 := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .it) := by
    simp only [I1.slots, i1I] at hk0 ⊢
    refine SlotsAre.append (SlotsAre.append hk0.left ⟨?_, ?_, ?_, ?_, ?_, trivial⟩) hk0.right
    · exact frameU64_val hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_var, v 23 (by decide), g23])
    · exact frameU64_val hm' (by decide) rfl (by decide) rfl
    · exact frameU64_val hm' (by decide) rfl (by decide) rfl
    · exact frameU64_val hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 22 (by decide), g22]
        exact BitVec.and_zero)
    · exact frameU64_val hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_var, v 19 (by decide), g19])
  have hB' := bI1_of hsl' hlv hl26
  have hk := regs_run_keep hm' (l := [(25, pm m)]) (by rfl) ⟨g25, trivial⟩
  have s272 : (Sym.init 0 272 8).eval (envF cfg m mh) = w D :=
    slot_init hsl (by simp [I1.slots, i1M, i1B, lvSlots])
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, b, kb, hpre, he, hst.1, hlv, ⟨hL5, hsq⟩, hsl',
      it_keep hP hst.2, regs_run_keep hm' (by rfl) hb, ⟨?_, ?_, ?_, ?_, ?_, ?_, hk⟩⟩
    · rd hm' 5; rfl
    · rd hm' 10; rfl
    · rd hm' 14; simp only [Sym.eval_var, v 19 (by decide), g19]
    · rd hm' 15; exact s272
    · rd hm' 19; simp only [Sym.eval_var, v 23 (by decide), g23]; rw [hz.2.2.2.2.1]
    · rd hm' 23; rfl
  · unfold bMs; rw [hB', hB]; omega

theorem B10553.leaf_2ce8_1 : LeafGoal B10553.plan B10553.plan.cuts[297]! (B10553.plan.leaves addr% B10553 + 0x2ce8)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq⟩ := hL
  have hz := i1_sizes hpre hlv hL5 hsq
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g19, g20, g21, g22, g23, g25, -⟩ := hr'
  have v := envF_vars cfg m mh
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, v 20 (by decide), g20] at hc0
  have hs512 : ¬ s ≤ 512 := by
    intro h; simp only [fl512, h, if_true] at hc0; exact absurd hc0 (by decide)
  rw [if_neg hs512] at hz
  refine ⟨by simp, by dsimp only; unfold bMs; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hk0 := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .it) := by
    simp only [I1.slots, i1I] at hk0 ⊢
    refine SlotsAre.append (SlotsAre.append hk0.left ⟨?_, ?_, ?_, ?_, ?_, trivial⟩) hk0.right
    · exact frameU64_val hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_var, v 23 (by decide), g23])
    · exact frameU64_val hm' (by decide) rfl (by decide) rfl
    · exact frameU64_val hm' (by decide) rfl (by decide) rfl
    · exact frameU64_val hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 22 (by decide), g22]
        exact BitVec.and_zero)
    · exact frameU64_val hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_var, v 19 (by decide), g19])
  have hB' := bI1_of hsl' hlv hl26
  have hk := regs_run_keep hm' (l := [(25, pm m)]) (by rfl) ⟨g25, trivial⟩
  have s272 : (Sym.init 0 272 8).eval (envF cfg m mh) = w D :=
    slot_init hsl (by simp [I1.slots, i1M, i1B, lvSlots])
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, b, kb, hpre, he, hst.1, hlv, ⟨hL5, hsq⟩, hsl',
      it_keep hP hst.2, regs_run_keep hm' (by rfl) hb, ⟨?_, ?_, ?_, ?_, ?_, ?_, hk⟩⟩
    · rd hm' 5; rfl
    · rd hm' 10; rfl
    · rd hm' 14; simp only [Sym.eval_var, v 19 (by decide), g19]
    · rd hm' 15; exact s272
    · rd hm' 19; simp only [Sym.eval_var, v 19 (by decide), g19]; rw [hz.2.2.2.2.1]
    · rd hm' 23; rfl
  · unfold bMs; rw [hB', hB]; omega

/-! ## The search -/

theorem B10553.leaf_2da0_1 : LeafGoal B10553.plan B10553.plan.cuts[300]! (B10553.plan.leaves addr% B10553 + 0x2da0)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq⟩ := hL
  have hz := i1_sizes hpre hlv hL5 hsq
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g5, g10, g14, g15, g19, g23, g25, -⟩ := hr'
  have v := envF_vars cfg m mh
  have hD : D < 2 ^ 26 := by have := hlv.2.1; omega
  have hRD : lR m D g < D := numAt_lt hlv.1 g
  have s264 : (Sym.init 0 264 8).eval (envF cfg m mh) = w (lR m D g) :=
    slot_init hsl (by simp [I1.slots, i1I, i1M, i1B])
  have s280 : (Sym.init 0 280 8).eval (envF cfg m mh) = w (lS m D g) :=
    slot_init hsl (by simp [I1.slots, i1I, i1M, i1B])
  have e1 : (if (w 0 + w (lR m D g)).ult (w D) then (1 : Word) else 0) = 1 := by
    rw [w_add, Nat.zero_add, w_ult (by omega) (by omega), decide_eq_true hRD]; rfl
  refine ⟨by simp, by dsimp only; unfold bMs; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hk0 := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .fc) := by
    simp only [I1.slots, i1S] at hk0 ⊢
    refine SlotsAre.append (SlotsAre.append hk0.left ⟨?_, ?_, ?_, ?_, trivial⟩) hk0.right
    · exact frameU64_val hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_var, v 23 (by decide), g23])
    · exact frameU64_val hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 10 (by decide), g10, v 15 (by decide), g15,
          s264, e1]; rfl)
    · exact frameU64_val hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 10 (by decide), g10, s264, w_add,
          Nat.zero_add])
    · exact frameU64_val hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_var, v 5 (by decide), g5])
  have hB' := bI1_of hsl' hlv hl26
  have hk := regs_run_keep hm' (l := [(19, w (iF m D g s))]) (by rfl) ⟨g19, trivial⟩
  have g20' : m'.reg (Fin.ofNat 32 20) = w (lS m D g) := by
    rd hm' 20
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), g10,
      v 15 (by decide), g15, v 23 (by decide), g23, s264, s280, e1]
    rw [show (1 : Word) ^^^ BitVec.ofNat 64 1 = w 0 from rfl, w_add, w_add]; simp
  have g23' : m'.reg (Fin.ofNat 32 23) = w (1 - 1) := by
    rw [regs_run_keep hm' (l := [(23, w 0)]) (by rfl) ⟨g23, trivial⟩ |>.1]
  have g24' : m'.reg (Fin.ofNat 32 24) = w 1 := by rd hm' 24; rfl
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i1F_iff.mpr ⟨g, D, s, 1, b, kb, hpre, he, hst.1, hlv, ⟨hL5, hsq, Nat.le_refl 1, by omega⟩, hsl',
      it_keep hP hst.2, regs_run_keep hm' (by rfl) hb, ⟨hk.1, g20', g23', g24', trivial⟩⟩
  · have h19 : rN1 m' 19 = iF m D g s := by
      unfold rN1; rw [hk.1]; simp [w]; omega
    have h24 : rN1 m' 24 = 1 := by unfold rN1; rw [g24']; rfl
    unfold bSr bMs; rw [hB', hB, h19, h24]
    have : 2 ^ 16 * (iF m D g s - 1) < 2 ^ 43 := by omega
    simp only; omega

private theorem wdivN {x u : Nat} (hx : x < 2 ^ 64) (hu : u < 2 ^ 64) : w x / w u = w (x / u) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_udiv, w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hu]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]

private theorem w_ne0 {x : Nat} (hx : x < 2 ^ 64) (h0 : 0 < x) : w x ≠ 0 := by
  intro h; have := congrArg BitVec.toNat h; simp [w, Nat.mod_eq_of_lt hx] at this; omega

private theorem rN1_w {mh : Machine} {r x : Nat} (h : mh.reg (Fin.ofNat 32 r) = w x) (hx : x < 2 ^ 64) :
    rN1 mh r = x := by
  unfold rN1; rw [h]; simp [w, Nat.mod_eq_of_lt hx]

private theorem vc_same {m mh m' : Machine} {g D off x : Nat} (hall : ∀ a, m'.mem a = mh.mem a)
    (h : I1It m mh g D id fun G1 => VCopy m mh off x G1) : I1It m m' g D id fun G1 => VCopy m m' off x G1 := by
  obtain ⟨G1, h1, h2, h3⟩ := h
  exact ⟨G1, h1, h2.keep fun _ _ _ _ => hall _, h3.keep fun _ _ _ _ => hall _⟩

private theorem log2_lt26 {x : Nat} (h : x < 2 ^ 26) : Nat.log2 x < 26 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [Nat.log2_zero]
  · exact (Nat.log2_lt (by omega)).2 h

theorem B10553.leaf_2e20_1 : LeafGoal B10553.plan B10553.plan.cuts[302]! (B10553.plan.leaves addr% B10553 + 0x2e20)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hz := i1_sizes hpre hlv hL5 hsq
  have hk := skp_bounds haF hz.2.2.2.2.2.2.1
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g19, g20, g23, g24, -⟩ := hr'
  have v := envF_vars cfg m mh
  have e1 : w (a - 1) + BitVec.ofNat 64 1 = w a := by
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]; congr 1; omega
  have s1 : w (lS m D g) - w a = w (lS m D g - a) := w_sub_le (by omega) (by omega)
  have s2 : w (iF m D g s) - w a = w (iF m D g s - a) := w_sub_le (by omega) (by omega)
  have nz : w (iF m D g s - a) ≠ 0 := w_ne0 (by omega) (by omega)
  have dv : w (lS m D g - a) / w (iF m D g s - a) = w (skp m D g s a) := wdivN (by omega) (by omega)
  have e0 : (if (w (skp m D g s a)).ult (BitVec.ofNat 64 1) then (1 : Word) else 0) = 0 := by
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_ult (by omega) (by omega)]
    simp only [decide_eq_true_eq, show ¬ skp m D g s a < 1 by omega, if_false]
  have h19 := rN1_w g19 (by omega)
  have h24 := rN1_w g24 (by omega)
  refine ⟨by simp, by dsimp only; unfold bSr; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := stepF_nil hpre hcom hm' hso rfl (by decide)
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .fl) := SlotsAre.same hall hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr := regs_run_keep hm' (l := [(19, w (iF m D g s)), (20, w (lS m D g)), (23, w (a - 1)),
    (24, w a)]) (by rfl) ⟨g19, g20, g23, g24, trivial⟩
  have g21' : m'.reg (Fin.ofNat 32 21) = w (skp m D g s a) := by
    rd hm' 21
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 20 (by decide), g20,
      v 23 (by decide), g23, v 19 (by decide), g19, v 24 (by decide), g24, e1, s1, s2, nz, if_false,
      dv, e0]
    exact BitVec.add_zero _
  have g22' : m'.reg (Fin.ofNat 32 22) = w (lS m D g - skp m D g s a) := by
    rd hm' 22
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 20 (by decide), g20,
      v 23 (by decide), g23, v 19 (by decide), g19, v 24 (by decide), g24, e1, s1, s2, nz, if_false,
      dv, e0]
    rw [show w (skp m D g s a) + 0 = w (skp m D g s a) from BitVec.add_zero _]
    exact w_sub_le (by omega) (by omega)
  have g26' : m'.reg (Fin.ofNat 32 26) = w a := by
    rd hm' 26
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 23 (by decide), g23, e1]
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i1F_iff.mpr ⟨g, D, s, a, b, kb, hpre, he, hst.1, hlv, ⟨hL5, hsq, ha1, haF⟩, hsl',
      vc_same hall hP, regs_run_keep hm' (by rfl) hb,
      ⟨hkr.1, hkr.2.1, g21', g22', hkr.2.2.1, hkr.2.2.2.1, g26', trivial⟩⟩
  · have h19' := rN1_w hkr.1 (by omega)
    have h24' := rN1_w hkr.2.2.2.1 (by omega)
    have h21' := rN1_w g21' (by omega)
    have hlg := log2_lt26 (x := skp m D g s a) (by omega)
    unfold bSr; dsimp only; rw [hB', hB, h19', h24', h19, h24, h21']
    omega

/-- `((res & 1) - 1) & x` with `res = 1` (the comparison true). -/
private theorem w_cmp1 (x : Word) : (((1 : Word) &&& 1#64) + 18446744073709551615#64) &&& x = 0#64 := by
  rw [show ((1 : Word) &&& 1#64) + 18446744073709551615#64 = 0#64 by decide, BitVec.zero_and]

theorem B10553.leaf_2e64_0 : LeafGoal B10553.plan B10553.plan.cuts[304]! (B10553.plan.leaves addr% B10553 + 0x2e64)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hz := i1_sizes hpre hlv hL5 hsq
  have hk := skp_bounds haF hz.2.2.2.2.2.2.1
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g19, g20, g21, g22, g23, g24, g25, g26, -⟩ := hr'
  have v := envF_vars cfg m mh
  refine ⟨by simp, by dsimp only; unfold bSr; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := stepF_nil hpre hcom hm' hso rfl (by decide)
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .bl) := SlotsAre.same hall hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr := regs_run_keep hm' (l := [(19, w (iF m D g s)), (20, w (lS m D g)),
    (21, w (skp m D g s a)), (23, w (a - 1)), (24, w a)]) (by rfl) ⟨g19, g20, g21, g23, g24, trivial⟩
  have g25' : m'.reg (Fin.ofNat 32 25) = w a := by
    rd hm' 25; simp only [Sym.eval_var, v 26 (by decide), g26]
  obtain ⟨G1, hi, hs, hv, -⟩ := hP
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i1F_iff.mpr ⟨g, D, s, a, skp m D g s a, kb, hpre, he, hst.1, hlv,
      ⟨hL5, hsq, ha1, haF, hk.1, Nat.le_refl _⟩, hsl',
      ⟨G1, hi, hs.keep fun _ _ _ _ => hall _, hv.keep fun _ _ _ _ => hall _⟩, regs_run_keep hm' (by rfl) hb,
      ⟨hkr.1, hkr.2.1, hkr.2.2.1, hkr.2.2.2.1, hkr.2.2.2.2.1, g25', trivial⟩⟩
  · unfold bSr; dsimp only
    rw [hB', hB, rN1_w hkr.1 (by omega), rN1_w hkr.2.2.2.2.1 (by omega), rN1_w hkr.2.2.1 (by omega),
      rN1_w g19 (by omega), rN1_w g24 (by omega), rN1_w g21 (by omega)]
    omega

theorem B10553.leaf_2ee4_0 : LeafGoal B10553.plan B10553.plan.cuts[308]! (B10553.plan.leaves addr% B10553 + 0x2ee4)[0]! := by
  leaf_intro
  intro m mh hA hc
  have h10 := br_res hA
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, hb1, hbk⟩ := hL
  have hz := i1_sizes hpre hlv hL5 hsq
  have hk := skp_bounds haF hz.2.2.2.2.2.2.1
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g19, g20, g21, g22, g23, g24, g25, -⟩ := hr'
  have v := envF_vars cfg m mh
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, v 22 (by decide), g22] at hc0
  rw [show BitVec.ofNat 64 0 = w 0 from rfl, w_bne (by omega) (by decide)] at hc0
  have hb2 : 1 ≤ b / 2 := by simp at hc0; omega
  refine ⟨by simp, by dsimp only; unfold bSr; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := stepF_nil hpre hcom hm' hso rfl (by decide)
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .bl) := SlotsAre.same hall hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr := regs_run_keep hm' (l := [(19, w (iF m D g s)), (20, w (lS m D g)),
    (23, w (a - 1)), (24, w a)]) (by rfl) ⟨g19, g20, g23, g24, trivial⟩
  have g21' : m'.reg (Fin.ofNat 32 21) = w (b / 2) := by
    rd hm' 21; simp only [Sym.eval_var, v 22 (by decide), g22]
  have g25' : m'.reg (Fin.ofNat 32 25) = w a := by
    rd hm' 25
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 25 (by decide), g25]
    rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10, w_cmp1, BitVec.zero_add]
  obtain ⟨G1, hi, hs, hv, -⟩ := hP
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i1F_iff.mpr ⟨g, D, s, a, b / 2, kb, hpre, he, hst.1, hlv,
      ⟨hL5, hsq, ha1, haF, hb2, by omega⟩, hsl',
      ⟨G1, hi, hs.keep fun _ _ _ _ => hall _, hv.keep fun _ _ _ _ => hall _⟩, regs_run_keep hm' (by rfl) hb,
      ⟨hkr.1, hkr.2.1, g21', hkr.2.2.1, hkr.2.2.2.1, g25', trivial⟩⟩
  · have hlh := log2_half (x := b) (by omega)
    unfold bSr; dsimp only
    rw [hB', hB, rN1_w hkr.1 (by omega), rN1_w hkr.2.2.2.1 (by omega), rN1_w g21' (by omega),
      rN1_w g19 (by omega), rN1_w g24 (by omega), rN1_w g21 (by omega)]
    omega

theorem B10553.leaf_2ee4_2 : LeafGoal B10553.plan B10553.plan.cuts[308]! (B10553.plan.leaves addr% B10553 + 0x2ee4)[2]! := by
  leaf_intro
  intro m mh hA hc
  have h10 := br_res hA
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, hb1, hbk⟩ := hL
  have hz := i1_sizes hpre hlv hL5 hsq
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g19, g20, g21, g22, g23, g24, g25, -⟩ := hr'
  have v := envF_vars cfg m mh
  have e1 : w a + BitVec.ofNat 64 1 = w (a + 1) := by rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]
  have hc2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 24 (by decide), g24,
    v 19 (by decide), g19, e1] at hc2
  rw [w_bne (by omega) (by omega)] at hc2
  have haF' : a + 1 < iF m D g s := by simp at hc2; omega
  refine ⟨by simp, by dsimp only; unfold bSr; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := stepF_nil hpre hcom hm' hso rfl (by decide)
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .fc) := SlotsAre.same hall hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr := regs_run_keep hm' (l := [(19, w (iF m D g s)), (20, w (lS m D g))]) (by rfl)
    ⟨g19, g20, trivial⟩
  have g23' : m'.reg (Fin.ofNat 32 23) = w (a + 1 - 1) := by
    rd hm' 23
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 25 (by decide), g25]
    rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10, w_cmp1, BitVec.zero_add, Nat.add_sub_cancel]
  have g24' : m'.reg (Fin.ofNat 32 24) = w (a + 1) := by
    rd hm' 24; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 24 (by decide), g24, e1]
  obtain ⟨G1, hi, hs, -, -⟩ := hP
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i1F_iff.mpr ⟨g, D, s, a + 1, b, kb, hpre, he, hst.1, hlv, ⟨hL5, hsq, by omega, haF'⟩, hsl',
      ⟨G1, hi, hs.keep fun _ _ _ _ => hall _, trivial⟩, regs_run_keep hm' (by rfl) hb,
      ⟨hkr.1, hkr.2.1, g23', g24', trivial⟩⟩
  · unfold bSr; dsimp only
    rw [hB', hB, rN1_w hkr.1 (by omega), rN1_w g24' (by omega), rN1_w g19 (by omega), rN1_w g24 (by omega)]
    omega

theorem B10553.leaf_2ee4_3 : LeafGoal B10553.plan B10553.plan.cuts[308]! (B10553.plan.leaves addr% B10553 + 0x2ee4)[3]! := by
  leaf_intro
  intro m mh hA hc
  have h10 := br_res hA
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, hb1, hbk⟩ := hL
  have hz := i1_sizes hpre hlv hL5 hsq
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g19, g20, g21, g22, g23, g24, g25, -⟩ := hr'
  have v := envF_vars cfg m mh
  have e1 : w a + BitVec.ofNat 64 1 = w (a + 1) := by rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]
  have hc2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 24 (by decide), g24,
    v 19 (by decide), g19, e1] at hc2
  rw [w_beq (by omega) (by omega)] at hc2
  have haF' : a + 1 = iF m D g s := by simpa using hc2
  refine ⟨by simp, by dsimp only; unfold bSr; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := stepF_nil hpre hcom hm' hso rfl (by decide)
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .fd) := SlotsAre.same hall hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr := regs_run_keep hm' (l := [(19, w (iF m D g s)), (20, w (lS m D g))]) (by rfl)
    ⟨g19, g20, trivial⟩
  have g23' : m'.reg (Fin.ofNat 32 23) = w (iF m D g s - 1) := by
    rd hm' 23
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 25 (by decide), g25]
    rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10, w_cmp1, BitVec.zero_add, ← haF',
      Nat.add_sub_cancel]
  have g24' : m'.reg (Fin.ofNat 32 24) = w (iF m D g s) := by
    rd hm' 24; simp only [Sym.eval_var, v 19 (by decide), g19]
  obtain ⟨G1, hi, hs, -, -⟩ := hP
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i1F_iff.mpr ⟨g, D, s, a, b, kb, hpre, he, hst.1, hlv, ⟨hL5, hsq⟩, hsl',
      ⟨G1, hi, hs.keep fun _ _ _ _ => hall _, trivial⟩, regs_run_keep hm' (by rfl) hb,
      ⟨hkr.1, hkr.2.1, g23', g24', trivial⟩⟩
  · unfold bSr; dsimp only
    rw [hB', hB, rN1_w hkr.1 (by omega), rN1_w g24' (by omega), rN1_w g19 (by omega), rN1_w g24 (by omega)]
    omega

theorem B10553.leaf_2f1c_0 : LeafGoal B10553.plan B10553.plan.cuts[309]! (B10553.plan.leaves addr% B10553 + 0x2f1c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq⟩ := hL
  have hz := i1_sizes hpre hlv hL5 hsq
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g19, g20, g23, g24, -⟩ := hr'
  refine ⟨by simp, by dsimp only; unfold bSr; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := stepF_nil hpre hcom hm' hso rfl (by decide)
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .fe) := SlotsAre.same hall hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr := regs_run_keep hm' (l := [(19, w (iF m D g s)), (20, w (lS m D g)),
    (23, w (iF m D g s - 1)), (24, w (iF m D g s))]) (by rfl) ⟨g19, g20, g23, g24, trivial⟩
  have sl : ∀ {off : Nat} {x : Word}, (off, x) ∈ I1.slots m g D s .fd →
      (Sym.init 0 off 8).eval (envF cfg m mh) = x := fun h => slot_init hsl h
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, b, kb, hpre, he, hst.1, hlv, ⟨hL5, hsq⟩, hsl', it_keep hP hst.2,
      regs_run_keep hm' (by rfl) hb, ⟨?_, ?_, ?_, ?_, hkr.1, hkr.2.1, hkr.2.2.1, hkr.2.2.2.1, ?_, trivial⟩⟩
    · rd hm' 5; exact sl (by simp [I1.slots, i1S])
    · rd hm' 11; exact sl (by simp [I1.slots, i1S])
    · rd hm' 14; exact sl (by simp [I1.slots, i1S, i1I])
    · rd hm' 16; exact sl (by simp [I1.slots, i1S])
    · rd hm' 25; exact sl (by simp [I1.slots, i1S, i1I, i1M, i1B, lvSlots])
  · unfold bSr; dsimp only
    rw [hB', hB, rN1_w hkr.1 (by omega), rN1_w hkr.2.2.2.1 (by omega), rN1_w g19 (by omega),
      rN1_w g24 (by omega)]
    omega

/-! ## The search's end: `pull[0]`, the buffers -/

/-- `pull[0].range.end = decimal_step(2g)`: `2L + !(2·lR < D)`. -/
private theorem lv2_val {m : Machine} {g D : Nat} (hlv : LvOk m g D) (hl : len m < 2 ^ 26) :
    w (lS m D g) + w (lS m D g) + ((if (w (lR m D g) + w (lR m D g) -
      ((w 1 + 18446744073709551615#64) &&& w D)).ult (w D) then (1 : Word) else 0) ^^^ 1#64) =
      w (lv (sS m D) (sR m D) D (2 * g) 1) := by
  have hD : D < 2 ^ 26 := by have := hlv.2.1; omega
  have hRD : lR m D g < D := numAt_lt hlv.1 g
  have hb := lS_bounds hlv
  rw [show w 1 + 18446744073709551615#64 = 0#64 by decide, BitVec.zero_and, BitVec.sub_zero, w_add, w_add,
    w_sltu (by omega) (by omega), w_flip, w_add, lv_one, (decAt_grp (S := sS m D) (g := g) (lv_sR hlv)).1]
  congr 1; simp only [lS, lR, show numAt (sR m D) D g + numAt (sR m D) D g = 2 * numAt (sR m D) D g by omega]
  by_cases h : 2 * numAt (sR m D) D g < D <;> simp only [h, if_true, if_false] <;> omega

theorem B10553.leaf_2f60_2 : LeafGoal B10553.plan B10553.plan.cuts[310]! (B10553.plan.leaves addr% B10553 + 0x2f60)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq⟩ := hL
  have hz := i1_sizes hpre hlv hL5 hsq
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g5, g11, g14, g16, g19, g20, g23, g24, g25, -⟩ := hr'
  have v := envF_vars cfg m mh
  have sl : ∀ {off : Nat} {x : Word}, (off, x) ∈ I1.slots m g D s .fe →
      (Sym.init 0 off 8).eval (envF cfg m mh) = x := fun h => slot_init hsl h
  have s216 : (Sym.init 0 216 8).eval (envF cfg m mh) = w 0 := sl (by simp [I1.slots, i1S])
  have s336 : (Sym.init 0 336 8).eval (envF cfg m mh) = w (iB m D g s) := sl (by simp [I1.slots, i1S, i1I])
  have s280 : (Sym.init 0 280 8).eval (envF cfg m mh) = w (lS m D g) :=
    sl (by simp [I1.slots, i1S, i1I, i1M, i1B])
  have s264 : (Sym.init 0 264 8).eval (envF cfg m mh) = w (lR m D g) :=
    sl (by simp [I1.slots, i1S, i1I, i1M, i1B])
  have s272 : (Sym.init 0 272 8).eval (envF cfg m mh) = w D :=
    sl (by simp [I1.slots, i1S, i1I, i1M, i1B, lvSlots])
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_var, v 24 (by decide), g24, v 14 (by decide), g14] at hc1
  rw [w_beq (by omega) (by omega)] at hc1
  have hF2 : iF m D g s = 2 * iB m D g s := by simpa using hc1
  have hs512 : ¬ s ≤ 512 := by intro h; rw [if_pos h] at hz; omega
  refine ⟨by simp, by dsimp only; unfold bSr; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl0 := hsl
  simp only [I1.slots, i1S, i1I, i1M] at hsl0
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .sd) := by
    simp only [I1.slots, i1D, ipPull]
    refine SlotsAre.append (SlotsAre.append (slotsAre_keep hm' (by decide) (by rfl) hsl0.left.left.left.left)
      ⟨?_, ?_, trivial⟩) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · exact frameU64_val hm' (by decide) rfl (by decide) s216
    · exact frameU64_val hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, BinOp.eval, s216, s336, w_add, Nat.zero_add])
    · exact frameU64_val hm' (by decide) rfl (by decide) (by simp only [Sym.eval_var, v 23 (by decide), g23])
    · exact frameU64_val hm' (by decide) rfl (by decide) s216
    · exact frameU64_val hm' (by decide) rfl (by decide) (by simp only [Sym.eval_var, v 24 (by decide), g24])
    · exact frameU64_val hm' (by decide) rfl (by decide) s216
    · exact frameU64_val hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 20 (by decide), g20,
          v 16 (by decide), g16, v 11 (by decide), g11, s280, s264, s272]
        exact lv2_val hlv hl26)
    · exact frameU64_keep hm' (by decide) (by rfl)
        (hsl0.right.get (List.mem_map.2 ⟨5, List.mem_range.2 (by decide), rfl⟩))
    · exact frameU64_keep hm' (by decide) (by rfl)
        (hsl0.right.get (List.mem_map.2 ⟨6, List.mem_range.2 (by decide), rfl⟩))
    · exact frameU64_keep hm' (by decide) (by rfl)
        (hsl0.right.get (List.mem_map.2 ⟨7, List.mem_range.2 (by decide), rfl⟩))
    · exact frameU64_keep hm' (by decide) (by rfl)
        (hsl0.right.get (List.mem_map.2 ⟨8, List.mem_range.2 (by decide), rfl⟩))
    · exact frameU64_keep hm' (by decide) (by rfl)
        (hsl0.right.get (List.mem_map.2 ⟨9, List.mem_range.2 (by decide), rfl⟩))
  have hB' := bI1_of hsl' hlv hl26
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, b, kb, hpre, he, hst.1, hlv, ⟨hL5, hsq⟩, hsl', it_keep hP hst.2,
      regs_run_keep hm' (by rfl) hb, ⟨?_, ?_, regs_run_keep hm' (l := [(25, pm m)]) (by rfl) ⟨g25, trivial⟩⟩⟩
    · rd hm' 11
      simp only [Sym.eval_bin, BinOp.eval, s216, s336, w_add, Nat.zero_add, b2s, if_neg hs512]
    · rd hm' 23
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 14 (by decide), g14, s216, w_add,
        Nat.add_zero, b2e, if_neg hs512]
      rw [← hF2]
  · unfold bSr bPh; dsimp only
    rw [hB', hB]
    omega

theorem B10553.leaf_2f60_3 : LeafGoal B10553.plan B10553.plan.cuts[310]! (B10553.plan.leaves addr% B10553 + 0x2f60)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq⟩ := hL
  have hz := i1_sizes hpre hlv hL5 hsq
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g5, g11, g14, g16, g19, g20, g23, g24, g25, -⟩ := hr'
  have v := envF_vars cfg m mh
  have sl : ∀ {off : Nat} {x : Word}, (off, x) ∈ I1.slots m g D s .fe →
      (Sym.init 0 off 8).eval (envF cfg m mh) = x := fun h => slot_init hsl h
  have s216 : (Sym.init 0 216 8).eval (envF cfg m mh) = w 0 := sl (by simp [I1.slots, i1S])
  have s328 : (Sym.init 0 328 8).eval (envF cfg m mh) = w s := sl (by simp [I1.slots, i1S, i1I, i1M])
  have s280 : (Sym.init 0 280 8).eval (envF cfg m mh) = w (lS m D g) :=
    sl (by simp [I1.slots, i1S, i1I, i1M, i1B])
  have s264 : (Sym.init 0 264 8).eval (envF cfg m mh) = w (lR m D g) :=
    sl (by simp [I1.slots, i1S, i1I, i1M, i1B])
  have s272 : (Sym.init 0 272 8).eval (envF cfg m mh) = w D :=
    sl (by simp [I1.slots, i1S, i1I, i1M, i1B, lvSlots])
  have hc3 := hc (.ltu (.init 0 328 8) (.lit 513)) (by decide)
  simp only [SBool.eval, Sym.eval_lit, s328] at hc3
  rw [show BitVec.ofNat 64 513 = w 513 from rfl, w_ult (by omega) (by decide)] at hc3
  have hs512 : s ≤ 512 := by simp at hc3; omega
  rw [if_pos hs512] at hz
  refine ⟨by simp, by dsimp only; unfold bSr; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl0 := hsl
  simp only [I1.slots, i1S, i1I, i1M] at hsl0
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .sd) := by
    simp only [I1.slots, i1D, ipPull]
    refine SlotsAre.append (SlotsAre.append (slotsAre_keep hm' (by decide) (by rfl) hsl0.left.left.left.left)
      ⟨?_, ?_, trivial⟩) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · exact frameU64_val hm' (by decide) rfl (by decide) s216
    · exact frameU64_val hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 24 (by decide), g24, s216, w_add,
          Nat.add_zero, hz.2.2.2.2.1])
    · exact frameU64_val hm' (by decide) rfl (by decide) (by simp only [Sym.eval_var, v 23 (by decide), g23])
    · exact frameU64_val hm' (by decide) rfl (by decide) s216
    · exact frameU64_val hm' (by decide) rfl (by decide) (by simp only [Sym.eval_var, v 24 (by decide), g24])
    · exact frameU64_val hm' (by decide) rfl (by decide) s216
    · exact frameU64_val hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 20 (by decide), g20,
          v 16 (by decide), g16, v 11 (by decide), g11, s280, s264, s272]
        exact lv2_val hlv hl26)
    · exact frameU64_keep hm' (by decide) (by rfl)
        (hsl0.right.get (List.mem_map.2 ⟨5, List.mem_range.2 (by decide), rfl⟩))
    · exact frameU64_keep hm' (by decide) (by rfl)
        (hsl0.right.get (List.mem_map.2 ⟨6, List.mem_range.2 (by decide), rfl⟩))
    · exact frameU64_keep hm' (by decide) (by rfl)
        (hsl0.right.get (List.mem_map.2 ⟨7, List.mem_range.2 (by decide), rfl⟩))
    · exact frameU64_keep hm' (by decide) (by rfl)
        (hsl0.right.get (List.mem_map.2 ⟨8, List.mem_range.2 (by decide), rfl⟩))
    · exact frameU64_keep hm' (by decide) (by rfl)
        (hsl0.right.get (List.mem_map.2 ⟨9, List.mem_range.2 (by decide), rfl⟩))
  have hB' := bI1_of hsl' hlv hl26
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, b, kb, hpre, he, hst.1, hlv, ⟨hL5, hsq⟩, hsl', it_keep hP hst.2,
      regs_run_keep hm' (by rfl) hb, ⟨?_, ?_, regs_run_keep hm' (l := [(25, pm m)]) (by rfl) ⟨g25, trivial⟩⟩⟩
    · rd hm' 11; simp only [b2s, if_pos hs512]; rfl
    · rd hm' 23; simp only [b2e, if_pos hs512]; rfl
  · unfold bSr bPh; dsimp only
    rw [hB', hB]
    omega

/-! ## Calls -/

/-- Registers across a callee that keeps every register (`memcpy`). -/
private theorem regsW_cpy {mh m'' : Machine} {l : List (Nat × Word)} (hk : ∀ r, m''.reg r = mh.reg r)
    (h : RegsAre mh l) : RegsAre m'' l := by
  induction l with
  | nil => trivial
  | cons p l ih => exact ⟨(hk _).trans h.1, ih h.2⟩

/-- `memcpy`'s `Pre` for item `e` into the frame element at `off`. -/
private theorem i1a_cpy_pre {m mh : Machine} {off : Nat} (hoff : off + 104 ≤ 0xd5a8) (h : Pre cfg m)
    (hc : Common cfg m mh) {G : Nat → Nat → Byte} (hI : SliceIs cfg.E (len m) (ptr m) mh G)
    {e : Nat} (he : e < len m) (h10 : mh.reg 10 = frame cfg m + w off) (h11 : mh.reg 11 = ip m e)
    (h12 : mh.reg 12 = w 104) (hra : RetAligned mh) : MemcpyPre mh := by
  have hfit := pre_hfit h
  have hram := pre_ram h
  have hfs := cfg.fs_le
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  simp only [cfgE] at hfit hram
  have h12' : (mh.reg 12).toNat = 104 := by rw [h12]; rfl
  refine cpy_pre hra hc.2.2.2.2.2.2 fun _ => ?_
  rw [h12']
  have hs := Nat.mul_le_mul_left 104 (show e + 1 ≤ len m by omega)
  have t10 : (mh.reg 10).toNat = (frame cfg m).toNat + off := by
    rw [h10]; exact frame_addr h (by simp only [cfg_fs]; omega)
  have t11 : (mh.reg 11).toNat = (ptr m).toNat + 104 * e := by rw [h11]; exact toNat_add_ofNat (by omega)
  refine ⟨⟨by omega, by omega⟩, fun i hi => ?_, ⟨by simp only [cfg_fs, cfg_stack] at *; unfold Layout.ramLo Layout.ramHi at *; omega,
    by simp only [cfg_fs, cfg_stack] at *; unfold Layout.ramLo Layout.ramHi at *; omega⟩, fun i hi => ?_⟩
  · rw [h11, add_w_add]; exact slice_some hI (by rw [cfgE]; omega)
  · rw [h10, add_w_add, frame_eq_low h (by simp only [cfg_fs]; omega)]
    exact hc.2.2.2.2.1 _ (by simp only [cfg_fs, cfg_stack] at *; omega)

theorem B10553.leaf_2e08_0 : LeafGoal B10553.plan B10553.plan.cuts[301]! (B10553.plan.leaves addr% B10553 + 0x2e08)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hz := i1_sizes hpre hlv hL5 hsq
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g19, g20, g23, g24, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have v := envF_vars cfg m mh
  obtain ⟨G1, hi, hs, -⟩ := hP
  refine ⟨by simp, by dsimp only; unfold bSr; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hs' : ItIs m m' G1 := hs.keep hst.2
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2e20 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = frame cfg m + w 53752 := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl]
    rd hm' 10; simp [Sym.eval, envF, entryEnv, Env.base]
  have g11 : m'.reg 11 = ip m (a - 1) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl]
    rd hm' 11
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 23 (by decide),
      v 27 (by decide), v 9 (by decide), g23, r27, r9, ip]
    rw [w_mul, BitVec.add_assoc, w_add]; congr 2; omega
  have g12 : m'.reg 12 = w 104 := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl]; rd hm' 12; rfl
  have hkb := regs_run_keep hm' (by rfl) hb
  have hkr := regs_run_keep hm' (l := [(19, w (iF m D g s)), (20, w (lS m D g)), (23, w (a - 1)), (24, w a)])
    (by rfl) ⟨g19, g20, g23, g24, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i1a_cpy_pre (e := a - 1) (by decide) hpre hst.1 hs' (by omega) g10 g11 g12
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hV'', -, hsk, hrk⟩ := cpy_fr (off := 53752) (e := a - 1) (by decide) hpre hst.1 hpost hs'
                (by omega) g10 g11 g12
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x2e20 := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' : SlotsAre m'' (frame cfg m) (I1.slots m g D s .fm) := hsk (by simp [I1.slots, i1S, i1I, i1M, i1B, lvSlots, pull0]; intro x hx; omega) hsl'
  all_goals have hR'' : RegsAre m'' (I1.regs m g D s a b kb .fm) := regsW_cpy hrk hkr
  · exact hpc''
  · exact i1F_iff.mpr ⟨g, D, s, a, b, kb, hpre, hpc'', hcom'', hlv, ⟨hL5, hsq, ha1, haF⟩, hS'',
      ⟨G1, hi, hI'', hV''⟩, regsW_cpy hrk hkb, hR''⟩
  · obtain ⟨q19, -, -, q24, -⟩ := hR''
    simp only [bSr, Callee.memcpy]
    rw [bI1_of hS'' hlv hl26, hB, rN1_w q19 (by omega), rN1_w q24 (by omega),
      rN1_w g19 (by omega), rN1_w g24 (by omega)]
    omega

theorem B10553.leaf_2e40_0 : LeafGoal B10553.plan B10553.plan.cuts[303]! (B10553.plan.leaves addr% B10553 + 0x2e40)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hz := i1_sizes hpre hlv hL5 hsq
  have hk := skp_bounds haF hz.2.2.2.2.2.2.1
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g19, g20, g21, g22, g23, g24, g26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have v := envF_vars cfg m mh
  obtain ⟨G1, hi, hs, hv⟩ := hP
  refine ⟨by simp, by dsimp only; unfold bSr; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := stepF_nil hpre hcom hm' hso rfl (by decide)
  have hs' : ItIs m m' G1 := hs.keep hst.2
  have hv' : FrIs m m' 53752 G1 (a - 1) := hv.keep fun _ _ _ _ => hall _
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .fr) := SlotsAre.same hall hsl
  have s416 : (Sym.init 0 416 8).eval (envF cfg m mh) = pm m :=
    slot_init hsl (by simp [I1.slots, i1S, i1I, i1M, i1B, lvSlots])
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2e64 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = frame cfg m + w 53752 := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl]
    rd hm' 10; simp [Sym.eval, envF, entryEnv, Env.base]
  have g11 : m'.reg 11 = ip m (a + skp m D g s a - 1) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl]
    rd hm' 11
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, s416, v 26 (by decide), v 21 (by decide),
      v 27 (by decide), g26, g21, r27, w_add, pm, ip]
    exact pm_mul _ (by omega)
  have g25 : m'.reg (Fin.ofNat 32 25) = w (a + skp m D g s a) := by
    rd hm' 25
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 26 (by decide), v 21 (by decide), g26, g21, w_add]
  have hkb := regs_run_keep hm' (by rfl) hb
  have hkr := regs_run_keep hm' (l := [(19, w (iF m D g s)), (20, w (lS m D g)),
    (21, w (skp m D g s a)), (22, w (lS m D g - skp m D g s a)), (23, w (a - 1)), (24, w a), (26, w a)])
    (by rfl) ⟨g19, g20, g21, g22, g23, g24, g26, trivial⟩
  have hR' : RegsAre m' (I1.regs m g D s a b kb .fr) :=
    ⟨hkr.1, hkr.2.1, hkr.2.2.1, hkr.2.2.2.1, hkr.2.2.2.2.1, hkr.2.2.2.2.2.1, g25, hkr.2.2.2.2.2.2.1, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callFV_pre (off := 53752) (by decide) hpre hst.1 hs' (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := callFV_post (off := 53752) (by decide) hpre hst.1 hs' (by omega) hv' g10 g11 hpost
  · rw [hq'.2.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · exact i1F_iff.mpr ⟨g, D, s, a, b, kb, hpre,
      by rw [hq'.2.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hq'.1, hlv, ⟨hL5, hsq, ha1, haF⟩, slotsW_call hpre hst.1 hpost hsl' rfl,
      ⟨G1, hi, hq'.2.1, hq'.2.2.1, hq'.2.2.2.1⟩, regsW_call hq'.2.2.2.2.2 rfl hkb,
      regsW_call hq'.2.2.2.2.2 rfl hR'⟩
  · have hB'' := bI1_of (q := .fr) (slotsW_call hpre hst.1 hpost hsl' rfl) hlv hl26
    have hR'' : RegsAre m'' (I1.regs m g D s a b kb .fr) := regsW_call hq'.2.2.2.2.2 rfl hR'
    obtain ⟨q19, -, q21, -, -, q24, -⟩ := hR''
    unfold bSr; simp only [ltC, BaLessThan.bound]
    rw [hB'', hB, rN1_w q19 (by omega), rN1_w q24 (by omega), rN1_w q21 (by omega),
      rN1_w g19 (by omega), rN1_w g24 (by omega), rN1_w g21 (by omega)]
    omega

theorem B10553.leaf_2ec4_0 : LeafGoal B10553.plan B10553.plan.cuts[307]! (B10553.plan.leaves addr% B10553 + 0x2ec4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, hb1, hbk⟩ := hL
  have hz := i1_sizes hpre hlv hL5 hsq
  have hk := skp_bounds haF hz.2.2.2.2.2.2.1
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g19, g20, g21, g23, g24, g25, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have v := envF_vars cfg m mh
  obtain ⟨G1, hi, hs, hv⟩ := hP
  refine ⟨by simp, by dsimp only; unfold bSr; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := stepF_nil hpre hcom hm' hso rfl (by decide)
  have hs' : ItIs m m' G1 := hs.keep hst.2
  have hv' : FrIs m m' 53752 G1 (a - 1) := hv.keep fun _ _ _ _ => hall _
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .br) := SlotsAre.same hall hsl
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x2ee4 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = frame cfg m + w 53752 := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl]
    rd hm' 10; simp [Sym.eval, envF, entryEnv, Env.base]
  have g22 : m'.reg (Fin.ofNat 32 22) = w (b / 2) := by
    rd hm' 22
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 21 (by decide), g21]
    exact w_shr1 (by omega)
  have g11 : m'.reg 11 = ip m (a + b / 2) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl]
    rd hm' 11
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 25 (by decide), v 21 (by decide),
      v 27 (by decide), g25, g21, r27, w_shr1 (show b < 2 ^ 64 by omega), ip]
    rw [v 9 (by decide), r9, w_mul, w_mul, BitVec.add_assoc, BitVec.add_assoc, w_add, w_add]; congr 2; omega
  have hkb := regs_run_keep hm' (by rfl) hb
  have hkr := regs_run_keep hm' (l := [(19, w (iF m D g s)), (20, w (lS m D g)),
    (21, w b), (23, w (a - 1)), (24, w a), (25, w a)])
    (by rfl) ⟨g19, g20, g21, g23, g24, g25, trivial⟩
  have hR' : RegsAre m' (I1.regs m g D s a b kb .br) :=
    ⟨hkr.1, hkr.2.1, hkr.2.2.1, g22, hkr.2.2.2.1, hkr.2.2.2.2.1, hkr.2.2.2.2.2.1, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callFV_pre (off := 53752) (by decide) hpre hst.1 hs' (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := callFV_post (off := 53752) (by decide) hpre hst.1 hs' (by omega) hv' g10 g11 hpost
  · rw [hq'.2.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · exact i1F_iff.mpr ⟨g, D, s, a, b, kb, hpre,
      by rw [hq'.2.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hq'.1, hlv, ⟨hL5, hsq, ha1, haF, hb1, hbk⟩, slotsW_call hpre hst.1 hpost hsl' rfl,
      ⟨G1, hi, hq'.2.1, hq'.2.2.1, hq'.2.2.2.1⟩, regsW_call hq'.2.2.2.2.2 rfl hkb,
      regsW_call hq'.2.2.2.2.2 rfl hR'⟩
  · have hB'' := bI1_of (q := .br) (slotsW_call hpre hst.1 hpost hsl' rfl) hlv hl26
    have hR'' : RegsAre m'' (I1.regs m g D s a b kb .br) := regsW_call hq'.2.2.2.2.2 rfl hR'
    obtain ⟨q19, -, q21, -, -, q24, -⟩ := hR''
    unfold bSr; simp only [ltC, BaLessThan.bound]
    rw [hB'', hB, rN1_w q19 (by omega), rN1_w q24 (by omega), rN1_w q21 (by omega),
      rN1_w g19 (by omega), rN1_w g24 (by omega), rN1_w g21 (by omega)]
    omega

end ZesuExec.Fn.SortBlock.C10553
