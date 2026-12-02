import ZesuExec.Fn.SortBlock.C9057.LvHead

/-!
# `sort.block.block__anon_9057`: the in-place level's head leaf and square root leaves (S28, P1)

The level head's leaf 0 (`decimal_step ≥ 512` → `B9057+0x24e4`, plan 188) and the square root's
loops (`B9057+0x24e4`, `B9057+0x24f8`; plan 288, 289), as `C10553/Ip1LeavesA.lean` with this copy's
registers.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR w_ult w_add)

set_option maxRecDepth 8000

/-! ## Helpers -/

section
variable {m mh m' : Machine} {ss : SState}

/-- Registers a run does not touch. -/
theorem ip_regs_keep (hm : Match (envF cfg m mh) ss m') :
    ∀ {l : List (Nat × Word)}, (l.all fun p => decide (p.1 < 32) && decide (ss.reg p.1 = .var p.1)) = true →
      RegsAre mh l → RegsAre m' l
  | [], _, _ => trivial
  | (r, v) :: l, hk, ⟨h1, h2⟩ => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hk
    refine ⟨?_, ip_regs_keep hm hk.2 h2⟩
    rw [ZesuExec.Fn.Rotate.reg_at hm r hk.1.1, hk.1.2, Sym.eval_var, envF_vars cfg m mh r hk.1.1]; exact h1

end

section
variable {m : Machine} {g D s : Nat}

/-- `bI1` read off slot 112. -/
theorem bI1_of {mh : Machine} {q : I1} (hs : SlotsAre mh (frame cfg m) (q.slots m g D s))
    (hlv : LvOk m g D) (hl : len m < 2 ^ 28) :
    bI1 m mh = 2 ^ 56 * (31 - Nat.log2 (lS m D g)) + 2 ^ 20 + 2 ^ 53 + 2 ^ 27 * len m + 2 ^ 21 := by
  unfold bI1 bI0
  rw [lvSlS hs (by cases q <;> simp [I1.slots, i1B, Lv.slots]) hlv hl]

end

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

private theorem lt_sq {b L : Nat} (h : b * b ≤ L) (hL : L < 2 ^ 28) : b < 2 ^ 14 := by
  rcases Nat.lt_or_ge b (2 ^ 14) with h' | h'
  · exact h'
  · have := Nat.mul_le_mul h' h'; omega

/-! ## The level head → the square root -/

theorem B9057.leaf_1a18_0 : LeafGoal B9057.plan B9057.plan.cuts[188]! (B9057.plan.leaves addr% B9057 + 0x1a18)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, hpre, -, hcom, hlv, hsl, hit, hr⟩ := lvF_iff.mp hA
  simp only [Lv.done, Bool.false_eq_true, if_false] at hit
  have hl28 := lvLen hpre
  obtain ⟨-, -, g22, g24, -⟩ := lvH_regs hr
  have hb := C10553.lS_bounds hlv
  have v24 : (Sym.var 24).eval (envF cfg m mh) = w (lS m D g) := by
    rw [Sym.eval_var, envF_vars cfg m mh _ (by decide)]; exact g24
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_lit, v24] at hc0
  have h512 : 512 ≤ lS m D g := by
    simp only [BitVec.ult, w, BitVec.toNat_ofNat] at hc0; simp at hc0; omega
  refine ⟨by simp, by dsimp only; unfold bLv; rw [lvH_b24 hlv hl28 g24]; have := lvLog2 hlv hl28; omega,
    fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have f112 := lvU64Val hm' (by decide) (off := 112) rfl (by decide) v24
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D 0 .sq0) := by
    simp only [I1.slots, i1B]
    exact SlotsAre.append (lvSlotsKeep hm' (by decide) (by rfl) hsl) ⟨f112, trivial⟩
  have hB' := bI1_of hsl' hlv hl28
  have g11 : m'.reg (Fin.ofNat 32 11) = w (4 ^ 31) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; show (Sym.init 0 0 8).eval _ = _
    exact lvSlot hsl (by simp [Lv.slots, lvBase])
  have hk := ip_regs_keep hm' (l := [(22, w D), (24, w (lS m D g))]) (by rfl) ⟨g22, g24, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i1F_iff.mpr ⟨g, D, 0, 31, 0, hpre, he, hst.1, hlv,
      ⟨h512, by rw [show (4 : Nat) ^ (31 + 1) = 2 ^ 64 from rfl]; omega, by decide⟩, hsl',
      lvItems_keep hst.2 hit, ⟨g11, hk⟩⟩
  · have h11 : rN1 m' 11 = 2 ^ 62 := by unfold rN1; rw [g11]; rfl
    have := lvLog2 hlv hl28
    unfold bSq0 bLv
    rw [hB', h11, Nat.log2_two_pow, lvH_b24 hlv hl28 g24]
    have : 2 ^ 27 * len m < 2 ^ 55 := by omega
    omega

/-! ## `math.sqrt` -/

theorem B9057.leaf_24e4_0 : LeafGoal B9057.plan B9057.plan.cuts[288]! (B9057.plan.leaves addr% B9057 + 0x24e4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hLa, ha32⟩ := hL
  have hl28 := lvLen hpre
  have hbd := C10553.lS_bounds hlv
  have hB := bI1_of hsl hlv hl28
  have h4 := four_lt ha32
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g11, g22, g24, -⟩ := hr'
  have v := envF_vars cfg m mh
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, v 24 (by decide), v 11 (by decide), g24, g11] at hc0
  have hlt : lS m D g < 4 ^ a := by rw [w_ult (by omega) h4] at hc0; simpa using hc0
  obtain ⟨ha0, hLa'⟩ := sqp_step hlt (by omega)
  have h11 : rN1 mh 11 = 4 ^ a := by unfold rN1; rw [g11]; simp [w, Nat.mod_eq_of_lt h4]
  refine ⟨by simp, by dsimp only; unfold bSq0; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .sq0) := lvSlotsKeep hm' (by decide) (by rfl) hsl
  have hB' := bI1_of hsl' hlv hl28
  have e4 : 4 ^ a / 4 = 4 ^ (a - 1) := by
    rw [show a = a - 1 + 1 by omega, four_div, Nat.add_sub_cancel]
  have g11' : m'.reg (Fin.ofNat 32 11) = w (4 ^ (a - 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; show (Sym.bin .srl (.var 11) (.lit 2)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 11 (by decide), g11]
    rw [w_shr2 h4, e4]
  have hk := ip_regs_keep hm' (l := [(22, w D), (24, w (lS m D g))]) (by rfl) ⟨g22, g24, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i1F_iff.mpr ⟨g, D, s, a - 1, b, hpre, he, hst.1, hlv, ⟨hL5, hLa', by omega⟩, hsl',
      lvItems_keep hst.2 hP, ⟨g11', hk⟩⟩
  · have h11' : rN1 m' 11 = 4 ^ (a - 1) := by
      unfold rN1; rw [g11']; simp [w, Nat.mod_eq_of_lt (four_lt (k := a - 1) (by omega))]
    unfold bSq0
    rw [hB', hB, h11', h11, log2_four, log2_four]
    omega

theorem B9057.leaf_24e4_1 : LeafGoal B9057.plan B9057.plan.cuts[288]! (B9057.plan.leaves addr% B9057 + 0x24e4)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hLa, ha32⟩ := hL
  have hl28 := lvLen hpre
  have hbd := C10553.lS_bounds hlv
  have hB := bI1_of hsl hlv hl28
  have h4 := four_lt ha32
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g11, g22, g24, -⟩ := hr'
  have v := envF_vars cfg m mh
  have h11 : rN1 mh 11 = 4 ^ a := by unfold rN1; rw [g11]; simp [w, Nat.mod_eq_of_lt h4]
  refine ⟨by simp, by dsimp only; unfold bSq0; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .sq1) := lvSlotsKeep hm' (by decide) (by rfl) hsl
  have hB' := bI1_of hsl' hlv hl28
  have g10' : m'.reg (Fin.ofNat 32 10) = w (4 ^ a) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 10]; show (Sym.var 11).eval _ = _
    simp only [Sym.eval_var, v 11 (by decide), g11]
  have g11' : m'.reg (Fin.ofNat 32 11) = w (lS m D g - 0 * 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; show (Sym.var 24).eval _ = _
    simp only [Sym.eval_var, v 24 (by decide), g24]; rfl
  have g18' : m'.reg (Fin.ofNat 32 18) = w (0 * 2 ^ (a + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 18]; show (Sym.lit 0).eval _ = _
    simp [Sym.eval_lit, w]
  have hk := ip_regs_keep hm' (l := [(22, w D), (24, w (lS m D g))]) (by rfl) ⟨g22, g24, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, 0, hpre, he, hst.1, hlv, ⟨hL5, by simp, ?_, ha32⟩, hsl',
      lvItems_keep hst.2 hP, ⟨g10', g11', g18', hk⟩⟩
    rw [Nat.zero_add, ← Nat.pow_two, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]; exact hLa
  · have h10' : rN1 m' 10 = 4 ^ a := by unfold rN1; rw [g10']; simp [w, Nat.mod_eq_of_lt h4]
    unfold bSq0 bSq1
    rw [hB', hB, h10', h11, log2_four]
    omega

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

theorem B9057.leaf_24f8_0 : LeafGoal B9057.plan B9057.plan.cuts[289]! (B9057.plan.leaves addr% B9057 + 0x24f8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hbb, hLt, ha32⟩ := hL
  have hl28 := lvLen hpre
  have hbd := C10553.lS_bounds hlv
  have hB := bI1_of hsl hlv hl28
  have h4 := four_lt ha32
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g10, g11, g18, g22, g24, -⟩ := hr'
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
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .sq1) := lvSlotsKeep hm' (by decide) (by rfl) hsl
  have hB' := bI1_of hsl' hlv hl28
  have hb14 := lt_sq hbb (by omega)
  have hp : 2 ^ (k + 1 + 1) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
  have hres : b * 2 ^ (k + 1 + 1) < 2 ^ 46 := by
    have := Nat.mul_lt_mul_of_lt_of_le hb14 hp (Nat.two_pow_pos 32); omega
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
      v 11 (by decide), g11, v 18 (by decide), g18, e10]
    rw [w_mask (by omega) (by omega)]
    have e : lS m D g - R * R = lS m D g - b * b -
        (if b * 2 ^ (k + 1 + 1) + 4 ^ (k + 1) ≤ lS m D g - b * b then
          b * 2 ^ (k + 1 + 1) + 4 ^ (k + 1) else 0) := by omega
    rw [e]; split
    · exact w_sub_le (by assumption) (by omega)
    · simp
  have g18' : m'.reg (Fin.ofNat 32 18) = w (R * 2 ^ (k + 1)) := by
    rd hm' 18
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), g10,
      v 11 (by decide), g11, v 18 (by decide), g18, e10]
    rw [w_mask (by omega) (by omega), w_shr1 (by omega), ← hres']
    split
    · rw [w_add, Nat.add_comm]
    · simp
  have hk := ip_regs_keep hm' (l := [(22, w D), (24, w (lS m D g))]) (by rfl) ⟨g22, g24, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i1F_iff.mpr ⟨g, D, s, k, R, hpre, he, hst.1, hlv, ⟨hL5, by omega, hlt', by omega⟩, hsl',
      lvItems_keep hst.2 hP, ⟨g10', g11', g18', hk⟩⟩
  · have h10' : rN1 m' 10 = 4 ^ k := by
      unfold rN1; rw [g10']; simp [w, Nat.mod_eq_of_lt (four_lt (k := k) (by omega))]
    unfold bSq1
    rw [hB', hB, h10', h10, log2_four, log2_four]
    omega

/-! ## `memset` of `pull` (`frame + 12680`, 80 bytes of zero) -/

section
variable {m mh m'' : Machine}

/-- An address in `[frame + 12680, frame + 12760)` is a frame byte there. -/
private theorem set_addr (h : Pre cfg m) {x : Word}
    (hx : (frame cfg m).toNat + 12680 ≤ x.toNat ∧ x.toNat < (frame cfg m).toNat + 12680 + 80) :
    ∃ j, 12680 ≤ j ∧ j < 12760 ∧ x = frame cfg m + w j := by
  refine ⟨x.toNat - (frame cfg m).toNat, by omega, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [frame_addr h (by simp only [cfg_fs]; omega)]; omega

/-- `memset`'s `Pre` on `pull`. -/
private theorem set_pre (h : Pre cfg m) (hc : Common cfg m mh)
    (h10 : mh.reg 10 = frame cfg m + w 12680) (h12 : mh.reg 12 = w 80) (hra : RetAligned mh) :
    Fn.Memset.Pre mh ∧ Ctx := by
  refine ⟨?_, h.ctx⟩
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  simp only [cfg_fs, cfg_stack] at hf hlo
  have t10 : (mh.reg 10).toNat = (frame cfg m).toNat + 12680 := by
    rw [h10]; exact frame_addr h (by simp only [cfg_fs]; omega)
  refine ⟨hra, .inr ?_⟩
  rw [t10, h12, show (w 80).toNat = 80 from rfl]
  simp only [Machine.dstOk, Bool.and_eq_true]
  refine ⟨by simp [Machine.writable, Machine.inRange]; unfold Layout.ramLo Layout.ramHi at *; omega, ?_⟩
  apply readBytes_isSome_of
  intro t ht
  have e : BitVec.ofNat 64 ((frame cfg m).toNat + 12680 + t) = frame cfg m + w (12680 + t) := by
    apply BitVec.eq_of_toNat_eq
    rw [frame_addr h (by simp only [cfg_fs]; omega)]
    simp only [BitVec.toNat_ofNat]; unfold Layout.ramHi at hhi; omega
  rw [e, frame_eq_low h (by simp only [cfg_fs]; omega)]
  exact hc.2.2.2.2.1 _ (by simp only [cfg_fs, cfg_stack]; omega)

/-- The saved registers' slots lie above `pull`. -/
private theorem savedOffs_hi9 (j : Nat) (hj : j ∈ savedOffs cfg) : 12760 ≤ j := by
  simp only [savedOffs, cfg, List.mem_flatMap, List.mem_map, List.mem_range] at hj
  obtain ⟨s, hs, t, ht, rfl⟩ := hj
  simp at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

section
variable (h : Pre cfg m) (h10 : mh.reg 10 = frame cfg m + w 12680) (h11 : mh.reg 11 = 0)
  (h12 : mh.reg 12 = w 80) (hp : Fn.Memset.Post mh m'')
include h h10 h11 h12 hp

/-- The memory after `memset` of `pull`. -/
private theorem set_mem (x : Word) :
    m''.mem x = if (frame cfg m).toNat + 12680 ≤ x.toNat ∧ x.toNat < (frame cfg m).toNat + 12680 + 80
      then some 0 else mh.mem x := by
  have t10 : (mh.reg 10).toNat = (frame cfg m).toNat + 12680 := by
    rw [h10]; exact frame_addr h (by simp only [cfg_fs]; omega)
  rw [hp.1, t10, h12, h11]; rfl

private theorem set_keep {x : Word} (hx : ¬ ∃ j, 12680 ≤ j ∧ j < 12760 ∧ x = frame cfg m + w j) :
    m''.mem x = mh.mem x := by
  rw [set_mem h h10 h11 h12 hp, if_neg fun hr => hx (set_addr h hr)]

private theorem set_zero {j : Nat} (hj : 12680 ≤ j) (hj' : j < 12760) :
    m''.mem (frame cfg m + w j) = some 0 := by
  rw [set_mem h h10 h11 h12 hp, if_pos (by rw [frame_addr h (by simp only [cfg_fs]; omega)]; omega)]

private theorem set_common (hc : Common cfg m mh) : Common cfg m m'' := by
  refine common_frame h hc (fun a hne => .inl ?_) (fun j hj => ?_) (hp.2.2 2 (by decide) (by decide))
    (hp.2.2 8 (by decide) (by decide))
  · by_cases hx : ∃ j, 12680 ≤ j ∧ j < 12760 ∧ a = frame cfg m + w j
    · obtain ⟨j, h1, h2, rfl⟩ := hx
      exact ⟨j, by simp only [cfg_fs]; omega, rfl, fun hs => by have := savedOffs_hi9 j hs; omega⟩
    · exact absurd (set_keep h h10 h11 h12 hp hx) hne
  · by_cases hr : 12680 ≤ j ∧ j < 12760
    · rw [set_zero h h10 h11 h12 hp hr.1 hr.2]; rfl
    · rw [set_keep h h10 h11 h12 hp ?_]
      · rw [frame_eq_low h hj]; exact hc.2.2.2.2.1 _ (by simp only [cfg_fs, cfg_stack] at *; omega)
      · rintro ⟨j', h1, h2, he⟩
        have := congrArg BitVec.toNat he
        rw [frame_addr h hj, frame_addr h (by simp only [cfg_fs]; omega)] at this; omega

private theorem set_slots {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L)
    (hL : (L.all fun p => decide (p.1 + 8 ≤ 12680)) = true) : SlotsAre m'' (frame cfg m) L := by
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
      SlotsAre m'' (frame cfg m) (L.map fun i => (12680 + 8 * i, w 0)) := by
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

theorem B9057.leaf_24f8_1 : LeafGoal B9057.plan B9057.plan.cuts[289]! (B9057.plan.leaves addr% B9057 + 0x24f8)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hbb, hLt, ha32⟩ := hL
  have hl28 := lvLen hpre
  have hbd := C10553.lS_bounds hlv
  have hB := bI1_of hsl hlv hl28
  have h4 := four_lt ha32
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g10, g11, g18, g22, g24, -⟩ := hr'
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
  have hb14 := lt_sq hbb (by omega)
  have hsq := sq_done (L := lS m D g) (res := b * 2 ^ (0 + 1)) (op := lS m D g - b * b)
    ⟨b, rfl, Nat.sub_add_cancel hbb, hLt⟩
  have es : b * 2 ^ (0 + 1) / 2 + (if b * 2 ^ (0 + 1) + 1 ≤ lS m D g - b * b then 1 else 0) =
      b + (if 2 * b + 1 ≤ lS m D g - b * b then 1 else 0) := by
    rw [show b * 2 ^ (0 + 1) = 2 * b by omega]; omega
  rw [es] at hsq
  generalize hS : b + (if 2 * b + 1 ≤ lS m D g - b * b then 1 else 0) = S at hsq
  have h21 := sqrt_ge hsq hL5
  have h2b := two_buf_le hsq hL5
  have hSL : S ≤ lS m D g := by have := hsq.1; have := Nat.le_mul_self S; omega
  have hiB : iB m D g S = lS m D g / S + 1 := rfl
  have e13 : ((if (w (lS m D g - b * b)).ult (w (4 ^ 0) + w (b * 2 ^ (0 + 1))) then (1 : Word) else 0) +
      BitVec.ofNat 64 18446744073709551615 &&& w (4 ^ 0)) + w (b * 2 ^ (0 + 1)) >>> ((BitVec.ofNat 64 1).toNat % 64) =
      w S := by
    rw [w_add, w_mask (by omega) (by omega), w_shr1 (by omega), ← hS]
    split
    · rw [if_pos (by omega), w_add]; congr 1; omega
    · rw [if_neg (by omega)]; simp
  have hSw : w S ≠ 0 := by
    intro h0; have := congrArg BitVec.toNat h0
    simp only [w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show S < 2 ^ 64 by omega)] at this; simp at this; omega
  have hB2 : 2 * iB m D g S ≤ lS m D g := h2b
  have hdiv : lS m D g / S ≤ lS m D g := Nat.div_le_self _ _
  rw [hiB] at hB2
  have eD : (if w S = 0 then -1 else w (lS m D g) / w S) = w (lS m D g / S) := by
    rw [if_neg hSw]; exact i1a_wdiv (by omega) (by omega)
  have eB : ((if w S = 0 then -1 else w (lS m D g) / w S) + 1#64) <<< ((1#64).toNat % 64) =
      w (2 * iB m D g S) := by
    rw [eD, show (1#64 : Word) = w 1 from rfl, w_add, w_shl1 (by omega), hiB]
  have eF : (if BitVec.ult (w (lS m D g)) (w (2 * iB m D g S)) = true then (1 : Word) else 0) = 0 := by
    rw [hiB, w_ult (by omega) (by omega)]
    simp only [decide_eq_true_eq, show ¬ lS m D g < 2 * (lS m D g / S + 1) by omega, if_false]
  have eS : (if BitVec.ult (w S) 513#64 = true then (1 : Word) else 0) = fl512 S := by
    rw [show (513#64 : Word) = w 513 from rfl, w_ult (by omega) (by omega)]
    simp only [decide_eq_true_eq]; unfold fl512
    by_cases h5 : S ≤ 512
    · rw [if_pos (by omega), if_pos h5]
    · rw [if_neg (by omega), if_neg h5]
  refine ⟨by simp, by dsimp only; unfold bSq1; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hk0 := lvSlotsKeep hm' (by decide) (by rfl) hsl
  have s384 : FrameU64 m' (frame cfg m) 384 (w (lS m D g / S)) := lvU64Val hm' (by decide) rfl (by decide) (by
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 11 (by decide),
      v 18 (by decide), v 24 (by decide), g10, g11, g18, g24]
    rw [e13, eD])
  have hsl' : SlotsAre m' (frame cfg m) (i1B m g D ++ [(384, w (lS m D g / S))]) :=
    SlotsAre.append hk0 ⟨s384, trivial⟩
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B9057 + 0x2558 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10' : m'.reg 10 = frame cfg m + w 12680 := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl]
    rd hm' 10; simp [Sym.eval, envF, entryEnv, Env.base, cfg]
  have g11' : m'.reg 11 = 0 := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl]; rd hm' 11; rfl
  have g12' : m'.reg 12 = w 80 := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl]; rd hm' 12; rfl
  have q9 : m'.reg (Fin.ofNat 32 9) = fl512 S := by
    rd hm' 9
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 11 (by decide),
      v 18 (by decide), v 24 (by decide), g10, g11, g18, g24]
    rw [e13, eS]
  have q18 : m'.reg (Fin.ofNat 32 18) = w S := by
    rd hm' 18
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 11 (by decide),
      v 18 (by decide), g10, g11, g18]
    rw [e13]
  have q19 : m'.reg (Fin.ofNat 32 19) = w (iB m D g S) := by
    rd hm' 19
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 11 (by decide),
      v 18 (by decide), v 24 (by decide), g10, g11, g18, g24]
    rw [e13, eD, show (1#64 : Word) = w 1 from rfl, w_add, hiB]
  have q20 : m'.reg (Fin.ofNat 32 20) = fl512 S := by
    rd hm' 20
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 11 (by decide),
      v 18 (by decide), v 24 (by decide), g10, g11, g18, g24]
    rw [e13, eB, eF, eS]; exact BitVec.or_zero
  have q21 : m'.reg (Fin.ofNat 32 21) = w 0 := by
    rd hm' 21
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 11 (by decide),
      v 18 (by decide), v 24 (by decide), g10, g11, g18, g24]
    rw [e13, eB, eF]; rfl
  have q23 : m'.reg (Fin.ofNat 32 23) = w (2 * iB m D g S) := by
    rd hm' 23
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 11 (by decide),
      v 18 (by decide), v 24 (by decide), g10, g11, g18, g24]
    rw [e13, eB]
  have hk := ip_regs_keep hm' (l := [(22, w D), (24, w (lS m D g))]) (by rfl) ⟨g22, g24, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact set_pre hpre hst.1 g10' g12'
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change Fn.Memset.Post m' m'' at hpost
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x2558 := by rw [hpost.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' : SlotsAre m'' (frame cfg m) (I1.slots m g D S .ms) := SlotsAre.append (set_slots hpre g10' g11' g12' hpost hsl' (by simp [i1B, Lv.slots, lvBase])) (set_pull0 hpre g10' g11' g12' hpost)
  · exact hpc''
  · obtain ⟨k22, k24, -⟩ := hk
    exact i1F_iff.mpr ⟨g, D, S, 0, b, hpre, hpc'', set_common hpre g10' g11' g12' hpost hst.1, hlv,
      ⟨hL5, hsq⟩, hS'', lvItems_keep (set_items hpre g10' g11' g12' hpost) (lvItems_keep hst.2 hP),
      regsW_set hpost.2.2 (by simp [I1.regs]) ⟨q9, q18, q19, q20, q21, k22, q23, k24, trivial⟩⟩
  · unfold bMs bSq1
    simp only [memsetC, Fn.Memset.bound]
    rw [bI1_of hS'' hlv hl28, hB, h10]
    rw [show Nat.log2 1 = 0 by simpa using log2_four 0]
    omega

/-! ## After `memset`: the search's first range (`B9057+0x2558` → `B9057+0x25f8`) -/

/-- `buffer_size ≥ 2` and `find` (both cases), `L < len`. -/
private theorem i1_sizes {m : Machine} {g D s : Nat} (hlv : LvOk m g D) (hL : 512 ≤ lS m D g)
    (hs : IsSqrt (lS m D g) s) :
    2 ≤ iB m D g s ∧ 2 * iB m D g s ≤ lS m D g ∧
      iF m D g s = (if s ≤ 512 then iB m D g s else 2 * iB m D g s) ∧ lS m D g < len m := by
  have h21 := sqrt_ge hs hL
  have h2 := two_buf_le hs hL
  have hd : 1 ≤ lS m D g / s := (Nat.le_div_iff_mul_le (by omega)).2 (by have := hs.1; have := Nat.le_mul_self s; omega)
  exact ⟨by simp only [iB, ipBuf]; omega, h2, rfl, (C10553.lS_bounds hlv).2⟩

/-- The run from `B9057+0x2558`: the search state's slots and registers, `find` in `s3`. -/
private theorem ddb0_leaf {m mh m' : Machine} {g D s : Nat} {ss : SState}
    (hsl : SlotsAre mh (frame cfg m) (I1.slots m g D s .ms))
    (hr : RegsAre mh (I1.regs m g D s 0 0 .ms)) (hm' : Match (envF cfg m mh) ss m')
    (hss : ss = (runIp6ddb0_leaves[0]!).S ∨ ss = (runIp6ddb0_leaves[1]!).S) :
    SlotsAre m' (frame cfg m) (I1.slots m g D s .it) := by
  simp only [I1.regs, RegsAre] at hr
  obtain ⟨g9, g18, g19, g20, g21, g22, g23, g24, -⟩ := hr
  have v := envF_vars cfg m mh
  rcases hss with rfl | rfl <;>
  · refine SlotsAre.append (lvSlotsKeep hm' (by decide) (by rfl) hsl) ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
    · exact lvU64Val hm' (by decide) rfl (by decide) (by simp only [Sym.eval_var, v 19 (by decide), g19])
    · exact lvU64Val hm' (by decide) rfl (by decide) (by simp only [Sym.eval_var, v 23 (by decide), g23])
    · exact lvU64Val hm' (by decide) rfl (by decide) rfl
    · exact lvU64Val hm' (by decide) rfl (by decide) rfl
    · exact lvU64Val hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 21 (by decide), g21]
        exact BitVec.and_zero)

theorem B9057.leaf_2558_0 : LeafGoal B9057.plan B9057.plan.cuts[290]! (B9057.plan.leaves addr% B9057 + 0x2558)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq⟩ := hL
  have hz := i1_sizes hlv hL5 hsq
  have hl28 := lvLen hpre
  have hB := bI1_of hsl hlv hl28
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g9, g18, g19, g20, g21, g22, g23, g24, -⟩ := hr'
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
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := ddb0_leaf hsl hr hm' (.inl rfl)
  have hB' := bI1_of hsl' hlv hl28
  have hk := ip_regs_keep hm' (l := [(18, w s), (22, w D)]) (by rfl) ⟨g18, g22, trivial⟩
  have hk24 := ip_regs_keep hm' (l := [(24, w (lS m D g))]) (by rfl) ⟨g24, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · obtain ⟨k18, k22, -⟩ := hk
    refine i1F_iff.mpr ⟨g, D, s, a, b, hpre, he, hst.1, hlv, ⟨hL5, hsq⟩, hsl',
      lvItems_keep hst.2 hP, ⟨?_, ?_, k18, ?_, k22, ?_, hk24⟩⟩
    · rd hm' 12; rfl
    · rd hm' 14; rfl
    · rd hm' 19; simp only [Sym.eval_var, v 19 (by decide), g19]; rw [hz.2.2.1]
    · rd hm' 23; rfl
  · unfold bMs; rw [hB', hB]; omega

theorem B9057.leaf_2558_1 : LeafGoal B9057.plan B9057.plan.cuts[290]! (B9057.plan.leaves addr% B9057 + 0x2558)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq⟩ := hL
  have hz := i1_sizes hlv hL5 hsq
  have hl28 := lvLen hpre
  have hB := bI1_of hsl hlv hl28
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g9, g18, g19, g20, g21, g22, g23, g24, -⟩ := hr'
  have v := envF_vars cfg m mh
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, v 20 (by decide), g20] at hc0
  have hs512 : ¬ s ≤ 512 := by
    intro h
    simp only [fl512, h, if_true] at hc0; exact absurd hc0 (by decide)
  rw [if_neg hs512] at hz
  refine ⟨by simp, by dsimp only; unfold bMs; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := ddb0_leaf hsl hr hm' (.inr rfl)
  have hB' := bI1_of hsl' hlv hl28
  have hk := ip_regs_keep hm' (l := [(18, w s), (22, w D)]) (by rfl) ⟨g18, g22, trivial⟩
  have hk24 := ip_regs_keep hm' (l := [(24, w (lS m D g))]) (by rfl) ⟨g24, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · obtain ⟨k18, k22, -⟩ := hk
    refine i1F_iff.mpr ⟨g, D, s, a, b, hpre, he, hst.1, hlv, ⟨hL5, hsq⟩, hsl',
      lvItems_keep hst.2 hP, ⟨?_, ?_, k18, ?_, k22, ?_, hk24⟩⟩
    · rd hm' 12; rfl
    · rd hm' 14; rfl
    · rd hm' 19; simp only [Sym.eval_var, v 23 (by decide), g23]; rw [hz.2.2.1]
    · rd hm' 23; rfl
  · unfold bMs; rw [hB', hB]; omega

theorem B9057.leaf_25f8_0 : LeafGoal B9057.plan B9057.plan.cuts[291]! (B9057.plan.leaves addr% B9057 + 0x25f8)[0]! := by
  -- infeasible (arithmetic): `find ≥ 2`
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i1F_iff.mp hA
  have hz := i1_sizes hlv hL.1 hL.2
  have hl28 := lvLen hpre
  have hc0 := hc _ List.mem_cons_self
  simp only [I1.regs, RegsAre] at hr
  exfalso
  have hF : 2 ≤ iF m D g s := by rw [hz.2.2.1]; split <;> omega
  have hF' : iF m D g s < 2 ^ 64 := by rw [hz.2.2.1]; split <;> omega
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, envF_vars cfg m mh 19 (by decide),
    hr.2.2.2.1] at hc0
  rw [w_ult hF' (by decide)] at hc0; simp at hc0; omega

/-! ## The search's first count (`B9057+0x25f8` → `B9057+0x2640`) -/

theorem B9057.leaf_25f8_1 : LeafGoal B9057.plan B9057.plan.cuts[291]! (B9057.plan.leaves addr% B9057 + 0x25f8)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq⟩ := hL
  have hz := i1_sizes hlv hL5 hsq
  have hl28 := lvLen hpre
  have hB := bI1_of hsl hlv hl28
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨g12, g14, g18, g19, g22, g23, g24, -⟩ := hr'
  have v := envF_vars cfg m mh
  have hD : D < 2 ^ 28 := by have := hlv.2.1; omega
  have hRD : lR m D g < D := numAt_lt hlv.1 g
  have hF : 2 ≤ iF m D g s ∧ iF m D g s ≤ lS m D g := by
    rw [hz.2.2.1]; constructor <;> split <;> omega
  have s128 : (Sym.init 0 128 8).eval (envF cfg m mh) = w (lR m D g) :=
    lvSlot hsl (by simp [I1.slots, i1B, Lv.slots])
  have e1 : (if (w 0 + w (lR m D g)).ult (w D) then (1 : Word) else 0) = 1 := by
    rw [w_add, Nat.zero_add, w_ult (by omega) (by omega), decide_eq_true hRD]; rfl
  refine ⟨by simp, by dsimp only; unfold bMs; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hk0 := lvSlotsKeep hm' (by decide) (by rfl) hsl
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .fc) := by
    simp only [I1.slots] at hk0 ⊢
    refine SlotsAre.append hk0 ⟨?_, ?_, trivial⟩
    · exact lvU64Val hm' (by decide) rfl (by decide) (by simp only [Sym.eval_var, v 14 (by decide), g14])
    · exact lvU64Val hm' (by decide) rfl (by decide) (by simp only [Sym.eval_var, v 12 (by decide), g12])
  have hB' := bI1_of hsl' hlv hl28
  have hk := ip_regs_keep hm' (l := [(18, w s), (19, w (iF m D g s))]) (by rfl) ⟨g18, g19, trivial⟩
  have g21' : m'.reg (Fin.ofNat 32 21) = w (1 - 1) := by
    rd hm' 21; simp only [Sym.eval_var, v 12 (by decide), g12]
  have g22' : m'.reg (Fin.ofNat 32 22) = w 1 := by rd hm' 22; rfl
  have g23' : m'.reg (Fin.ofNat 32 23) = w (lR m D g) := by
    rd hm' 23
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 23 (by decide), g23, s128, w_add, Nat.zero_add]
  have g25' : m'.reg (Fin.ofNat 32 25) = w (lS m D g) := by
    rd hm' 25
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 12 (by decide), g12,
      v 22 (by decide), g22, v 23 (by decide), g23, v 24 (by decide), g24, s128, e1]
    rw [show (1 : Word) ^^^ BitVec.ofNat 64 1 = w 0 from rfl, w_add, w_add]; simp
  have g26' : m'.reg (Fin.ofNat 32 26) = w 1 := by
    rd hm' 26
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 22 (by decide), g22,
      v 23 (by decide), g23, s128, e1]; rfl
  exit_intro
  all_goals dsimp only
  · exact he
  · obtain ⟨k18, k19, -⟩ := hk
    exact i1F_iff.mpr ⟨g, D, s, 1, b, hpre, he, hst.1, hlv, ⟨hL5, hsq, Nat.le_refl 1, by omega⟩, hsl',
      lvItems_keep hst.2 hP, ⟨k18, k19, g21', g22', g23', g25', g26', trivial⟩⟩
  · have h19 : rN1 m' 19 = iF m D g s := by
      unfold rN1; rw [hk.2.1]; simp [w]; omega
    have h22 : rN1 m' 22 = 1 := by unfold rN1; rw [g22']; rfl
    unfold bSr bMs; rw [hB', hB, h19, h22]
    have : 2 ^ 16 * (iF m D g s - 1) < 2 ^ 45 := by omega
    simp only; omega

theorem B9057.leaf_2640_0 : LeafGoal B9057.plan B9057.plan.cuts[292]! (B9057.plan.leaves addr% B9057 + 0x2640)[0]! := by
  -- infeasible (arithmetic): `index = a < find ≤ L = end`
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hz := i1_sizes hlv hL5 hsq
  have hFL : iF m D g s ≤ lS m D g := by rw [hz.2.2.1]; split <;> omega
  have hl28 := lvLen hpre
  have hc0 := hc _ List.mem_cons_self
  simp only [I1.regs, RegsAre] at hr
  obtain ⟨-, -, g21, -, -, g25, -⟩ := hr
  exfalso
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envEi, entryEnv,
    g21, g25] at hc0
  rw [show w (a - 1) + BitVec.ofNat 64 1 = w a by rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]; congr 1; omega]
    at hc0
  have := congrArg BitVec.toNat (beq_iff_eq.mp hc0)
  simp only [w, BitVec.toNat_ofNat] at this
  omega

end ZesuExec.Fn.SortBlock.C9057
