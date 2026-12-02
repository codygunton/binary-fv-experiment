import ZesuExec.Fn.SortBlock.C9057.Ip1Leaves6
import ZesuExec.Fn.SortBlock.C9057.PwLeaves4

/-!
# `sort.block.block__anon_9057`: into and between the rotation's reversals (S28, P2; plan 309–312)

`B9057+0x37ac` → `B9057+0x3c40` (the rotation's slots stored), the second reversal's head `B9057+0x3c40`
(→ its loop `B9057+0x3ccc`, or with `a < 2` straight to `B9057+0x3e18`) and the third's `B9057+0x3e18`
(→ its loop `B9057+0x3e80`, or with `a < 2` back to the pull loop `B9057+0x362c`), all from `SF`.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs revAt revAt_zero)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR w_ult w_add)

set_option maxRecDepth 8000

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

/-! ## Words -/

theorem r5_shl5 (x : Nat) : w x <<< ((BitVec.ofNat 64 5).toNat % 64) = w (32 * x) := by
  rw [show (BitVec.ofNat 64 5).toNat % 64 = 5 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, w, BitVec.toNat_ofNat]
  omega

theorem r5_shl3 (x : Nat) : w x <<< ((BitVec.ofNat 64 3).toNat % 64) = w (8 * x) := by
  rw [show (BitVec.ofNat 64 3).toNat % 64 = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, w, BitVec.toNat_ofNat]
  omega

/-- `24·x` as the code computes it, `(x << 5) - (x << 3)`. -/
theorem r5_ix24 {x : Nat} (hx : x < 2 ^ 58) :
    w x <<< ((BitVec.ofNat 64 5).toNat % 64) - w x <<< ((BitVec.ofNat 64 3).toNat % 64) = w (24 * x) := by
  rw [r5_shl5, r5_shl3, w_sub' (by omega) (by omega)]; congr 1; omega

theorem r5_addNeg {x a : Nat} (h : a ≤ x) (hx : x < 2 ^ 64) : w x + w (2 ^ 64 - a) = w (x - a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat]
  omega

/-- `ptr + c + 24·x` as an item address plus an offset. -/
theorem r5_ip {m : Machine} {c d x y : Nat} (h : c + x = 24 * y + d) : ptr m + w c + w x = ip m y + w d := by
  rw [ip, add_w_add, add_w_add, h]

/-! ## The rotation's slots and budget -/

section
variable {m mh m' : Machine} {g D s a : Nat} {ss : SState}

theorem i5_u (hsl : SlotsAre mh (frame cfg m) (i5S m g D s a)) {off x : Nat} (hin : (off, w x) ∈ i5S m g D s a)
    (hx : x < 2 ^ 64) : MergeInPlace.u64 mh (frame cfg m) off = x := by
  rw [MergeInPlace.u64_frame (hsl.get hin)]; simp only [w, BitVec.toNat_ofNat]; omega

theorem bRb_val (hsl : SlotsAre mh (frame cfg m) (i5S m g D s a)) (hlv : LvOk m g D) (hl : len m < 2 ^ 28)
    (hF : iF m D g s < 2 ^ 16) (ha : a < 2 ^ 16) :
    bRb m mh = 2 ^ 56 * (31 - Nat.log2 (lS m D g)) + 2 ^ 20 + 2 ^ 53 + 2 ^ 27 * len m + 2 ^ 21 + 2 ^ 47 +
      2 ^ 31 * (iF m D g s - a) := by
  unfold bRb
  rw [bI1_112 hsl (by simp [i5S, P3.slots, i3L, i3P, i3D, i1B]) hlv hl,
    i5_u hsl (off := 184) (x := iF m D g s) (by simp [i5S, P3.slots, i3L]) (by omega),
    i5_u hsl (off := 216) (x := a) (by simp [i5S, P3.slots]) (by omega)]

/-- The stores of `B9057+0x37ac`'s leaf into the rotation (newest first); `pqIx` is `index`. -/
def pqIx : Sym := .bin .add (.bin .and (.bin .sra (.bin .sll (.var 10) (.lit 63)) (.lit 63))
    (.bin .add (.var 18) (.bin .and (.var 9) (.lit 1)))) (.var 21)
def pqW : List Write :=
  [⟨0, 168, 8, .bin .sll pqIx (.lit 5)⟩, ⟨0, 200, 8, pqIx⟩, ⟨0, 176, 8, .bin .sll pqIx (.lit 3)⟩,
    ⟨0, 160, 8, .bin .sub (.var 23) pqIx⟩, ⟨0, 216, 8, .var 20⟩, ⟨0, 232, 8, .var 23⟩]

theorem pqIx_eval {x : Nat} (h10 : mh.reg 10 = 0) (h21 : mh.reg (Fin.ofNat 32 21) = w x) :
    pqIx.eval (envF cfg m mh) = w x := by
  simp only [pqIx, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh 10 (by decide),
    envF_vars cfg m mh 21 (by decide), h21]
  rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10,
    show ((0 : Word) <<< ((BitVec.ofNat 64 63).toNat % 64)).sshiftRight ((BitVec.ofNat 64 63).toNat % 64) = 0
      from rfl, show ∀ y : Word, (0 : Word) &&& y = 0 from fun y => by simp,
    show ∀ y : Word, (0 : Word) + y = y from fun y => by simp]

theorem pq_tail (hm : Match (envF cfg m mh) ss m') (hr : ss.regions.length = 1) (hw : ss.mem = pqW)
    (hix : pqIx.eval (envF cfg m mh) = w (iF m D g s - a - 1))
    (h23 : mh.reg (Fin.ofNat 32 23) = w (iF m D g s - 1)) (ha : a < iF m D g s) (hF : iF m D g s < 2 ^ 16) :
    SlotsAre m' (frame cfg m) [(232, w (iF m D g s - 1)), (160, w a), (168, w (32 * (iF m D g s - a - 1))),
      (176, w (8 * (iF m D g s - a - 1)))] := by
  have hr0 : 0 < ss.regions.length := by omega
  have v23 : (Sym.var 23).eval (envF cfg m mh) = w (iF m D g s - 1) := by
    simp only [Sym.eval_var, envF_vars cfg m mh 23 (by decide), h23]
  refine ⟨lvU64Val hm hr0 (by rw [hw]; try rfl) (by decide) v23,
    lvU64Val hm hr0 (by rw [hw]; try rfl) (by decide) ?_, lvU64Val hm hr0 (by rw [hw]; try rfl) (by decide) ?_,
    lvU64Val hm hr0 (by rw [hw]; try rfl) (by decide) ?_, trivial⟩
  · simp only [Sym.eval_bin, BinOp.eval, v23, hix]
    rw [w_sub' (by omega) (by omega)]; congr 1; omega
  · simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, hix]; exact r5_shl5 _
  · simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, hix]; exact r5_shl3 _

theorem pq_slots (hm : Match (envF cfg m mh) ss m') (hr : ss.regions.length = 1) (hw : ss.mem = pqW)
    (hsl : SlotsAre mh (frame cfg m) (P3.slots m g D s a .pq)) (hix : pqIx.eval (envF cfg m mh) = w (iF m D g s - a - 1))
    (h20 : mh.reg (Fin.ofNat 32 20) = w a) (h23 : mh.reg (Fin.ofNat 32 23) = w (iF m D g s - 1))
    (ha : a < iF m D g s) (hF : iF m D g s < 2 ^ 16) :
    SlotsAre m' (frame cfg m) (i5S m g D s a) := by
  have hr0 : 0 < ss.regions.length := by omega
  have v20 : (Sym.var 20).eval (envF cfg m mh) = w a := by
    simp only [Sym.eval_var, envF_vars cfg m mh 20 (by decide), h20]
  have k : SlotsAre m' (frame cfg m) (i3L m g D s a) := lvSlotsKeep hm hr0 (by rw [hw]; try rfl) hsl
  have hpd : SlotsAre m' (frame cfg m) (i3L m g D s a ++ [(216, w a), (200, w (iF m D g s - a - 1))]) :=
    SlotsAre.append k ⟨lvU64Val hm hr0 (by rw [hw]; try rfl) (by decide) v20,
      lvU64Val hm hr0 (by rw [hw]; try rfl) (by decide) hix, trivial⟩
  exact SlotsAre.append hpd (pq_tail hm hr hw hix h23 ha hF)

end

/-! ## `B9057+0x37ac` → `B9057+0x3c40` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_37ac_1 : LeafGoal B9057.plan B9057.plan.cuts[309]! (B9057.plan.leaves addr% B9057 + 0x37ac)[1]! := by
  leaf_intro
  intro m mh hA hc
  have h10 := pq_res hA
  obtain ⟨g, D, s, a, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i4F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hl28 := lvLen hpre
  have hF16 := iF_lt hlv hL5 hsq hl28
  have hB := bI1_112 hsl (by simp [P3.slots, i3L, i3P, i3D, i1B]) hlv hl28
  simp only [P3.regs, RegsAre] at hr
  obtain ⟨g9, g18, g20, g21, g23, g24, g27, -⟩ := hr
  have hix := pqIx_eval (m := m) h10 g21
  refine ⟨by simp, by dsimp only; unfold bPl; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := pq_slots hm' rfl rfl hsl hix g20 g23 haF hF16
  obtain ⟨Gc, hi, hs, -⟩ := hP
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i5F_iff.mpr ⟨g, D, s, a, 0, hpre, he, hst.1, hlv, ⟨hL5, hsq, ha1, haF⟩, hsl', ⟨Gc, hi, hs.keep hst.2⟩,
      trivial⟩
  · unfold bRh bPl
    rw [bRb_val hsl' hlv hl28 hF16 (by omega), hB, u184 hsl (by omega), rN1_w g20 (by omega)]
    omega

/-! ## The second reversal's head (`B9057+0x3c40`) -/

theorem rh_facts {pc : Nat} {m mh : Machine} (hA : (i5F pc .rh).A m mh) :
    ∃ g D s a, Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧ LvOk m g D ∧ 512 ≤ lS m D g ∧
      IsSqrt (lS m D g) s ∧ 1 ≤ a ∧ a < iF m D g s ∧ iF m D g s < 2 ^ 16 ∧ len m < 2 ^ 28 ∧
      SlotsAre mh (frame cfg m) (i5S m g D s a) ∧ LvItems m mh g D := by
  obtain ⟨g, D, s, a, t, hpre, hpc, hcom, hlv, hL, hsl, hP, -⟩ := i5F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  exact ⟨g, D, s, a, hpre, hpc, hcom, hlv, hL5, hsq, ha1, haF, iF_lt hlv hL5 hsq (lvLen hpre), lvLen hpre,
    hsl, hP⟩

theorem B9057.leaf_3c40_0 : LeafGoal B9057.plan B9057.plan.cuts[310]! (B9057.plan.leaves addr% B9057 + 0x3c40)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, hpre, hpc, hcom, hlv, hL5, hsq, ha1, haF, hF16, hl28, hsl, hP⟩ := rh_facts hA
  have s216 := lvSlot hsl (off := 216) (v := w a) (by simp [i5S, P3.slots])
  have s232 := lvSlot hsl (off := 232) (v := w (iF m D g s - 1)) (by simp [i5S])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_lit, s216] at hc0
  rw [show (BitVec.ofNat 64 2 : Word) = w 2 from rfl, w_ult (by omega) (by omega)] at hc0
  have ha2 : a / 2 = 0 := by simp at hc0; omega
  refine ⟨by simp, by dsimp only; unfold bRh; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (i5S m g D s a) := lvSlotsKeep hm' (by decide) (by rfl) hsl
  obtain ⟨Gc, hi, hs⟩ := hP
  have g13 : m'.reg (Fin.ofNat 32 13) = w (8 * (iF m D g s - 1)) := by
    rd hm' 13; simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s232]; exact r5_shl3 _
  have g14 : m'.reg (Fin.ofNat 32 14) = w (32 * (iF m D g s - 1)) := by
    rd hm' 14; simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s232]; exact r5_shl5 _
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i5F_iff.mpr ⟨g, D, s, a, 0, hpre, he, hst.1, hlv, ⟨hL5, hsq, ha1, haF⟩, hsl', ⟨Gc, hi, ?_⟩,
      g13, g14, trivial⟩
    show SliceIs cfg.E (len m) (ptr m) m' (revAt (iF m D g s - a) a (a / 2) 0 Gc)
    rw [ha2, revAt_zero]; exact hs.keep hst.2
  · unfold bRs bRh
    rw [bRb_val hsl' hlv hl28 hF16 (by omega), bRb_val hsl hlv hl28 hF16 (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_3c40_1 : LeafGoal B9057.plan B9057.plan.cuts[310]! (B9057.plan.leaves addr% B9057 + 0x3c40)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, hpre, hpc, hcom, hlv, hL5, hsq, ha1, haF, hF16, hl28, hsl, hP⟩ := rh_facts hA
  have s216 := lvSlot hsl (off := 216) (v := w a) (by simp [i5S, P3.slots])
  have s232 := lvSlot hsl (off := 232) (v := w (iF m D g s - 1)) (by simp [i5S])
  have s208 := lvSlot hsl (off := 208) (v := w (2 ^ 64 - a)) (by simp [i5S, P3.slots, i3L])
  have s152 := lvSlot hsl (off := 152) (v := ptr m + w 47)
    (by simp [i5S, P3.slots, i3L, i3P, i3D, i1B, Lv.slots, lvBase])
  have s240 := lvSlot hsl (off := 240) (v := ptr m + w 11)
    (by simp [i5S, P3.slots, i3L, i3P, i3D, i1B, Lv.slots, lvBase])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_lit, s216] at hc0
  rw [show (BitVec.ofNat 64 2 : Word) = w 2 from rfl, w_ult (by omega) (by omega)] at hc0
  have ha2 : 2 ≤ a := by simp at hc0; omega
  have e208 : w (iF m D g s - 1) + w (2 ^ 64 - a) = w (iF m D g s - 1 - a) := r5_addNeg (by omega) (by omega)
  refine ⟨by simp, by dsimp only; unfold bRh; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (i5S m g D s a) := lvSlotsKeep hm' (by decide) (by rfl) hsl
  obtain ⟨Gc, hi, hs⟩ := hP
  have g13 : m'.reg (Fin.ofNat 32 13) = w (8 * (iF m D g s - 1)) := by
    rd hm' 13; simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s232]; exact r5_shl3 _
  have g14 : m'.reg (Fin.ofNat 32 14) = w (32 * (iF m D g s - 1)) := by
    rd hm' 14; simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s232]; exact r5_shl5 _
  have g15 : m'.reg (Fin.ofNat 32 15) = ip m (iF m D g s - 1 - 0) + w 11 := by
    rd hm' 15; simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s232, s240]
    rw [r5_ix24 (by omega)]; exact r5_ip (by omega)
  have g16 : m'.reg (Fin.ofNat 32 16) = ip m (iF m D g s - a + 0) + w 23 := by
    rd hm' 16; simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s232, s208, s152]
    rw [e208, r5_ix24 (by omega)]; exact r5_ip (by omega)
  have g17 : m'.reg (Fin.ofNat 32 17) = ip m (iF m D g s - a + a / 2) + w 23 := by
    rd hm' 17; simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s232, s208, s152, s216]
    rw [e208, r5_ix24 (by omega), w_srl1 (by omega), r5_ix24 (by omega), w_add]
    exact r5_ip (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i5F_iff.mpr ⟨g, D, s, a, 0, hpre, he, hst.1, hlv, ⟨hL5, hsq, ha1, haF, by omega⟩, hsl',
      ⟨Gc, hi, ?_⟩, g13, g14, g15, g16, g17, trivial⟩
    show SliceIs cfg.E (len m) (ptr m) m' (revAt (iF m D g s - a) a 0 0 Gc)
    rw [revAt_zero]; exact hs.keep hst.2
  · have hw := ipDiff24 m (c := 23) (show iF m D g s - a + 0 ≤ iF m D g s - a + a / 2 by omega) (by omega)
    unfold bRo bRh
    rw [bRb_val hsl' hlv hl28 hF16 (by omega), bRb_val hsl hlv hl28 hF16 (by omega), g17, g16, hw]
    omega

/-! ## The third reversal's head (`B9057+0x3e18`) -/

theorem rs_facts {pc : Nat} {m mh : Machine} (hA : (i5F pc .rs).A m mh) :
    ∃ g D s a, Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧ LvOk m g D ∧ 512 ≤ lS m D g ∧
      IsSqrt (lS m D g) s ∧ 1 ≤ a ∧ a < iF m D g s ∧ iF m D g s < 2 ^ 16 ∧ len m < 2 ^ 28 ∧
      SlotsAre mh (frame cfg m) (i5S m g D s a) ∧ I5It m mh g D (revAt (iF m D g s - a) a (a / 2) 0) ∧
      mh.reg (Fin.ofNat 32 13) = w (8 * (iF m D g s - 1)) ∧ mh.reg (Fin.ofNat 32 14) = w (32 * (iF m D g s - 1)) := by
  obtain ⟨g, D, s, a, t, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i5F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  exact ⟨g, D, s, a, hpre, hpc, hcom, hlv, hL5, hsq, ha1, haF, iF_lt hlv hL5 hsq (lvLen hpre), lvLen hpre,
    hsl, hP, hr.1, hr.2.1⟩

theorem B9057.leaf_3e18_0 : LeafGoal B9057.plan B9057.plan.cuts[312]! (B9057.plan.leaves addr% B9057 + 0x3e18)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, hpre, hpc, hcom, hlv, hL5, hsq, ha1, haF, hF16, hl28, hsl, hP, -, -⟩ := rs_facts hA
  have s160 := lvSlot hsl (off := 160) (v := w a) (by simp [i5S])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s160] at hc0
  rw [w_srl1 (by omega), show (BitVec.ofNat 64 0 : Word) = w 0 from rfl, w_beq (by omega) (by omega)] at hc0
  have ha2 : a / 2 = 0 := by simpa using hc0
  refine ⟨by simp, by dsimp only; unfold bRs; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (i5S m g D s a) := lvSlotsKeep hm' (by decide) (by rfl) hsl
  obtain ⟨Gc, hi, hs⟩ := hP
  rw [ha2, revAt_zero] at hs
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i4F_iff.mpr ⟨g, D, s, a, hpre, he, hst.1, hlv, ⟨hL5, hsq, ha1, haF⟩, hsl'.left,
      ⟨Gc, hi, hs.keep hst.2⟩, trivial⟩
  · show bRb m m' + 50 ≤ _
    unfold bRs
    rw [bRb_val hsl' hlv hl28 hF16 (by omega), bRb_val hsl hlv hl28 hF16 (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_3e18_1 : LeafGoal B9057.plan B9057.plan.cuts[312]! (B9057.plan.leaves addr% B9057 + 0x3e18)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, hpre, hpc, hcom, hlv, hL5, hsq, ha1, haF, hF16, hl28, hsl, hP, r13, r14⟩ := rs_facts hA
  have s160 := lvSlot hsl (off := 160) (v := w a) (by simp [i5S])
  have s168 := lvSlot hsl (off := 168) (v := w (32 * (iF m D g s - a - 1))) (by simp [i5S])
  have s176 := lvSlot hsl (off := 176) (v := w (8 * (iF m D g s - a - 1))) (by simp [i5S])
  have s152 := lvSlot hsl (off := 152) (v := ptr m + w 47)
    (by simp [i5S, P3.slots, i3L, i3P, i3D, i1B, Lv.slots, lvBase])
  have s240 := lvSlot hsl (off := 240) (v := ptr m + w 11)
    (by simp [i5S, P3.slots, i3L, i3P, i3D, i1B, Lv.slots, lvBase])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s160] at hc0
  rw [w_srl1 (by omega), show (BitVec.ofNat 64 0 : Word) = w 0 from rfl, w_bne (by omega) (by omega)] at hc0
  have ha2 : 2 ≤ a := by simp at hc0; omega
  have e10 : ptr m + w 47 + (w (32 * (iF m D g s - a - 1)) - w (8 * (iF m D g s - a - 1))) =
      ip m (iF m D g s - a + 0) + w 23 := by
    rw [w_sub' (by omega) (by omega)]; exact r5_ip (by omega)
  refine ⟨by simp, by dsimp only; unfold bRs; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (i5S m g D s a) := lvSlotsKeep hm' (by decide) (by rfl) hsl
  obtain ⟨Gc, hi, hs⟩ := hP
  have v := envF_vars cfg m mh
  have g10 : m'.reg (Fin.ofNat 32 10) = ip m (iF m D g s - a + 0) + w 23 := by
    rd hm' 10; simp only [Sym.eval_bin, BinOp.eval, s152, s168, s176]; exact e10
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (iF m D g s - 1 - 0) + w 11 := by
    rd hm' 11; simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, s240, v 13 (by decide), v 14 (by decide), r13, r14]
    rw [w_sub' (by omega) (by omega)]; exact r5_ip (by omega)
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (iF m D g s - a + a / 2) + w 23 := by
    rd hm' 12; simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s152, s168, s176, s160]
    rw [e10, w_srl1 (by omega), r5_ix24 (by omega)]
    simp only [ip, add_w_add]
    exact pw_congr (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i5F_iff.mpr ⟨g, D, s, a, 0, hpre, he, hst.1, hlv, ⟨hL5, hsq, ha1, haF, by omega⟩, hsl',
      ⟨Gc, hi, ?_⟩, g10, g11, g12, trivial⟩
    show SliceIs cfg.E (len m) (ptr m) m'
      (revAt (iF m D g s - a) a 0 0 (revAt (iF m D g s - a) a (a / 2) 0 Gc))
    rw [revAt_zero]; exact hs.keep hst.2
  · have hw := ipDiff24 m (c := 23) (show iF m D g s - a + 0 ≤ iF m D g s - a + a / 2 by omega) (by omega)
    unfold bRt bRs
    rw [bRb_val hsl' hlv hl28 hF16 (by omega), bRb_val hsl hlv hl28 hF16 (by omega), g12, g10, hw]
    omega

end ZesuExec.Fn.SortBlock.C9057
