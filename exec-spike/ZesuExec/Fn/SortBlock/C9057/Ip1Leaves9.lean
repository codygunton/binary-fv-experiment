import ZesuExec.Fn.SortBlock.C9057.Ip1Leaves8

/-!
# `sort.block.block__anon_9057`: into the in-place pair loop (S28, P2 → P3; plan 302)

`B9057+0x35b4` with `pull[1]` done (the flag in slot 80 clear) → the pair loop's head `B9057+0x4a00`
with `j = 0` (`IpP3Forms.lean`): the run hoists `block_size` and the buffers' addresses into the
frame; the items are the level's start items (`IpPair` with `j = 0`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR w_ult w_add pa pe pn0 pnn pfl)

set_option maxRecDepth 8000

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

/-- `decimal_step / buffer_size` as the run computes it. -/
def eqB : Sym := .bin .divu (.init 0 112 8) (.bin .sub (.init 0 64 8) (.init 0 72 8))
/-- `24·x` as the run computes it. -/
def eqI24 (x : Sym) : Sym := .bin .sub (.bin .sll x (.lit 5)) (.bin .sll x (.lit 3))

/-- The run's stores (newest first). -/
def qW : List Write :=
  [⟨0, 32, 8, .bin .add (.init 0 240 8) (eqI24 (.init 0 96 8))⟩,
    ⟨0, 80, 8, .bin .add (.init 0 240 8) (eqI24 (.init 0 96 8))⟩,
    ⟨0, 64, 8, eqI24 (.bin .add eqB (.lit 1))⟩, ⟨0, 312, 8, .bin .add eqB (.lit 1)⟩,
    ⟨0, 280, 8, .bin .or (.bin .sltu (.lit 0) (.bin .xor (.init 0 88 8) (.init 0 96 8))) (.bin .sltu eqB (.lit 512))⟩,
    ⟨0, 200, 8, eqB⟩, ⟨0, 16, 8, .bin .add (.init 0 240 8) (eqI24 (.init 0 72 8))⟩,
    ⟨0, 160, 8, .bin .add (.var 27) (eqI24 (.init 0 96 8))⟩]

theorem q_or1 (c d : Bool) (h : c = true ∨ d = true) :
    ((if c then (1 : Word) else 0) ||| (if d then (1 : Word) else 0)) = w 1 := by
  cases c <;> cases d <;> simp at h <;> decide

theorem q_xor_pos {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hab : a ≠ b) :
    (BitVec.ofNat 64 0).ult (w a ^^^ w b) = true := by
  have hne : w a ^^^ w b ≠ 0#64 := by
    intro h
    have h2 : w a = w b := by
      have := congrArg (· ^^^ w b) h
      simpa [BitVec.xor_assoc] using this
    have := congrArg BitVec.toNat h2
    rw [C10553.w_toNat ha, C10553.w_toNat hb] at this; exact hab this
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
  rcases Nat.eq_zero_or_pos (w a ^^^ w b).toNat with h | h
  · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hne
  · simpa using h

section
variable {m mh m' : Machine} {g D s : Nat} {ss : SState}

/-- The sizes of the level the run's values need. -/
theorem q_sizes (hlv : LvOk m g D) (hL5 : 512 ≤ lS m D g) (hsq : IsSqrt (lS m D g) s) (hl28 : len m < 2 ^ 28) :
    0 < iB m D g s ∧ iB m D g s ≤ iF m D g s ∧ iF m D g s ≤ lS m D g ∧ lS m D g ≤ len m ∧
      lS m D g / iB m D g s < s ∧ s ≤ lS m D g := by
  have h21 := sqrt_ge hsq hL5
  have hlb := (C10553.lS_bounds hlv).2
  have hFL : iF m D g s ≤ lS m D g := ipFind_le hsq hL5
  have hBF : iB m D g s ≤ iF m D g s := ipBuf_le_find
  have hBdef : iB m D g s = lS m D g / s + 1 := rfl
  have hss : s ≤ lS m D g := Nat.le_trans (Nat.le_mul_self s) hsq.1
  have hpos : 0 < iB m D g s := Nat.succ_pos _
  have hdiv : lS m D g / iB m D g s < s := by
    rw [Nat.div_lt_iff_lt_mul hpos, hBdef, Nat.mul_add, Nat.mul_one, Nat.mul_comm]
    exact Nat.lt_div_mul_add (by omega)
  exact ⟨hpos, hBF, hFL, Nat.le_of_lt hlb, hdiv, hss⟩

/-- The run's stored values. -/
theorem q_evals (hsl : SlotsAre mh (frame cfg m) (P2.slots m g D s 1 .pn)) (hlv : LvOk m g D)
    (hL5 : 512 ≤ lS m D g) (hsq : IsSqrt (lS m D g) s) (hl28 : len m < 2 ^ 28)
    (h27 : mh.reg (Fin.ofNat 32 27) = ptr m) :
    eqB.eval (envF cfg m mh) = w (lS m D g / iB m D g s) ∧
    (Sym.bin .add eqB (.lit 1)).eval (envF cfg m mh) = w (ipBlk (lS m D g) s) ∧
    (eqI24 (.bin .add eqB (.lit 1))).eval (envF cfg m mh) = w (24 * ipBlk (lS m D g) s) ∧
    (Sym.bin .add (.init 0 240 8) (eqI24 (.init 0 96 8))).eval (envF cfg m mh) = ip m (b2s m g D s) + w 11 ∧
    (Sym.bin .add (.init 0 240 8) (eqI24 (.init 0 72 8))).eval (envF cfg m mh) = ip m 0 + w 11 ∧
    (Sym.bin .add (.var 27) (eqI24 (.init 0 96 8))).eval (envF cfg m mh) = ip m (b2s m g D s) ∧
    (Sym.bin .or (.bin .sltu (.lit 0) (.bin .xor (.init 0 88 8) (.init 0 96 8))) (.bin .sltu eqB (.lit 512))).eval
      (envF cfg m mh) = w 1 := by
  obtain ⟨hpos, hBF, hFL, hLn, hdiv, hss⟩ := q_sizes hlv hL5 hsq hl28
  have s112 := lvSlot hsl (off := 112) (v := w (lS m D g)) (by simp [P2.slots, i3P, i3D, i1B])
  have s64 := lvSlot hsl (off := 64) (v := w (iB m D g s)) (by simp [P2.slots, i3P, i3D])
  have s72 := lvSlot hsl (off := 72) (v := w 0) (by simp [P2.slots, i3P, i3D])
  have s88 := lvSlot hsl (off := 88) (v := w (b2e m g D s)) (by simp [P2.slots, i3P])
  have s96 := lvSlot hsl (off := 96) (v := w (b2s m g D s)) (by simp [P2.slots, i3P])
  have s240 := lvSlot hsl (off := 240) (v := ptr m + w 11) (by simp [P2.slots, i3P, i3D, i1B, Lv.slots, lvBase])
  have hBne : w (iB m D g s) ≠ 0 := w_ne0 (by omega) hpos
  have hb2 : b2s m g D s ≤ iB m D g s := by unfold b2s; split <;> omega
  have vB : eqB.eval (envF cfg m mh) = w (lS m D g / iB m D g s) := by
    simp only [eqB, Sym.eval_bin, BinOp.eval, s112, s64, s72, BitVec.sub_zero, if_neg hBne]
    exact wdivN (by omega) (by omega)
  have vB1 : (Sym.bin .add eqB (.lit 1)).eval (envF cfg m mh) = w (ipBlk (lS m D g) s) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, vB]
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]; rfl
  refine ⟨vB, vB1, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [eqI24, Sym.eval_bin, Sym.eval_lit, BinOp.eval] at vB1 ⊢
    rw [vB1, r5_ix24 (by rw [show ipBlk (lS m D g) s = lS m D g / iB m D g s + 1 from rfl]; omega)]
  · simp only [eqI24, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s240, s96]
    rw [r5_ix24 (by omega)]; exact r5_ip (by omega)
  · simp only [eqI24, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s240, s72]
    rw [r5_ix24 (by omega)]; exact r5_ip (by omega)
  · simp only [eqI24, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh 27 (by decide),
      h27, s96]
    rw [r5_ix24 (by omega)]
  · simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s88, s96, vB]
    apply q_or1
    by_cases hs5 : s ≤ 512
    · right
      rw [show (BitVec.ofNat 64 512 : Word) = w 512 from rfl, w_ult (by omega) (by omega)]
      simp only [decide_eq_true_eq]; omega
    · left
      have hF2 : iF m D g s = 2 * iB m D g s := by simp [iF, iB, ipFind, hs5]
      simp only [b2s, b2e, if_neg hs5]
      exact q_xor_pos (by omega) (by omega) (by omega)

theorem q_slots (hm : Match (envF cfg m mh) ss m') (hr : ss.regions.length = 1) (hw : ss.mem = qW)
    (hsl : SlotsAre mh (frame cfg m) (P2.slots m g D s 1 .pn)) (hlv : LvOk m g D)
    (hL5 : 512 ≤ lS m D g) (hsq : IsSqrt (lS m D g) s) (hl28 : len m < 2 ^ 28)
    (h27 : mh.reg (Fin.ofNat 32 27) = ptr m) :
    SlotsAre m' (frame cfg m) (ip3S m g D s) := by
  obtain ⟨vB, vB1, v64, v32, v16, v160, v280⟩ := q_evals hsl hlv hL5 hsq hl28 h27
  have hr0 : 0 < ss.regions.length := by omega
  have hsl0 : SlotsAre mh (frame cfg m) ((((i1B m g D ++ [(64, w (iB m D g s)), (72, w 0)]) ++ ipPull m g D s) ++
      [(88, w (b2e m g D s)), (96, w (b2s m g D s))]) ++ [(80, w (1 - 1))]) := hsl
  have k1 : SlotsAre m' (frame cfg m) (i1B m g D) :=
    lvSlotsKeep hm hr0 (by rw [hw]; try rfl) hsl0.left.left.left.left
  have kp : SlotsAre m' (frame cfg m) (ipPull m g D s) :=
    lvSlotsKeep hm hr0 (by rw [hw]; try rfl) hsl0.left.left.right
  have h72 := hsl0.left.left.left.right.2.1
  have h88 := hsl0.left.right.1
  have h96 := hsl0.left.right.2.1
  exact SlotsAre.append (SlotsAre.append (SlotsAre.append k1
      ⟨lvU64Val hm hr0 (by rw [hw]; try rfl) (by decide) v64, lvU64Keep hm hr0 (by rw [hw]; try rfl) h72, trivial⟩) kp)
    ⟨lvU64Keep hm hr0 (by rw [hw]; try rfl) h88, lvU64Keep hm hr0 (by rw [hw]; try rfl) h96,
      lvU64Val hm hr0 (by rw [hw]; try rfl) (by decide) v16, lvU64Val hm hr0 (by rw [hw]; try rfl) (by decide) v32,
      lvU64Val hm hr0 (by rw [hw]; try rfl) (by decide) v32, lvU64Val hm hr0 (by rw [hw]; try rfl) (by decide) v160,
      lvU64Val hm hr0 (by rw [hw]; try rfl) (by decide) vB, lvU64Val hm hr0 (by rw [hw]; try rfl) (by decide) v280,
      lvU64Val hm hr0 (by rw [hw]; try rfl) (by decide) vB1, trivial⟩

end

set_option maxHeartbeats 400000 in
theorem B9057.leaf_35b4_1 : LeafGoal B9057.plan B9057.plan.cuts[302]! (B9057.plan.leaves addr% B9057 + 0x35b4)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i3F_iff.mp hA
  obtain ⟨hL5, hsq, ha⟩ := hL
  have hl28 := lvLen hpre
  have hB := bI1_112 hsl (by simp [P2.slots, i3P, i3D, i1B]) hlv hl28
  have s80 : (Sym.init 0 80 8).eval (envF cfg m mh) = w (1 - a) := lvSlot hsl (by simp [P2.slots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s80] at hc0
  obtain rfl : a = 1 := by
    rcases (show a = 0 ∨ a = 1 by omega) with h | h
    · subst h; exact absurd hc0 (by decide)
    · exact h
  have u80 : MergeInPlace.u64 mh (frame cfg m) 80 = 0 := by
    rw [MergeInPlace.u64_frame (v := w (1 - 1)) (hsl.get (by simp [P2.slots]))]; rfl
  have s120 := lvSlot hsl (off := 120) (v := w D) (by simp [P2.slots, i3P, i3D, i1B, Lv.slots, lvBase])
  simp only [P2.regs, RegsAre] at hr
  obtain ⟨r24, r27, -⟩ := hr
  refine ⟨by simp, by dsimp only; unfold bPn; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := q_slots hm' rfl rfl hsl hlv hL5 hsq hl28 r27
  obtain ⟨Gc, hM, hS⟩ := hP
  have hD0 : 0 < D := hlv.1
  have g1 : m'.reg (Fin.ofNat 32 1) = w (pa m D g 0) := by
    rd hm' 1; simp [pa, lv, decAt_zero]; rfl
  have g11 : m'.reg (Fin.ofNat 32 11) = w (pn0 m D g 0) := by
    rd hm' 11; simp [pn0, numAt]; rfl
  have g15 : m'.reg (Fin.ofNat 32 15) = w D := by rd hm' 15; exact s120
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27
  have g1' : m'.reg 1 = 0#64 := ZesuExec.Fn.Rotate.reg_at hm' 1
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ih9F_iff.mpr ⟨g, D, 0, s, hpre, he, hst.1, hlv, ⟨hL5, hsq, by omega⟩,
      (by rw [IpH9.slots, List.append_nil]; exact hsl'),
      ⟨Gc, Gc, hM, ⟨hM.1, rfl, List.Perm.refl _, fun h => (Nat.lt_irrefl 0 h).elim,
        fun i h1 h2 => (Nat.lt_irrefl 0 (Nat.lt_trans h1 h2)).elim, fun i _ h => hM.2 i h⟩, hS.keep hst.2⟩,
      g1, g11, g15, g27, trivial⟩
  · unfold bPq bPn bI0
    rw [lvSlS hsl' (by simp [ip3S, i1B]) hlv hl28, hB, u80, g1']
    simp only [BitVec.toNat_zero, Nat.sub_zero]
    omega

/-! ## The pair loop's head (`B9057+0x4a00`): infeasible leaves -/

/-- `pull[0].to = 0 < from = F - 1`: the arms with `to ≥ from` are infeasible (arithmetic). -/
theorem q_head_tofrom {pc : Nat} {m mh : Machine} (hA : (ih9F pc .head).A m mh)
    (h : (SBool.geu (Sym.init 0 12688 8) (Sym.init 0 12680 8)).eval (envF cfg m mh) = true) : False := by
  obtain ⟨g, D, j, s, hpre, -, -, hlv, ⟨hL5, hsq, -⟩, hsl, -, -⟩ := ih9F_iff.mp hA
  obtain ⟨h21, hB2, h2B, hFdef, hBF, hFL, hLn, hl28, hss⟩ := i2_sizes hpre hlv hL5 hsq
  have s0 := lvSlot hsl (off := 12680) (v := w (iF m D g s - 1)) (by simp [ip3S, ipPull, IpH9.slots])
  have s1 := lvSlot hsl (off := 12688) (v := w 0) (by simp [ip3S, ipPull, IpH9.slots])
  simp only [SBool.eval, s0, s1] at h
  rw [w_ult (by omega) (by omega)] at h
  simp at h; omega

/-- `A` is not used up by the buffer: `F < decimal_step ≤ |A|` (arithmetic). -/
theorem q_head_Aempty {pc : Nat} {m mh : Machine} (hA : (ih9F pc .head).A m mh)
    (h : (SBool.eq (.bin .add (.bin .add (.var 1) (.init 0 112 8))
      (.bin .xor (.bin .sltu (.bin .add (.var 11) (.init 0 128 8)) (.var 15)) (.lit 1)))
      (.bin .add (.init 0 12696 8) (.var 1))).eval (envF cfg m mh) = true) : False := by
  obtain ⟨g, D, j, s, hpre, -, -, hlv, ⟨hL5, hsq, -⟩, hsl, -, -⟩ := ih9F_iff.mp hA
  obtain ⟨h21, hB2, h2B, hFdef, hBF, hFL, hLn, hl28, hss⟩ := i2_sizes hpre hlv hL5 hsq
  have hd := div_sqrt_le hsq (by omega)
  have hmul : 22 * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
  have hsq1 := hsq.1
  have hBdef : iB m D g s = lS m D g / s + 1 := rfl
  have hFlt : iF m D g s < lS m D g := by rw [hFdef]; split <;> omega
  have s112 := lvSlot hsl (off := 112) (v := w (lS m D g)) (by simp [ip3S, i1B, IpH9.slots])
  have s12696 := lvSlot hsl (off := 12696) (v := w (iF m D g s)) (by simp [ip3S, ipPull, IpH9.slots])
  have key : ∀ k : Word, k.toNat ≤ 1 → ∀ x : Word, x + w (lS m D g) + k = w (iF m D g s) + x → False := by
    intro k hk x hx
    have := congrArg BitVec.toNat hx
    simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat] at this
    have := x.isLt
    omega
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, s112, s12696, beq_iff_eq] at h
  split at h
  · exact key _ (by decide) _ h
  · exact key _ (by decide) _ h

theorem B9057.leaf_4a00_1 : LeafGoal B9057.plan B9057.plan.cuts[314]! (B9057.plan.leaves addr% B9057 + 0x4a00)[1]! := by
  -- infeasible (arithmetic): `pull[0].to ≥ pull[0].from`
  leaf_intro
  intro m mh hA hc
  exact (q_head_tofrom hA (hc _ (List.mem_cons_of_mem _ List.mem_cons_self))).elim

theorem B9057.leaf_4a00_2 : LeafGoal B9057.plan B9057.plan.cuts[314]! (B9057.plan.leaves addr% B9057 + 0x4a00)[2]! := by
  -- infeasible (arithmetic): `pull[0].to ≥ pull[0].from`
  leaf_intro
  intro m mh hA hc
  exact (q_head_tofrom hA (hc _ (List.mem_cons_of_mem _ List.mem_cons_self))).elim

theorem B9057.leaf_4a00_3 : LeafGoal B9057.plan B9057.plan.cuts[314]! (B9057.plan.leaves addr% B9057 + 0x4a00)[3]! := by
  -- infeasible (arithmetic): `pull[0].to ≥ pull[0].from`
  leaf_intro
  intro m mh hA hc
  exact (q_head_tofrom hA (hc _ (List.mem_cons_of_mem _ List.mem_cons_self))).elim

theorem B9057.leaf_4a00_4 : LeafGoal B9057.plan B9057.plan.cuts[314]! (B9057.plan.leaves addr% B9057 + 0x4a00)[4]! := by
  -- infeasible (arithmetic): `A.start + pull[0].count = A.end`, but `F < decimal_step`
  leaf_intro
  intro m mh hA hc
  exact (q_head_Aempty hA (hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).elim

/-! ## A pair done (`B9057+0x49bc`) → the next pair's head (`B9057+0x4a00`) -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_49bc_0 : LeafGoal B9057.plan B9057.plan.cuts[315]! (B9057.plan.leaves addr% B9057 + 0x49bc)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, hpre, hpc, hcom, hlv, hip, hsl, hit, hr⟩ := ih9F_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨hab, hbe, hel, -⟩ := C10553.pair_bounds hlv hip.2.2
  simp only [IpH9.regs, RegsAre] at hr
  obtain ⟨r1, r27, -⟩ := hr
  have hD := hlv.1
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; omega
  have hnn : pnn m D g j < 2 * D := by
    have := numAt_lt (R := C10553.sR m D) hD ((2 * j + 1) * g); have := numAt_lt (R := C10553.sR m D) hD g
    simp only [pnn, lR] at *; omega
  have s104 := lvSlot hsl (off := 104) (v := w (len m)) (by simp [ip3S, i1B, Lv.slots, lvBase, IpH9.slots])
  have s120 := lvSlot hsl (off := 120) (v := w D) (by simp [ip3S, i1B, Lv.slots, lvBase, IpH9.slots])
  have s232 := lvSlot hsl (off := 232) (v := w (pnn m D g j)) (by simp [IpH9.slots])
  have s216 := lvSlot hsl (off := 216) (v := pfl m D g j) (by simp [IpH9.slots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, envF_vars cfg m mh 1 (by decide), r1, s104] at hc0
  have hlt : pe m D g j < len m := by rw [w_ult (by omega) (by omega)] at hc0; simpa using hc0
  have hj' := C10553.pair_next hlv hlt
  have hS := lvSlS hsl (by simp [ip3S, i1B, IpH9.slots]) hlv hl28
  refine ⟨by simp, by dsimp only; unfold bPq; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (ip3S m g D s) := lvSlotsKeep hm' (by decide) (by rfl) hsl.left
  have g1 : m'.reg (Fin.ofNat 32 1) = w (pa m D g (j + 1)) := by
    rw [C10553.pa_succ]; exact (ZesuExec.Fn.Rotate.reg_at hm' 1).trans r1
  have g11 : m'.reg (Fin.ofNat 32 11) = w (pn0 m D g (j + 1)) := by
    rd hm' 11
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s232, s216, s120, pfl]
    rw [show (if pnn m D g j < D then (1 : Word) else 0) = w (if pnn m D g j < D then 1 else 0) by
      by_cases h : pnn m D g j < D <;> simp [h], w_add,
      C10553.w_subcarry _ (by omega) (by omega) (fun h => by omega), C10553.pn0_succ,
      (C10553.pair_succ (m := m) (g := g) (j := j) hD).2.2.2]
    by_cases h : pnn m D g j < D <;> simp only [h, if_true, if_false] <;> congr 1 <;> omega
  have g15 : m'.reg (Fin.ofNat 32 15) = w D := by rd hm' 15; exact s120
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27
  have g1' : m'.reg 1 = mh.reg 1 := ZesuExec.Fn.Rotate.reg_at hm' 1
  obtain ⟨G1, Gc, h1, h2, h3⟩ := hit
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ih9F_iff.mpr ⟨g, D, j + 1, s, hpre, he, hst.1, hlv, ⟨hip.1, hip.2.1, hj'⟩,
      (by rw [IpH9.slots, List.append_nil]; exact hsl'), ⟨G1, Gc, h1, h2, h3.keep hst.2⟩, g1, g11, g15, g27,
      trivial⟩
  · unfold bPq bI0
    rw [lvSlS hsl' (by simp [ip3S, i1B]) hlv hl28, hS, g1']
    omega

end ZesuExec.Fn.SortBlock.C9057
