import ZesuExec.Fn.SortBlock.C9057.Ip1Leaves7
import ZesuExec.Fn.SortBlock.C9057.PwLeaves4

/-!
# `sort.block.block__anon_9057`: the rotation's reversal loops (S28, P2; plan 311, 313)

`B9057+0x3ccc` and `B9057+0x3e80` (`SSw`): one pair of `[F - a, F)` exchanged per iteration (`swStep`,
`swG_revAt`), back to the loop or, with all `a / 2` pairs done, on to `B9057+0x3e18` (the second
reversal done) or `B9057+0x362c` (the third: two full reversals, the items as they were, `r5_rev2`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs revAt revAt_full rev)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR)

set_option maxRecDepth 8000

/-- Two full reversals of the same range: the identity. -/
theorem r5_rev2 (lo L : Nat) (G : Nat → Nat → Byte) : revAt lo L (L / 2) 0 (revAt lo L (L / 2) 0 G) = G := by
  rw [revAt_full, revAt_full]; funext e o; simp only [rev]
  by_cases h : lo ≤ e ∧ e < lo + L
  · rw [if_pos h, if_pos (by omega)]; congr 1; omega
  · rw [if_neg h, if_neg h]

/-- The facts of a reversal loop's cut. -/
theorem rl_bounds {m : Machine} {g D s a : Nat} (hpre : Pre cfg m) (hlv : LvOk m g D) (hL5 : 512 ≤ lS m D g)
    (hsq : IsSqrt (lS m D g) s) : iF m D g s < 2 ^ 16 ∧ len m < 2 ^ 28 ∧ iF m D g s ≤ len m := by
  have hFL : iF m D g s ≤ lS m D g := ipFind_le hsq hL5
  have hLn := (C10553.lS_bounds hlv).2
  exact ⟨iF_lt hlv hL5 hsq (lvLen hpre), lvLen hpre, by omega⟩

/-! ## The second reversal's loop (`B9057+0x3ccc`, `SSw 15 11 16 23`) -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_3ccc_0 : LeafGoal B9057.plan B9057.plan.cuts[311]! (B9057.plan.leaves addr% B9057 + 0x3ccc)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, t, hpre, hpc, hcom, hlv, hL, hsl, ⟨Gc, hi, hs⟩, hr⟩ := i5F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, ht⟩ := hL
  obtain ⟨hF16, hl28, hFl⟩ := rl_bounds (a := a) hpre hlv hL5 hsq
  simp only [P5.regs, RegsAre] at hr
  obtain ⟨r13, r14, r15, r16, r17, -⟩ := hr
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_ptr, swVars, swBase1, r16, r17] at hc0
  rw [pSubC, ip, pAddInt (y := 24 * (iF m D g s - a + t) + 47) (by omega), ip, add_w_add,
    pNe (by omega) (by omega)] at hc0
  have hS := bRb_val hsl hlv hl28 hF16 (by omega)
  have hw := ipDiff24 m (c := 23) (show iF m D g s - a + t ≤ iF m D g s - a + a / 2 by omega) (by omega)
  refine ⟨by simp, by dsimp only; unfold bRo; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := iF m D g s - 1 - t) (y := iF m D g s - a + t) (by rw [r15]; exact pSubC _ _)
    (by rw [r16]; exact pSubC _ _) (by omega) (by omega) (by omega) hs
  rw [swG_revAt Gc (by omega) (.inr ⟨by omega, by omega⟩)] at hs'
  have hsl' := slots_frame hfk (by simp [i5S, P3.slots, i3L, i3P, i3D, i1B, Lv.slots, lvBase, ipPull]) hsl
  have g16 : m'.reg (Fin.ofNat 32 16) = ip m (iF m D g s - a + (t + 1)) + w 23 := by
    rw [Rotate.reg_at hm' 16]; show (Sym.ptr 1 47).eval _ = _
    rw [Sym.eval_ptr, swBase1, r16, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have g15 : m'.reg (Fin.ofNat 32 15) = ip m (iF m D g s - 1 - (t + 1)) + w 11 := by
    rw [Rotate.reg_at hm' 15]; show (Sym.ptr 0 (-13)).eval _ = _
    rw [Sym.eval_ptr, swBase0, r15, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have g13 := (Rotate.reg_at hm' 13).trans r13
  have g14 := (Rotate.reg_at hm' 14).trans r14
  have g17 := (Rotate.reg_at hm' 17).trans r17
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i5F_iff.mpr ⟨g, D, s, a, t + 1, hpre, he, hcom', hlv, ⟨hL5, hsq, ha1, haF, by omega⟩, hsl',
      ⟨Gc, hi, hs'⟩, g13, g14, g15, g16, g17, trivial⟩
  · have hw' := ipDiff24 m (c := 23) (show iF m D g s - a + (t + 1) ≤ iF m D g s - a + a / 2 by omega)
      (by omega)
    unfold bRo
    rw [bRb_val hsl' hlv hl28 hF16 (by omega), hS, g17, g16, r17, r16, hw, hw']
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_3ccc_1 : LeafGoal B9057.plan B9057.plan.cuts[311]! (B9057.plan.leaves addr% B9057 + 0x3ccc)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, t, hpre, hpc, hcom, hlv, hL, hsl, ⟨Gc, hi, hs⟩, hr⟩ := i5F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, ht⟩ := hL
  obtain ⟨hF16, hl28, hFl⟩ := rl_bounds (a := a) hpre hlv hL5 hsq
  simp only [P5.regs, RegsAre] at hr
  obtain ⟨r13, r14, r15, r16, r17, -⟩ := hr
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_ptr, swVars, swBase1, r16, r17] at hc0
  rw [pSubC, ip, pAddInt (y := 24 * (iF m D g s - a + t) + 47) (by omega), ip, add_w_add,
    pBeq (by omega) (by omega)] at hc0
  have hS := bRb_val hsl hlv hl28 hF16 (by omega)
  have hw := ipDiff24 m (c := 23) (show iF m D g s - a + t ≤ iF m D g s - a + a / 2 by omega) (by omega)
  refine ⟨by simp, by dsimp only; unfold bRo; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := iF m D g s - 1 - t) (y := iF m D g s - a + t) (by rw [r15]; exact pSubC _ _)
    (by rw [r16]; exact pSubC _ _) (by omega) (by omega) (by omega) hs
  rw [swG_revAt Gc (by omega) (.inr ⟨by omega, by omega⟩), show t + 1 = a / 2 by omega] at hs'
  have hsl' := slots_frame hfk (by simp [i5S, P3.slots, i3L, i3P, i3D, i1B, Lv.slots, lvBase, ipPull]) hsl
  have g13 := (Rotate.reg_at hm' 13).trans r13
  have g14 := (Rotate.reg_at hm' 14).trans r14
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i5F_iff.mpr ⟨g, D, s, a, 0, hpre, he, hcom', hlv, ⟨hL5, hsq, ha1, haF⟩, hsl',
      ⟨Gc, hi, hs'⟩, g13, g14, trivial⟩
  · unfold bRs bRo
    rw [bRb_val hsl' hlv hl28 hF16 (by omega), hS, r17, r16, hw]
    omega

/-! ## The third reversal's loop (`B9057+0x3e80`, `SSw 11 11 10 23`) -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_3e80_0 : LeafGoal B9057.plan B9057.plan.cuts[313]! (B9057.plan.leaves addr% B9057 + 0x3e80)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, t, hpre, hpc, hcom, hlv, hL, hsl, ⟨Gc, hi, hs⟩, hr⟩ := i5F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, ht⟩ := hL
  obtain ⟨hF16, hl28, hFl⟩ := rl_bounds (a := a) hpre hlv hL5 hsq
  simp only [P5.regs, RegsAre] at hr
  obtain ⟨r10, r11, r12, -⟩ := hr
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_ptr, swVars, swBase1, r10, r12] at hc0
  rw [pSubC, ip, pAddInt (y := 24 * (iF m D g s - a + t) + 47) (by omega), ip, add_w_add,
    pNe (by omega) (by omega)] at hc0
  have hS := bRb_val hsl hlv hl28 hF16 (by omega)
  have hw := ipDiff24 m (c := 23) (show iF m D g s - a + t ≤ iF m D g s - a + a / 2 by omega) (by omega)
  refine ⟨by simp, by dsimp only; unfold bRt; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := iF m D g s - 1 - t) (y := iF m D g s - a + t) (by rw [r11]; exact pSubC _ _)
    (by rw [r10]; exact pSubC _ _) (by omega) (by omega) (by omega) hs
  rw [swG_revAt _ (by omega) (.inr ⟨by omega, by omega⟩)] at hs'
  have hsl' := slots_frame hfk (by simp [i5S, P3.slots, i3L, i3P, i3D, i1B, Lv.slots, lvBase, ipPull]) hsl
  have g10 : m'.reg (Fin.ofNat 32 10) = ip m (iF m D g s - a + (t + 1)) + w 23 := by
    rw [Rotate.reg_at hm' 10]; show (Sym.ptr 1 47).eval _ = _
    rw [Sym.eval_ptr, swBase1, r10, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (iF m D g s - 1 - (t + 1)) + w 11 := by
    rw [Rotate.reg_at hm' 11]; show (Sym.ptr 0 (-13)).eval _ = _
    rw [Sym.eval_ptr, swBase0, r11, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have g12 := (Rotate.reg_at hm' 12).trans r12
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i5F_iff.mpr ⟨g, D, s, a, t + 1, hpre, he, hcom', hlv, ⟨hL5, hsq, ha1, haF, by omega⟩, hsl',
      ⟨Gc, hi, hs'⟩, g10, g11, g12, trivial⟩
  · have hw' := ipDiff24 m (c := 23) (show iF m D g s - a + (t + 1) ≤ iF m D g s - a + a / 2 by omega)
      (by omega)
    unfold bRt
    rw [bRb_val hsl' hlv hl28 hF16 (by omega), hS, g12, g10, r12, r10, hw, hw']
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_3e80_1 : LeafGoal B9057.plan B9057.plan.cuts[313]! (B9057.plan.leaves addr% B9057 + 0x3e80)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, t, hpre, hpc, hcom, hlv, hL, hsl, ⟨Gc, hi, hs⟩, hr⟩ := i5F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, ht⟩ := hL
  obtain ⟨hF16, hl28, hFl⟩ := rl_bounds (a := a) hpre hlv hL5 hsq
  simp only [P5.regs, RegsAre] at hr
  obtain ⟨r10, r11, r12, -⟩ := hr
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_ptr, swVars, swBase1, r10, r12] at hc0
  rw [pSubC, ip, pAddInt (y := 24 * (iF m D g s - a + t) + 47) (by omega), ip, add_w_add,
    pBeq (by omega) (by omega)] at hc0
  have hS := bRb_val hsl hlv hl28 hF16 (by omega)
  have hw := ipDiff24 m (c := 23) (show iF m D g s - a + t ≤ iF m D g s - a + a / 2 by omega) (by omega)
  refine ⟨by simp, by dsimp only; unfold bRt; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := iF m D g s - 1 - t) (y := iF m D g s - a + t) (by rw [r11]; exact pSubC _ _)
    (by rw [r10]; exact pSubC _ _) (by omega) (by omega) (by omega) hs
  rw [swG_revAt _ (by omega) (.inr ⟨by omega, by omega⟩), show t + 1 = a / 2 by omega, r5_rev2] at hs'
  have hsl' := slots_frame hfk (by simp [i5S, P3.slots, i3L, i3P, i3D, i1B, Lv.slots, lvBase, ipPull]) hsl
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i4F_iff.mpr ⟨g, D, s, a, hpre, he, hcom', hlv, ⟨hL5, hsq, ha1, haF⟩, hsl'.left, ⟨Gc, hi, hs'⟩,
      trivial⟩
  · show bRb m m' + 50 ≤ _
    unfold bRt
    rw [bRb_val hsl' hlv hl28 hF16 (by omega), hS, r12, r10, hw]
    omega

end ZesuExec.Fn.SortBlock.C9057
