import ZesuExec.Fn.SortBlock.C9057.IpS5LeavesE

/-!
# `sort.block.block__anon_9057`: the reversal heads (S33; plan 390)

`B9057+0x7f2c` (`(idx-bS)/2 = 0` → the step's end, else the
third loop). A reversal of fewer than two elements is the identity (`rev_short`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs revAt rev revAt_full rev_short revAt_zero)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR sS sR w_ult w_add)

set_option maxRecDepth 8000

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7f2c_0 : LeafGoal B9057.plan B9057.plan.cuts[390]! (B9057.plan.leaves addr% B9057 + 0x7f2c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, hs⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have hbF := hrd.2.2
  have hE' := sE_toNat hlv hl28 hrd.1
  have hr' := hr
  simp only [S5.regs, RegsAre] at hr'
  have v := envF_vars cfg m mh
  obtain ⟨r14, r23, -⟩ := hr'
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 14 (by decide), r14,
    w_srl1 (show c - a < 2 ^ 64 by omega), beq_iff_eq] at c1
  have h0 : (c - a) / 2 = 0 := (w_eq_zero9 (by omega)).mp c1
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hsl' := SlotsAre.same hall hsl
  have g23 := (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s5F_iff.mpr ⟨g, D, s, a, b, c, d, hpre, he, hst.1, hlv, hok, hsl',
      ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, ?_⟩, g23, trivial⟩
    show ItIs9 m m' (rev a (c - a) _)
    rw [rev_short _ h0]; exact hs.keep fun _ _ _ _ => hall _
  · simp only [bS5, bRo5, h3r]
    simp only [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28, sE_of hsl', sE_of hsl, hE',
      sl9_of hsl' (off := 384) (v := 2 * b) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 384) (v := 2 * b) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 328) (v := a + b) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 376) (v := a) (by simp [S5.slots]) (by omega),
      rg9_of g23 (by omega), rg9_of r23 (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7f2c_1 : LeafGoal B9057.plan B9057.plan.cuts[390]! (B9057.plan.leaves addr% B9057 + 0x7f2c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, hs⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have hbF := hrd.2.2
  have hE' := sE_toNat hlv hl28 hrd.1
  have hr' := hr
  simp only [S5.regs, RegsAre] at hr'
  have v := envF_vars cfg m mh
  obtain ⟨r14, r23, -⟩ := hr'
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 14 (by decide), r14,
    w_srl1 (show c - a < 2 ^ 64 by omega), bne_iff_ne, ne_eq] at c1
  have h1 : 1 ≤ (c - a) / 2 := by
    rcases Nat.eq_zero_or_pos ((c - a) / 2) with h | h
    · exact absurd (by rw [h]) c1
    · exact h
  have s240 : (Sym.init 0 240 8).eval (envF cfg m mh) = ptr m + w 11 := lvSlot hsl (by simp [s5B, i1B, Lv.slots, lvBase])
  have s224 : (Sym.init 0 224 8).eval (envF cfg m mh) = pmk m 12 := lvSlot hsl (by simp [s5B, i1B, Lv.slots, lvBase])
  have s368 : (Sym.init 0 368 8).eval (envF cfg m mh) = w (24 * a) := lvSlot hsl (by simp [S5.slots])
  have s344 : (Sym.init 0 344 8).eval (envF cfg m mh) = w (8 * c) := lvSlot hsl (by simp [S5.slots])
  have s336 : (Sym.init 0 336 8).eval (envF cfg m mh) = w (32 * c) := lvSlot hsl (by simp [S5.slots])
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hsl' := SlotsAre.same hall hsl
  have g23 := (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23
  have g10 : m'.reg (Fin.ofNat 32 10) = ip m (a + 0) + w 11 := by
    rd hm' 10
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, s240, s368, ip, w, Nat.add_zero]
    bv_omega
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (c - 1 - 0) + w 12 := by
    rd hm' 11
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, s224, s344, s336, ip, pmk, w, Nat.sub_zero]
    bv_omega
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (a + (c - a) / 2) + w 11 := by
    rd hm' 12
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 14 (by decide), r14, s240, s368,
      w_srl1 (show c - a < 2 ^ 64 by omega), ix24_eval]
    rw [w24n (by omega)]; simp only [ip, w]; bv_omega
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s5F_iff.mpr ⟨g, D, s, a, b, c, 0, hpre, he, hst.1, hlv, hok, hsl',
      ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, ?_, by omega⟩, g10, g11, g12, g23, trivial⟩
    rw [revAt_zero]; exact hs.keep fun _ _ _ _ => hall _
  · simp only [bS5, bRo5, h3r]
    simp only [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28, sE_of hsl', sE_of hsl, hE',
      sl9_of hsl' (off := 384) (v := 2 * b) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 384) (v := 2 * b) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 328) (v := a + b) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 376) (v := a) (by simp [S5.slots]) (by omega),
      rg9_of g23 (by omega), rg9_of r23 (by omega),
      rg9_ip hpre g12 (by omega) (by omega), rg9_ip hpre g10 (by omega) (by omega)]
    omega


end ZesuExec.Fn.SortBlock.C9057
