import ZesuExec.Fn.SortBlock.C9057.QwLeaves1

/-!
# `sort.block.block__anon_9057`: the leaves of the quad ends `B9057+0x1ab8` and `B9057+0x24b0`

Each: leaf 0 to the next quad's head (`e < len`), leaves 1, 2 to the 4-way exit (`e ≥ len`;
`2·numerator_step ≥ D` or `< D`). `C9057/QwLeaves1.lean` has the lemmas.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR qv qn qf qs7 qfl QwOk)

set_option maxRecDepth 8000

/-- Budget facts of a quad end: `decimal_step` from slot 112, `e` from a word. -/
theorem qwE_slS {m mh : Machine} {g D j : Nat} {L : List (Nat × Word)} (hlv : LvOk m g D)
    (hl : len m < 2 ^ 28) (hsl : SlotsAre mh (frame cfg m) (Qw.slots m g D j .qd ++ L)) :
    slS m mh = lS m D g :=
  lvSlS (qwE_qB hsl) (by simp [qB, pwS0]) hlv hl

theorem qwE_e {m mh : Machine} {r e : Nat} (h : mh.reg (Fin.ofNat 32 r) = w e) (he : e < 2 ^ 64) :
    iR r m mh = e := pwR h he

/-! ## `B9057+0x1ab8` (`qd`) -/

theorem B9057.leaf_1ab8_0 : LeafGoal B9057.plan B9057.plan.cuts[191]! (B9057.plan.leaves addr% B9057 + 0x1ab8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, hinv, hs⟩, hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  have hel := qwE_le hlv hq hj
  simp only [Qw.regs, RegsAre] at hr
  obtain ⟨r23, r25, -⟩ := hr
  have hsl0 : SlotsAre mh (frame cfg m) (Qw.slots m g D j .qd ++ []) := SlotsAre.append hsl trivial
  obtain ⟨s104, s112, s120, s128, s296, s360, s368⟩ := qwE_slots (L := []) hsl0
  have v23 : (Sym.var 23).eval (envF cfg m mh) = qfl m D g j := by
    rw [Sym.eval_var, envF_vars cfg m mh _ (by decide)]; exact r23
  have v25 : (Sym.var 25).eval (envF cfg m mh) = w (qv m D g j 4) := by
    rw [Sym.eval_var, envF_vars cfg m mh _ (by decide)]; exact r25
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, v25, s104] at hc0
  have hlt : qv m D g j 4 < len m := by
    rw [C10553.w_ult (by omega) (by omega)] at hc0; simpa using hc0
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl0
  have g25 : m'.reg (Fin.ofNat 32 25) = w (qv m D g j 4) := (Rotate.reg_at hm' 25).trans r25
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwH_tgt hpre he hcom' hlv hq hlt (qwE_qB hsl') hinv (hs.keep fun _ _ _ _ => hall _)
      ((Rotate.reg_at hm' 10).trans (qwN_sym hlv hl28 s360 v23 s120)) ((Rotate.reg_at hm' 22).trans s120)
      ((Rotate.reg_at hm' 24).trans s112) g25
  · unfold bQ bQh
    rw [qwE_slS hlv hl28 hsl0, qwE_slS hlv hl28 hsl', qwE_e (m := m) g25 (by omega), qwE_e (m := m) r25 (by omega)]
    simp only [prZ]
    omega

theorem B9057.leaf_1ab8_1 : LeafGoal B9057.plan B9057.plan.cuts[191]! (B9057.plan.leaves addr% B9057 + 0x1ab8)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, hinv, hs⟩, hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  have hel := qwE_le hlv hq hj
  simp only [Qw.regs, RegsAre] at hr
  obtain ⟨r23, r25, -⟩ := hr
  have hsl0 : SlotsAre mh (frame cfg m) (Qw.slots m g D j .qd ++ []) := SlotsAre.append hsl trivial
  obtain ⟨s104, s112, s120, s128, s296, s360, s368⟩ := qwE_slots (L := []) hsl0
  have v25 : (Sym.var 25).eval (envF cfg m mh) = w (qv m D g j 4) := by
    rw [Sym.eval_var, envF_vars cfg m mh _ (by decide)]; exact r25
  have hc0 := hc _ List.mem_cons_self
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, v25, s104] at hc0
  have hge : len m ≤ qv m D g j 4 := by
    rw [C10553.w_ult (by omega) (by omega)] at hc0; simpa using hc0
  simp only [SBool.eval, Bool.not_eq_true'] at hc1
  have hhi : D ≤ 2 * lR m D g := by have := (qwX_cond hlv hl28 s128 s120 hc1); simp at this; omega
  obtain ⟨w10, w128⟩ := (qwX_words hlv hl28 s128 s120 s296).1 hhi
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have g10 : m'.reg (Fin.ofNat 32 10) = w (lS m D (2 * g)) := (Rotate.reg_at hm' 10).trans w10
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwX_tgt hpre he hst.1 hlv hq hge
      (qwX_slots hm' (by decide) hsl0 (by rfl) (lvU64Val hm' (by decide) (off := 128) rfl (by decide) w128))
      hinv (hs.keep hst.2) g10 ((Rotate.reg_at hm' 18).trans s104) ((Rotate.reg_at hm' 22).trans s120)
  · have hlv2 := C10553.qwG_lvOk hlv hq
    unfold bQ bLx
    rw [qwE_slS hlv hl28 hsl0, show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, g10, lvToNat hlv2 hl28]
    have := C10553.log2_lS hlv
    have := lvLog2 hlv2 hl28
    simp only [prZ]
    omega

theorem B9057.leaf_1ab8_2 : LeafGoal B9057.plan B9057.plan.cuts[191]! (B9057.plan.leaves addr% B9057 + 0x1ab8)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, hinv, hs⟩, hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  have hel := qwE_le hlv hq hj
  simp only [Qw.regs, RegsAre] at hr
  obtain ⟨r23, r25, -⟩ := hr
  have hsl0 : SlotsAre mh (frame cfg m) (Qw.slots m g D j .qd ++ []) := SlotsAre.append hsl trivial
  obtain ⟨s104, s112, s120, s128, s296, s360, s368⟩ := qwE_slots (L := []) hsl0
  have v25 : (Sym.var 25).eval (envF cfg m mh) = w (qv m D g j 4) := by
    rw [Sym.eval_var, envF_vars cfg m mh _ (by decide)]; exact r25
  have hc0 := hc _ List.mem_cons_self
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, v25, s104] at hc0
  have hge : len m ≤ qv m D g j 4 := by
    rw [C10553.w_ult (by omega) (by omega)] at hc0; simpa using hc0
  simp only [SBool.eval] at hc1
  have hlo : 2 * lR m D g < D := (qwX_cond hlv hl28 s128 s120 hc1).1 rfl
  obtain ⟨w10, w128⟩ := (qwX_words hlv hl28 s128 s120 s296).2 hlo
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have g10 : m'.reg (Fin.ofNat 32 10) = w (lS m D (2 * g)) := (Rotate.reg_at hm' 10).trans w10
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwX_tgt hpre he hst.1 hlv hq hge
      (qwX_slots hm' (by decide) hsl0 (by rfl) (lvU64Val hm' (by decide) (off := 128) rfl (by decide) w128))
      hinv (hs.keep hst.2) g10 ((Rotate.reg_at hm' 18).trans s104) ((Rotate.reg_at hm' 22).trans s120)
  · have hlv2 := C10553.qwG_lvOk hlv hq
    unfold bQ bLx
    rw [qwE_slS hlv hl28 hsl0, show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, g10, lvToNat hlv2 hl28]
    have := C10553.log2_lS hlv
    have := lvLog2 hlv2 hl28
    simp only [prZ]
    omega

/-! ## `B9057+0x24b0` (`qdm`: `e` in slot 312, `len` in `s2`) -/

theorem qwM_e {m mh : Machine} {g D j : Nat}
    (hsl : SlotsAre mh (frame cfg m) (Qw.slots m g D j .qd ++ [(312, w (qv m D g j 4))]))
    (hel : qv m D g j 4 ≤ len m) (hl : len m < 2 ^ 28) :
    (Sym.init 0 312 8).eval (envF cfg m mh) = w (qv m D g j 4) ∧ iS 312 m mh = qv m D g j 4 := by
  refine ⟨lvSlot hsl (by simp), ?_⟩
  unfold iS
  rw [MergeInPlace.u64_frame (SlotsAre.get hsl (off := 312) (v := w (qv m D g j 4)) (by simp))]
  simp only [w, BitVec.toNat_ofNat]; omega

theorem B9057.leaf_24b0_0 : LeafGoal B9057.plan B9057.plan.cuts[221]! (B9057.plan.leaves addr% B9057 + 0x24b0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, hinv, hs⟩, hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  have hel := qwE_le hlv hq hj
  simp only [Qw.regs, RegsAre] at hr
  obtain ⟨r18, -⟩ := hr
  have hsl0 : SlotsAre mh (frame cfg m) (Qw.slots m g D j .qd ++ [(312, w (qv m D g j 4))]) := hsl
  obtain ⟨s104, s112, s120, s128, s296, s360, s368⟩ := qwE_slots hsl0
  obtain ⟨s312, he312⟩ := qwM_e hsl0 hel hl28
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, s312, Sym.eval_var, envF_vars cfg m mh 18 (by decide), r18] at hc0
  have hlt : qv m D g j 4 < len m := by
    rw [C10553.w_ult (by omega) (by omega)] at hc0; simpa using hc0
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl0
  have g25 : m'.reg (Fin.ofNat 32 25) = w (qv m D g j 4) := (Rotate.reg_at hm' 25).trans s312
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwH_tgt hpre he hcom' hlv hq hlt (qwE_qB hsl') hinv (hs.keep fun _ _ _ _ => hall _)
      ((Rotate.reg_at hm' 10).trans (qwN_sym hlv hl28 s360 s368 s120)) ((Rotate.reg_at hm' 22).trans s120)
      ((Rotate.reg_at hm' 24).trans s112) g25
  · unfold bQ bQh
    rw [qwE_slS hlv hl28 hsl0, qwE_slS hlv hl28 hsl', qwE_e (m := m) g25 (by omega), he312]
    simp only [prZ]
    omega

theorem B9057.leaf_24b0_1 : LeafGoal B9057.plan B9057.plan.cuts[221]! (B9057.plan.leaves addr% B9057 + 0x24b0)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, hinv, hs⟩, hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  have hel := qwE_le hlv hq hj
  simp only [Qw.regs, RegsAre] at hr
  obtain ⟨r18, -⟩ := hr
  have hsl0 : SlotsAre mh (frame cfg m) (Qw.slots m g D j .qd ++ [(312, w (qv m D g j 4))]) := hsl
  obtain ⟨s104, s112, s120, s128, s296, s360, s368⟩ := qwE_slots hsl0
  obtain ⟨s312, he312⟩ := qwM_e hsl0 hel hl28
  have hc0 := hc _ List.mem_cons_self
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, s312, Sym.eval_var, envF_vars cfg m mh 18 (by decide), r18] at hc0
  have hge : len m ≤ qv m D g j 4 := by
    rw [C10553.w_ult (by omega) (by omega)] at hc0; simpa using hc0
  simp only [SBool.eval, Bool.not_eq_true'] at hc1
  have hhi : D ≤ 2 * lR m D g := by have := (qwX_cond hlv hl28 s128 s120 hc1); simp at this; omega
  obtain ⟨w10, w128⟩ := (qwX_words hlv hl28 s128 s120 s296).1 hhi
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have g10 : m'.reg (Fin.ofNat 32 10) = w (lS m D (2 * g)) := (Rotate.reg_at hm' 10).trans w10
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwX_tgt hpre he hst.1 hlv hq hge
      (qwX_slots hm' (by decide) hsl0 (by rfl) (lvU64Val hm' (by decide) (off := 128) rfl (by decide) w128))
      hinv (hs.keep hst.2) g10 ((Rotate.reg_at hm' 18).trans r18) ((Rotate.reg_at hm' 22).trans s120)
  · have hlv2 := C10553.qwG_lvOk hlv hq
    unfold bQ bLx
    rw [qwE_slS hlv hl28 hsl0, show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, g10, lvToNat hlv2 hl28]
    have := C10553.log2_lS hlv
    have := lvLog2 hlv2 hl28
    simp only [prZ]
    omega

theorem B9057.leaf_24b0_2 : LeafGoal B9057.plan B9057.plan.cuts[221]! (B9057.plan.leaves addr% B9057 + 0x24b0)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, hinv, hs⟩, hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  have hel := qwE_le hlv hq hj
  simp only [Qw.regs, RegsAre] at hr
  obtain ⟨r18, -⟩ := hr
  have hsl0 : SlotsAre mh (frame cfg m) (Qw.slots m g D j .qd ++ [(312, w (qv m D g j 4))]) := hsl
  obtain ⟨s104, s112, s120, s128, s296, s360, s368⟩ := qwE_slots hsl0
  obtain ⟨s312, he312⟩ := qwM_e hsl0 hel hl28
  have hc0 := hc _ List.mem_cons_self
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, s312, Sym.eval_var, envF_vars cfg m mh 18 (by decide), r18] at hc0
  have hge : len m ≤ qv m D g j 4 := by
    rw [C10553.w_ult (by omega) (by omega)] at hc0; simpa using hc0
  simp only [SBool.eval] at hc1
  have hlo : 2 * lR m D g < D := (qwX_cond hlv hl28 s128 s120 hc1).1 rfl
  obtain ⟨w10, w128⟩ := (qwX_words hlv hl28 s128 s120 s296).2 hlo
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have g10 : m'.reg (Fin.ofNat 32 10) = w (lS m D (2 * g)) := (Rotate.reg_at hm' 10).trans w10
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwX_tgt hpre he hst.1 hlv hq hge
      (qwX_slots hm' (by decide) hsl0 (by rfl) (lvU64Val hm' (by decide) (off := 128) rfl (by decide) w128))
      hinv (hs.keep hst.2) g10 ((Rotate.reg_at hm' 18).trans r18) ((Rotate.reg_at hm' 22).trans s120)
  · have hlv2 := C10553.qwG_lvOk hlv hq
    unfold bQ bLx
    rw [qwE_slS hlv hl28 hsl0, show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, g10, lvToNat hlv2 hl28]
    have := C10553.log2_lS hlv
    have := lvLog2 hlv2 hl28
    simp only [prZ]
    omega

end ZesuExec.Fn.SortBlock.C9057
