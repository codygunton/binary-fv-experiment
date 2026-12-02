import ZesuExec.Fn.SortBlock.C9057.QwLib

/-!
# `sort.block.block__anon_9057`: the 4-way branch's `mergeInto` comparator calls (programme plan S28)

`B9057+0x1d7c` (`m1i`), `B9057+0x2138` (`m2i`), `B9057+0x23d4` (`m3i`): `lt(B[bi+t], A[ai])` into the
comparator's return (`m1r`, `m2r`, `m3r`, state `SEl`); stages 1, 2 compare items, stage 3 cache
elements (`callE_pre`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR qv qn qf qs7 qfl QwOk)

set_option maxRecDepth 8000

theorem B9057.leaf_1d7c_0 : LeafGoal B9057.plan B9057.plan.cuts[198]! (B9057.plan.leaves addr% B9057 + 0x1d7c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hM, ha, hb⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hC.keep fun _ _ _ _ => hall _
  have hk := qRegsRun hm' (by rfl) hr
  have g1 : m'.reg 1 = w addr% B9057 + 0x1d8c := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (qv m D g j 1 + bi + t)) := (Rotate.reg_at hm' 10).trans r20
  have g11 : m'.reg 11 = ptr m + w (cfg.E * (qv m D g j 0 + ai)) := (Rotate.reg_at hm' 11).trans r21
  have e1 : qv m D g j 1 + bi + t < len m := by omega
  have e0 : qv m D g j 0 + ai < len m := by omega
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hcom' hs' e1 e0 (by omega) g10 g11 (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', hs'', h10, hpc'', hcs⟩ := call_post hpre hcom' hs' e1 e0 g10 g11 hpost
  all_goals have hfk := frame_call hpre hcom' hpost
  all_goals have hsl'' := slots_frame hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsSaved hcs (by simp [Qw.regs]) hk
  · rw [hpc'', g1]; decide
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, by rw [hpc'', g1]; decide, hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, Ch, ⟨⟨hinv, hs''⟩, cache_frame hfk hC'⟩, hM, ha, hb, h10⟩, hk''⟩
  · have hk3 := hk''
    simp only [Qw.regs, RegsAre] at hk3
    obtain ⟨-, q18, -, -, -, -, -, q24, -⟩ := hk3
    unfold bQ prRR iS iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])), q18, q24, r18, r24]
    simp only [ltC, AeLessThan.bound]
    omega

theorem B9057.leaf_2138_0 : LeafGoal B9057.plan B9057.plan.cuts[210]! (B9057.plan.leaves addr% B9057 + 0x2138)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, h1s, hM, ha, hb⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hC.keep fun _ _ _ _ => hall _
  have hk := qRegsRun hm' (by rfl) hr
  have g1 : m'.reg 1 = w addr% B9057 + 0x2148 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (qv m D g j 3 + bi + t)) := (Rotate.reg_at hm' 10).trans r21
  have g11 : m'.reg 11 = ptr m + w (cfg.E * (qv m D g j 2 + ai)) := (Rotate.reg_at hm' 11).trans r22
  have e1 : qv m D g j 3 + bi + t < len m := by omega
  have e0 : qv m D g j 2 + ai < len m := by omega
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hcom' hs' e1 e0 (by omega) g10 g11 (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', hs'', h10, hpc'', hcs⟩ := call_post hpre hcom' hs' e1 e0 g10 g11 hpost
  all_goals have hfk := frame_call hpre hcom' hpost
  all_goals have hsl'' := slots_frame hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsSaved hcs (by simp [Qw.regs]) hk
  · rw [hpc'', g1]; decide
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, by rw [hpc'', g1]; decide, hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, Ch, ⟨⟨hinv, hs''⟩, cache_frame hfk hC'⟩, h1s, hM, ha, hb, h10⟩, hk''⟩
  · have hk3 := hk''
    simp only [Qw.regs, RegsAre] at hk3
    obtain ⟨q9, -, -, -, -, -, q23, -⟩ := hk3
    unfold bQ prRN iS iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])), q9, q23, r9, r23]
    simp only [ltC, AeLessThan.bound]
    omega

theorem B9057.leaf_23d4_0 : LeafGoal B9057.plan B9057.plan.cuts[218]! (B9057.plan.leaves addr% B9057 + 0x23d4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, Gm, ⟨hinv, hs, hC, h1s, h2s⟩, hM, ha, hb⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, -⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gm := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hC.keep fun _ _ _ _ => hall _
  have hk := qRegsRun hm' (by rfl) hr
  have g1 : m'.reg 1 = w addr% B9057 + 0x23e4 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = cpk m (qv m D g j 2 - qv m D g j 0 + (bi + t)) := (Rotate.reg_at hm' 10).trans r20
  have g11 : m'.reg 11 = cpk m ai := (Rotate.reg_at hm' 11).trans r21
  have e1 : qv m D g j 2 - qv m D g j 0 + (bi + t) < 512 := by omega
  have e0 : ai < 512 := by omega
  have E1 : EAt m m' (m'.reg 10) Ch _ := .inr ⟨hC', e1, g10⟩
  have E0 : EAt m m' (m'.reg 11) Ch _ := .inr ⟨hC', e0, g11⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callE_pre hpre hcom' E1 E0 (by rw [g10, g11]; exact cpk_ne hpre e1 e0 (by omega))
      (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', h10, hpc'', hcs, hfk, hik⟩ := callE_post hpre hcom' E1 E0 hpost
  all_goals have hsl'' := slots_frame hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsSaved hcs (by simp [Qw.regs]) hk
  · rw [hpc'', g1]; decide
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, by rw [hpc'', g1]; decide, hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, Ch, Gm, ⟨hinv, hs'.keep hik, cache_frame hfk hC', h1s, h2s⟩, hM, ha, hb, h10⟩, hk''⟩
  · have hk3 := hk''
    simp only [Qw.regs, RegsAre] at hk3
    obtain ⟨-, -, -, -, -, -, q23, q24, -⟩ := hk3
    unfold bQ prRR iS iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])), q23, q24, r23, r24]
    simp only [ltC, AeLessThan.bound]
    omega

end ZesuExec.Fn.SortBlock.C9057
