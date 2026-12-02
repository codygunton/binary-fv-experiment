import ZesuExec.Fn.SortBlock.C9057.QwLib

/-!
# `sort.block.block__anon_9057`: the 4-way branch's `mergeInto` loop heads (programme plan S28)

`B9057+0x1d2c` (`m1o`), `B9057+0x20f0` (`m2o`), `B9057+0x2390` (`m3o`): the element pointers and the
counters of the inner loop (`t = 0`) into `m1i`, `m2i`, `m3i`; no memory written.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR qv qn qf qs7 qfl QwOk)

set_option maxRecDepth 8000

theorem B9057.leaf_1d2c_0 : LeafGoal B9057.plan B9057.plan.cuts[197]! (B9057.plan.leaves addr% B9057 + 0x1d2c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, hP, hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -⟩ := C10553.quad_bounds hlv hq hj
  obtain ⟨Gc, Ch, hIC, hM, ha, hb⟩ := hP
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r22, r25, r26, r27, -⟩ := hr'
  have s248 : (Sym.init 0 248 8).eval (envF cfg m mh) = ptr m := lvSlot hsl (by simp [Qw.slots, qG, qB, pwS0, lvBase])
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  obtain ⟨⟨hinv, hs⟩, hC⟩ := hIC
  have g9 : m'.reg (Fin.ofNat 32 9) = _ := (Rotate.reg_at hm' 9).trans r9
  have g18 : m'.reg (Fin.ofNat 32 18) = _ := (Rotate.reg_at hm' 18).trans r18
  have g19 : m'.reg (Fin.ofNat 32 19) = cpk m (ai + bi + 0) :=
    (Rotate.reg_at hm' 19).trans (w24v qPtr392 r18 (by decide) (by omega))
  have g20 : m'.reg (Fin.ofNat 32 20) = ip m (qv m D g j 1 + bi + 0) :=
    (Rotate.reg_at hm' 20).trans (w24v s248 r9 (by decide) (by omega))
  have g21 : m'.reg (Fin.ofNat 32 21) = ip m (qv m D g j 0 + ai) :=
    (Rotate.reg_at hm' 21).trans (w24v s248 r26 (by decide) (by omega))
  have g22 : m'.reg (Fin.ofNat 32 22) = _ := (Rotate.reg_at hm' 22).trans r22
  have g23 : m'.reg (Fin.ofNat 32 23) = w (qv m D g j 2 - (qv m D g j 1 + bi)) := by
    rw [Rotate.reg_at hm' 23]
    show (Sym.bin .sub (.var 25) (.var 9)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, envF_vars cfg m mh _ (by decide : 25 < 32),
      envF_vars cfg m mh _ (by decide : 9 < 32), r25, r9]
    exact wsub (by omega) (by omega)
  have g24 : m'.reg (Fin.ofNat 32 24) = w 0 := Rotate.reg_at hm' 24
  have g25 : m'.reg (Fin.ofNat 32 25) = _ := (Rotate.reg_at hm' 25).trans r25
  have g26 : m'.reg (Fin.ofNat 32 26) = _ := (Rotate.reg_at hm' 26).trans r26
  have g27 : m'.reg (Fin.ofNat 32 27) = _ := (Rotate.reg_at hm' 27).trans r27
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, 0, hpre, he, hcom', hlv, ⟨hq, hj⟩, hsl',
      ⟨Gc, Ch, ⟨⟨hinv, hs.keep fun _ _ _ _ => hall _⟩, hC.keep fun _ _ _ _ => hall _⟩, hM, ha, hb⟩,
      ⟨g9, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, trivial⟩⟩
  · unfold bQ prRR iS slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])), iR0]
    unfold iR
    rw [g18, g24, r18]
    simp only [w, BitVec.toNat_ofNat]
    omega

theorem B9057.leaf_20f0_0 : LeafGoal B9057.plan B9057.plan.cuts[209]! (B9057.plan.leaves addr% B9057 + 0x20f0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, hP, hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -⟩ := C10553.quad_bounds hlv hq hj
  obtain ⟨Gc, Ch, hIC, h1s, hM, ha, hb⟩ := hP
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r14, r15, r18, r19, r23, r26, r27, -⟩ := hr'
  have s248 : (Sym.init 0 248 8).eval (envF cfg m mh) = ptr m := lvSlot hsl (by simp [Qw.slots, qG, qB, pwS0, lvBase])
  have v14 : (Sym.var 14).eval (envF cfg m mh) = cpk m (qv m D g j 2 - qv m D g j 0) := by
    rw [Sym.eval_var, envF_vars cfg m mh _ (by decide)]; exact r14
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  obtain ⟨⟨hinv, hs⟩, hC⟩ := hIC
  have g9 : m'.reg (Fin.ofNat 32 9) = C10553.neg 0 := by rw [Rotate.reg_at hm' 9]; rfl
  have g18 : m'.reg (Fin.ofNat 32 18) = _ := (Rotate.reg_at hm' 18).trans r18
  have g19 : m'.reg (Fin.ofNat 32 19) = _ := (Rotate.reg_at hm' 19).trans r19
  have g20 : m'.reg (Fin.ofNat 32 20) =
      cpk m (qv m D g j 2 - qv m D g j 0 + (ai + bi + 0)) :=
    (Rotate.reg_at hm' 20).trans ((w24v v14 r23 (by decide) (by omega)).trans (cpk_add _ _))
  have g21 : m'.reg (Fin.ofNat 32 21) = ip m (qv m D g j 3 + bi + 0) :=
    (Rotate.reg_at hm' 21).trans (w24v s248 r26 (by decide) (by omega))
  have g22 : m'.reg (Fin.ofNat 32 22) = ip m (qv m D g j 2 + ai) :=
    (Rotate.reg_at hm' 22).trans (w24v s248 r18 (by decide) (by omega))
  have g23 : m'.reg (Fin.ofNat 32 23) = _ := (Rotate.reg_at hm' 23).trans r23
  have g24 : m'.reg (Fin.ofNat 32 24) = w (qv m D g j 4 - (qv m D g j 3 + bi)) := by
    rw [Rotate.reg_at hm' 24]
    show (Sym.bin .sub (.var 15) (.var 26)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, envF_vars cfg m mh _ (by decide : 15 < 32),
      envF_vars cfg m mh _ (by decide : 26 < 32), r15, r26]
    exact wsub (by omega) (by omega)
  have g25 : m'.reg (Fin.ofNat 32 25) = _ := (Rotate.reg_at hm' 25).trans r14
  have g26 : m'.reg (Fin.ofNat 32 26) = _ := (Rotate.reg_at hm' 26).trans r26
  have g27 : m'.reg (Fin.ofNat 32 27) = _ := (Rotate.reg_at hm' 27).trans r27
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, 0, hpre, he, hcom', hlv, ⟨hq, hj⟩, hsl',
      ⟨Gc, Ch, ⟨⟨hinv, hs.keep fun _ _ _ _ => hall _⟩, hC.keep fun _ _ _ _ => hall _⟩, h1s, hM, ha, hb⟩,
      ⟨g9, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, trivial⟩⟩
  · unfold bQ prRR prRN iS slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])), iR0]
    unfold iR
    rw [g23, g9, r23, show (0 : Word) - C10553.neg 0 = 0 by decide]
    simp only [w, BitVec.toNat_ofNat]
    omega

theorem B9057.leaf_2390_0 : LeafGoal B9057.plan B9057.plan.cuts[217]! (B9057.plan.leaves addr% B9057 + 0x2390)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, hP, hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, -⟩ := C10553.quad_bounds hlv hq hj
  obtain ⟨Gc, Ch, Gm, hS3, hM, ha, hb⟩ := hP
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r22, r23, r27, -⟩ := hr'
  have v27 : (Sym.var 27).eval (envF cfg m mh) = ip m (qv m D g j 0) := by
    rw [Sym.eval_var, envF_vars cfg m mh _ (by decide)]; exact r27
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  obtain ⟨hinv, hs, hC, h1s, h2s⟩ := hS3
  have g9 : m'.reg (Fin.ofNat 32 9) = _ := (Rotate.reg_at hm' 9).trans r9
  have g18 : m'.reg (Fin.ofNat 32 18) = _ := (Rotate.reg_at hm' 18).trans r18
  have g19 : m'.reg (Fin.ofNat 32 19) = _ := (Rotate.reg_at hm' 19).trans r19
  have g20 : m'.reg (Fin.ofNat 32 20) = cpk m (qv m D g j 2 - qv m D g j 0 + (bi + 0)) :=
    (Rotate.reg_at hm' 20).trans (w24v qPtr392 r9 (by decide) (by omega))
  have g21 : m'.reg (Fin.ofNat 32 21) = cpk m ai :=
    (Rotate.reg_at hm' 21).trans (w24v qPtr392 r18 (by decide) (by omega))
  have g22 : m'.reg (Fin.ofNat 32 22) = _ := (Rotate.reg_at hm' 22).trans r22
  have g23 : m'.reg (Fin.ofNat 32 23) = _ := (Rotate.reg_at hm' 23).trans r23
  have g24 : m'.reg (Fin.ofNat 32 24) = w 0 := Rotate.reg_at hm' 24
  have g25 : m'.reg (Fin.ofNat 32 25) = w (qv m D g j 4 - qv m D g j 2 - bi) := by
    rw [Rotate.reg_at hm' 25]
    show (Sym.bin .sub (.var 22) (.var 9)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, envF_vars cfg m mh _ (by decide : 22 < 32),
      envF_vars cfg m mh _ (by decide : 9 < 32), r22, r9]
    rw [wsub (by omega) (by omega)]; congr 1; omega
  have g26 : m'.reg (Fin.ofNat 32 26) = ip m (qv m D g j 0 + (ai + bi + 0)) :=
    (Rotate.reg_at hm' 26).trans ((w24v v27 r23 (by decide) (by omega)).trans (ip_add _ _))
  have g27 : m'.reg (Fin.ofNat 32 27) = _ := (Rotate.reg_at hm' 27).trans r27
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, 0, hpre, he, hcom', hlv, ⟨hq, hj⟩, hsl',
      ⟨Gc, Ch, Gm, ⟨hinv, hs.keep fun _ _ _ _ => hall _, hC.keep fun _ _ _ _ => hall _, h1s, h2s⟩, hM, ha, hb⟩,
      ⟨g9, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, trivial⟩⟩
  · unfold bQ prRR iS slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])), iR0]
    unfold iR
    rw [g23, g24, r23]
    simp only [w, BitVec.toNat_ofNat]
    omega

end ZesuExec.Fn.SortBlock.C9057
