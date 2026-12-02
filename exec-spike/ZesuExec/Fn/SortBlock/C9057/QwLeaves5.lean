import ZesuExec.Fn.SortBlock.C9057.QwElem

/-!
# `sort.block.block__anon_9057`: stage 1's element copies (programme plan S28)

`B9057+0x1d8c` (`m1r`, state `SEl 20 21 19`): the comparator's answer, the element copy into
`cache[ai+bi+t]` (`elToCache`), the model step (`inv_takeA`, `inv_takeB`); leaves 0 (`A[ai]`
taken, back to `m1o`) and 2 (`B[bi+t]` taken, back to `m1i`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (Inv)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR qv qn qf qs7 qfl QwOk cpyG)

set_option maxRecDepth 8000

theorem B9057.leaf_1d8c_0 : LeafGoal B9057.plan B9057.plan.cuts[199]! (B9057.plan.leaves addr% B9057 + 0x1d8c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hM, ha, hb, h10⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, -⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  have hlt : ltR Gc (qv m D g j 1 + bi + t) (qv m D g j 0 + ai) = false :=
    res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envEl, entryEnv] using hc _ List.mem_cons_self)
  have hne : qv m D g j 0 + ai + 1 ≠ qv m D g j 1 := by
    have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envEl, entryEnv] at hc1
    rw [r26, r22] at hc1
    intro he; apply (bne_iff_ne.mp hc1)
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat]; omega
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hsrc : ∀ o < 24, mh.mem (mh.reg (Fin.ofNat 32 21) + w o) = some (Gc (qv m D g j 0 + ai) o) := by
    intro o ho; rw [r21, ip, add_w_add]; exact hs _ (by omega) o (by simp only [cfgE]; omega)
  obtain ⟨hcom', hC', hs', hfk⟩ := elToCache hpre hcom hm' hso rfl rfl (.inr ⟨rfl, rfl⟩) rfl rfl
    (k := ai + bi + t) (by omega) r19 hsrc hC hs
  have hsl' := slots_lo hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl
  have g9 : m'.reg (Fin.ofNat 32 9) = w (qv m D g j 1 + (bi + t)) := by
    rw [Rotate.reg_at hm' 9]
    show (Sym.bin .add (.var 9) (.var 24)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envEl, entryEnv]
    rw [r9, r24]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat]; omega
  have g18 : m'.reg (Fin.ofNat 32 18) = w (ai + 1 + (bi + t)) := by
    rw [Rotate.reg_at hm' 18]
    show (Sym.bin .add (.bin .add (.var 18) (.var 24)) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envEl, entryEnv]
    rw [r18, r24]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat]; omega
  have g26 : m'.reg (Fin.ofNat 32 26) = w (qv m D g j 0 + (ai + 1)) := by
    rw [Rotate.reg_at hm' 26]
    show (Sym.bin .add (.var 26) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envEl, entryEnv]
    rw [r26]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat]; omega
  have g22 : m'.reg (Fin.ofNat 32 22) = _ := (Rotate.reg_at hm' 22).trans r22
  have g25 : m'.reg (Fin.ofNat 32 25) = _ := (Rotate.reg_at hm' 25).trans r25
  have g27 : m'.reg (Fin.ofNat 32 27) = _ := (Rotate.reg_at hm' 27).trans r27
  have hM' : M1 m D g j Gc (cpyG Ch Gc (ai + bi + t) (qv m D g j 0 + ai) 1) (ai + 1) (bi + t) := by
    obtain ⟨hI, -, -⟩ := hM
    have dA := C10553.drop_rowsAt_cons (E := cfg.E) Gc (a := qv m D g j 0) (n := qv m D g j 1 - qv m D g j 0)
      (k := ai) (by omega)
    have dB := C10553.drop_rowsAt_cons (E := cfg.E) Gc (a := qv m D g j 1) (n := qv m D g j 2 - qv m D g j 1)
      (k := bi + t) (by omega)
    have hR := C10553.rowsAt_cpy_snoc (E := cfg.E) Ch Gc 0 (ai + bi + t) (qv m D g j 0 + ai)
    rw [Nat.zero_add] at hR
    refine ⟨?_, by omega, by omega⟩
    show Inv _ _ _ (rowsAt cfg.E _ 0 (ai + 1 + (bi + t))) _ _
    rw [show ai + 1 + (bi + t) = ai + bi + t + 1 by omega, hR]
    have hI' : Inv cfg.key (qr m D g j Gc 0) (qr m D g j Gc 1) (rowsAt cfg.E Ch 0 (ai + bi + t))
        (row cfg.E Gc (qv m D g j 0 + ai) :: (qr m D g j Gc 0).drop (ai + 1))
        (row cfg.E Gc (qv m D g j 1 + (bi + t)) :: (qr m D g j Gc 1).drop (bi + t + 1)) := by
      rw [← dA, ← dB, show ai + bi + t = ai + (bi + t) by omega]; exact hI
    have := C10553.inv_takeA hI' (by rw [← Nat.add_assoc]; exact hlt)
    rw [show (row cfg.E Gc (qv m D g j 1 + (bi + t)) :: (qr m D g j Gc 1).drop (bi + t + 1)) =
      (qr m D g j Gc 1).drop (bi + t) from dB.symm] at this
    exact this
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwF_iff.mpr ⟨g, D, j, ai + 1, bi + t, 0, hpre, he, hcom', hlv, ⟨hq, hj⟩, hsl',
      ⟨Gc, _, ⟨⟨hinv, hs'⟩, hC'⟩, hM', by omega, by omega⟩,
      ⟨g9, g18, g22, g25, g26, g27, trivial⟩⟩
  · unfold bQ prRR iS slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])), iR0]
    unfold iR
    rw [g18, r18, r24]
    simp only [w, BitVec.toNat_ofNat]
    omega

theorem B9057.leaf_1d8c_2 : LeafGoal B9057.plan B9057.plan.cuts[199]! (B9057.plan.leaves addr% B9057 + 0x1d8c)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hM, ha, hb, h10⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, -⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  have hlt : ltR Gc (qv m D g j 1 + bi + t) (qv m D g j 0 + ai) = true :=
    res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envEl, entryEnv] using hc _ List.mem_cons_self)
  have hne : qv m D g j 2 - (qv m D g j 1 + bi) ≠ t + 1 := by
    have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envEl, entryEnv] at hc1
    rw [r23, r24] at hc1
    intro he; apply (bne_iff_ne.mp hc1)
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat]; omega
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hsrc : ∀ o < 24, mh.mem (mh.reg (Fin.ofNat 32 20) + w o) = some (Gc (qv m D g j 1 + bi + t) o) := by
    intro o ho; rw [r20, ip, add_w_add]; exact hs _ (by omega) o (by simp only [cfgE]; omega)
  obtain ⟨hcom', hC', hs', hfk⟩ := elToCache hpre hcom hm' hso rfl rfl (.inl ⟨rfl, rfl⟩) rfl rfl
    (k := ai + bi + t) (by omega) r19 hsrc hC hs
  have hsl' := slots_lo hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl
  have g19 : m'.reg (Fin.ofNat 32 19) = cpk m (ai + bi + (t + 1)) := by
    rw [Rotate.reg_at hm' 19]
    show (Sym.ptr 2 24).eval _ = _
    rw [Sym.eval_ptr]; simp only [envEl, entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
    rw [r19, show BitVec.ofInt 64 24 = w 24 from rfl, show ai + bi + (t + 1) = ai + bi + t + 1 by omega,
      ← cpk_add (n := 1)]
  have g20 : m'.reg (Fin.ofNat 32 20) = ip m (qv m D g j 1 + bi + (t + 1)) := by
    rw [Rotate.reg_at hm' 20]
    show (Sym.ptr 0 24).eval _ = _
    rw [Sym.eval_ptr]; simp only [envEl, entryEnv, Env.base, List.getD_cons_zero]
    rw [r20, show BitVec.ofInt 64 24 = w 24 from rfl, show qv m D g j 1 + bi + (t + 1) = qv m D g j 1 + bi + t + 1 by omega,
      ← ip_add (n := 1)]
  have g24 : m'.reg (Fin.ofNat 32 24) = w (t + 1) := by
    rw [Rotate.reg_at hm' 24]
    show (Sym.bin .add (.var 24) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envEl, entryEnv]
    rw [r24]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat]; omega
  have g9 : m'.reg (Fin.ofNat 32 9) = _ := (Rotate.reg_at hm' 9).trans r9
  have g18 : m'.reg (Fin.ofNat 32 18) = _ := (Rotate.reg_at hm' 18).trans r18
  have g21 : m'.reg (Fin.ofNat 32 21) = ip m (qv m D g j 0 + ai) :=
    (Rotate.reg_at hm' 21).trans ((el_ptr0 (i := 1) rfl).trans r21)
  have g22 : m'.reg (Fin.ofNat 32 22) = _ := (Rotate.reg_at hm' 22).trans r22
  have g23 : m'.reg (Fin.ofNat 32 23) = _ := (Rotate.reg_at hm' 23).trans r23
  have g25 : m'.reg (Fin.ofNat 32 25) = _ := (Rotate.reg_at hm' 25).trans r25
  have g26 : m'.reg (Fin.ofNat 32 26) = _ := (Rotate.reg_at hm' 26).trans r26
  have g27 : m'.reg (Fin.ofNat 32 27) = _ := (Rotate.reg_at hm' 27).trans r27
  have hM' : M1 m D g j Gc (cpyG Ch Gc (ai + bi + t) (qv m D g j 1 + bi + t) 1) ai (bi + (t + 1)) := by
    obtain ⟨hI, -, -⟩ := hM
    have dA := C10553.drop_rowsAt_cons (E := cfg.E) Gc (a := qv m D g j 0) (n := qv m D g j 1 - qv m D g j 0)
      (k := ai) (by omega)
    have dB := C10553.drop_rowsAt_cons (E := cfg.E) Gc (a := qv m D g j 1) (n := qv m D g j 2 - qv m D g j 1)
      (k := bi + t) (by omega)
    have hR := C10553.rowsAt_cpy_snoc (E := cfg.E) Ch Gc 0 (ai + bi + t) (qv m D g j 1 + bi + t)
    rw [Nat.zero_add] at hR
    refine ⟨?_, by omega, by omega⟩
    show Inv _ _ _ (rowsAt cfg.E _ 0 (ai + (bi + (t + 1)))) _ _
    rw [show ai + (bi + (t + 1)) = ai + bi + t + 1 by omega, hR, show bi + (t + 1) = bi + t + 1 by omega]
    have hI' : Inv cfg.key (qr m D g j Gc 0) (qr m D g j Gc 1) (rowsAt cfg.E Ch 0 (ai + bi + t))
        (row cfg.E Gc (qv m D g j 0 + ai) :: (qr m D g j Gc 0).drop (ai + 1))
        (row cfg.E Gc (qv m D g j 1 + (bi + t)) :: (qr m D g j Gc 1).drop (bi + t + 1)) := by
      rw [← dA, ← dB, show ai + bi + t = ai + (bi + t) by omega]; exact hI
    have := C10553.inv_takeB hI' (by rw [← Nat.add_assoc]; exact hlt)
    rw [show (row cfg.E Gc (qv m D g j 0 + ai) :: (qr m D g j Gc 0).drop (ai + 1)) =
      (qr m D g j Gc 0).drop ai from dA.symm, ← Nat.add_assoc] at this
    exact this
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, t + 1, hpre, he, hcom', hlv, ⟨hq, hj⟩, hsl',
      ⟨Gc, _, ⟨⟨hinv, hs'⟩, hC'⟩, hM', ha, by omega⟩,
      ⟨g9, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, trivial⟩⟩
  · unfold bQ prRR iS slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots]))]
    unfold iR
    rw [g18, g24, r18, r24]
    simp only [w, BitVec.toNat_ofNat]
    omega

end ZesuExec.Fn.SortBlock.C9057
