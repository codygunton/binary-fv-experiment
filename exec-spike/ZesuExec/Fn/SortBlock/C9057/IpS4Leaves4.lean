import ZesuExec.Fn.SortBlock.C9057.IpS4Leaves3
import ZesuExec.Fn.SortBlock.IpRollMergeStep
import ZesuExec.Image.Names

/-!
# `sort.block.block__anon_9057`: segment 4's leaves, `mergeInternal`'s loop (S33)

After `mem.swap` returned (`B9057+0x759c`: a B element moved, `mergeAtI_takeY`; `B9057+0x75c4`: an
A element from `buffer2`, `mergeAtI_takeX`) to the loop's heads (`B9057+0x7570`, `B9057+0x752c`)
or its end (`B9057+0x75e4`). The runs write no memory.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (SlotsAre FrameU64 ltBy)
open ZesuExec.Fn.Rotate (SliceIs RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe neg)

set_option maxRecDepth 8000

/-- The witness with variable `k` set to `v`. -/
def setv (x : Vars) (k v : Nat) : Vars := vars13 (fun i => if i = k then v else x i)

theorem setv_ne {x : Vars} {k v i : Nat} (hi : i < 13) (hk : i ≠ k) : setv x k v i = x i := by
  simp only [setv, vars13, if_pos hi, if_neg hk]

theorem setv_eq {x : Vars} {k v : Nat} (hk : k < 13) : setv x k v k = v := by
  simp only [setv, vars13, if_pos hk, if_true]

theorem w_succ (a : Nat) : w a + 1 = w (a + 1) := by simp [w, BitVec.ofNat_add_ofNat]

theorem ip_succ {m : Machine} (a : Nat) : ip m a + BitVec.ofNat 64 24 = ip m (a + 1) := by
  rw [← ip_addw a 1]; congr 1

set_option maxHeartbeats 400000 in
theorem B9057.leaf_759c_0 : LeafGoal B9057.plan B9057.plan.cuts[368]! (B9057.plan.leaves addr% B9057 + 0x759c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hix, Gm, ⟨h5, hma, hmi⟩, h10, h11, hlt, hG⟩ := hP
  obtain ⟨hb2a, hb2b⟩ := hb2 h5
  have h11' : x 11 < ye m x - (yla m x + yll m x) := by rw [s4_len_rowsAt] at h11; exact h11
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc0
  rw [show (S4.i3.env m mh).vars 9 = mh.reg (Fin.ofNat 32 9) from rfl,
    show (S4.i3.env m mh).vars 24 = mh.reg (Fin.ofNat 32 24) from rfl, r9, r24] at hc0
  have hq : x 11 + 1 < ye m x - (yla m x + yll m x) := by
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, C10553.w_add, C10553.w_ult (by omega) (by omega)] at hc0
    simpa using hc0
  refine ⟨by simp, by simp only [S4.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hcom' := (lvStepF hpre hcom hm' hso ⟨rfl, rfl, rfl, rfl⟩).1
  have hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := fun j _ => hall _
  have hM := mergeAtI_takeY (Gm' := G) hma hmi h10 (by rw [s4_len_rowsAt]; omega) (by omega) hb2a hlt
    (fun z => by rw [hG, row_swapE])
  have g9 : m'.reg (Fin.ofNat 32 9) = w (x 11 + 1) := by
    rw [Rotate.reg_at hm' 9]; show mh.reg (Fin.ofNat 32 9) + 1 = _; rw [r9, w_succ]
  have g10 : m'.reg (Fin.ofNat 32 10) = w (x 10 + (x 11 + 1) + 1) := by
    rw [Rotate.reg_at hm' 10]; show mh.reg (Fin.ofNat 32 26) + 1 = _; rw [r26, w_succ, show x 10 + x 11 + 1 + 1 = x 10 + (x 11 + 1) + 1 by omega]
  have g21 : m'.reg (Fin.ofNat 32 21) = ip m (yla m x + x 10 + (x 11 + 1)) := by
    rw [Rotate.reg_at hm' 21]; show mh.reg (Fin.ofNat 32 21) + BitVec.ofNat 64 24 = _; rw [r21, ip_succ]; rfl
  have g22 : m'.reg (Fin.ofNat 32 22) = ip m (yla m x + yll m x + (x 11 + 1)) := by
    rw [Rotate.reg_at hm' 22]; show mh.reg (Fin.ofNat 32 22) + BitVec.ofNat 64 24 = _; rw [r22, ip_succ]; rfl
  exit_intro
  all_goals dsimp only
  · exact he
  · have u : ∀ i, i < 13 → i ≠ 11 → setv x 11 (x 11 + 1) i = x i := fun i hi hk => setv_ne hi hk
    have hsl' := slots_frame hk (by simp [S4.slots, s4MI, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
    have eS : S4.slots m (setv x 11 (x 11 + 1)) S4.i1 = S4.slots m x S4.i3 := by
      simp only [S4.slots, s4MI, IpH9.slots, ye, yK, yla, yll, ybs, yP, u 0 (by decide) (by decide),
        u 1 (by decide) (by decide), u 2 (by decide) (by decide), u 3 (by decide) (by decide),
        u 4 (by decide) (by decide), u 6 (by decide) (by decide), u 9 (by decide) (by decide)]
    refine s4F_of (setv x 11 (x 11 + 1)) (vars13_tail _) hpre he hcom' ?_ ?_ ?_ ?_ ?_
    · rw [u 0 (by decide) (by decide), u 1 (by decide) (by decide)]; exact hlv
    · rw [u 0 (by decide) (by decide), u 1 (by decide) (by decide), u 2 (by decide) (by decide),
        u 3 (by decide) (by decide)]; exact hip
    · rw [eS, u 0 (by decide) (by decide), u 1 (by decide) (by decide), u 3 (by decide) (by decide)]
      exact hsl'
    · simp only [S4.P, YFin, YMi, yla, yll, yL, yYf, yb2s, yP, u 0 (by decide) (by decide),
        u 1 (by decide) (by decide), u 2 (by decide) (by decide), u 3 (by decide) (by decide),
        u 4 (by decide) (by decide), u 5 (by decide) (by decide), u 6 (by decide) (by decide),
        u 9 (by decide) (by decide), u 10 (by decide) (by decide), setv_eq (show 11 < 13 by decide)]
      refine ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs.keep fun e he o ho => hall _, cache_frame hk hch, hri, hix,
        ⟨h5, hM⟩, h10, ?_⟩
      rw [s4_len_rowsAt]; exact hq
    · simp only [S4.regs, RegsAre, ye, yla, yll, yb2s, yP, u 0 (by decide) (by decide),
        u 1 (by decide) (by decide), u 2 (by decide) (by decide), u 3 (by decide) (by decide),
        u 4 (by decide) (by decide), u 6 (by decide) (by decide), u 9 (by decide) (by decide),
        u 10 (by decide) (by decide), setv_eq (show 11 < 13 by decide)]
      exact ⟨g9, g10, (Rotate.reg_at hm' 18).trans r18, (Rotate.reg_at hm' 19).trans r19,
        (Rotate.reg_at hm' 20).trans r20, g21, g22, (Rotate.reg_at hm' 23).trans r23,
        (Rotate.reg_at hm' 24).trans r24, (Rotate.reg_at hm' 25).trans r25, (Rotate.reg_at hm' 27).trans r27,
        trivial⟩
  · have h208 : sN4 208 m mh = ye m x := s4sN hsl (by simp [S4.slots]) (by omega)
    simp only [S4.bud, bF9, bI0_same hall, sN4_same hall, h208]
    unfold rN4
    rw [g9, (Rotate.reg_at hm' 23).trans r23, (Rotate.reg_at hm' 25).trans r25, r9, r23, r25]
    simp only [w, BitVec.toNat_ofNat]
    omega
set_option maxHeartbeats 400000 in
theorem B9057.leaf_759c_1 : LeafGoal B9057.plan B9057.plan.cuts[368]! (B9057.plan.leaves addr% B9057 + 0x759c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hix, Gm, ⟨h5, hma, hmi⟩, h10, h11, hlt, hG⟩ := hP
  obtain ⟨hb2a, hb2b⟩ := hb2 h5
  have h11' : x 11 < ye m x - (yla m x + yll m x) := by rw [s4_len_rowsAt] at h11; exact h11
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc0
  rw [show (S4.i3.env m mh).vars 9 = mh.reg (Fin.ofNat 32 9) from rfl,
    show (S4.i3.env m mh).vars 24 = mh.reg (Fin.ofNat 32 24) from rfl, r9, r24] at hc0
  have hq : x 11 + 1 = ye m x - (yla m x + yll m x) := by
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, C10553.w_add] at hc0
    have := C10553.w_ult (show x 11 + 1 < 2 ^ 64 by omega) (show ye m x - (yla m x + yll m x) < 2 ^ 64 by omega)
    simp only [this] at hc0
    simp at hc0; omega
  refine ⟨by simp, by simp only [S4.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hcom' := (lvStepF hpre hcom hm' hso ⟨rfl, rfl, rfl, rfl⟩).1
  have hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := fun j _ => hall _
  have hM := mergeAtI_takeY (Gm' := G) hma hmi h10 (by rw [s4_len_rowsAt]; omega) (by omega) hb2a hlt
    (fun z => by rw [hG, row_swapE])
  have g15 : m'.reg (Fin.ofNat 32 15) = w (yla m x + yll m x) := by
    rw [Rotate.reg_at hm' 15]; exact r18
  have g26 : m'.reg (Fin.ofNat 32 26) = w (x 10 + (x 11 + 1)) := by
    rw [Rotate.reg_at hm' 26]; show mh.reg (Fin.ofNat 32 26) = _
    rw [r26, show x 10 + x 11 + 1 = x 10 + (x 11 + 1) by omega]
  exit_intro
  all_goals dsimp only
  · exact he
  · have u : ∀ i, i < 13 → i ≠ 11 → setv x 11 (x 11 + 1) i = x i := fun i hi hk => setv_ne hi hk
    have hsl' := slots_frame hk (by simp [S4.slots, s4MI, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
    have eS : S4.slots m (setv x 11 (x 11 + 1)) S4.i5 = S4.slots m x S4.i3 := by
      simp only [S4.slots, s4MI, IpH9.slots, ye, yla, yll, ybs, yP, u 0 (by decide) (by decide),
        u 1 (by decide) (by decide), u 2 (by decide) (by decide), u 3 (by decide) (by decide),
        u 4 (by decide) (by decide), u 6 (by decide) (by decide), u 9 (by decide) (by decide)]
    refine s4F_of (setv x 11 (x 11 + 1)) (vars13_tail _) hpre he hcom' ?_ ?_ ?_ ?_ ?_
    · rw [u 0 (by decide) (by decide), u 1 (by decide) (by decide)]; exact hlv
    · rw [u 0 (by decide) (by decide), u 1 (by decide) (by decide), u 2 (by decide) (by decide),
        u 3 (by decide) (by decide)]; exact hip
    · rw [eS, u 0 (by decide) (by decide), u 1 (by decide) (by decide), u 3 (by decide) (by decide)]
      exact hsl'
    · simp only [S4.P, YFin, YMi, yla, yll, yL, yYf, yb2s, yP, u 0 (by decide) (by decide),
        u 1 (by decide) (by decide), u 2 (by decide) (by decide), u 3 (by decide) (by decide),
        u 4 (by decide) (by decide), u 5 (by decide) (by decide), u 6 (by decide) (by decide),
        u 9 (by decide) (by decide), u 10 (by decide) (by decide), setv_eq (show 11 < 13 by decide)]
      refine ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs.keep fun e he o ho => hall _, cache_frame hk hch, hri, hix,
        ⟨h5, hM⟩, .inr ?_⟩
      rw [s4_len_rowsAt]; exact hq
    · simp only [S4.regs, RegsAre, ye, yla, yll, yb2s, yP, u 0 (by decide) (by decide),
        u 1 (by decide) (by decide), u 2 (by decide) (by decide), u 3 (by decide) (by decide),
        u 4 (by decide) (by decide), u 6 (by decide) (by decide), u 9 (by decide) (by decide),
        u 10 (by decide) (by decide), setv_eq (show 11 < 13 by decide)]
      exact ⟨g15, (Rotate.reg_at hm' 23).trans r23, (Rotate.reg_at hm' 25).trans r25, g26, trivial⟩
  · have h208 : sN4 208 m mh = ye m x := s4sN hsl (by simp [S4.slots]) (by omega)
    simp only [S4.bud, bF9, bI0_same hall, sN4_same hall, h208]
    unfold rN4
    rw [g15, (Rotate.reg_at hm' 23).trans r23, (Rotate.reg_at hm' 25).trans r25, r23, r25, r9]
    simp only [w, BitVec.toNat_ofNat]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_75c4_0 : LeafGoal B9057.plan B9057.plan.cuts[369]! (B9057.plan.leaves addr% B9057 + 0x75c4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hix, Gm, ⟨h5, hma, hmi⟩, h10, h11, hlt, hG⟩ := hP
  obtain ⟨hb2a, hb2b⟩ := hb2 h5
  have h11' : x 11 < ye m x - (yla m x + yll m x) := by rw [s4_len_rowsAt] at h11; exact h11
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc0
  have s376 := lvSlot hsl (off := 376) (v := w (yll m x)) (by simp [S4.slots, s4MI])
  rw [show (S4.i4.env m mh).vars 25 = mh.reg (Fin.ofNat 32 25) from rfl,
    show S4.i4.env m mh = envF cfg m mh from rfl, s376, r25] at hc0
  have hq : x 10 + 1 < yll m x := by
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, C10553.w_add, C10553.w_ult (by omega) (by omega)] at hc0
    simpa using hc0
  refine ⟨by simp, by simp only [S4.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hcom' := (lvStepF hpre hcom hm' hso ⟨rfl, rfl, rfl, rfl⟩).1
  have hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := fun j _ => hall _
  have hM := mergeAtI_takeX (Gm' := G) hma hmi h10 (by rw [s4_len_rowsAt]; omega) (by omega) hb2a hlt
    (fun z => by rw [hG, row_swapE])
  have g15 : m'.reg (Fin.ofNat 32 15) = w (yla m x + yll m x) := by
    rw [Rotate.reg_at hm' 15]; exact r18
  have g25 : m'.reg (Fin.ofNat 32 25) = w (x 10 + 1) := by
    rw [Rotate.reg_at hm' 25]; show mh.reg (Fin.ofNat 32 25) + 1 = _; rw [r25, w_succ]
  have g26 : m'.reg (Fin.ofNat 32 26) = w (x 10 + 1 + x 11) := by
    rw [Rotate.reg_at hm' 26]; show mh.reg (Fin.ofNat 32 26) = _; rw [r26]; congr 1; omega
  exit_intro
  all_goals dsimp only
  · exact he
  · have u : ∀ i, i < 13 → i ≠ 10 → setv x 10 (x 10 + 1) i = x i := fun i hi hk => setv_ne hi hk
    have hsl' := slots_frame hk (by simp [S4.slots, s4MI, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
    have eS : S4.slots m (setv x 10 (x 10 + 1)) S4.i0 = S4.slots m x S4.i3 := by
      simp only [S4.slots, s4MI, IpH9.slots, ye, yla, yll, ybs, yP, u 0 (by decide) (by decide),
        u 1 (by decide) (by decide), u 2 (by decide) (by decide), u 3 (by decide) (by decide),
        u 4 (by decide) (by decide), u 6 (by decide) (by decide), u 9 (by decide) (by decide)]
    refine s4F_of (setv x 10 (x 10 + 1)) (vars13_tail _) hpre he hcom' ?_ ?_ ?_ ?_ ?_
    · rw [u 0 (by decide) (by decide), u 1 (by decide) (by decide)]; exact hlv
    · rw [u 0 (by decide) (by decide), u 1 (by decide) (by decide), u 2 (by decide) (by decide),
        u 3 (by decide) (by decide)]; exact hip
    · rw [eS, u 0 (by decide) (by decide), u 1 (by decide) (by decide), u 3 (by decide) (by decide)]
      exact hsl'
    · simp only [S4.P, YFin, YMi, yla, yll, yL, yYf, yb2s, yP, u 0 (by decide) (by decide),
        u 1 (by decide) (by decide), u 2 (by decide) (by decide), u 3 (by decide) (by decide),
        u 4 (by decide) (by decide), u 5 (by decide) (by decide), u 6 (by decide) (by decide),
        u 9 (by decide) (by decide), u 11 (by decide) (by decide), setv_eq (show 10 < 13 by decide)]
      refine ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs.keep fun e he o ho => hall _, cache_frame hk hch, hri, hix,
        ⟨h5, hM⟩, hq, ?_⟩
      rw [s4_len_rowsAt]; exact h11'
    · simp only [S4.regs, RegsAre, ye, yla, yll, yb2s, yP, u 0 (by decide) (by decide),
        u 1 (by decide) (by decide), u 2 (by decide) (by decide), u 3 (by decide) (by decide),
        u 4 (by decide) (by decide), u 6 (by decide) (by decide), u 9 (by decide) (by decide),
        u 11 (by decide) (by decide), setv_eq (show 10 < 13 by decide)]
      exact ⟨(Rotate.reg_at hm' 9).trans r9, g15, (Rotate.reg_at hm' 19).trans r19, (Rotate.reg_at hm' 23).trans r23, (Rotate.reg_at hm' 24).trans r24, g25, g26, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · have h208 : sN4 208 m mh = ye m x := s4sN hsl (by simp [S4.slots]) (by omega)
    simp only [S4.bud, bF9, bI0_same hall, sN4_same hall, h208]
    unfold rN4
    rw [(Rotate.reg_at hm' 23).trans r23, (Rotate.reg_at hm' 26).trans (show mh.reg (Fin.ofNat 32 26) = _ from r26), r23, r9, r25]
    simp only [w, BitVec.toNat_ofNat]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_75c4_1 : LeafGoal B9057.plan B9057.plan.cuts[369]! (B9057.plan.leaves addr% B9057 + 0x75c4)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hix, Gm, ⟨h5, hma, hmi⟩, h10, h11, hlt, hG⟩ := hP
  obtain ⟨hb2a, hb2b⟩ := hb2 h5
  have h11' : x 11 < ye m x - (yla m x + yll m x) := by rw [s4_len_rowsAt] at h11; exact h11
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc0
  have s376 := lvSlot hsl (off := 376) (v := w (yll m x)) (by simp [S4.slots, s4MI])
  rw [show (S4.i4.env m mh).vars 25 = mh.reg (Fin.ofNat 32 25) from rfl,
    show S4.i4.env m mh = envF cfg m mh from rfl, s376, r25] at hc0
  have hq : x 10 + 1 = yll m x := by
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, C10553.w_add] at hc0
    have := C10553.w_ult (show x 10 + 1 < 2 ^ 64 by omega) (show yll m x < 2 ^ 64 by omega)
    simp only [this] at hc0
    simp at hc0; omega
  refine ⟨by simp, by simp only [S4.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hcom' := (lvStepF hpre hcom hm' hso ⟨rfl, rfl, rfl, rfl⟩).1
  have hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := fun j _ => hall _
  have hM := mergeAtI_takeX (Gm' := G) hma hmi h10 (by rw [s4_len_rowsAt]; omega) (by omega) hb2a hlt
    (fun z => by rw [hG, row_swapE])
  have g15 : m'.reg (Fin.ofNat 32 15) = w (yla m x + yll m x) := by
    rw [Rotate.reg_at hm' 15]; exact r18
  have g25 : m'.reg (Fin.ofNat 32 25) = w (x 10 + 1) := by
    rw [Rotate.reg_at hm' 25]; show mh.reg (Fin.ofNat 32 25) + 1 = _; rw [r25, w_succ]
  have g26 : m'.reg (Fin.ofNat 32 26) = w (x 10 + 1 + x 11) := by
    rw [Rotate.reg_at hm' 26]; show mh.reg (Fin.ofNat 32 26) = _; rw [r26]; congr 1; omega
  exit_intro
  all_goals dsimp only
  · exact he
  · have u : ∀ i, i < 13 → i ≠ 10 → setv x 10 (x 10 + 1) i = x i := fun i hi hk => setv_ne hi hk
    have hsl' := slots_frame hk (by simp [S4.slots, s4MI, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
    have eS : S4.slots m (setv x 10 (x 10 + 1)) S4.i5 = S4.slots m x S4.i3 := by
      simp only [S4.slots, s4MI, IpH9.slots, ye, yla, yll, ybs, yP, u 0 (by decide) (by decide),
        u 1 (by decide) (by decide), u 2 (by decide) (by decide), u 3 (by decide) (by decide),
        u 4 (by decide) (by decide), u 6 (by decide) (by decide), u 9 (by decide) (by decide)]
    refine s4F_of (setv x 10 (x 10 + 1)) (vars13_tail _) hpre he hcom' ?_ ?_ ?_ ?_ ?_
    · rw [u 0 (by decide) (by decide), u 1 (by decide) (by decide)]; exact hlv
    · rw [u 0 (by decide) (by decide), u 1 (by decide) (by decide), u 2 (by decide) (by decide),
        u 3 (by decide) (by decide)]; exact hip
    · rw [eS, u 0 (by decide) (by decide), u 1 (by decide) (by decide), u 3 (by decide) (by decide)]
      exact hsl'
    · simp only [S4.P, YFin, YMi, yla, yll, yL, yYf, yb2s, yP, u 0 (by decide) (by decide),
        u 1 (by decide) (by decide), u 2 (by decide) (by decide), u 3 (by decide) (by decide),
        u 4 (by decide) (by decide), u 5 (by decide) (by decide), u 6 (by decide) (by decide),
        u 9 (by decide) (by decide), u 11 (by decide) (by decide), setv_eq (show 10 < 13 by decide)]
      refine ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs.keep fun e he o ho => hall _, cache_frame hk hch, hri, hix,
        ⟨h5, hM⟩, .inl hq⟩
    · simp only [S4.regs, RegsAre, ye, yla, yll, yb2s, yP, u 0 (by decide) (by decide),
        u 1 (by decide) (by decide), u 2 (by decide) (by decide), u 3 (by decide) (by decide),
        u 4 (by decide) (by decide), u 6 (by decide) (by decide), u 9 (by decide) (by decide),
        u 11 (by decide) (by decide), setv_eq (show 10 < 13 by decide)]
      exact ⟨g15, (Rotate.reg_at hm' 23).trans r23, g25, g26, trivial⟩
  · have h208 : sN4 208 m mh = ye m x := s4sN hsl (by simp [S4.slots]) (by omega)
    simp only [S4.bud, bF9, bI0_same hall, sN4_same hall, h208]
    unfold rN4
    rw [g15, (Rotate.reg_at hm' 23).trans r23, g25, r23, r25, r9]
    simp only [w, BitVec.toNat_ofNat]
    omega

end ZesuExec.Fn.SortBlock.C9057
