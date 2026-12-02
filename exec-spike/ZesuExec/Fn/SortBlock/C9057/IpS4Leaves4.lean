import ZesuExec.Fn.SortBlock.C9057.IpS4Leaves3
import ZesuExec.Fn.SortBlock.IpRollMergeStep

/-!
# `sort.block.block__anon_9057`: segment 4's leaves, `mergeInternal`'s loop (S33)

After `mem.swap` returned (`B9057+0x759c`: a B element moved, `mergeAtI_takeY`; `B9057+0x75c4`: an
A element from `buffer2`, `mergeAtI_takeX`) to the loop's heads (`B9057+0x7570`, `B9057+0x752c`)
or its end (`B9057+0x75e4`). The runs write no memory.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe neg)
open ZesuExec.Fn.SortBlock.C9057.S4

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
    have eS : S4.slots m (setv x 11 (x 11 + 1)) S4.i5 ++ [(376, w (yll m x))] = S4.slots m x S4.i3 := by
      simp only [S4.slots, s4MI, IpH9.slots, ye, yla, yll, ybs, yP, u 0 (by decide) (by decide),
        u 1 (by decide) (by decide), u 2 (by decide) (by decide), u 3 (by decide) (by decide),
        u 4 (by decide) (by decide), u 6 (by decide) (by decide), u 9 (by decide) (by decide),
        List.append_assoc, List.cons_append, List.nil_append]
    refine s4F_of (setv x 11 (x 11 + 1)) (vars13_tail _) hpre he hcom' ?_ ?_ ?_ ?_ ?_
    · rw [u 0 (by decide) (by decide), u 1 (by decide) (by decide)]; exact hlv
    · rw [u 0 (by decide) (by decide), u 1 (by decide) (by decide), u 2 (by decide) (by decide),
        u 3 (by decide) (by decide)]; exact hip
    · rw [u 0 (by decide) (by decide), u 1 (by decide) (by decide), u 3 (by decide) (by decide)]
      refine SlotsAre.left (L' := [(376, w (yll m x))]) ?_
      rw [List.append_assoc, eS]; exact hsl'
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
    have eS : S4.slots m (setv x 10 (x 10 + 1)) S4.i5 ++ [(376, w (yll m x))] = S4.slots m x S4.i3 := by
      simp only [S4.slots, s4MI, IpH9.slots, ye, yla, yll, ybs, yP, u 0 (by decide) (by decide),
        u 1 (by decide) (by decide), u 2 (by decide) (by decide), u 3 (by decide) (by decide),
        u 4 (by decide) (by decide), u 6 (by decide) (by decide), u 9 (by decide) (by decide),
        List.append_assoc, List.cons_append, List.nil_append]
    refine s4F_of (setv x 10 (x 10 + 1)) (vars13_tail _) hpre he hcom' ?_ ?_ ?_ ?_ ?_
    · rw [u 0 (by decide) (by decide), u 1 (by decide) (by decide)]; exact hlv
    · rw [u 0 (by decide) (by decide), u 1 (by decide) (by decide), u 2 (by decide) (by decide),
        u 3 (by decide) (by decide)]; exact hip
    · rw [u 0 (by decide) (by decide), u 1 (by decide) (by decide), u 3 (by decide) (by decide)]
      refine SlotsAre.left (L' := [(376, w (yll m x))]) ?_
      rw [List.append_assoc, eS]; exact hsl'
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
theorem s4_ix24w {n : Nat} (hn : n < 2 ^ 64) :
    (w n) <<< ((BitVec.ofNat 64 5).toNat % 64) - (w n) <<< ((BitVec.ofNat 64 3).toNat % 64) = w (24 * n) := by
  rw [ix24_eval]; congr 2; simp only [w, BitVec.toNat_ofNat]; omega

/-! ## `B9057+0x752c` (after an A element) into `B9057+0x7570` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_752c_0 : LeafGoal B9057.plan B9057.plan.cuts[365]! (B9057.plan.leaves addr% B9057 + 0x752c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  have hP' := hP
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hix, ⟨h5, hma, hmi⟩, h10, h11⟩ := hP'
  obtain ⟨hb2a, hb2b⟩ := hb2 h5
  have h11' : x 11 < ye m x - (yla m x + yll m x) := by rw [s4_len_rowsAt] at h11; exact h11
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r9, r15, r19, r23, r24, r25, r26, r27, -⟩ := hr'
  have s160 := lvSlot hsl (off := 160) (v := ip m (yb2s m x)) (by simp [ip3S])
  refine ⟨by simp, by simp only [S4.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hcom' := (lvStepF hpre hcom hm' hso ⟨rfl, rfl, rfl, rfl⟩).1
  have hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := fun j _ => hall _
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g10 : m'.reg (Fin.ofNat 32 10) = w (x 10 + x 11 + 1) := by
    rw [Rotate.reg_at hm' 10]; show mh.reg (Fin.ofNat 32 26) + 1 = _; rw [r26, w_succ]
  have g18 : m'.reg (Fin.ofNat 32 18) = w (yla m x + yll m x) := by rw [Rotate.reg_at hm' 18]; exact r15
  have g20 : m'.reg (Fin.ofNat 32 20) = ip m (yb2s m x + x 10) := by
    rw [Rotate.reg_at hm' 20]
    show (Sym.init 0 160 8).eval (envF cfg m mh) + (mh.reg (Fin.ofNat 32 25) <<< ((BitVec.ofNat 64 5).toNat % 64) -
      mh.reg (Fin.ofNat 32 25) <<< ((BitVec.ofNat 64 3).toNat % 64)) = _
    rw [s160, r25, s4_ix24w (by omega), ip_add]
  have g21 : m'.reg (Fin.ofNat 32 21) = ip m (yla m x + x 10 + x 11) := by
    rw [Rotate.reg_at hm' 21]
    show mh.reg (Fin.ofNat 32 19) + (mh.reg (Fin.ofNat 32 26) <<< ((BitVec.ofNat 64 5).toNat % 64) -
      mh.reg (Fin.ofNat 32 26) <<< ((BitVec.ofNat 64 3).toNat % 64)) = _
    rw [r19, r26, s4_ix24w (by omega), ip_add]; congr 1
    show yla m x + (x 10 + x 11) = yla m x + x 10 + x 11; omega
  have g22 : m'.reg (Fin.ofNat 32 22) = ip m (yla m x + yll m x + x 11) := by
    rw [Rotate.reg_at hm' 22]
    show mh.reg (Fin.ofNat 32 27) + (mh.reg (Fin.ofNat 32 9) <<< ((BitVec.ofNat 64 5).toNat % 64) -
      mh.reg (Fin.ofNat 32 9) <<< ((BitVec.ofNat 64 3).toNat % 64)) = _
    rw [r27, r9, s4_ix24w (by omega), ip_add]
  exit_intro
  all_goals dsimp only
  · exact he
  · have u : ∀ i, i < 13 → vars13 x i = x i := fun i hi => by simp only [vars13, if_pos hi]
    have hsl' := slots_frame hk (by simp [S4.slots, s4MI, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
    have eS : S4.slots m (vars13 x) S4.i1 = S4.slots m x S4.i0 := by
      simp only [S4.slots, s4MI, IpH9.slots, ye, yla, yll, yP, u 0 (by decide),
        u 1 (by decide), u 2 (by decide), u 3 (by decide), u 4 (by decide), u 6 (by decide), u 9 (by decide)]
    refine s4F_of (vars13 x) (vars13_tail _) hpre he hcom' ?_ ?_ ?_ ?_ ?_
    · rw [u 0 (by decide), u 1 (by decide)]; exact hlv
    · rw [u 0 (by decide), u 1 (by decide), u 2 (by decide), u 3 (by decide)]; exact hip
    · rw [eS, u 0 (by decide), u 1 (by decide), u 3 (by decide)]; exact hsl'
    · simp only [S4.P, YFin, YMi, yla, yll, yL, yYf, yb2s, yP, u 0 (by decide), u 1 (by decide),
        u 2 (by decide), u 3 (by decide), u 4 (by decide), u 5 (by decide), u 6 (by decide),
        u 9 (by decide), u 10 (by decide), u 11 (by decide)]
      exact ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs.keep fun e he o ho => hall _, cache_frame hk hch, hri, hix,
        ⟨h5, hma, hmi⟩, h10, h11⟩
    · simp only [S4.regs, RegsAre, ye, yla, yll, yb2s, yP, u 0 (by decide), u 1 (by decide),
        u 2 (by decide), u 3 (by decide), u 4 (by decide), u 6 (by decide), u 9 (by decide),
        u 10 (by decide), u 11 (by decide)]
      exact ⟨(Rotate.reg_at hm' 9).trans r9, g10, g18, (Rotate.reg_at hm' 19).trans r19, g20, g21, g22,
        (Rotate.reg_at hm' 23).trans r23, (Rotate.reg_at hm' 24).trans r24, (Rotate.reg_at hm' 25).trans r25,
        (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · have h208 : sN4 208 m mh = ye m x := s4sN hsl (by simp [S4.slots]) (by omega)
    simp only [S4.bud, bF9, bI0_same hall, sN4_same hall, h208]
    unfold rN4
    rw [(Rotate.reg_at hm' 23).trans r23, (Rotate.reg_at hm' 9).trans r9, (Rotate.reg_at hm' 25).trans r25,
      r23, r26]
    simp only [w, BitVec.toNat_ofNat]
    omega
/-! ## `B9057+0x75e4` (the merge loop done) into the closing `blockSwap` `B9057+0x7664` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_75e4_0 : LeafGoal B9057.plan B9057.plan.cuts[370]! (B9057.plan.leaves addr% B9057 + 0x75e4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  have hP' := hP
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hix, ⟨h5, hma, hmi⟩, hor⟩ := hP'
  obtain ⟨hb2a, hb2b⟩ := hb2 h5
  have hal' : x 10 ≤ yll m x := hma.2.1
  have hbl : x 11 ≤ ye m x - (yla m x + yll m x) := by have := hma.2.2.1; rw [s4_len_rowsAt] at this; exact this
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r15, r23, r25, r26, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc0
  rw [show (S4.i5.env m mh).vars 15 = mh.reg (Fin.ofNat 32 15) from rfl,
    show (S4.i5.env m mh).vars 25 = mh.reg (Fin.ofNat 32 25) from rfl,
    show (S4.i5.env m mh).vars 23 = mh.reg (Fin.ofNat 32 23) from rfl, r15, r25, r23, C10553.w_add] at hc0
  have hq : x 10 ≠ yll m x := by
    intro h; rw [h, Nat.add_comm (yll m x)] at hc0; simp at hc0
  have hyf : x 11 = (yYf m x Gr).length := by
    rcases hor with h | h
    · exact absurd h hq
    · exact h
  have s32 := lvSlot hsl (off := 32) (v := ip m (yb2s m x) + w 11) (by simp [ip3S])
  have s208 := lvSlot hsl (off := 208) (v := w (ye m x)) (by simp [S4.slots])
  have s240 := lvSlot hsl (off := 240) (v := ptr m + w 11) (by simp [ip3S, i1B, Lv.slots, lvBase])
  have s368 := lvSlot hsl (off := 368) (v := w (32 * yla m x)) (by simp [S4.slots, s4MI])
  have s384 := lvSlot hsl (off := 384) (v := w (8 * yla m x)) (by simp [S4.slots, s4MI])
  refine ⟨by simp, by simp only [S4.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hcom' := (lvStepF hpre hcom hm' hso ⟨rfl, rfl, rfl, rfl⟩).1
  have hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := fun j _ => hall _
  have g1 : m'.reg (Fin.ofNat 32 1) = w (ye m x) := by rw [Rotate.reg_at hm' 1]; exact s208
  have g10 : m'.reg (Fin.ofNat 32 10) = w (yll m x - x 10 - 0) := by
    rw [Rotate.reg_at hm' 10]
    show mh.reg (Fin.ofNat 32 15) - (mh.reg (Fin.ofNat 32 25) + mh.reg (Fin.ofNat 32 23)) = _
    rw [r15, r25, r23, C10553.w_add, wsub (by omega) (by omega)]; congr 1; omega
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (yb2s m x + x 10 + 0) + w 11 := by
    rw [Rotate.reg_at hm' 11]
    show (Sym.init 0 32 8).eval (envF cfg m mh) + (mh.reg (Fin.ofNat 32 25) <<< ((BitVec.ofNat 64 5).toNat % 64) -
      mh.reg (Fin.ofNat 32 25) <<< ((BitVec.ofNat 64 3).toNat % 64)) = _
    rw [s32, r25, s4_ix24w (by omega), Nat.add_zero, ← ip_add]
    ac_rfl
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (yla m x + x 10 + x 11 + 0) + w 11 := by
    rw [Rotate.reg_at hm' 12]
    show (Sym.init 0 240 8).eval (envF cfg m mh) + ((Sym.init 0 368 8).eval (envF cfg m mh) -
      (Sym.init 0 384 8).eval (envF cfg m mh)) + (mh.reg (Fin.ofNat 32 26) <<< ((BitVec.ofNat 64 5).toNat % 64) -
      mh.reg (Fin.ofNat 32 26) <<< ((BitVec.ofNat 64 3).toNat % 64)) = _
    rw [s240, s368, s384, r26, s4_ix24w (by omega), wsub (by omega) (by omega), Nat.add_zero,
      show 32 * yla m x - 8 * yla m x = 24 * yla m x by omega,
      show yla m x + x 10 + x 11 = yla m x + (x 10 + x 11) by omega, ← ip_add]
    show ptr m + w 11 + w (24 * yla m x) + w (24 * (x 10 + x 11)) =
      ptr m + w (24 * yla m x) + w (24 * (x 10 + x 11)) + w 11
    ac_rfl
  exit_intro
  all_goals dsimp only
  · exact he
  · have u : ∀ i, i < 12 → set12 x 0 i = x i := fun i hi => set12_ne hi
    have hsl' := slots_frame hk (by simp [S4.slots, s4MI, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
    have eS : S4.slots m (set12 x 0) S4.i6 = S4.slots m x S4.i5 := by
      simp only [S4.slots, s4MI, IpH9.slots, ye, yla, yll, yP, u 0 (by decide),
        u 1 (by decide), u 2 (by decide), u 3 (by decide), u 4 (by decide), u 6 (by decide), u 9 (by decide)]
    refine s4F_of (set12 x 0) (vars13_tail _) hpre he hcom' ?_ ?_ ?_ ?_ ?_
    · rw [u 0 (by decide), u 1 (by decide)]; exact hlv
    · rw [u 0 (by decide), u 1 (by decide), u 2 (by decide), u 3 (by decide)]; exact hip
    · rw [eS, u 0 (by decide), u 1 (by decide), u 3 (by decide)]; exact hsl'
    · simp only [S4.P, YFin, YMi, yla, yll, yL, yYf, yb2s, yP, u 0 (by decide), u 1 (by decide),
        u 2 (by decide), u 3 (by decide), u 4 (by decide), u 5 (by decide), u 6 (by decide),
        u 9 (by decide), u 10 (by decide), u 11 (by decide), set12_12]
      refine ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs.keep fun e he o ho => hall _, cache_frame hk hch, hri, hix,
        G, ⟨h5, hma, hmi⟩, hyf, ?_, ?_⟩
      · exact (by omega : 0 < yll m x - x 10)
      · rw [bswapG_zero]
    · simp only [S4.regs, RegsAre, ye, yla, yll, yb2s, yP, u 0 (by decide), u 1 (by decide),
        u 2 (by decide), u 3 (by decide), u 4 (by decide), u 6 (by decide), u 9 (by decide),
        u 10 (by decide), u 11 (by decide), set12_12]
      exact ⟨g1, g10, g11, g12, (Rotate.reg_at hm' 27).trans
        (lvSlot hsl (off := 248) (v := ptr m) (by simp [ip3S, i1B, Lv.slots, lvBase])), trivial⟩
  · have h208 : sN4 208 m mh = ye m x := s4sN hsl (by simp [S4.slots]) (by omega)
    simp only [S4.bud, bF9, bI0_same hall, sN4_same hall, h208]
    unfold rN4
    rw [g10, r15, r23, r25]
    simp only [w, BitVec.toNat_ofNat]
    omega

end ZesuExec.Fn.SortBlock.C9057
