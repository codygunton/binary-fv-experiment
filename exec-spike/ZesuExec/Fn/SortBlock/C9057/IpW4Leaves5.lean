import ZesuExec.Fn.SortBlock.C9057.IpW4Leaves3

/-!
# `sort.block.block__anon_9057`: `mergeInternal`'s ends into the pair loop's `done` (S33 wave 2, W4)

`i5` (`B9057+0x75e4`, `lastA` used up: `mergedP_doneX`) and `i6` (`B9057+0x7664`, the last element of
the closing `blockSwap`: `mergedP_doneY_swap`) → `B9057+0x49bc`: pair `j` finished
(`fin_pair_merged9`), `ra = B.end` (slot 208), `s11 = items.ptr` (slot 248).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy MergeOf)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe neg cpyG)
open ZesuExec.Fn.SortBlock.C9057.S4 ZesuExec.Fn.SortBlock.C9057.W4

set_option maxRecDepth 8000

set_option maxHeartbeats 400000 in
theorem B9057.leaf_75e4_1 : LeafGoal B9057.plan B9057.plan.cuts[370]! (B9057.plan.leaves addr% B9057 + 0x75e4)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hix, ⟨h5, hma, hmi⟩, -⟩ := hP
  have hal' : x 10 ≤ yll m x := hma.2.1
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r15, r23, r25, r26, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc0
  rw [show (S4.i5.env m mh).vars 15 = mh.reg (Fin.ofNat 32 15) from rfl,
    show (S4.i5.env m mh).vars 25 = mh.reg (Fin.ofNat 32 25) from rfl,
    show (S4.i5.env m mh).vars 23 = mh.reg (Fin.ofNat 32 23) from rfl, r15, r25, r23, C10553.w_add] at hc0
  have hX : x 10 = yll m x := by
    have := congrArg BitVec.toNat (beq_iff_eq.mp hc0); simp only [w, BitVec.toNat_ofNat] at this; omega
  have s208 := lvSlot hsl (off := 208) (v := w (ye m x)) (by simp [S4.slots])
  have s248 := lvSlot hsl (off := 248) (v := ptr m) (by simp [ip3S, i1B, Lv.slots, lvBase])
  refine ⟨by simp, by simp only [S4.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hcom' := (lvStepF hpre hcom hm' hso ⟨rfl, rfl, rfl, rfl⟩).1
  have hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := fun j _ => hall _
  have hsl' := slots_frame hk (by simp [S4.slots, s4MI, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  have g1 : m'.reg (Fin.ofNat 32 1) = w (ye m x) := by rw [Rotate.reg_at hm' 1]; exact s208
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := by rw [Rotate.reg_at hm' 27]; exact s248
  rw [hX] at hma hmi
  have hM := mergedP_doneX hma (fun h => absurd h (by omega)) (fun _ => hmi) (Ch := Ch)
  have hM' := C10553.MergedP.of_eq hM (show yla m x + yll m x + (yYf m x Gr).length = ye m x by
    rw [s4_len_rowsAt]; exact Nat.add_sub_cancel' hle)
  have hit := fin_pair_merged9 hpre hlv hip hctx hri hix hM' (hs.keep fun _ _ _ _ => hall _)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ih9F_iff.mpr ⟨x 0, x 1, x 2, x 3, hpre, he, hcom', hlv, hip, ?_, hit, g1, g27, trivial⟩
    have h' : SlotsAre m' (frame cfg m) ((ip3S m (x 0) (x 1) (x 3) ++ IpH9.slots m (x 0) (x 1) (x 2) .b0) ++
        ([(208, w (ye m x))] ++ s4MI m x)) := by
      simpa only [S4.slots, List.append_assoc] using hsl'
    exact SlotsAre.left h'
  · have h208 : sN4 208 m mh = ye m x := s4sN hsl (by simp [S4.slots]) (by omega)
    simp only [S4.bud, bF9, bPq, bI0_same hall, h208]
    rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]
    simp only [w, BitVec.toNat_ofNat]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7664_1 : LeafGoal B9057.plan B9057.plan.cuts[371]! (B9057.plan.leaves addr% B9057 + 0x7664)[1]! := by
  leaf_intro
  intro m mh hA hc
  have hm0 := (s4i6_cut hA).2.1
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hix, Gm, hmi, hyf, ht, hG⟩ := hP
  obtain ⟨hb2a, hb2b⟩ := hb2 hmi.1
  have hyf' : x 11 = ye m x - (yla m x + yll m x) := by rw [hyf, s4_len_rowsAt]
  have hba : (yP m x).b2e ≤ yla m x := Nat.le_trans hb2b hal
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r1, r10, r11, r12, r27, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc0
  rw [show (S4.i6.env m mh).vars 10 = mh.reg (Fin.ofNat 32 10) from rfl, r10,
    s4_wpred (by omega)] at hc0
  have hq : yll m x - x 10 - x 12 - 1 = 0 := by
    have := congrArg BitVec.toNat (beq_iff_eq.mp hc0); simp only [w, BitVec.toNat_ofNat] at this; omega
  refine ⟨by simp, by simp only [S4.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := ixStep (b0 := mh.reg 11 - w 11)
    (b1 := mh.reg 12 - w 11) (r0 := 11) (r1 := 12)
    (s0 := .ptr 0 11) (s1 := .ptr 1 11) hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := yb2s m x + x 10 + x 12) (y := yla m x + x 10 + x 11 + x 12)
    (by rw [show (11 : Fin 32) = Fin.ofNat 32 11 from rfl, r11, ip_addo])
    (by rw [show (12 : Fin 32) = Fin.ofNat 32 12 from rfl, r12, ip_addo])
    (by omega) (by omega) (by omega) hs
  rw [swG_eq, hG, swapE_comm, bswapG_succ _ (show x 12 < yll m x - x 10 by omega) (.inr (.inl (by omega))),
    show x 12 + 1 = yll m x - x 10 by omega] at hs'
  have hsl' := slots_frame hfk (by simp [S4.slots, s4MI, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  have g1 := (Rotate.reg_at hm' 1).trans ((Rotate.reg_at hm0 1).symm.trans r1)
  have g27 := (Rotate.reg_at hm' 27).trans ((Rotate.reg_at hm0 27).symm.trans r27)
  have hma := hmi.2.1
  have hmi' := hmi.2.2
  rw [hyf] at hma hmi' hs'
  have hM := mergedP_doneY_swap hma hmi' hmi.1 hba hb2a
  have hM' := C10553.MergedP.of_eq hM (show yla m x + yll m x + (yYf m x Gr).length = ye m x by
    rw [s4_len_rowsAt]; exact Nat.add_sub_cancel' hle)
  have hit := fin_pair_merged9 hpre hlv hip hctx hri hix hM' hs'
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ih9F_iff.mpr ⟨x 0, x 1, x 2, x 3, hpre, he, hcom', hlv, hip, ?_, hit, g1, g27, trivial⟩
    have h' : SlotsAre m' (frame cfg m) ((ip3S m (x 0) (x 1) (x 3) ++ IpH9.slots m (x 0) (x 1) (x 2) .b0) ++
        ([(208, w (ye m x))] ++ s4MI m x)) := by
      simpa only [S4.slots, List.append_assoc] using hsl'
    exact SlotsAre.left h'
  · have hv := fun (o v : Nat) (hm : (o, w v) ∈ ip3S m (x 0) (x 1) (x 3) ++ S4.slots m x S4.i6)
      (hv : v < 2 ^ 64) => (s4sN hsl hm hv).trans (s4sN hsl' hm hv).symm
    unfold S4.bud bF9 bPq bI0
    rw [lvSlS hsl (by simp [ip3S, i1B]) hlv hl28, lvSlS hsl' (by simp [ip3S, i1B]) hlv hl28,
      s4sN hsl (o := 208) (v := ye m x) (by simp [S4.slots]) (by omega),
      show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]
    simp only [w, BitVec.toNat_ofNat]
    omega

end ZesuExec.Fn.SortBlock.C9057
