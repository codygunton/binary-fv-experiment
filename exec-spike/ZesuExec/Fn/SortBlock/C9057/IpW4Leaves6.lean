import ZesuExec.Fn.SortBlock.C9057.IpS4Leaves4

/-!
# `sort.block.block__anon_9057`: the uneven rotation's reversal exits (S33 wave 2, W4)

The last element exchange of the second reversal (`B9057+0x6dc8` → `B9057+0x6f28`, `G = yR2 Gr`) and
of the third (`B9057+0x6f78` → `B9057+0x70d8`, the rotation done), as the loop steps
`leaf_6dc8_0`/`leaf_6f78_0` (`ixStep`, `revG_succ`); neither run writes a frame slot.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe neg)
open ZesuExec.Fn.SortBlock.C9057.S4

set_option maxRecDepth 8000

set_option maxHeartbeats 400000 in
theorem B9057.leaf_6dc8_1 : LeafGoal B9057.plan B9057.plan.cuts[356]! (B9057.plan.leaves addr% B9057 + 0x6dc8)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨h78, h8l, hb6, h67, -⟩ := s4_step_bounds hP hlv hip.2.2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hbb, hix, h78', hlb, hCh, hK, ht, hG⟩ := hP
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r10, r15, r16, r17, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc0
  rw [show (S4.r2.env m mh).vars 15 = mh.reg (Fin.ofNat 32 15) from rfl, r15,
    s4_wpred (by omega)] at hc0
  have hq : (x 8 - x 7) / 2 - x 12 - 1 = 0 := by
    have := congrArg BitVec.toNat (beq_iff_eq.mp hc0); simp only [w, BitVec.toNat_ofNat] at this; omega
  refine ⟨by simp, by simp only [S4.bud, bRd]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := ixStep (b0 := mh.reg 10 + mh.reg 16 * w 24)
    (b1 := mh.reg 17 - w 12) (r0 := 10) (r1 := 17)
    (s0 := .bin .sub (.ptr 0 0) (ix24 16)) (s1 := .ptr 1 12) hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := x 7 + x 12) (y := x 8 - 1 - x 12) (by
      rw [show (10 : Fin 32) = Fin.ofNat 32 10 from rfl, show (16 : Fin 32) = Fin.ofNat 32 16 from rfl,
        r10, r16, ip_addw])
    (by rw [show (17 : Fin 32) = Fin.ofNat 32 17 from rfl, r17, ip_addo])
    (by omega) (by omega) (by omega) hs
  rw [swG_eq, hG, show x 8 - 1 - x 12 = x 7 + (x 8 - x 7) - 1 - x 12 by omega,
    revG_succ _ (by omega), show x 12 + 1 = (x 8 - x 7) / 2 by omega] at hs'
  have hsl' := slots_frame hfk (by simp [S4.slots, s4RS, s4RT, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s4F_of (ph := .rj) (vars13 x) (vars13_tail x) hpre he hcom' hlv hip hsl'
      ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', cache_frame hfk hch, hri, hbb, hix, h78', hlb, hCh, hK, rfl⟩ trivial
  · have hv := fun (o v : Nat) (hm : (o, w v) ∈ ip3S m (x 0) (x 1) (x 3) ++ S4.slots m x S4.r2)
      (hv : v < 2 ^ 64) => (s4sN hsl hm hv).trans (s4sN hsl' hm hv).symm
    have hel : ye m x ≤ len m := (C10553.pair_bounds hlv hip.2.2).2.2.1
    have hla : yla m x ≤ ybs m x := by simp only [ybs, yla, RPar.bs]; omega
    unfold S4.bud bRd bF9 bI0
    rw [lvSlS hsl (by simp [ip3S, i1B]) hlv hl28, lvSlS hsl' (by simp [ip3S, i1B]) hlv hl28,
      hv 208 (ye m x) (by simp [S4.slots]) (by omega),
      hv 328 (yla m x) (by simp [S4.slots, s4RS]) (by omega),
      hv 320 (ybs m x) (by simp [S4.slots, s4RS]) (by omega),
      hv 360 (x 8 - x 7) (by simp [S4.slots, s4RT]) (by omega),
      hv 344 (x 8 - ybs m x) (by simp [S4.slots, s4RT]) (by omega)]
    unfold rN4
    rw [r15]
    simp only [w, BitVec.toNat_ofNat]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_6f78_1 : LeafGoal B9057.plan B9057.plan.cuts[358]! (B9057.plan.leaves addr% B9057 + 0x6f78)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨h78, h8l, hb6, h67, -⟩ := s4_step_bounds hP hlv hip.2.2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hbb, hix, h78', hlb, hCh, hK, ht, hG⟩ := hP
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r10, r12, r14, r15, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc0
  rw [show (S4.r3.env m mh).vars 14 = mh.reg (Fin.ofNat 32 14) from rfl, r14,
    s4_wpred (by omega)] at hc0
  have hq : (x 8 - ybs m x) / 2 - x 12 - 1 = 0 := by
    have := congrArg BitVec.toNat (beq_iff_eq.mp hc0); simp only [w, BitVec.toNat_ofNat] at this; omega
  refine ⟨by simp, by simp only [S4.bud, bRd]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := ixStep (b0 := mh.reg 10 + mh.reg 15 * w 24)
    (b1 := mh.reg 12 - w 12) (r0 := 10) (r1 := 12)
    (s0 := .bin .sub (.ptr 0 0) (ix24 15)) (s1 := .ptr 1 12) hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := ybs m x + x 12) (y := x 8 - 1 - x 12) (by
      rw [show (10 : Fin 32) = Fin.ofNat 32 10 from rfl, show (15 : Fin 32) = Fin.ofNat 32 15 from rfl,
        r10, r15, ip_addw])
    (by rw [show (12 : Fin 32) = Fin.ofNat 32 12 from rfl, r12, ip_addo])
    (by omega) (by omega) (by omega) hs
  rw [swG_eq, hG, show x 8 - 1 - x 12 = ybs m x + (x 8 - ybs m x) - 1 - x 12 by omega,
    revG_succ _ (by omega), show x 12 + 1 = (x 8 - ybs m x) / 2 by omega] at hs'
  have hsl' := slots_frame hfk (by simp [S4.slots, s4RS, s4RT, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s4F_of (ph := .rd) (vars13 x) (vars13_tail x) hpre he hcom' hlv hip hsl'
      ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', cache_frame hfk hch, hri, hbb, hix, h78', hlb, hCh, hK, rfl⟩ trivial
  · have hv := fun (o v : Nat) (hm : (o, w v) ∈ ip3S m (x 0) (x 1) (x 3) ++ S4.slots m x S4.r3)
      (hv : v < 2 ^ 64) => (s4sN hsl hm hv).trans (s4sN hsl' hm hv).symm
    have hel : ye m x ≤ len m := (C10553.pair_bounds hlv hip.2.2).2.2.1
    have hla : yla m x ≤ ybs m x := by simp only [ybs, yla, RPar.bs]; omega
    simp only [S4.bud]
    unfold bRd bF9 bI0
    rw [lvSlS hsl (by simp [ip3S, i1B]) hlv hl28, lvSlS hsl' (by simp [ip3S, i1B]) hlv hl28,
      hv 208 (ye m x) (by simp [S4.slots]) (by omega),
      hv 328 (yla m x) (by simp [S4.slots, s4RS]) (by omega),
      hv 320 (ybs m x) (by simp [S4.slots, s4RS]) (by omega),
      hv 360 (x 8 - x 7) (by simp [S4.slots, s4RT]) (by omega)]
    omega

end ZesuExec.Fn.SortBlock.C9057
