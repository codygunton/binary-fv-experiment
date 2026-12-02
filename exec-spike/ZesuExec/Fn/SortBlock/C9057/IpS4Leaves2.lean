import ZesuExec.Fn.SortBlock.C9057.IpS4Leaves1

/-!
# `sort.block.block__anon_9057`: segment 4's leaves, the element loops' steps (S33)

One iteration of the second and third reversals (`B9057+0x6dc8`, `B9057+0x6f78`), of the roll's
`blockSwap` (`B9057+0x7180`) and of `mergeInternal`'s closing `blockSwap` (`B9057+0x7664`): `ixStep`
with `revG_succ` / `bswapG_succ`.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe neg)
open ZesuExec.Fn.SortBlock.C9057.S4

set_option maxRecDepth 8000

theorem ip_m12 {m : Machine} (k : Nat) : ip m (k + 1) + BitVec.ofInt 64 (-12) = ip m k + w 12 := by
  rw [← ip_addw k 1, BitVec.add_assoc]
  congr 1

theorem ip_p35 {m : Machine} (k : Nat) : ip m k + BitVec.ofInt 64 35 = ip m (k + 1) + w 11 := by
  rw [← ip_addw k 1]
  show ip m k + BitVec.ofInt 64 35 = ip m k + w 1 * w 24 + w 11
  rw [BitVec.add_assoc (ip m k)]
  congr 1

theorem swapE_comm (G : Nat → Nat → Byte) (a b : Nat) : swapE G a b = swapE G b a := by
  funext e o; simp only [swapE]; ifs_omega

/-! ## `B9057+0x6dc8`, the second reversal -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_6dc8_0 : LeafGoal B9057.plan B9057.plan.cuts[356]! (B9057.plan.leaves addr% B9057 + 0x6dc8)[0]! := by
  leaf_intro
  intro m mh hA hc
  have hm0 := (s4r2_cut hA).2.1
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
  have hq : (x 8 - x 7) / 2 - x 12 - 1 ≠ 0 := by
    intro h; rw [h] at hc0; exact absurd hc0 (by decide)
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
    revG_succ _ (by omega)] at hs'
  have hsl' := slots_frame hfk (by simp [S4.slots, s4RS, s4RT, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  have g10 := (Rotate.reg_at hm' 10).trans ((Rotate.reg_at hm0 10).symm.trans r10)
  have g15 : m'.reg (Fin.ofNat 32 15) = w ((x 8 - x 7) / 2 - (x 12 + 1)) := by
    rw [Rotate.reg_at hm' 15]; show mh.reg (Fin.ofNat 32 15) + BitVec.ofNat 64 18446744073709551615 = _
    rw [r15, s4_wpred (by omega), show (x 8 - x 7) / 2 - x 12 - 1 = (x 8 - x 7) / 2 - (x 12 + 1) by omega]
  have g16 : m'.reg (Fin.ofNat 32 16) = w (x 12 + 1) := by
    rw [Rotate.reg_at hm' 16]; show mh.reg (Fin.ofNat 32 16) + BitVec.ofNat 64 1 = _
    rw [r16]; simp [w, BitVec.ofNat_add_ofNat]
  have g17 : m'.reg (Fin.ofNat 32 17) = ip m (x 8 - 1 - (x 12 + 1)) + w 12 := by
    rw [Rotate.reg_at hm' 17]; show (Sym.ptr 1 (-12)).eval _ = _
    rw [Sym.eval_ptr]; show mh.reg 17 - w 12 + BitVec.ofInt 64 (-12) = _
    rw [show (17 : Fin 32) = Fin.ofNat 32 17 from rfl, r17, ip_addo,
      show x 8 - 1 - x 12 = x 8 - 1 - (x 12 + 1) + 1 by omega, ip_m12]
  exit_intro
  all_goals dsimp only
  · exact he
  · have u : ∀ i, i < 12 → up12 x i = x i := fun i hi => up12_ne (by omega) (by omega)
    have eS : S4.slots m (up12 x) S4.r2 = S4.slots m x S4.r2 := by
      simp only [S4.slots, s4RS, s4RT, IpH9.slots, ye, yK, yla, yll, ybs, yP, u 0 (by decide), u 1 (by decide),
        u 2 (by decide), u 3 (by decide), u 4 (by decide), u 5 (by decide), u 6 (by decide),
        u 7 (by decide), u 8 (by decide), u 9 (by decide)]
    refine s4F_of (up12 x) (vars13_tail _) hpre he hcom' ?_ ?_ ?_ ?_ ?_
    · rw [u 0 (by decide), u 1 (by decide)]; exact hlv
    · rw [u 0 (by decide), u 1 (by decide), u 2 (by decide), u 3 (by decide)]; exact hip
    · rw [eS, u 0 (by decide), u 1 (by decide), u 3 (by decide)]; exact hsl'
    · simp only [S4.P, YStep, yR1, ybs, yK, yP, yn, u 0 (by decide), u 1 (by decide),
        u 2 (by decide), u 3 (by decide), u 4 (by decide), u 5 (by decide), u 6 (by decide),
        u 7 (by decide), u 8 (by decide), u 9 (by decide), up12_12]
      refine ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', cache_frame hfk hch, hri, hbb, hix, h78', hlb, hCh, hK, ?_, rfl⟩
      exact (by omega : x 12 + 1 < (x 8 - x 7) / 2)
    · simp only [S4.regs, RegsAre, u 7 (by decide), u 8 (by decide), up12_12]
      exact ⟨g10, g15, g16, g17, trivial⟩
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
    rw [g15, r15]
    simp only [w, BitVec.toNat_ofNat]
    omega
/-! ## `B9057+0x6f78`, the third reversal -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_6f78_0 : LeafGoal B9057.plan B9057.plan.cuts[358]! (B9057.plan.leaves addr% B9057 + 0x6f78)[0]! := by
  leaf_intro
  intro m mh hA hc
  have hm0 := (s4r3_cut hA).2.1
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
  have hq : (x 8 - ybs m x) / 2 - x 12 - 1 ≠ 0 := by
    intro h; rw [h] at hc0; exact absurd hc0 (by decide)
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
    revG_succ _ (by omega)] at hs'
  have hsl' := slots_frame hfk (by simp [S4.slots, s4RS, s4RT, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  have g10 := (Rotate.reg_at hm' 10).trans ((Rotate.reg_at hm0 10).symm.trans r10)
  have g14 : m'.reg (Fin.ofNat 32 14) = w ((x 8 - ybs m x) / 2 - (x 12 + 1)) := by
    rw [Rotate.reg_at hm' 14]; show mh.reg (Fin.ofNat 32 14) + BitVec.ofNat 64 18446744073709551615 = _
    rw [r14, s4_wpred (by omega), show (x 8 - ybs m x) / 2 - x 12 - 1 = (x 8 - ybs m x) / 2 - (x 12 + 1) by omega]
  have g15 : m'.reg (Fin.ofNat 32 15) = w (x 12 + 1) := by
    rw [Rotate.reg_at hm' 15]; show mh.reg (Fin.ofNat 32 15) + BitVec.ofNat 64 1 = _
    rw [r15]; simp [w, BitVec.ofNat_add_ofNat]
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (x 8 - 1 - (x 12 + 1)) + w 12 := by
    rw [Rotate.reg_at hm' 12]; show (Sym.ptr 1 (-12)).eval _ = _
    rw [Sym.eval_ptr]; show mh.reg 12 - w 12 + BitVec.ofInt 64 (-12) = _
    rw [show (12 : Fin 32) = Fin.ofNat 32 12 from rfl, r12, ip_addo,
      show x 8 - 1 - x 12 = x 8 - 1 - (x 12 + 1) + 1 by omega, ip_m12]
  exit_intro
  all_goals dsimp only
  · exact he
  · have u : ∀ i, i < 12 → up12 x i = x i := fun i hi => up12_ne (by omega) (by omega)
    have eS : S4.slots m (up12 x) S4.r3 = S4.slots m x S4.r3 := by
      simp only [S4.slots, s4RS, s4RT, IpH9.slots, ye, yK, yla, yll, ybs, yP, u 0 (by decide), u 1 (by decide),
        u 2 (by decide), u 3 (by decide), u 4 (by decide), u 6 (by decide),
        u 7 (by decide), u 8 (by decide), u 9 (by decide)]
    refine s4F_of (up12 x) (vars13_tail _) hpre he hcom' ?_ ?_ ?_ ?_ ?_
    · rw [u 0 (by decide), u 1 (by decide)]; exact hlv
    · rw [u 0 (by decide), u 1 (by decide), u 2 (by decide), u 3 (by decide)]; exact hip
    · rw [eS, u 0 (by decide), u 1 (by decide), u 3 (by decide)]; exact hsl'
    · simp only [S4.P, YStep, yR2, yR1, ybs, yK, yP, yn, u 0 (by decide), u 1 (by decide),
        u 2 (by decide), u 3 (by decide), u 4 (by decide), u 5 (by decide), u 6 (by decide),
        u 7 (by decide), u 8 (by decide), u 9 (by decide), up12_12]
      refine ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', cache_frame hfk hch, hri, hbb, hix, h78', hlb, hCh, hK, ?_, rfl⟩
      exact (by omega : x 12 + 1 < (x 8 - ybs m x) / 2)
    · simp only [S4.regs, RegsAre, ybs, yP, u 0 (by decide), u 1 (by decide), u 2 (by decide),
        u 3 (by decide), u 4 (by decide), u 6 (by decide), u 8 (by decide), u 9 (by decide), up12_12]
      exact ⟨g10, g12, g14, g15, trivial⟩
  · have hv := fun (o v : Nat) (hm : (o, w v) ∈ ip3S m (x 0) (x 1) (x 3) ++ S4.slots m x S4.r3)
      (hv : v < 2 ^ 64) => (s4sN hsl hm hv).trans (s4sN hsl' hm hv).symm
    have hel : ye m x ≤ len m := (C10553.pair_bounds hlv hip.2.2).2.2.1
    have hla : yla m x ≤ ybs m x := by simp only [ybs, yla, RPar.bs]; omega
    unfold S4.bud bRd bF9 bI0
    rw [lvSlS hsl (by simp [ip3S, i1B]) hlv hl28, lvSlS hsl' (by simp [ip3S, i1B]) hlv hl28,
      hv 208 (ye m x) (by simp [S4.slots]) (by omega),
      hv 328 (yla m x) (by simp [S4.slots, s4RS]) (by omega),
      hv 320 (ybs m x) (by simp [S4.slots, s4RS]) (by omega),
      hv 360 (x 8 - x 7) (by simp [S4.slots, s4RT]) (by omega)]
    unfold rN4
    rw [g14, r14]
    simp only [w, BitVec.toNat_ofNat]
    omega

/-! ## `B9057+0x7180`, the roll's `blockSwap` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7180_0 : LeafGoal B9057.plan B9057.plan.cuts[360]! (B9057.plan.leaves addr% B9057 + 0x7180)[0]! := by
  leaf_intro
  intro m mh hA hc
  have hm0 := (s4bw_cut hA).2.1
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨h78, h8l, hb6, h67, -⟩ := s4_step_bounds hP hlv hip.2.2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hbb, hix, h78', hlb, hCh, hK8, ht, hG⟩ := hP
  have hbK : ybs m x + yK m x ≤ x 6 := by
    obtain ⟨⟨hK, -, -, -, -, -, hbs⟩, -⟩ := hri
    have : yK m x ≤ (yn m x - x 9) * yK m x := Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hix)
    simp only [ybs, yK, yn] at hbs this ⊢; omega
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r1, r10, r11, r12, r27, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc0
  rw [show (S4.bw.env m mh).vars 12 = mh.reg (Fin.ofNat 32 12) from rfl, r12,
    s4_wpred (by omega)] at hc0
  have hq : yK m x - x 12 - 1 ≠ 0 := by
    intro h; rw [h] at hc0; exact absurd hc0 (by decide)
  refine ⟨by simp, by simp only [S4.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := ixStep (b0 := mh.reg 1 + mh.reg 11 * w 24)
    (b1 := mh.reg 10 + mh.reg 11 * w 24) (r0 := 1) (r1 := 10)
    (s0 := .bin .sub (.ptr 0 0) (ix24 11)) (s1 := .bin .sub (.ptr 1 0) (ix24 11)) hpre hcom hm' hso rfl
    (by decide) (by decide) rfl rfl
    (x := ybs m x + x 12) (y := x 7 + x 12) (by
      rw [show (1 : Fin 32) = Fin.ofNat 32 1 from rfl, show (11 : Fin 32) = Fin.ofNat 32 11 from rfl,
        r1, r11, ip_addw])
    (by
      rw [show (10 : Fin 32) = Fin.ofNat 32 10 from rfl, show (11 : Fin 32) = Fin.ofNat 32 11 from rfl,
        r10, r11, ip_addw])
    (by omega) (by omega) (by omega) hs
  rw [swG_eq, hG, bswapG_succ _ (show x 12 < yK m x by omega) (.inl (by omega))] at hs'
  have hsl' := slots_frame hfk (by simp [S4.slots, s4RS, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  have g1 := (Rotate.reg_at hm' 1).trans ((Rotate.reg_at hm0 1).symm.trans r1)
  have g10 := (Rotate.reg_at hm' 10).trans ((Rotate.reg_at hm0 10).symm.trans r10)
  have g27 := (Rotate.reg_at hm' 27).trans ((Rotate.reg_at hm0 27).symm.trans r27)
  have g12 : m'.reg (Fin.ofNat 32 12) = w (yK m x - (x 12 + 1)) := by
    rw [Rotate.reg_at hm' 12]; show mh.reg (Fin.ofNat 32 12) + BitVec.ofNat 64 18446744073709551615 = _
    rw [r12, s4_wpred (by omega), show yK m x - x 12 - 1 = yK m x - (x 12 + 1) by omega]
  have g11 : m'.reg (Fin.ofNat 32 11) = w (x 12 + 1) := by
    rw [Rotate.reg_at hm' 11]; show mh.reg (Fin.ofNat 32 11) + BitVec.ofNat 64 1 = _
    rw [r11]; simp [w, BitVec.ofNat_add_ofNat]
  exit_intro
  all_goals dsimp only
  · exact he
  · have u : ∀ i, i < 12 → up12 x i = x i := fun i hi => up12_ne (by omega) (by omega)
    have eS : S4.slots m (up12 x) S4.bw = S4.slots m x S4.bw := by
      simp only [S4.slots, s4RS, IpH9.slots, ye, yK, yla, yll, ybs, yP, u 0 (by decide), u 1 (by decide),
        u 2 (by decide), u 3 (by decide), u 4 (by decide), u 6 (by decide),
        u 7 (by decide), u 8 (by decide), u 9 (by decide)]
    refine s4F_of (up12 x) (vars13_tail _) hpre he hcom' ?_ ?_ ?_ ?_ ?_
    · rw [u 0 (by decide), u 1 (by decide)]; exact hlv
    · rw [u 0 (by decide), u 1 (by decide), u 2 (by decide), u 3 (by decide)]; exact hip
    · rw [eS, u 0 (by decide), u 1 (by decide), u 3 (by decide)]; exact hsl'
    · simp only [S4.P, YStep, ybs, yK, yP, yn, u 0 (by decide), u 1 (by decide),
        u 2 (by decide), u 3 (by decide), u 4 (by decide), u 5 (by decide), u 6 (by decide),
        u 7 (by decide), u 8 (by decide), u 9 (by decide), up12_12]
      refine ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', cache_frame hfk hch, hri, hbb, hix, h78', hlb, hCh, hK8, ?_, rfl⟩
      exact (by omega : x 12 + 1 < yK m x)
    · simp only [S4.regs, RegsAre, ybs, yK, yP, u 0 (by decide), u 1 (by decide), u 2 (by decide),
        u 3 (by decide), u 4 (by decide), u 6 (by decide), u 7 (by decide), u 9 (by decide), up12_12]
      exact ⟨g1, g10, g11, g12, g27, trivial⟩
  · have hv := fun (o v : Nat) (hm : (o, w v) ∈ ip3S m (x 0) (x 1) (x 3) ++ S4.slots m x S4.bw)
      (hv : v < 2 ^ 64) => (s4sN hsl hm hv).trans (s4sN hsl' hm hv).symm
    have hel : ye m x ≤ len m := (C10553.pair_bounds hlv hip.2.2).2.2.1
    have hla : yla m x ≤ ybs m x := by simp only [ybs, yla, RPar.bs]; omega
    unfold S4.bud bF9 bI0
    rw [lvSlS hsl (by simp [ip3S, i1B]) hlv hl28, lvSlS hsl' (by simp [ip3S, i1B]) hlv hl28,
      hv 208 (ye m x) (by simp [S4.slots]) (by omega),
      hv 328 (yla m x) (by simp [S4.slots, s4RS]) (by omega),
      hv 320 (ybs m x) (by simp [S4.slots, s4RS]) (by omega),
      hv 312 (yK m x) (by simp [ip3S]) (by omega)]
    unfold rN4
    rw [g12, r12]
    simp only [w, BitVec.toNat_ofNat]
    omega

/-! ## `B9057+0x7664`, `mergeInternal`'s closing `blockSwap` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7664_0 : LeafGoal B9057.plan B9057.plan.cuts[371]! (B9057.plan.leaves addr% B9057 + 0x7664)[0]! := by
  leaf_intro
  intro m mh hA hc
  have hm0 := (s4i6_cut hA).2.1
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hix, Gm, hmi, hyf, ht, hG⟩ := hP
  obtain ⟨hb2a, hb2b⟩ := hb2 hmi.1
  have hyf' : x 11 = ye m x - (yla m x + yll m x) := by rw [hyf, s4_len_rowsAt]
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r1, r10, r11, r12, r27, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc0
  rw [show (S4.i6.env m mh).vars 10 = mh.reg (Fin.ofNat 32 10) from rfl, r10,
    s4_wpred (by omega)] at hc0
  have hq : yll m x - x 10 - x 12 - 1 ≠ 0 := by
    intro h; rw [h] at hc0; exact absurd hc0 (by decide)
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
  rw [swG_eq, hG, swapE_comm, bswapG_succ _ (show x 12 < yll m x - x 10 by omega) (.inr (.inl (by omega)))] at hs'
  have hsl' := slots_frame hfk (by simp [S4.slots, s4MI, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  have g1 := (Rotate.reg_at hm' 1).trans ((Rotate.reg_at hm0 1).symm.trans r1)
  have g10 : m'.reg (Fin.ofNat 32 10) = w (yll m x - x 10 - (x 12 + 1)) := by
    rw [Rotate.reg_at hm' 10]; show mh.reg (Fin.ofNat 32 10) + BitVec.ofNat 64 18446744073709551615 = _
    rw [r10, s4_wpred (by omega), show yll m x - x 10 - x 12 - 1 = yll m x - x 10 - (x 12 + 1) by omega]
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (yb2s m x + x 10 + (x 12 + 1)) + w 11 := by
    rw [Rotate.reg_at hm' 11]; show (Sym.ptr 0 35).eval _ = _
    rw [Sym.eval_ptr]; show mh.reg 11 - w 11 + BitVec.ofInt 64 35 = _
    rw [show (11 : Fin 32) = Fin.ofNat 32 11 from rfl, r11, ip_addo, ip_p35]; rfl
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (yla m x + x 10 + x 11 + (x 12 + 1)) + w 11 := by
    rw [Rotate.reg_at hm' 12]; show (Sym.ptr 1 35).eval _ = _
    rw [Sym.eval_ptr]; show mh.reg 12 - w 11 + BitVec.ofInt 64 35 = _
    rw [show (12 : Fin 32) = Fin.ofNat 32 12 from rfl, r12, ip_addo, ip_p35]; rfl
  exit_intro
  all_goals dsimp only
  · exact he
  · have u : ∀ i, i < 12 → up12 x i = x i := fun i hi => up12_ne (by omega) (by omega)
    have eS : S4.slots m (up12 x) S4.i6 = S4.slots m x S4.i6 := by
      simp only [S4.slots, s4MI, IpH9.slots, ye, yK, yla, yll, ybs, yP, u 0 (by decide), u 1 (by decide),
        u 2 (by decide), u 3 (by decide), u 4 (by decide), u 6 (by decide), u 9 (by decide)]
    refine s4F_of (up12 x) (vars13_tail _) hpre he hcom' ?_ ?_ ?_ ?_ ?_
    · rw [u 0 (by decide), u 1 (by decide)]; exact hlv
    · rw [u 0 (by decide), u 1 (by decide), u 2 (by decide), u 3 (by decide)]; exact hip
    · rw [eS, u 0 (by decide), u 1 (by decide), u 3 (by decide)]; exact hsl'
    · simp only [S4.P, YFin, YMi, yla, yll, yL, yYf, yb2s, yP, yn, u 0 (by decide), u 1 (by decide),
        u 2 (by decide), u 3 (by decide), u 4 (by decide), u 5 (by decide), u 6 (by decide),
        u 9 (by decide), u 10 (by decide), u 11 (by decide), up12_12]
      refine ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', cache_frame hfk hch, hri, hix, Gm, hmi, hyf, ?_, rfl⟩
      exact (by omega : x 12 + 1 < yll m x - x 10)
    · simp only [S4.regs, RegsAre, ye, yla, yll, yb2s, yP, u 0 (by decide), u 1 (by decide),
        u 2 (by decide), u 3 (by decide), u 4 (by decide), u 6 (by decide), u 9 (by decide),
        u 10 (by decide), u 11 (by decide), up12_12]
      exact ⟨g1, g10, g11, g12, (Rotate.reg_at hm' 27).trans ((Rotate.reg_at hm0 27).symm.trans r27), trivial⟩
  · have hv := fun (o v : Nat) (hm : (o, w v) ∈ ip3S m (x 0) (x 1) (x 3) ++ S4.slots m x S4.i6)
      (hv : v < 2 ^ 64) => (s4sN hsl hm hv).trans (s4sN hsl' hm hv).symm
    unfold S4.bud bF9 bI0
    rw [lvSlS hsl (by simp [ip3S, i1B]) hlv hl28, lvSlS hsl' (by simp [ip3S, i1B]) hlv hl28,
      hv 208 (ye m x) (by simp [S4.slots]) (by omega)]
    unfold rN4
    rw [g10, r10]
    simp only [w, BitVec.toNat_ofNat]
    omega

end ZesuExec.Fn.SortBlock.C9057
