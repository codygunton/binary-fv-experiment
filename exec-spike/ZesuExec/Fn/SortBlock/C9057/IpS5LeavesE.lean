import ZesuExec.Fn.SortBlock.C9057.IpS5LeavesD

/-!
# `sort.block.block__anon_9057`: the rotation's three reversal loops (S33; plan 387, 389, 391)

Each iteration exchanges two elements (`SSw`, `swStep`; `swG_revAt`: swap `t` of a reversal is its
next step): `B9057+0x7bec` reverses `[bS, be)`, `B9057+0x7de0` `[be, idx)`, `B9057+0x7f90` `[bS, idx)`;
the last swap leaves for the next reversal's head or the step's end (`revAt_full`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs revAt rev revAt_full)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR sS sR w_ult w_add)

set_option maxRecDepth 8000

/-- A register holding `&items[X] + c`, as a number. -/
theorem rg9_ip {m mh : Machine} (hpre : Pre cfg m) {r X c : Nat} (h : mh.reg (Fin.ofNat 32 r) = ip m X + w c)
    (hX : X ≤ len m) (hc : c < 24) : rg9 mh r = (ptr m).toNat + 24 * X + c := by
  obtain ⟨L1, L2, -⟩ := el_layout hpre
  unfold rg9; rw [h, ip, add_w_add, toNat_add_ofNat (by simp only [Layout.ramHi] at L2; omega)]
  omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7bec_0 : LeafGoal B9057.plan B9057.plan.cuts[387]! (B9057.plan.leaves addr% B9057 + 0x7bec)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, hs, ht⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have hbF := hrd.2.2
  have hE' := sE_toNat hlv hl28 hrd.1
  have hr' := hr
  simp only [S5.regs, RegsAre] at hr'
  obtain ⟨r12, r13, r14, r23, r26, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_ptr, swVars, swBase1, r12, r14] at hc0
  rw [pSubC, ip, pAddInt (y := 24 * (a + d) + 35) (by omega), ip, add_w_add,
    pNe (by omega) (by omega)] at hc0
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := a + b - 1 - d) (y := a + d) (by rw [r13]; exact pSubC _ _)
    (by rw [r12]; exact pSubC _ _) (by omega) (by omega) (by omega) hs
  rw [swG_revAt (Gi) (lo := a) (L := b) (by omega) (.inr ⟨by omega, by omega⟩)] at hs'
  have hsl' := slots_frame hfk (by simp [S5.slots, s5B, i1B, Lv.slots, lvBase, ipPull]) hsl
  have gY : m'.reg (Fin.ofNat 32 12) = ip m (a + d + 1) + w 11 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 12]; show (Sym.ptr 1 35).eval _ = _
    rw [Sym.eval_ptr, swBase1, r12, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have gX : m'.reg (Fin.ofNat 32 13) = ip m (a + b - 1 - d - 1) + w 12 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 13]; show (Sym.ptr 0 (-12)).eval _ = _
    rw [Sym.eval_ptr, swBase0, r13, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have g14 := (ZesuExec.Fn.Rotate.reg_at hm' 14).trans r14
  have g23 := (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23
  have g26 := (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, a, b, c, d + 1, hpre, he, hcom', hlv, hok, hsl',
      ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, hs', by omega⟩,
      by rw [gY]; congr 2, by rw [gX]; congr 2, g14, g23, g26, trivial⟩
  · simp only [bS5, bRo5, h2r, h3r]
    simp only [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28, sE_of hsl', sE_of hsl, hE',
      sl9_of hsl' (off := 384) (v := 2 * b) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 384) (v := 2 * b) (by simp [S5.slots]) (by omega),
      sl9_of hsl' (off := 328) (v := a + b) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 328) (v := a + b) (by simp [S5.slots]) (by omega),
      sl9_of hsl' (off := 376) (v := a) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 376) (v := a) (by simp [S5.slots]) (by omega),
      rg9_of g23 (by omega), rg9_of r23 (by omega),
      rg9_ip hpre gY (by omega) (by omega), rg9_ip hpre g14 (by omega) (by omega),
      rg9_ip hpre r12 (by omega) (by omega), rg9_ip hpre r14 (by omega) (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7bec_1 : LeafGoal B9057.plan B9057.plan.cuts[387]! (B9057.plan.leaves addr% B9057 + 0x7bec)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, hs, ht⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have hbF := hrd.2.2
  have hE' := sE_toNat hlv hl28 hrd.1
  have hr' := hr
  simp only [S5.regs, RegsAre] at hr'
  obtain ⟨r12, r13, r14, r23, r26, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_ptr, swVars, swBase1, r12, r14] at hc0
  rw [pSubC, ip, pAddInt (y := 24 * (a + d) + 35) (by omega), ip, add_w_add,
    pBeq (by omega) (by omega)] at hc0
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := a + b - 1 - d) (y := a + d) (by rw [r13]; exact pSubC _ _)
    (by rw [r12]; exact pSubC _ _) (by omega) (by omega) (by omega) hs
  rw [swG_revAt (Gi) (lo := a) (L := b) (by omega) (.inr ⟨by omega, by omega⟩)] at hs'
  have hsl' := slots_frame hfk (by simp [S5.slots, s5B, i1B, Lv.slots, lvBase, ipPull]) hsl
  have g23 := (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23
  have g26 := (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26
  rw [show d + 1 = b / 2 by omega, revAt_full] at hs'
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, a, b, c, d, hpre, he, hcom', hlv, hok, hsl',
      ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, hs'⟩, g23, g26, trivial⟩
  · simp only [bS5, bRo5, h2r, h3r]
    simp only [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28, sE_of hsl', sE_of hsl, hE',
      sl9_of hsl' (off := 384) (v := 2 * b) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 384) (v := 2 * b) (by simp [S5.slots]) (by omega),
      sl9_of hsl' (off := 328) (v := a + b) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 328) (v := a + b) (by simp [S5.slots]) (by omega),
      sl9_of hsl' (off := 376) (v := a) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 376) (v := a) (by simp [S5.slots]) (by omega),
      rg9_of g23 (by omega), rg9_of r23 (by omega),
      rg9_ip hpre r12 (by omega) (by omega), rg9_ip hpre r14 (by omega) (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7de0_0 : LeafGoal B9057.plan B9057.plan.cuts[389]! (B9057.plan.leaves addr% B9057 + 0x7de0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, hs, ht⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have hbF := hrd.2.2
  have hE' := sE_toNat hlv hl28 hrd.1
  have hr' := hr
  simp only [S5.regs, RegsAre] at hr'
  obtain ⟨r10, r11, r14, r15, r23, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_ptr, swVars, swBase1, r10, r15] at hc0
  rw [pSubC, ip, pAddInt (y := 24 * (a + b + d) + 35) (by omega), ip, add_w_add,
    pNe (by omega) (by omega)] at hc0
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := c - 1 - d) (y := a + b + d) (by rw [r11]; exact pSubC _ _)
    (by rw [r10]; exact pSubC _ _) (by omega) (by omega) (by omega) hs
  rw [swG_revAt (rev a b Gi) (lo := a + b) (L := c - (a + b)) (by omega) (.inr ⟨by omega, by omega⟩)] at hs'
  have hsl' := slots_frame hfk (by simp [S5.slots, s5B, i1B, Lv.slots, lvBase, ipPull]) hsl
  have gY : m'.reg (Fin.ofNat 32 10) = ip m (a + b + d + 1) + w 11 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 10]; show (Sym.ptr 1 35).eval _ = _
    rw [Sym.eval_ptr, swBase1, r10, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have gX : m'.reg (Fin.ofNat 32 11) = ip m (c - 1 - d - 1) + w 12 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; show (Sym.ptr 0 (-12)).eval _ = _
    rw [Sym.eval_ptr, swBase0, r11, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have g14 := (ZesuExec.Fn.Rotate.reg_at hm' 14).trans r14
  have g15 := (ZesuExec.Fn.Rotate.reg_at hm' 15).trans r15
  have g23 := (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, a, b, c, d + 1, hpre, he, hcom', hlv, hok, hsl',
      ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, hs', by omega⟩,
      by rw [gY]; congr 2, by rw [gX]; congr 2, g14, g15, g23, trivial⟩
  · simp only [bS5, bRo5, h2r, h3r]
    simp only [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28, sE_of hsl', sE_of hsl, hE',
      sl9_of hsl' (off := 384) (v := 2 * b) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 384) (v := 2 * b) (by simp [S5.slots]) (by omega),
      sl9_of hsl' (off := 328) (v := a + b) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 328) (v := a + b) (by simp [S5.slots]) (by omega),
      sl9_of hsl' (off := 376) (v := a) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 376) (v := a) (by simp [S5.slots]) (by omega),
      rg9_of g23 (by omega), rg9_of r23 (by omega),
      rg9_ip hpre gY (by omega) (by omega), rg9_ip hpre g15 (by omega) (by omega),
      rg9_ip hpre r10 (by omega) (by omega), rg9_ip hpre r15 (by omega) (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7de0_1 : LeafGoal B9057.plan B9057.plan.cuts[389]! (B9057.plan.leaves addr% B9057 + 0x7de0)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, hs, ht⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have hbF := hrd.2.2
  have hE' := sE_toNat hlv hl28 hrd.1
  have hr' := hr
  simp only [S5.regs, RegsAre] at hr'
  obtain ⟨r10, r11, r14, r15, r23, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_ptr, swVars, swBase1, r10, r15] at hc0
  rw [pSubC, ip, pAddInt (y := 24 * (a + b + d) + 35) (by omega), ip, add_w_add,
    pBeq (by omega) (by omega)] at hc0
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := c - 1 - d) (y := a + b + d) (by rw [r11]; exact pSubC _ _)
    (by rw [r10]; exact pSubC _ _) (by omega) (by omega) (by omega) hs
  rw [swG_revAt (rev a b Gi) (lo := a + b) (L := c - (a + b)) (by omega) (.inr ⟨by omega, by omega⟩)] at hs'
  have hsl' := slots_frame hfk (by simp [S5.slots, s5B, i1B, Lv.slots, lvBase, ipPull]) hsl
  have g14 := (ZesuExec.Fn.Rotate.reg_at hm' 14).trans r14
  have g23 := (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23
  rw [show d + 1 = (c - (a + b)) / 2 by omega, revAt_full] at hs'
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, a, b, c, d, hpre, he, hcom', hlv, hok, hsl',
      ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, hs'⟩, g14, g23, trivial⟩
  · simp only [bS5, bRo5, h2r, h3r]
    simp only [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28, sE_of hsl', sE_of hsl, hE',
      sl9_of hsl' (off := 384) (v := 2 * b) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 384) (v := 2 * b) (by simp [S5.slots]) (by omega),
      sl9_of hsl' (off := 328) (v := a + b) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 328) (v := a + b) (by simp [S5.slots]) (by omega),
      sl9_of hsl' (off := 376) (v := a) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 376) (v := a) (by simp [S5.slots]) (by omega),
      rg9_of g23 (by omega), rg9_of r23 (by omega),
      rg9_ip hpre r10 (by omega) (by omega), rg9_ip hpre r15 (by omega) (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7f90_0 : LeafGoal B9057.plan B9057.plan.cuts[391]! (B9057.plan.leaves addr% B9057 + 0x7f90)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, hs, ht⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have hbF := hrd.2.2
  have hE' := sE_toNat hlv hl28 hrd.1
  have hr' := hr
  simp only [S5.regs, RegsAre] at hr'
  obtain ⟨r10, r11, r12, r23, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_ptr, swVars, swBase1, r10, r12] at hc0
  rw [pSubC, ip, pAddInt (y := 24 * (a + d) + 35) (by omega), ip, add_w_add,
    pNe (by omega) (by omega)] at hc0
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := c - 1 - d) (y := a + d) (by rw [r11]; exact pSubC _ _)
    (by rw [r10]; exact pSubC _ _) (by omega) (by omega) (by omega) hs
  rw [swG_revAt (rev (a + b) (c - (a + b)) (rev a b Gi)) (lo := a) (L := c - a) (by omega) (.inr ⟨by omega, by omega⟩)] at hs'
  have hsl' := slots_frame hfk (by simp [S5.slots, s5B, i1B, Lv.slots, lvBase, ipPull]) hsl
  have gY : m'.reg (Fin.ofNat 32 10) = ip m (a + d + 1) + w 11 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 10]; show (Sym.ptr 1 35).eval _ = _
    rw [Sym.eval_ptr, swBase1, r10, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have gX : m'.reg (Fin.ofNat 32 11) = ip m (c - 1 - d - 1) + w 12 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; show (Sym.ptr 0 (-12)).eval _ = _
    rw [Sym.eval_ptr, swBase0, r11, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have g12 := (ZesuExec.Fn.Rotate.reg_at hm' 12).trans r12
  have g23 := (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, a, b, c, d + 1, hpre, he, hcom', hlv, hok, hsl',
      ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, hs', by omega⟩,
      by rw [gY]; congr 2, by rw [gX]; congr 2, g12, g23, trivial⟩
  · simp only [bS5, bRo5, h2r, h3r]
    simp only [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28, sE_of hsl', sE_of hsl, hE',
      sl9_of hsl' (off := 384) (v := 2 * b) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 384) (v := 2 * b) (by simp [S5.slots]) (by omega),
      sl9_of hsl' (off := 328) (v := a + b) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 328) (v := a + b) (by simp [S5.slots]) (by omega),
      sl9_of hsl' (off := 376) (v := a) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 376) (v := a) (by simp [S5.slots]) (by omega),
      rg9_of g23 (by omega), rg9_of r23 (by omega),
      rg9_ip hpre gY (by omega) (by omega), rg9_ip hpre g12 (by omega) (by omega),
      rg9_ip hpre r10 (by omega) (by omega), rg9_ip hpre r12 (by omega) (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7f90_1 : LeafGoal B9057.plan B9057.plan.cuts[391]! (B9057.plan.leaves addr% B9057 + 0x7f90)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, hs, ht⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have hbF := hrd.2.2
  have hE' := sE_toNat hlv hl28 hrd.1
  have hr' := hr
  simp only [S5.regs, RegsAre] at hr'
  obtain ⟨r10, r11, r12, r23, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_ptr, swVars, swBase1, r10, r12] at hc0
  rw [pSubC, ip, pAddInt (y := 24 * (a + d) + 35) (by omega), ip, add_w_add,
    pBeq (by omega) (by omega)] at hc0
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := c - 1 - d) (y := a + d) (by rw [r11]; exact pSubC _ _)
    (by rw [r10]; exact pSubC _ _) (by omega) (by omega) (by omega) hs
  rw [swG_revAt (rev (a + b) (c - (a + b)) (rev a b Gi)) (lo := a) (L := c - a) (by omega) (.inr ⟨by omega, by omega⟩)] at hs'
  have hsl' := slots_frame hfk (by simp [S5.slots, s5B, i1B, Lv.slots, lvBase, ipPull]) hsl
  have g23 := (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23
  rw [show d + 1 = (c - a) / 2 by omega, revAt_full] at hs'
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, a, b, c, d, hpre, he, hcom', hlv, hok, hsl',
      ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, hs'⟩, g23, trivial⟩
  · simp only [bS5, bRo5, h2r, h3r]
    simp only [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28, sE_of hsl', sE_of hsl, hE',
      sl9_of hsl' (off := 384) (v := 2 * b) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 384) (v := 2 * b) (by simp [S5.slots]) (by omega),
      sl9_of hsl' (off := 328) (v := a + b) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 328) (v := a + b) (by simp [S5.slots]) (by omega),
      sl9_of hsl' (off := 376) (v := a) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 376) (v := a) (by simp [S5.slots]) (by omega),
      rg9_of g23 (by omega), rg9_of r23 (by omega),
      rg9_ip hpre r10 (by omega) (by omega), rg9_ip hpre r12 (by omega) (by omega)]
    omega

end ZesuExec.Fn.SortBlock.C9057
