import ZesuExec.Fn.SortBlock.C9057.IpS5LeavesF

/-!
# `sort.block.block__anon_9057`: the rotation's slot stores (S33 wave 2, W5; plan 386, 388)

`B9057+0x7b50` (`ro`: stores `unique`, `8·be`, `be`, `32·be`; `cnt/2 = 0` → the second reversal's
head, else the first reversal's loop) and `B9057+0x7d38` (`r2s`: stores `8·idx`, `32·idx`;
`(idx-be)/2 = 0` → the third reversal's head, else the second reversal's loop). The shifted words
are `W5.w_sll3`/`W5.w_sll5`.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs revAt rev revAt_full rev_short revAt_zero)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR sS sR w_ult w_add)

set_option maxRecDepth 8000

namespace W5

/-- `x << 3` as `8·x`. -/
theorem w_sll3 (x : Nat) : w x <<< ((BitVec.ofNat 64 3).toNat % 64) = w (8 * x) := by
  rw [show (BitVec.ofNat 64 3).toNat % 64 = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, w, BitVec.toNat_ofNat]
  omega

/-- `x << 5` as `32·x`. -/
theorem w_sll5 (x : Nat) : w x <<< ((BitVec.ofNat 64 5).toNat % 64) = w (32 * x) := by
  rw [show (BitVec.ofNat 64 5).toNat % 64 = 5 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, w, BitVec.toNat_ofNat]
  omega

end W5

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7b50_0 : LeafGoal B9057.plan B9057.plan.cuts[386]! (B9057.plan.leaves addr% B9057 + 0x7b50)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, hs⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have hbF := hrd.2.2
  have hE' := sE_toNat hlv hl28 hrd.1
  have hr' := hr
  simp only [S5.regs, RegsAre] at hr'
  have v := envF_vars cfg m mh
  obtain ⟨r19, r20, r23, r26, -⟩ := hr'
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 26 (by decide), r26,
    w_srl1 (show b < 2 ^ 64 by omega), beq_iff_eq] at c1
  have h0 : b / 2 = 0 := (w_eq_zero9 (by omega)).mp c1
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (s5B m g D s ++ S5.slots m a b c .r2s) := by
    have e : s5B m g D s ++ S5.slots m a b c .r2s = (s5B m g D s ++ S5.slots m a b c .ro) ++
        [(384, w (2 * b)), (360, w (8 * (a + b))), (328, w (a + b)), (352, w (32 * (a + b)))] := by
      simp [S5.slots]
    rw [e]
    exact SlotsAre.append (lvSlotsKeep hm' (by decide) (by rfl) hsl)
      ⟨lvU64Val hm' (by decide) rfl (by decide) (by simp only [Sym.eval_var, v 19 (by decide), r19]),
       lvU64Val hm' (by decide) rfl (by decide) (by
         simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 20 (by decide), r20, W5.w_sll3]),
       lvU64Val hm' (by decide) rfl (by decide) (by simp only [Sym.eval_var, v 20 (by decide), r20]),
       lvU64Val hm' (by decide) rfl (by decide) (by
         simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 20 (by decide), r20, W5.w_sll5]),
       trivial⟩
  have g23 := (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23
  have g26 := (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s5F_iff.mpr ⟨g, D, s, a, b, c, d, hpre, he, hst.1, hlv, hok, hsl',
      ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, ?_⟩, g23, g26, trivial⟩
    show ItIs9 m m' (rev a b _)
    rw [rev_short _ h0]; exact hs.keep hst.2
  · simp only [bS5, bRo5, h2r, h3r]
    simp only [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28, sE_of hsl', sE_of hsl, hE',
      sl9_of hsl' (off := 384) (v := 2 * b) (by simp [S5.slots]) (by omega),
      sl9_of hsl' (off := 328) (v := a + b) (by simp [S5.slots]) (by omega),
      sl9_of hsl' (off := 376) (v := a) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 376) (v := a) (by simp [S5.slots]) (by omega),
      rg9_of g23 (by omega), rg9_of r23 (by omega), rg9_of r19 (by omega), rg9_of r20 (by omega),
      rg9_of r26 (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7b50_1 : LeafGoal B9057.plan B9057.plan.cuts[386]! (B9057.plan.leaves addr% B9057 + 0x7b50)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, hs⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have hbF := hrd.2.2
  have hE' := sE_toNat hlv hl28 hrd.1
  have hr' := hr
  simp only [S5.regs, RegsAre] at hr'
  have v := envF_vars cfg m mh
  obtain ⟨r19, r20, r23, r26, -⟩ := hr'
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 26 (by decide), r26,
    w_srl1 (show b < 2 ^ 64 by omega), bne_iff_ne, ne_eq] at c1
  have h1 : 1 ≤ b / 2 := by
    rcases Nat.eq_zero_or_pos (b / 2) with h | h
    · exact absurd (by rw [h]) c1
    · exact h
  have s240 : (Sym.init 0 240 8).eval (envF cfg m mh) = ptr m + w 11 := lvSlot hsl (by simp [s5B, i1B, Lv.slots, lvBase])
  have s224 : (Sym.init 0 224 8).eval (envF cfg m mh) = pmk m 12 := lvSlot hsl (by simp [s5B, i1B, Lv.slots, lvBase])
  have s368 : (Sym.init 0 368 8).eval (envF cfg m mh) = w (24 * a) := lvSlot hsl (by simp [S5.slots])
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (s5B m g D s ++ S5.slots m a b c .r1o) := by
    have e : s5B m g D s ++ S5.slots m a b c .r1o = (s5B m g D s ++ S5.slots m a b c .ro) ++
        [(384, w (2 * b)), (360, w (8 * (a + b))), (328, w (a + b)), (352, w (32 * (a + b)))] := by
      simp [S5.slots]
    rw [e]
    exact SlotsAre.append (lvSlotsKeep hm' (by decide) (by rfl) hsl)
      ⟨lvU64Val hm' (by decide) rfl (by decide) (by simp only [Sym.eval_var, v 19 (by decide), r19]),
       lvU64Val hm' (by decide) rfl (by decide) (by
         simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 20 (by decide), r20, W5.w_sll3]),
       lvU64Val hm' (by decide) rfl (by decide) (by simp only [Sym.eval_var, v 20 (by decide), r20]),
       lvU64Val hm' (by decide) rfl (by decide) (by
         simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 20 (by decide), r20, W5.w_sll5]),
       trivial⟩
  have g23 := (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23
  have g26 := (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (a + 0) + w 11 := by
    rd hm' 12
    simp only [Sym.eval_bin, BinOp.eval, s240, s368, ip, w, Nat.add_zero]
    bv_omega
  have g13 : m'.reg (Fin.ofNat 32 13) = ip m (a + b - 1 - 0) + w 12 := by
    rd hm' 13
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 20 (by decide), r20, s224,
      ix24_eval]
    rw [w24n (by omega)]; simp only [ip, pmk, w, Nat.sub_zero]; bv_omega
  have g14 : m'.reg (Fin.ofNat 32 14) = ip m (a + b / 2) + w 11 := by
    rd hm' 14
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 26 (by decide), r26, s240, s368,
      w_srl1 (show b < 2 ^ 64 by omega), ix24_eval]
    rw [w24n (by omega)]; simp only [ip, w]; bv_omega
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s5F_iff.mpr ⟨g, D, s, a, b, c, 0, hpre, he, hst.1, hlv, hok, hsl',
      ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, ?_, by omega⟩, g12, g13, g14, g23, g26, trivial⟩
    rw [revAt_zero]; exact hs.keep hst.2
  · simp only [bS5, bRo5, h2r, h3r]
    simp only [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28, sE_of hsl', sE_of hsl, hE',
      sl9_of hsl' (off := 384) (v := 2 * b) (by simp [S5.slots]) (by omega),
      sl9_of hsl' (off := 328) (v := a + b) (by simp [S5.slots]) (by omega),
      sl9_of hsl' (off := 376) (v := a) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 376) (v := a) (by simp [S5.slots]) (by omega),
      rg9_of g23 (by omega), rg9_of r23 (by omega), rg9_of r19 (by omega), rg9_of r20 (by omega),
      rg9_of r26 (by omega),
      rg9_ip hpre g12 (by omega) (by omega), rg9_ip hpre g14 (by omega) (by omega)]
    omega

/-- `idx - bS - cnt` as words. -/
theorem W5.w_sub2 {a b c : Nat} (h : a + b ≤ c) (hc : c < 2 ^ 64) : w c - w a - w b = w (c - (a + b)) := by
  rw [w_sub' (by omega) hc, w_sub' (by omega) (by omega)]; congr 1; omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7d38_0 : LeafGoal B9057.plan B9057.plan.cuts[388]! (B9057.plan.leaves addr% B9057 + 0x7d38)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, hs⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have hbF := hrd.2.2
  have hE' := sE_toNat hlv hl28 hrd.1
  have hr' := hr
  simp only [S5.regs, RegsAre] at hr'
  have v := envF_vars cfg m mh
  obtain ⟨r23, r26, -⟩ := hr'
  have s376 : (Sym.init 0 376 8).eval (envF cfg m mh) = w a := lvSlot hsl (by simp [S5.slots])
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 23 (by decide), r23,
    v 26 (by decide), r26, s376, W5.w_sub2 hbc (by omega),
    w_srl1 (show c - (a + b) < 2 ^ 64 by omega), beq_iff_eq] at c1
  have h0 : (c - (a + b)) / 2 = 0 := (w_eq_zero9 (by omega)).mp c1
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (s5B m g D s ++ S5.slots m a b c .r3s) := by
    have e : s5B m g D s ++ S5.slots m a b c .r3s = (s5B m g D s ++ S5.slots m a b c .r2s) ++
        [(344, w (8 * c)), (336, w (32 * c))] := by
      simp [S5.slots]
    rw [e]
    exact SlotsAre.append (lvSlotsKeep hm' (by decide) (by rfl) hsl)
      ⟨lvU64Val hm' (by decide) rfl (by decide) (by
         simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 23 (by decide), r23, W5.w_sll3]),
       lvU64Val hm' (by decide) rfl (by decide) (by
         simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 23 (by decide), r23, W5.w_sll5]),
       trivial⟩
  have g23 := (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23
  have g14 : m'.reg (Fin.ofNat 32 14) = w (c - a) := by
    rd hm' 14
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 23 (by decide), r23, s376]
    exact w_sub' (by omega) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s5F_iff.mpr ⟨g, D, s, a, b, c, d, hpre, he, hst.1, hlv, hok, hsl',
      ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, ?_⟩, g14, g23, trivial⟩
    show ItIs9 m m' (rev (a + b) (c - (a + b)) _)
    rw [rev_short _ h0]; exact hs.keep hst.2
  · simp only [bS5, bRo5, h2r, h3r]
    simp only [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28, sE_of hsl', sE_of hsl, hE',
      sl9_of hsl' (off := 384) (v := 2 * b) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 384) (v := 2 * b) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 328) (v := a + b) (by simp [S5.slots]) (by omega),
      sl9_of hsl' (off := 376) (v := a) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 376) (v := a) (by simp [S5.slots]) (by omega),
      rg9_of g23 (by omega), rg9_of r23 (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7d38_1 : LeafGoal B9057.plan B9057.plan.cuts[388]! (B9057.plan.leaves addr% B9057 + 0x7d38)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, hs⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have hbF := hrd.2.2
  have hE' := sE_toNat hlv hl28 hrd.1
  have hr' := hr
  simp only [S5.regs, RegsAre] at hr'
  have v := envF_vars cfg m mh
  obtain ⟨r23, r26, -⟩ := hr'
  have s376 : (Sym.init 0 376 8).eval (envF cfg m mh) = w a := lvSlot hsl (by simp [S5.slots])
  have s240 : (Sym.init 0 240 8).eval (envF cfg m mh) = ptr m + w 11 := lvSlot hsl (by simp [s5B, i1B, Lv.slots, lvBase])
  have s224 : (Sym.init 0 224 8).eval (envF cfg m mh) = pmk m 12 := lvSlot hsl (by simp [s5B, i1B, Lv.slots, lvBase])
  have s360 : (Sym.init 0 360 8).eval (envF cfg m mh) = w (8 * (a + b)) := lvSlot hsl (by simp [S5.slots])
  have s352 : (Sym.init 0 352 8).eval (envF cfg m mh) = w (32 * (a + b)) := lvSlot hsl (by simp [S5.slots])
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 23 (by decide), r23,
    v 26 (by decide), r26, s376, W5.w_sub2 hbc (by omega),
    w_srl1 (show c - (a + b) < 2 ^ 64 by omega), bne_iff_ne, ne_eq] at c1
  have h1 : 1 ≤ (c - (a + b)) / 2 := by
    rcases Nat.eq_zero_or_pos ((c - (a + b)) / 2) with h | h
    · exact absurd (by rw [h]) c1
    · exact h
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (s5B m g D s ++ S5.slots m a b c .r2o) := by
    have e : s5B m g D s ++ S5.slots m a b c .r2o = (s5B m g D s ++ S5.slots m a b c .r2s) ++
        [(344, w (8 * c)), (336, w (32 * c))] := by
      simp [S5.slots]
    rw [e]
    exact SlotsAre.append (lvSlotsKeep hm' (by decide) (by rfl) hsl)
      ⟨lvU64Val hm' (by decide) rfl (by decide) (by
         simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 23 (by decide), r23, W5.w_sll3]),
       lvU64Val hm' (by decide) rfl (by decide) (by
         simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 23 (by decide), r23, W5.w_sll5]),
       trivial⟩
  have g23 := (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23
  have g14 : m'.reg (Fin.ofNat 32 14) = w (c - a) := by
    rd hm' 14
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 23 (by decide), r23, s376]
    exact w_sub' (by omega) (by omega)
  have g10 : m'.reg (Fin.ofNat 32 10) = ip m (a + b + 0) + w 11 := by
    rd hm' 10
    simp only [Sym.eval_bin, BinOp.eval, s240, s352, s360, ip, w, Nat.add_zero]
    bv_omega
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (c - 1 - 0) + w 12 := by
    rd hm' 11
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 23 (by decide), r23, s224,
      ix24_eval]
    rw [w24n (by omega)]; simp only [ip, pmk, w, Nat.sub_zero]; bv_omega
  have g15 : m'.reg (Fin.ofNat 32 15) = ip m (a + b + (c - (a + b)) / 2) + w 11 := by
    rd hm' 15
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 23 (by decide), r23,
      v 26 (by decide), r26, s376, s240, s352, s360, W5.w_sub2 hbc (by omega),
      w_srl1 (show c - (a + b) < 2 ^ 64 by omega), ix24_eval]
    rw [w24n (by omega)]; simp only [ip, w]; bv_omega
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s5F_iff.mpr ⟨g, D, s, a, b, c, 0, hpre, he, hst.1, hlv, hok, hsl',
      ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, ?_, by omega⟩, g10, g11, g14, g15, g23, trivial⟩
    rw [revAt_zero]; exact hs.keep hst.2
  · simp only [bS5, bRo5, h2r, h3r]
    simp only [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28, sE_of hsl', sE_of hsl, hE',
      sl9_of hsl' (off := 384) (v := 2 * b) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 384) (v := 2 * b) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 328) (v := a + b) (by simp [S5.slots]) (by omega),
      sl9_of hsl' (off := 376) (v := a) (by simp [S5.slots]) (by omega),
      sl9_of hsl (off := 376) (v := a) (by simp [S5.slots]) (by omega),
      rg9_of g23 (by omega), rg9_of r23 (by omega),
      rg9_ip hpre g10 (by omega) (by omega), rg9_ip hpre g15 (by omega) (by omega)]
    omega

end ZesuExec.Fn.SortBlock.C9057
