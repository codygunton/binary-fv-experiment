import ZesuExec.Fn.SortBlock.C9057.IpS5LeavesC

/-!
# `sort.block.block__anon_9057`: `findFirstForward`'s skip-loop return (S33; plan 381)

`B9057+0x7a70` after `lt(items[c + skip - 1], value)`: false → `binaryFirst` over `[c, c + skip)`
(`B9057+0x7af8`); true and `c + skip < E - skip` → the next round (`B9057+0x7a50`); true and
`c + skip ≥ E` → the rotation at `idx = E` (`B9057+0x7b50`); true otherwise → `binaryFirst` over
`[c + skip, E)` (`B9057+0x7a94`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR sS sR w_ult w_add)

set_option maxRecDepth 8000

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

theorem div_pred9 {x d : Nat} (hd : 1 ≤ d) (hx : d ≤ x) : (x - d) / d + 1 = x / d := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + d := ⟨x - d, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_div_right _ (by omega)]

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7a70_0 : LeafGoal B9057.plan B9057.plan.cuts[381]! (B9057.plan.leaves addr% B9057 + 0x7a70)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hrd, hit, hb0, hv, hbel, hbc, hd1, hcd⟩, h10⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have hbF := hrd.2.2
  have hE' := sE_toNat hlv hl28 hrd.1
  have hr' := hr
  simp only [S5.regs, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r19, r20, r24, r26, r9, r18, r22, r23, r27, -⟩ := hr'
  have v := envF_vars cfg m mh
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hit' : ItIs9 m m' Gi := hit.keep fun _ _ _ _ => hall _
  have hv' : ValIs9 m m' Gi a := hv.keep fun _ _ _ _ => hall _
  have hsl' := SlotsAre.same hall hsl
  have s248 : (Sym.init 0 248 8).eval (envF cfg m mh) = ptr m := lvSlot hsl (by simp [s5B, i1B, Lv.slots, lvBase])
  have g23 : m'.reg (Fin.ofNat 32 23) = w c := by rd hm' 23; simp only [Sym.eval_var, v 22 (by decide), r22]
  have g18 : m'.reg (Fin.ofNat 32 18) = ptr m := by rd hm' 18; exact s248
  obtain ⟨k19, k20, k24, k26, k9, -⟩ := ip_regs_keep hm'
    (l := [(19, w (2 * b)), (20, w (a + b)), (24, w (iE9 m D g)), (26, w b), (9, w d)]) (by rfl)
    ⟨r19, r20, r24, r26, r9, trivial⟩
  have hnb : NotBelow9 m g D Gi a (c + d) :=
    notbelow_mono9 (notbelow_of9 hrd.2.1 (x := c + d - 1) (by omega) hlt) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, a, b, c, d, hpre, he, hst.1, hlv, hok, hsl',
      ⟨Gs, Gi, ⟨hrd, hit', hb0, hv', hbel, hbc, hd1, hcd⟩, hnb⟩, k19, k20, k24, k26, k9, g18, g23, trivial⟩
  · simp only [bS5]
    rw [bSr5_of hsl' hlv hl28 k19 k20 (by omega) (by omega), bSr5_of hsl hlv hl28 r19 r20 (by omega) (by omega),
      rg9_of k9 (by omega), rg9_of r9 (by omega)]
    have := log2_lt28 (x := d) (by omega)
    generalize (sl9 m mh 12712 - rg9 mh 22) / d = q
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7a70_1 : LeafGoal B9057.plan B9057.plan.cuts[381]! (B9057.plan.leaves addr% B9057 + 0x7a70)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hrd, hit, hb0, hv, hbel, hbc, hd1, hcd⟩, h10⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have hbF := hrd.2.2
  have hE' := sE_toNat hlv hl28 hrd.1
  have hr' := hr
  simp only [S5.regs, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r19, r20, r24, r26, r9, r18, r22, r23, r27, -⟩ := hr'
  have v := envF_vars cfg m mh
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_var, v 23 (by decide), v 27 (by decide), v 24 (by decide), r23, r27, r24] at c2
  rw [w_ult (by omega) (by omega)] at c2
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at c2
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hit' : ItIs9 m m' Gi := hit.keep fun _ _ _ _ => hall _
  have hv' : ValIs9 m m' Gi a := hv.keep fun _ _ _ _ => hall _
  have hsl' := SlotsAre.same hall hsl
  have s248 : (Sym.init 0 248 8).eval (envF cfg m mh) = ptr m := lvSlot hsl (by simp [s5B, i1B, Lv.slots, lvBase])
  have g22 : m'.reg (Fin.ofNat 32 22) = w (c + d) := by rd hm' 22; simp only [Sym.eval_var, v 23 (by decide), r23]
  obtain ⟨k19, k20, k24, k26, k9, k18, k27, -⟩ := ip_regs_keep hm'
    (l := [(19, w (2 * b)), (20, w (a + b)), (24, w (iE9 m D g)), (26, w b), (9, w d), (18, pmk m 24),
      (27, w (iE9 m D g - d))]) (by rfl) ⟨r19, r20, r24, r26, r9, r18, r27, trivial⟩
  have hbl' : Below9 Gi a (a + b) (c + d) := by
    have := below_ext9 hrd.2.1 (x := c + d - 1) hbel (by omega) (by omega) (by omega) hlt
    rwa [show c + d - 1 + 1 = c + d by omega] at this
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, a, b, c + d, d, hpre, he, hst.1, hlv, hok, hsl',
      ⟨Gs, Gi, hrd, hit', hb0, hv', hbl', by omega, hd1, by omega⟩, k19, k20, k24, k26, k9, k18, g22, k27, trivial⟩
  · simp only [bS5]
    rw [bSr5_of hsl' hlv hl28 k19 k20 (by omega) (by omega), bSr5_of hsl hlv hl28 r19 r20 (by omega) (by omega),
      rg9_of k9 (by omega), rg9_of r9 (by omega), rg9_of g22 (by omega), rg9_of r22 (by omega),
      sE_of hsl', sE_of hsl, hE']
    have key : (iE9 m D g - (c + d)) / d + 1 = (iE9 m D g - c) / d := by
      rw [show iE9 m D g - (c + d) = iE9 m D g - c - d by omega]; exact div_pred9 hd1 (by omega)
    generalize (iE9 m D g - (c + d)) / d = q1 at key ⊢
    generalize (iE9 m D g - c) / d = q0 at key ⊢
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7a70_2 : LeafGoal B9057.plan B9057.plan.cuts[381]! (B9057.plan.leaves addr% B9057 + 0x7a70)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hrd, hit, hb0, hv, hbel, hbc, hd1, hcd⟩, h10⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have hbF := hrd.2.2
  have hE' := sE_toNat hlv hl28 hrd.1
  have hr' := hr
  simp only [S5.regs, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r19, r20, r24, r26, r9, r18, r22, r23, r27, -⟩ := hr'
  have v := envF_vars cfg m mh
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_var, v 23 (by decide), v 27 (by decide), v 24 (by decide), r23, r27, r24] at c2
  rw [w_ult (by omega) (by omega)] at c2
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at c2
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, Sym.eval_var, v 23 (by decide), v 27 (by decide), v 24 (by decide), r23, r27, r24] at c3
  rw [w_ult (by omega) (by omega)] at c3
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at c3
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hit' : ItIs9 m m' Gi := hit.keep fun _ _ _ _ => hall _
  have hv' : ValIs9 m m' Gi a := hv.keep fun _ _ _ _ => hall _
  have hsl' := SlotsAre.same hall hsl
  have s248 : (Sym.init 0 248 8).eval (envF cfg m mh) = ptr m := lvSlot hsl (by simp [s5B, i1B, Lv.slots, lvBase])
  have g23 : m'.reg (Fin.ofNat 32 23) = w (iE9 m D g) := by rd hm' 23; simp only [Sym.eval_var, v 24 (by decide), r24]
  obtain ⟨k19, k20, k26, -⟩ := ip_regs_keep hm'
    (l := [(19, w (2 * b)), (20, w (a + b)), (26, w b)]) (by rfl) ⟨r19, r20, r26, trivial⟩
  have hcE : c + d = iE9 m D g := by omega
  have hbl' : Below9 Gi a (a + b) (iE9 m D g) := by
    have := below_ext9 hrd.2.1 (x := c + d - 1) hbel (by omega) (by omega) (by omega) hlt
    rwa [show c + d - 1 + 1 = iE9 m D g by omega] at this
  have hnb : NotBelow9 m g D Gi a (iE9 m D g) := fun e h1 h2 => absurd h2 (by omega)
  have hsl'' : SlotsAre m' (frame cfg m) (s5B m g D s ++ S5.slots m a b (iE9 m D g) .ro) := hsl'
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, a, b, iE9 m D g, d, hpre, he, hst.1, hlv, hok, hsl'',
      ⟨Gs, Gi, ⟨hrd, hb0, hbl', hnb, by omega, Nat.le_refl _⟩, hit'⟩, k19, k20, g23, k26, trivial⟩
  · simp only [bS5, bRo5]
    rw [bSr5_of hsl hlv hl28 r19 r20 (by omega) (by omega), bE5_s5 hsl'' hlv hl28, sE_of hsl'', sE_of hsl, hE',
      rg9_of k19 (by omega), rg9_of k20 (by omega), rg9_of g23 (by omega), rg9_of k26 (by omega),
      rg9_of r9 (by omega), rg9_of r22 (by omega),
      sl9_of hsl'' (off := 376) (v := a) (by simp [S5.slots]) (by omega)]
    generalize (iE9 m D g - c) / d = q0
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7a70_3 : LeafGoal B9057.plan B9057.plan.cuts[381]! (B9057.plan.leaves addr% B9057 + 0x7a70)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hrd, hit, hb0, hv, hbel, hbc, hd1, hcd⟩, h10⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have hbF := hrd.2.2
  have hE' := sE_toNat hlv hl28 hrd.1
  have hr' := hr
  simp only [S5.regs, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r19, r20, r24, r26, r9, r18, r22, r23, r27, -⟩ := hr'
  have v := envF_vars cfg m mh
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_var, v 23 (by decide), v 27 (by decide), v 24 (by decide), r23, r27, r24] at c2
  rw [w_ult (by omega) (by omega)] at c2
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at c2
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, Sym.eval_var, v 23 (by decide), v 27 (by decide), v 24 (by decide), r23, r27, r24] at c3
  rw [w_ult (by omega) (by omega)] at c3
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at c3
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hit' : ItIs9 m m' Gi := hit.keep fun _ _ _ _ => hall _
  have hv' : ValIs9 m m' Gi a := hv.keep fun _ _ _ _ => hall _
  have hsl' := SlotsAre.same hall hsl
  have s248 : (Sym.init 0 248 8).eval (envF cfg m mh) = ptr m := lvSlot hsl (by simp [s5B, i1B, Lv.slots, lvBase])
  have g9 : m'.reg (Fin.ofNat 32 9) = w (iE9 m D g - (c + d)) := by
    rd hm' 9
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 24 (by decide), v 23 (by decide), r24, r23]
    exact w_sub' (by omega) (by omega)
  have g18 : m'.reg (Fin.ofNat 32 18) = ptr m := by rd hm' 18; exact s248
  obtain ⟨k19, k20, k24, k26, k23, -⟩ := ip_regs_keep hm'
    (l := [(19, w (2 * b)), (20, w (a + b)), (24, w (iE9 m D g)), (26, w b), (23, w (c + d))]) (by rfl)
    ⟨r19, r20, r24, r26, r23, trivial⟩
  have hbl' : Below9 Gi a (a + b) (c + d) := by
    have := below_ext9 hrd.2.1 (x := c + d - 1) hbel (by omega) (by omega) (by omega) hlt
    rwa [show c + d - 1 + 1 = c + d by omega] at this
  have hnb : NotBelow9 m g D Gi a (c + d + (iE9 m D g - (c + d))) := fun e h1 h2 => absurd h2 (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, a, b, c + d, iE9 m D g - (c + d), hpre, he, hst.1, hlv, hok, hsl',
      ⟨Gs, Gi, ⟨hrd, hit', hb0, hv', hbl', by omega, by omega, by omega⟩, hnb⟩,
      k19, k20, k24, k26, g9, g18, k23, trivial⟩
  · simp only [bS5]
    rw [bSr5_of hsl' hlv hl28 k19 k20 (by omega) (by omega), bSr5_of hsl hlv hl28 r19 r20 (by omega) (by omega),
      rg9_of g9 (by omega), rg9_of r9 (by omega)]
    have := log2_lt28 (x := iE9 m D g - (c + d)) (by omega)
    generalize (sl9 m mh 12712 - rg9 mh 22) / d = q
    omega

end ZesuExec.Fn.SortBlock.C9057
