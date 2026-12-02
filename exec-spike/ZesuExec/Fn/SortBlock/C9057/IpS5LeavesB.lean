import ZesuExec.Fn.SortBlock.C9057.IpS5LeavesA

/-!
# `sort.block.block__anon_9057`: segment 5's search comparator calls (S33; plan 380, 382, 384)

`findFirstForward`'s skip loop `B9057+0x7a50` → `lt(items[c + skip - 1], value)` → `B9057+0x7a70`,
and `binaryFirst`'s two copies `B9057+0x7a94`, `B9057+0x7af8` → `lt(items[curr + size/2], value)` →
`B9057+0x7ac4`, `B9057+0x7b28` (`callR_pre`/`callR_post`: the value is the frame copy at 12944).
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

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7a50_0 : LeafGoal B9057.plan B9057.plan.cuts[380]! (B9057.plan.leaves addr% B9057 + 0x7a50)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, hrd, hit, hb0, hv, hbel, hbc, hd1, hcd⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hr' := hr
  simp only [S5.regs, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r19, r20, r24, r26, r9, r18, r22, r27, -⟩ := hr'
  have v := envF_vars cfg m mh
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hit' : ItIs9 m m' Gi := hit.keep fun _ _ _ _ => hall _
  have hv' : ValIs9 m m' Gi a := hv.keep fun _ _ _ _ => hall _
  have hsl' := SlotsAre.same hall hsl
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B9057 + 0x7a70 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g11 : m'.reg 11 = frame cfg m + w 12944 := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl]
    rd hm' 11; simp [Sym.eval, envF, entryEnv, Env.base]
  have g23 : m'.reg (Fin.ofNat 32 23) = w (c + d) := by
    rd hm' 23
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), v 9 (by decide), r22, r9, w_add]
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (c + d - 1)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl]
    rd hm' 10
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 18 (by decide), v 22 (by decide),
      v 9 (by decide), r18, r22, r9, w_add, ix24_eval]
    rw [w24n (by omega), ip_pmk (by omega) (by omega)]
  have hkr := ip_regs_keep hm' (l := S5.regs m g D s a b c d .fs) (by rfl) hr
  have hR' : RegsAre m' (S5.regs m g D s a b c d .fr) := by
    obtain ⟨k19, k20, k24, k26, k9, k18, k22, k27, -⟩ := hkr
    exact ⟨k19, k20, k24, k26, k9, k18, k22, g23, k27, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callR_pre hpre hst.1 hit' (by omega) hv' g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq := callR_post hpre hst.1 hit' (by omega) hv' g10 g11 hpost
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x7a70 := by rw [hq.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' := slots_keepF hq.2.2.2.2.1 (by rfl) hsl'
  all_goals have hR'' : RegsAre m'' (S5.regs m g D s a b c d .fr) := regs_saved hq.2.2.2.1 (by rfl) hR'
  · exact hpc''
  · exact s5F_iff.mpr ⟨g, D, s, a, b, c, d, hpre, hpc'', hq.1, hlv, hok, hS'',
      ⟨Gs, Gi, ⟨hrd, hit'.keep hq.2.2.2.2.2, hb0, vcr_keep hq.2.2.2.2.1 hv', hbel, hbc, hd1, hcd⟩, hq.2.1⟩,
      hR''⟩
  · have hR2 := hR''
    simp only [S5.regs, RegsAre, List.cons_append, List.nil_append] at hR2
    obtain ⟨q19, q20, -, -, q9, -, q22, -⟩ := hR2
    simp only [bS5, ltC, AeLessThan.bound]
    rw [bSr5_of hS'' hlv hl28 q19 q20 (by omega) (by omega), bSr5_of hsl hlv hl28 r19 r20 (by omega) (by omega),
      sE_of hS'', sE_of hsl, rg9_of q22 (by omega), rg9_of q9 (by omega), rg9_of r22 (by omega),
      rg9_of r9 (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7a94_0 : LeafGoal B9057.plan B9057.plan.cuts[382]! (B9057.plan.leaves addr% B9057 + 0x7a94)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hrd, hit, hb0, hv, hbel, hbc, hd1, hcd⟩, hnb⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hr' := hr
  simp only [S5.regs, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r19, r20, r24, r26, r9, r18, r23, -⟩ := hr'
  have v := envF_vars cfg m mh
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hit' : ItIs9 m m' Gi := hit.keep fun _ _ _ _ => hall _
  have hv' : ValIs9 m m' Gi a := hv.keep fun _ _ _ _ => hall _
  have hsl' := SlotsAre.same hall hsl
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B9057 + 0x7ac4 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g11 : m'.reg 11 = frame cfg m + w 12944 := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl]
    rd hm' 11; simp [Sym.eval, envF, entryEnv, Env.base]
  have g22 : m'.reg (Fin.ofNat 32 22) = w (d / 2) := by
    rd hm' 22
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 9 (by decide), r9]
    exact w_srl1 (by omega)
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (c + d / 2)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl]
    rd hm' 10
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 18 (by decide), v 23 (by decide),
      v 9 (by decide), r18, r23, r9, w_srl1 (show d < 2 ^ 64 by omega), ix24_eval]
    rw [w24n (by omega), w24n (by omega), BitVec.add_assoc, w_add, cfgE]; congr 2; omega
  have hkr := ip_regs_keep hm' (l := S5.regs m g D s a b c d .bn) (by rfl) hr
  have hR' : RegsAre m' (S5.regs m g D s a b c d .bnr) := by
    obtain ⟨k19, k20, k24, k26, k9, k18, k23, -⟩ := hkr
    exact ⟨k19, k20, k24, k26, k9, k18, g22, k23, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callR_pre hpre hst.1 hit' (by omega) hv' g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq := callR_post hpre hst.1 hit' (by omega) hv' g10 g11 hpost
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x7ac4 := by rw [hq.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' := slots_keepF hq.2.2.2.2.1 (by rfl) hsl'
  all_goals have hR'' : RegsAre m'' (S5.regs m g D s a b c d .bnr) := regs_saved hq.2.2.2.1 (by rfl) hR'
  · exact hpc''
  · exact s5F_iff.mpr ⟨g, D, s, a, b, c, d, hpre, hpc'', hq.1, hlv, hok, hS'',
      ⟨Gs, Gi, ⟨hrd, hit'.keep hq.2.2.2.2.2, hb0, vcr_keep hq.2.2.2.2.1 hv', hbel, hbc, hd1, hcd⟩, hnb,
        hq.2.1⟩, hR''⟩
  · have hR2 := hR''
    simp only [S5.regs, RegsAre, List.cons_append, List.nil_append] at hR2
    obtain ⟨q19, q20, -, -, q9, -, -, -⟩ := hR2
    simp only [bS5, ltC, AeLessThan.bound]
    rw [bSr5_of hS'' hlv hl28 q19 q20 (by omega) (by omega), bSr5_of hsl hlv hl28 r19 r20 (by omega) (by omega),
      rg9_of q9 (by omega), rg9_of r9 (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7af8_0 : LeafGoal B9057.plan B9057.plan.cuts[384]! (B9057.plan.leaves addr% B9057 + 0x7af8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hrd, hit, hb0, hv, hbel, hbc, hd1, hcd⟩, hnb⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hr' := hr
  simp only [S5.regs, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r19, r20, r24, r26, r9, r18, r23, -⟩ := hr'
  have v := envF_vars cfg m mh
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hit' : ItIs9 m m' Gi := hit.keep fun _ _ _ _ => hall _
  have hv' : ValIs9 m m' Gi a := hv.keep fun _ _ _ _ => hall _
  have hsl' := SlotsAre.same hall hsl
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B9057 + 0x7b28 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g11 : m'.reg 11 = frame cfg m + w 12944 := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl]
    rd hm' 11; simp [Sym.eval, envF, entryEnv, Env.base]
  have g22 : m'.reg (Fin.ofNat 32 22) = w (d / 2) := by
    rd hm' 22
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 9 (by decide), r9]
    exact w_srl1 (by omega)
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (c + d / 2)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl]
    rd hm' 10
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 18 (by decide), v 23 (by decide),
      v 9 (by decide), r18, r23, r9, w_srl1 (show d < 2 ^ 64 by omega), ix24_eval]
    rw [w24n (by omega), w24n (by omega), BitVec.add_assoc, w_add, cfgE]; congr 2; omega
  have hkr := ip_regs_keep hm' (l := S5.regs m g D s a b c d .bn) (by rfl) hr
  have hR' : RegsAre m' (S5.regs m g D s a b c d .bnr) := by
    obtain ⟨k19, k20, k24, k26, k9, k18, k23, -⟩ := hkr
    exact ⟨k19, k20, k24, k26, k9, k18, g22, k23, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callR_pre hpre hst.1 hit' (by omega) hv' g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq := callR_post hpre hst.1 hit' (by omega) hv' g10 g11 hpost
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x7b28 := by rw [hq.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' := slots_keepF hq.2.2.2.2.1 (by rfl) hsl'
  all_goals have hR'' : RegsAre m'' (S5.regs m g D s a b c d .bnr) := regs_saved hq.2.2.2.1 (by rfl) hR'
  · exact hpc''
  · exact s5F_iff.mpr ⟨g, D, s, a, b, c, d, hpre, hpc'', hq.1, hlv, hok, hS'',
      ⟨Gs, Gi, ⟨hrd, hit'.keep hq.2.2.2.2.2, hb0, vcr_keep hq.2.2.2.2.1 hv', hbel, hbc, hd1, hcd⟩, hnb,
        hq.2.1⟩, hR''⟩
  · have hR2 := hR''
    simp only [S5.regs, RegsAre, List.cons_append, List.nil_append] at hR2
    obtain ⟨q19, q20, -, -, q9, -, -, -⟩ := hR2
    simp only [bS5, ltC, AeLessThan.bound]
    rw [bSr5_of hS'' hlv hl28 q19 q20 (by omega) (by omega), bSr5_of hsl hlv hl28 r19 r20 (by omega) (by omega),
      rg9_of q9 (by omega), rg9_of r9 (by omega)]
    omega

end ZesuExec.Fn.SortBlock.C9057
