import ZesuExec.Fn.SortBlock.C9057.IpS5Lib

/-!
# `sort.block.block__anon_9057`: segment 5's insertion-sort and `pull`-loop leaves (S33; plan 372–377)

`B9057+0x7804` → `B9057+0x780c` (the inner loop starts at `j = i`, `insIn_start`), `B9057+0x780c` →
the comparator → `B9057+0x781c` (`call_pre`/`call_post` on items `bs+j`, `bs+j-1`),
`B9057+0x7924` → `B9057+0x7950` (`pull[0]`), `B9057+0x7930` → `B9057+0x7950` (`pull[1]`) or the
level's end `B9057+0x19c0` (`endB`, `MInv (2g)`).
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

/-! ## The insertion sort's heads -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7804_0 : LeafGoal B9057.plan B9057.plan.cuts[372]! (B9057.plan.leaves addr% B9057 + 0x7804)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨hs5, Gc, Gi, hend, hins, hit, ha1, han⟩ := hP
  have hl28 := lvLen hpre
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have hr' := hr
  simp only [S5.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r20, r21, r27, -⟩ := hr'
  have v := envF_vars cfg m mh
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hsl' := SlotsAre.same hall hsl
  have hit' : ItIs9 m m' Gi := hit.keep fun _ _ _ _ => hall _
  have g19 : m'.reg (Fin.ofNat 32 19) = ip m (iB m D g s + a - 1) := by
    rd hm' 19; simp only [Sym.eval_var, v 9 (by decide), r9]
  have g22 : m'.reg (Fin.ofNat 32 22) = w (2 ^ 64 - a) := by
    rd hm' 22; simp only [Sym.eval_var, v 21 (by decide), r21]
  obtain ⟨k9, k18, k20, k21, k27, -⟩ := ip_regs_keep hm' (l := S5.regs m g D s a b c d .ih) (by rfl) hr
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, a, a, c, d, hpre, he, hst.1, hlv, hok, hsl',
      ⟨hs5, Gc, Gi, hend, insIn_start hins han, hit', ha1⟩, k9, k18, k20, k21, k27, g19, g22, trivial⟩
  · simp only [bS5, bIs5]
    rw [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28, bRd5_of hsl', bRd5_of hsl,
      rg9_of k18 (by omega), rg9_of k20 (by omega), rgN9_of g22 (by omega) (by omega),
      rg9_of r18 (by omega), rg9_of r20 (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_780c_0 : LeafGoal B9057.plan B9057.plan.cuts[373]! (B9057.plan.leaves addr% B9057 + 0x780c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨hs5, Gc, Gi, hend, hins, hit, hb1⟩ := hP
  have hl28 := lvLen hpre
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have hFL : iF m D g s ≤ lS m D g := ipFind_le hok.2 hok.1
  have hLn := (C10553.lS_bounds hlv).2
  have ⟨hji, hin⟩ : b ≤ a ∧ a < iF m D g s - iB m D g s := by
    obtain ⟨-, -, -, -, hji, hin⟩ := hins; exact ⟨hji, hin⟩
  have hr' := hr
  simp only [S5.regs, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r9, r18, r20, r21, r27, r19, r22, -⟩ := hr'
  have v := envF_vars cfg m mh
  refine ⟨by simp, by dsimp only; simp only [bS5, bIs5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hsl' := SlotsAre.same hall hsl
  have hit' : ItIs9 m m' Gi := hit.keep fun _ _ _ _ => hall _
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B9057 + 0x781c := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (iB m D g s + b)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl]
    rd hm' 10
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 19 (by decide), r19]
    rw [show iB m D g s + b - 1 = iB m D g s + b - 1 from rfl, ip_next (by omega) (by omega)]
  have g11 : m'.reg 11 = ptr m + w (cfg.E * (iB m D g s + b - 1)) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl]
    rd hm' 11
    simp only [Sym.eval_var, v 19 (by decide), r19, ip, cfgE]
  have hkr := ip_regs_keep hm' (l := S5.regs m g D s a b c d .ij) (by rfl) hr
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hit' (by omega) (by omega) (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq := call_post hpre hst.1 hit' (e1 := iB m D g s + b) (e0 := iB m D g s + b - 1) (by omega) (by omega) g10 g11 hpost
  all_goals have hfk := call_frame hpre hst.1 hpost
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x781c := by rw [hq.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' := slots_keepF hfk (by rfl) hsl'
  all_goals have hR'' : RegsAre m'' (S5.regs m g D s a b c d .ij) := regs_saved hq.2.2.2.2 (by rfl) hkr
  · exact hpc''
  · exact s5F_iff.mpr ⟨g, D, s, a, b, c, d, hpre, hpc'', hq.1, hlv, hok, hS'',
      ⟨hs5, Gc, Gi, hend, hins, hq.2.1, hb1, hq.2.2.1⟩, hR''⟩
  · have hR2 := hR''
    simp only [S5.regs, RegsAre, List.cons_append, List.nil_append] at hR2
    obtain ⟨q9, q18, q20, q21, q27, q19, q22, -⟩ := hR2
    simp only [bS5, bIs5, ltC, AeLessThan.bound]
    rw [bE5_s5 hS'' hlv hl28, bE5_s5 hsl hlv hl28, bRd5_of hS'', bRd5_of hsl,
      rg9_of q18 (by omega), rg9_of q20 (by omega), rgN9_of q22 (by omega) (by omega),
      rg9_of r18 (by omega), rg9_of r20 (by omega), rgN9_of r22 (by omega) (by omega)]
    omega

/-! ## The `pull` loop: before it and after `pull[p]` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7924_0 : LeafGoal B9057.plan B9057.plan.cuts[375]! (B9057.plan.leaves addr% B9057 + 0x7924)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  have hl28 := lvLen hpre
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hsl' : SlotsAre m' (frame cfg m) (s5B m g D s ++ S5.slots m 0 b c .pl) := SlotsAre.same hall hsl
  have g11 : m'.reg (Fin.ofNat 32 11) = w (1 - 0) := by rd hm' 11; rfl
  have g12 : m'.reg (Fin.ofNat 32 12) = frame cfg m + w (12680 + 40 * 0) := by
    rd hm' 12; simp [Sym.eval, envF, entryEnv, Env.base]
  obtain ⟨k27, -⟩ := ip_regs_keep hm' (l := S5.regs m g D s a b c d .rd0) (by rfl) hr
  obtain ⟨Gs, hB, hit⟩ := hP
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, 0, b, c, d, hpre, he, hst.1, hlv, hok, hsl',
      .inl ⟨rfl, Gs, hB, hit.keep fun _ _ _ _ => hall _⟩, g11, g12, k27, trivial⟩
  · simp only [bS5]
    rw [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28, bRd5_of hsl', bRd5_of hsl, rg9_of g11 (by omega)]
    omega

/-- `pd`'s flag (slot 312) and `p`. -/
theorem pd_flag {pc : Nat} {m mh : Machine} (hA : (s5F pc .pd).A m mh) :
    ∃ a, a ≤ 1 ∧ (Sym.init 0 312 8).eval (envF cfg m mh) = w (1 - a) := by
  obtain ⟨g, D, s, a, b, c, d, -, -, -, -, -, hsl, hP, -⟩ := s5F_iff.mp hA
  exact ⟨a, hP.1, lvSlot hsl (by simp [S5.slots])⟩

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7930_0 : LeafGoal B9057.plan B9057.plan.cuts[376]! (B9057.plan.leaves addr% B9057 + 0x7930)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨ha, G, hG, hit⟩ := hP
  have hl28 := lvLen hpre
  have s312 : (Sym.init 0 312 8).eval (envF cfg m mh) = w (1 - a) := lvSlot hsl (by simp [S5.slots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s312] at hc0
  have ha0 : a = 0 := by
    rcases (show a = 0 ∨ a = 1 by omega) with h | h
    · exact h
    · subst h; exact absurd hc0 (by decide)
  subst ha0
  have u312 : sl9 m mh 312 = 1 := sl9_of hsl (v := 1 - 0) (by simp [S5.slots]) (by omega)
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hsl' : SlotsAre m' (frame cfg m) (s5B m g D s ++ S5.slots m 1 b c .pl) :=
    SlotsAre.same hall (slots_sub (L := s5B m g D s) (fun p hp => List.mem_append_left _ hp) hsl)
  have g11 : m'.reg (Fin.ofNat 32 11) = w (1 - 1) := by rd hm' 11; rfl
  have g12 : m'.reg (Fin.ofNat 32 12) = frame cfg m + w (12680 + 40 * 1) := by
    rd hm' 12; simp [Sym.eval, envF, entryEnv, Env.base]
  obtain ⟨k27, -⟩ := ip_regs_keep hm' (l := S5.regs m g D s 0 b c d .pd) (by rfl) hr
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, 1, b, c, d, hpre, he, hst.1, hlv, hok, hsl',
      .inr ⟨rfl, G, hG, hit.keep fun _ _ _ _ => hall _⟩, g11, g12, k27, trivial⟩
  · simp only [bS5]
    rw [bE5_s5 hsl' hlv hl28, bE5_s5 (L := S5.slots m 0 b c .pd) hsl hlv hl28, rg9_of g11 (by omega), u312]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7930_1 : LeafGoal B9057.plan B9057.plan.cuts[376]! (B9057.plan.leaves addr% B9057 + 0x7930)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨ha, G, hG, hit⟩ := hP
  have hl28 := lvLen hpre
  have s312 : (Sym.init 0 312 8).eval (envF cfg m mh) = w (1 - a) := lvSlot hsl (by simp [S5.slots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s312] at hc0
  have ha1 : a = 1 := by
    rcases (show a = 0 ∨ a = 1 by omega) with h | h
    · subst h; exact absurd hc0 (by decide)
    · exact h
  subst ha1
  have u312 : sl9 m mh 312 = 0 := sl9_of hsl (v := 1 - 1) (by simp [S5.slots]) (by omega)
  have s104 := lvSlot hsl (off := 104) (v := w (len m)) (by simp [s5B, i1B, Lv.slots, lvBase])
  have s120 := lvSlot hsl (off := 120) (v := w D) (by simp [s5B, i1B, Lv.slots, lvBase])
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hsub : SlotsAre mh (frame cfg m) (Lv.slots m g D .endB) := slots_sub (fun p hp => by
    simp only [Lv.slots, s5B, i1B, List.mem_append, List.mem_cons] at hp ⊢
    rcases hp with h | h | h | h <;> simp_all) hsl
  have hsl' : SlotsAre m' (frame cfg m) (Lv.slots m g D .endB) := SlotsAre.same hall hsub
  have g18 : m'.reg (Fin.ofNat 32 18) = w (len m) := by rd hm' 18; exact s104
  have g22 : m'.reg (Fin.ofNat 32 22) = w D := by rd hm' 22; exact s120
  obtain ⟨k27, -⟩ := ip_regs_keep hm' (l := S5.regs m g D s 1 b c d .pd) (by rfl) hr
  exit_intro
  all_goals dsimp only
  · exact he
  · exact lvF_iff.mpr ⟨g, D, hpre, he, hst.1, hlv, hsl', ⟨G, by simp only [Lv.done, if_true]; exact hG,
      hit.keep fun _ _ _ _ => hall _⟩,
      g18, g22, k27, trivial⟩
  · unfold bLe
    rw [show slS m m' = lS m D g from lvSlS hsl' (by simp [Lv.slots]) hlv hl28]
    simp only [bS5]
    rw [bE5_s5 hsl hlv hl28, u312]
    omega

end ZesuExec.Fn.SortBlock.C9057
