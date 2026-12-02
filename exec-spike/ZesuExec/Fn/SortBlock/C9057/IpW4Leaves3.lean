import ZesuExec.Fn.SortBlock.C9057.IpW4Leaves2
import ZesuExec.Fn.SortBlock.C9057.IpS3Leaves1

/-!
# `sort.block.block__anon_9057`: the final `mergeExternal` loop (S33 wave 2, W4)

* `e0` (`B9057+0x73cc`) → `e1` (`B9057+0x7414`): the loop's addresses, no B element taken yet;
* `e1` → `lt(items[la + ll + bi], cache[ai])` → `e2` (`B9057+0x7428`) (`callE_pre`/`callE_post`);
* `e2`: one element copied (`elToItems`): from the cache (`mergeAtX_takeX`; → `e0`, or the merge's end
  `B9057+0x496c` when `lastA` is used up) or from `B` (`mergeAtX_takeY`; → `e1`, or `B9057+0x496c` when
  `B` is used up).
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

namespace W4
/-- The witness with `x 10 = a`, `x 11 = b`. -/
def nx (x : Vars) (a b : Nat) : Vars := vars13 (fun i => if i = 10 then a else if i = 11 then b else x i)
theorem nx_tail (x : Vars) (a b : Nat) : ∀ j, 13 ≤ j → nx x a b j = 0 := vars13_tail _

/-- One element written at `k`. -/
theorem row_cpy1 {E : Nat} (G Gs : Nat → Nat → Byte) (k s : Nat) (z : Nat) :
    row E (cpyG G Gs k s 1) z = if z = k then row E Gs s else row E G z := by
  by_cases hz : z = k
  · subst hz; rw [if_pos rfl, C10553.row_cpyG_in _ _ (Nat.le_refl _) (by omega), Nat.sub_self, Nat.add_zero]
  · rw [if_neg hz]; exact C10553.row_cpyG_out _ _ (by omega)
end W4

set_option maxHeartbeats 400000 in
theorem B9057.leaf_73cc_0 : LeafGoal B9057.plan B9057.plan.cuts[362]! (B9057.plan.leaves addr% B9057 + 0x73cc)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r15, r18, r19, r22, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hix, hmx, h10, h11⟩ := hP
  have h11' : x 11 < ye m x - (yla m x + yll m x) := by rw [s4_len_rowsAt] at h11; exact h11
  refine ⟨by simp, by simp only [S4.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hcom' := (lvStepF hpre hcom hm' hso ⟨rfl, rfl, rfl, rfl⟩).1
  have hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := fun j _ => hall _
  have hsl' := slots_frame hk (by simp [S4.slots, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  have e27 : (Sym.var 27).eval (envF cfg m mh) = ip m 0 := by
    rw [vF (by decide) r27]; simp [ip]
  have g9 : m'.reg (Fin.ofNat 32 9) = ip m (0 + (yla m x + x 10 + x 11)) :=
    (Rotate.reg_at hm' 9).trans (addIp e27 (w24s (vF (by decide) r18) (by omega)))
  have g20 : m'.reg (Fin.ofNat 32 20) = cpk m (0 + x 10) :=
    (Rotate.reg_at hm' 20).trans (addCpk cpkS (w24s (vF (by decide) r19) (by omega)))
  have g21 : m'.reg (Fin.ofNat 32 21) = ip m (0 + (yla m x + yll m x + x 11)) :=
    (Rotate.reg_at hm' 21).trans (addIp e27 (w24s (vF (by decide) r15) (by omega)))
  have g10' : m'.reg (Fin.ofNat 32 10) = w 0 := Rotate.reg_at hm' 10
  have g10 : m'.reg (Fin.ofNat 32 10) = neg 0 := g10'.trans (by decide)
  have g24 : m'.reg (Fin.ofNat 32 24) = w (yla m x + yll m x + x 11) - w (ye m x) := by
    rw [Rotate.reg_at hm' 24]
    show mh.reg (Fin.ofNat 32 22) + mh.reg (Fin.ofNat 32 15) = _
    rw [r22, r15]; exact C10553.neg_add_w (by omega)
  rw [Nat.zero_add] at g9 g20 g21
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s4F_of (ph := .e1) (set12 x 0) (vars13_tail _) hpre he hcom' hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs.keep fun _ _ _ _ => hall _, cache_frame hk hch, hri, hix,
        hmx, h10, h11⟩
    · exact ⟨g9, g10, (Rotate.reg_at hm' 18).trans r18, (Rotate.reg_at hm' 19).trans r19, g20, g21,
        (Rotate.reg_at hm' 22).trans r22, g24, (Rotate.reg_at hm' 25).trans r15,
        (Rotate.reg_at hm' 26).trans r26, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · have h208 : sN4 208 m mh = ye m x := s4sN hsl (by simp [S4.slots]) (by omega)
    have h208' : sN4 208 m m' = ye m x := s4sN hsl' (by simp [S4.slots]) (by omega)
    simp only [S4.bud, bF9, bI0_same hall, h208, h208']
    unfold rN4 tN4
    rw [(Rotate.reg_at hm' 18).trans r18, r18, g10']
    simp [w]

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7414_0 : LeafGoal B9057.plan B9057.plan.cuts[363]! (B9057.plan.leaves addr% B9057 + 0x7414)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r18, r19, r20, r21, r22, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hix, hmx, h10, h11⟩ := hP
  have h11' : x 11 + x 12 < ye m x - (yla m x + yll m x) := by rw [s4_len_rowsAt] at h11; exact h11
  refine ⟨by simp, by simp only [S4.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hcom' := (lvStepF hpre hcom hm' hso ⟨rfl, rfl, rfl, rfl⟩).1
  have hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := fun j _ => hall _
  have hsl' := slots_frame hk (by simp [S4.slots, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' G := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := cache_frame hk hch
  have hR : RegsAre m' (S4.regs m x .e2) := by
    simp only [S4.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 9).trans r9, (Rotate.reg_at hm' 18).trans r18, (Rotate.reg_at hm' 19).trans r19,
      (Rotate.reg_at hm' 20).trans r20, (Rotate.reg_at hm' 21).trans r21, (Rotate.reg_at hm' 22).trans r22,
      (Rotate.reg_at hm' 23).trans r10, (Rotate.reg_at hm' 24).trans r24, (Rotate.reg_at hm' 25).trans r25,
      (Rotate.reg_at hm' 26).trans r26, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  have g1 : m'.reg 1 = w addr% B9057 + 0x7428 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = ip m (yla m x + yll m x + x 11 + x 12) := (Rotate.reg_at hm' 10).trans r21
  have g11 : m'.reg 11 = cpk m (x 10) := (Rotate.reg_at hm' 11).trans r20
  have E1 : EAt m m' (m'.reg 10) G (yla m x + yll m x + x 11 + x 12) := .inl ⟨hs', by omega, g10⟩
  have E0 : EAt m m' (m'.reg 11) Ch (x 10) := .inr ⟨hC', by have := hmx.1; omega, g11⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · refine callE_pre hpre hcom' E1 E0 ?_ (by unfold RetAligned; rw [g1]; decide)
    rw [g10, g11]; intro e
    have a := (E1.range hpre 0 (by decide)).2
    have b := (E0.range hpre 0 (by decide)).2
    rw [g10, e] at a; rw [g11] at b
    have hd := items_stack hpre
    have hst := (pre_stack hpre).2.2.1
    rw [cfg_stack] at hd
    simp only [cfgE] at *
    rcases a with ⟨a1, a2, a3⟩ | ⟨a, a'⟩ <;> rcases b with ⟨b1, b2, b3⟩ | ⟨b, b'⟩ <;> rcases hd with hd | hd <;> omega
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', h10'', hpc'', hcs, hfk, hik⟩ := callE_post hpre hcom' E1 E0 hpost
  all_goals have hsl'' := slots_frame hfk (by simp [S4.slots, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl'
  all_goals have hk'' := qRegsSaved hcs (by simp [S4.regs]) hR
  · rw [hpc'', g1]; decide
  · exact s4F_of (ph := .e2) (vars13 x) (vars13_tail x) hpre (by rw [hpc'', g1]; decide) hcom'' hlv hip hsl''
      ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs'.keep hik, cache_frame hfk hC', hri, hix, hmx, h10, h11, h10''⟩ hk''
  · have h208 : sN4 208 m mh = ye m x := s4sN hsl (by simp [S4.slots]) (by omega)
    have h208' : sN4 208 m m'' = ye m x := s4sN hsl'' (by simp [S4.slots]) (by omega)
    have hk3 := hk''
    simp only [S4.regs, RegsAre] at hk3
    obtain ⟨-, q18, -, -, -, -, q23, -⟩ := hk3
    simp only [S4.bud, bF9, W4.bI0_keep2 hsl hsl'', h208, h208']
    unfold rN4 tN4
    rw [q18, q23, r18, r10, C10553.neg_toNat (by omega)]
    simp only [ltC, AeLessThan.bound]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7428_0 : LeafGoal B9057.plan B9057.plan.cuts[364]! (B9057.plan.leaves addr% B9057 + 0x7428)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hix, ⟨h5, hma, hmx⟩, h10, h11, hres⟩ := hP
  have h11' : x 11 + x 12 < ye m x - (yla m x + yll m x) := by rw [s4_len_rowsAt] at h11; exact h11
  have hba : (yP m x).b2e ≤ yla m x := by
    have := hctx.2.2; obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := this; exact Nat.le_trans h hal
  have hge := res_eq hres (by simpa [SBool.eval, Sym.eval, BinOp.eval, envEl, entryEnv] using hc _ List.mem_cons_self)
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc1
  rw [show (S4.e2.env m mh).vars 19 = mh.reg (Fin.ofNat 32 19) from rfl,
    show (S4.e2.env m mh).vars 26 = mh.reg (Fin.ofNat 32 26) from rfl, r19, r26,
    show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, C10553.w_add_one,
    wNeIff (show x 10 + 1 < 2 ^ 64 by omega) (show yll m x < 2 ^ 64 by omega)] at hc1
  refine ⟨by simp, by simp only [S4.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hS', hC', hfk⟩ := elToItems hpre hcom hm' hso rfl rfl (s := 1) (rs := 20) (.inr ⟨rfl, rfl⟩) rfl rfl
    (k := yla m x + x 10 + x 11 + x 12) (e := x 10) (by omega) r9 (Gs := Ch)
    (fun o ho => by
      have := hch (x 10) (by omega) o (by simp only [cfgE]; omega)
      rw [r20, cpk, add_w_add]; exact this) hch hs
  have hsl' := slots_frame hfk (by simp [S4.slots, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  have hM := mergeAtX_takeX (Gm' := cpyG G Ch (yla m x + x 10 + x 11 + x 12) (x 10) 1) hma hmx h10
    (by rw [s4_len_rowsAt]; exact h11') hba (by rw [← Nat.add_assoc]; exact hge)
    (fun z => by rw [W4.row_cpy1, show yla m x + x 10 + (x 11 + x 12) = yla m x + x 10 + x 11 + x 12 by omega])
  have g15 : m'.reg (Fin.ofNat 32 15) = w (yla m x + yll m x + (x 11 + x 12)) := by
    rw [Rotate.reg_at hm' 15]
    show mh.reg (Fin.ofNat 32 25) - mh.reg (Fin.ofNat 32 23) = _
    rw [r25, r23, C10553.w_sub_neg (by omega)]; exact congrArg w (by omega)
  have g18 : m'.reg (Fin.ofNat 32 18) = w (yla m x + (x 10 + 1) + (x 11 + x 12)) := by
    rw [Rotate.reg_at hm' 18]
    show mh.reg (Fin.ofNat 32 18) - mh.reg (Fin.ofNat 32 23) + BitVec.ofNat 64 1 = _
    rw [r18, r23, C10553.w_sub_neg (by omega), C10553.w_add_one]; exact congrArg w (by omega)
  have g19 : m'.reg (Fin.ofNat 32 19) = w (x 10 + 1) := by
    rw [Rotate.reg_at hm' 19]
    show mh.reg (Fin.ofNat 32 19) + BitVec.ofNat 64 1 = _
    rw [r19, C10553.w_add_one]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s4F_of (ph := .e0) (W4.nx x (x 10 + 1) (x 11 + x 12)) (W4.nx_tail _ _ _) hpre he hcom' hlv hip hsl' ?_ ?_
    · refine ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hS', hC', hri, hix, ⟨h5, hM.1, hM.2⟩, ?_, ?_⟩
      · show x 10 + 1 < yll m x; exact Nat.lt_of_le_of_ne h10 hc1
      · show x 11 + x 12 < (yYf m x Gr).length; rw [s4_len_rowsAt]; exact h11'
    · exact ⟨g15, g18, g19, (Rotate.reg_at hm' 22).trans r22, (Rotate.reg_at hm' 26).trans r26,
        (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · have h208 : sN4 208 m mh = ye m x := s4sN hsl (by simp [S4.slots]) (by omega)
    have h208' : sN4 208 m m' = ye m x := s4sN hsl' (by simp [S4.slots]) (by omega)
    simp only [S4.bud, bF9, W4.bI0_keep2 hsl hsl', h208, h208']
    unfold rN4 tN4
    have := hmx.1
    rw [g18, r18, r23, C10553.neg_toNat (by omega), C10553.w_toNat (x := yla m x + (x 10 + 1) + (x 11 + x 12)) (by omega),
      C10553.w_toNat (x := yla m x + x 10 + x 11) (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7428_1 : LeafGoal B9057.plan B9057.plan.cuts[364]! (B9057.plan.leaves addr% B9057 + 0x7428)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hix, ⟨h5, hma, hmx⟩, h10, h11, hres⟩ := hP
  have h11' : x 11 + x 12 < ye m x - (yla m x + yll m x) := by rw [s4_len_rowsAt] at h11; exact h11
  have hba : (yP m x).b2e ≤ yla m x := by
    have := hctx.2.2; obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := this; exact Nat.le_trans h hal
  have hge := res_eq hres (by simpa [SBool.eval, Sym.eval, BinOp.eval, envEl, entryEnv] using hc _ List.mem_cons_self)
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc1
  rw [show (S4.e2.env m mh).vars 19 = mh.reg (Fin.ofNat 32 19) from rfl,
    show (S4.e2.env m mh).vars 26 = mh.reg (Fin.ofNat 32 26) from rfl, r19, r26,
    show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, C10553.w_add_one,
    wBeqIff (show x 10 + 1 < 2 ^ 64 by omega) (show yll m x < 2 ^ 64 by omega)] at hc1
  refine ⟨by simp, by simp only [S4.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hS', hC', hfk⟩ := elToItems hpre hcom hm' hso rfl rfl (s := 1) (rs := 20) (.inr ⟨rfl, rfl⟩) rfl rfl
    (k := yla m x + x 10 + x 11 + x 12) (e := x 10) (by omega) r9 (Gs := Ch)
    (fun o ho => by
      have := hch (x 10) (by omega) o (by simp only [cfgE]; omega)
      rw [r20, cpk, add_w_add]; exact this) hch hs
  have hsl' := slots_frame hfk (by simp [S4.slots, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  have hM := mergeAtX_takeX (Gm' := cpyG G Ch (yla m x + x 10 + x 11 + x 12) (x 10) 1) hma hmx h10
    (by rw [s4_len_rowsAt]; exact h11') hba (by rw [← Nat.add_assoc]; exact hge)
    (fun z => by rw [W4.row_cpy1, show yla m x + x 10 + (x 11 + x 12) = yla m x + x 10 + x 11 + x 12 by omega])
  have g18 : m'.reg (Fin.ofNat 32 18) = w (yla m x + (x 10 + 1) + (x 11 + x 12)) := by
    rw [Rotate.reg_at hm' 18]
    show mh.reg (Fin.ofNat 32 18) - mh.reg (Fin.ofNat 32 23) + BitVec.ofNat 64 1 = _
    rw [r18, r23, C10553.w_sub_neg (by omega), C10553.w_add_one]; exact congrArg w (by omega)
  have g19 : m'.reg (Fin.ofNat 32 19) = w (x 10 + 1) := (Rotate.reg_at hm' 19).trans (r26.trans (by rw [hc1]))
  exit_intro
  all_goals dsimp only
  · exact he
  · refine w4F_of (ph := .cp) (W4.nx x (x 10 + 1) (x 11 + x 12)) (W4.nx_tail _ _ _) hpre he hcom' hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hS', hC', hri, hix, ⟨h5, hM.1, hM.2⟩, .inl hc1⟩
    · exact ⟨g18, g19, (Rotate.reg_at hm' 26).trans r26, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · have h208 : sN4 208 m mh = ye m x := s4sN hsl (by simp [S4.slots]) (by omega)
    have h208' : sN4 208 m m' = ye m x := s4sN hsl' (by simp [S4.slots]) (by omega)
    simp only [W4.Ph.bud, S4.bud, bF9, W4.bI0_keep2 hsl hsl', h208, h208']
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7428_2 : LeafGoal B9057.plan B9057.plan.cuts[364]! (B9057.plan.leaves addr% B9057 + 0x7428)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hix, ⟨h5, hma, hmx⟩, h10, h11, hres⟩ := hP
  have h11' : x 11 + x 12 < ye m x - (yla m x + yll m x) := by rw [s4_len_rowsAt] at h11; exact h11
  have hba : (yP m x).b2e ≤ yla m x := by
    have := hctx.2.2; obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := this; exact Nat.le_trans h hal
  have hlt := res_ne hres (by simpa [SBool.eval, Sym.eval, BinOp.eval, envEl, entryEnv] using hc _ List.mem_cons_self)
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, bne_iff_ne, ne_eq] at hc1
  rw [show (S4.e2.env m mh).vars 24 = mh.reg (Fin.ofNat 32 24) from rfl,
    show (S4.e2.env m mh).vars 23 = mh.reg (Fin.ofNat 32 23) from rfl, r24, r23] at hc1
  have hq : x 11 + x 12 + 1 < ye m x - (yla m x + yll m x) := by
    have := mt (C10553.end_iff (b := yla m x + yll m x + x 11) (e := ye m x) (t := x 12) (by omega) (by omega)
      (by omega)).2 hc1
    omega
  refine ⟨by simp, by simp only [S4.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hS', hC', hfk⟩ := elToItems hpre hcom hm' hso rfl rfl (s := 0) (rs := 21) (.inl ⟨rfl, rfl⟩) rfl rfl
    (k := yla m x + x 10 + x 11 + x 12) (e := yla m x + yll m x + x 11 + x 12) (by omega) r9 (Gs := G)
    (fun o ho => by
      have := hs (yla m x + yll m x + x 11 + x 12) (by omega) o (by simp only [cfgE]; omega)
      rw [r21, ip, add_w_add]; exact this) hch hs
  have hsl' := slots_frame hfk (by simp [S4.slots, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  have hM := mergeAtX_takeY (Gm' := cpyG G G (yla m x + x 10 + x 11 + x 12) (yla m x + yll m x + x 11 + x 12) 1)
    hma hmx h10 (by rw [s4_len_rowsAt]; exact h11') hba (by rw [← Nat.add_assoc]; exact hlt)
    (fun z => by
      rw [W4.row_cpy1, show yla m x + x 10 + (x 11 + x 12) = yla m x + x 10 + x 11 + x 12 by omega,
        show yla m x + yll m x + (x 11 + x 12) = yla m x + yll m x + x 11 + x 12 by omega])
  have g9 : m'.reg (Fin.ofNat 32 9) = ip m (yla m x + x 10 + x 11 + (x 12 + 1)) := by
    rw [Rotate.reg_at hm' 9]
    show mh.reg (Fin.ofNat 32 9) + BitVec.ofNat 64 24 = _
    rw [r9, ip_succ]; rfl
  have g21 : m'.reg (Fin.ofNat 32 21) = ip m (yla m x + yll m x + x 11 + (x 12 + 1)) := by
    rw [Rotate.reg_at hm' 21]
    show mh.reg (Fin.ofNat 32 21) + BitVec.ofNat 64 24 = _
    rw [r21, ip_succ]; rfl
  have g10 : m'.reg (Fin.ofNat 32 10) = neg (x 12 + 1) := by
    rw [Rotate.reg_at hm' 10]
    show mh.reg (Fin.ofNat 32 23) + BitVec.ofNat 64 18446744073709551615 = _
    rw [r23]; exact C10553.neg_succ (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s4F_of (ph := .e1) (up12 x) (vars13_tail _) hpre he hcom' hlv hip hsl' ?_ ?_
    · refine ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hS', hC', hri, hix, ⟨h5, ?_, hM.2⟩, h10, ?_⟩
      · show MergeAt cfg.E cfg.key (yP m x) Gr _ (yla m x) (yll m x) (yL m x Gp) (yYf m x Gr) (x 10) (x 11 + (x 12 + 1))
        exact hM.1
      · show x 11 + (x 12 + 1) < (yYf m x Gr).length; rw [s4_len_rowsAt]; omega
    · exact ⟨g9, g10, (Rotate.reg_at hm' 18).trans r18, (Rotate.reg_at hm' 19).trans r19,
        (by rw [Rotate.reg_at hm' 20]; exact ix_ptr0 (show _ = cpk m (x 10) from r20)), g21,
        (Rotate.reg_at hm' 22).trans r22, (Rotate.reg_at hm' 24).trans r24,
        (Rotate.reg_at hm' 25).trans r25, (Rotate.reg_at hm' 26).trans r26, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · have h208 : sN4 208 m mh = ye m x := s4sN hsl (by simp [S4.slots]) (by omega)
    have h208' : sN4 208 m m' = ye m x := s4sN hsl' (by simp [S4.slots]) (by omega)
    simp only [S4.bud, bF9, W4.bI0_keep2 hsl hsl', h208, h208']
    unfold rN4 tN4
    rw [(Rotate.reg_at hm' 18).trans r18, g10, r18, r23, C10553.neg_toNat (by omega), C10553.neg_toNat (by omega),
      C10553.w_toNat (x := yla m x + x 10 + x 11) (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7428_3 : LeafGoal B9057.plan B9057.plan.cuts[364]! (B9057.plan.leaves addr% B9057 + 0x7428)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hix, ⟨h5, hma, hmx⟩, h10, h11, hres⟩ := hP
  have h11' : x 11 + x 12 < ye m x - (yla m x + yll m x) := by rw [s4_len_rowsAt] at h11; exact h11
  have hba : (yP m x).b2e ≤ yla m x := by
    have := hctx.2.2; obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := this; exact Nat.le_trans h hal
  have hlt := res_ne hres (by simpa [SBool.eval, Sym.eval, BinOp.eval, envEl, entryEnv] using hc _ List.mem_cons_self)
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, beq_iff_eq] at hc1
  rw [show (S4.e2.env m mh).vars 24 = mh.reg (Fin.ofNat 32 24) from rfl,
    show (S4.e2.env m mh).vars 23 = mh.reg (Fin.ofNat 32 23) from rfl, r24, r23] at hc1
  have hq : x 11 + x 12 + 1 = ye m x - (yla m x + yll m x) := by
    have := (C10553.end_iff (b := yla m x + yll m x + x 11) (e := ye m x) (t := x 12) (by omega) (by omega)
      (by omega)).1 hc1
    omega
  refine ⟨by simp, by simp only [S4.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hS', hC', hfk⟩ := elToItems hpre hcom hm' hso rfl rfl (s := 0) (rs := 21) (.inl ⟨rfl, rfl⟩) rfl rfl
    (k := yla m x + x 10 + x 11 + x 12) (e := yla m x + yll m x + x 11 + x 12) (by omega) r9 (Gs := G)
    (fun o ho => by
      have := hs (yla m x + yll m x + x 11 + x 12) (by omega) o (by simp only [cfgE]; omega)
      rw [r21, ip, add_w_add]; exact this) hch hs
  have hsl' := slots_frame hfk (by simp [S4.slots, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  have hM := mergeAtX_takeY (Gm' := cpyG G G (yla m x + x 10 + x 11 + x 12) (yla m x + yll m x + x 11 + x 12) 1)
    hma hmx h10 (by rw [s4_len_rowsAt]; exact h11') hba (by rw [← Nat.add_assoc]; exact hlt)
    (fun z => by
      rw [W4.row_cpy1, show yla m x + x 10 + (x 11 + x 12) = yla m x + x 10 + x 11 + x 12 by omega,
        show yla m x + yll m x + (x 11 + x 12) = yla m x + yll m x + x 11 + x 12 by omega])
  have g18 : m'.reg (Fin.ofNat 32 18) = w (yla m x + x 10 + (x 11 + x 12 + 1)) := by
    rw [Rotate.reg_at hm' 18]
    show mh.reg (Fin.ofNat 32 18) - mh.reg (Fin.ofNat 32 23) + BitVec.ofNat 64 1 = _
    rw [r18, r23, C10553.w_sub_neg (by omega), C10553.w_add_one]; exact congrArg w (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine w4F_of (ph := .cp) (W4.nx x (x 10) (x 11 + x 12 + 1)) (W4.nx_tail _ _ _) hpre he hcom' hlv hip hsl' ?_ ?_
    · refine ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hS', hC', hri, hix, ⟨h5, ?_, hM.2⟩, .inr ?_⟩
      · show MergeAt cfg.E cfg.key (yP m x) Gr _ (yla m x) (yll m x) (yL m x Gp) (yYf m x Gr) (x 10) (x 11 + x 12 + 1)
        exact hM.1
      · show x 11 + x 12 + 1 = (yYf m x Gr).length; rw [s4_len_rowsAt]; exact hq
    · exact ⟨g18, (Rotate.reg_at hm' 19).trans r19, (Rotate.reg_at hm' 26).trans r26,
        (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · have h208 : sN4 208 m mh = ye m x := s4sN hsl (by simp [S4.slots]) (by omega)
    have h208' : sN4 208 m m' = ye m x := s4sN hsl' (by simp [S4.slots]) (by omega)
    simp only [W4.Ph.bud, S4.bud, bF9, W4.bI0_keep2 hsl hsl', h208, h208']
    omega

end ZesuExec.Fn.SortBlock.C9057
