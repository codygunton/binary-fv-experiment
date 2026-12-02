import ZesuExec.Fn.SortBlock.C9057.IpS3Leaves2

/-!
# `sort.block.block__anon_9057`: the `minA` scan's comparator return (S33 wave 2, W3)

`B9057+0x5b84` (`sr`, `lt(items[bs + q·K], items[mn])` returned): the next block (`sc`,
`B9057+0x5b5c`) while one is left, as `C10553/Ip3LeavesC.lean`'s `leaf_4774_*`.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe neg)
open ZesuExec.Fn.SortBlock.C9057.S3

set_option maxRecDepth 8000

namespace W3

section
variable {E : Nat} {key : List Byte → List Byte} {P : RPar} {G : Nat → Nat → Byte} {bs q mn : Nat}

theorem minTag_lt (h : MinTag E key P G bs q mn)
    (hlt : ltBy key (row E G (bs + q * P.K)) (row E G mn) = true) :
    MinTag E key P G bs (q + 1) (bs + q * P.K) := by
  obtain ⟨i0, hi0, hmn, hall⟩ := h
  refine ⟨q, by omega, rfl, fun i hi => ?_⟩
  rcases Nat.lt_or_ge i q with hc | hc
  · exact MergeInPlace.leBy_trans (MergeInPlace.leBy_of_lt hlt) (hall i hc)
  · rw [show i = q by omega]; exact MergeInPlace.leBy_refl _

theorem minTag_nlt (h : MinTag E key P G bs q mn)
    (hlt : ltBy key (row E G (bs + q * P.K)) (row E G mn) = false) :
    MinTag E key P G bs (q + 1) mn := by
  obtain ⟨i0, hi0, hmn, hall⟩ := h
  refine ⟨i0, by omega, hmn, fun i hi => ?_⟩
  rcases Nat.lt_or_ge i q with hc | hc
  · exact hall i hc
  · rw [show i = q by omega]; exact hlt

end

theorem vset2_tail (x : Vars) (a b : Nat) : ∀ j, 16 ≤ j → vset (vset (v16 x) 11 a) 12 b j = 0 :=
  fun j hj => by simp only [vset, v16]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

end W3

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5b84_3 : LeafGoal B9057.plan B9057.plan.cuts[344]! (B9057.plan.leaves addr% B9057 + 0x5b84)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s3F_A8 hA
  have hl28 := lvLen hpre
  obtain ⟨-, -, hel, -⟩ := C10553.pair_bounds hlv hip.2.2
  have hr' := hr
  simp only [S3.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Ch, G, hctx, hs, hcc, hri, hbb, hF⟩ := hP
  obtain ⟨hix, hdc, hspl, hq1, hq, hmt, h10⟩ := hF
  obtain ⟨hK0, -, -, -, -, hbAe, hbs⟩ := hri.1
  have hel' : xe m x ≤ len m := hel
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [S3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 20 (by decide), v 23 (by decide),
    v 24 (by decide), r20, r23, r24, C10553.w_add] at c2
  have hm1 : (x 12 + 1) * xK m x ≤ ((xP m x).n - x 9) * xK m x :=
    Nat.mul_le_mul_right _ (by simp only [xn] at hq; omega)
  have hm2 : (x 12 + 1) * xK m x = x 12 * xK m x + xK m x := Nat.succ_mul _ _
  have hbs' : xbs m x + ((xP m x).n - x 9) * xK m x = x 6 := hbs
  rw [C10553.w_ult (by simp only [xbs, xK, xe] at *; omega) (by simp only [xbs, xK, xe] at *; omega)] at c2
  simp only [decide_eq_true_eq] at c2
  have e1 : (xn m x - x 9 - x 12) * xK m x + x 12 * xK m x = (xn m x - x 9) * xK m x := by
    rw [← Nat.add_mul]; congr 1; omega
  have e2 : (xn m x - x 9 - x 12 - 1) * xK m x + (x 12 + 1) * xK m x = (xn m x - x 9) * xK m x := by
    rw [← Nat.add_mul]; congr 1; omega
  have hq' : x 12 + 1 < xn m x - x 9 :=
    Nat.lt_of_mul_lt_mul_right (a := xK m x) (by simp only [xn] at *; omega)
  have hdiv1 : (x 6 - (xbs m x + x 12 * xK m x)) / xK m x = xn m x - x 9 - x 12 := by
    rw [show x 6 - (xbs m x + x 12 * xK m x) = (xn m x - x 9 - x 12) * xK m x by
      simp only [xn] at *; omega]
    exact Nat.mul_div_cancel _ hK0
  have hdiv2 : (x 6 - (xbs m x + x 12 * xK m x + xK m x)) / xK m x = xn m x - x 9 - x 12 - 1 := by
    rw [show x 6 - (xbs m x + x 12 * xK m x + xK m x) = (xn m x - x 9 - x 12 - 1) * xK m x by
      simp only [xn] at *; omega]
    exact Nat.mul_div_cancel _ hK0
  have hb1 : xbs m x + x 12 * xK m x + xK m x ≤ len m := by simp only [xbs, xK, xe, xn] at *; omega
  have nN : ∀ {r : Nat} {mm : Machine} {k : Nat}, mm.reg (Fin.ofNat 32 r) = w k → k < 2 ^ 64 → rN r mm = k :=
    fun h hk => by simp only [rN, h, w, BitVec.toNat_ofNat]; omega
  have hlx := hspl.2.1
  have n20 := nN r20 (by omega)
  have n22 := nN r22 (by simp only [xbs] at *; omega)
  have n23 := nN r23 (by simp only [xK] at *; omega)
  have n24 := nN r24 (by simp only [xbs, xK, xe] at *; omega)
  have n26 := nN r26 (by simp only [xbs] at *; omega)
  refine ⟨by simp, by dsimp only; simp only [S3.bud, bF9, bI0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  change Match (envF cfg m mh) _ m' at hm'
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have g20 : m'.reg (Fin.ofNat 32 20) = w (xbs m x + (x 12 + 1) * xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 20]
    show (Sym.bin .add (.var 20) (.var 23)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 20 (by decide), v 23 (by decide), r20, r23,
      C10553.w_add]
    rw [hm2, Nat.add_assoc]
  have g9 := (Rotate.reg_at hm' 9).trans r9
  have g18 := (Rotate.reg_at hm' 18).trans r18
  have g19 := (Rotate.reg_at hm' 19).trans r19
  have g21 := (Rotate.reg_at hm' 21).trans r21
  have g22 := (Rotate.reg_at hm' 22).trans r22
  have g23 := (Rotate.reg_at hm' 23).trans r23
  have g24 := (Rotate.reg_at hm' 24).trans r24
  have g26 := (Rotate.reg_at hm' 26).trans r26
  have g27 := (Rotate.reg_at hm' 27).trans r27
  have n20' : rN 20 m' = xbs m x + x 12 * xK m x + xK m x := by
    rw [nN g20 (by rw [hm2]; omega), hm2]; omega
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s3F_of (ph := .sc) (vset (v16 x) 12 (x 12 + 1)) (vset_tail x) hpre he hcom' hlv hip hsl' ?_ ?_ h8
    · exact ⟨G1, Gp, Ch, G, hctx, hs.keep fun _ _ _ _ => hall _, hcc.keep fun _ _ _ _ => hall _, hri, hbb,
        hix, hdc, hspl, (show 1 ≤ x 12 + 1 by omega), hq', W3.minTag_nlt hmt hlt⟩
    · exact ⟨g9, g18, g19, g20, g21, g22, g23, g24, g26, g27, trivial⟩
  · simp only [S3.bud, pS9, bF9, sN_keep hall, bI0_keep hall, n20, n20', n22, nN g22 (by simp only [xbs] at *; omega),
      n23, nN g23 (by simp only [xK] at *; omega), n24, nN g24 (by simp only [xbs, xK, xe] at *; omega),
      n26, nN g26 (by simp only [xbs] at *; omega), hdiv1, hdiv2]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5b84_1 : LeafGoal B9057.plan B9057.plan.cuts[344]! (B9057.plan.leaves addr% B9057 + 0x5b84)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s3F_A8 hA
  have hl28 := lvLen hpre
  obtain ⟨-, -, hel, -⟩ := C10553.pair_bounds hlv hip.2.2
  have hr' := hr
  simp only [S3.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Ch, G, hctx, hs, hcc, hri, hbb, hF⟩ := hP
  obtain ⟨hix, hdc, hspl, hq1, hq, hmt, h10⟩ := hF
  obtain ⟨hK0, -, -, -, -, hbAe, hbs⟩ := hri.1
  have hel' : xe m x ≤ len m := hel
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [S3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 20 (by decide), v 23 (by decide),
    v 24 (by decide), r20, r23, r24, C10553.w_add] at c2
  have hm1 : (x 12 + 1) * xK m x ≤ ((xP m x).n - x 9) * xK m x :=
    Nat.mul_le_mul_right _ (by simp only [xn] at hq; omega)
  have hm2 : (x 12 + 1) * xK m x = x 12 * xK m x + xK m x := Nat.succ_mul _ _
  have hbs' : xbs m x + ((xP m x).n - x 9) * xK m x = x 6 := hbs
  rw [C10553.w_ult (by simp only [xbs, xK, xe] at *; omega) (by simp only [xbs, xK, xe] at *; omega)] at c2
  simp only [decide_eq_true_eq] at c2
  have e1 : (xn m x - x 9 - x 12) * xK m x + x 12 * xK m x = (xn m x - x 9) * xK m x := by
    rw [← Nat.add_mul]; congr 1; omega
  have e2 : (xn m x - x 9 - x 12 - 1) * xK m x + (x 12 + 1) * xK m x = (xn m x - x 9) * xK m x := by
    rw [← Nat.add_mul]; congr 1; omega
  have hq' : x 12 + 1 < xn m x - x 9 :=
    Nat.lt_of_mul_lt_mul_right (a := xK m x) (by simp only [xn] at *; omega)
  have hdiv1 : (x 6 - (xbs m x + x 12 * xK m x)) / xK m x = xn m x - x 9 - x 12 := by
    rw [show x 6 - (xbs m x + x 12 * xK m x) = (xn m x - x 9 - x 12) * xK m x by
      simp only [xn] at *; omega]
    exact Nat.mul_div_cancel _ hK0
  have hdiv2 : (x 6 - (xbs m x + x 12 * xK m x + xK m x)) / xK m x = xn m x - x 9 - x 12 - 1 := by
    rw [show x 6 - (xbs m x + x 12 * xK m x + xK m x) = (xn m x - x 9 - x 12 - 1) * xK m x by
      simp only [xn] at *; omega]
    exact Nat.mul_div_cancel _ hK0
  have hb1 : xbs m x + x 12 * xK m x + xK m x ≤ len m := by simp only [xbs, xK, xe, xn] at *; omega
  have nN : ∀ {r : Nat} {mm : Machine} {k : Nat}, mm.reg (Fin.ofNat 32 r) = w k → k < 2 ^ 64 → rN r mm = k :=
    fun h hk => by simp only [rN, h, w, BitVec.toNat_ofNat]; omega
  have hlx := hspl.2.1
  have n20 := nN r20 (by omega)
  have n22 := nN r22 (by simp only [xbs] at *; omega)
  have n23 := nN r23 (by simp only [xK] at *; omega)
  have n24 := nN r24 (by simp only [xbs, xK, xe] at *; omega)
  have n26 := nN r26 (by simp only [xbs] at *; omega)
  refine ⟨by simp, by dsimp only; simp only [S3.bud, bF9, bI0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  change Match (envF cfg m mh) _ m' at hm'
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have g20 : m'.reg (Fin.ofNat 32 20) = w (xbs m x + (x 12 + 1) * xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 20]
    show (Sym.bin .add (.var 20) (.var 23)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 20 (by decide), v 23 (by decide), r20, r23,
      C10553.w_add]
    rw [hm2, Nat.add_assoc]
  have g9 : m'.reg (Fin.ofNat 32 9) = w (xbs m x + x 12 * xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 9]
    show (Sym.var 20).eval _ = _
    rw [Sym.eval_var, v 20 (by decide), r20]
  have g18 := (Rotate.reg_at hm' 18).trans r18
  have g19 := (Rotate.reg_at hm' 19).trans r19
  have g21 := (Rotate.reg_at hm' 21).trans r21
  have g22 := (Rotate.reg_at hm' 22).trans r22
  have g23 := (Rotate.reg_at hm' 23).trans r23
  have g24 := (Rotate.reg_at hm' 24).trans r24
  have g26 := (Rotate.reg_at hm' 26).trans r26
  have g27 := (Rotate.reg_at hm' 27).trans r27
  have n20' : rN 20 m' = xbs m x + x 12 * xK m x + xK m x := by
    rw [nN g20 (by rw [hm2]; omega), hm2]; omega
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s3F_of (ph := .sc) (vset (vset (v16 x) 11 (xbs m x + x 12 * xK m x)) 12 (x 12 + 1))
      (W3.vset2_tail x _ _) hpre he hcom' hlv hip hsl' ?_ ?_ h8
    · exact ⟨G1, Gp, Ch, G, hctx, hs.keep fun _ _ _ _ => hall _, hcc.keep fun _ _ _ _ => hall _, hri, hbb,
        hix, hdc, hspl, (show 1 ≤ x 12 + 1 by omega), hq', W3.minTag_lt hmt hlt⟩
    · exact ⟨g9, g18, g19, g20, g21, g22, g23, g24, g26, g27, trivial⟩
  · simp only [S3.bud, pS9, bF9, sN_keep hall, bI0_keep hall, n20, n20', n22, nN g22 (by simp only [xbs] at *; omega),
      n23, nN g23 (by simp only [xK] at *; omega), n24, nN g24 (by simp only [xbs, xK, xe] at *; omega),
      n26, nN g26 (by simp only [xbs] at *; omega), hdiv1, hdiv2]
    omega

/-! ## The scan done: `B9057+0x5b84` → segment 2's `f84` (`B9057+0x572c`) -/

namespace W3

/-- A drop never starts at the rolling loop's very start (`ix = 0`, `lr = 0`): `B` is nonempty. -/
theorem not_start {E : Nat} {key : List Byte → List Byte} {P : RPar} {G1 Gp Ch G : Nat → Nat → Byte}
    {lr lbl bAe ix bBs bBe : Nat} (hpo : PairOk E key Gp G1 P)
    (hri : RollInv E key Gp G1 P Ch G lr lbl bAe ix) (hbb : BlkB P bAe bBs bBe)
    (hdc : DropCond E key P G lr lbl bAe ix bBs bBe) : ¬(ix = 0 ∧ lr = 0) := by
  rintro ⟨h9, h4⟩
  obtain ⟨-, -, -, -, -, hK, -, hmAe, -⟩ := hpo
  obtain ⟨⟨-, -, hlbl, -, -, -, -⟩, -, -, -, -, -, -, -, -, h0⟩ := hri
  have hA := h0 h9
  rcases hdc with ⟨hl, -⟩ | hb
  · omega
  · rcases hbb with ⟨h1, h2⟩ | ⟨-, h2⟩
    · have : min (bAe + P.K) P.e = bAe := by omega
      rw [Nat.min_def] at this; split at this <;> omega
    · omega

end W3

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5b84_2 : LeafGoal B9057.plan B9057.plan.cuts[344]! (B9057.plan.leaves addr% B9057 + 0x5b84)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s3F_A8 hA
  have hl28 := lvLen hpre
  obtain ⟨-, -, hel, -⟩ := C10553.pair_bounds hlv hip.2.2
  have hr' := hr
  simp only [S3.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Ch, G, hctx, hs, hcc, hri, hbb, hF⟩ := hP
  obtain ⟨hix, hdc, hspl, hq1, hq, hmt, h10⟩ := hF
  obtain ⟨hK0, -, -, -, -, hbAe, hbs⟩ := hri.1
  have hns := W3.not_start hctx.2.2 hri hbb hdc
  have hel' : xe m x ≤ len m := hel
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [S3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 20 (by decide), v 23 (by decide),
    v 24 (by decide), r20, r23, r24, C10553.w_add] at c2
  have hm1 : (x 12 + 1) * xK m x ≤ ((xP m x).n - x 9) * xK m x :=
    Nat.mul_le_mul_right _ (by simp only [xn] at hq; omega)
  have hm2 : (x 12 + 1) * xK m x = x 12 * xK m x + xK m x := Nat.succ_mul _ _
  have hbs' : xbs m x + ((xP m x).n - x 9) * xK m x = x 6 := hbs
  rw [C10553.w_ult (by simp only [xbs, xK, xe] at *; omega) (by simp only [xbs, xK, xe] at *; omega)] at c2
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at c2
  have hqK : (x 12 + 1) * xK m x = ((xP m x).n - x 9) * xK m x := by
    rw [hm2] at hm1 ⊢; omega
  have hqe : x 12 + 1 = (xP m x).n - x 9 := Nat.eq_of_mul_eq_mul_right hK0 hqK
  have hdiv1 : (x 6 - (xbs m x + x 12 * xK m x)) / xK m x = 1 := by
    rw [show x 6 - (xbs m x + x 12 * xK m x) = xK m x by rw [hm2] at hqK; omega]
    exact Nat.div_self hK0
  have hmt' : MinTag cfg.E cfg.key (xP m x) G (xbs m x) ((xP m x).n - x 9) (x 11) := by
    rw [← hqe]; exact W3.minTag_nlt hmt hlt
  have hbe : x 6 ≤ xe m x := hbAe
  have hb0 : xbs m x + x 12 * xK m x + xK m x ≤ len m := by rw [hm2] at hqK; omega
  have n336 : sN 336 m mh = xbs m x + xK m x := by
    rw [sN_val hsl (v := w (xbs m x + xK m x)) (by simp [S3.slots, pS, rS])]
    simp only [w, BitVec.toNat_ofNat]; simp only [xbs, xK, xe] at *; omega
  have nN : ∀ {r : Nat} {mm : Machine} {k : Nat}, mm.reg (Fin.ofNat 32 r) = w k → k < 2 ^ 64 → rN r mm = k :=
    fun h hk => by simp only [rN, h, w, BitVec.toNat_ofNat]; omega
  have hlx := hspl.2.1
  have n20 := nN r20 (by omega)
  have n22 := nN r22 (by simp only [xbs] at *; omega)
  have n23 := nN r23 (by simp only [xK] at *; omega)
  have n24 := nN r24 (by simp only [xbs, xK, xe] at *; omega)
  have n26 := nN r26 (by simp only [xbs] at *; omega)
  refine ⟨by simp, by dsimp only; simp only [S3.bud, bF9, bI0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  change Match (envF cfg m mh) _ m' at hm'
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have g9 := (Rotate.reg_at hm' 9).trans r9
  have g18 := (Rotate.reg_at hm' 18).trans r18
  have g19 := (Rotate.reg_at hm' 19).trans r19
  have g21 := (Rotate.reg_at hm' 21).trans r21
  have g22 := (Rotate.reg_at hm' 22).trans r22
  have g23 := (Rotate.reg_at hm' 23).trans r23
  have g26 := (Rotate.reg_at hm' 26).trans r26
  have g27 := (Rotate.reg_at hm' 27).trans r27
  exit_intro
  all_goals dsimp only
  · exact he
  · refine S2.s2F_of (ph := .f84) (v16 x) (v16_tail x) hpre he hcom' hlv hip ?_ ?_ ?_ h8
    · have h1 : SlotsAre m' (frame cfg m) (pS m x ++ rS m x) := hsl'
      have hp : SlotsAre m' (frame cfg m) (ip3S m (x 0) (x 1) (x 3) ++
          IpH9.slots m (x 0) (x 1) (x 2) .b0 ++ [(208, w (pe m (x 1) (x 0) (x 2)))]) := SlotsAre.left h1
      have hip3 := SlotsAre.left hp
      have f184 : FrameU64 m' (frame cfg m) 184 (w (xe m x)) := SlotsAre.get h1 (by simp [pS, rS])
      have f208 : FrameU64 m' (frame cfg m) 208 (w (xe m x)) := SlotsAre.get h1 (by simp [pS, rS])
      have f8 : FrameU64 m' (frame cfg m) 8 (w (xe m x - xK m x)) := SlotsAre.get h1 (by simp [pS, rS])
      have f24 : FrameU64 m' (frame cfg m) 24 (ip m (x 7)) := SlotsAre.get h1 (by simp [pS, rS])
      have f264 : FrameU64 m' (frame cfg m) 264 (w (x 7)) := SlotsAre.get h1 (by simp [pS, rS])
      have f272 : FrameU64 m' (frame cfg m) 272 (w (x 8)) := SlotsAre.get h1 (by simp [pS, rS])
      have f296 : FrameU64 m' (frame cfg m) 296 (w (x 9)) := SlotsAre.get h1 (by simp [pS, rS])
      have f304 : FrameU64 m' (frame cfg m) 304 (w (xla m x + xll m x)) := SlotsAre.get h1 (by simp [pS, rS])
      have f320 : FrameU64 m' (frame cfg m) 320 (w (xbs m x)) := SlotsAre.get h1 (by simp [pS, rS])
      have f328 : FrameU64 m' (frame cfg m) 328 (w (xla m x)) := SlotsAre.get h1 (by simp [pS, rS])
      have f352 : FrameU64 m' (frame cfg m) 352 (w (x 6)) := SlotsAre.get h1 (by simp [pS, rS])
      have f336 : FrameU64 m' (frame cfg m) 336 (w (xbs m x + xK m x)) := SlotsAre.get h1 (by simp [pS, rS])
      have hL : SlotsAre m' (frame cfg m) (S2.s2Loop m (v16 x)) := by
        simp only [S2.s2Loop, SlotsAre]; exact ⟨f8, f24, f264, f272, trivial⟩
      have hH : SlotsAre m' (frame cfg m) (S2.s2Head m (v16 x)) := by
        simp only [S2.s2Head, SlotsAre]; exact ⟨f296, f304, f320, f328, f352, trivial⟩
      have hB : SlotsAre m' (frame cfg m) [(184, w (S2.ye m (v16 x))), (208, w (S2.ye m (v16 x)))] :=
        ⟨f184, f208, trivial⟩
      have hE : SlotsAre m' (frame cfg m) [(336, w (S2.ybs m (v16 x) + S2.yK m (v16 x)))] := ⟨f336, trivial⟩
      exact SlotsAre.append (SlotsAre.append hip3 hB) (SlotsAre.append (SlotsAre.append hL hH) hE)
    · exact ⟨G1, Gp, Ch, G, Ch, G, hctx, hs.keep fun _ _ _ _ => hall _, hcc.keep fun _ _ _ _ => hall _,
        ⟨hri, hbb, hix, hdc⟩, hspl, hmt', rfl, rfl⟩
    · simp only [S2.S2.regs, RegsAre]
      have hlb : S2.ylb1 m (v16 x) = xbs m x := if_neg (show ¬(v16 x 9 = 0 ∧ v16 x 4 = 0) from hns)
      exact ⟨g9, g18, g19, g21, g22, g23, g26.trans (by rw [hlb]), g27, trivial⟩
  · have k : ∀ o, S2.sN2 o m m' = sN o m mh := fun o => sN_keep hall o
    have kr : ∀ r, S2.rN2 r m' = rN r m' := fun r => rfl
    have n184 : sN 184 m mh = xe m x := by
      rw [sN_val hsl (v := w (xe m x)) (by simp [S3.slots, pS, rS])]
      simp only [w, BitVec.toNat_ofNat]; omega
    have n208 : sN 208 m mh = xe m x := by
      rw [sN_val hsl (v := w (xe m x)) (by simp [S3.slots, pS, rS])]
      simp only [w, BitVec.toNat_ofNat]; omega
    simp only [S2.S2.bud, S2.bD2, S2.psi2, S2.bF2, k, kr, S3.bud, pS9, psi9, bF9, bI0_keep hall, n20, n22,
      nN g22 (by simp only [xbs] at *; omega), n23, nN g23 (by simp only [xK] at *; omega), n24, n26, n336,
      hdiv1, n184, n208, Nat.add_sub_cancel]
    split <;> omega

end ZesuExec.Fn.SortBlock.C9057
