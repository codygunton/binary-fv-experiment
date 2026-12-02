import ZesuExec.Fn.SortBlock.C9057.IpW6Exit

/-!
# `sort.block.block__anon_9057`: the drop's `blockSwap` loop into `mergeExternal`, alt 1 (S33 wave 2, W6)

`B9057+0x578c` (`d1`, `a0 = K − 1`) → `B9057+0x5c2c` (`lastA ≤ 512` and `B_split = lastA.end`, or
`lastA` empty: the merge is already done, `S3.fin` with `ai = bi = 0`) and → `B9057+0x5a88`
(`mergeExternal`'s outer head, `S3.oh`, `ai = bi = 0`): the drop's `G3` (`W6.exitD1`), the merge's
start (`drop_start`), registers from the slots, the budget from `bE2` (`2^11` per element of
`[lastA.start, B_split)` and `2^12·K` carried over, `2^11 + 128` spare).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS neg)
open ZesuExec.Fn.SortBlock.C9057.S2

set_option maxRecDepth 8000

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

set_option maxHeartbeats 400000 in
theorem B9057.leaf_578c_a1_5 :
    LeafGoal B9057.plan B9057.plan.cuts[392]! (B9057.plan.leavesAlt addr% B9057 + 0x578c 1)[5]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s2F_A8 hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hC, hD, hS, hM, hGe, hK, hCh, hk0, hne⟩ := hP
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := s2d_nums hlv hip hctx hD hM hK
  have hsep := n5 hne
  have hl28 := lvLen hpre
  have hr' := hr
  simp only [S2.regs, RegsAre] at hr'
  obtain ⟨r1, r10, r11, r12, r21, -⟩ := hr'
  have hE : envD1 m mh = W6.envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x] :=
    W6.envD1_eq (by omega) r1 r10 r11 r21
  have hKe := s2K_le hlv hip
  have hel := (C10553.pair_bounds hlv hip.2.2).2.2.1
  have hel' : ye m x ≤ len m := hel
  obtain ⟨hR, hB, hix, hDC⟩ := hD
  have hnf := W1.s2_not_first hctx hR hB hDC
  obtain ⟨-, hixn, hlbl, -, -, -, hbs⟩ := hR.1
  have hbsd : ybs m x = yla m x + yll m x + x 4 := rfl
  have hlbl' : x 5 ≤ x 4 := hlbl
  have hSl : ybs m x - x 5 ≤ x 10 := hS.1
  have hSr : x 10 ≤ ybs m x := hS.2.1
  have s304 : (Sym.init 0 304 8).eval (W6.envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x]) = w (yla m x + yll m x) :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [S2.slots, s2Head]))
  have s328 : (Sym.init 0 328 8).eval (W6.envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x]) = w (yla m x) :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [S2.slots, s2Head]))
  have s344 : (Sym.init 0 344 8).eval (W6.envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x]) = w (x 10) :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [S2.slots]))
  have s248 : (Sym.init 0 248 8).eval (W6.envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x]) = ptr m :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [s2Base, ip3S, i1B, Lv.slots, lvBase]))
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
  obtain ⟨c0, c1, c2⟩ := hc
  dsimp only [S2.cs2d1, cs2, S2.env] at c0 c1 c2
  rw [hE] at c0 c1 c2
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, s304, s328, s344] at c0 c1 c2
  change (mh.reg (Fin.ofNat 32 12) + BitVec.ofNat 64 18446744073709551615 == BitVec.ofNat 64 0) = true at c0
  rw [r12, W6.wdec (by omega) (by omega), beq_iff_eq] at c0
  have hk1 : x 12 + 1 = yK m x := by
    have := congrArg BitVec.toNat c0; simp only [w, BitVec.toNat_ofNat] at this; omega
  rw [W6.wsub (by omega)] at c1
  have hll5 : yll m x < 513 := by
    simp only [BitVec.ult, w, BitVec.toNat_ofNat, decide_eq_true_eq] at c1; omega
  rw [beq_iff_eq] at c2
  have hY0 : x 10 = yla m x + yll m x := by
    have := congrArg BitVec.toNat c2; simp only [w, BitVec.toNat_ofNat] at this; omega
  refine ⟨by simp, by simp only [cs2, S2.bud, bE2]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.cs2d1, cs2, S2.env] at hm' he hso
  simp only [ExitOk] at he
  rw [hE] at hm' hso
  obtain ⟨hcm, hs3, hC', hfk⟩ := W6.exitD1 hpre hcom hs hC hGe hK hk0 hk1 hsep (by omega) (by omega) hm' rfl hso
    (by decide) (by decide) (by decide) rfl rfl
  have hsl3 : SlotsAre m' (frame cfg m) (S3.S3.slots m (s2vars (W6.z1213 x)) .fin) :=
    W6.slots_keepF hfk (by rfl) (W6.slotsD hsl hnf)
  have g18 : m'.reg (Fin.ofNat 32 18) = w 0 := by rd hm' 18; rfl
  have g20 : m'.reg (Fin.ofNat 32 20) = ptr m := by rd hm' 20; exact s248
  have g25 : m'.reg (Fin.ofNat 32 25) = w (yla m x + 0 + 0) := by rd hm' 25; exact s328
  have g27 : m'.reg (Fin.ofNat 32 27) = w (yll m x) := by
    rd hm' 27; simp only [Sym.eval_bin, BinOp.eval, s304, s328]; exact W6.wsub (by omega)
  have hl5 : (s2P m x).ll (x 9) ≤ 512 := (by omega : yll m x ≤ 512)
  obtain ⟨hMA, hMX, -⟩ := drop_start (E := cfg.E) (key := cfg.key) hctx.2.2 ⟨hR, hB, hix, hDC⟩ hS hM
  exit_intro
  all_goals dsimp only
  · exact he
  · exact S3.s3F_of (ph := .fin) (s2vars (W6.z1213 x)) (s2vars_tail _) hpre he hcm hlv hip hsl3
      ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs3, hC', ⟨hR, hB, hix, hDC⟩, hS, hM,
        ⟨⟨show yll m x ≤ 512 by omega, hMA, by rw [hCh]; exact hMX hl5⟩,
        .inr (show 0 = (rowsAt cfg.E (dropG Gr (ybs m x) (x 11) (x 9) (yK m x)) (yla m x + yll m x)
          (x 10 - (yla m x + yll m x))).length by rw [S3.rows_len]; omega)⟩⟩
      ⟨g18, g20, g25, g27, trivial⟩ h8
  · show S3.S3.bud m m' .fin ≤ S2.bud m mh .d1 - (188 - 0)
    have kN : ∀ o v, (o, w v) ∈ s2Base m x ++ S2.slots m x .d1 → v < 2 ^ 64 → o + 8 ≤ 13104 →
        S3.sN o m m' = v ∧ sN2 o m mh = v := fun o v hm hv ho =>
      ⟨by rw [W1.s3sN_eq, W6.sN2_keepF hfk ho]; exact s2sN hsl hm hv, s2sN hsl hm hv⟩
    obtain ⟨a208, -⟩ := kN 208 (ye m x) (by simp [s2Base]) (by omega) (by decide)
    obtain ⟨-, b184⟩ := kN 184 (ye m x) (by simp [s2Base]) (by omega) (by decide)
    obtain ⟨a344, b344⟩ := kN 344 (x 10) (by simp [S2.slots]) (by omega) (by decide)
    obtain ⟨a336, b336⟩ := kN 336 (ybs m x + yK m x) (by simp [S2.slots]) (by omega) (by decide)
    have a264 : S3.sN 264 m m' = sN2 264 m mh := by rw [W1.s3sN_eq, W6.sN2_keepF hfk]
    have a272 : S3.sN 272 m m' = sN2 272 m mh := by rw [W1.s3sN_eq, W6.sN2_keepF hfk]
    obtain ⟨a376, -⟩ := kN 376 (ybs m x - x 10) (by simp [S2.slots]) (by omega) (by decide)
    obtain ⟨a312, b312⟩ := kN 312 (yK m x) (by simp [s2Base, ip3S]) (by omega) (by decide)
    obtain ⟨-, b328⟩ := kN 328 (yla m x) (by simp [S2.slots, s2Head]) (by omega) (by decide)
    have b12 : rN2 12 mh = yK m x - x 12 := s2rN r12 (by omega)
    have hS1 : slS m m' = slS m mh := W6.slS_keepF hfk
    simp only [S3.S3.bud, S3.bM, S3.bF9, S3.pD, S3.psi9, S2.bud, bF2, bE2, psi2, bI0]
    rw [a208, b184, a344, b344, a336, b336, a264, a272, a376, a312, b312, b328, b12, hS1]
    cases (sN2 264 m mh != sN2 272 m mh) <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_578c_a1_6 :
    LeafGoal B9057.plan B9057.plan.cuts[392]! (B9057.plan.leavesAlt addr% B9057 + 0x578c 1)[6]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s2F_A8 hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hC, hD, hS, hM, hGe, hK, hCh, hk0, hne⟩ := hP
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := s2d_nums hlv hip hctx hD hM hK
  have hsep := n5 hne
  have hl28 := lvLen hpre
  have hr' := hr
  simp only [S2.regs, RegsAre] at hr'
  obtain ⟨r1, r10, r11, r12, r21, -⟩ := hr'
  have hE : envD1 m mh = W6.envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x] :=
    W6.envD1_eq (by omega) r1 r10 r11 r21
  have hKe := s2K_le hlv hip
  have hel := (C10553.pair_bounds hlv hip.2.2).2.2.1
  have hel' : ye m x ≤ len m := hel
  obtain ⟨hR, hB, hix, hDC⟩ := hD
  have hnf := W1.s2_not_first hctx hR hB hDC
  obtain ⟨-, hixn, hlbl, -, -, -, hbs⟩ := hR.1
  have hbsd : ybs m x = yla m x + yll m x + x 4 := rfl
  have hlbl' : x 5 ≤ x 4 := hlbl
  have hSl : ybs m x - x 5 ≤ x 10 := hS.1
  have hSr : x 10 ≤ ybs m x := hS.2.1
  have s304 : (Sym.init 0 304 8).eval (W6.envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x]) = w (yla m x + yll m x) :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [S2.slots, s2Head]))
  have s328 : (Sym.init 0 328 8).eval (W6.envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x]) = w (yla m x) :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [S2.slots, s2Head]))
  have s344 : (Sym.init 0 344 8).eval (W6.envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x]) = w (x 10) :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [S2.slots]))
  have s248 : (Sym.init 0 248 8).eval (W6.envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x]) = ptr m :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [s2Base, ip3S, i1B, Lv.slots, lvBase]))
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
  obtain ⟨c0, c1, c3, c4⟩ := hc
  dsimp only [S2.cs2d1, cs2, S2.env] at c0 c1 c3 c4
  rw [hE] at c0 c1 c3 c4
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, s304, s328, s344] at c0 c1 c3 c4
  change (mh.reg (Fin.ofNat 32 12) + BitVec.ofNat 64 18446744073709551615 == BitVec.ofNat 64 0) = true at c0
  rw [r12, W6.wdec (by omega) (by omega), beq_iff_eq] at c0
  have hk1 : x 12 + 1 = yK m x := by
    have := congrArg BitVec.toNat c0; simp only [w, BitVec.toNat_ofNat] at this; omega
  rw [W6.wsub (by omega)] at c1
  have hll5 : yll m x < 513 := by
    simp only [BitVec.ult, w, BitVec.toNat_ofNat, decide_eq_true_eq] at c1; omega
  have hYp : yla m x + yll m x ≠ x 10 := fun h => by rw [h] at c3; simp at c3
  rw [beq_iff_eq] at c4
  have hll0 : yll m x = 0 := by
    have := congrArg BitVec.toNat c4; simp only [w, BitVec.toNat_ofNat] at this; omega
  refine ⟨by simp, by simp only [cs2, S2.bud, bE2]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.cs2d1, cs2, S2.env] at hm' he hso
  simp only [ExitOk] at he
  rw [hE] at hm' hso
  obtain ⟨hcm, hs3, hC', hfk⟩ := W6.exitD1 hpre hcom hs hC hGe hK hk0 hk1 hsep (by omega) (by omega) hm' rfl hso
    (by decide) (by decide) (by decide) rfl rfl
  have hsl3 : SlotsAre m' (frame cfg m) (S3.S3.slots m (s2vars (W6.z1213 x)) .fin) :=
    W6.slots_keepF hfk (by rfl) (W6.slotsD hsl hnf)
  have g18 : m'.reg (Fin.ofNat 32 18) = w 0 := by rd hm' 18; rfl
  have g20 : m'.reg (Fin.ofNat 32 20) = ptr m := by rd hm' 20; exact s248
  have g25 : m'.reg (Fin.ofNat 32 25) = w (yla m x + 0 + 0) := by rd hm' 25; exact s328
  have g27 : m'.reg (Fin.ofNat 32 27) = w (yll m x) := by
    rd hm' 27; simp only [Sym.eval_bin, BinOp.eval, s304, s328]; exact W6.wsub (by omega)
  have hl5 : (s2P m x).ll (x 9) ≤ 512 := (by omega : yll m x ≤ 512)
  obtain ⟨hMA, hMX, -⟩ := drop_start (E := cfg.E) (key := cfg.key) hctx.2.2 ⟨hR, hB, hix, hDC⟩ hS hM
  exit_intro
  all_goals dsimp only
  · exact he
  · exact S3.s3F_of (ph := .fin) (s2vars (W6.z1213 x)) (s2vars_tail _) hpre he hcm hlv hip hsl3
      ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs3, hC', ⟨hR, hB, hix, hDC⟩, hS, hM,
        ⟨⟨show yll m x ≤ 512 by omega, hMA, by rw [hCh]; exact hMX hl5⟩,
        .inl (show 0 = yll m x by omega)⟩⟩
      ⟨g18, g20, g25, g27, trivial⟩ h8
  · show S3.S3.bud m m' .fin ≤ S2.bud m mh .d1 - (189 - 0)
    have kN : ∀ o v, (o, w v) ∈ s2Base m x ++ S2.slots m x .d1 → v < 2 ^ 64 → o + 8 ≤ 13104 →
        S3.sN o m m' = v ∧ sN2 o m mh = v := fun o v hm hv ho =>
      ⟨by rw [W1.s3sN_eq, W6.sN2_keepF hfk ho]; exact s2sN hsl hm hv, s2sN hsl hm hv⟩
    obtain ⟨a208, -⟩ := kN 208 (ye m x) (by simp [s2Base]) (by omega) (by decide)
    obtain ⟨-, b184⟩ := kN 184 (ye m x) (by simp [s2Base]) (by omega) (by decide)
    obtain ⟨a344, b344⟩ := kN 344 (x 10) (by simp [S2.slots]) (by omega) (by decide)
    obtain ⟨a336, b336⟩ := kN 336 (ybs m x + yK m x) (by simp [S2.slots]) (by omega) (by decide)
    have a264 : S3.sN 264 m m' = sN2 264 m mh := by rw [W1.s3sN_eq, W6.sN2_keepF hfk]
    have a272 : S3.sN 272 m m' = sN2 272 m mh := by rw [W1.s3sN_eq, W6.sN2_keepF hfk]
    obtain ⟨a376, -⟩ := kN 376 (ybs m x - x 10) (by simp [S2.slots]) (by omega) (by decide)
    obtain ⟨a312, b312⟩ := kN 312 (yK m x) (by simp [s2Base, ip3S]) (by omega) (by decide)
    obtain ⟨-, b328⟩ := kN 328 (yla m x) (by simp [S2.slots, s2Head]) (by omega) (by decide)
    have b12 : rN2 12 mh = yK m x - x 12 := s2rN r12 (by omega)
    have hS1 : slS m m' = slS m mh := W6.slS_keepF hfk
    simp only [S3.S3.bud, S3.bM, S3.bF9, S3.pD, S3.psi9, S2.bud, bF2, bE2, psi2, bI0]
    rw [a208, b184, a344, b344, a336, b336, a264, a272, a376, a312, b312, b328, b12, hS1]
    cases (sN2 264 m mh != sN2 272 m mh) <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_578c_a1_7 :
    LeafGoal B9057.plan B9057.plan.cuts[392]! (B9057.plan.leavesAlt addr% B9057 + 0x578c 1)[7]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s2F_A8 hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hC, hD, hS, hM, hGe, hK, hCh, hk0, hne⟩ := hP
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := s2d_nums hlv hip hctx hD hM hK
  have hsep := n5 hne
  have hl28 := lvLen hpre
  have hr' := hr
  simp only [S2.regs, RegsAre] at hr'
  obtain ⟨r1, r10, r11, r12, r21, -⟩ := hr'
  have hE : envD1 m mh = W6.envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x] :=
    W6.envD1_eq (by omega) r1 r10 r11 r21
  have hKe := s2K_le hlv hip
  have hel := (C10553.pair_bounds hlv hip.2.2).2.2.1
  have hel' : ye m x ≤ len m := hel
  obtain ⟨hR, hB, hix, hDC⟩ := hD
  have hnf := W1.s2_not_first hctx hR hB hDC
  obtain ⟨-, hixn, hlbl, -, -, -, hbs⟩ := hR.1
  have hbsd : ybs m x = yla m x + yll m x + x 4 := rfl
  have hlbl' : x 5 ≤ x 4 := hlbl
  have hSl : ybs m x - x 5 ≤ x 10 := hS.1
  have hSr : x 10 ≤ ybs m x := hS.2.1
  have s304 : (Sym.init 0 304 8).eval (W6.envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x]) = w (yla m x + yll m x) :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [S2.slots, s2Head]))
  have s328 : (Sym.init 0 328 8).eval (W6.envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x]) = w (yla m x) :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [S2.slots, s2Head]))
  have s344 : (Sym.init 0 344 8).eval (W6.envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x]) = w (x 10) :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [S2.slots]))
  have s248 : (Sym.init 0 248 8).eval (W6.envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x]) = ptr m :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [s2Base, ip3S, i1B, Lv.slots, lvBase]))
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
  obtain ⟨c0, c1, c3, c4⟩ := hc
  dsimp only [S2.cs2d1, cs2, S2.env] at c0 c1 c3 c4
  rw [hE] at c0 c1 c3 c4
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, s304, s328, s344] at c0 c1 c3 c4
  change (mh.reg (Fin.ofNat 32 12) + BitVec.ofNat 64 18446744073709551615 == BitVec.ofNat 64 0) = true at c0
  rw [r12, W6.wdec (by omega) (by omega), beq_iff_eq] at c0
  have hk1 : x 12 + 1 = yK m x := by
    have := congrArg BitVec.toNat c0; simp only [w, BitVec.toNat_ofNat] at this; omega
  rw [W6.wsub (by omega)] at c1
  have hll5 : yll m x < 513 := by
    simp only [BitVec.ult, w, BitVec.toNat_ofNat, decide_eq_true_eq] at c1; omega
  have hYp : yla m x + yll m x ≠ x 10 := fun h => by rw [h] at c3; simp at c3
  have hllp : yll m x ≠ 0 := fun h => by rw [h, Nat.add_zero] at c4; simp at c4
  refine ⟨by simp, by simp only [cs2, S2.bud, bE2]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.cs2d1, cs2, S2.env] at hm' he hso
  simp only [ExitOk] at he
  rw [hE] at hm' hso
  obtain ⟨hcm, hs3, hC', hfk⟩ := W6.exitD1 hpre hcom hs hC hGe hK hk0 hk1 hsep (by omega) (by omega) hm' rfl hso
    (by decide) (by decide) (by decide) rfl rfl
  have hsl3 : SlotsAre m' (frame cfg m) (S3.S3.slots m (s2vars (W6.z1213 x)) .oh) :=
    W6.slots_keepF hfk (by rfl) (W6.slotsD hsl hnf)
  have g18 : m'.reg (Fin.ofNat 32 18) = w 0 := by rd hm' 18; rfl
  have g19 : m'.reg (Fin.ofNat 32 19) = neg (x 10) := by
    rd hm' 19; simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s344]; exact W6.neg_w (by omega)
  have g20 : m'.reg (Fin.ofNat 32 20) = ptr m := by rd hm' 20; exact s248
  have g24 : m'.reg (Fin.ofNat 32 24) = w (yla m x + yll m x + 0) := by rd hm' 24; exact s304
  have g25 : m'.reg (Fin.ofNat 32 25) = w (yla m x + 0 + 0) := by rd hm' 25; exact s328
  have g27 : m'.reg (Fin.ofNat 32 27) = w (yll m x) := by
    rd hm' 27; simp only [Sym.eval_bin, BinOp.eval, s304, s328]; exact W6.wsub (by omega)
  have hl5 : (s2P m x).ll (x 9) ≤ 512 := (by omega : yll m x ≤ 512)
  obtain ⟨hMA, hMX, -⟩ := drop_start (E := cfg.E) (key := cfg.key) hctx.2.2 ⟨hR, hB, hix, hDC⟩ hS hM
  exit_intro
  all_goals dsimp only
  · exact he
  · exact S3.s3F_of (ph := .oh) (s2vars (W6.z1213 x)) (s2vars_tail _) hpre he hcm hlv hip hsl3
      ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs3, hC', ⟨hR, hB, hix, hDC⟩, hS, hM,
        ⟨show yll m x ≤ 512 by omega, hMA, by rw [hCh]; exact hMX hl5⟩,
        show 0 < yll m x by omega,
        show 0 < (rowsAt cfg.E (dropG Gr (ybs m x) (x 11) (x 9) (yK m x)) (yla m x + yll m x)
          (x 10 - (yla m x + yll m x))).length by rw [S3.rows_len]; omega⟩
      ⟨g18, g19, g20, g24, g25, g27, trivial⟩ h8
  · show S3.S3.bud m m' .oh ≤ S2.bud m mh .d1 - (191 - 0)
    have kN : ∀ o v, (o, w v) ∈ s2Base m x ++ S2.slots m x .d1 → v < 2 ^ 64 → o + 8 ≤ 13104 →
        S3.sN o m m' = v ∧ sN2 o m mh = v := fun o v hm hv ho =>
      ⟨by rw [W1.s3sN_eq, W6.sN2_keepF hfk ho]; exact s2sN hsl hm hv, s2sN hsl hm hv⟩
    obtain ⟨a208, -⟩ := kN 208 (ye m x) (by simp [s2Base]) (by omega) (by decide)
    obtain ⟨-, b184⟩ := kN 184 (ye m x) (by simp [s2Base]) (by omega) (by decide)
    obtain ⟨a344, b344⟩ := kN 344 (x 10) (by simp [S2.slots]) (by omega) (by decide)
    obtain ⟨a336, b336⟩ := kN 336 (ybs m x + yK m x) (by simp [S2.slots]) (by omega) (by decide)
    have a264 : S3.sN 264 m m' = sN2 264 m mh := by rw [W1.s3sN_eq, W6.sN2_keepF hfk]
    have a272 : S3.sN 272 m m' = sN2 272 m mh := by rw [W1.s3sN_eq, W6.sN2_keepF hfk]
    obtain ⟨a376, -⟩ := kN 376 (ybs m x - x 10) (by simp [S2.slots]) (by omega) (by decide)
    obtain ⟨a312, b312⟩ := kN 312 (yK m x) (by simp [s2Base, ip3S]) (by omega) (by decide)
    obtain ⟨-, b328⟩ := kN 328 (yla m x) (by simp [S2.slots, s2Head]) (by omega) (by decide)
    have a25 : S3.rN 25 m' = yla m x := by
      unfold S3.rN; rw [g25]; simp only [w, BitVec.toNat_ofNat]; omega
    have b12 : rN2 12 mh = yK m x - x 12 := s2rN r12 (by omega)
    have hS1 : slS m m' = slS m mh := W6.slS_keepF hfk
    simp only [S3.S3.bud, S3.bM, S3.bF9, S3.pD, S3.psi9, S2.bud, bF2, bE2, psi2, bI0]
    rw [a208, b184, a344, b344, a336, b336, a264, a272, a376, a312, b312, b328, a25, b12, hS1]
    cases (sN2 264 m mh != sN2 272 m mh) <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega

end ZesuExec.Fn.SortBlock.C9057
