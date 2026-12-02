import ZesuExec.Fn.SortBlock.C9057.IpW6Exit
import ZesuExec.Fn.SortBlock.C9057.IpW6Leaves3
import ZesuExec.Fn.SortBlock.C9057.IpW3Bw2

/-!
# `sort.block.block__anon_9057`: the drop's `blockSwap` loop into the final `blockSwap` (S33 last)

`B9057+0x578c` alts 1 and 3 (`a0 = K − 1`) → `B9057+0x6a0c` (`S3.bs2`, `ai = bi = 0`, nothing
swapped) when `lastA` is longer than 512 and `B_split = lastA.end` (`Y` empty: `mergeInternal` has
nothing to merge and stores none of its slots; `bs2` keeps the drop's slots only, DECISIONS S33-21):
the drop's `G3` (`W6.exitD1`/`exitD3`), the merge's start (`drop_start`), the frame kept.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS neg)
open ZesuExec.Fn.SortBlock.C9057.S2

set_option maxRecDepth 8000

/-- `x` with `ai = bi = 0` and nothing swapped (`x 12 = x 13 = x 14 = 0`). -/
def X8.z14 (x : Vars) : Vars := fun j => if j = 12 then 0 else if j = 13 then 0 else if j = 14 then 0 else x j

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

set_option maxHeartbeats 400000 in
theorem B9057.leaf_578c_a1_3 :
    LeafGoal B9057.plan B9057.plan.cuts[392]! (B9057.plan.leavesAlt addr% B9057 + 0x578c 1)[3]! := by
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
  have s240 : (Sym.init 0 240 8).eval (W6.envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x]) = ptr m + w 11 :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [s2Base, ip3S, i1B, Lv.slots, lvBase]))
  have s32 : (Sym.init 0 32 8).eval (W6.envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x]) =
      ip m (yb2s m x) + w 11 :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [s2Base, ip3S]))
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
  obtain ⟨c0, c1, -, c3, -⟩ := hc
  dsimp only [S2.cs2d1, cs2, S2.env] at c0 c1 c3
  rw [hE] at c0 c1 c3
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, s304, s328, s344] at c0 c1 c3
  change (mh.reg (Fin.ofNat 32 12) + BitVec.ofNat 64 18446744073709551615 == BitVec.ofNat 64 0) = true at c0
  rw [r12, W6.wdec (by omega) (by omega), beq_iff_eq] at c0
  have hk1 : x 12 + 1 = yK m x := by
    have := congrArg BitVec.toNat c0; simp only [w, BitVec.toNat_ofNat] at this; omega
  rw [W6.wsub (by omega)] at c1
  have hll5 : 513 ≤ yll m x := by
    simp only [BitVec.ult, w, BitVec.toNat_ofNat, Bool.not_eq_true',
      decide_eq_false_iff_not, Nat.not_lt] at c1; omega
  rw [beq_iff_eq] at c3
  have hY0 : x 10 = yla m x + yll m x := by
    have := congrArg BitVec.toNat c3; simp only [w, BitVec.toNat_ofNat] at this; omega
  refine ⟨by simp, by simp only [cs2, S2.bud, bE2]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.cs2d1, cs2, S2.env] at hm' he hso
  simp only [ExitOk] at he
  rw [hE] at hm' hso
  obtain ⟨hcm, hs3, hC', hfk⟩ := W6.exitD1 hpre hcom hs hC hGe hK hk0 hk1 hsep (by omega) (by omega) hm' rfl hso
    (by decide) (by decide) (by decide) rfl rfl
  have hsl3 : SlotsAre m' (frame cfg m) (S3.S3.slots m (s2vars (X8.z14 x)) .bs2) :=
    W6.slots_keepF hfk (by rfl) (W6.slotsD hsl hnf)
  have g1 : m'.reg (Fin.ofNat 32 1) = ip m (ybs m x) := by
    rd hm' 1; rw [Sym.eval_ptr, W6.envE_base (k := 3) (by simp)]; simp
  have g10 : m'.reg (Fin.ofNat 32 10) = w (yll m x - 0 - 0) := by
    rd hm' 10; simp only [Sym.eval_bin, BinOp.eval, s304, s328]; exact W6.wsub (by omega)
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (yb2s m x + 0 + 0) + w 11 := by rd hm' 11; exact s32
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (yla m x + 0 + 0 + 0) + w 11 := by
    rd hm' 12; simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s240, s328]; rw [S3.ev24 (by omega)]
    exact W3.ip11 m _
  obtain ⟨hMA, -, hMI⟩ := drop_start (E := cfg.E) (key := cfg.key) hctx.2.2 ⟨hR, hB, hix, hDC⟩ hS hM
  exit_intro
  all_goals dsimp only
  · exact he
  · exact S3.s3F_of (ph := .bs2) (s2vars (X8.z14 x)) (s2vars_tail _) hpre he hcm hlv hip hsl3
      ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs3, hC', ⟨hR, hB, hix, hDC⟩, hS, hM,
        show 512 < yll m x by omega, _, hMA, hMI (by show 512 < yll m x; omega),
        show 0 = (rowsAt cfg.E (dropG Gr (ybs m x) (x 11) (x 9) (yK m x)) (yla m x + yll m x)
          (x 10 - (yla m x + yll m x))).length by rw [S3.rows_len]; omega,
        show 0 < yll m x - 0 by omega, (bswapG_zero _ _ _).symm⟩
      ⟨g1, g10, g11, g12, trivial⟩ h8
  · show S3.S3.bud m m' .bs2 ≤ S2.bud m mh .d1 - (218 - 0)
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
    have a10 : S3.rN 10 m' = yll m x := by
      unfold S3.rN; rw [g10]; simp only [w, BitVec.toNat_ofNat]; omega
    have b12 : rN2 12 mh = yK m x - x 12 := s2rN r12 (by omega)
    have hS1 : slS m m' = slS m mh := W6.slS_keepF hfk
    simp only [S3.S3.bud, S3.bM, S3.bF9, S3.pD, S3.psi9, S2.bud, bF2, bE2, psi2, bI0]
    rw [a208, b184, a344, b344, a336, b336, a264, a272, a376, a312, b312, b328, a10, b12, hS1]
    cases (sN2 264 m mh != sN2 272 m mh) <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_578c_a3_3 :
    LeafGoal B9057.plan B9057.plan.cuts[394]! (B9057.plan.leavesAlt addr% B9057 + 0x578c 3)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s2F_A8 hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hC, hD, hS, hM, hGe, hK, hCh, hk0, hbq⟩ := hP
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := s2d_nums hlv hip hctx hD hM hK
  have hl28 := lvLen hpre
  have hr' := hr
  simp only [S2.regs, RegsAre] at hr'
  obtain ⟨r1, r10, r11, r12, r21, -⟩ := hr'
  have hE : envD3 m mh = W6.envE m mh [ybs m x + x 12, x 9, ybs m x] := W6.envD3_eq (by omega) r1 r10 r21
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
  have s304 : (Sym.init 0 304 8).eval (W6.envE m mh [ybs m x + x 12, x 9, ybs m x]) = w (yla m x + yll m x) :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [S2.slots, s2Head]))
  have s328 : (Sym.init 0 328 8).eval (W6.envE m mh [ybs m x + x 12, x 9, ybs m x]) = w (yla m x) :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [S2.slots, s2Head]))
  have s344 : (Sym.init 0 344 8).eval (W6.envE m mh [ybs m x + x 12, x 9, ybs m x]) = w (x 10) :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [S2.slots]))
  have s240 : (Sym.init 0 240 8).eval (W6.envE m mh [ybs m x + x 12, x 9, ybs m x]) = ptr m + w 11 :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [s2Base, ip3S, i1B, Lv.slots, lvBase]))
  have s32 : (Sym.init 0 32 8).eval (W6.envE m mh [ybs m x + x 12, x 9, ybs m x]) =
      ip m (yb2s m x) + w 11 :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [s2Base, ip3S]))
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
  obtain ⟨c0, c1, -, c3, -⟩ := hc
  dsimp only [S2.cs2d3, cs2, S2.env] at c0 c1 c3
  rw [hE] at c0 c1 c3
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, s304, s328, s344] at c0 c1 c3
  change (mh.reg (Fin.ofNat 32 12) + BitVec.ofNat 64 18446744073709551615 == BitVec.ofNat 64 0) = true at c0
  rw [r12, W6.wdec (by omega) (by omega), beq_iff_eq] at c0
  have hk1 : x 12 + 1 = yK m x := by
    have := congrArg BitVec.toNat c0; simp only [w, BitVec.toNat_ofNat] at this; omega
  rw [W6.wsub (by omega)] at c1
  have hll5 : 513 ≤ yll m x := by
    simp only [BitVec.ult, w, BitVec.toNat_ofNat, Bool.not_eq_true',
      decide_eq_false_iff_not, Nat.not_lt] at c1; omega
  rw [beq_iff_eq] at c3
  have hY0 : x 10 = yla m x + yll m x := by
    have := congrArg BitVec.toNat c3; simp only [w, BitVec.toNat_ofNat] at this; omega
  refine ⟨by simp, by simp only [cs2, S2.bud, bE2]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.cs2d3, cs2, S2.env] at hm' he hso
  simp only [ExitOk] at he
  rw [hE] at hm' hso
  obtain ⟨hcm, hs3, hC', hfk⟩ := W6.exitD3 hpre hcom hs hC hGe hbq hk0 (by omega) (by omega) hm' rfl hso
    (by decide) (by decide) (by decide) rfl rfl (yK m x)
  have hsl3 : SlotsAre m' (frame cfg m) (S3.S3.slots m (s2vars (X8.z14 x)) .bs2) :=
    W6.slots_keepF hfk (by rfl) (W6.slotsD hsl hnf)
  have g1 : m'.reg (Fin.ofNat 32 1) = ip m (ybs m x) := by
    rd hm' 1; rw [Sym.eval_ptr, W6.envE_base (k := 2) (by simp)]; simp
  have g10 : m'.reg (Fin.ofNat 32 10) = w (yll m x - 0 - 0) := by
    rd hm' 10; simp only [Sym.eval_bin, BinOp.eval, s304, s328]; exact W6.wsub (by omega)
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (yb2s m x + 0 + 0) + w 11 := by rd hm' 11; exact s32
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (yla m x + 0 + 0 + 0) + w 11 := by
    rd hm' 12; simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s240, s328]; rw [S3.ev24 (by omega)]
    exact W3.ip11 m _
  obtain ⟨hMA, -, hMI⟩ := drop_start (E := cfg.E) (key := cfg.key) hctx.2.2 ⟨hR, hB, hix, hDC⟩ hS hM
  exit_intro
  all_goals dsimp only
  · exact he
  · exact S3.s3F_of (ph := .bs2) (s2vars (X8.z14 x)) (s2vars_tail _) hpre he hcm hlv hip hsl3
      ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs3, hC', ⟨hR, hB, hix, hDC⟩, hS, hM,
        show 512 < yll m x by omega, _, hMA, hMI (by show 512 < yll m x; omega),
        show 0 = (rowsAt cfg.E (dropG Gr (ybs m x) (x 11) (x 9) (yK m x)) (yla m x + yll m x)
          (x 10 - (yla m x + yll m x))).length by rw [S3.rows_len]; omega,
        show 0 < yll m x - 0 by omega, (bswapG_zero _ _ _).symm⟩
      ⟨g1, g10, g11, g12, trivial⟩ h8
  · show S3.S3.bud m m' .bs2 ≤ S2.bud m mh .d3 - (218 - 0)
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
    have a10 : S3.rN 10 m' = yll m x := by
      unfold S3.rN; rw [g10]; simp only [w, BitVec.toNat_ofNat]; omega
    have b12 : rN2 12 mh = yK m x - x 12 := s2rN r12 (by omega)
    have hS1 : slS m m' = slS m mh := W6.slS_keepF hfk
    simp only [S3.S3.bud, S3.bM, S3.bF9, S3.pD, S3.psi9, S2.bud, bF2, bE2, psi2, bI0]
    rw [a208, b184, a344, b344, a336, b336, a264, a272, a376, a312, b312, b328, a10, b12, hS1]
    cases (sN2 264 m mh != sN2 272 m mh) <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega

end ZesuExec.Fn.SortBlock.C9057
