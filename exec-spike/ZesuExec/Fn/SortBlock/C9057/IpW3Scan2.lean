import ZesuExec.Fn.SortBlock.C9057.IpW3Scan

/-!
# `sort.block.block__anon_9057`: the `minA` scan's last block, a new minimum (S33 wave 2, W3)

`B9057+0x5b84` (`sr`, `lt(items[bs + q·K], items[mn])` true, no block left) → segment 2's `f84`
(`B9057+0x572c`) with `mn = bs + q·K`, as `IpW3Scan.lean`'s `leaf_5b84_2`.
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

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5b84_0 : LeafGoal B9057.plan B9057.plan.cuts[344]! (B9057.plan.leaves addr% B9057 + 0x5b84)[0]! := by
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
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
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
  have hmt' : MinTag cfg.E cfg.key (xP m x) G (xbs m x) ((xP m x).n - x 9) (xbs m x + x 12 * xK m x) := by
    rw [← hqe]; exact W3.minTag_lt hmt hlt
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
  have g9 : m'.reg (Fin.ofNat 32 9) = w (xbs m x + x 12 * xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 9]
    show (Sym.var 20).eval _ = _
    rw [Sym.eval_var, v 20 (by decide), r20]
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
  · refine S2.s2F_of (ph := .f84) (vset (v16 x) 11 (xbs m x + x 12 * xK m x)) (vset_tail x) hpre he hcom'
      hlv hip ?_ ?_ ?_ h8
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
      have hL : SlotsAre m' (frame cfg m) (S2.s2Loop m (vset (v16 x) 11 (xbs m x + x 12 * xK m x))) := by
        simp only [S2.s2Loop, SlotsAre]; exact ⟨f8, f24, f264, f272, trivial⟩
      have hH : SlotsAre m' (frame cfg m) (S2.s2Head m (vset (v16 x) 11 (xbs m x + x 12 * xK m x))) := by
        simp only [S2.s2Head, SlotsAre]; exact ⟨f296, f304, f320, f328, f352, trivial⟩
      have hB : SlotsAre m' (frame cfg m)
          [(184, w (S2.ye m (vset (v16 x) 11 (xbs m x + x 12 * xK m x)))),
            (208, w (S2.ye m (vset (v16 x) 11 (xbs m x + x 12 * xK m x))))] := ⟨f184, f208, trivial⟩
      have hE : SlotsAre m' (frame cfg m)
          [(336, w (S2.ybs m (vset (v16 x) 11 (xbs m x + x 12 * xK m x)) +
            S2.yK m (vset (v16 x) 11 (xbs m x + x 12 * xK m x))))] := ⟨f336, trivial⟩
      exact SlotsAre.append (SlotsAre.append hip3 hB) (SlotsAre.append (SlotsAre.append hL hH) hE)
    · exact ⟨G1, Gp, Ch, G, Ch, G, hctx, hs.keep fun _ _ _ _ => hall _, hcc.keep fun _ _ _ _ => hall _,
        ⟨hri, hbb, hix, hdc⟩, hspl, hmt', rfl, rfl⟩
    · simp only [S2.S2.regs, RegsAre]
      have hlb : S2.ylb1 m (vset (v16 x) 11 (xbs m x + x 12 * xK m x)) = xbs m x :=
        if_neg (show ¬(vset (v16 x) 11 (xbs m x + x 12 * xK m x) 9 = 0 ∧
          vset (v16 x) 11 (xbs m x + x 12 * xK m x) 4 = 0) from hns)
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
