import ZesuExec.Fn.SortBlock.C9057.IpW3Bw2
import ZesuExec.Fn.SortBlock.C9057.IpW3Cpy
import ZesuExec.Fn.SortBlock.C9057.IpW3Scan

/-!
# `sort.block.block__anon_9057`: the drop's end into the rolling head (S33 last, DECISIONS S33-21)

The three exits to `B9057+0x5570` (`S2` phase `dc8`, the rolling loop's head after a drop): from the
copy into the cache (`B9057+0x5cc4`, `cc`) and the last element of `blockSwap(bs, buffer2.start, K)`
(`B9057+0x621c`, `b2`) when `bsp = bs`, and the last element of `blockSwap(bsp, bs + K − (bs − bsp),
bs − bsp)` (`B9057+0x63f0`, `bb`). `X8.xdrop_roll` is `C10553.xdrop_roll` for this copy
(`drop_step`); `X8.dc8_of` builds the head's form from the drop's state, with `blockB.end ≤ B.end`
(`xB8`) carried through the drop.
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

namespace X8

/-- The drop done (`Copied`, then `B_remaining = [bsp, bs)` moved behind the new `lastA`): the
rolling state at `ix + 1` with `lr = lbl = bs − bsp` (`C10553.xdrop_roll`). -/
theorem xdrop_roll {m mh : Machine} {x : Vars}
    (h : XDrop m mh x (fun Gp _ Gr Ch G => ∃ G5, Copied m x Gp Gr G5 Ch ∧
      G = bswapG G5 (x 10) (xbs m x + xK m x - (xbs m x - x 10)) (xbs m x - x 10))) :
    ∃ G1 Gp Ch G, PCtx9 m (x 0) (x 1) (x 3) (x 2) G1 Gp ∧ ItG m mh G ∧ ItC m mh Ch ∧
      RollInv cfg.E cfg.key Gp G1 (xP m x) Ch G (xbs m x - x 10) (xbs m x - x 10) (x 6) (x 9 + 1) ∧
      BlkB (xP m x) (x 6) (x 7) (x 8) ∧
      (xP m x).bs (xbs m x - x 10) (x 6) (x 9 + 1) = xbs m x + xK m x := by
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hc, hG, hC, hD, hsp, hmt, G5, ⟨G4, hm, hC5⟩, rfl⟩ := h
  obtain ⟨hI, hbb, hix, hdc⟩ := hD
  have hR := drop_step hc.2.2 hI hbb hix hdc hsp hmt hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 hC5
  obtain ⟨⟨-, -, hlbl, -, hlr, -, -⟩, -⟩ := hI
  obtain ⟨hs1, hs2, -⟩ := hsp
  have hn := C10553.la_succ (xP m x) hlbl hlr hs1 hs2
  exact ⟨G1, Gp, Ch, _, hc, hG, hC, hR, hbb, hn.2⟩

/-- The rolling head's variables after a drop: `lr = lbl = bs − bsp`, `indexA + 1`. -/
def dv (m : Machine) (x : Vars) : Vars := fun j =>
  if j = 4 then xbs m x - x 10 else if j = 5 then xbs m x - x 10 else if j = 9 then x 9 + 1 else x j

/-- The rolling head `B9057+0x5570` (`dc8`) from a finished drop with the drop's slots. -/
theorem dc8_of {m mh : Machine} {x : Vars} (hp : Pre cfg m) (hpc : mh.pc.toNat = S2.S2.pc .dc8)
    (hc : Common cfg m mh) (hl : LvOk m (x 0) (x 1)) (hi : IpOk9 m (x 0) (x 1) (x 3) (x 2))
    (hs : SlotsAre mh (frame cfg m) (pS m x ++ dS m x))
    (hD : XDrop m mh x (fun Gp _ Gr Ch G => ∃ G5, Copied m x Gp Gr G5 Ch ∧
      G = bswapG G5 (x 10) (xbs m x + xK m x - (xbs m x - x 10)) (xbs m x - x 10)))
    (h8 : xB8 m x) : (S2.s2F .dc8).A m mh := by
  obtain ⟨G1, Gp, Ch, G, hctx, hG, hC, hR, hB, hbs⟩ := xdrop_roll hD
  have hp' : SlotsAre mh (frame cfg m) (ip3S m (x 0) (x 1) (x 3) ++
      IpH9.slots m (x 0) (x 1) (x 2) .b0 ++ [(208, w (pe m (x 1) (x 0) (x 2)))]) := SlotsAre.left hs
  have hip3 := SlotsAre.left hp'
  have f184 : FrameU64 mh (frame cfg m) 184 (w (xe m x)) := SlotsAre.get hs (by simp [pS, dS, rS])
  have f208 : FrameU64 mh (frame cfg m) 208 (w (xe m x)) := SlotsAre.get hs (by simp [pS, dS, rS])
  have f8 : FrameU64 mh (frame cfg m) 8 (w (xe m x - xK m x)) := SlotsAre.get hs (by simp [pS, dS, rS])
  have f24 : FrameU64 mh (frame cfg m) 24 (ip m (x 7)) := SlotsAre.get hs (by simp [pS, dS, rS])
  have f264 : FrameU64 mh (frame cfg m) 264 (w (x 7)) := SlotsAre.get hs (by simp [pS, dS, rS])
  have f272 : FrameU64 mh (frame cfg m) 272 (w (x 8)) := SlotsAre.get hs (by simp [pS, dS, rS])
  have f296 : FrameU64 mh (frame cfg m) 296 (w (x 9 + 1 - 1)) := by
    rw [Nat.add_sub_cancel]; exact SlotsAre.get hs (by simp [pS, dS, rS])
  have f320 : FrameU64 mh (frame cfg m) 320 (w ((xP m x).bs (xbs m x - x 10) (x 6) (x 9 + 1) - xK m x)) := by
    rw [hbs, Nat.add_sub_cancel]; exact SlotsAre.get hs (by simp [pS, dS, rS])
  have f336 : FrameU64 mh (frame cfg m) 336 (w ((xP m x).bs (xbs m x - x 10) (x 6) (x 9 + 1))) := by
    rw [hbs]; exact SlotsAre.get hs (by simp [pS, dS, rS])
  have f352 : FrameU64 mh (frame cfg m) 352 (w (x 6)) := SlotsAre.get hs (by simp [pS, dS, rS])
  have f376 : FrameU64 mh (frame cfg m) 376 (w (xbs m x - x 10)) := SlotsAre.get hs (by simp [pS, dS])
  refine S2.s2F_of (S2.s2vars (dv m x)) (S2.s2vars_tail _) hp hpc hc hl hi ?_ ?_ trivial
  · have hL : SlotsAre mh (frame cfg m) (S2.s2Loop m (S2.s2vars (dv m x))) := by
      simp only [S2.s2Loop, SlotsAre]; exact ⟨f8, f24, f264, f272, trivial⟩
    have hB : SlotsAre mh (frame cfg m)
        [(184, w (S2.ye m (S2.s2vars (dv m x)))), (208, w (S2.ye m (S2.s2vars (dv m x))))] :=
      ⟨f184, f208, trivial⟩
    exact SlotsAre.append (SlotsAre.append hip3 hB)
      (SlotsAre.append hL ⟨f296, f320, f336, f352, f376, trivial⟩)
  · exact ⟨G1, Gp, Ch, G, hctx, hG, hC, hR, hB, h8, Nat.succ_pos _, rfl⟩

end X8

/-! ## `B9057+0x5cc4` (`cc`) with `bsp = bs`: no block swap, the drop done -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5cc4_0 : LeafGoal B9057.plan B9057.plan.cuts[348]! (B9057.plan.leaves addr% B9057 + 0x5cc4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s3F_A8 hA
  have hn := drop_nums hlv hip hP
  have hl28 := lvLen hpre
  obtain ⟨he, hK, hb2a, hla, hb12, hb2, hl1, hl2, hl3, -, -⟩ := hn
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hcc, hdp, hspl, hmt, hCp, hK512⟩ := hP
  have hlK : x 5 ≤ xK m x := hdp.1.1.2.2.2.1
  have hsp1 : xbs m x - x 5 ≤ x 10 := hspl.1
  have hsp2 : x 10 ≤ xbs m x := hspl.2.1
  have s288 : (Sym.init 0 288 8).eval (envF cfg m mh) = w (xbs m x) := lvSlot hsl (by simp [S3.slots, dS])
  have s344 : (Sym.init 0 344 8).eval (envF cfg m mh) = w (x 10) := lvSlot hsl (by simp [S3.slots, dS])
  have hc0 := hc _ List.mem_cons_self
  simp only [S3.env, SBool.eval, s288, s344, wBeqIff (show xbs m x < 2 ^ 64 by omega)
    (show x 10 < 2 ^ 64 by omega)] at hc0
  refine ⟨by simp, by dsimp only; simp only [S3.bud, bF9, bI0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  change Match (envF cfg m mh) _ m' at hm'
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  exit_intro
  all_goals dsimp only
  · exact he
  · exact X8.dc8_of hpre he hcom' hlv hip hsl'
      ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs.keep fun _ _ _ _ => hall _, hcc.keep fun _ _ _ _ => hall _,
        hdp, hspl, hmt, G, hCp, by rw [show xbs m x - x 10 = 0 by omega, bswapG_zero]⟩ h8
  · have k : ∀ o, S2.sN2 o m m' = sN o m mh := fun o => sN_keep hall o
    have v : ∀ o v, (o, w v) ∈ pS m x ++ dS m x → v < 2 ^ 64 → sN o m mh = v := fun o v h hv => by
      rw [sN_val hsl h]; exact C10553.w_toNat hv
    have n184 := v 184 (xe m x) (by simp [pS, dS, rS]) (by omega)
    have n208 := v 208 (xe m x) (by simp [pS, dS, rS]) (by omega)
    have n320 := v 320 (xbs m x) (by simp [pS, dS, rS]) (by omega)
    have n336 := v 336 (xbs m x + xK m x) (by simp [pS, dS, rS]) (by omega)
    have n344 := v 344 (x 10) (by simp [pS, dS, rS]) (by omega)
    have n376 := v 376 (xbs m x - x 10) (by simp [pS, dS, rS]) (by omega)
    simp only [S2.S2.bud, S2.bF2, S2.psi2, S3.bud, bF9, pD, psi9, k, bI0_keep hall,
      n184, n208, n320, n336, n344, n376]
    rw [show xbs m x - (xbs m x - x 10) = x 10 by omega]
    omega

/-- The budget at the head from a drop's state on two machines with the drop's slots: the
potential after the drop is the same, `2^13 + 1100` of it is spare. -/
theorem X8.bud_dc8 {m mh m' : Machine} {x : Vars} (hsl : SlotsAre mh (frame cfg m) (pS m x ++ dS m x))
    (hsl' : SlotsAre m' (frame cfg m) (pS m x ++ dS m x)) (hl28 : len m < 2 ^ 28)
    (hel : xe m x ≤ len m) (hbs : xbs m x + xK m x ≤ len m) (hsp : x 10 ≤ xbs m x) :
    S2.S2.bud m m' .dc8 + 2 ^ 13 + 1100 = bF9 (sN 208 m mh) m mh + pD m mh + 3000 := by
  have e := fun o h => sN_same hsl hsl' (fun p hp => hp) (o := o) h
  have eI : bI0 m m' = bI0 m mh := by
    have h112 := e 112 (by simp [pS, ip3S, i1B, exists_or])
    simp only [sN] at h112
    simp only [bI0, slS, h112]
  have k : ∀ o, S2.sN2 o m m' = sN o m m' := fun o => rfl
  have v : ∀ o v, (o, w v) ∈ pS m x ++ dS m x → v < 2 ^ 64 → sN o m mh = v := fun o v h hv => by
    rw [sN_val hsl h]; exact C10553.w_toNat hv
  have n184 := v 184 (xe m x) (by simp [pS, dS, rS]) (by omega)
  have n208 := v 208 (xe m x) (by simp [pS, dS, rS]) (by omega)
  have n320 := v 320 (xbs m x) (by simp [pS, dS, rS]) (by omega)
  have n336 := v 336 (xbs m x + xK m x) (by simp [pS, dS, rS]) (by omega)
  have n344 := v 344 (x 10) (by simp [pS, dS, rS]) (by omega)
  have n376 := v 376 (xbs m x - x 10) (by simp [pS, dS, rS]) (by omega)
  simp only [S2.S2.bud, S2.bF2, S2.psi2, pD, psi9, bF9, k, eI,
    e 184 (by simp [pS, dS, rS, exists_or]), e 264 (by simp [pS, dS, rS, exists_or]),
    e 272 (by simp [pS, dS, rS, exists_or]), e 320 (by simp [pS, dS, rS, exists_or]),
    e 336 (by simp [pS, dS, rS, exists_or]), e 376 (by simp [pS, dS, exists_or]),
    n184, n208, n320, n336, n344, n376]
  rw [show xbs m x - (xbs m x - x 10) = x 10 by omega]
  omega

/-! ## `B9057+0x621c` (`b2`): the last element of `blockSwap(bs, buffer2.start, K)`, `bsp = bs` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_621c_1 : LeafGoal B9057.plan B9057.plan.cuts[349]! (B9057.plan.leaves addr% B9057 + 0x621c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s3F_A8 hA
  have hn := drop_nums hlv hip hP
  have hl28 := lvLen hpre
  obtain ⟨he, hK, hb2a, hla, hb12, hb2, hl1, hl2, hl3, -, -⟩ := hn
  have hr' := hr
  simp only [S3.regs, RegsAre] at hr'
  obtain ⟨r1, r10, r11, r12, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hcc, hdp, hspl, hmt, G4, hMg, hG, h512, hi⟩ := hP
  have hb2' := hb2 h512
  have hsp2 : x 10 ≤ xbs m x := hspl.2.1
  have hE : S3.env m mh .b2 = envBw 11 11 1 10 m mh := rfl
  have s288 : (Sym.init 2 288 8).eval (envBw 11 11 1 10 m mh) = w (xbs m x) :=
    W3.bwSlot hsl (by simp [S3.slots, dS])
  have s344 : (Sym.init 2 344 8).eval (envBw 11 11 1 10 m mh) = w (x 10) :=
    W3.bwSlot hsl (by simp [S3.slots, dS])
  have hc0 := hc _ List.mem_cons_self
  simp only [hE, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, W3.bwVars, r12,
    W3.w_dec (show 1 ≤ xK m x - x 12 by omega) (by omega), pwEq0 (show xK m x - x 12 - 1 < 2 ^ 64 by omega)] at hc0
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [hE, SBool.eval, s288, s344, wBeqIff (show xbs m x < 2 ^ 64 by omega)
    (show x 10 < 2 ^ 64 by omega)] at hc1
  refine ⟨by simp, by dsimp only; simp only [S3.bud, bF9, bI0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  change Match (envBw 11 11 1 10 m mh) _ m' at hm'
  change SameOutside (InWritable (envBw 11 11 1 10 m mh) (SBw 11 11 1 10)) mh m' at hso
  obtain ⟨hcom', hs', hfk⟩ := W3.bwStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := xb2s m x + x 12) (y := xbs m x + x 12) (by rw [r11]; exact pSubC _ _)
    (by rw [r1]; exact ip_step r10 (by omega)) (by simp only [xb2s] at *; omega) (by omega)
    (by simp only [xb2s] at *; omega) hs
  rw [W3.swG_comm, hG] at hs'
  have hG' := bswapG_succ G4 (x := xbs m x) (y := xb2s m x) hi (.inr (.inl (by simp only [xb2s] at *; omega)))
  rw [show x 12 + 1 = xK m x by omega] at hG'
  have hsl' := slots_frame hfk rfl hsl
  exit_intro
  all_goals dsimp only
  · exact he
  · refine X8.dc8_of hpre he hcom' hlv hip hsl'
      ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', hcc.keep fun e he' o ho => ?_, hdp, hspl, hmt, _,
        ⟨G4, hMg, .inr ⟨h512, hG'⟩⟩, by rw [show xbs m x - x 10 = 0 by omega, bswapG_zero]; rfl⟩ h8
    rw [cbase, add_w_add]; exact hfk _ (by simp only [cfg_fs, cfgE] at *; omega)
  · obtain ⟨hb, h312, h376⟩ := W3.bP_same hsl hsl'
    have hd := X8.bud_dc8 hsl hsl' hl28 (by omega) (by omega) hsp2
    have n10 : rN 10 mh = x 12 := by simp only [rN, r10, w, BitVec.toNat_ofNat]; omega
    have n312 : sN 312 m mh = xK m x := by
      rw [sN_val hsl (v := w (xK m x)) (by simp [S3.slots, pS, ip3S])]
      exact C10553.w_toNat (by omega)
    simp only [S3.bud, n10, n312]
    omega

/-! ## `B9057+0x63f0` (`bb`): the last element of `blockSwap(bsp, bs + K − (bs − bsp), bs − bsp)` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_63f0_1 : LeafGoal B9057.plan B9057.plan.cuts[350]! (B9057.plan.leaves addr% B9057 + 0x63f0)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s3F_A8 hA
  have hn := drop_nums hlv hip hP
  have hl28 := lvLen hpre
  obtain ⟨he, hK, hb2a, hla, hb12, hb2, hl1, hl2, hl3, -, -⟩ := hn
  have hr' := hr
  simp only [S3.regs, RegsAre] at hr'
  obtain ⟨r10, r11, r12, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hcc, hdp, hspl, hmt, G5, hCp, hG, hi⟩ := hP
  have hlK : x 5 ≤ xK m x := hdp.1.1.2.2.2.1
  have hsp1 : xbs m x - x 5 ≤ x 10 := hspl.1
  have hsp2 : x 10 ≤ xbs m x := hspl.2.1
  have hE : S3.env m mh .bb = envBw 12 11 11 10 m mh := rfl
  have s376 : (Sym.init 2 376 8).eval (envBw 12 11 11 10 m mh) = w (xbs m x - x 10) :=
    W3.bwSlot hsl (by simp [S3.slots, dS])
  have hc0 := hc _ List.mem_cons_self
  simp only [hE, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, W3.bwVars, r10, s376,
    C10553.w_add_one, wBeqIff (show x 12 + 1 < 2 ^ 64 by omega) (show xbs m x - x 10 < 2 ^ 64 by omega)] at hc0
  refine ⟨by simp, by dsimp only; simp only [S3.bud, bF9, bI0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  change Match (envBw 12 11 11 10 m mh) _ m' at hm'
  change SameOutside (InWritable (envBw 12 11 11 10 m mh) (SBw 12 11 11 10)) mh m' at hso
  obtain ⟨hcom', hs', hfk⟩ := W3.bwStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := x 10 + x 12) (y := xbs m x + xK m x - (xbs m x - x 10) + x 12) (by rw [r12]; exact pSubC _ _)
    (by rw [r11]; exact ip_step r10 (by omega)) (by omega) (by omega) (by omega) hs
  rw [hG] at hs'
  have hG' := bswapG_succ G5 (x := x 10) (y := xbs m x + xK m x - (xbs m x - x 10)) hi (.inl (by omega))
  rw [hc0] at hG'
  have hsl' := slots_frame hfk rfl hsl
  exit_intro
  all_goals dsimp only
  · exact he
  · refine X8.dc8_of hpre he hcom' hlv hip hsl'
      ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', hcc.keep fun e he' o ho => ?_, hdp, hspl, hmt, G5, hCp, hG'⟩ h8
    rw [cbase, add_w_add]; exact hfk _ (by simp only [cfg_fs, cfgE] at *; omega)
  · obtain ⟨hb, h312, h376⟩ := W3.bP_same hsl hsl'
    have hd := X8.bud_dc8 hsl hsl' hl28 (by omega) (by omega) hsp2
    have n10 : rN 10 mh = x 12 := by simp only [rN, r10, w, BitVec.toNat_ofNat]; omega
    have n376 : sN 376 m mh = xbs m x - x 10 := by
      rw [sN_val hsl (v := w (xbs m x - x 10)) (by simp [S3.slots, dS])]
      exact C10553.w_toNat (by omega)
    simp only [S3.bud, n10, n376]
    omega

end ZesuExec.Fn.SortBlock.C9057
