import ZesuExec.Fn.SortBlock.C9057.IpW3Bw

/-!
# `sort.block.block__anon_9057`: into the drop's last `blockSwap` (S33 wave 2, W3)

The entries of `blockSwap(bsp, bs + K − (bs − bsp), bs − bsp)` (`B9057+0x63f0`, `bb`, no element
swapped) when `bsp ≠ bs`: after the copy into the cache (`B9057+0x5cc4`, `cc`) and after the last
element of `blockSwap(bs, buffer2.start, K)` (`B9057+0x621c`, `b2`).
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

/-- `items.ptr + 11 + 24·k`, as the code computes `&items[k] + 11`. -/
theorem ip11 (m : Machine) (k : Nat) : ptr m + w 11 + w (24 * k) = ip m (k + 0) + w 11 := by
  simp only [ip, Nat.add_zero]
  rw [BitVec.add_assoc, BitVec.add_comm (w 11), ← BitVec.add_assoc]

end W3

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5cc4_1 : LeafGoal B9057.plan B9057.plan.cuts[348]! (B9057.plan.leaves addr% B9057 + 0x5cc4)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s3F_A8 hA
  have hn := drop_nums hlv hip hP
  have hl28 := lvLen hpre
  obtain ⟨he, hK, hb2a, hla, hb12, hb2, hl1, hl2, hl3, -, -⟩ := hn
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hcc, hdp, hspl, hmt, hCp, hK512⟩ := hP
  have hlK : x 5 ≤ xK m x := hdp.1.1.2.2.2.1
  have hsp1 : xbs m x - x 5 ≤ x 10 := hspl.1
  have s288 : (Sym.init 0 288 8).eval (envF cfg m mh) = w (xbs m x) := lvSlot hsl (by simp [S3.slots, dS])
  have s344 : (Sym.init 0 344 8).eval (envF cfg m mh) = w (x 10) := lvSlot hsl (by simp [S3.slots, dS])
  have s336 : (Sym.init 0 336 8).eval (envF cfg m mh) = w (xbs m x + xK m x) :=
    lvSlot hsl (by simp [S3.slots, dS, rS])
  have s376 : (Sym.init 0 376 8).eval (envF cfg m mh) = w (xbs m x - x 10) := lvSlot hsl (by simp [S3.slots, dS])
  have s240 : (Sym.init 0 240 8).eval (envF cfg m mh) = ptr m + w 11 :=
    lvSlot hsl (by simp [S3.slots, pS, ip3S, i1B, Lv.slots, lvBase])
  have s248 : (Sym.init 0 248 8).eval (envF cfg m mh) = ptr m :=
    lvSlot hsl (by simp [S3.slots, pS, ip3S, i1B, Lv.slots, lvBase])
  have hc0 := hc _ List.mem_cons_self
  simp only [S3.env, SBool.eval, s288, s344, wNeIff (show xbs m x < 2 ^ 64 by omega)
    (show x 10 < 2 ^ 64 by omega)] at hc0
  refine ⟨by simp, by dsimp only; simp only [S3.bud, bF9, bI0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  change Match (envF cfg m mh) _ m' at hm'
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have g10 : m'.reg (Fin.ofNat 32 10) = w 0 := by rw [Rotate.reg_at hm' 10]; rfl
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (xbs m x + xK m x - (xbs m x - x 10)) := by
    rw [Rotate.reg_at hm' 11]
    show (Sym.bin .add (.init 0 248 8) (.bin .sub (.bin .sll (.bin .sub (.init 0 336 8) (.init 0 376 8)) (.lit 5))
      (.bin .sll (.bin .sub (.init 0 336 8) (.init 0 376 8)) (.lit 3)))).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s248, s336, s376]
    rw [wsub (by omega) (by omega), ev24 (by omega)]
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (x 10 + 0) + w 11 := by
    rw [Rotate.reg_at hm' 12]
    show (Sym.bin .add (.init 0 240 8) (.bin .sub (.bin .sll (.init 0 344 8) (.lit 5))
      (.bin .sll (.init 0 344 8) (.lit 3)))).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s240, s344]
    rw [ev24 (by omega)]; exact W3.ip11 m _
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s3F_of (ph := .bb) (vset (v16 x) 12 0) (vset_tail x) hpre he hcom' hlv hip hsl' ?_ ?_ h8
    · exact ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs.keep fun _ _ _ _ => hall _, hcc.keep fun _ _ _ _ => hall _,
        hdp, hspl, hmt, G, hCp, (bswapG_zero G _ _).symm, (show 0 < xbs m x - x 10 by omega)⟩
    · exact ⟨g10, g11, g12, trivial⟩
  · simp only [S3.bud, bF9, pD, sN_keep hall, bI0_keep hall, rN, g10]
    simp only [w, BitVec.toNat_ofNat]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_621c_2 : LeafGoal B9057.plan B9057.plan.cuts[349]! (B9057.plan.leaves addr% B9057 + 0x621c)[2]! := by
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
  have hE : S3.env m mh .b2 = envBw 11 11 1 10 m mh := rfl
  have s288 : (Sym.init 2 288 8).eval (envBw 11 11 1 10 m mh) = w (xbs m x) :=
    W3.bwSlot hsl (by simp [S3.slots, dS])
  have s344 : (Sym.init 2 344 8).eval (envBw 11 11 1 10 m mh) = w (x 10) :=
    W3.bwSlot hsl (by simp [S3.slots, dS])
  have s336 : (Sym.init 2 336 8).eval (envBw 11 11 1 10 m mh) = w (xbs m x + xK m x) :=
    W3.bwSlot hsl (by simp [S3.slots, dS, rS])
  have s376 : (Sym.init 2 376 8).eval (envBw 11 11 1 10 m mh) = w (xbs m x - x 10) :=
    W3.bwSlot hsl (by simp [S3.slots, dS])
  have s240 : (Sym.init 2 240 8).eval (envBw 11 11 1 10 m mh) = ptr m + w 11 :=
    W3.bwSlot hsl (by simp [S3.slots, pS, ip3S, i1B, Lv.slots, lvBase])
  have s248 : (Sym.init 2 248 8).eval (envBw 11 11 1 10 m mh) = ptr m :=
    W3.bwSlot hsl (by simp [S3.slots, pS, ip3S, i1B, Lv.slots, lvBase])
  have hc0 := hc _ List.mem_cons_self
  simp only [hE, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, W3.bwVars, r12,
    W3.w_dec (show 1 ≤ xK m x - x 12 by omega) (by omega), pwEq0 (show xK m x - x 12 - 1 < 2 ^ 64 by omega)] at hc0
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [hE, SBool.eval, s288, s344, wNeIff (show xbs m x < 2 ^ 64 by omega)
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
  have g10 : m'.reg (Fin.ofNat 32 10) = w 0 := by rw [Rotate.reg_at hm' 10]; rfl
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (xbs m x + xK m x - (xbs m x - x 10)) := by
    rw [Rotate.reg_at hm' 11]
    show (Sym.bin .add (.init 2 248 8) (.bin .sub (.bin .sll (.bin .sub (.init 2 336 8) (.init 2 376 8)) (.lit 5))
      (.bin .sll (.bin .sub (.init 2 336 8) (.init 2 376 8)) (.lit 3)))).eval (envBw 11 11 1 10 m mh) = _
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s248, s336, s376]
    rw [wsub (by omega) (by omega), ev24 (by omega)]
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (x 10 + 0) + w 11 := by
    rw [Rotate.reg_at hm' 12]
    show (Sym.bin .add (.init 2 240 8) (.bin .sub (.bin .sll (.init 2 344 8) (.lit 5))
      (.bin .sll (.init 2 344 8) (.lit 3)))).eval (envBw 11 11 1 10 m mh) = _
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s240, s344]
    rw [ev24 (by omega)]; exact W3.ip11 m _
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s3F_of (ph := .bb) (vset (v16 x) 12 0) (vset_tail x) hpre he hcom' hlv hip hsl' ?_ ?_ h8
    · refine ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', hcc.keep fun e he' o ho => ?_, hdp, hspl, hmt, _,
        ⟨G4, hMg, .inr ⟨h512, hG'⟩⟩, (bswapG_zero _ _ _).symm, (show 0 < xbs m x - x 10 by omega)⟩
      rw [cbase, add_w_add]; exact hfk _ (by simp only [cfg_fs, cfgE] at *; omega)
    · exact ⟨g10, g11, g12, trivial⟩
  · obtain ⟨hb, h312, h376⟩ := W3.bP_same hsl hsl'
    have n10 : rN 10 mh = x 12 := by simp only [rN, r10, w, BitVec.toNat_ofNat]; omega
    have n10' : rN 10 m' = 0 := by simp only [rN, g10, w, BitVec.toNat_ofNat]
    have n312 : sN 312 m mh = xK m x := by
      rw [sN_val hsl (v := w (xK m x)) (by simp [S3.slots, pS, ip3S])]
      exact C10553.w_toNat (by omega)
    simp only [S3.bud, n10, n10', h312, h376, n312]
    omega

end ZesuExec.Fn.SortBlock.C9057
