import ZesuExec.Fn.SortBlock.C9057.IpW3Swap

/-!
# `sort.block.block__anon_9057`: the `SBw` swap step and the drop's `blockSwap` loops (S33 wave 2, W3)

`bwStep`: a run from `S3.SBw` that exchanges its two elements (the 24-byte swap of `blockSwap`'s
inlined loop), as `QwCpy.lean`'s `swStep` for `SSw`. The loops' back edges: `B9057+0x621c` (`b2`,
`blockSwap(bs, buffer2.start, K)`) and `B9057+0x63f0` (`bb`, `blockSwap(bsp, bs + K − (bs − bsp),
bs − bsp)`).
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
variable {m mh : Machine}

/-- A run from `SBw rX oX rB rI` that exchanges its two elements (`swB`) and writes nothing of the
frame, the elements items `x ≠ y`: `Common`, the items exchanged (`swG`), every frame byte kept. -/
theorem bwStep {m' : Machine} {rX oX rB rI : Nat} {lS : SState} (h : Pre cfg m) (hc : Common cfg m mh)
    (hm : Match (envBw rX oX rB rI m mh) lS m')
    (hso : SameOutside (InWritable (envBw rX oX rB rI m mh) (SBw rX oX rB rI)) mh m')
    (hlen : lS.regions.length = 3) (hsw : swB lS.mem = true)
    (hnf : (lS.mem.all fun x => x.r != 2) = true)
    (h2 : lS.reg 2 = .ptr 2 0) (h8 : lS.reg 8 = .ptr 2 cfg.fs)
    {x y : Nat} (hx : mh.reg (Fin.ofNat 32 rX) - w oX = ip m x)
    (hy : mh.reg (Fin.ofNat 32 rB) + w (24 * (mh.reg (Fin.ofNat 32 rI)).toNat) = ip m y)
    (hxl : x < len m) (hyl : y < len m) (hxy : x ≠ y)
    {G : Nat → Nat → Byte} (hI : SliceIs cfg.E (len m) (ptr m) mh G) :
    Common cfg m m' ∧ SliceIs cfg.E (len m) (ptr m) m' (swG G x y) ∧
      (∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) := by
  have hb0 : (envBw rX oX rB rI m mh).base 0 = ip m x := by simp [envBw, entryEnv, Env.base, hx]
  have hb1 : (envBw rX oX rB rI m mh).base 1 = ip m y := by simp [envBw, entryEnv, Env.base, hy]
  have hb2 : (envBw rX oX rB rI m mh).base 2 = frame cfg m := by simp [envBw, entryEnv, Env.base]
  have hm0 : ∀ r j, (envBw rX oX rB rI m mh).byte0 r j =
      (mh.mem ((envBw rX oX rB rI m mh).base r + w j)).getD 0 := fun _ _ => rfl
  simp only [swB, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    beq_iff_eq] at hsw
  have hnf' : ∀ x ∈ lS.mem, x.r ≠ 2 := by
    simp only [List.all_eq_true, bne_iff_ne, ne_eq] at hnf; exact hnf
  have hw0 : ∀ j < 24, m'.mem (ip m x + w j) = some ((mh.mem (ip m y + w j)).getD 0) := by
    intro j hj
    have := MergeInPlace.mem_of_src hm (by omega) (by simp [envBw, entryEnv, Env.size]; omega) (hsw j hj).1
    rw [hb0, hm0, hb1] at this; exact this
  have hw1 : ∀ j < 24, m'.mem (ip m y + w j) = some ((mh.mem (ip m x + w j)).getD 0) := by
    intro j hj
    have := MergeInPlace.mem_of_src hm (by omega) (by simp [envBw, entryEnv, Env.size]; omega) (hsw j hj).2
    rw [hb1, hm0, hb0] at this; exact this
  have hfk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
    intro j hj
    have := hm.mem 2 j (by omega) (by simp [envBw, entryEnv, Env.size]; omega)
    rw [hb2, memByte_none hnf', hm0, hb2] at this
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (el_frame h hc hj)
    rw [this, hb]; rfl
  have hxN := itemN0 h hxl
  have hyN := itemN0 h hyl
  have hfit := pre_hfit h
  simp only [cfgE] at hxN hyN hfit
  have hch : ∀ a, m'.mem a ≠ mh.mem a → InRange (ip m x) 24 a ∨ InRange (ip m y) 24 a := by
    intro a ha
    by_cases hW : InWritable (envBw rX oX rB rI m mh) (SBw rX oX rB rI) a
    · obtain ⟨k, R, j, hR, -, hj, rfl⟩ := MergeInPlace.inW_entry hW
      rcases k with _ | _ | _ | k
      · have hj' : j < 24 := by simpa using hj
        refine .inl ?_
        show InRange _ 24 ((mh.reg (Fin.ofNat 32 rX) - w oX) + w j); rw [hx]
        have := toNat_add_ofNat (b := ip m x) (j := j) (by simp only [ip]; omega)
        unfold InRange; rw [this]; omega
      · have hj' : j < 24 := by simpa using hj
        refine .inr ?_
        show InRange _ 24 ((mh.reg (Fin.ofNat 32 rB) + w (24 * (mh.reg (Fin.ofNat 32 rI)).toNat)) + w j)
        rw [hy]
        have := toNat_add_ofNat (b := ip m y) (j := j) (by simp only [ip]; omega)
        unfold InRange; rw [this]; omega
      · exact absurd (hfk j (by simpa using hj)) (by simpa using ha)
      · simp at hR
    · exact absurd (hso a hW) ha
  have hsp : m'.reg 2 = mh.reg 2 ∧ m'.reg 8 = mh.reg 8 := by
    obtain ⟨-, hs2, hs8, -⟩ := hc
    constructor
    · rw [← hm.regs 2]; show Sym.eval _ (lS.reg 2) = _; rw [h2]; simp [Sym.eval, hb2, hs2]
    · rw [← hm.regs 8]; show Sym.eval _ (lS.reg 8) = _
      rw [h8, hs8]; simp only [Sym.eval, hb2]; unfold frame; exact ofInt_cancel _ _
  refine ⟨common_frame h hc (fun a ha => .inr ?_) (fun j hj => by rw [hfk j hj]; exact el_frame h hc hj)
    hsp.1 hsp.2, fun e he o ho => ?_, hfk⟩
  · rcases hch a ha with hr | hr
    · exact elem_in h hxl hr
    · exact elem_in h hyl hr
  · simp only [cfgE] at ho
    unfold swG
    by_cases ex : e = x
    · subst ex
      have hv := hI y hyl o (by simp only [cfgE]; omega)
      rw [if_pos rfl, show ptr m + w (cfg.E * e + o) = ip m e + w o by rw [ip, add_w_add]; rfl, hw0 o ho,
        ip, add_w_add, show ptr m + w (24 * y + o) = ptr m + BitVec.ofNat 64 (cfg.E * y + o) from rfl, hv]; rfl
    by_cases ey : e = y
    · subst ey
      have hv := hI x hxl o (by simp only [cfgE]; omega)
      rw [if_neg ex, if_pos rfl, show ptr m + w (cfg.E * e + o) = ip m e + w o by rw [ip, add_w_add]; rfl,
        hw1 o ho, ip, add_w_add, show ptr m + w (24 * x + o) = ptr m + BitVec.ofNat 64 (cfg.E * x + o) from rfl, hv]; rfl
    rw [if_neg ex, if_neg ey]
    refine (Classical.byContradiction fun hne => ?_ : m'.mem _ = mh.mem _).trans (hI e he o (by simp only [cfgE]; omega))
    rcases hch _ hne with hr | hr
    · exact ex (ip_range h hxl he ho hr)
    · exact ey (ip_range h hyl he ho hr)

end

theorem swG_comm (G : Nat → Nat → Byte) (a b : Nat) : swG G a b = swG G b a := by
  funext e o; simp only [swG]; ifs_omega

section
variable {m mh : Machine} {rX oX rB rI : Nat}

theorem bwVars (i : Nat) : (envBw rX oX rB rI m mh).vars i = mh.reg (Fin.ofNat 32 i) := rfl

theorem bwBase0 : (envBw rX oX rB rI m mh).base 0 = mh.reg (Fin.ofNat 32 rX) - w oX := by
  simp [envBw, entryEnv, Env.base]

theorem bwSlot {L : List (Nat × Word)} (hsl : SlotsAre mh (frame cfg m) L) {off : Nat} {v : Word}
    (hin : (off, v) ∈ L) : (Sym.init 2 off 8).eval (envBw rX oX rB rI m mh) = v :=
  C10553.init_frame (fun _ => rfl) (SlotsAre.get hsl hin)

/-- The run's `rB` (`base − 24·rI`) is the start's. -/
theorem bwReg (rB rI : Nat) (rX oX : Nat) :
    (Sym.bin .sub (.ptr 1 0) (ix24 rI)).eval (envBw rX oX rB rI m mh) = mh.reg (Fin.ofNat 32 rB) :=
  bw_base rB rI _ _ rfl

end

/-- `bF9 + pD` over two machines with the drop's slots. -/
theorem bP_same {m mh m' : Machine} {x : Vars} (hsl : SlotsAre mh (frame cfg m) (pS m x ++ dS m x))
    (hsl' : SlotsAre m' (frame cfg m) (pS m x ++ dS m x)) :
    bF9 (sN 208 m m') m m' + pD m m' = bF9 (sN 208 m mh) m mh + pD m mh ∧
      sN 312 m m' = sN 312 m mh ∧ sN 376 m m' = sN 376 m mh := by
  have e := fun o h => sN_same hsl hsl' (fun p hp => hp) (o := o) h
  have h312 := e 312 (by simp [pS, ip3S, exists_or, exists_eq', exists_eq])
  have h376 := e 376 (by simp [dS, exists_or, exists_eq', exists_eq])
  have hb := bM_same hsl hsl' 0 0
  simp only [bM] at hb
  rw [h312] at hb
  exact ⟨by omega, h312, h376⟩

end W3

/-! ## `B9057+0x621c` (`b2`): one more element of `blockSwap(bs, buffer2.start, K)` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_621c_0 : LeafGoal B9057.plan B9057.plan.cuts[349]! (B9057.plan.leaves addr% B9057 + 0x621c)[0]! := by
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
  have hc0 := hc _ List.mem_cons_self
  simp only [hE, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, W3.bwVars, r12,
    W3.w_dec (show 1 ≤ xK m x - x 12 by omega) (by omega)] at hc0
  have hc0' : xK m x - x 12 - 1 ≠ 0 := fun h => by
    rw [h] at hc0; exact absurd hc0 (by decide)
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
  have hsl' := slots_frame hfk rfl hsl
  have g10 : m'.reg (Fin.ofNat 32 10) = w (x 12 + 1) := by
    rw [Rotate.reg_at hm' 10]
    show (Sym.bin .add (.var 10) (.lit 1)).eval (envBw 11 11 1 10 m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, W3.bwVars, r10, C10553.w_add_one]
  have g12 : m'.reg (Fin.ofNat 32 12) = w (xK m x - (x 12 + 1)) := by
    rw [Rotate.reg_at hm' 12]
    show (Sym.bin .add (.var 12) (.lit 18446744073709551615)).eval (envBw 11 11 1 10 m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, W3.bwVars, r12,
      W3.w_dec (show 1 ≤ xK m x - x 12 by omega) (by omega)]
    exact congrArg w (by omega)
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (xb2s m x + (x 12 + 1)) + w 11 := by
    rw [Rotate.reg_at hm' 11]; show (Sym.ptr 0 35).eval (envBw 11 11 1 10 m mh) = _
    rw [Sym.eval_ptr, W3.bwBase0, r11, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have g1 : m'.reg (Fin.ofNat 32 1) = ip m (xbs m x) := by
    rw [Rotate.reg_at hm' 1, ← r1]; exact W3.bwReg 1 10 11 11
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s3F_of (ph := .b2) (vset (v16 x) 12 (x 12 + 1)) (vset_tail x) hpre he hcom' hlv hip hsl' ?_ ?_ h8
    · refine ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', hcc.keep fun e he' o ho => ?_, hdp, hspl, hmt, G4, hMg,
        hG', h512, (show x 12 + 1 < xK m x by omega)⟩
      rw [cbase, add_w_add]; exact hfk _ (by simp only [cfg_fs, cfgE] at *; omega)
    · exact ⟨g1, g10, g11, g12, trivial⟩
  · obtain ⟨hb, h312, h376⟩ := W3.bP_same hsl hsl'
    have n10 : rN 10 mh = x 12 := by simp only [rN, r10, w, BitVec.toNat_ofNat]; omega
    have n10' : rN 10 m' = x 12 + 1 := by simp only [rN, g10, w, BitVec.toNat_ofNat]; omega
    have n312 : sN 312 m mh = xK m x := by
      rw [sN_val hsl (v := w (xK m x)) (by simp [S3.slots, pS, ip3S])]
      exact C10553.w_toNat (by omega)
    simp only [S3.bud, n10, n10', h312, h376, n312]
    omega

/-! ## `B9057+0x63f0` (`bb`): one more element of `blockSwap(bsp, bs + K − (bs − bsp), bs − bsp)` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_63f0_0 : LeafGoal B9057.plan B9057.plan.cuts[350]! (B9057.plan.leaves addr% B9057 + 0x63f0)[0]! := by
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
  have hE : S3.env m mh .bb = envBw 12 11 11 10 m mh := rfl
  have s376 : (Sym.init 2 376 8).eval (envBw 12 11 11 10 m mh) = w (xbs m x - x 10) :=
    W3.bwSlot hsl (by simp [S3.slots, dS])
  have hc0 := hc _ List.mem_cons_self
  simp only [hE, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, W3.bwVars, r10, s376,
    C10553.w_add_one, wNeIff (show x 12 + 1 < 2 ^ 64 by omega) (show xbs m x - x 10 < 2 ^ 64 by omega)] at hc0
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
  have hsl' := slots_frame hfk rfl hsl
  have g10 : m'.reg (Fin.ofNat 32 10) = w (x 12 + 1) := by
    rw [Rotate.reg_at hm' 10]
    show (Sym.bin .add (.var 10) (.lit 1)).eval (envBw 12 11 11 10 m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, W3.bwVars, r10, C10553.w_add_one]
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (x 10 + (x 12 + 1)) + w 11 := by
    rw [Rotate.reg_at hm' 12]; show (Sym.ptr 0 35).eval (envBw 12 11 11 10 m mh) = _
    rw [Sym.eval_ptr, W3.bwBase0, r12, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (xbs m x + xK m x - (xbs m x - x 10)) := by
    rw [Rotate.reg_at hm' 11, ← r11]; exact W3.bwReg 11 10 12 11
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s3F_of (ph := .bb) (vset (v16 x) 12 (x 12 + 1)) (vset_tail x) hpre he hcom' hlv hip hsl' ?_ ?_ h8
    · refine ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', hcc.keep fun e he' o ho => ?_, hdp, hspl, hmt, G5, hCp,
        hG', (show x 12 + 1 < xbs m x - x 10 by omega)⟩
      rw [cbase, add_w_add]; exact hfk _ (by simp only [cfg_fs, cfgE] at *; omega)
    · exact ⟨g10, g11, g12, trivial⟩
  · obtain ⟨hb, h312, h376⟩ := W3.bP_same hsl hsl'
    have n10 : rN 10 mh = x 12 := by simp only [rN, r10, w, BitVec.toNat_ofNat]; omega
    have n10' : rN 10 m' = x 12 + 1 := by simp only [rN, g10, w, BitVec.toNat_ofNat]; omega
    have n376 : sN 376 m mh = xbs m x - x 10 := by
      rw [sN_val hsl (v := w (xbs m x - x 10)) (by simp [S3.slots, dS])]
      exact C10553.w_toNat (by omega)
    simp only [S3.bud, n10, n10', h376, n376]
    omega

end ZesuExec.Fn.SortBlock.C9057
