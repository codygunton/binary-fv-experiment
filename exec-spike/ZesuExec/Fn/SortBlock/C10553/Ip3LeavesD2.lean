import ZesuExec.Fn.SortBlock.C10553.IpLeafLib
import ZesuExec.Fn.SortBlock.C10553.Ip4LeavesE

/-!
# `sort.block.block__anon_10553`: the uneven rotation and roll end, leaves (S28, P3; plan 448–455)
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy SlotsAre FrameU64 Inv MergeOf Sorted)
open ZesuExec.Fn.Rotate (SliceIs RegsAre)

set_option maxRecDepth 8000

/-! ## Helpers -/

/-- `x` with variable `i` set to `v`. -/
def setv (x : Vars) (i v : Nat) : Vars := fun j => if j = i then v else x j

section
variable {m mh m' : Machine} {ss : SState}

/-- The cache, kept by a run from `SF` that writes only below offset 424. -/
theorem cache_keepF (hm : Match (envF cfg m mh) ss m') (hr : 0 < ss.regions.length)
    (hw : (ss.mem.all fun x => x.r != 0 || decide (x.off + x.n ≤ 424)) = true)
    (hc : Common cfg m mh) (h : Pre cfg m) {Ch : Nat → Nat → Byte} (hC : CacheIs m mh Ch) :
    CacheIs m m' Ch :=
  hC.keep fun e he o ho => by
    rw [cbase_add]
    exact frame_keep_hi hm hr hw hc h (by omega) (by simp only [cfg_fs, cfgE] at *; omega)

/-- The cache, kept by a step that keeps every frame byte. -/
theorem cache_keep_frame (hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j))
    {Ch : Nat → Nat → Byte} (hC : CacheIs m mh Ch) : CacheIs m m' Ch :=
  hC.keep fun e he o ho => by
    rw [cbase_add]; exact hk _ (by simp only [cfg_fs, cfgE] at *; omega)

/-- A frame slot read the same way before and after a step that keeps it. -/
theorem u64_keep {L : List (Nat × Word)} (h1 : SlotsAre mh (frame cfg m) L)
    (h2 : SlotsAre m' (frame cfg m) L) {o : Nat} {v : Word} (hm : (o, v) ∈ L) :
    MergeInPlace.u64 m' (frame cfg m) o = MergeInPlace.u64 mh (frame cfg m) o := by
  rw [MergeInPlace.u64_frame (SlotsAre.get h2 hm), MergeInPlace.u64_frame (SlotsAre.get h1 hm)]

/-- The budget's frame readers (slot 192, the level's `slS`) kept by a step that keeps the slots. -/
theorem bud_keep {ph : I3} {x : Vars}
    (h1 : SlotsAre mh (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ ph.slots m x))
    (h2 : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ ph.slots m x))
    {v : Word} (h192 : (192, v) ∈ ph.slots m x) :
    sN 192 m m' = sN 192 m mh ∧ ∀ e, bF e m m' = bF e m mh := by
  refine ⟨u64_keep h1 h2 (List.mem_append_right _ h192), fun e => ?_⟩
  unfold bF bI0 slS
  rw [u64_keep h1 h2 (o := 280) (v := w (lS m (x 1) (x 0))) (by simp [ipSlots])]

/-- Register `r1` of a byte loop moving with its byte, one byte on. -/
theorem bk_ptr1 {r0 r1 : Nat} {k0 : Option Nat} {p : Word} {j : Nat}
    (h : mh.reg (Fin.ofNat 32 r1) = p + w j) :
    (Sym.ptr 1 1).eval (envBK cfg r0 k0 r1 none m mh) = p + w (j + 1) := by
  rw [Sym.eval_ptr, show (envBK cfg r0 k0 r1 none m mh).base 1 = mh.reg (Fin.ofNat 32 r1) by
    simp [envBK, entryEnv, Env.base, bkAddr], h, show BitVec.ofInt 64 1 = w 1 from rfl, add_w_add]

/-- Register `r0` of a byte loop at its byte. -/
theorem bk_ptr0 {r0 r1 : Nat} {k0 k1 : Option Nat} :
    (Sym.ptr 0 0).eval (envBK cfg r0 k0 r1 k1 m mh) = bkAddr mh r0 k0 := by
  rw [Sym.eval_ptr]; simp [envBK, entryEnv, Env.base]

/-- Register `r1` of a byte loop at its byte. -/
theorem bk_ptr1' {r0 r1 : Nat} {k0 k1 : Option Nat} :
    (Sym.ptr 1 0).eval (envBK cfg r0 k0 r1 k1 m mh) = bkAddr mh r1 k1 := by
  rw [Sym.eval_ptr]; simp [envBK, entryEnv, Env.base]

/-- `sp`, `s0` across a byte-loop run. -/
theorem bk_sp {r0 r1 : Nat} {k0 k1 : Option Nat} {lS : SState} (hc : Common cfg m mh)
    (hm : Match (envBK cfg r0 k0 r1 k1 m mh) lS m') (h2 : lS.reg 2 = .ptr 2 0)
    (h8 : lS.reg 8 = .ptr 2 cfg.fs) : m'.reg 2 = mh.reg 2 ∧ m'.reg 8 = mh.reg 8 :=
  sp_s0_kept hc hm (by simp [envBK, entryEnv, Env.base]) h2 h8

end

section
variable {m mh : Machine} {x : Vars} {Gp G1 Chr Gr : Nat → Nat → Byte}

/-- The bounds of a roll or uneven-rotation step. -/
theorem xs_bounds (hlv : LvOk m (x 0) (x 1)) (hip : IpOk m (x 0) (x 1) (x 3) (x 2))
    (hI : RollInv cfg.E cfg.key Gp G1 (xP m x) Chr Gr (x 4) (x 5) (x 6) (x 9))
    (hB : BlkB (xP m x) (x 6) (x 7) (x 8)) (h78 : x 7 < x 8) (hix : x 9 < xn m x) :
    xe m x ≤ len m ∧ x 8 ≤ xe m x ∧ x 7 = x 6 ∧ xbs m x + (xn m x - x 9) * xK m x = x 6 ∧
      0 < xK m x ∧ xK m x ≤ (xn m x - x 9) * xK m x ∧ x 8 ≤ x 6 + xK m x := by
  obtain ⟨⟨hK, -, -, -, hlr, hbe, hpos⟩, -⟩ := hI
  have he := (pair_bounds hlv hip.2.2).2.2.1
  have hKn : xK m x ≤ (xn m x - x 9) * xK m x := Nat.le_mul_of_pos_left _ (by omega)
  rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨he, by rw [h2]; exact Nat.min_le_right _ _, h1, hpos, hK, hKn, by rw [h2]; exact Nat.min_le_left _ _⟩
  · exact absurd h1 (by omega)
end

theorem B10553.leaf_8007bf54_0 : LeafGoal B10553.plan B10553.plan.cuts[448]! (B10553.plan.leaves 0x8007bf54)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hI, hB, hix, h78, hlb, hCh, hK, h12, hGe⟩ := hP
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r15 : mh.reg (Fin.ofNat 32 15) = w (x 12) := regsAre_get hR (by simp [I3.regs])
  have r16 : mh.reg (Fin.ofNat 32 16) = ip m (x 8 - 1 - x 12) := regsAre_get hR (by simp [I3.regs])
  have r20 : mh.reg (Fin.ofNat 32 20) = ip m (x 7) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  refine ⟨by simp, by dsimp only; simp only [I3.bud, psi]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkr : ∀ r ∈ [9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 24, 25, 27, 30, 31],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g5 : m'.reg (Fin.ofNat 32 5) = ip m (x 7 + x 12) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 5]
    show (Sym.bin .add (.var 20) (.bin .mul (.var 15) (.var 27))).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 20 (by decide), v 15 (by decide),
      v 27 (by decide), r20, r15, r27, w_mul, ip, add_w_add]
    congr 2; omega
  have g6 : m'.reg (Fin.ofNat 32 6) = ip m (x 8 - 1 - x 12) + w 0 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 6]; show (Sym.var 16).eval (envF cfg m mh) = _
    rw [Sym.eval_var, v 16 (by decide), r16]; simp
  have g17 : m'.reg (Fin.ofNat 32 17) = w 0 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 17]; rfl
  have hR' := regs_run_keep hm' (by rfl) hR
  obtain ⟨b192, bF'⟩ := bud_keep (ph := .bf54) (v := w (pe m (x 1) (x 0) (x 2))) hsl hsl' (by simp [I3.slots])
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (setv x 13 0)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG.keep hst.2, cache_keepF hm' (by decide) (by rfl) hcom hpre hC,
        hI, hB, hix, h78, hlb, hCh, hK, h12, (by show 0 < 104; decide),
        by show G = xchB _ _ 0 _; rw [xchB_zero]; exact hGe⟩
    · simp only [I3.regs, RegsAre] at hR' ⊢
      obtain ⟨q9, q10, q11, q12, q13, q14, q15, q16, q18, q19, q20, q22, q24, q25, q27, q30, q31, -⟩ := hR'
      exact ⟨g5, g6, q9, q10, q11, q12, q13, q14, q15, q16, g17, q18, q19, q20, q22, q24, q25, q27, q30,
        q31, trivial⟩
  · simp only [I3.bud, rN]
    rw [b192, bF', hkr 11 (by simp), hkr 13 (by simp), hkr 14 (by simp), hkr 15 (by simp),
      hkr 19 (by simp), hkr 22 (by simp), g17]
    simp only [psi]
    omega

theorem B10553.leaf_8007bf64_0 : LeafGoal B10553.plan B10553.plan.cuts[449]! (B10553.plan.leaves 0x8007bf64)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hI, hB, hix, h78, hlb, hCh, hK, h12, h13, hGe⟩ := hP
  obtain ⟨hel, h8e, h76, hbs, hK0, hKn, h8K⟩ := xs_bounds hlv hip hI hB h78 hix
  have h13' : x 13 < 104 := h13
  have v : ∀ i < 32, (envBK cfg 5 (some 17) 6 none m mh).vars i = mh.reg (Fin.ofNat 32 i) :=
    ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _
  have r5 : mh.reg (Fin.ofNat 32 5) = ip m (x 7 + x 12) := regsAre_get hR (by simp [I3.regs])
  have r6 : mh.reg (Fin.ofNat 32 6) = ip m (x 8 - 1 - x 12) + w (x 13) := regsAre_get hR (by simp [I3.regs])
  have r17 : mh.reg (Fin.ofNat 32 17) = w (x 13) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 17 (by decide),
    v 27 (by decide), r17, r27, bne_iff_ne, ne_eq] at c1
  have hk1 : x 13 + 1 ≠ 104 := fun h => c1 (by rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add, h])
  refine ⟨by simp, by dsimp only; simp only [I3.bud, psi, rN]; rw [r17, w_toNat (by omega)]; omega,
    fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 5 (some 17) 6 none m mh) _ m' := hm'
  have hsp := bk_sp hcom hm rfl rfl
  have hab : x 7 + x 12 ≠ x 8 - 1 - x 12 := by omega
  obtain ⟨hc', hs', hout⟩ := stepBK (a := x 7 + x 12) (b := x 8 - 1 - x 12) (k := x 13)
    (G := revG (revG Gr (xbs m x) (x 7 - xbs m x) ((x 7 - xbs m x) / 2)) (x 7) (x 8 - x 7) (x 12)) hpre hcom
    (by omega) (by omega) hab h13 (hGe ▸ hG)
    (by show mh.reg (Fin.ofNat 32 5) + mh.reg (Fin.ofNat 32 17) = _; rw [r5, r17, ip_byte])
    (by show mh.reg (Fin.ofNat 32 6) = _; rw [r6, ip_byte])
    hm rfl (by first | exact Or.inl rfl | exact Or.inr rfl) hso hsp.1 hsp.2
  have hfk := frame_keep_items hpre hout
  have hsl' := slots_keep_frame hfk (by rfl) hsl
  have hkr : ∀ r ∈ [9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 24, 25, 27, 30, 31],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g5 : m'.reg (Fin.ofNat 32 5) = mh.reg (Fin.ofNat 32 5) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 5]; show (bkReg 0 (some 17)).eval _ = _
    exact bkReg_eval mh _ 0 5 (some 17) rfl
  have g6 : m'.reg (Fin.ofNat 32 6) = ip m (x 8 - 1 - x 12) + w (x 13 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 6]; show (Sym.ptr 1 1).eval _ = _
    rw [bk_ptr1 (by rw [r6])]
  have g17 : m'.reg (Fin.ofNat 32 17) = w (x 13 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 17]; show (Sym.bin .add (.var 17) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 17 (by decide), r17]
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]
  obtain ⟨b192, bF'⟩ := bud_keep (ph := .bf64) (v := w (pe m (x 1) (x 0) (x 2))) hsl hsl' (by simp [I3.slots])
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (setv x 13 (x 13 + 1))) (vars16_tail _) hpre he hc' hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', cache_keep_frame hfk hC,
        hI, hB, hix, h78, hlb, hCh, hK, h12, (by show x 13 + 1 < 104; omega), rfl⟩
    · have hR' := hR
      simp only [I3.regs, RegsAre] at hR' ⊢
      obtain ⟨q5, -, q9, q10, q11, q12, q13, q14, q15, q16, -, q18, q19, q20, q22, q24, q25, q27, q30,
        q31, -⟩ := hR'
      exact ⟨g5.trans q5, g6, (hkr 9 (by simp)).trans q9, (hkr 10 (by simp)).trans q10,
        (hkr 11 (by simp)).trans q11, (hkr 12 (by simp)).trans q12, (hkr 13 (by simp)).trans q13,
        (hkr 14 (by simp)).trans q14, (hkr 15 (by simp)).trans q15, (hkr 16 (by simp)).trans q16, g17,
        (hkr 18 (by simp)).trans q18, (hkr 19 (by simp)).trans q19, (hkr 20 (by simp)).trans q20,
        (hkr 22 (by simp)).trans q22, (hkr 24 (by simp)).trans q24, (hkr 25 (by simp)).trans q25,
        (hkr 27 (by simp)).trans q27, (hkr 30 (by simp)).trans q30, (hkr 31 (by simp)).trans q31, trivial⟩
  · simp only [I3.bud, rN]
    rw [b192, bF', hkr 11 (by simp), hkr 13 (by simp), hkr 14 (by simp), hkr 15 (by simp),
      hkr 19 (by simp), hkr 22 (by simp), g17, r17, w_toNat (by omega), w_toNat (by omega)]
    simp only [psi]
    omega

/-- The second reversal's element `x 12` exchanged (`bf64`, last byte): the items after it, the
frame kept. -/
theorem B10553.leaf_8007bf64_1 : LeafGoal B10553.plan B10553.plan.cuts[449]! (B10553.plan.leaves 0x8007bf64)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hI, hB, hix, h78, hlb, hCh, hK, h12, h13, hGe⟩ := hP
  obtain ⟨hel, h8e, h76, hbs, hK0, hKn, h8K⟩ := xs_bounds hlv hip hI hB h78 hix
  have h13' : x 13 < 104 := h13
  have hl26 := len_lt hpre
  have v : ∀ i < 32, (envBK cfg 5 (some 17) 6 none m mh).vars i = mh.reg (Fin.ofNat 32 i) :=
    ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _
  have r5 : mh.reg (Fin.ofNat 32 5) = ip m (x 7 + x 12) := regsAre_get hR (by simp [I3.regs])
  have r6 : mh.reg (Fin.ofNat 32 6) = ip m (x 8 - 1 - x 12) + w (x 13) := regsAre_get hR (by simp [I3.regs])
  have r13 : mh.reg (Fin.ofNat 32 13) = w (x 8 - xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r14 : mh.reg (Fin.ofNat 32 14) = w ((x 8 - x 7) / 2) := regsAre_get hR (by simp [I3.regs])
  have r15 : mh.reg (Fin.ofNat 32 15) = w (x 12) := regsAre_get hR (by simp [I3.regs])
  have r16 : mh.reg (Fin.ofNat 32 16) = ip m (x 8 - 1 - x 12) := regsAre_get hR (by simp [I3.regs])
  have r17 : mh.reg (Fin.ofNat 32 17) = w (x 13) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 17 (by decide),
    v 27 (by decide), r17, r27, beq_iff_eq] at c1
  have hk1 : x 13 + 1 = 104 := w_add_eq (y := 1) c1 (by omega) (by decide) (by omega)
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 15 (by decide),
    v 14 (by decide), r15, r14, bne_iff_ne, ne_eq] at c2
  have hd1 : x 12 + 1 ≠ (x 8 - x 7) / 2 := fun h => c2 (by rw [← h, show BitVec.ofNat 64 1 = w 1 from rfl, w_add])
  refine ⟨by simp, by dsimp only; simp only [I3.bud, psi, rN]; rw [r17, w_toNat (by omega)]; omega,
    fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 5 (some 17) 6 none m mh) _ m' := hm'
  have hsp := bk_sp hcom hm rfl rfl
  have hab : x 7 + x 12 ≠ x 8 - 1 - x 12 := by omega
  obtain ⟨hc', hs', hout⟩ := stepBK (a := x 7 + x 12) (b := x 8 - 1 - x 12) (k := x 13)
    (G := revG (revG Gr (xbs m x) (x 7 - xbs m x) ((x 7 - xbs m x) / 2)) (x 7) (x 8 - x 7) (x 12)) hpre hcom
    (by omega) (by omega) hab h13 (hGe ▸ hG)
    (by show mh.reg (Fin.ofNat 32 5) + mh.reg (Fin.ofNat 32 17) = _; rw [r5, r17, ip_byte])
    (by show mh.reg (Fin.ofNat 32 6) = _; rw [r6, ip_byte])
    hm rfl (by first | exact Or.inl rfl | exact Or.inr rfl) hso hsp.1 hsp.2
  rw [hk1] at hs'
  have hs'' : SliceIs cfg.E (len m) (ptr m) m'
      (revG (revG Gr (xbs m x) (x 7 - xbs m x) ((x 7 - xbs m x) / 2)) (x 7) (x 8 - x 7) (x 12 + 1)) := by
    rw [← revG_succ _ (by omega), show x 7 + (x 8 - x 7) - 1 - x 12 = x 8 - 1 - x 12 by omega]
    exact hs'.congr fun e _ o ho => xchB_full (E := 104) _ _ _ e o ho
  have hfk := frame_keep_items hpre hout
  have hsl' := slots_keep_frame hfk (by rfl) hsl
  have hkr : ∀ r ∈ [9, 10, 11, 12, 13, 14, 18, 19, 20, 22, 24, 25, 27, 30, 31],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g15 : m'.reg (Fin.ofNat 32 15) = w (x 12 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 15]; show (Sym.bin .add (.var 15) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 15 (by decide), r15]
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]
  have g16 : m'.reg (Fin.ofNat 32 16) = ip m (x 8 - 1 - (x 12 + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 16]
    show (Sym.bin .add (.var 16) (.lit 18446744073709551512)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 16 (by decide), r16, ip]
    rw [ip_pred _ (by omega), show x 8 - 1 - x 12 - 1 = x 8 - 1 - (x 12 + 1) by omega]
  obtain ⟨b192, bF'⟩ := bud_keep (ph := .bf64) (v := w (pe m (x 1) (x 0) (x 2))) hsl hsl' (by simp [I3.slots])
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (setv x 12 (x 12 + 1))) (vars16_tail _) hpre he hc' hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs'', cache_keep_frame hfk hC,
        hI, hB, hix, h78, hlb, hCh, hK, (by show x 12 + 1 < (x 8 - x 7) / 2; omega), rfl⟩
    · have hR' := hR
      simp only [I3.regs, RegsAre] at hR' ⊢
      obtain ⟨-, -, q9, q10, q11, q12, q13, q14, -, -, -, q18, q19, q20, q22, q24, q25, q27, q30,
        q31, -⟩ := hR'
      exact ⟨(hkr 9 (by simp)).trans q9, (hkr 10 (by simp)).trans q10,
        (hkr 11 (by simp)).trans q11, (hkr 12 (by simp)).trans q12, (hkr 13 (by simp)).trans q13,
        (hkr 14 (by simp)).trans q14, g15, g16,
        (hkr 18 (by simp)).trans q18, (hkr 19 (by simp)).trans q19, (hkr 20 (by simp)).trans q20,
        (hkr 22 (by simp)).trans q22, (hkr 24 (by simp)).trans q24, (hkr 25 (by simp)).trans q25,
        (hkr 27 (by simp)).trans q27, (hkr 30 (by simp)).trans q30, (hkr 31 (by simp)).trans q31, trivial⟩
  · simp only [I3.bud, rN]
    rw [b192, bF', hkr 11 (by simp), hkr 13 (by simp), hkr 14 (by simp), hkr 19 (by simp),
      hkr 22 (by simp), g15, r13, r14, r15, r17, w_toNat (by omega), w_toNat (by omega),
      w_toNat (by omega), w_toNat (by omega), w_toNat (by omega)]
    simp only [psi]
    omega

theorem B10553.leaf_8007bf64_2 : LeafGoal B10553.plan B10553.plan.cuts[449]! (B10553.plan.leaves 0x8007bf64)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hI, hB, hix, h78, hlb, hCh, hK, h12, h13, hGe⟩ := hP
  obtain ⟨hel, h8e, h76, hbs, hK0, hKn, h8K⟩ := xs_bounds hlv hip hI hB h78 hix
  have h13' : x 13 < 104 := h13
  have hl26 := len_lt hpre
  have v : ∀ i < 32, (envBK cfg 5 (some 17) 6 none m mh).vars i = mh.reg (Fin.ofNat 32 i) :=
    ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _
  have r5 : mh.reg (Fin.ofNat 32 5) = ip m (x 7 + x 12) := regsAre_get hR (by simp [I3.regs])
  have r6 : mh.reg (Fin.ofNat 32 6) = ip m (x 8 - 1 - x 12) + w (x 13) := regsAre_get hR (by simp [I3.regs])
  have r13 : mh.reg (Fin.ofNat 32 13) = w (x 8 - xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r14 : mh.reg (Fin.ofNat 32 14) = w ((x 8 - x 7) / 2) := regsAre_get hR (by simp [I3.regs])
  have r15 : mh.reg (Fin.ofNat 32 15) = w (x 12) := regsAre_get hR (by simp [I3.regs])
  have r17 : mh.reg (Fin.ofNat 32 17) = w (x 13) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 17 (by decide),
    v 27 (by decide), r17, r27, beq_iff_eq] at c1
  have hk1 : x 13 + 1 = 104 := w_add_eq (y := 1) c1 (by omega) (by decide) (by omega)
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 15 (by decide),
    v 14 (by decide), r15, r14, beq_iff_eq] at c2
  have hd1 : x 12 + 1 = (x 8 - x 7) / 2 := w_add_eq (y := 1) c2 (by omega) (by decide) (by omega)
  refine ⟨by simp, by dsimp only; simp only [I3.bud, psi, rN]; rw [r17, w_toNat (by omega)]; omega,
    fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 5 (some 17) 6 none m mh) _ m' := hm'
  have hsp := bk_sp hcom hm rfl rfl
  have hab : x 7 + x 12 ≠ x 8 - 1 - x 12 := by omega
  obtain ⟨hc', hs', hout⟩ := stepBK (a := x 7 + x 12) (b := x 8 - 1 - x 12) (k := x 13)
    (G := revG (revG Gr (xbs m x) (x 7 - xbs m x) ((x 7 - xbs m x) / 2)) (x 7) (x 8 - x 7) (x 12)) hpre hcom
    (by omega) (by omega) hab h13 (hGe ▸ hG)
    (by show mh.reg (Fin.ofNat 32 5) + mh.reg (Fin.ofNat 32 17) = _; rw [r5, r17, ip_byte])
    (by show mh.reg (Fin.ofNat 32 6) = _; rw [r6, ip_byte])
    hm rfl (by first | exact Or.inl rfl | exact Or.inr rfl) hso hsp.1 hsp.2
  rw [hk1] at hs'
  have hs'' : SliceIs cfg.E (len m) (ptr m) m'
      (revG (revG Gr (xbs m x) (x 7 - xbs m x) ((x 7 - xbs m x) / 2)) (x 7) (x 8 - x 7) ((x 8 - x 7) / 2)) := by
    rw [← hd1, ← revG_succ _ (by omega), show x 7 + (x 8 - x 7) - 1 - x 12 = x 8 - 1 - x 12 by omega]
    exact hs'.congr fun e _ o ho => xchB_full (E := 104) _ _ _ e o ho
  have hfk := frame_keep_items hpre hout
  have hsl' := slots_keep_frame hfk (by rfl) hsl
  have hkr : ∀ r ∈ [9, 10, 11, 12, 13, 18, 19, 22, 24, 25, 27, 30, 31],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  obtain ⟨b192, bF'⟩ := bud_keep (ph := .bf64) (v := w (pe m (x 1) (x 0) (x 2))) hsl hsl' (by simp [I3.slots])
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 x) (vars16_tail _) hpre he hc' hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs'', cache_keep_frame hfk hC,
        hI, hB, hix, h78, hlb, hCh, hK, rfl⟩
    · have hR' := hR
      simp only [I3.regs, RegsAre] at hR' ⊢
      obtain ⟨-, -, q9, q10, q11, q12, q13, -, -, -, -, q18, q19, -, q22, q24, q25, q27, q30,
        q31, -⟩ := hR'
      exact ⟨(hkr 9 (by simp)).trans q9, (hkr 10 (by simp)).trans q10,
        (hkr 11 (by simp)).trans q11, (hkr 12 (by simp)).trans q12, (hkr 13 (by simp)).trans q13,
        (hkr 18 (by simp)).trans q18, (hkr 19 (by simp)).trans q19,
        (hkr 22 (by simp)).trans q22, (hkr 24 (by simp)).trans q24, (hkr 25 (by simp)).trans q25,
        (hkr 27 (by simp)).trans q27, (hkr 30 (by simp)).trans q30, (hkr 31 (by simp)).trans q31, trivial⟩
  · simp only [I3.bud, rN]
    rw [b192, bF', hkr 11 (by simp), hkr 13 (by simp), hkr 19 (by simp),
      hkr 22 (by simp), r13, r14, r15, r17, w_toNat (by omega), w_toNat (by omega),
      w_toNat (by omega), w_toNat (by omega)]
    simp only [psi]
    omega

-- infeasible (arithmetic)
theorem B10553.leaf_8007bf90_0 : LeafGoal B10553.plan B10553.plan.cuts[450]! (B10553.plan.leaves 0x8007bf90)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hI, hB, hix, h78, hlb, hCh, hK, hGe⟩ := hP
  obtain ⟨hel, h8e, h76, hbs, hK0, hKn, h8K⟩ := xs_bounds hlv hip hI hB h78 hix
  have hl26 := len_lt hpre
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r13 : mh.reg (Fin.ofNat 32 13) = w (x 8 - xbs m x) := regsAre_get hR (by simp [I3.regs])
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 13 (by decide),
    r13, w_shr1 (show x 8 - xbs m x < 2 ^ 64 by omega), beq_iff_eq] at c1
  have := (w_eq_zero (by omega)).mp c1
  omega

theorem B10553.leaf_8007bf90_1 : LeafGoal B10553.plan B10553.plan.cuts[450]! (B10553.plan.leaves 0x8007bf90)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hI, hB, hix, h78, hlb, hCh, hK, hGe⟩ := hP
  obtain ⟨hel, h8e, h76, hbs, hK0, hKn, h8K⟩ := xs_bounds hlv hip hI hB h78 hix
  have hl26 := len_lt hpre
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r12 : mh.reg (Fin.ofNat 32 12) = w (104 * x 8) := regsAre_get hR (by simp [I3.regs])
  have r13 : mh.reg (Fin.ofNat 32 13) = w (x 8 - xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r25 : mh.reg (Fin.ofNat 32 25) = pm m := regsAre_get hR (by simp [I3.regs])
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 13 (by decide),
    r13, w_shr1 (show x 8 - xbs m x < 2 ^ 64 by omega), bne_iff_ne, ne_eq] at c1
  have hd0 : (x 8 - xbs m x) / 2 ≠ 0 := fun h => c1 ((w_eq_zero (by omega)).mpr h)
  refine ⟨by simp, by dsimp only; simp only [I3.bud, psi]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkr : ∀ r ∈ [9, 10, 11, 18, 19, 22, 24, 25, 27, 30, 31],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (x 8 - 1 - 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .add (.var 25) (.var 12)).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 25 (by decide), v 12 (by decide), r25, r12]
    rw [pm_add (by omega)]; rfl
  have g13 : m'.reg (Fin.ofNat 32 13) = w ((x 8 - xbs m x) / 2) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 13]
    show (Sym.bin .srl (.var 13) (.lit 1)).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 13 (by decide), r13]
    exact w_shr1 (by omega)
  have g14 : m'.reg (Fin.ofNat 32 14) = w 0 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 14]; rfl
  obtain ⟨b192, bF'⟩ := bud_keep (ph := .bf90) (v := w (pe m (x 1) (x 0) (x 2))) hsl hsl' (by simp [I3.slots])
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (setv x 12 0)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG.keep hst.2, cache_keepF hm' (by decide) (by rfl) hcom hpre hC,
        hI, hB, hix, h78, hlb, hCh, hK, (by show 0 < (x 8 - xbs m x) / 2; omega),
        by show G = revG _ _ _ 0; rw [revG_zero]; exact hGe⟩
    · have hR' := hR
      simp only [I3.regs, RegsAre] at hR' ⊢
      obtain ⟨q9, q10, q11, -, -, q18, q19, q22, q24, q25, q27, q30, q31, -⟩ := hR'
      exact ⟨(hkr 9 (by simp)).trans q9, (hkr 10 (by simp)).trans q10,
        (hkr 11 (by simp)).trans q11, g12, g13, g14,
        (hkr 18 (by simp)).trans q18, (hkr 19 (by simp)).trans q19,
        (hkr 22 (by simp)).trans q22, (hkr 24 (by simp)).trans q24, (hkr 25 (by simp)).trans q25,
        (hkr 27 (by simp)).trans q27, (hkr 30 (by simp)).trans q30, (hkr 31 (by simp)).trans q31, trivial⟩
  · simp only [I3.bud, rN]
    rw [b192, bF', hkr 11 (by simp), hkr 19 (by simp), hkr 22 (by simp), g13, g14, r13,
      w_toNat (by omega), w_toNat (by omega), w_toNat (by omega)]
    simp only [psi]
    omega

theorem B10553.leaf_8007bfa0_0 : LeafGoal B10553.plan B10553.plan.cuts[451]! (B10553.plan.leaves 0x8007bfa0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hI, hB, hix, h78, hlb, hCh, hK, h12, hGe⟩ := hP
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r10 : mh.reg (Fin.ofNat 32 10) = ip m (xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r12 : mh.reg (Fin.ofNat 32 12) = ip m (x 8 - 1 - x 12) := regsAre_get hR (by simp [I3.regs])
  have r14 : mh.reg (Fin.ofNat 32 14) = w (x 12) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  refine ⟨by simp, by dsimp only; simp only [I3.bud, psi]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkr : ∀ r ∈ [9, 10, 11, 12, 13, 14, 18, 19, 22, 24, 25, 27, 30, 31],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g15 : m'.reg (Fin.ofNat 32 15) = w 0 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 15]; rfl
  have g16 : m'.reg (Fin.ofNat 32 16) = ip m (xbs m x + x 12) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 16]
    show (Sym.bin .add (.var 10) (.bin .mul (.var 14) (.var 27))).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 10 (by decide), v 14 (by decide),
      v 27 (by decide), r10, r14, r27, w_mul, ip, add_w_add]
    congr 2; omega
  have g17 : m'.reg (Fin.ofNat 32 17) = ip m (x 8 - 1 - x 12) + w 0 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 17]; show (Sym.var 12).eval (envF cfg m mh) = _
    rw [Sym.eval_var, v 12 (by decide), r12]; simp
  have hR' := regs_run_keep hm' (by rfl) hR
  obtain ⟨b192, bF'⟩ := bud_keep (ph := .bfa0) (v := w (pe m (x 1) (x 0) (x 2))) hsl hsl' (by simp [I3.slots])
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (setv x 13 0)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG.keep hst.2, cache_keepF hm' (by decide) (by rfl) hcom hpre hC,
        hI, hB, hix, h78, hlb, hCh, hK, h12, (by show 0 < 104; decide),
        by show G = xchB _ _ 0 _; rw [xchB_zero]; exact hGe⟩
    · simp only [I3.regs, RegsAre] at hR' ⊢
      obtain ⟨q9, q10, q11, q12, q13, q14, q18, q19, q22, q24, q25, q27, q30, q31, -⟩ := hR'
      exact ⟨q9, q10, q11, q12, q13, q14, g15, g16, g17, q18, q19, q22, q24, q25, q27, q30, q31, trivial⟩
  · simp only [I3.bud, rN]
    rw [b192, bF', hkr 11 (by simp), hkr 13 (by simp), hkr 14 (by simp),
      hkr 19 (by simp), hkr 22 (by simp), g15]
    simp only [psi]
    omega

theorem B10553.leaf_8007bfb0_0 : LeafGoal B10553.plan B10553.plan.cuts[452]! (B10553.plan.leaves 0x8007bfb0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hI, hB, hix, h78, hlb, hCh, hK, h12, h13, hGe⟩ := hP
  obtain ⟨hel, h8e, h76, hbs, hK0, hKn, h8K⟩ := xs_bounds hlv hip hI hB h78 hix
  have h13' : x 13 < 104 := h13
  have v : ∀ i < 32, (envBK cfg 16 (some 15) 17 none m mh).vars i = mh.reg (Fin.ofNat 32 i) :=
    ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _
  have r15 : mh.reg (Fin.ofNat 32 15) = w (x 13) := regsAre_get hR (by simp [I3.regs])
  have r16 : mh.reg (Fin.ofNat 32 16) = ip m (xbs m x + x 12) := regsAre_get hR (by simp [I3.regs])
  have r17 : mh.reg (Fin.ofNat 32 17) = ip m (x 8 - 1 - x 12) + w (x 13) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 15 (by decide),
    v 27 (by decide), r15, r27, bne_iff_ne, ne_eq] at c1
  have hk1 : x 13 + 1 ≠ 104 := fun h => c1 (by rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add, h])
  refine ⟨by simp, by dsimp only; simp only [I3.bud, psi, rN]; rw [r15, w_toNat (by omega)]; omega,
    fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 16 (some 15) 17 none m mh) _ m' := hm'
  have hsp := bk_sp hcom hm rfl rfl
  have hab : xbs m x + x 12 ≠ x 8 - 1 - x 12 := by omega
  obtain ⟨hc', hs', hout⟩ := stepBK (a := xbs m x + x 12) (b := x 8 - 1 - x 12) (k := x 13)
    (G := revG (revG (revG Gr (xbs m x) (x 7 - xbs m x) ((x 7 - xbs m x) / 2)) (x 7) (x 8 - x 7)
      ((x 8 - x 7) / 2)) (xbs m x) (x 8 - xbs m x) (x 12)) hpre hcom
    (by omega) (by omega) hab h13 (hGe ▸ hG)
    (by show mh.reg (Fin.ofNat 32 16) + mh.reg (Fin.ofNat 32 15) = _; rw [r16, r15, ip_byte])
    (by show mh.reg (Fin.ofNat 32 17) = _; rw [r17, ip_byte])
    hm rfl (by first | exact Or.inl rfl | exact Or.inr rfl) hso hsp.1 hsp.2
  have hfk := frame_keep_items hpre hout
  have hsl' := slots_keep_frame hfk (by rfl) hsl
  have hkr : ∀ r ∈ [9, 10, 11, 12, 13, 14, 18, 19, 22, 24, 25, 27, 30, 31],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g16 : m'.reg (Fin.ofNat 32 16) = mh.reg (Fin.ofNat 32 16) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 16]; show (bkReg 0 (some 15)).eval _ = _
    exact bkReg_eval mh _ 0 16 (some 15) rfl
  have g17 : m'.reg (Fin.ofNat 32 17) = ip m (x 8 - 1 - x 12) + w (x 13 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 17]; show (Sym.ptr 1 1).eval _ = _
    rw [bk_ptr1 (by rw [r17])]
  have g15 : m'.reg (Fin.ofNat 32 15) = w (x 13 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 15]; show (Sym.bin .add (.var 15) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 15 (by decide), r15]
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]
  obtain ⟨b192, bF'⟩ := bud_keep (ph := .bfb0) (v := w (pe m (x 1) (x 0) (x 2))) hsl hsl' (by simp [I3.slots])
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (setv x 13 (x 13 + 1))) (vars16_tail _) hpre he hc' hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', cache_keep_frame hfk hC,
        hI, hB, hix, h78, hlb, hCh, hK, h12, (by show x 13 + 1 < 104; omega), rfl⟩
    · have hR' := hR
      simp only [I3.regs, RegsAre] at hR' ⊢
      obtain ⟨q9, q10, q11, q12, q13, q14, -, q16, -, q18, q19, q22, q24, q25, q27, q30, q31, -⟩ := hR'
      exact ⟨(hkr 9 (by simp)).trans q9, (hkr 10 (by simp)).trans q10,
        (hkr 11 (by simp)).trans q11, (hkr 12 (by simp)).trans q12, (hkr 13 (by simp)).trans q13,
        (hkr 14 (by simp)).trans q14, g15, g16.trans q16, g17,
        (hkr 18 (by simp)).trans q18, (hkr 19 (by simp)).trans q19,
        (hkr 22 (by simp)).trans q22, (hkr 24 (by simp)).trans q24, (hkr 25 (by simp)).trans q25,
        (hkr 27 (by simp)).trans q27, (hkr 30 (by simp)).trans q30, (hkr 31 (by simp)).trans q31, trivial⟩
  · simp only [I3.bud, rN]
    rw [b192, bF', hkr 11 (by simp), hkr 13 (by simp), hkr 14 (by simp),
      hkr 19 (by simp), hkr 22 (by simp), g15, r15, w_toNat (by omega), w_toNat (by omega)]
    simp only [psi]
    omega

theorem B10553.leaf_8007bfb0_1 : LeafGoal B10553.plan B10553.plan.cuts[452]! (B10553.plan.leaves 0x8007bfb0)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hI, hB, hix, h78, hlb, hCh, hK, h12, h13, hGe⟩ := hP
  obtain ⟨hel, h8e, h76, hbs, hK0, hKn, h8K⟩ := xs_bounds hlv hip hI hB h78 hix
  have h13' : x 13 < 104 := h13
  have hl26 := len_lt hpre
  have v : ∀ i < 32, (envBK cfg 16 (some 15) 17 none m mh).vars i = mh.reg (Fin.ofNat 32 i) :=
    ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _
  have r12 : mh.reg (Fin.ofNat 32 12) = ip m (x 8 - 1 - x 12) := regsAre_get hR (by simp [I3.regs])
  have r13 : mh.reg (Fin.ofNat 32 13) = w ((x 8 - xbs m x) / 2) := regsAre_get hR (by simp [I3.regs])
  have r14 : mh.reg (Fin.ofNat 32 14) = w (x 12) := regsAre_get hR (by simp [I3.regs])
  have r15 : mh.reg (Fin.ofNat 32 15) = w (x 13) := regsAre_get hR (by simp [I3.regs])
  have r16 : mh.reg (Fin.ofNat 32 16) = ip m (xbs m x + x 12) := regsAre_get hR (by simp [I3.regs])
  have r17 : mh.reg (Fin.ofNat 32 17) = ip m (x 8 - 1 - x 12) + w (x 13) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 15 (by decide),
    v 27 (by decide), r15, r27, beq_iff_eq] at c1
  have hk1 : x 13 + 1 = 104 := w_add_eq (y := 1) c1 (by omega) (by decide) (by omega)
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 14 (by decide),
    v 13 (by decide), r14, r13, bne_iff_ne, ne_eq] at c2
  have hd1 : x 12 + 1 ≠ (x 8 - xbs m x) / 2 := fun h =>
    c2 (by rw [← h, show BitVec.ofNat 64 1 = w 1 from rfl, w_add])
  refine ⟨by simp, by dsimp only; simp only [I3.bud, psi, rN]; rw [r15, w_toNat (by omega)]; omega,
    fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 16 (some 15) 17 none m mh) _ m' := hm'
  have hsp := bk_sp hcom hm rfl rfl
  have hab : xbs m x + x 12 ≠ x 8 - 1 - x 12 := by omega
  obtain ⟨hc', hs', hout⟩ := stepBK (a := xbs m x + x 12) (b := x 8 - 1 - x 12) (k := x 13)
    (G := revG (revG (revG Gr (xbs m x) (x 7 - xbs m x) ((x 7 - xbs m x) / 2)) (x 7) (x 8 - x 7)
      ((x 8 - x 7) / 2)) (xbs m x) (x 8 - xbs m x) (x 12)) hpre hcom
    (by omega) (by omega) hab h13 (hGe ▸ hG)
    (by show mh.reg (Fin.ofNat 32 16) + mh.reg (Fin.ofNat 32 15) = _; rw [r16, r15, ip_byte])
    (by show mh.reg (Fin.ofNat 32 17) = _; rw [r17, ip_byte])
    hm rfl (by first | exact Or.inl rfl | exact Or.inr rfl) hso hsp.1 hsp.2
  rw [hk1] at hs'
  have hs'' : SliceIs cfg.E (len m) (ptr m) m'
      (revG (revG (revG Gr (xbs m x) (x 7 - xbs m x) ((x 7 - xbs m x) / 2)) (x 7) (x 8 - x 7)
        ((x 8 - x 7) / 2)) (xbs m x) (x 8 - xbs m x) (x 12 + 1)) := by
    rw [← revG_succ _ (by omega), show xbs m x + (x 8 - xbs m x) - 1 - x 12 = x 8 - 1 - x 12 by omega]
    exact hs'.congr fun e _ o ho => xchB_full (E := 104) _ _ _ e o ho
  have hfk := frame_keep_items hpre hout
  have hsl' := slots_keep_frame hfk (by rfl) hsl
  have hkr : ∀ r ∈ [9, 10, 11, 13, 18, 19, 22, 24, 25, 27, 30, 31],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g14 : m'.reg (Fin.ofNat 32 14) = w (x 12 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 14]; show (Sym.bin .add (.var 14) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 14 (by decide), r14]
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (x 8 - 1 - (x 12 + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 12]
    show (Sym.bin .add (.var 12) (.lit 18446744073709551512)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 12 (by decide), r12, ip]
    rw [ip_pred _ (by omega), show x 8 - 1 - x 12 - 1 = x 8 - 1 - (x 12 + 1) by omega]
  obtain ⟨b192, bF'⟩ := bud_keep (ph := .bfb0) (v := w (pe m (x 1) (x 0) (x 2))) hsl hsl' (by simp [I3.slots])
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (setv x 12 (x 12 + 1))) (vars16_tail _) hpre he hc' hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs'', cache_keep_frame hfk hC,
        hI, hB, hix, h78, hlb, hCh, hK, (by show x 12 + 1 < (x 8 - xbs m x) / 2; omega), rfl⟩
    · have hR' := hR
      simp only [I3.regs, RegsAre] at hR' ⊢
      obtain ⟨q9, q10, q11, -, q13, -, -, -, -, q18, q19, q22, q24, q25, q27, q30, q31, -⟩ := hR'
      exact ⟨(hkr 9 (by simp)).trans q9, (hkr 10 (by simp)).trans q10,
        (hkr 11 (by simp)).trans q11, g12, (hkr 13 (by simp)).trans q13, g14,
        (hkr 18 (by simp)).trans q18, (hkr 19 (by simp)).trans q19,
        (hkr 22 (by simp)).trans q22, (hkr 24 (by simp)).trans q24, (hkr 25 (by simp)).trans q25,
        (hkr 27 (by simp)).trans q27, (hkr 30 (by simp)).trans q30, (hkr 31 (by simp)).trans q31, trivial⟩
  · simp only [I3.bud, rN]
    rw [b192, bF', hkr 11 (by simp), hkr 13 (by simp), hkr 19 (by simp),
      hkr 22 (by simp), g14, r13, r14, r15, w_toNat (by omega), w_toNat (by omega),
      w_toNat (by omega), w_toNat (by omega)]
    simp only [psi]
    omega

theorem B10553.leaf_8007c050_0 : LeafGoal B10553.plan B10553.plan.cuts[454]! (B10553.plan.leaves 0x8007c050)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hI, hB, hix, h78, hlb, hCh, hK, h12, hGe⟩ := hP
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r10 : mh.reg (Fin.ofNat 32 10) = ip m (xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r13 : mh.reg (Fin.ofNat 32 13) = w (x 12) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  have r28 : mh.reg (Fin.ofNat 32 28) = ip m (x 7) := regsAre_get hR (by simp [I3.regs])
  refine ⟨by simp, by dsimp only; simp only [I3.bud, psi]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkr : ∀ r ∈ [6, 7, 9, 10, 18, 19, 21, 22, 24, 25, 27, 28, 29, 30, 31],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g11 : m'.reg (Fin.ofNat 32 11) = w (x 12) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; show (Sym.var 13).eval (envF cfg m mh) = _
    rw [Sym.eval_var, v 13 (by decide), r13]
  have g12 : m'.reg (Fin.ofNat 32 12) = w 0 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 12]; rfl
  have g13 : m'.reg (Fin.ofNat 32 13) = ip m (xbs m x + x 12) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 13]
    show (Sym.bin .add (.var 10) (.bin .mul (.var 13) (.var 27))).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 10 (by decide), v 13 (by decide),
      v 27 (by decide), r10, r13, r27, w_mul, ip, add_w_add]
    congr 2; omega
  have g14 : m'.reg (Fin.ofNat 32 14) = ip m (x 7 + x 12) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 14]
    show (Sym.bin .add (.var 28) (.bin .mul (.var 13) (.var 27))).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 28 (by decide), v 13 (by decide),
      v 27 (by decide), r28, r13, r27, w_mul, ip, add_w_add]
    congr 2; omega
  have hR' := regs_run_keep hm' (l := [(6, w (xK m x - 1)), (7, w (xK m x)), (9, ptr m + w 0),
    (10, ip m (xbs m x)), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (21, w (xe m x)), (22, w (x 6)),
    (24, w (x 9)), (25, pm m), (27, w 104), (28, ip m (x 7)), (29, w (x 8)), (30, w (xla m x + xll m x)),
    (31, w (x 7))]) (by rfl) (by
      have := hR
      simp only [I3.regs, RegsAre] at this ⊢
      obtain ⟨q6, q7, q9, q10, -, q18, q19, q21, q22, q24, q25, q27, q28, q29, q30, q31, -⟩ := this
      exact ⟨q6, q7, q9, q10, q18, q19, q21, q22, q24, q25, q27, q28, q29, q30, q31, trivial⟩)
  obtain ⟨b192, bF'⟩ := bud_keep (ph := .c050) (v := w (pe m (x 1) (x 0) (x 2))) hsl hsl' (by simp [I3.slots])
  have b344 := u64_keep hsl hsl' (o := 344) (v := w (xbs m x)) (by simp [I3.slots])
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (setv x 13 0)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG.keep hst.2, cache_keepF hm' (by decide) (by rfl) hcom hpre hC,
        hI, hB, hix, h78, hlb, hCh, hK, h12, (by show 0 < 104; decide),
        by show G = xchB _ _ 0 _; rw [xchB_zero]; exact hGe⟩
    · simp only [RegsAre] at hR'
      simp only [I3.regs, RegsAre]
      obtain ⟨q6, q7, q9, q10, q18, q19, q21, q22, q24, q25, q27, q28, q29, q30, q31, -⟩ := hR'
      exact ⟨q6, q7, q9, q10, g11, g12, g13, g14, q18, q19, q21, q22, q24, q25, q27, q28, q29, q30, q31,
        trivial⟩
  · simp only [I3.bud, rN, sN] at b192 b344 ⊢
    rw [b192, b344, bF', hkr 7 (by simp), hkr 19 (by simp), g11, g12, r13]
    simp only [psi]
    omega

theorem B10553.leaf_8007c064_0 : LeafGoal B10553.plan B10553.plan.cuts[455]! (B10553.plan.leaves 0x8007c064)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hI, hB, hix, h78, hlb, hCh, hK, h12, h13, hGe⟩ := hP
  obtain ⟨hel, h8e, h76, hbs, hK0, hKn, h8K⟩ := xs_bounds hlv hip hI hB h78 hix
  have h13' : x 13 < 104 := h13
  have v : ∀ i < 32, (envBK cfg 13 (some 12) 14 (some 12) m mh).vars i = mh.reg (Fin.ofNat 32 i) :=
    ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _
  have r12 : mh.reg (Fin.ofNat 32 12) = w (x 13) := regsAre_get hR (by simp [I3.regs])
  have r13 : mh.reg (Fin.ofNat 32 13) = ip m (xbs m x + x 12) := regsAre_get hR (by simp [I3.regs])
  have r14 : mh.reg (Fin.ofNat 32 14) = ip m (x 7 + x 12) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 12 (by decide),
    v 27 (by decide), r12, r27, bne_iff_ne, ne_eq] at c1
  have hk1 : x 13 + 1 ≠ 104 := fun h => c1 (by rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add, h])
  refine ⟨by simp, by dsimp only; simp only [I3.bud, psi, rN]; rw [r12, w_toNat (by omega)]; omega,
    fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 13 (some 12) 14 (some 12) m mh) _ m' := hm'
  have hsp := bk_sp hcom hm rfl rfl
  have hab : xbs m x + x 12 ≠ x 7 + x 12 := by omega
  obtain ⟨hc', hs', hout⟩ := stepBK (a := xbs m x + x 12) (b := x 7 + x 12) (k := x 13)
    (G := bswapG Gr (xbs m x) (x 7) (x 12)) hpre hcom (by omega) (by omega) hab h13 (hGe ▸ hG)
    (by show mh.reg (Fin.ofNat 32 13) + mh.reg (Fin.ofNat 32 12) = _; rw [r13, r12, ip_byte])
    (by show mh.reg (Fin.ofNat 32 14) + mh.reg (Fin.ofNat 32 12) = _; rw [r14, r12, ip_byte])
    hm rfl (by first | exact Or.inl rfl | exact Or.inr rfl) hso hsp.1 hsp.2
  have hfk := frame_keep_items hpre hout
  have hsl' := slots_keep_frame hfk (by rfl) hsl
  have hkr : ∀ r ∈ [6, 7, 9, 10, 11, 18, 19, 21, 22, 24, 25, 27, 28, 29, 30, 31],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g13 : m'.reg (Fin.ofNat 32 13) = mh.reg (Fin.ofNat 32 13) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 13]; show (bkReg 0 (some 12)).eval _ = _
    exact bkReg_eval mh _ 0 13 (some 12) rfl
  have g14 : m'.reg (Fin.ofNat 32 14) = mh.reg (Fin.ofNat 32 14) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 14]; show (bkReg 1 (some 12)).eval _ = _
    exact bkReg_eval mh _ 1 14 (some 12) rfl
  have g12 : m'.reg (Fin.ofNat 32 12) = w (x 13 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 12]; show (Sym.bin .add (.var 12) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 12 (by decide), r12]
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]
  obtain ⟨b192, bF'⟩ := bud_keep (ph := .c064) (v := w (pe m (x 1) (x 0) (x 2))) hsl hsl' (by simp [I3.slots])
  have b344 := u64_keep hsl hsl' (o := 344) (v := w (xbs m x)) (by simp [I3.slots])
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (setv x 13 (x 13 + 1))) (vars16_tail _) hpre he hc' hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', cache_keep_frame hfk hC,
        hI, hB, hix, h78, hlb, hCh, hK, h12, (by show x 13 + 1 < 104; omega), rfl⟩
    · have hR' := hR
      simp only [I3.regs, RegsAre] at hR' ⊢
      obtain ⟨q6, q7, q9, q10, q11, -, q13, q14, q18, q19, q21, q22, q24, q25, q27, q28, q29, q30, q31,
        -⟩ := hR'
      exact ⟨(hkr 6 (by simp)).trans q6, (hkr 7 (by simp)).trans q7, (hkr 9 (by simp)).trans q9,
        (hkr 10 (by simp)).trans q10, (hkr 11 (by simp)).trans q11, g12, g13.trans q13, g14.trans q14,
        (hkr 18 (by simp)).trans q18, (hkr 19 (by simp)).trans q19, (hkr 21 (by simp)).trans q21,
        (hkr 22 (by simp)).trans q22, (hkr 24 (by simp)).trans q24, (hkr 25 (by simp)).trans q25,
        (hkr 27 (by simp)).trans q27, (hkr 28 (by simp)).trans q28, (hkr 29 (by simp)).trans q29,
        (hkr 30 (by simp)).trans q30, (hkr 31 (by simp)).trans q31, trivial⟩
  · simp only [I3.bud, rN, sN] at b192 b344 ⊢
    rw [b192, b344, bF', hkr 7 (by simp), hkr 11 (by simp), hkr 19 (by simp), g12, r12,
      w_toNat (by omega), w_toNat (by omega)]
    simp only [psi]
    omega

theorem B10553.leaf_8007c064_1 : LeafGoal B10553.plan B10553.plan.cuts[455]! (B10553.plan.leaves 0x8007c064)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hI, hB, hix, h78, hlb, hCh, hK, h12, h13, hGe⟩ := hP
  obtain ⟨hel, h8e, h76, hbs, hK0, hKn, h8K⟩ := xs_bounds hlv hip hI hB h78 hix
  have h13' : x 13 < 104 := h13
  have hl26 := len_lt hpre
  have v : ∀ i < 32, (envBK cfg 13 (some 12) 14 (some 12) m mh).vars i = mh.reg (Fin.ofNat 32 i) :=
    ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _
  have r6 : mh.reg (Fin.ofNat 32 6) = w (xK m x - 1) := regsAre_get hR (by simp [I3.regs])
  have r7 : mh.reg (Fin.ofNat 32 7) = w (xK m x) := regsAre_get hR (by simp [I3.regs])
  have r11 : mh.reg (Fin.ofNat 32 11) = w (x 12) := regsAre_get hR (by simp [I3.regs])
  have r12 : mh.reg (Fin.ofNat 32 12) = w (x 13) := regsAre_get hR (by simp [I3.regs])
  have r13 : mh.reg (Fin.ofNat 32 13) = ip m (xbs m x + x 12) := regsAre_get hR (by simp [I3.regs])
  have r14 : mh.reg (Fin.ofNat 32 14) = ip m (x 7 + x 12) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 12 (by decide),
    v 27 (by decide), r12, r27, beq_iff_eq] at c1
  have hk1 : x 13 + 1 = 104 := w_add_eq (y := 1) c1 (by omega) (by decide) (by omega)
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval, Sym.eval_var, v 11 (by decide), v 6 (by decide), r11, r6,
    bne_iff_ne, ne_eq] at c2
  have hd1 : x 12 ≠ xK m x - 1 := fun h => c2 (by rw [h])
  refine ⟨by simp, by dsimp only; simp only [I3.bud, psi, rN]; rw [r12, w_toNat (by omega)]; omega,
    fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 13 (some 12) 14 (some 12) m mh) _ m' := hm'
  have hsp := bk_sp hcom hm rfl rfl
  have hab : xbs m x + x 12 ≠ x 7 + x 12 := by omega
  obtain ⟨hc', hs', hout⟩ := stepBK (a := xbs m x + x 12) (b := x 7 + x 12) (k := x 13)
    (G := bswapG Gr (xbs m x) (x 7) (x 12)) hpre hcom (by omega) (by omega) hab h13 (hGe ▸ hG)
    (by show mh.reg (Fin.ofNat 32 13) + mh.reg (Fin.ofNat 32 12) = _; rw [r13, r12, ip_byte])
    (by show mh.reg (Fin.ofNat 32 14) + mh.reg (Fin.ofNat 32 12) = _; rw [r14, r12, ip_byte])
    hm rfl (by first | exact Or.inl rfl | exact Or.inr rfl) hso hsp.1 hsp.2
  rw [hk1] at hs'
  have hs'' : SliceIs cfg.E (len m) (ptr m) m' (bswapG Gr (xbs m x) (x 7) (x 12 + 1)) := by
    rw [← bswapG_succ (n := xK m x) _ h12 (Or.inl (by omega))]
    exact hs'.congr fun e _ o ho => xchB_full (E := 104) _ _ _ e o ho
  have hfk := frame_keep_items hpre hout
  have hsl' := slots_keep_frame hfk (by rfl) hsl
  have hkr : ∀ r ∈ [6, 7, 9, 10, 11, 18, 19, 21, 22, 24, 25, 27, 28, 29, 30, 31],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g13 : m'.reg (Fin.ofNat 32 13) = w (x 12 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 13]; show (Sym.bin .add (.var 11) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 11 (by decide), r11]
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]
  obtain ⟨b192, bF'⟩ := bud_keep (ph := .c064) (v := w (pe m (x 1) (x 0) (x 2))) hsl hsl' (by simp [I3.slots])
  have b344 := u64_keep hsl hsl' (o := 344) (v := w (xbs m x)) (by simp [I3.slots])
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (setv x 12 (x 12 + 1))) (vars16_tail _) hpre he hc' hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs'', cache_keep_frame hfk hC,
        hI, hB, hix, h78, hlb, hCh, hK, (by show x 12 + 1 < xK m x; omega), rfl⟩
    · have hR' := hR
      simp only [I3.regs, RegsAre] at hR' ⊢
      obtain ⟨q6, q7, q9, q10, -, -, -, -, q18, q19, q21, q22, q24, q25, q27, q28, q29, q30, q31,
        -⟩ := hR'
      exact ⟨(hkr 6 (by simp)).trans q6, (hkr 7 (by simp)).trans q7, (hkr 9 (by simp)).trans q9,
        (hkr 10 (by simp)).trans q10, g13,
        (hkr 18 (by simp)).trans q18, (hkr 19 (by simp)).trans q19, (hkr 21 (by simp)).trans q21,
        (hkr 22 (by simp)).trans q22, (hkr 24 (by simp)).trans q24, (hkr 25 (by simp)).trans q25,
        (hkr 27 (by simp)).trans q27, (hkr 28 (by simp)).trans q28, (hkr 29 (by simp)).trans q29,
        (hkr 30 (by simp)).trans q30, (hkr 31 (by simp)).trans q31, trivial⟩
  · simp only [I3.bud, rN, sN] at b192 b344 ⊢
    rw [b192, b344, bF', hkr 7 (by simp), hkr 19 (by simp), g13, r7, r11, r12,
      w_toNat (by omega), w_toNat (by omega), w_toNat (by omega), w_toNat (by omega)]
    simp only [psi]
    omega

end ZesuExec.Fn.SortBlock.C10553
