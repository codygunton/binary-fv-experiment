import ZesuExec.Fn.SortBlock.C10553.IpLeafLib
import ZesuExec.Fn.SortBlock.C10553.Ip4LeavesE

/-!
# `sort.block.block__anon_10553`: the uneven rotation and roll end, leaves (S28, P3; plan 448–455)
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy Inv MergeOf Sorted)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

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

theorem B10553.leaf_5084_0 : LeafGoal B10553.plan B10553.plan.cuts[448]! (B10553.plan.leaves addr% B10553 + 0x5084)[0]! := by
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

theorem B10553.leaf_5094_0 : LeafGoal B10553.plan B10553.plan.cuts[449]! (B10553.plan.leaves addr% B10553 + 0x5094)[0]! := by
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
theorem B10553.leaf_5094_1 : LeafGoal B10553.plan B10553.plan.cuts[449]! (B10553.plan.leaves addr% B10553 + 0x5094)[1]! := by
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

theorem B10553.leaf_5094_2 : LeafGoal B10553.plan B10553.plan.cuts[449]! (B10553.plan.leaves addr% B10553 + 0x5094)[2]! := by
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
theorem B10553.leaf_50c0_0 : LeafGoal B10553.plan B10553.plan.cuts[450]! (B10553.plan.leaves addr% B10553 + 0x50c0)[0]! := by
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

theorem B10553.leaf_50c0_1 : LeafGoal B10553.plan B10553.plan.cuts[450]! (B10553.plan.leaves addr% B10553 + 0x50c0)[1]! := by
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

theorem B10553.leaf_50d0_0 : LeafGoal B10553.plan B10553.plan.cuts[451]! (B10553.plan.leaves addr% B10553 + 0x50d0)[0]! := by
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

theorem B10553.leaf_50e0_0 : LeafGoal B10553.plan B10553.plan.cuts[452]! (B10553.plan.leaves addr% B10553 + 0x50e0)[0]! := by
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

theorem B10553.leaf_50e0_1 : LeafGoal B10553.plan B10553.plan.cuts[452]! (B10553.plan.leaves addr% B10553 + 0x50e0)[1]! := by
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

theorem B10553.leaf_5180_0 : LeafGoal B10553.plan B10553.plan.cuts[454]! (B10553.plan.leaves addr% B10553 + 0x5180)[0]! := by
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

theorem B10553.leaf_5194_0 : LeafGoal B10553.plan B10553.plan.cuts[455]! (B10553.plan.leaves addr% B10553 + 0x5194)[0]! := by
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

theorem B10553.leaf_5194_1 : LeafGoal B10553.plan B10553.plan.cuts[455]! (B10553.plan.leaves addr% B10553 + 0x5194)[1]! := by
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

private theorem psi_le (e la bs : Nat) (u : Bool) (l : Nat) : psi e la bs u l ≤ psi e la bs true l := by
  cases u <;> simp [psi]

private theorem d2_bs_roll (P : RPar) (lr bAe ix K : Nat) (h : P.mA + lr ≤ bAe) :
    P.bs (lr + K) (bAe + K) ix = P.bs lr bAe ix + K ∧ P.la (lr + K) (bAe + K) ix = P.la lr bAe ix := by
  simp only [RPar.bs, RPar.la]; omega

theorem B10553.leaf_5194_2 : LeafGoal B10553.plan B10553.plan.cuts[455]! (B10553.plan.leaves addr% B10553 + 0x5194)[2]! := by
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
  have r22 : mh.reg (Fin.ofNat 32 22) = w (x 6) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  have r29 : mh.reg (Fin.ofNat 32 29) = w (x 8) := regsAre_get hR (by simp [I3.regs])
  have r31 : mh.reg (Fin.ofNat 32 31) = w (x 7) := regsAre_get hR (by simp [I3.regs])
  have f8 : FrameU64 mh (frame cfg m) 8 (w (xe m x - xK m x)) := SlotsAre.get hsl (by simp [I3.slots])
  have f344 : FrameU64 mh (frame cfg m) 344 (w (xbs m x)) := SlotsAre.get hsl (by simp [I3.slots])
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 12 (by decide),
    v 27 (by decide), r12, r27, beq_iff_eq] at c1
  have hk1 : x 13 + 1 = 104 := w_add_eq (y := 1) c1 (by omega) (by decide) (by omega)
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval, Sym.eval_var, v 11 (by decide), v 6 (by decide), r11, r6,
    beq_iff_eq] at c2
  have i8 : (Sym.init 2 8 8).eval (envBK cfg 13 (some 12) 14 (some 12) m mh) = w (xe m x - xK m x) :=
    init_frame (fun _ => rfl) f8
  have i344 : (Sym.init 2 344 8).eval (envBK cfg 13 (some 12) 14 (some 12) m mh) = w (xbs m x) :=
    init_frame (fun _ => rfl) f344
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [I3.env, SBool.eval, Sym.eval_var, v 29 (by decide), r29, i8] at c3
  have he3 : xe m x - xK m x < x 8 := by
    simp only [BitVec.ult, w_toNat (show xe m x - xK m x < 2 ^ 64 by omega),
      w_toNat (show x 8 < 2 ^ 64 by omega), decide_eq_true_eq] at c3
    exact c3
  have hd1 : x 12 = xK m x - 1 := by
    have := congrArg BitVec.toNat c2
    rwa [w_toNat (by omega), w_toNat (by omega)] at this
  have hKf : x 8 = x 7 + xK m x := by omega
  have hlr : (xP m x).mA + x 4 ≤ x 6 := hI.1.2.2.2.2.1
  have hbs2 := d2_bs_roll (xP m x) (x 4) (x 6) (x 9) (xK m x) hlr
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
  have hs'' : SliceIs cfg.E (len m) (ptr m) m' (bswapG Gr (xbs m x) (x 6) (xK m x)) := by
    rw [← h76, show xK m x = x 12 + 1 by omega, ← bswapG_succ (n := xK m x) _ h12 (Or.inl (by omega))]
    exact hs'.congr fun e _ o ho => xchB_full (E := 104) _ _ _ e o ho
  have hU := roll_step hctx.2.2 hI hix (by show x 6 + xK m x ≤ xe m x; omega) hlb
  subst hCh
  have hfk := frame_keep_items hpre hout
  have hsl' := slots_keep_frame hfk (by rfl) hsl
  have hkr : ∀ r ∈ [9, 18, 19, 21, 24, 25, 27, 30],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g22 : m'.reg (Fin.ofNat 32 22) = w (x 6 + xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 22]; show (Sym.bin .add (.var 22) (.var 7)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), v 7 (by decide), r22, r7, w_add]
  have g26 : m'.reg (Fin.ofNat 32 26) = w (xbs m x + xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 26]; show (Sym.bin .add (.init 2 344 8) (.var 7)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, i344, v 7 (by decide), r7, w_add]
  have g29 : m'.reg (Fin.ofNat 32 29) = w (xbs m x + xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 29]; show (Sym.bin .add (.init 2 344 8) (.var 7)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, i344, v 7 (by decide), r7, w_add]
  have g31 : m'.reg (Fin.ofNat 32 31) = w (x 7 + xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 31]; show (Sym.bin .add (.var 31) (.var 7)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 31 (by decide), v 7 (by decide), r31, r7, w_add]
  obtain ⟨b192, bF'⟩ := bud_keep (ph := .c064) (v := w (pe m (x 1) (x 0) (x 2))) hsl hsl' (by simp [I3.slots])
  have b344 := u64_keep hsl hsl' (o := 344) (v := w (xbs m x)) (by simp [I3.slots])
  have s344 : sN 344 m mh = xbs m x := by
    unfold sN; rw [MergeInPlace.u64_frame f344, w_toNat (by omega)]
  have hx4 : 0 < x 4 + xK m x := by omega
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (setv (setv (setv (setv (setv x 4 (x 4 + xK m x)) 5 (xK m x)) 6 (x 6 + xK m x))
      7 (x 7 + xK m x)) 8 (xe m x))) (vars16_tail _) hpre he hc' hlv hip ?_ ?_ ?_
    · have e344 : xlb0 m (vars16 (setv (setv (setv (setv (setv x 4 (x 4 + xK m x)) 5 (xK m x))
          6 (x 6 + xK m x)) 7 (x 7 + xK m x)) 8 (xe m x))) = xbs m x := by
        show (if x 9 = 0 ∧ x 4 + xK m x = 0 then 0 else
          (xP m x).bs (x 4 + xK m x) (x 6 + xK m x) (x 9) - xK m x) = _
        rw [if_neg (by omega), hbs2.1]; exact Nat.add_sub_cancel _ _
      simp only [I3.slots]
      rw [e344]; exact hsl'
    · exact ⟨G1, Gp, Ch, _, hctx, hs'', cache_keep_frame hfk hC, hU,
        Or.inl ⟨by show x 7 + xK m x = x 6 + xK m x; omega,
          by show xe m x = min (x 6 + xK m x + xK m x) (xe m x); omega⟩, hix⟩
    · have hR' := hR
      simp only [I3.regs, RegsAre] at hR' ⊢
      obtain ⟨-, -, q9, -, -, -, -, -, q18, q19, q21, -, q24, q25, q27, -, -, q30, -, -⟩ := hR'
      refine ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, ?_, (hkr 21 (by simp)).trans q21,
        g22, (hkr 24 (by simp)).trans q24, (hkr 25 (by simp)).trans q25, ?_, (hkr 27 (by simp)).trans q27,
        ?_, ?_, g31, trivial⟩
      · rw [hkr 19 (by simp), q19]; congr 1; show _ = (xP m x).la (x 4 + xK m x) (x 6 + xK m x) (x 9)
        exact hbs2.2.symm
      · rw [g26]; congr 1
        show _ = if x 9 = 0 ∧ x 4 + xK m x = 0 then 0 else (xP m x).bs (x 4 + xK m x) (x 6 + xK m x) (x 9)
        rw [if_neg (by omega), hbs2.1]
      · rw [g29]; congr 1; show _ = (xP m x).bs (x 4 + xK m x) (x 6 + xK m x) (x 9)
        rw [hbs2.1]
      · rw [hkr 30 (by simp), q30]; congr 1
        show _ = (xP m x).la (x 4 + xK m x) (x 6 + xK m x) (x 9) + (xP m x).ll (x 9)
        rw [hbs2.2]
  · simp only [I3.bud, rN, sN] at b192 b344 s344 ⊢
    rw [b192, b344, bF', hkr 19 (by simp), g26, g29, r7, r11, r12, s344,
      w_toNat (by omega), w_toNat (by omega), w_toNat (by omega), w_toNat (by omega)]
    rw [Nat.add_sub_cancel_left]
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (psi_le _ _ _ _ _) _) _) ?_
    omega

theorem B10553.leaf_5194_3 : LeafGoal B10553.plan B10553.plan.cuts[455]! (B10553.plan.leaves addr% B10553 + 0x5194)[3]! := by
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
  have r22 : mh.reg (Fin.ofNat 32 22) = w (x 6) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  have r29 : mh.reg (Fin.ofNat 32 29) = w (x 8) := regsAre_get hR (by simp [I3.regs])
  have r31 : mh.reg (Fin.ofNat 32 31) = w (x 7) := regsAre_get hR (by simp [I3.regs])
  have f8 : FrameU64 mh (frame cfg m) 8 (w (xe m x - xK m x)) := SlotsAre.get hsl (by simp [I3.slots])
  have f344 : FrameU64 mh (frame cfg m) 344 (w (xbs m x)) := SlotsAre.get hsl (by simp [I3.slots])
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 12 (by decide),
    v 27 (by decide), r12, r27, beq_iff_eq] at c1
  have hk1 : x 13 + 1 = 104 := w_add_eq (y := 1) c1 (by omega) (by decide) (by omega)
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval, Sym.eval_var, v 11 (by decide), v 6 (by decide), r11, r6,
    beq_iff_eq] at c2
  have i8 : (Sym.init 2 8 8).eval (envBK cfg 13 (some 12) 14 (some 12) m mh) = w (xe m x - xK m x) :=
    init_frame (fun _ => rfl) f8
  have i344 : (Sym.init 2 344 8).eval (envBK cfg 13 (some 12) 14 (some 12) m mh) = w (xbs m x) :=
    init_frame (fun _ => rfl) f344
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [I3.env, SBool.eval, Sym.eval_var, v 29 (by decide), r29, i8] at c3
  have he3 : x 8 ≤ xe m x - xK m x := by
    simp only [BitVec.ult, w_toNat (show xe m x - xK m x < 2 ^ 64 by omega),
      w_toNat (show x 8 < 2 ^ 64 by omega), Bool.not_eq_true', decide_eq_false_iff_not,
      Nat.not_lt] at c3
    exact c3
  have hd1 : x 12 = xK m x - 1 := by
    have := congrArg BitVec.toNat c2
    rwa [w_toNat (by omega), w_toNat (by omega)] at this
  have hKf : x 8 = x 7 + xK m x := by omega
  have hlr : (xP m x).mA + x 4 ≤ x 6 := hI.1.2.2.2.2.1
  have hbs2 := d2_bs_roll (xP m x) (x 4) (x 6) (x 9) (xK m x) hlr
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
  have hs'' : SliceIs cfg.E (len m) (ptr m) m' (bswapG Gr (xbs m x) (x 6) (xK m x)) := by
    rw [← h76, show xK m x = x 12 + 1 by omega, ← bswapG_succ (n := xK m x) _ h12 (Or.inl (by omega))]
    exact hs'.congr fun e _ o ho => xchB_full (E := 104) _ _ _ e o ho
  have hU := roll_step hctx.2.2 hI hix (by show x 6 + xK m x ≤ xe m x; omega) hlb
  subst hCh
  have hfk := frame_keep_items hpre hout
  have hsl' := slots_keep_frame hfk (by rfl) hsl
  have hkr : ∀ r ∈ [9, 18, 19, 24, 25, 27, 30],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g21 : m'.reg (Fin.ofNat 32 21) = w (x 8 + xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 21]; show (Sym.bin .add (.var 29) (.var 7)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 29 (by decide), v 7 (by decide), r29, r7, w_add]
  have g22 : m'.reg (Fin.ofNat 32 22) = w (x 6 + xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 22]; show (Sym.bin .add (.var 22) (.var 7)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), v 7 (by decide), r22, r7, w_add]
  have g26 : m'.reg (Fin.ofNat 32 26) = w (xbs m x + xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 26]; show (Sym.bin .add (.init 2 344 8) (.var 7)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, i344, v 7 (by decide), r7, w_add]
  have g29 : m'.reg (Fin.ofNat 32 29) = w (xbs m x + xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 29]; show (Sym.bin .add (.init 2 344 8) (.var 7)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, i344, v 7 (by decide), r7, w_add]
  have g31 : m'.reg (Fin.ofNat 32 31) = w (x 7 + xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 31]; show (Sym.bin .add (.var 31) (.var 7)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 31 (by decide), v 7 (by decide), r31, r7, w_add]
  obtain ⟨b192, bF'⟩ := bud_keep (ph := .c064) (v := w (pe m (x 1) (x 0) (x 2))) hsl hsl' (by simp [I3.slots])
  have b344 := u64_keep hsl hsl' (o := 344) (v := w (xbs m x)) (by simp [I3.slots])
  have s344 : sN 344 m mh = xbs m x := by
    unfold sN; rw [MergeInPlace.u64_frame f344, w_toNat (by omega)]
  have hx4 : 0 < x 4 + xK m x := by omega
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (setv (setv (setv (setv (setv x 4 (x 4 + xK m x)) 5 (xK m x)) 6 (x 6 + xK m x))
      7 (x 7 + xK m x)) 8 (x 8 + xK m x))) (vars16_tail _) hpre he hc' hlv hip ?_ ?_ ?_
    · have e344 : xlb0 m (vars16 (setv (setv (setv (setv (setv x 4 (x 4 + xK m x)) 5 (xK m x))
          6 (x 6 + xK m x)) 7 (x 7 + xK m x)) 8 (x 8 + xK m x))) = xbs m x := by
        show (if x 9 = 0 ∧ x 4 + xK m x = 0 then 0 else
          (xP m x).bs (x 4 + xK m x) (x 6 + xK m x) (x 9) - xK m x) = _
        rw [if_neg (by omega), hbs2.1]; exact Nat.add_sub_cancel _ _
      simp only [I3.slots]
      rw [e344]; exact hsl'
    · exact ⟨G1, Gp, Ch, _, hctx, hs'', cache_keep_frame hfk hC, hU,
        Or.inl ⟨by show x 7 + xK m x = x 6 + xK m x; omega,
          by show x 8 + xK m x = min (x 6 + xK m x + xK m x) (xe m x); omega⟩, hix⟩
    · have hR' := hR
      simp only [I3.regs, RegsAre] at hR' ⊢
      obtain ⟨-, -, q9, -, -, -, -, -, q18, q19, -, -, q24, q25, q27, -, -, q30, -, -⟩ := hR'
      refine ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, ?_, g21,
        g22, (hkr 24 (by simp)).trans q24, (hkr 25 (by simp)).trans q25, ?_, (hkr 27 (by simp)).trans q27,
        ?_, ?_, g31, trivial⟩
      · rw [hkr 19 (by simp), q19]; congr 1; show _ = (xP m x).la (x 4 + xK m x) (x 6 + xK m x) (x 9)
        exact hbs2.2.symm
      · rw [g26]; congr 1
        show _ = if x 9 = 0 ∧ x 4 + xK m x = 0 then 0 else (xP m x).bs (x 4 + xK m x) (x 6 + xK m x) (x 9)
        rw [if_neg (by omega), hbs2.1]
      · rw [g29]; congr 1; show _ = (xP m x).bs (x 4 + xK m x) (x 6 + xK m x) (x 9)
        rw [hbs2.1]
      · rw [hkr 30 (by simp), q30]; congr 1
        show _ = (xP m x).la (x 4 + xK m x) (x 6 + xK m x) (x 9) + (xP m x).ll (x 9)
        rw [hbs2.2]
  · simp only [I3.bud, rN, sN] at b192 b344 s344 ⊢
    rw [b192, b344, bF', hkr 19 (by simp), g26, g29, r7, r11, r12, s344,
      w_toNat (by omega), w_toNat (by omega), w_toNat (by omega), w_toNat (by omega)]
    rw [Nat.add_sub_cancel_left]
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (psi_le _ _ _ _ _) _) _) ?_
    omega

theorem B10553.leaf_50e0_2 : LeafGoal B10553.plan B10553.plan.cuts[452]! (B10553.plan.leaves addr% B10553 + 0x50e0)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hI, hB, hix, h78, hlb, hCh, hK, h12, h13, hGe⟩ := hP
  obtain ⟨hel, h8e, h76, hbs, hK0, hKn, h8K⟩ := xs_bounds hlv hip hI hB h78 hix
  have he8 : x 8 = xe m x := by
    have hK' : x 8 - x 7 < (xP m x).K := hK
    have h76' : x 7 = x 6 := h76
    show x 8 = (xP m x).e
    rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have h13' : x 13 < 104 := h13
  have hl26 := len_lt hpre
  have v : ∀ i < 32, (envBK cfg 16 (some 15) 17 none m mh).vars i = mh.reg (Fin.ofNat 32 i) :=
    ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _
  have r11 : mh.reg (Fin.ofNat 32 11) = w (x 8 - x 7) := regsAre_get hR (by simp [I3.regs])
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
    v 13 (by decide), r14, r13, beq_iff_eq] at c2
  have hd1 : x 12 + 1 = (x 8 - xbs m x) / 2 := w_add_eq (y := 1) c2 (by omega) (by decide) (by omega)
  have hlr : (xP m x).mA + x 4 ≤ x 6 := hI.1.2.2.2.2.1
  have hbs2 := d2_bs_roll (xP m x) (x 4) (x 6) (x 9) (xe m x - x 6) hlr
  rw [show x 6 + (xe m x - x 6) = xe m x by omega] at hbs2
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
      (rot3 Gr (xbs m x) (x 6 - xbs m x) (xe m x - x 6)) := by
    have hr : rot3 Gr (xbs m x) (x 6 - xbs m x) (xe m x - x 6) =
        revG (revG (revG Gr (xbs m x) (x 7 - xbs m x) ((x 7 - xbs m x) / 2)) (x 7) (x 8 - x 7)
          ((x 8 - x 7) / 2)) (xbs m x) (x 8 - xbs m x) (x 12 + 1) := by
      rw [hd1, ← h76, ← he8]
      simp only [rot3]
      rw [show xbs m x + (x 7 - xbs m x) = x 7 by omega,
        show x 7 - xbs m x + (x 8 - x 7) = x 8 - xbs m x by omega]
    rw [hr, ← revG_succ _ (by omega), show xbs m x + (x 8 - xbs m x) - 1 - x 12 = x 8 - 1 - x 12 by omega]
    exact hs'.congr fun e _ o ho => xchB_full (E := 104) _ _ _ e o ho
  have hU := uneven_step hctx.2.2 hI hix (by show x 6 < xe m x; omega)
    (by show xe m x - x 6 < xK m x; omega) hlb
  subst hCh
  have hfk := frame_keep_items hpre hout
  have hsl' := slots_keep_frame hfk (by rfl) hsl
  have hkr : ∀ r ∈ [9, 11, 13, 18, 19, 22, 24, 25, 27, 30, 31],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  obtain ⟨b192, bF'⟩ := bud_keep (ph := .bfb0) (v := w (pe m (x 1) (x 0) (x 2))) hsl hsl' (by simp [I3.slots])
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (setv (setv (setv (setv x 4 (x 4 + (xe m x - x 6))) 5 (xe m x - x 6))
      6 (xe m x)) 8 (x 7))) (vars16_tail _) hpre he hc' hlv hip ?_ ?_ ?_
    · have e336 : xla m (vars16 (setv (setv (setv (setv x 4 (x 4 + (xe m x - x 6))) 5 (xe m x - x 6))
          6 (xe m x)) 8 (x 7))) = xla m x := hbs2.2
      simp only [I3.slots] at hsl' ⊢
      rw [e336]; exact hsl'
    · exact ⟨G1, Gp, Ch, _, hctx, hs'', cache_keep_frame hfk hC, hU,
        Or.inr ⟨rfl, rfl⟩, hix, rfl, by show 0 < xe m x - x 6; omega⟩
    · have hR' := hR
      simp only [I3.regs, RegsAre] at hR' ⊢
      obtain ⟨q9, -, q11, -, -, -, -, -, -, q18, q19, q22, q24, q25, q27, q30, q31, -⟩ := hR'
      refine ⟨(hkr 9 (by simp)).trans q9, ?_, (hkr 18 (by simp)).trans q18, ?_, ?_,
        (hkr 24 (by simp)).trans q24, (hkr 25 (by simp)).trans q25, (hkr 27 (by simp)).trans q27,
        ?_, (hkr 31 (by simp)).trans q31, trivial⟩
      · rw [hkr 11 (by simp), q11]; congr 1; show _ = xe m x - x 6; omega
      · rw [hkr 19 (by simp), q19]; congr 1; exact hbs2.2.symm
      · rw [hkr 22 (by simp), q22]; congr 1
        show _ = (xP m x).bs (x 4 + (xe m x - x 6)) (xe m x) (x 9) - (xe m x - x 6)
        rw [hbs2.1]; exact (Nat.add_sub_cancel _ _).symm
      · rw [hkr 30 (by simp), q30]; congr 1; show _ = xe m x - (xe m x - x 6); omega
  · simp only [I3.bud, rN]
    rw [b192, bF', hkr 11 (by simp), hkr 19 (by simp),
      hkr 22 (by simp), r13, r14, r15, w_toNat (by omega), w_toNat (by omega), w_toNat (by omega)]
    omega

theorem B10553.leaf_510c_0 : LeafGoal B10553.plan B10553.plan.cuts[453]! (B10553.plan.leaves addr% B10553 + 0x510c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  obtain ⟨G1, Gp, Ch, G, hctx, hG, hC, hI, hB, hix, h78, h5⟩ := hP
  have hel : xe m x ≤ len m := (pair_bounds hlv hip.2.2).2.2.1
  have hl26 := len_lt hpre
  have h54 : x 5 ≤ x 4 := hI.1.2.2.1
  have h6e : x 6 ≤ xe m x := hI.1.2.2.2.2.2.1
  have hbs6 : xbs m x ≤ x 6 := by
    have := hI.1.2.2.2.2.2.2; show (xP m x).bs (x 4) (x 6) (x 9) ≤ x 6; omega
  have h5bs : x 5 ≤ xbs m x := by
    show x 5 ≤ (xP m x).la (x 4) (x 6) (x 9) + (xP m x).ll (x 9) + x 4; omega
  have hx4 : ¬(x 9 = 0 ∧ x 4 = 0) := by omega
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r11 : mh.reg (Fin.ofNat 32 11) = w (x 5) := regsAre_get hR (by simp [I3.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = w (xbs m x - x 5) := regsAre_get hR (by simp [I3.regs])
  have r30 : mh.reg (Fin.ofNat 32 30) = w (x 6 - x 5) := regsAre_get hR (by simp [I3.regs])
  have r31 : mh.reg (Fin.ofNat 32 31) = w (x 7) := regsAre_get hR (by simp [I3.regs])
  refine ⟨by simp, by dsimp only; simp only [I3.bud, psi]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have f208 : FrameU64 m' (frame cfg m) 208 (w (x 8)) :=
    frameU64_val hm' (by decide) (sv := .var 31) rfl (by decide)
      (by rw [Sym.eval_var, v 31 (by decide), r31, h78])
  have f408 : FrameU64 m' (frame cfg m) 408 (w (x 6)) :=
    frameU64_val hm' (by decide) (sv := .bin .add (.var 11) (.var 30)) rfl (by decide)
      (by simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 11 (by decide), v 30 (by decide), r11, r30, w_add]
          congr 1; omega)
  have hsl2 : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b29c) :=
    slots_sub (hsl'.append (show SlotsAre m' (frame cfg m) [(208, w (x 8)), (408, w (x 6))] from
      ⟨f208, f408, trivial⟩)) fun p hp => by
        simp only [I3.slots, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
        rcases hp with (hp | hp) | hp
        · exact Or.inl (Or.inl (Or.inl hp))
        · exact Or.inl (Or.inl (Or.inr hp))
        · rcases hp with h | h | h | h | h | h | h | h | h <;> simp [h]
  have g26 : m'.reg (Fin.ofNat 32 26) = w (xbs m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 26]
    show (Sym.bin .add (.var 11) (.var 22)).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 11 (by decide), v 22 (by decide), r11, r22, w_add]
    congr 1; omega
  have g29 : m'.reg (Fin.ofNat 32 29) = w (xbs m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 29]
    show (Sym.bin .add (.var 11) (.var 22)).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 11 (by decide), v 22 (by decide), r11, r22, w_add]
    congr 1; omega
  have g30 : m'.reg (Fin.ofNat 32 30) = w (xla m x + xll m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 30]; show (Sym.init 0 336 8).eval (envF cfg m mh) = _
    exact slot_init hsl (by simp [I3.slots])
  have hkr : ∀ r ∈ [9, 11, 18, 19, 22, 24, 25, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  obtain ⟨b192, bF'⟩ := bud_keep (ph := .bfdc) (v := w (pe m (x 1) (x 0) (x 2))) hsl hsl' (by simp [I3.slots])
  have s200 : sN 200 m m' = (w (x 7)).toNat := by
    unfold sN; rw [MergeInPlace.u64_frame (SlotsAre.get hsl2 (show (200, w (x 7)) ∈ _ by simp [I3.slots]))]
  have s208 : sN 208 m m' = (w (x 7)).toNat := by
    unfold sN; rw [MergeInPlace.u64_frame f208, h78]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 x) (vars16_tail _) hpre he hst.1 hlv hip hsl2 ?_ ?_
    · exact ⟨G1, Gp, Ch, G, hctx, hG.keep hst.2, cache_keepF hm' (by decide) (by rfl) hcom hpre hC,
        hI, hB, hix⟩
    · have hR' := hR
      simp only [I3.regs, RegsAre] at hR' ⊢
      obtain ⟨q9, -, q18, q19, q22, q24, q25, q27, -, -, -⟩ := hR'
      refine ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 19 (by simp)).trans q19,
        ?_, (hkr 24 (by simp)).trans q24, (hkr 25 (by simp)).trans q25, ?_, (hkr 27 (by simp)).trans q27,
        g29, g30, trivial⟩
      · rw [hkr 22 (by simp), q22]; congr 1; show _ = if x 9 = 0 ∧ x 4 = 0 then 0 else xbs m x - x 5
        rw [if_neg hx4]
      · rw [g26]; congr 1; show _ = if x 9 = 0 ∧ x 4 = 0 then 0 else xbs m x
        rw [if_neg hx4]
  · simp only [I3.bud, rN]
    rw [b192, bF', s200, s208, bne_self_eq_false, hkr 19 (by simp), hkr 22 (by simp), g26, g29, r11, r22]
    have t1 : (w (x 5)).toNat = x 5 := w_toNat (by omega)
    have t2 : (w (xbs m x)).toNat = xbs m x := w_toNat (by omega)
    have t3 : (w (xbs m x - x 5)).toNat = xbs m x - x 5 := w_toNat (by omega)
    simp only [t1, t2, t3, psi, Bool.false_eq_true, ite_false]
    omega

end ZesuExec.Fn.SortBlock.C10553
