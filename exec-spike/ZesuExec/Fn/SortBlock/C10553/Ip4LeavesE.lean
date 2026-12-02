import ZesuExec.Fn.SortBlock.C10553.Ip4LeavesD2

/-!
# `sort.block.block__anon_10553`: the rotation's second and third reversal (S28)

`mem.rotate(items[bS..idx], cnt)`'s second reversal `[bS + cnt, idx)` (`B10553+0x59e0` its start,
`B10553+0x5a00` outer, `B10553+0x5a14` its byte loop) and third reversal `[bS, idx)` (`B10553+0x5a40`,
`B10553+0x5a50`, `B10553+0x5a64`); the third one's end is the redistribution step (`rd_step`, the three
reversals are `rdRot`) and enters `B10553+0x5808`.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Inv)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs rev revAt)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

/-- `idx - bS - cnt` as words. -/
theorem w_sub_sub' {a b c : Nat} (h : a + b ≤ c) (hc : c < 2 ^ 64) : w c - w a - w b = w (c - (a + b)) := by
  rw [w_sub (by omega) hc, w_sub (by omega) (by omega)]; congr 1; omega

/-- `&items[c - 1]` from `items.ptr - 104` and `104·c`. -/
theorem pm_add {m : Machine} {c : Nat} (hc : 1 ≤ c) : pm m + w (104 * c) = ip m (c - 1) := by
  rw [show w (104 * c) = w c * w 104 by rw [w_mul, Nat.mul_comm], pm, pm_mul _ hc]

/-- A redistribution step done: the rotated items (`rdRot`) and the state one step on. -/
theorem rdS_step {m : Machine} {D g s a b c : Nat} {Gs Gi : Nat → Nat → Byte} (hrs : RdS m D g s Gs Gi a b)
    (hb0 : 0 < b) (hbl : Below Gi a (a + b) c) (hnb : NotBelow m D g Gi a c) (habc : a + b ≤ c)
    (hcE : c ≤ iE m D g) : RdS m D g s Gs (rdRot a b c Gi) (a + (c - (a + b)) + 1) (b - 1) :=
  ⟨hrs.1, rd_step hrs.2.1 hb0 habc hcE hbl hnb, by have := hrs.2.2; omega⟩

/-! ## `B10553+0x59e0`: the second reversal's start -/

theorem B10553.leaf_59e0_0 : LeafGoal B10553.plan B10553.plan.cuts[272]! (B10553.plan.leaves addr% B10553 + 0x59e0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ro_facts hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, hsI⟩ := hP
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hF := hrs.2.2
  have r21 : mh.reg (Fin.ofNat 32 21) = w b := regsAre_get hr (by simp [Ip4.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = w (a + b) := regsAre_get hr (by simp [Ip4.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w a := regsAre_get hr (by simp [Ip4.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w c := regsAre_get hr (by simp [Ip4.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hb (by simp [pwBase])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 21 (by decide),
    v 23 (by decide), v 24 (by decide), r21, r23, r24, w_sub_sub' habc (by omega),
    w_shr1 (show c - (a + b) < 2 ^ 64 by omega), beq_iff_eq] at c1
  have hb2 : (c - (a + b)) / 2 = 0 := (w_eq_zero (by omega)).mp c1
  have q := bRt_of hpre hlv hip hsl (by simp) (by omega) r24 (by omega)
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .r3s) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkr : ∀ r ∈ [9, 18, 19, 21, 22, 23, 24, 25, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g10 : m'.reg (Fin.ofNat 32 10) = w (104 * c) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .mul (.var 24) (.var 27)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 24 (by decide), v 27 (by decide), r24, r27, w_mul,
      Nat.mul_comm]
  have g12 : m'.reg (Fin.ofNat 32 12) = w (c - a) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .sub (.var 24) (.var 23)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 24 (by decide), v 23 (by decide), r24, r23]
    exact w_sub (by omega) (by omega)
  have q' := bRt_of hpre hlv hip hsl' (by simp) (by omega) ((hkr 24 (by simp)).trans r24) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, a, b, c, d, k, hpre, he, hst.1, hlv, hip, hsl',
      ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, by rw [Rotate.rev_short _ hb2]; exact hsI.keep hst.2⟩, ?_, ?_⟩
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨q9, q18, q27, -⟩ := hb'
      exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27, trivial⟩
    · have r19 : mh.reg (Fin.ofNat 32 19) = ip m a := regsAre_get hr (by simp [Ip4.regs])
      have r25 : mh.reg (Fin.ofNat 32 25) = pm m := regsAre_get hr (by simp [Ip4.regs])
      simp only [Ip4.regs, RegsAre, List.cons_append, List.nil_append]
      exact ⟨g10, g12, (hkr 19 (by simp)).trans r19, (hkr 22 (by simp)).trans r22,
        (hkr 23 (by simp)).trans r23, (hkr 24 (by simp)).trans r24, (hkr 25 (by simp)).trans r25, trivial⟩
  · simp only [bI4, h2, h3]
    rw [q, q', rg_of ((hkr 23 (by simp)).trans r23) (by omega),
      rg_of ((hkr 24 (by simp)).trans r24) (by omega), rg_of r22 (by omega), rg_of r23 (by omega),
      rg_of r24 (by omega)]
    omega

theorem B10553.leaf_59e0_1 : LeafGoal B10553.plan B10553.plan.cuts[272]! (B10553.plan.leaves addr% B10553 + 0x59e0)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ro_facts hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, hsI⟩ := hP
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hF := hrs.2.2
  have r11 : mh.reg (Fin.ofNat 32 11) = w (104 * (a + b)) := regsAre_get hr (by simp [Ip4.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = ip m a := regsAre_get hr (by simp [Ip4.regs])
  have r21 : mh.reg (Fin.ofNat 32 21) = w b := regsAre_get hr (by simp [Ip4.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = w (a + b) := regsAre_get hr (by simp [Ip4.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w a := regsAre_get hr (by simp [Ip4.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w c := regsAre_get hr (by simp [Ip4.regs])
  have r25 : mh.reg (Fin.ofNat 32 25) = pm m := regsAre_get hr (by simp [Ip4.regs])
  have r9 : mh.reg (Fin.ofNat 32 9) = ptr m + w 0 := regsAre_get hb (by simp [pwBase])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hb (by simp [pwBase])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 21 (by decide),
    v 23 (by decide), v 24 (by decide), r21, r23, r24, w_sub_sub' habc (by omega),
    w_shr1 (show c - (a + b) < 2 ^ 64 by omega), bne_iff_ne, ne_eq] at c1
  have hb2 : (c - (a + b)) / 2 ≠ 0 := fun h0 => c1 ((w_eq_zero (by omega)).mpr h0)
  have q := bRt_of hpre hlv hip hsl (by simp) (by omega) r24 (by omega)
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .r2o) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkr : ∀ r ∈ [9, 18, 19, 21, 22, 23, 24, 25, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g10 : m'.reg (Fin.ofNat 32 10) = w (104 * c) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .mul (.var 24) (.var 27)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 24 (by decide), v 27 (by decide), r24, r27, w_mul,
      Nat.mul_comm]
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (a + b + 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.bin .add (.var 9) (.var 11)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 11 (by decide), r9, r11, ip]
    simp
  have g12 : m'.reg (Fin.ofNat 32 12) = w (c - a) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .sub (.var 24) (.var 23)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 24 (by decide), v 23 (by decide), r24, r23]
    exact w_sub (by omega) (by omega)
  have g13 : m'.reg (Fin.ofNat 32 13) = w ((c - (a + b)) / 2) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 13]
    show (Sym.bin .srl (.bin .sub (.bin .sub (.var 24) (.var 23)) (.var 21)) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 21 (by decide), v 23 (by decide),
      v 24 (by decide), r21, r23, r24, w_sub_sub' habc (by omega)]
    exact w_shr1 (by omega)
  have g14 : m'.reg (Fin.ofNat 32 14) = w 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 14]; rfl
  have g15 : m'.reg (Fin.ofNat 32 15) = ip m (c - 1 - 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 15]
    show (Sym.bin .add (.var 25) (.bin .mul (.var 24) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 25 (by decide), v 24 (by decide), v 27 (by decide),
      r25, r24, r27, pm, ip]
    rw [pm_mul _ (by omega), Nat.sub_zero]
  have q' := bRt_of hpre hlv hip hsl' (by simp) (by omega) ((hkr 24 (by simp)).trans r24) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, a, b, c, 0, k, hpre, he, hst.1, hlv, hip, hsl',
      ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, by rw [Rotate.revAt_zero]; exact hsI.keep hst.2, by omega⟩, ?_, ?_⟩
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨q9, q18, q27, -⟩ := hb'
      exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27, trivial⟩
    · simp only [Ip4.regs, RegsAre, List.cons_append, List.nil_append]
      exact ⟨g10, g11, g12, g13, g14, g15, (hkr 19 (by simp)).trans r19, (hkr 22 (by simp)).trans r22,
        (hkr 23 (by simp)).trans r23, (hkr 24 (by simp)).trans r24, (hkr 25 (by simp)).trans r25, trivial⟩
  · simp only [bI4, h2, h3]
    rw [q, q', rg_of ((hkr 23 (by simp)).trans r23) (by omega),
      rg_of ((hkr 24 (by simp)).trans r24) (by omega), rg_of r22 (by omega), rg_of r23 (by omega),
      rg_of r24 (by omega), rg_of g13 (by omega), rg_of g14 (by omega)]
    omega

/-! ## `B10553+0x5a00`: the second reversal's outer loop -/

theorem B10553.leaf_5a00_0 : LeafGoal B10553.plan B10553.plan.cuts[273]! (B10553.plan.leaves addr% B10553 + 0x5a00)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ro_facts hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, hsI, hd2⟩ := hP
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hF := hrs.2.2
  have r10 : mh.reg (Fin.ofNat 32 10) = w (104 * c) := regsAre_get hr (by simp [Ip4.regs])
  have r11 : mh.reg (Fin.ofNat 32 11) = ip m (a + b + d) := regsAre_get hr (by simp [Ip4.regs])
  have r13 : mh.reg (Fin.ofNat 32 13) = w ((c - (a + b)) / 2) := regsAre_get hr (by simp [Ip4.regs])
  have r14 : mh.reg (Fin.ofNat 32 14) = w d := regsAre_get hr (by simp [Ip4.regs])
  have r15 : mh.reg (Fin.ofNat 32 15) = ip m (c - 1 - d) := regsAre_get hr (by simp [Ip4.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = w (a + b) := regsAre_get hr (by simp [Ip4.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w a := regsAre_get hr (by simp [Ip4.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w c := regsAre_get hr (by simp [Ip4.regs])
  have r9 : mh.reg (Fin.ofNat 32 9) = ptr m + w 0 := regsAre_get hb (by simp [pwBase])
  have r18 : mh.reg (Fin.ofNat 32 18) = w (2 ^ 64 - 104) := regsAre_get hb (by simp [pwBase])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := bRt_of hpre hlv hip hsl (by simp) (by omega) r24 (by omega)
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .r2i) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkr : ∀ r ∈ [9, 10, 11, 12, 13, 14, 15, 18, 19, 22, 23, 24, 25, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g16 : m'.reg (Fin.ofNat 32 16) = ip m (c - d) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 16]
    show (Sym.bin .add (.var 9) (.bin .add (.var 10) (.bin .mul (.var 14) (.var 18)))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 10 (by decide), v 14 (by decide),
      v 18 (by decide), r9, r10, r14, r18, ip]
    rw [show ptr m + w 0 = ptr m by simp, ip_back _ (by omega) (by omega)]
  have g17 : m'.reg (Fin.ofNat 32 17) = ptr m + w (104 * (a + b + d) + 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 17]; show (Sym.var 11).eval _ = _
    rw [Sym.eval_var, v 11 (by decide), r11, ip, Nat.add_zero]
  have g5 : m'.reg (Fin.ofNat 32 5) = ptr m + w (104 * (c - 1 - d) + 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 5]; show (Sym.var 15).eval _ = _
    rw [Sym.eval_var, v 15 (by decide), r15, ip, Nat.add_zero]
  have q' := bRt_of hpre hlv hip hsl' (by simp) (by omega) ((hkr 24 (by simp)).trans r24) (by omega)
  have hR' : RegsAre m' (pwBase m ++ Ip4.regs m g D s a b c d 0 .r2i) := by
    have := hr
    have hb' := hb
    simp only [pwBase, Ip4.regs, RegsAre, List.cons_append, List.nil_append] at this hb' ⊢
    obtain ⟨q9, q18, q27, -⟩ := hb'
    obtain ⟨q10, q11, q12, q13, q14, q15, q19, q22, q23, q24, q25, -⟩ := this
    exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27,
      (hkr 10 (by simp)).trans q10, (hkr 11 (by simp)).trans q11, (hkr 12 (by simp)).trans q12,
      (hkr 13 (by simp)).trans q13, (hkr 14 (by simp)).trans q14, (hkr 15 (by simp)).trans q15,
      (hkr 19 (by simp)).trans q19, (hkr 22 (by simp)).trans q22, (hkr 23 (by simp)).trans q23,
      (hkr 24 (by simp)).trans q24, (hkr 25 (by simp)).trans q25, g16, g17, g5, trivial⟩
  rw [regsAre_append] at hR'
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ip4F_iff.mpr ⟨g, D, s, a, b, c, d, 0, hpre, he, hst.1, hlv, hip, hsl',
      ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, hsI.keep hst.2, hd2, by decide⟩, hR'.1, hR'.2⟩
  · simp only [bI4, h3]
    have t : rg m' 16 - rg m' 5 = 104 := by
      unfold rg; rw [g16, g5, ipk_toNat hpre (e := c - 1 - d) (by omega) (by decide)]
      rw [show ip m (c - d) = ptr m + w (104 * (c - d) + 0) by simp [ip],
        ip_toNat' hpre (e := c - d) (by omega)]
      omega
    rw [q, q', t, rg_of ((hkr 23 (by simp)).trans r23) (by omega),
      rg_of ((hkr 24 (by simp)).trans r24) (by omega), rg_of r23 (by omega),
      rg_of r24 (by omega), rg_of ((hkr 13 (by simp)).trans r13) (by omega),
      rg_of ((hkr 14 (by simp)).trans r14) (by omega), rg_of r13 (by omega), rg_of r14 (by omega)]
    omega

/-! ## `B10553+0x5a14`: the second reversal's byte loop -/

/-- The facts of the second reversal's byte loop. -/
theorem r2i_facts {m mh : Machine} (hA : (ip4F addr% B10553 + 0x5a14 .r2i).A m mh) :
    ∃ g D s a b c d k Gs Gi, Pre cfg m ∧ Common cfg m mh ∧ LvOk m g D ∧ Ip4Ok m g D s ∧
      SlotsAre mh (frame cfg m) (Ip4.slots m g D s a b .r2i) ∧
      (RdS m D g s Gs Gi a b ∧ 0 < b ∧ Below Gi a (a + b) c ∧ NotBelow m D g Gi a c ∧ a + b ≤ c ∧ c ≤ iE m D g) ∧
      ItIs m mh (revAt (a + b) (c - (a + b)) d k (rev a b Gi)) ∧ 2 * d + 2 ≤ c - (a + b) ∧ k < 104 ∧
      RegsAre mh (pwBase m) ∧ RegsAre mh (Ip4.regs m g D s a b c d k .r2i) := by
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, Gi, hro, hsI, hd2, hk⟩ := hP
  exact ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hcom, hlv, hip, hsl, hro, hsI, hd2, hk, hb, hr⟩

theorem B10553.leaf_5a14_0 : LeafGoal B10553.plan B10553.plan.cuts[274]! (B10553.plan.leaves addr% B10553 + 0x5a14)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hcom, hlv, hip, hsl, hro, hsI, hd2, hk, hb, hr⟩ := r2i_facts hA
  obtain ⟨hrs, hb0, hbl, hnb, habc, hcE⟩ := hro
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hF := hrs.2.2
  have r22 : mh.reg (Fin.ofNat 32 22) = w (a + b) := regsAre_get hr (by simp [Ip4.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w a := regsAre_get hr (by simp [Ip4.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w c := regsAre_get hr (by simp [Ip4.regs])
  have r16 : mh.reg (Fin.ofNat 32 16) = ip m (c - d) := regsAre_get hr (by simp [Ip4.regs])
  have r17 : mh.reg (Fin.ofNat 32 17) = ptr m + w (104 * (a + b + d) + k) := regsAre_get hr (by simp [Ip4.regs])
  have r5 : mh.reg (Fin.ofNat 32 5) = ptr m + w (104 * (c - 1 - d) + k) := regsAre_get hr (by simp [Ip4.regs])
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, bne_iff_ne, ne_eq, Sym.eval_var] at c1
  have hk1 : k + 1 ≠ 104 := fun h => c1 ((rev_test (lo := 17) (e := c - 1 - d) hpre (by omega) hk r5
    (by rw [show c - 1 - d + 1 = c - d by omega]; exact r16)).mpr h)
  have q := bRt_of hpre hlv hip hsl (by simp) (by omega) r24 (by omega)
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hc', hs', hsl'⟩ := rev_run (lo := 17) (hi := 5) (l0 := a + b) (L := c - (a + b)) (i := d) hpre hcom
    (by omega) hd2 hk hsI (by rw [r17]) (by rw [r5, show a + b + (c - (a + b) - 1 - d) = c - 1 - d by omega])
    hm' rfl rfl hso rfl rfl hsl (by rfl)
  have hkr : ∀ r ∈ [9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24, 25, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g17 : m'.reg (Fin.ofNat 32 17) = ptr m + w (104 * (a + b + d) + (k + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 17]; show (Sym.ptr 0 1).eval _ = _; rw [rev_ptr0 r17, Nat.add_assoc]
  have g5 : m'.reg (Fin.ofNat 32 5) = ptr m + w (104 * (c - 1 - d) + (k + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 5]; show (Sym.ptr 1 1).eval _ = _; rw [rev_ptr1 r5, Nat.add_assoc]
  have hR' : RegsAre m' (pwBase m ++ Ip4.regs m g D s a b c d (k + 1) .r2i) := by
    have := hr
    have hb' := hb
    simp only [pwBase, Ip4.regs, RegsAre, List.cons_append, List.nil_append] at this hb' ⊢
    obtain ⟨q9, q18, q27, -⟩ := hb'
    obtain ⟨q10, q11, q12, q13, q14, q15, q19, q22, q23, q24, q25, q16, -, -, -⟩ := this
    exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27,
      (hkr 10 (by simp)).trans q10, (hkr 11 (by simp)).trans q11, (hkr 12 (by simp)).trans q12,
      (hkr 13 (by simp)).trans q13, (hkr 14 (by simp)).trans q14, (hkr 15 (by simp)).trans q15,
      (hkr 19 (by simp)).trans q19, (hkr 22 (by simp)).trans q22, (hkr 23 (by simp)).trans q23,
      (hkr 24 (by simp)).trans q24, (hkr 25 (by simp)).trans q25, (hkr 16 (by simp)).trans q16, g17, g5, trivial⟩
  rw [regsAre_append] at hR'
  have q' := bRt_of hpre hlv hip hsl' (by simp) (by omega) ((hkr 24 (by simp)).trans r24) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ip4F_iff.mpr ⟨g, D, s, a, b, c, d, k + 1, hpre, he, hc', hlv, hip, hsl',
      ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, hs', hd2, by omega⟩, hR'.1, hR'.2⟩
  · simp only [bI4, h3]
    have r13 : mh.reg (Fin.ofNat 32 13) = w ((c - (a + b)) / 2) := regsAre_get hr (by simp [Ip4.regs])
    have r14 : mh.reg (Fin.ofNat 32 14) = w d := regsAre_get hr (by simp [Ip4.regs])
    have e16 : rg mh 16 = (ptr m).toNat + 104 * (c - d) := by
      unfold rg; rw [r16, show ip m (c - d) = ptr m + w (104 * (c - d) + 0) by simp [ip],
        ip_toNat' hpre (by omega), Nat.add_zero]
    have e5 : rg mh 5 = (ptr m).toNat + (104 * (c - 1 - d) + k) := by
      unfold rg; rw [r5, ipk_toNat hpre (by omega) (by omega)]
    have e5' : rg m' 5 = (ptr m).toNat + (104 * (c - 1 - d) + (k + 1)) := by
      unfold rg; rw [g5, ipk_toNat hpre (by omega) (by omega)]
    have e16' : rg m' 16 = rg mh 16 := by unfold rg; rw [hkr 16 (by simp)]
    have hm : 104 * (c - d) = 104 * (c - 1 - d) + 104 := by
      rw [show c - d = c - 1 - d + 1 by omega, Nat.mul_add]
    rw [q, q', e16', e16, e5, e5',
      rg_of ((hkr 23 (by simp)).trans r23) (by omega),
      rg_of ((hkr 24 (by simp)).trans r24) (by omega), rg_of r23 (by omega),
      rg_of r24 (by omega), rg_of ((hkr 13 (by simp)).trans r13) (by omega),
      rg_of ((hkr 14 (by simp)).trans r14) (by omega), rg_of r13 (by omega), rg_of r14 (by omega)]
    omega

theorem B10553.leaf_5a14_1 : LeafGoal B10553.plan B10553.plan.cuts[274]! (B10553.plan.leaves addr% B10553 + 0x5a14)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hcom, hlv, hip, hsl, hro, hsI, hd2, hk, hb, hr⟩ := r2i_facts hA
  obtain ⟨hrs, hb0, hbl, hnb, habc, hcE⟩ := hro
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hF := hrs.2.2
  have r22 : mh.reg (Fin.ofNat 32 22) = w (a + b) := regsAre_get hr (by simp [Ip4.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w a := regsAre_get hr (by simp [Ip4.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w c := regsAre_get hr (by simp [Ip4.regs])
  have r11 : mh.reg (Fin.ofNat 32 11) = ip m (a + b + d) := regsAre_get hr (by simp [Ip4.regs])
  have r13 : mh.reg (Fin.ofNat 32 13) = w ((c - (a + b)) / 2) := regsAre_get hr (by simp [Ip4.regs])
  have r14 : mh.reg (Fin.ofNat 32 14) = w d := regsAre_get hr (by simp [Ip4.regs])
  have r15 : mh.reg (Fin.ofNat 32 15) = ip m (c - 1 - d) := regsAre_get hr (by simp [Ip4.regs])
  have r16 : mh.reg (Fin.ofNat 32 16) = ip m (c - d) := regsAre_get hr (by simp [Ip4.regs])
  have r17 : mh.reg (Fin.ofNat 32 17) = ptr m + w (104 * (a + b + d) + k) := regsAre_get hr (by simp [Ip4.regs])
  have r5 : mh.reg (Fin.ofNat 32 5) = ptr m + w (104 * (c - 1 - d) + k) := regsAre_get hr (by simp [Ip4.regs])
  have v : ∀ i < 32, (Rotate.envI 17 5 mh).vars i = mh.reg (Fin.ofNat 32 i) := Rotate.entryEnv_vars_lt _ _
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, beq_iff_eq, Sym.eval_var] at c1
  have hk3 : k + 1 = 104 := (rev_test (lo := 17) (e := c - 1 - d) hpre (by omega) hk r5
    (by rw [show c - 1 - d + 1 = c - d by omega]; exact r16)).mp c1
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 14 (by decide), v 13 (by decide),
    r14, r13, bne_iff_ne, ne_eq] at c2
  have hd1 : d + 1 ≠ (c - (a + b)) / 2 := fun h => c2 (by rw [← h, show BitVec.ofNat 64 1 = w 1 from rfl, w_add])
  have q := bRt_of hpre hlv hip hsl (by simp) (by omega) r24 (by omega)
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hc', hs', hsl'⟩ := rev_run (lo := 17) (hi := 5) (l0 := a + b) (L := c - (a + b)) (i := d) hpre hcom
    (by omega) hd2 hk hsI (by rw [r17]) (by rw [r5, show a + b + (c - (a + b) - 1 - d) = c - 1 - d by omega])
    hm' rfl rfl hso rfl rfl hsl (by rfl)
  have hkr : ∀ r ∈ [9, 10, 12, 13, 18, 19, 22, 23, 24, 25, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (a + b + (d + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; show (Sym.bin .add (.var 11) (.lit 104)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 11 (by decide), r11]
    rw [ip_succ, Nat.add_assoc]
  have g14 : m'.reg (Fin.ofNat 32 14) = w (d + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 14]; show (Sym.bin .add (.var 14) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 14 (by decide), r14]
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]
  have g15 : m'.reg (Fin.ofNat 32 15) = ip m (c - 1 - (d + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 15]; show (Sym.bin .add (.var 15) (.lit 18446744073709551512)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 15 (by decide), r15, ip]
    rw [ip_pred _ (by omega), show c - 1 - d - 1 = c - 1 - (d + 1) by omega]
  have hs'' : ItIs m m' (revAt (a + b) (c - (a + b)) (d + 1) 0 (rev a b Gi)) := by
    rw [hk3] at hs'; exact Rotate.slice_next (E := cfg.E) hs' hd2
  have hd2' : 2 * (d + 1) + 2 ≤ c - (a + b) := by omega
  have hR' : RegsAre m' (pwBase m ++ Ip4.regs m g D s a b c (d + 1) 0 .r2o) := by
    have := hr
    have hb' := hb
    simp only [pwBase, Ip4.regs, RegsAre, List.cons_append, List.nil_append] at this hb' ⊢
    obtain ⟨q9, q18, q27, -⟩ := hb'
    obtain ⟨q10, -, q12, q13, -, -, q19, q22, q23, q24, q25, -⟩ := this
    exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27,
      (hkr 10 (by simp)).trans q10, g11, (hkr 12 (by simp)).trans q12, (hkr 13 (by simp)).trans q13, g14, g15,
      (hkr 19 (by simp)).trans q19, (hkr 22 (by simp)).trans q22, (hkr 23 (by simp)).trans q23,
      (hkr 24 (by simp)).trans q24, (hkr 25 (by simp)).trans q25, trivial⟩
  rw [regsAre_append] at hR'
  have hsl'' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .r2o) := hsl'
  have q' := bRt_of hpre hlv hip hsl'' (by simp) (by omega) ((hkr 24 (by simp)).trans r24) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ip4F_iff.mpr ⟨g, D, s, a, b, c, d + 1, 0, hpre, he, hc', hlv, hip, hsl'',
      ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, hs'', hd2'⟩, hR'.1, hR'.2⟩
  · simp only [bI4, h3]
    have e16 : rg mh 16 = (ptr m).toNat + 104 * (c - d) := by
      unfold rg; rw [r16, show ip m (c - d) = ptr m + w (104 * (c - d) + 0) by simp [ip],
        ip_toNat' hpre (by omega), Nat.add_zero]
    have e5 : rg mh 5 = (ptr m).toNat + (104 * (c - 1 - d) + k) := by
      unfold rg; rw [r5, ipk_toNat hpre (by omega) (by omega)]
    have hm : 104 * (c - d) = 104 * (c - 1 - d) + 104 := by
      rw [show c - d = c - 1 - d + 1 by omega, Nat.mul_add]
    rw [q, q', e16, e5,
      rg_of ((hkr 23 (by simp)).trans r23) (by omega),
      rg_of ((hkr 24 (by simp)).trans r24) (by omega), rg_of r23 (by omega),
      rg_of r24 (by omega), rg_of ((hkr 13 (by simp)).trans r13) (by omega),
      rg_of g14 (by omega), rg_of r13 (by omega), rg_of r14 (by omega)]
    omega

theorem B10553.leaf_5a14_2 : LeafGoal B10553.plan B10553.plan.cuts[274]! (B10553.plan.leaves addr% B10553 + 0x5a14)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hcom, hlv, hip, hsl, hro, hsI, hd2, hk, hb, hr⟩ := r2i_facts hA
  obtain ⟨hrs, hb0, hbl, hnb, habc, hcE⟩ := hro
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hF := hrs.2.2
  have r22 : mh.reg (Fin.ofNat 32 22) = w (a + b) := regsAre_get hr (by simp [Ip4.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w a := regsAre_get hr (by simp [Ip4.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w c := regsAre_get hr (by simp [Ip4.regs])
  have r13 : mh.reg (Fin.ofNat 32 13) = w ((c - (a + b)) / 2) := regsAre_get hr (by simp [Ip4.regs])
  have r14 : mh.reg (Fin.ofNat 32 14) = w d := regsAre_get hr (by simp [Ip4.regs])
  have r16 : mh.reg (Fin.ofNat 32 16) = ip m (c - d) := regsAre_get hr (by simp [Ip4.regs])
  have r17 : mh.reg (Fin.ofNat 32 17) = ptr m + w (104 * (a + b + d) + k) := regsAre_get hr (by simp [Ip4.regs])
  have r5 : mh.reg (Fin.ofNat 32 5) = ptr m + w (104 * (c - 1 - d) + k) := regsAre_get hr (by simp [Ip4.regs])
  have v : ∀ i < 32, (Rotate.envI 17 5 mh).vars i = mh.reg (Fin.ofNat 32 i) := Rotate.entryEnv_vars_lt _ _
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, beq_iff_eq, Sym.eval_var] at c1
  have hk3 : k + 1 = 104 := (rev_test (lo := 17) (e := c - 1 - d) hpre (by omega) hk r5
    (by rw [show c - 1 - d + 1 = c - d by omega]; exact r16)).mp c1
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 14 (by decide), v 13 (by decide),
    r14, r13, beq_iff_eq] at c2
  have hd1 : d + 1 = (c - (a + b)) / 2 := w_add_eq (y := 1) c2 (by omega) (by decide) (by omega)
  have q := bRt_of hpre hlv hip hsl (by simp) (by omega) r24 (by omega)
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hc', hs', hsl'⟩ := rev_run (lo := 17) (hi := 5) (l0 := a + b) (L := c - (a + b)) (i := d) hpre hcom
    (by omega) hd2 hk hsI (by rw [r17]) (by rw [r5, show a + b + (c - (a + b) - 1 - d) = c - 1 - d by omega])
    hm' rfl rfl hso rfl rfl hsl (by rfl)
  have hkr : ∀ r ∈ [9, 10, 12, 18, 19, 22, 23, 24, 25, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have hs'' : ItIs m m' (rev (a + b) (c - (a + b)) (rev a b Gi)) := by
    rw [hk3] at hs'; exact Rotate.slice_end (E := cfg.E) hs' hd2 hd1
  have hR' : RegsAre m' (pwBase m ++ Ip4.regs m g D s a b c d 0 .r3s) := by
    have := hr
    have hb' := hb
    simp only [pwBase, Ip4.regs, RegsAre, List.cons_append, List.nil_append] at this hb' ⊢
    obtain ⟨q9, q18, q27, -⟩ := hb'
    obtain ⟨q10, -, q12, -, -, -, q19, q22, q23, q24, q25, -⟩ := this
    exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27,
      (hkr 10 (by simp)).trans q10, (hkr 12 (by simp)).trans q12, (hkr 19 (by simp)).trans q19,
      (hkr 22 (by simp)).trans q22, (hkr 23 (by simp)).trans q23,
      (hkr 24 (by simp)).trans q24, (hkr 25 (by simp)).trans q25, trivial⟩
  rw [regsAre_append] at hR'
  have hsl'' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .r3s) := hsl'
  have q' := bRt_of hpre hlv hip hsl'' (by simp) (by omega) ((hkr 24 (by simp)).trans r24) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ip4F_iff.mpr ⟨g, D, s, a, b, c, d, 0, hpre, he, hc', hlv, hip, hsl'',
      ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, hs''⟩, hR'.1, hR'.2⟩
  · simp only [bI4, h3]
    have e16 : rg mh 16 = (ptr m).toNat + 104 * (c - d) := by
      unfold rg; rw [r16, show ip m (c - d) = ptr m + w (104 * (c - d) + 0) by simp [ip],
        ip_toNat' hpre (by omega), Nat.add_zero]
    have e5 : rg mh 5 = (ptr m).toNat + (104 * (c - 1 - d) + k) := by
      unfold rg; rw [r5, ipk_toNat hpre (by omega) (by omega)]
    have hm : 104 * (c - d) = 104 * (c - 1 - d) + 104 := by
      rw [show c - d = c - 1 - d + 1 by omega, Nat.mul_add]
    rw [q, q', e16, e5,
      rg_of ((hkr 23 (by simp)).trans r23) (by omega),
      rg_of ((hkr 24 (by simp)).trans r24) (by omega), rg_of r23 (by omega),
      rg_of r24 (by omega), rg_of r13 (by omega), rg_of r14 (by omega)]
    omega

/-! ## `B10553+0x5a40`: the third reversal's start -/

theorem B10553.leaf_5a40_0 : LeafGoal B10553.plan B10553.plan.cuts[275]! (B10553.plan.leaves addr% B10553 + 0x5a40)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ro_facts hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, hsI⟩ := hP
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hF := hrs.2.2
  have r12 : mh.reg (Fin.ofNat 32 12) = w (c - a) := regsAre_get hr (by simp [Ip4.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = w (a + b) := regsAre_get hr (by simp [Ip4.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w a := regsAre_get hr (by simp [Ip4.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w c := regsAre_get hr (by simp [Ip4.regs])
  have r25 : mh.reg (Fin.ofNat 32 25) = pm m := regsAre_get hr (by simp [Ip4.regs])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 12 (by decide), r12,
    w_shr1 (show c - a < 2 ^ 64 by omega), beq_iff_eq] at c1
  have hca : (c - a) / 2 = 0 := (w_eq_zero (by omega)).mp c1
  have q := bRt_of hpre hlv hip hsl (by simp) (by omega) r24 (by omega)
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .rn) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkr : ∀ r ∈ [9, 18, 22, 23, 24, 25, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have hs' : ItIs m m' (rdRot a b c Gi) := by
    unfold rdRot; rw [Rotate.rev_short _ hca]; exact hsI.keep hst.2
  have q' := bRt_of hpre hlv hip hsl' (by simp) (by omega) ((hkr 24 (by simp)).trans r24) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, a, b, c, d, k, hpre, he, hst.1, hlv, hip, hsl',
      ⟨Gs, rdRot a b c Gi, rdS_step hrs hb0 hbl hnb habc hcE, hs', hb0, habc, hcE⟩, ?_, ?_⟩
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨q9, q18, q27, -⟩ := hb'
      exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27, trivial⟩
    · simp only [Ip4.regs, RegsAre]
      exact ⟨(hkr 22 (by simp)).trans r22, (hkr 23 (by simp)).trans r23, (hkr 24 (by simp)).trans r24,
        (hkr 25 (by simp)).trans r25, trivial⟩
  · simp only [bI4, h3]
    rw [q, q']
    omega

theorem B10553.leaf_5a40_1 : LeafGoal B10553.plan B10553.plan.cuts[275]! (B10553.plan.leaves addr% B10553 + 0x5a40)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ro_facts hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, hsI⟩ := hP
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hF := hrs.2.2
  have r10 : mh.reg (Fin.ofNat 32 10) = w (104 * c) := regsAre_get hr (by simp [Ip4.regs])
  have r12 : mh.reg (Fin.ofNat 32 12) = w (c - a) := regsAre_get hr (by simp [Ip4.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = ip m a := regsAre_get hr (by simp [Ip4.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = w (a + b) := regsAre_get hr (by simp [Ip4.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w a := regsAre_get hr (by simp [Ip4.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w c := regsAre_get hr (by simp [Ip4.regs])
  have r25 : mh.reg (Fin.ofNat 32 25) = pm m := regsAre_get hr (by simp [Ip4.regs])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 12 (by decide), r12,
    w_shr1 (show c - a < 2 ^ 64 by omega), bne_iff_ne, ne_eq] at c1
  have hca : (c - a) / 2 ≠ 0 := fun h0 => c1 ((w_eq_zero (by omega)).mpr h0)
  have q := bRt_of hpre hlv hip hsl (by simp) (by omega) r24 (by omega)
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .r3o) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkr : ∀ r ∈ [9, 10, 18, 19, 22, 23, 24, 25, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g11 : m'.reg (Fin.ofNat 32 11) = w 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; rfl
  have g12 : m'.reg (Fin.ofNat 32 12) = w ((c - a) / 2) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .srl (.var 12) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 12 (by decide), r12]
    exact w_shr1 (by omega)
  have g13 : m'.reg (Fin.ofNat 32 13) = ip m (c - 1 - 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 13]
    show (Sym.bin .add (.var 25) (.var 10)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 25 (by decide), v 10 (by decide), r25, r10]
    rw [pm_add (by omega), Nat.sub_zero]
  have g19 : m'.reg (Fin.ofNat 32 19) = ip m (a + 0) := by rw [hkr 19 (by simp), r19, Nat.add_zero]
  have q' := bRt_of hpre hlv hip hsl' (by simp) (by omega) ((hkr 24 (by simp)).trans r24) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, a, b, c, 0, k, hpre, he, hst.1, hlv, hip, hsl',
      ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, by rw [Rotate.revAt_zero]; exact hsI.keep hst.2, by omega⟩, ?_, ?_⟩
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨q9, q18, q27, -⟩ := hb'
      exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27, trivial⟩
    · simp only [Ip4.regs, RegsAre, List.cons_append, List.nil_append]
      exact ⟨(hkr 10 (by simp)).trans r10, g11, g12, g13, g19, (hkr 22 (by simp)).trans r22,
        (hkr 23 (by simp)).trans r23, (hkr 24 (by simp)).trans r24, (hkr 25 (by simp)).trans r25, trivial⟩
  · simp only [bI4, h3]
    rw [q, q', rg_of r23 (by omega), rg_of r24 (by omega), rg_of g11 (by omega), rg_of g12 (by omega)]
    omega

/-! ## `B10553+0x5a50`: the third reversal's outer loop -/

theorem B10553.leaf_5a50_0 : LeafGoal B10553.plan B10553.plan.cuts[276]! (B10553.plan.leaves addr% B10553 + 0x5a50)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ro_facts hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, hsI, hd2⟩ := hP
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hF := hrs.2.2
  have r10 : mh.reg (Fin.ofNat 32 10) = w (104 * c) := regsAre_get hr (by simp [Ip4.regs])
  have r11 : mh.reg (Fin.ofNat 32 11) = w d := regsAre_get hr (by simp [Ip4.regs])
  have r12 : mh.reg (Fin.ofNat 32 12) = w ((c - a) / 2) := regsAre_get hr (by simp [Ip4.regs])
  have r13 : mh.reg (Fin.ofNat 32 13) = ip m (c - 1 - d) := regsAre_get hr (by simp [Ip4.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = ip m (a + d) := regsAre_get hr (by simp [Ip4.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w a := regsAre_get hr (by simp [Ip4.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w c := regsAre_get hr (by simp [Ip4.regs])
  have r9 : mh.reg (Fin.ofNat 32 9) = ptr m + w 0 := regsAre_get hb (by simp [pwBase])
  have r18 : mh.reg (Fin.ofNat 32 18) = w (2 ^ 64 - 104) := regsAre_get hb (by simp [pwBase])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := bRt_of hpre hlv hip hsl (by simp) (by omega) r24 (by omega)
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .r3i) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkr : ∀ r ∈ [9, 10, 11, 12, 13, 18, 19, 22, 23, 24, 25, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g14 : m'.reg (Fin.ofNat 32 14) = ip m (c - d) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 14]
    show (Sym.bin .add (.var 9) (.bin .add (.var 10) (.bin .mul (.var 11) (.var 18)))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 10 (by decide), v 11 (by decide),
      v 18 (by decide), r9, r10, r11, r18, ip]
    rw [show ptr m + w 0 = ptr m by simp, ip_back _ (by omega) (by omega)]
  have g15 : m'.reg (Fin.ofNat 32 15) = ptr m + w (104 * (a + d) + 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 15]; show (Sym.var 19).eval _ = _
    rw [Sym.eval_var, v 19 (by decide), r19, ip, Nat.add_zero]
  have g16 : m'.reg (Fin.ofNat 32 16) = ptr m + w (104 * (c - 1 - d) + 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 16]; show (Sym.var 13).eval _ = _
    rw [Sym.eval_var, v 13 (by decide), r13, ip, Nat.add_zero]
  have q' := bRt_of hpre hlv hip hsl' (by simp) (by omega) ((hkr 24 (by simp)).trans r24) (by omega)
  have hR' : RegsAre m' (pwBase m ++ Ip4.regs m g D s a b c d 0 .r3i) := by
    have := hr
    have hb' := hb
    simp only [pwBase, Ip4.regs, RegsAre, List.cons_append, List.nil_append] at this hb' ⊢
    obtain ⟨q9, q18, q27, -⟩ := hb'
    obtain ⟨q10, q11, q12, q13, q19, q22, q23, q24, q25, -⟩ := this
    exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27,
      (hkr 10 (by simp)).trans q10, (hkr 11 (by simp)).trans q11, (hkr 12 (by simp)).trans q12,
      (hkr 13 (by simp)).trans q13, (hkr 19 (by simp)).trans q19, (hkr 22 (by simp)).trans q22,
      (hkr 23 (by simp)).trans q23, (hkr 24 (by simp)).trans q24, (hkr 25 (by simp)).trans q25,
      g14, g15, g16, trivial⟩
  rw [regsAre_append] at hR'
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ip4F_iff.mpr ⟨g, D, s, a, b, c, d, 0, hpre, he, hst.1, hlv, hip, hsl',
      ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, hsI.keep hst.2, hd2, by decide⟩, hR'.1, hR'.2⟩
  · simp only [bI4]
    have t : rg m' 14 - rg m' 16 = 104 := by
      unfold rg; rw [g14, g16, ipk_toNat hpre (e := c - 1 - d) (by omega) (by decide)]
      rw [show ip m (c - d) = ptr m + w (104 * (c - d) + 0) by simp [ip],
        ip_toNat' hpre (e := c - d) (by omega)]
      omega
    rw [q, q', t, rg_of ((hkr 11 (by simp)).trans r11) (by omega),
      rg_of ((hkr 12 (by simp)).trans r12) (by omega), rg_of r11 (by omega), rg_of r12 (by omega)]
    omega

/-! ## `B10553+0x5a64`: the third reversal's byte loop -/

/-- The facts of the third reversal's byte loop. -/
theorem r3i_facts {m mh : Machine} (hA : (ip4F addr% B10553 + 0x5a64 .r3i).A m mh) :
    ∃ g D s a b c d k Gs Gi, Pre cfg m ∧ Common cfg m mh ∧ LvOk m g D ∧ Ip4Ok m g D s ∧
      SlotsAre mh (frame cfg m) (Ip4.slots m g D s a b .r3i) ∧
      (RdS m D g s Gs Gi a b ∧ 0 < b ∧ Below Gi a (a + b) c ∧ NotBelow m D g Gi a c ∧ a + b ≤ c ∧ c ≤ iE m D g) ∧
      ItIs m mh (revAt a (c - a) d k (rev (a + b) (c - (a + b)) (rev a b Gi))) ∧ 2 * d + 2 ≤ c - a ∧ k < 104 ∧
      RegsAre mh (pwBase m) ∧ RegsAre mh (Ip4.regs m g D s a b c d k .r3i) := by
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, Gi, hro, hsI, hd2, hk⟩ := hP
  exact ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hcom, hlv, hip, hsl, hro, hsI, hd2, hk, hb, hr⟩

theorem B10553.leaf_5a64_0 : LeafGoal B10553.plan B10553.plan.cuts[277]! (B10553.plan.leaves addr% B10553 + 0x5a64)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hcom, hlv, hip, hsl, hro, hsI, hd2, hk, hb, hr⟩ := r3i_facts hA
  obtain ⟨hrs, hb0, hbl, hnb, habc, hcE⟩ := hro
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hF := hrs.2.2
  have r24 : mh.reg (Fin.ofNat 32 24) = w c := regsAre_get hr (by simp [Ip4.regs])
  have r14 : mh.reg (Fin.ofNat 32 14) = ip m (c - d) := regsAre_get hr (by simp [Ip4.regs])
  have r15 : mh.reg (Fin.ofNat 32 15) = ptr m + w (104 * (a + d) + k) := regsAre_get hr (by simp [Ip4.regs])
  have r16 : mh.reg (Fin.ofNat 32 16) = ptr m + w (104 * (c - 1 - d) + k) := regsAre_get hr (by simp [Ip4.regs])
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, bne_iff_ne, ne_eq, Sym.eval_var] at c1
  have hk1 : k + 1 ≠ 104 := fun h => c1 ((rev_test (lo := 15) (e := c - 1 - d) hpre (by omega) hk r16
    (by rw [show c - 1 - d + 1 = c - d by omega]; exact r14)).mpr h)
  have q := bRt_of hpre hlv hip hsl (by simp) (by omega) r24 (by omega)
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hc', hs', hsl'⟩ := rev_run (lo := 15) (hi := 16) (l0 := a) (L := c - a) (i := d) hpre hcom
    (by omega) hd2 hk hsI (by rw [r15]) (by rw [r16, show a + (c - a - 1 - d) = c - 1 - d by omega])
    hm' rfl rfl hso rfl rfl hsl (by rfl)
  have hkr : ∀ r ∈ [9, 10, 11, 12, 13, 14, 18, 19, 22, 23, 24, 25, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g15 : m'.reg (Fin.ofNat 32 15) = ptr m + w (104 * (a + d) + (k + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 15]; show (Sym.ptr 0 1).eval _ = _; rw [rev_ptr0 r15, Nat.add_assoc]
  have g16 : m'.reg (Fin.ofNat 32 16) = ptr m + w (104 * (c - 1 - d) + (k + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 16]; show (Sym.ptr 1 1).eval _ = _; rw [rev_ptr1 r16, Nat.add_assoc]
  have hR' : RegsAre m' (pwBase m ++ Ip4.regs m g D s a b c d (k + 1) .r3i) := by
    have := hr
    have hb' := hb
    simp only [pwBase, Ip4.regs, RegsAre, List.cons_append, List.nil_append] at this hb' ⊢
    obtain ⟨q9, q18, q27, -⟩ := hb'
    obtain ⟨q10, q11, q12, q13, q19, q22, q23, q24, q25, q14, -, -, -⟩ := this
    exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27,
      (hkr 10 (by simp)).trans q10, (hkr 11 (by simp)).trans q11, (hkr 12 (by simp)).trans q12,
      (hkr 13 (by simp)).trans q13, (hkr 19 (by simp)).trans q19, (hkr 22 (by simp)).trans q22,
      (hkr 23 (by simp)).trans q23, (hkr 24 (by simp)).trans q24, (hkr 25 (by simp)).trans q25,
      (hkr 14 (by simp)).trans q14, g15, g16, trivial⟩
  rw [regsAre_append] at hR'
  have q' := bRt_of hpre hlv hip hsl' (by simp) (by omega) ((hkr 24 (by simp)).trans r24) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ip4F_iff.mpr ⟨g, D, s, a, b, c, d, k + 1, hpre, he, hc', hlv, hip, hsl',
      ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, hs', hd2, by omega⟩, hR'.1, hR'.2⟩
  · simp only [bI4]
    have r11 : mh.reg (Fin.ofNat 32 11) = w d := regsAre_get hr (by simp [Ip4.regs])
    have r12 : mh.reg (Fin.ofNat 32 12) = w ((c - a) / 2) := regsAre_get hr (by simp [Ip4.regs])
    have e14 : rg mh 14 = (ptr m).toNat + 104 * (c - d) := by
      unfold rg; rw [r14, show ip m (c - d) = ptr m + w (104 * (c - d) + 0) by simp [ip],
        ip_toNat' hpre (by omega), Nat.add_zero]
    have e16 : rg mh 16 = (ptr m).toNat + (104 * (c - 1 - d) + k) := by
      unfold rg; rw [r16, ipk_toNat hpre (by omega) (by omega)]
    have e16' : rg m' 16 = (ptr m).toNat + (104 * (c - 1 - d) + (k + 1)) := by
      unfold rg; rw [g16, ipk_toNat hpre (by omega) (by omega)]
    have e14' : rg m' 14 = rg mh 14 := by unfold rg; rw [hkr 14 (by simp)]
    have hm : 104 * (c - d) = 104 * (c - 1 - d) + 104 := by
      rw [show c - d = c - 1 - d + 1 by omega, Nat.mul_add]
    rw [q, q', e14', e14, e16, e16', rg_of ((hkr 11 (by simp)).trans r11) (by omega),
      rg_of ((hkr 12 (by simp)).trans r12) (by omega), rg_of r11 (by omega), rg_of r12 (by omega)]
    omega

theorem B10553.leaf_5a64_1 : LeafGoal B10553.plan B10553.plan.cuts[277]! (B10553.plan.leaves addr% B10553 + 0x5a64)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hcom, hlv, hip, hsl, hro, hsI, hd2, hk, hb, hr⟩ := r3i_facts hA
  obtain ⟨hrs, hb0, hbl, hnb, habc, hcE⟩ := hro
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hF := hrs.2.2
  have r24 : mh.reg (Fin.ofNat 32 24) = w c := regsAre_get hr (by simp [Ip4.regs])
  have r11 : mh.reg (Fin.ofNat 32 11) = w d := regsAre_get hr (by simp [Ip4.regs])
  have r12 : mh.reg (Fin.ofNat 32 12) = w ((c - a) / 2) := regsAre_get hr (by simp [Ip4.regs])
  have r13 : mh.reg (Fin.ofNat 32 13) = ip m (c - 1 - d) := regsAre_get hr (by simp [Ip4.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = ip m (a + d) := regsAre_get hr (by simp [Ip4.regs])
  have r14 : mh.reg (Fin.ofNat 32 14) = ip m (c - d) := regsAre_get hr (by simp [Ip4.regs])
  have r15 : mh.reg (Fin.ofNat 32 15) = ptr m + w (104 * (a + d) + k) := regsAre_get hr (by simp [Ip4.regs])
  have r16 : mh.reg (Fin.ofNat 32 16) = ptr m + w (104 * (c - 1 - d) + k) := regsAre_get hr (by simp [Ip4.regs])
  have v : ∀ i < 32, (Rotate.envI 15 16 mh).vars i = mh.reg (Fin.ofNat 32 i) := Rotate.entryEnv_vars_lt _ _
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, beq_iff_eq, Sym.eval_var] at c1
  have hk3 : k + 1 = 104 := (rev_test (lo := 15) (e := c - 1 - d) hpre (by omega) hk r16
    (by rw [show c - 1 - d + 1 = c - d by omega]; exact r14)).mp c1
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 11 (by decide), v 12 (by decide),
    r11, r12, bne_iff_ne, ne_eq] at c2
  have hd1 : d + 1 ≠ (c - a) / 2 := fun h => c2 (by rw [← h, show BitVec.ofNat 64 1 = w 1 from rfl, w_add])
  have q := bRt_of hpre hlv hip hsl (by simp) (by omega) r24 (by omega)
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hc', hs', hsl'⟩ := rev_run (lo := 15) (hi := 16) (l0 := a) (L := c - a) (i := d) hpre hcom
    (by omega) hd2 hk hsI (by rw [r15]) (by rw [r16, show a + (c - a - 1 - d) = c - 1 - d by omega])
    hm' rfl rfl hso rfl rfl hsl (by rfl)
  have hkr : ∀ r ∈ [9, 10, 12, 18, 22, 23, 24, 25, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g11 : m'.reg (Fin.ofNat 32 11) = w (d + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; show (Sym.bin .add (.var 11) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 11 (by decide), r11]
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]
  have g13 : m'.reg (Fin.ofNat 32 13) = ip m (c - 1 - (d + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 13]; show (Sym.bin .add (.var 13) (.lit 18446744073709551512)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 13 (by decide), r13, ip]
    rw [ip_pred _ (by omega), show c - 1 - d - 1 = c - 1 - (d + 1) by omega]
  have g19 : m'.reg (Fin.ofNat 32 19) = ip m (a + (d + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 19]; show (Sym.bin .add (.var 19) (.lit 104)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 19 (by decide), r19]
    rw [ip_succ, Nat.add_assoc]
  have hs'' : ItIs m m' (revAt a (c - a) (d + 1) 0 (rev (a + b) (c - (a + b)) (rev a b Gi))) := by
    rw [hk3] at hs'; exact Rotate.slice_next (E := cfg.E) hs' hd2
  have hd2' : 2 * (d + 1) + 2 ≤ c - a := by omega
  have hR' : RegsAre m' (pwBase m ++ Ip4.regs m g D s a b c (d + 1) 0 .r3o) := by
    have := hr
    have hb' := hb
    simp only [pwBase, Ip4.regs, RegsAre, List.cons_append, List.nil_append] at this hb' ⊢
    obtain ⟨q9, q18, q27, -⟩ := hb'
    obtain ⟨q10, -, q12, -, -, q22, q23, q24, q25, -⟩ := this
    exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27,
      (hkr 10 (by simp)).trans q10, g11, (hkr 12 (by simp)).trans q12, g13, g19,
      (hkr 22 (by simp)).trans q22, (hkr 23 (by simp)).trans q23,
      (hkr 24 (by simp)).trans q24, (hkr 25 (by simp)).trans q25, trivial⟩
  rw [regsAre_append] at hR'
  have hsl'' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .r3o) := hsl'
  have q' := bRt_of hpre hlv hip hsl'' (by simp) (by omega) ((hkr 24 (by simp)).trans r24) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ip4F_iff.mpr ⟨g, D, s, a, b, c, d + 1, 0, hpre, he, hc', hlv, hip, hsl'',
      ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, hs'', hd2'⟩, hR'.1, hR'.2⟩
  · simp only [bI4]
    have e14 : rg mh 14 = (ptr m).toNat + 104 * (c - d) := by
      unfold rg; rw [r14, show ip m (c - d) = ptr m + w (104 * (c - d) + 0) by simp [ip],
        ip_toNat' hpre (by omega), Nat.add_zero]
    have e16 : rg mh 16 = (ptr m).toNat + (104 * (c - 1 - d) + k) := by
      unfold rg; rw [r16, ipk_toNat hpre (by omega) (by omega)]
    have hm : 104 * (c - d) = 104 * (c - 1 - d) + 104 := by
      rw [show c - d = c - 1 - d + 1 by omega, Nat.mul_add]
    rw [q, q', e14, e16, rg_of g11 (by omega), rg_of ((hkr 12 (by simp)).trans r12) (by omega),
      rg_of r11 (by omega), rg_of r12 (by omega)]
    omega

theorem B10553.leaf_5a64_2 : LeafGoal B10553.plan B10553.plan.cuts[277]! (B10553.plan.leaves addr% B10553 + 0x5a64)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hcom, hlv, hip, hsl, hro, hsI, hd2, hk, hb, hr⟩ := r3i_facts hA
  obtain ⟨hrs, hb0, hbl, hnb, habc, hcE⟩ := hro
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hF := hrs.2.2
  have r22 : mh.reg (Fin.ofNat 32 22) = w (a + b) := regsAre_get hr (by simp [Ip4.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w a := regsAre_get hr (by simp [Ip4.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w c := regsAre_get hr (by simp [Ip4.regs])
  have r25 : mh.reg (Fin.ofNat 32 25) = pm m := regsAre_get hr (by simp [Ip4.regs])
  have r11 : mh.reg (Fin.ofNat 32 11) = w d := regsAre_get hr (by simp [Ip4.regs])
  have r12 : mh.reg (Fin.ofNat 32 12) = w ((c - a) / 2) := regsAre_get hr (by simp [Ip4.regs])
  have r14 : mh.reg (Fin.ofNat 32 14) = ip m (c - d) := regsAre_get hr (by simp [Ip4.regs])
  have r15 : mh.reg (Fin.ofNat 32 15) = ptr m + w (104 * (a + d) + k) := regsAre_get hr (by simp [Ip4.regs])
  have r16 : mh.reg (Fin.ofNat 32 16) = ptr m + w (104 * (c - 1 - d) + k) := regsAre_get hr (by simp [Ip4.regs])
  have v : ∀ i < 32, (Rotate.envI 15 16 mh).vars i = mh.reg (Fin.ofNat 32 i) := Rotate.entryEnv_vars_lt _ _
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, beq_iff_eq, Sym.eval_var] at c1
  have hk3 : k + 1 = 104 := (rev_test (lo := 15) (e := c - 1 - d) hpre (by omega) hk r16
    (by rw [show c - 1 - d + 1 = c - d by omega]; exact r14)).mp c1
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 11 (by decide), v 12 (by decide),
    r11, r12, beq_iff_eq] at c2
  have hd1 : d + 1 = (c - a) / 2 := w_add_eq (y := 1) c2 (by omega) (by decide) (by omega)
  have q := bRt_of hpre hlv hip hsl (by simp) (by omega) r24 (by omega)
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hc', hs', hsl'⟩ := rev_run (lo := 15) (hi := 16) (l0 := a) (L := c - a) (i := d) hpre hcom
    (by omega) hd2 hk hsI (by rw [r15]) (by rw [r16, show a + (c - a - 1 - d) = c - 1 - d by omega])
    hm' rfl rfl hso rfl rfl hsl (by rfl)
  have hkr : ∀ r ∈ [9, 18, 22, 23, 24, 25, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have hs'' : ItIs m m' (rdRot a b c Gi) := by
    rw [hk3] at hs'; exact Rotate.slice_end (E := cfg.E) hs' hd2 hd1
  have hsl'' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .rn) := hsl'
  have q' := bRt_of hpre hlv hip hsl'' (by simp) (by omega) ((hkr 24 (by simp)).trans r24) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, a, b, c, d, 0, hpre, he, hc', hlv, hip, hsl'',
      ⟨Gs, rdRot a b c Gi, rdS_step hrs hb0 hbl hnb habc hcE, hs'', hb0, habc, hcE⟩, ?_, ?_⟩
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨q9, q18, q27, -⟩ := hb'
      exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27, trivial⟩
    · simp only [Ip4.regs, RegsAre]
      exact ⟨(hkr 22 (by simp)).trans r22, (hkr 23 (by simp)).trans r23, (hkr 24 (by simp)).trans r24,
        (hkr 25 (by simp)).trans r25, trivial⟩
  · simp only [bI4]
    have e14 : rg mh 14 = (ptr m).toNat + 104 * (c - d) := by
      unfold rg; rw [r14, show ip m (c - d) = ptr m + w (104 * (c - d) + 0) by simp [ip],
        ip_toNat' hpre (by omega), Nat.add_zero]
    have e16 : rg mh 16 = (ptr m).toNat + (104 * (c - 1 - d) + k) := by
      unfold rg; rw [r16, ipk_toNat hpre (by omega) (by omega)]
    have hm : 104 * (c - d) = 104 * (c - 1 - d) + 104 := by
      rw [show c - d = c - 1 - d + 1 by omega, Nat.mul_add]
    rw [q, q', e14, e16, rg_of r11 (by omega), rg_of r12 (by omega)]
    omega

end ZesuExec.Fn.SortBlock.C10553
