import ZesuExec.Fn.SortBlock.C10553.Ip4LeavesC

/-!
# `sort.block.block__anon_10553`: `findFirstForward`'s skip loop (S28)

`B10553+0x589c`: `lt(items[c + skip - 1], value)` → `B10553+0x58c0`: below → the next round (`lt_mono`)
or the binary search on `[c + skip, E)` or `idx = E`; not below → the binary search on
`[c, c + skip)` (`nlt_mono`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Inv)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

/-- The registers of the search phases, read off. -/
theorem srch_regs {m mh : Machine} {g D s a b c d k : Nat} {ph : Ip4}
    (hph : ph = .fs ∨ ph = .fr ∨ ph = .bn ∨ ph = .bnr)
    (hr : RegsAre mh (Ip4.regs m g D s a b c d k ph)) :
    mh.reg (Fin.ofNat 32 19) = ip m a ∧ mh.reg (Fin.ofNat 32 21) = w b ∧
      mh.reg (Fin.ofNat 32 22) = w (a + b) ∧ mh.reg (Fin.ofNat 32 23) = w a ∧
      mh.reg (Fin.ofNat 32 24) = w c ∧ mh.reg (Fin.ofNat 32 25) = w d := by
  rcases hph with rfl | rfl | rfl | rfl <;>
    exact ⟨regsAre_get hr (by simp [Ip4.regs]), regsAre_get hr (by simp [Ip4.regs]),
      regsAre_get hr (by simp [Ip4.regs]), regsAre_get hr (by simp [Ip4.regs]),
      regsAre_get hr (by simp [Ip4.regs]), regsAre_get hr (by simp [Ip4.regs])⟩

/-! ## `B10553+0x589c`: the skip loop's comparison -/

theorem B10553.leaf_589c_0 : LeafGoal B10553.plan B10553.plan.cuts[263]! (B10553.plan.leaves addr% B10553 + 0x589c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, Gi, hrs, hsI, hb0, hV, hbl, habc, hd1, hcd⟩ := hP
  obtain ⟨hrd, hat, hF⟩ := hrs
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  obtain ⟨r19, r21, r22, r23, r24, r25⟩ := srch_regs (Or.inl rfl) hr
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hBR := bBR_of hsl hpre hlv hip
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : ItIs m m' Gi := hsI.keep hst.2
  have hV' := val_keepF hm' (by decide) (by rfl) hcom hpre hV
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have s416 : (Sym.init 0 416 8).eval (envF cfg m mh) = pm m :=
    slot_init hsl (by simp [Ip4.slots, ip4Base, lvSlots])
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x58c0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ip m (c + d - 1) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .add (.init 0 416 8) (.bin .mul (.bin .add (.var 24) (.var 25)) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, s416, v 24 (by decide), v 25 (by decide),
      v 27 (by decide), r24, r25, r27, w_add, pm, ip]
    exact pm_mul _ (by omega)
  have g11 : m'.reg 11 = vbase m := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.ptr 0 54272).eval _ = _
    simp [Sym.eval, envF, entryEnv, Env.base, vbase]
  have g26 : m'.reg (Fin.ofNat 32 26) = w (c + d) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 26]
    show (Sym.bin .add (.var 24) (.var 25)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 24 (by decide), v 25 (by decide), r24, r25, w_add]
  have hkr : ∀ r ∈ [9, 18, 19, 20, 21, 22, 23, 24, 25, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have hR' : RegsAre m' (pwBase m ++ Ip4.regs m g D s a b c d k .fr) := by
    have := hr
    have hb' := hb
    simp only [pwBase, Ip4.regs, RegsAre, List.cons_append, List.nil_append] at this hb' ⊢
    obtain ⟨q9, q18, q27, -⟩ := hb'
    obtain ⟨q19, q20, q21, q22, q23, q24, q25, -⟩ := this
    exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27,
      (hkr 19 (by simp)).trans q19, (hkr 20 (by simp)).trans q20, (hkr 21 (by simp)).trans q21,
      (hkr 22 (by simp)).trans q22, (hkr 23 (by simp)).trans q23, (hkr 24 (by simp)).trans q24,
      (hkr 25 (by simp)).trans q25, g26, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callV_pre hpre hst.1 hs' (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := callV_post hpre hst.1 hs' (e := c + d - 1) (by omega) hV' g10 g11 hpost
  · rw [hq'.2.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hR'' := regsW_call hq'.2.2.2.2.2 rfl hR'
    rw [regsAre_append] at hR''
    exact ip4F_iff.mpr ⟨g, D, s, a, b, c, d, k, hpre,
      by rw [hq'.2.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hq'.1, hlv, hip, slotsW_call hpre hst.1 hpost hsl' rfl,
      ⟨Gs, Gi, ⟨hrd, hat, hF⟩, hq'.2.1, hb0, hq'.2.2.1, hbl, habc, hd1, hcd, hq'.2.2.2.1⟩, hR''.1, hR''.2⟩
  · have hsl'' := slotsW_call hpre hst.1 hpost hsl' rfl
    have hBR'' := bBR_of (ph := .fr) (a := a) (b := b) hsl'' hpre hlv hip
    have hR'' := regsW_call hq'.2.2.2.2.2 rfl hR'
    simp only [bI4, bSr4, ltC, BaLessThan.bound]
    have p22 : m''.reg (Fin.ofNat 32 22) = w (a + b) := regsAre_get hR'' (by simp [Ip4.regs])
    have p24 : m''.reg (Fin.ofNat 32 24) = w c := regsAre_get hR'' (by simp [Ip4.regs])
    have p25 : m''.reg (Fin.ofNat 32 25) = w d := regsAre_get hR'' (by simp [Ip4.regs])
    have hle : a + b ≤ iE m D g := hat.2.2
    rw [hBR''.1, hBR.1, sl_of hsl'' (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hsl'' (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64),
      sl_of hsl (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hsl (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64),
      rg_of p22 (by omega), rg_of p24 (by omega), rg_of p25 (by omega), rg_of r22 (by omega),
      rg_of r24 (by omega), rg_of r25 (by omega)]
    omega

/-! ## The search's model -/

section
variable {m : Machine} {g D s a b : Nat} {Gs Gi : Nat → Nat → Byte}

/-- The rows of `[be, E)` sorted. -/
theorem rd_sorted (hat : RdAt cfg (sS m D) (sR m D) D g (iF4 m D g s) Gs Gi a b) :
    MergeInPlace.Sorted cfg.key (rowsAt cfg.E Gi (a + b) (iE m D g - (a + b))) := rdAt_rest hat

/-- A row below the value: every row of `[be, x]` is. -/
theorem below_ext (hat : RdAt cfg (sS m D) (sR m D) D g (iF4 m D g s) Gs Gi a b) {c x : Nat}
    (hb : Below Gi a (a + b) c) (hcx : c ≤ x + 1) (hx : a + b ≤ x) (hxE : x < iE m D g)
    (hlt : ltR Gi x a = true) : Below Gi a (a + b) (x + 1) := by
  intro e h1 h2
  rcases Nat.lt_or_ge e c with h | h
  · exact hb e h1 h
  · exact lt_mono (rd_sorted hat) h1 (show e ≤ x by omega) (by omega) hlt

/-- A row not below the value: no row from it on is. -/
theorem notbelow_of (hat : RdAt cfg (sS m D) (sR m D) D g (iF4 m D g s) Gs Gi a b) {x : Nat}
    (hx : a + b ≤ x) (hlt : ltR Gi x a = false) : NotBelow m D g Gi a x := by
  intro e h1 h2
  exact nlt_mono (rd_sorted hat) hx h1 (by omega) hlt

end

theorem log2_lt26 {n : Nat} (h : n < 2 ^ 26) : Nat.log2 n < 26 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · exact (Nat.log2_lt (by omega)).2 h

theorem div_pred {x d : Nat} (hd : 1 ≤ d) (hx : d ≤ x) : (x - d) / d + 1 = x / d := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + d := ⟨x - d, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_div_right _ (by omega)]

/-- The facts at `B10553+0x58c0`. -/
theorem fr_facts {m mh : Machine} (hA : (ip4F addr% B10553 + 0x58c0 .fr).A m mh) :
    ∃ g D s a b c d k Gs Gi, Pre cfg m ∧ Common cfg m mh ∧ LvOk m g D ∧ Ip4Ok m g D s ∧
      SlotsAre mh (frame cfg m) (Ip4.slots m g D s a b .fr) ∧ RdS m D g s Gs Gi a b ∧ ItIs m mh Gi ∧ 0 < b ∧
      ValIs m mh Gi a ∧ Below Gi a (a + b) c ∧ a + b ≤ c ∧ 1 ≤ d ∧ c + d ≤ iE m D g ∧
      mh.reg 10 = BaLessThan.res (ltR Gi (c + d - 1) a) ∧ RegsAre mh (pwBase m) ∧
      RegsAre mh (Ip4.regs m g D s a b c d k .fr) ∧ mh.reg (Fin.ofNat 32 20) = w (iE m D g - d) ∧
      mh.reg (Fin.ofNat 32 26) = w (c + d) := by
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, Gi, hrs, hsI, hb0, hV, hbl, habc, hd1, hcd, h10⟩ := hP
  exact ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hcom, hlv, hip, hsl, hrs, hsI, hb0, hV, hbl, habc, hd1, hcd, h10,
    hb, hr, regsAre_get hr (by simp [Ip4.regs]), regsAre_get hr (by simp [Ip4.regs])⟩

/-! ## `B10553+0x58c0` -/

theorem B10553.leaf_58c0_0 : LeafGoal B10553.plan B10553.plan.cuts[264]! (B10553.plan.leaves addr% B10553 + 0x58c0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hcom, hlv, hip, hsl, ⟨hrd, hat, hF⟩, hsI, hb0, hV, hbl, habc, hd1,
    hcd, h10, hb, hr, r20, r26⟩ := fr_facts hA
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hle : a + b ≤ iE m D g := hat.2.2
  obtain ⟨r19, r21, r22, r23, r24, r25⟩ := srch_regs (Or.inr (Or.inl rfl)) hr
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hBR := bBR_of hsl hpre hlv hip
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .bn) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hBR' := bBR_of hsl' hpre hlv hip
  have hkr : ∀ r ∈ [9, 18, 19, 21, 22, 23, 24, 25, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, a, b, c, d, k, hpre, he, hst.1, hlv, hip, hsl',
      ⟨Gs, Gi, ⟨hrd, hat, hF⟩, hsI.keep hst.2, hb0, val_keepF hm' (by decide) (by rfl) hcom hpre hV, hbl,
        fun e h1 h2 => notbelow_of hat (x := c + d - 1) (by omega) hlt e (by omega) h2, habc, hd1, hcd⟩, ?_, ?_⟩
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨q9, q18, q27, -⟩ := hb'
      exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27, trivial⟩
    · simp only [Ip4.regs, RegsAre]
      exact ⟨(hkr 19 (by simp)).trans r19, (hkr 21 (by simp)).trans r21, (hkr 22 (by simp)).trans r22,
        (hkr 23 (by simp)).trans r23, (hkr 24 (by simp)).trans r24, (hkr 25 (by simp)).trans r25, trivial⟩
  · simp only [bI4, bSr4]
    rw [hBR'.1, hBR.1, sl_of hsl' (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hsl' (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64),
      sl_of hsl (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hsl (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64),
      rg_of ((hkr 22 (by simp)).trans r22) (by omega), rg_of ((hkr 25 (by simp)).trans r25) (by omega),
      rg_of r22 (by omega), rg_of r24 (by omega), rg_of r25 (by omega)]
    have := log2_lt26 (show d < 2 ^ 26 by omega)
    omega

theorem B10553.leaf_58c0_1 : LeafGoal B10553.plan B10553.plan.cuts[264]! (B10553.plan.leaves addr% B10553 + 0x58c0)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hcom, hlv, hip, hsl, ⟨hrd, hat, hF⟩, hsI, hb0, hV, hbl, habc, hd1,
    hcd, h10, hb, hr, r20, r26⟩ := fr_facts hA
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hle : a + b ≤ iE m D g := hat.2.2
  obtain ⟨r19, r21, r22, r23, r24, r25⟩ := srch_regs (Or.inr (Or.inl rfl)) hr
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_var, v 26 (by decide), v 20 (by decide), r26, r20] at c2
  rw [w_ult (by omega) (by omega)] at c2
  simp only [decide_eq_true_eq] at c2
  have hBR := bBR_of hsl hpre hlv hip
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .fs) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hBR' := bBR_of hsl' hpre hlv hip
  have hkr : ∀ r ∈ [9, 18, 19, 20, 21, 22, 23, 25, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g24 : m'.reg (Fin.ofNat 32 24) = w (c + d) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 24]; show (Sym.var 26).eval _ = _; rw [Sym.eval_var, v 26 (by decide), r26]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, a, b, c + d, d, k, hpre, he, hst.1, hlv, hip, hsl',
      ⟨Gs, Gi, ⟨hrd, hat, hF⟩, hsI.keep hst.2, hb0, val_keepF hm' (by decide) (by rfl) hcom hpre hV,
        by have := below_ext hat (x := c + d - 1) hbl (by omega) (by omega) (by omega) hlt
           rwa [show c + d - 1 + 1 = c + d by omega] at this,
        by omega, hd1, by omega⟩, ?_, ?_⟩
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨q9, q18, q27, -⟩ := hb'
      exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27, trivial⟩
    · simp only [Ip4.regs, RegsAre]
      exact ⟨(hkr 19 (by simp)).trans r19, (hkr 20 (by simp)).trans r20, (hkr 21 (by simp)).trans r21,
        (hkr 22 (by simp)).trans r22, (hkr 23 (by simp)).trans r23, g24, (hkr 25 (by simp)).trans r25, trivial⟩
  · simp only [bI4, bSr4]
    rw [hBR'.1, hBR.1, sl_of hsl' (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hsl' (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64),
      sl_of hsl (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hsl (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64),
      rg_of ((hkr 22 (by simp)).trans r22) (by omega), rg_of ((hkr 25 (by simp)).trans r25) (by omega),
      rg_of g24 (by omega), rg_of r22 (by omega), rg_of r24 (by omega), rg_of r25 (by omega)]
    have hdp := div_pred hd1 (show d ≤ iE m D g - c by omega)
    rw [show iE m D g - c - d = iE m D g - (c + d) by omega] at hdp
    omega

theorem B10553.leaf_58c0_2 : LeafGoal B10553.plan B10553.plan.cuts[264]! (B10553.plan.leaves addr% B10553 + 0x58c0)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hcom, hlv, hip, hsl, ⟨hrd, hat, hF⟩, hsI, hb0, hV, hbl, habc, hd1,
    hcd, h10, hb, hr, r20, r26⟩ := fr_facts hA
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hle : a + b ≤ iE m D g := hat.2.2
  obtain ⟨r19, r21, r22, r23, r24, r25⟩ := srch_regs (Or.inr (Or.inl rfl)) hr
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s400 : (Sym.init 0 400 8).eval (envF cfg m mh) = w (iE m D g) := slot_init hsl (by simp [Ip4.slots])
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, Sym.eval_var, v 26 (by decide), r26, s400] at c3
  rw [w_ult (by omega) (by omega)] at c3
  simp only [decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, Nat.not_lt] at c3
  have hcdE : c + d = iE m D g := by omega
  have hBR := bBR_of hsl hpre hlv hip
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .ro) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hBR' := bBR_of hsl' hpre hlv hip
  have hkr : ∀ r ∈ [9, 18, 19, 21, 22, 23, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g24 : m'.reg (Fin.ofNat 32 24) = w (iE m D g) := by rw [ZesuExec.Fn.Rotate.reg_at hm' 24]; exact s400
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, a, b, iE m D g, d, k, hpre, he, hst.1, hlv, hip, hsl',
      ⟨Gs, Gi, ⟨⟨hrd, hat, hF⟩, hb0,
        by have := below_ext hat (x := c + d - 1) hbl (by omega) (by omega) (by omega) hlt
           rwa [show c + d - 1 + 1 = iE m D g by omega] at this,
        fun e h1 h2 => by omega, hle, Nat.le_refl _⟩, hsI.keep hst.2⟩, ?_, ?_⟩
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨q9, q18, q27, -⟩ := hb'
      exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27, trivial⟩
    · simp only [Ip4.regs, RegsAre]
      exact ⟨(hkr 19 (by simp)).trans r19, (hkr 21 (by simp)).trans r21, (hkr 22 (by simp)).trans r22,
        (hkr 23 (by simp)).trans r23, g24, trivial⟩
  · simp only [bI4, bSr4, bRt, h2, h3]
    rw [hBR'.1, hBR.1, sl_of hsl' (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hsl' (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64),
      sl_of hsl (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hsl (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64),
      rg_of ((hkr 22 (by simp)).trans r22) (by omega), rg_of ((hkr 23 (by simp)).trans r23) (by omega),
      rg_of g24 (by omega), rg_of r22 (by omega)]
    omega

theorem B10553.leaf_58c0_3 : LeafGoal B10553.plan B10553.plan.cuts[264]! (B10553.plan.leaves addr% B10553 + 0x58c0)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hcom, hlv, hip, hsl, ⟨hrd, hat, hF⟩, hsI, hb0, hV, hbl, habc, hd1,
    hcd, h10, hb, hr, r20, r26⟩ := fr_facts hA
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hle : a + b ≤ iE m D g := hat.2.2
  obtain ⟨r19, r21, r22, r23, r24, r25⟩ := srch_regs (Or.inr (Or.inl rfl)) hr
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s400 : (Sym.init 0 400 8).eval (envF cfg m mh) = w (iE m D g) := slot_init hsl (by simp [Ip4.slots])
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, Sym.eval_var, v 26 (by decide), r26, s400] at c3
  rw [w_ult (by omega) (by omega)] at c3
  simp only [decide_eq_true_eq] at c3
  have hBR := bBR_of hsl hpre hlv hip
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .bn) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hBR' := bBR_of hsl' hpre hlv hip
  have hkr : ∀ r ∈ [9, 18, 19, 21, 22, 23, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g24 : m'.reg (Fin.ofNat 32 24) = w (c + d) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 24]; show (Sym.var 26).eval _ = _; rw [Sym.eval_var, v 26 (by decide), r26]
  have g25 : m'.reg (Fin.ofNat 32 25) = w (iE m D g - (c + d)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 25]
    show (Sym.bin .sub (.init 0 400 8) (.var 26)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, s400, v 26 (by decide), r26]
    exact w_sub (by omega) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, a, b, c + d, iE m D g - (c + d), k, hpre, he, hst.1, hlv, hip, hsl',
      ⟨Gs, Gi, ⟨hrd, hat, hF⟩, hsI.keep hst.2, hb0, val_keepF hm' (by decide) (by rfl) hcom hpre hV,
        by have := below_ext hat (x := c + d - 1) hbl (by omega) (by omega) (by omega) hlt
           rwa [show c + d - 1 + 1 = c + d by omega] at this,
        fun e h1 h2 => by omega, by omega, by omega, by omega⟩, ?_, ?_⟩
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨q9, q18, q27, -⟩ := hb'
      exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27, trivial⟩
    · simp only [Ip4.regs, RegsAre]
      exact ⟨(hkr 19 (by simp)).trans r19, (hkr 21 (by simp)).trans r21, (hkr 22 (by simp)).trans r22,
        (hkr 23 (by simp)).trans r23, g24, g25, trivial⟩
  · simp only [bI4, bSr4]
    rw [hBR'.1, hBR.1, sl_of hsl' (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hsl' (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64),
      sl_of hsl (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hsl (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64),
      rg_of ((hkr 22 (by simp)).trans r22) (by omega), rg_of g25 (by omega), rg_of r22 (by omega)]
    have := log2_lt26 (show iE m D g - (c + d) < 2 ^ 26 by omega)
    omega

end ZesuExec.Fn.SortBlock.C10553
