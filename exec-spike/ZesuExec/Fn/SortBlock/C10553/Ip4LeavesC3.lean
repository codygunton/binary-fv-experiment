import ZesuExec.Fn.SortBlock.C10553.Ip4LeavesC2

/-!
# `sort.block.block__anon_10553`: the binary searches of `findFirstForward` (S28)

Two copies of `binaryFirst` (`B10553+0x58f8`/`B10553+0x5918` on `[c + skip, E)`, `B10553+0x593c`/
`B10553+0x595c` on `[c, c + skip)`): `lt(items[curr + size/2], value)`, then branch-free
`curr += lt ? size - size/2 : 0`, `size = size/2` (`res_mask`); `size = 0` → the rotation.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Inv)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

theorem w_shr1 {d : Nat} (hd : d < 2 ^ 64) : w d >>> ((BitVec.ofNat 64 1).toNat % 64) = w (d / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, w, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hd]; simp; omega

theorem w_and1 {d : Nat} (hd : d < 2 ^ 64) : w d &&& BitVec.ofNat 64 1 = w (d % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  simp only [w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd, show (1 : Nat) % 2 ^ 64 = 1 from rfl,
    Nat.and_one_is_mod]
  omega

theorem res_mask (b : Bool) (x : Word) :
    (BaLessThan.res b <<< ((BitVec.ofNat 64 63).toNat % 64)).sshiftRight ((BitVec.ofNat 64 63).toNat % 64) &&& x =
      if b then x else 0 := by
  cases b
  · simp [BaLessThan.res]
  · simp only [BaLessThan.res, if_true]
    rw [show ((1 : Word) <<< ((BitVec.ofNat 64 63).toNat % 64)).sshiftRight ((BitVec.ofNat 64 63).toNat % 64) =
      BitVec.allOnes 64 by decide, BitVec.allOnes_and]

/-- Below the value up to `idx`: also up to any smaller `idx'`. -/
theorem below_mono {Gi : Nat → Nat → Byte} {a be idx idx' : Nat} (h : Below Gi a be idx) (hi : idx' ≤ idx) :
    Below Gi a be idx' := fun e h1 h2 => h e h1 (by omega)

/-- Not below from `idx`: also from any larger `idx'`. -/
theorem notbelow_mono {m : Machine} {D g : Nat} {Gi : Nat → Nat → Byte} {a idx idx' : Nat}
    (h : NotBelow m D g Gi a idx) (hi : idx ≤ idx') : NotBelow m D g Gi a idx' := fun e h1 h2 => h e (by omega) h2

/-- The facts of a binary search head. -/
theorem bn_facts {m mh : Machine} {pc : Nat} (hA : (ip4F pc .bn).A m mh) :
    ∃ g D s a b c d k Gs Gi, Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧ LvOk m g D ∧ Ip4Ok m g D s ∧
      SlotsAre mh (frame cfg m) (Ip4.slots m g D s a b .bn) ∧ RdS m D g s Gs Gi a b ∧ ItIs m mh Gi ∧ 0 < b ∧
      ValIs m mh Gi a ∧ Below Gi a (a + b) c ∧ NotBelow m D g Gi a (c + d) ∧ a + b ≤ c ∧ 1 ≤ d ∧
      c + d ≤ iE m D g ∧ RegsAre mh (pwBase m) ∧ RegsAre mh (Ip4.regs m g D s a b c d k .bn) := by
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, Gi, hrs, hsI, hb0, hV, hbl, hnb, habc, hd1, hcd⟩ := hP
  exact ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hpc, hcom, hlv, hip, hsl, hrs, hsI, hb0, hV, hbl, hnb, habc, hd1,
    hcd, hb, hr⟩

/-- The facts after a binary search's comparison. -/
theorem bnr_facts {m mh : Machine} {pc : Nat} (hA : (ip4F pc .bnr).A m mh) :
    ∃ g D s a b c d k Gs Gi, Pre cfg m ∧ Common cfg m mh ∧ LvOk m g D ∧ Ip4Ok m g D s ∧
      SlotsAre mh (frame cfg m) (Ip4.slots m g D s a b .bnr) ∧ RdS m D g s Gs Gi a b ∧ ItIs m mh Gi ∧ 0 < b ∧
      ValIs m mh Gi a ∧ Below Gi a (a + b) c ∧ NotBelow m D g Gi a (c + d) ∧ a + b ≤ c ∧ 1 ≤ d ∧
      c + d ≤ iE m D g ∧ mh.reg 10 = BaLessThan.res (ltR Gi (c + d / 2) a) ∧ RegsAre mh (pwBase m) ∧
      RegsAre mh (Ip4.regs m g D s a b c d k .bnr) ∧ mh.reg (Fin.ofNat 32 20) = w (d / 2) := by
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, Gi, hrs, hsI, hb0, hV, hbl, hnb, habc, hd1, hcd, h10⟩ := hP
  exact ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hcom, hlv, hip, hsl, hrs, hsI, hb0, hV, hbl, hnb, habc, hd1,
    hcd, h10, hb, hr, regsAre_get hr (by simp [Ip4.regs])⟩

/-- `lt(items[curr + size/2], value)`. -/
theorem B10553.leaf_58f8_0 : LeafGoal B10553.plan B10553.plan.cuts[265]! (B10553.plan.leaves addr% B10553 + 0x58f8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hpc, hcom, hlv, hip, hsl, ⟨hrd, hat, hF⟩, hsI, hb0, hV, hbl, hnb,
    habc, hd1, hcd, hb, hr⟩ := bn_facts hA
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hle : a + b ≤ iE m D g := hat.2.2
  obtain ⟨r19, r21, r22, r23, r24, r25⟩ := srch_regs (Or.inr (Or.inr (Or.inl rfl))) hr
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
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x5918 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ip m (c + d / 2) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .add (.bin .add (.var 9) (.bin .mul (.var 24) (.var 27)))
      (.bin .mul (.bin .srl (.var 25) (.lit 1)) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 9 (by decide), v 24 (by decide),
      v 25 (by decide), v 27 (by decide), r9, r24, r25, r27, w_shr1 (show d < 2 ^ 64 by omega), ptr_mul, ip]
    simp only [BitVec.add_zero, show ptr m + w 0 = ptr m by simp, add_w_add, Nat.mul_add]
  have g11 : m'.reg 11 = vbase m := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.ptr 0 54272).eval _ = _
    simp [Sym.eval, envF, entryEnv, Env.base, vbase]
  have g20 : m'.reg (Fin.ofNat 32 20) = w (d / 2) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 20]
    show (Sym.bin .srl (.var 25) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 25 (by decide), r25]
    exact w_shr1 (by omega)
  have hkr : ∀ r ∈ [9, 18, 19, 21, 22, 23, 24, 25, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have hR' : RegsAre m' (pwBase m ++ Ip4.regs m g D s a b c d k .bnr) := by
    simp only [pwBase, Ip4.regs, RegsAre, List.cons_append, List.nil_append]
    exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27,
      (hkr 19 (by simp)).trans r19, g20, (hkr 21 (by simp)).trans r21, (hkr 22 (by simp)).trans r22,
      (hkr 23 (by simp)).trans r23, (hkr 24 (by simp)).trans r24, (hkr 25 (by simp)).trans r25, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callV_pre hpre hst.1 hs' (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := callV_post hpre hst.1 hs' (e := c + d / 2) (by omega) hV' g10 g11 hpost
  · rw [hq'.2.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hR'' := regsW_call hq'.2.2.2.2.2 rfl hR'
    rw [regsAre_append] at hR''
    exact ip4F_iff.mpr ⟨g, D, s, a, b, c, d, k, hpre,
      by rw [hq'.2.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hq'.1, hlv, hip, slotsW_call hpre hst.1 hpost hsl' rfl,
      ⟨Gs, Gi, ⟨hrd, hat, hF⟩, hq'.2.1, hb0, hq'.2.2.1, hbl, hnb, habc, hd1, hcd, hq'.2.2.2.1⟩, hR''.1, hR''.2⟩
  · have hsl'' := slotsW_call hpre hst.1 hpost hsl' rfl
    have hBR'' := bBR_of (ph := .bnr) (a := a) (b := b) hsl'' hpre hlv hip
    have hR'' := regsW_call hq'.2.2.2.2.2 rfl hR'
    simp only [bI4, bSr4, ltC, BaLessThan.bound]
    have p22 : m''.reg (Fin.ofNat 32 22) = w (a + b) := regsAre_get hR'' (by simp [Ip4.regs])
    have p25 : m''.reg (Fin.ofNat 32 25) = w d := regsAre_get hR'' (by simp [Ip4.regs])
    rw [hBR''.1, hBR.1, sl_of hsl'' (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hsl'' (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64),
      sl_of hsl (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hsl (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64),
      rg_of p22 (by omega), rg_of p25 (by omega), rg_of r22 (by omega), rg_of r25 (by omega)]
    omega

theorem B10553.leaf_593c_0 : LeafGoal B10553.plan B10553.plan.cuts[267]! (B10553.plan.leaves addr% B10553 + 0x593c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hpc, hcom, hlv, hip, hsl, ⟨hrd, hat, hF⟩, hsI, hb0, hV, hbl, hnb,
    habc, hd1, hcd, hb, hr⟩ := bn_facts hA
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hle : a + b ≤ iE m D g := hat.2.2
  obtain ⟨r19, r21, r22, r23, r24, r25⟩ := srch_regs (Or.inr (Or.inr (Or.inl rfl))) hr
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
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x595c := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ip m (c + d / 2) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .add (.bin .add (.var 9) (.bin .mul (.var 24) (.var 27)))
      (.bin .mul (.bin .srl (.var 25) (.lit 1)) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 9 (by decide), v 24 (by decide),
      v 25 (by decide), v 27 (by decide), r9, r24, r25, r27, w_shr1 (show d < 2 ^ 64 by omega), ptr_mul, ip]
    simp only [BitVec.add_zero, show ptr m + w 0 = ptr m by simp, add_w_add, Nat.mul_add]
  have g11 : m'.reg 11 = vbase m := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.ptr 0 54272).eval _ = _
    simp [Sym.eval, envF, entryEnv, Env.base, vbase]
  have g20 : m'.reg (Fin.ofNat 32 20) = w (d / 2) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 20]
    show (Sym.bin .srl (.var 25) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 25 (by decide), r25]
    exact w_shr1 (by omega)
  have hkr : ∀ r ∈ [9, 18, 19, 21, 22, 23, 24, 25, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have hR' : RegsAre m' (pwBase m ++ Ip4.regs m g D s a b c d k .bnr) := by
    simp only [pwBase, Ip4.regs, RegsAre, List.cons_append, List.nil_append]
    exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27,
      (hkr 19 (by simp)).trans r19, g20, (hkr 21 (by simp)).trans r21, (hkr 22 (by simp)).trans r22,
      (hkr 23 (by simp)).trans r23, (hkr 24 (by simp)).trans r24, (hkr 25 (by simp)).trans r25, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callV_pre hpre hst.1 hs' (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := callV_post hpre hst.1 hs' (e := c + d / 2) (by omega) hV' g10 g11 hpost
  · rw [hq'.2.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hR'' := regsW_call hq'.2.2.2.2.2 rfl hR'
    rw [regsAre_append] at hR''
    exact ip4F_iff.mpr ⟨g, D, s, a, b, c, d, k, hpre,
      by rw [hq'.2.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hq'.1, hlv, hip, slotsW_call hpre hst.1 hpost hsl' rfl,
      ⟨Gs, Gi, ⟨hrd, hat, hF⟩, hq'.2.1, hb0, hq'.2.2.1, hbl, hnb, habc, hd1, hcd, hq'.2.2.2.1⟩, hR''.1, hR''.2⟩
  · have hsl'' := slotsW_call hpre hst.1 hpost hsl' rfl
    have hBR'' := bBR_of (ph := .bnr) (a := a) (b := b) hsl'' hpre hlv hip
    have hR'' := regsW_call hq'.2.2.2.2.2 rfl hR'
    simp only [bI4, bSr4, ltC, BaLessThan.bound]
    have p22 : m''.reg (Fin.ofNat 32 22) = w (a + b) := regsAre_get hR'' (by simp [Ip4.regs])
    have p25 : m''.reg (Fin.ofNat 32 25) = w d := regsAre_get hR'' (by simp [Ip4.regs])
    rw [hBR''.1, hBR.1, sl_of hsl'' (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hsl'' (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64),
      sl_of hsl (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hsl (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64),
      rg_of p22 (by omega), rg_of p25 (by omega), rg_of r22 (by omega), rg_of r25 (by omega)]
    omega

/-! ## A binary search step -/

section
variable {m : Machine} {g D s a b c d : Nat} {Gs Gi : Nat → Nat → Byte}

/-- The next `curr`. -/
def binC (G : Nat → Nat → Byte) (a c d : Nat) : Nat := if ltR G (c + d / 2) a then c + (d / 2 + d % 2) else c

/-- One step of `binaryFirst` keeps the search's invariant. -/
theorem bin_step (hat : RdAt cfg (sS m D) (sR m D) D g (iF4 m D g s) Gs Gi a b)
    (hbl : Below Gi a (a + b) c) (hnb : NotBelow m D g Gi a (c + d)) (habc : a + b ≤ c) (hd1 : 1 ≤ d)
    (hcd : c + d ≤ iE m D g) :
    Below Gi a (a + b) (binC Gi a c d) ∧ NotBelow m D g Gi a (binC Gi a c d + d / 2) ∧
      a + b ≤ binC Gi a c d ∧ binC Gi a c d + d / 2 ≤ iE m D g := by
  unfold binC
  cases hl : ltR Gi (c + d / 2) a
  · simp only [Bool.false_eq_true, if_false]
    exact ⟨hbl, notbelow_of hat (by omega) hl, habc, by omega⟩
  · simp only [if_true]
    refine ⟨below_mono (below_ext hat (x := c + d / 2) hbl (by omega) (by omega) (by omega) hl) (by omega),
      notbelow_mono hnb (by omega), by omega, by omega⟩

/-- `branchless` update of `curr`. -/
theorem binC_word (G : Nat → Nat → Byte) {a c d : Nat} (h : c + d < 2 ^ 63) :
    ((BaLessThan.res (ltR G (c + d / 2) a) <<< ((BitVec.ofNat 64 63).toNat % 64)).sshiftRight
        ((BitVec.ofNat 64 63).toNat % 64) &&& (w (d / 2) + (w d &&& BitVec.ofNat 64 1))) + w c =
      w (binC G a c d) := by
  rw [w_and1 (by omega), res_mask, binC]
  split
  · rw [w_add, w_add]; congr 1; omega
  · simp

end

/-- The facts after a binary search step's run. -/
theorem bnr_run {m mh m' : Machine} {lS : SState} {g D s a b c d k : Nat} {Gi : Nat → Nat → Byte}
    (hpre : Pre cfg m) (hcom : Common cfg m mh) (hlv : LvOk m g D) (hip : Ip4Ok m g D s)
    (hsl : SlotsAre mh (frame cfg m) (Ip4.slots m g D s a b .bnr)) (hcd : c + d ≤ iE m D g)
    (h10 : mh.reg 10 = BaLessThan.res (ltR Gi (c + d / 2) a)) (hb : RegsAre mh (pwBase m))
    (hr : RegsAre mh (Ip4.regs m g D s a b c d k .bnr)) (hsI : ItIs m mh Gi) {e : Nat} (hV : ValIs m mh Gi e)
    (hm' : Match (envF cfg m mh) lS m') (hso : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m')
    (hchk : lS.regions.length = 1 ∧ noCover lS.mem 0 (savedOffs cfg) = true ∧
      lS.reg 2 = .ptr 0 0 ∧ lS.reg 8 = .ptr 0 cfg.fs)
    (hw : (lS.mem.all fun x => x.r != 0 || decide (x.off + x.n ≤ 424)) = true)
    (hk : (List.all (Ip4.slots m g D s a b .bnr) fun p => keepB lS.mem p.1) = true)
    (hkr : ∀ r ∈ [9, 18, 19, 21, 22, 23, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r))
    (h24 : lS.reg 24 = .bin .add (.bin .and (.bin .sra (.bin .sll (.var 10) (.lit 63)) (.lit 63))
      (.bin .add (.var 20) (.bin .and (.var 25) (.lit 1)))) (.var 24))
    (h25 : lS.reg 25 = .var 20) :
    Common cfg m m' ∧ ItIs m m' Gi ∧ ValIs m m' Gi e ∧ SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .bn) ∧
      RegsAre m' (pwBase m) ∧ m'.reg (Fin.ofNat 32 19) = ip m a ∧ m'.reg (Fin.ofNat 32 21) = w b ∧
      m'.reg (Fin.ofNat 32 22) = w (a + b) ∧ m'.reg (Fin.ofNat 32 23) = w a ∧
      m'.reg (Fin.ofNat 32 24) = w (binC Gi a c d) ∧ m'.reg (Fin.ofNat 32 25) = w (d / 2) := by
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hst := stepF_net hpre hcom hm' hso hchk
  obtain ⟨r19, r21, r22, r23, r24, r25⟩ := srch_regs (Or.inr (Or.inr (Or.inr rfl))) hr
  have r20 : mh.reg (Fin.ofNat 32 20) = w (d / 2) := regsAre_get hr (by simp [Ip4.regs])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨q9, q18, q27, -⟩ := hb'
  refine ⟨hst.1, hsI.keep hst.2, val_keepF hm' (by rw [hchk.1]; decide) hw hcom hpre hV,
    slotsAre_keep hm' (by rw [hchk.1]; decide) hk hsl, ?_, (hkr 19 (by simp)).trans r19,
    (hkr 21 (by simp)).trans r21, (hkr 22 (by simp)).trans r22, (hkr 23 (by simp)).trans r23, ?_, ?_⟩
  · simp only [pwBase, RegsAre]
    exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27, trivial⟩
  · rw [ZesuExec.Fn.Rotate.reg_at hm' 24, h24]
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 20 (by decide),
      v 25 (by decide), v 24 (by decide), r20, r25, r24]
    rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10]
    exact binC_word Gi (a := a) (c := c) (d := d) (by omega)
  · rw [ZesuExec.Fn.Rotate.reg_at hm' 25, h25, Sym.eval_var, v 20 (by decide), r20]

theorem B10553.leaf_5918_0 : LeafGoal B10553.plan B10553.plan.cuts[266]! (B10553.plan.leaves addr% B10553 + 0x5918)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hcom, hlv, hip, hsl, ⟨hrd, hat, hF⟩, hsI, hb0, hV, hbl, hnb,
    habc, hd1, hcd, h10, hb, hr, r20⟩ := bnr_facts hA
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hle : a + b ≤ iE m D g := hat.2.2
  obtain ⟨r19, r21, r22, r23, r24, r25⟩ := srch_regs (Or.inr (Or.inr (Or.inr rfl))) hr
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, v 20 (by decide), r20, bne_iff_ne, ne_eq] at c1
  have hd2 : 1 ≤ d / 2 := by
    rcases Nat.eq_zero_or_pos (d / 2) with h | h
    · exact absurd (by rw [h]) c1
    · exact h
  have hBR := bBR_of hsl hpre hlv hip
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hc', hs', hV', hsl', hb', g19, g21, g22, g23, g24, g25⟩ := bnr_run hpre hcom hlv hip hsl hcd h10 hb hr hsI hV
    hm' hso ⟨rfl, by decide, rfl, rfl⟩ (by rfl) (by rfl)
    (ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)) rfl rfl
  obtain ⟨b1, b2, b3, b4⟩ := bin_step hat hbl hnb habc hd1 hcd
  have hBR' := bBR_of hsl' hpre hlv hip
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, a, b, binC Gi a c d, d / 2, k, hpre, he, hc', hlv, hip, hsl',
      ⟨Gs, Gi, ⟨hrd, hat, hF⟩, hs', hb0, hV', b1, b2, b3, hd2, b4⟩, hb', ?_⟩
    simp only [Ip4.regs, RegsAre]; exact ⟨g19, g21, g22, g23, g24, g25, trivial⟩
  · simp only [bI4, bSr4]
    rw [hBR'.1, hBR.1, sl_of hsl' (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hsl' (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64),
      sl_of hsl (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hsl (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64),
      rg_of g22 (by omega), rg_of g25 (by omega), rg_of r22 (by omega), rg_of r25 (by omega)]
    have := log2_half (show 2 ≤ d by omega)
    omega

theorem B10553.leaf_5918_1 : LeafGoal B10553.plan B10553.plan.cuts[266]! (B10553.plan.leaves addr% B10553 + 0x5918)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hcom, hlv, hip, hsl, ⟨hrd, hat, hF⟩, hsI, hb0, hV, hbl, hnb,
    habc, hd1, hcd, h10, hb, hr, r20⟩ := bnr_facts hA
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hle : a + b ≤ iE m D g := hat.2.2
  obtain ⟨r19, r21, r22, r23, r24, r25⟩ := srch_regs (Or.inr (Or.inr (Or.inr rfl))) hr
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, v 20 (by decide), r20, beq_iff_eq] at c1
  have hd2 : d / 2 = 0 := (w_eq_zero (by omega)).mp c1
  have hBR := bBR_of hsl hpre hlv hip
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hc', hs', hV', hsl', hb', g19, g21, g22, g23, g24, g25⟩ := bnr_run hpre hcom hlv hip hsl hcd h10 hb hr hsI hV
    hm' hso ⟨rfl, by decide, rfl, rfl⟩ (by rfl) (by rfl)
    (ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)) rfl rfl
  obtain ⟨b1, b2, b3, b4⟩ := bin_step hat hbl hnb habc hd1 hcd
  rw [hd2, Nat.add_zero] at b2 b4
  have hsl'' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .ro) := hsl'
  have hBR' := bBR_of hsl'' hpre hlv hip
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, a, b, binC Gi a c d, d, k, hpre, he, hc', hlv, hip, hsl'',
      ⟨Gs, Gi, ⟨⟨hrd, hat, hF⟩, hb0, b1, b2, b3, b4⟩, hs'⟩, hb', ?_⟩
    simp only [Ip4.regs, RegsAre]; exact ⟨g19, g21, g22, g23, g24, trivial⟩
  · simp only [bI4, bSr4, bRt, h2, h3]
    rw [hBR'.1, hBR.1, sl_of hsl'' (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hsl'' (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64),
      sl_of hsl (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hsl (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64),
      rg_of g22 (by omega), rg_of g23 (by omega), rg_of g24 (by omega), rg_of r22 (by omega),
      rg_of r25 (by omega)]
    have := log2_lt26 (show d < 2 ^ 26 by omega)
    omega

theorem B10553.leaf_595c_0 : LeafGoal B10553.plan B10553.plan.cuts[268]! (B10553.plan.leaves addr% B10553 + 0x595c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hcom, hlv, hip, hsl, ⟨hrd, hat, hF⟩, hsI, hb0, hV, hbl, hnb,
    habc, hd1, hcd, h10, hb, hr, r20⟩ := bnr_facts hA
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hle : a + b ≤ iE m D g := hat.2.2
  obtain ⟨r19, r21, r22, r23, r24, r25⟩ := srch_regs (Or.inr (Or.inr (Or.inr rfl))) hr
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, v 20 (by decide), r20, bne_iff_ne, ne_eq] at c1
  have hd2 : 1 ≤ d / 2 := by
    rcases Nat.eq_zero_or_pos (d / 2) with h | h
    · exact absurd (by rw [h]) c1
    · exact h
  have hBR := bBR_of hsl hpre hlv hip
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hc', hs', hV', hsl', hb', g19, g21, g22, g23, g24, g25⟩ := bnr_run hpre hcom hlv hip hsl hcd h10 hb hr hsI hV
    hm' hso ⟨rfl, by decide, rfl, rfl⟩ (by rfl) (by rfl)
    (ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)) rfl rfl
  obtain ⟨b1, b2, b3, b4⟩ := bin_step hat hbl hnb habc hd1 hcd
  have hBR' := bBR_of hsl' hpre hlv hip
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, a, b, binC Gi a c d, d / 2, k, hpre, he, hc', hlv, hip, hsl',
      ⟨Gs, Gi, ⟨hrd, hat, hF⟩, hs', hb0, hV', b1, b2, b3, hd2, b4⟩, hb', ?_⟩
    simp only [Ip4.regs, RegsAre]; exact ⟨g19, g21, g22, g23, g24, g25, trivial⟩
  · simp only [bI4, bSr4]
    rw [hBR'.1, hBR.1, sl_of hsl' (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hsl' (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64),
      sl_of hsl (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hsl (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64),
      rg_of g22 (by omega), rg_of g25 (by omega), rg_of r22 (by omega), rg_of r25 (by omega)]
    have := log2_half (show 2 ≤ d by omega)
    omega

theorem B10553.leaf_595c_1 : LeafGoal B10553.plan B10553.plan.cuts[268]! (B10553.plan.leaves addr% B10553 + 0x595c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hcom, hlv, hip, hsl, ⟨hrd, hat, hF⟩, hsI, hb0, hV, hbl, hnb,
    habc, hd1, hcd, h10, hb, hr, r20⟩ := bnr_facts hA
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hle : a + b ≤ iE m D g := hat.2.2
  obtain ⟨r19, r21, r22, r23, r24, r25⟩ := srch_regs (Or.inr (Or.inr (Or.inr rfl))) hr
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, v 20 (by decide), r20, beq_iff_eq] at c1
  have hd2 : d / 2 = 0 := (w_eq_zero (by omega)).mp c1
  have hBR := bBR_of hsl hpre hlv hip
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hc', hs', hV', hsl', hb', g19, g21, g22, g23, g24, g25⟩ := bnr_run hpre hcom hlv hip hsl hcd h10 hb hr hsI hV
    hm' hso ⟨rfl, by decide, rfl, rfl⟩ (by rfl) (by rfl)
    (ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)) rfl rfl
  obtain ⟨b1, b2, b3, b4⟩ := bin_step hat hbl hnb habc hd1 hcd
  rw [hd2, Nat.add_zero] at b2 b4
  have hsl'' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .ro) := hsl'
  have hBR' := bBR_of hsl'' hpre hlv hip
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, a, b, binC Gi a c d, d, k, hpre, he, hc', hlv, hip, hsl'',
      ⟨Gs, Gi, ⟨⟨hrd, hat, hF⟩, hb0, b1, b2, b3, b4⟩, hs'⟩, hb', ?_⟩
    simp only [Ip4.regs, RegsAre]; exact ⟨g19, g21, g22, g23, g24, trivial⟩
  · simp only [bI4, bSr4, bRt, h2, h3]
    rw [hBR'.1, hBR.1, sl_of hsl'' (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hsl'' (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64),
      sl_of hsl (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hsl (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64),
      rg_of g22 (by omega), rg_of g23 (by omega), rg_of g24 (by omega), rg_of r22 (by omega),
      rg_of r25 (by omega)]
    have := log2_lt26 (show d < 2 ^ 26 by omega)
    omega

end ZesuExec.Fn.SortBlock.C10553
