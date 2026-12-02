import ZesuExec.Fn.F2.Vc

/-!
# F2, the entry cut: `entry_leaves` and the items of cut `F2+0x0`

Every leaf of the entry run (`runE`, over `image`): eight returns satisfy `Post`, two loop
entries establish the loop-head assertion with no length bytes read (`entry_inv`).
-/

namespace ZesuExec.Fn.F2
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

set_option linter.unusedSimpArgs false

/-- The registers and frame an entry run leaves at a loop head; `W` is the width term. -/
abbrev EntryOK (W : Sym) (lS : SState) : Prop :=
  lS.mem = [⟨0, 0, 8, .var 8⟩, ⟨0, 8, 8, .var 1⟩] ∧ lS.regions = regionsR ∧
  lS.reg 2 = .ptr 0 0 ∧ lS.reg 8 = .ptr 0 16 ∧ lS.reg 10 = .ptr 2 0 ∧
  lS.reg 11 = .bin .add (.ptr 1 0) (.bin .add W (.lit 1)) ∧ lS.reg 13 = .lit 0 ∧
  lS.reg 14 = .bin .add W (.lit 1) ∧ lS.reg 15 = .ptr 1 1 ∧ ∀ i ∈ varRegs, lS.reg i = .var i

theorem envE_facts {m : Machine} :
    (envE m).base 0 = m.reg 2 - 16 ∧ (envE m).base 1 = m.reg 11 ∧ (envE m).base 2 = m.reg 10 ∧
    (envE m).size 0 = 16 ∧ (envE m).size 1 = (m.reg 12).toNat ∧ (envE m).size 2 = 40 := by
  simp [envE, Env.base, Env.size, entryEnv, shape, shapeOf]

theorem pre_init {m : Machine} (hpre : PreAt image m) :
    ∀ r k, r < regionsR.length → k < (envE m).size r →
      m.mem ((envE m).base r + BitVec.ofNat 64 k) = some ((envE m).byte0 r k) := by
  obtain ⟨-, ⟨-, -, -, hfp⟩, -, -, hinp, -, -, hout, -⟩ := hpre
  obtain ⟨hb0, hb1, hb2, hs0, hs1, hs2⟩ := envE_facts (m := m)
  intro r k hr hk
  have hb : ∀ x, m.mem ((envE m).base r + BitVec.ofNat 64 k) = some x →
      m.mem ((envE m).base r + BitVec.ofNat 64 k) = some ((envE m).byte0 r k) := by
    intro x hx
    rw [hx]
    simp [envE, Env.byte0, Env.base, entryEnv] at hx ⊢
    simp [hx]
  simp only [regionsR, List.length_cons, List.length_nil] at hr
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr3 with rfl | rfl | rfl
  · rw [hs0] at hk; rw [hb0] at hb ⊢
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hfp k hk)
    exact hb x hx
  · rw [hs1] at hk; rw [hb1] at hb ⊢
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hinp k hk)
    exact hb x hx
  · rw [hs2] at hk; rw [hb2] at hb ⊢
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hout k hk)
    exact hb x hx

/-- An entry leaf at a loop head establishes `Inv` with no length bytes read. -/
theorem entry_inv {m m' : Machine} (hpre : PreAt image m) {pre head w : Nat} {lS : SState}
    {W : Sym}
    (hm' : Match (envE m) lS m') (hpc' : m'.pc.toNat = head)
    (hfr : SameOutside (InWritable (envE m) S0) m m')
    (hw1 : 1 ≤ w) (hw8 : w ≤ 8) (hwl : w < (m.reg 12).toNat) (hfb : (firstByte m).toNat = pre + w)
    (hW : W.eval (envE m) = BitVec.ofNat 64 w) (hok : EntryOK W lS) : Inv m pre head w 0 m' := by
  obtain ⟨hmem, hreg, r2, r8, r10, r11, r13, r14, r15, rv⟩ := hok
  obtain ⟨hb0, hb1, hb2, hs0, hs1, hs2⟩ := envE_facts (m := m)
  have hsp := pre_sp hpre
  have hhi := hpre.2.1.2.2.1
  have hlen : lS.regions.length = 3 := by rw [hreg]; rfl
  refine ⟨hpc', hw1, hw8, hwl, hfb, fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun t ht => ?_,
    fun t ht => ?_, ?_⟩
  · rw [← hm'.regs i]
    simp only [keepRegs, List.mem_cons, List.not_mem_nil, or_false] at hi
    by_cases h10 : i.val = 10
    · have : i = 10 := Fin.ext h10
      subst this
      show (lS.reg 10).eval _ = _
      rw [r10]; simp [Sym.eval, hb2]
    · rw [rv i.val (by simp only [varRegs, List.mem_cons, List.not_mem_nil, or_false]; omega)]
      exact entryEnv_var m _ i
  · rw [← hm'.regs 2]; show (lS.reg 2).eval _ = _
    rw [r2]; simp [Sym.eval, hb0]
  · rw [← hm'.regs 8]; show (lS.reg 8).eval _ = _
    rw [r8]; simp [Sym.eval, hb0, BitVec.sub_add_cancel]
  · rw [← hm'.regs 11]; show (lS.reg 11).eval _ = _
    rw [r11]; simp only [Sym.eval, BinOp.eval, hb1, hW]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  · rw [← hm'.regs 14]; show (lS.reg 14).eval _ = _
    rw [r14]; simp only [Sym.eval, BinOp.eval, hW]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  · rw [← hm'.regs 15]; show (lS.reg 15).eval _ = _
    rw [r15]; simp [Sym.eval, hb1]
  · rw [← hm'.regs 13]; show (lS.reg 13).eval _ = _
    rw [r13]; simp [Sym.eval, bigEndian]
  · have := hm'.mem 0 (8 + t) (by rw [hlen]; decide) (by rw [hs0]; omega)
    rw [hmem, (frame_bytes _ _ _ ht).1, hb0] at this
    exact this
  · have := hm'.mem 0 t (by rw [hlen]; decide) (by rw [hs0]; omega)
    rw [hmem, (frame_bytes _ _ _ ht).2, hb0] at this
    exact this
  · refine so_of_leaf hfr hm' (by rw [hreg]; rfl) (pre_init hpre) fun r k hr hk hn => ?_
    rw [hmem] at hn
    simp only [S0, entryState, regionsR, List.length_cons, List.length_nil] at hr
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr3 with rfl | rfl | rfl
    · rw [hs0] at hk
      rw [hb0]
      unfold InRange
      rw [toNat_add_ofNat (by simp [Layout.ramHi] at hhi; omega)]
      omega
    · simp at hn
    · simp at hn

/-- `PreAt image` gives the entry state's match. -/
theorem pre_match {m : Machine} (hpre : PreAt image m) : Match (envE m) S0 m := by
  refine entry_match (fun i hi s hs => ?_)
    (fun r j hr hj => Option.isSome_iff_exists.mpr ⟨_, pre_init hpre r j hr hj⟩) (by simp)
  simp only [ov] at hs
  by_cases h2 : i.val = 2
  · simp only [h2, if_true, Option.some.injEq] at hs
    subst hs
    have : i = 2 := Fin.ext h2
    subst this
    simp [Sym.eval, Env.base, entryEnv, shape, shapeOf, BitVec.sub_add_cancel]
  by_cases h11 : i.val = 11
  · simp [h11] at hs
    subst hs
    have : i = 11 := Fin.ext h11
    subst this
    simp [Sym.eval, Env.base, entryEnv, shape, shapeOf]
  by_cases h10 : i.val = 10
  · simp [h10] at hs
    subst hs
    have : i = 10 := Fin.ext h10
    subst this
    simp [Sym.eval, Env.base, entryEnv, shape, shapeOf]
  simp [h2, h11, h10] at hs

/-- Every leaf of the entry run: eight returns satisfy `Post`, two loop entries establish the
loop-head assertion with `j = 0`. -/
theorem entry_leaves : ∀ l ∈ runE_leaves, LeafGoal F2.plan cE l := by
  intro l hl m0 m hA hc
  dsimp only [cE] at hA hc ⊢
  obtain ⟨h, hpc, hpre⟩ := hA
  subst h
  have hra := hpre.2.2.1
  have hso : ∀ m', SameOutside (InWritable (envE m) S0) m m' →
      SameOutside (fun a => InRange (m.reg 10) 40 a ∨ InRange (m.reg 2 - 16) 16 a) m m' :=
    fun m' hfr => SameOutside.mono hfr fun a ha => pre_writable hpre (mh := m) (ov := ov) (ks := []) ha
  have hvE : ∀ i : Fin 32, i.val ∈ [9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] →
      (envE m).vars i.val = m.reg i := fun i _ => entryEnv_var m _ i
  have hbE : ∀ j < 40, (envE m).byte0 2 j = (bytesOf m (m.reg 10) 40).getD j 0 := fun j hj => by
    rw [bytesOf_getD _ _ _ _ hj]; rfl
  have hb0 : (envE m).byte0 1 0 = firstByte m := by
    simp [envE, entryEnv, Env.byte0, shape, shapeOf, firstByte]
  have hv12 : (envE m).vars 12 = m.reg 12 := rfl
  have hv1 : (envE m).vars 1 = m.reg 1 := rfl
  have hsp2 : (envE m).base 0 + BitVec.ofInt 64 16 = m.reg 2 := by
    simp [Env.base, envE, entryEnv, shape, shapeOf, BitVec.sub_add_cancel]
  have hret : ∀ m' (l : SState), Match (envE m) l m' →
      m'.pc = (Sym.bin .and (.var 1) (.lit 18446744073709551614)).eval (envE m) →
      savedOK l (.var 8) = true → Returns m m' := fun m' l hm' hpc hok =>
    returns_of hm' hpc hv1 hok hsp2 rfl hvE
  have hal1 : ((Sym.bin .and (.var 1) (.lit 18446744073709551614)).eval (envE m)).toNat % 4 = 0 := by
    simpa [Sym.eval, BinOp.eval, notOne] using hra
  have hx : (firstByte m).toNat < 256 := (firstByte m).isLt
  have hs1 : (envE m).size 1 = (m.reg 12).toNat := rfl
  have hb2 : (envE m).base 2 = m.reg 10 := by simp [envE, entryEnv, Env.base, shape, shapeOf]
  have hs2 : (envE m).size 2 = 40 := rfl
  -- the leaves
  simp only [runE_leaves, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
    simp only [SBool.eval] at hc
    try simp only [eval_and_sext_init, eval_sext_init] at hc
    simp only [Sym.eval, BinOp.eval, sext_and_255, sext_slt_zero, ofBytes1, hb0, hv12] at hc
    simp [BitVec.ult, bne, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_eq,
      Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide : 256 < 2 ^ 64))] at hc
    try simp only [land_255, land_127] at hc
  case _ =>
    refine ⟨by f2_obligs, by decide, fun m' hm' hex hfr => ?_⟩
    have hdec : decode (bytesOf m (m.reg 11) (m.reg 12).toNat) = .error := by
      rw [hc]; rfl
    exact post_of (hret m' _ hm' hex (by decide)) (hso m' hfr)
      (bytes_err hm' rfl hb2 hs2 (by decide) hdec)
  case _ =>
    refine ⟨by f2_obligs, by decide, fun m' hm' hex hfr => ?_⟩
    have hdec : decode (bytesOf m (m.reg 11) (m.reg 12).toNat) = .error := by f2_decode
    exact post_of (hret m' _ hm' hex (by decide)) (hso m' hfr)
      (bytes_err hm' rfl hb2 hs2 (by decide) hdec)
  case _ =>
    refine ⟨by f2_obligs, by decide, fun m' hm' hex hfr => ?_⟩
    have hW : (Sym.bin .and (.bin .add (.bin .and (.sext 8 (.init 1 0 1)) (.lit 255)) (.lit 9)) (.lit 255)).eval (envE m) =
        BitVec.ofNat 64 ((firstByte m).toNat - 247) := by f2_word
    have hI := entry_inv hpre hm' hex hfr (pre := 247) (w := (firstByte m).toNat - 247)
      (by omega) (by omega) (by omega) (by omega) hW (by decide)
    obtain ⟨e1, e2⟩ := inv_ofs hI
    refine ⟨cL2, by simp [F2.plan, vcPlan], hex, (⟨hpre, by rw [e1, e2]; exact hI⟩ : AL _ _ m m'), ?_⟩
    show (wOf m' - 1 - jOf m m') * 5 + 17 ≤ 75 - (23 - 0)
    rw [e1, e2]; omega
  case _ =>
    refine ⟨by f2_obligs, by decide, fun m' hm' hex hfr => ?_⟩
    have hdec : decode (bytesOf m (m.reg 11) (m.reg 12).toNat) = .error := by f2_decode
    exact post_of (hret m' _ hm' hex (by decide)) (hso m' hfr)
      (bytes_err hm' rfl hb2 hs2 (by decide) hdec)
  case _ =>
    refine ⟨by f2_obligs, by decide, fun m' hm' hex hfr => ?_⟩
    have hdec : decode (bytesOf m (m.reg 11) (m.reg 12).toNat) = .success true 1 ((firstByte m).toNat - 192) := by f2_decode
    refine post_of (hret m' _ hm' hex (by decide)) (hso m' hfr)
      (bytes_succ (p := (.ptr 1 1)) (l := (.bin .and (.bin .add (.bin .and (.sext 8 (.init 1 0 1)) (.lit 255)) (.lit 64)) (.lit 255))) (f := (.lit 1)) (c := (.bin .add (.bin .and (.bin .add (.bin .and (.sext 8 (.init 1 0 1)) (.lit 255)) (.lit 64)) (.lit 255)) (.lit 1))) hm' rfl hb2 hs2
        (by decide) rfl hbE hdec ?_ (by f2_word) (by f2_word))
    rw [input_head m (by omega)]
    have : firstByte m ≠ 128 := fun h => by rw [h] at hc; simp at hc
    simp [Sym.eval, envE, entryEnv, Env.base, shape, shapeOf]
    exact fun h => absurd h this
  case _ =>
    refine ⟨by f2_obligs, by decide, fun m' hm' hex hfr => ?_⟩
    have hdec : decode (bytesOf m (m.reg 11) (m.reg 12).toNat) = .error := by f2_decode
    exact post_of (hret m' _ hm' hex (by decide)) (hso m' hfr)
      (bytes_err hm' rfl hb2 hs2 (by decide) hdec)
  case _ =>
    refine ⟨by f2_obligs, by decide, fun m' hm' hex hfr => ?_⟩
    have hW : (Sym.bin .and (.bin .add (.bin .and (.sext 8 (.init 1 0 1)) (.lit 255)) (.lit 73)) (.lit 255)).eval (envE m) =
        BitVec.ofNat 64 ((firstByte m).toNat - 183) := by f2_word
    have hI := entry_inv hpre hm' hex hfr (pre := 183) (w := (firstByte m).toNat - 183)
      (by omega) (by omega) (by omega) (by omega) hW (by decide)
    obtain ⟨e1, e2⟩ := inv_ofs hI
    refine ⟨cL1, by simp [F2.plan, vcPlan], hex, (⟨hpre, by rw [e1, e2]; exact hI⟩ : AL _ _ m m'), ?_⟩
    show (wOf m' - 1 - jOf m m') * 5 + 17 ≤ 75 - (21 - 0)
    rw [e1, e2]; omega
  case _ =>
    refine ⟨by f2_obligs, by decide, fun m' hm' hex hfr => ?_⟩
    have hdec : decode (bytesOf m (m.reg 11) (m.reg 12).toNat) = .error := by f2_decode
    exact post_of (hret m' _ hm' hex (by decide)) (hso m' hfr)
      (bytes_err hm' rfl hb2 hs2 (by decide) hdec)
  case _ =>
    refine ⟨by f2_obligs, by decide, fun m' hm' hex hfr => ?_⟩
    have hdec : decode (bytesOf m (m.reg 11) (m.reg 12).toNat) = .success false 1 ((firstByte m).toNat - 128) := by f2_decode
    refine post_of (hret m' _ hm' hex (by decide)) (hso m' hfr)
      (bytes_succ (p := (.ptr 1 1)) (l := (.bin .and (.bin .and (.sext 8 (.init 1 0 1)) (.lit 255)) (.lit 127))) (f := (.lit 0)) (c := (.bin .add (.bin .and (.bin .and (.sext 8 (.init 1 0 1)) (.lit 255)) (.lit 127)) (.lit 1))) hm' rfl hb2 hs2
        (by decide) rfl hbE hdec ?_ (by f2_word) (by f2_word))
    rw [input_head m (by omega)]
    have : firstByte m ≠ 128 := fun h => by rw [h] at hc; simp at hc
    simp [Sym.eval, envE, entryEnv, Env.base, shape, shapeOf]
    exact fun h => absurd h this
  case _ =>
    refine ⟨by f2_obligs, by decide, fun m' hm' hex hfr => ?_⟩
    have hdec : decode (bytesOf m (m.reg 11) (m.reg 12).toNat) = .success false 1 0 := by f2_decode
    refine post_of (hret m' _ hm' hex (by decide)) (hso m' hfr)
      (bytes_succ (p := (.lit 1)) (l := (.lit 0)) (f := (.lit 0)) (c := (.lit 1)) hm' rfl hb2 hs2
        (by decide) rfl hbE hdec ?_ (by f2_word) (by f2_word))
    rw [input_head m (by omega)]
    have : firstByte m = 128 := BitVec.eq_of_toNat_eq (by simp; omega)
    simp [this, Sym.eval]
  case _ =>
    obtain ⟨hl0, hx1⟩ := hc
    refine ⟨?_, by decide, fun m' hm' hex hfr => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        Oblig.holds, hs1]
      exact ⟨by simp [Sym.eval]; omega, hal1⟩
    · have hdec : decode (bytesOf m (m.reg 11) (m.reg 12).toNat) = .success false 0 1 := by
        rw [input_cons m (by omega)]
        simp (disch := omega) only [decode, checkedPayload, if_pos, if_neg]
      refine post_of (hret m' _ hm' hex (by decide)) (hso m' hfr)
        (bytes_succ (p := .ptr 1 0) (l := .lit 1) (f := .lit 0) (c := .lit 1) hm' rfl hb2 hs2
          (by decide) (by simp [Sym.eval]) hbE hdec ?_ rfl rfl)
      rw [input_head m (by omega)]
      have : firstByte m ≠ 128 := fun h => by rw [h] at hx1; simp at hx1
      simp [Sym.eval, envE, entryEnv, Env.base, shape, shapeOf]
      exact fun h => absurd h this

/-! ## Items of the entry cut, by hand -/

theorem F2.cut_0 : CutOK F2.plan F2.plan.cuts[0]! := by
  show CutOK F2.plan cE
  rintro m0 m ⟨h, hpc, hpre⟩
  subst h
  exact ⟨pre_wf hpre m ov [], pre_match hpre, hpre.1, hpc⟩

theorem F2.leaf_0_0 :
    LeafGoal F2.plan F2.plan.cuts[0]! ((F2.plan.leaves addr% F2)[0]!) :=
  entry_leaves _ (getElem!_mem _ 0 (by decide))
theorem F2.leaf_0_1 :
    LeafGoal F2.plan F2.plan.cuts[0]! ((F2.plan.leaves addr% F2)[1]!) :=
  entry_leaves _ (getElem!_mem _ 1 (by decide))
theorem F2.leaf_0_2 :
    LeafGoal F2.plan F2.plan.cuts[0]! ((F2.plan.leaves addr% F2)[2]!) :=
  entry_leaves _ (getElem!_mem _ 2 (by decide))
theorem F2.leaf_0_3 :
    LeafGoal F2.plan F2.plan.cuts[0]! ((F2.plan.leaves addr% F2)[3]!) :=
  entry_leaves _ (getElem!_mem _ 3 (by decide))
theorem F2.leaf_0_4 :
    LeafGoal F2.plan F2.plan.cuts[0]! ((F2.plan.leaves addr% F2)[4]!) :=
  entry_leaves _ (getElem!_mem _ 4 (by decide))
theorem F2.leaf_0_5 :
    LeafGoal F2.plan F2.plan.cuts[0]! ((F2.plan.leaves addr% F2)[5]!) :=
  entry_leaves _ (getElem!_mem _ 5 (by decide))
theorem F2.leaf_0_6 :
    LeafGoal F2.plan F2.plan.cuts[0]! ((F2.plan.leaves addr% F2)[6]!) :=
  entry_leaves _ (getElem!_mem _ 6 (by decide))
theorem F2.leaf_0_7 :
    LeafGoal F2.plan F2.plan.cuts[0]! ((F2.plan.leaves addr% F2)[7]!) :=
  entry_leaves _ (getElem!_mem _ 7 (by decide))
theorem F2.leaf_0_8 :
    LeafGoal F2.plan F2.plan.cuts[0]! ((F2.plan.leaves addr% F2)[8]!) :=
  entry_leaves _ (getElem!_mem _ 8 (by decide))
theorem F2.leaf_0_9 :
    LeafGoal F2.plan F2.plan.cuts[0]! ((F2.plan.leaves addr% F2)[9]!) :=
  entry_leaves _ (getElem!_mem _ 9 (by decide))
theorem F2.leaf_0_10 :
    LeafGoal F2.plan F2.plan.cuts[0]! ((F2.plan.leaves addr% F2)[10]!) :=
  entry_leaves _ (getElem!_mem _ 10 (by decide))

end ZesuExec.Fn.F2
