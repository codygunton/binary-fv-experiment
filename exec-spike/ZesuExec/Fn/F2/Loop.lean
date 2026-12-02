import ZesuExec.Fn.F2.Vc

/-!
# F2, the loop heads: `loop_leaves`, `cutL_ok` and the items of cuts `F2+0xc4`, `F2+0x164`

Every leaf of a loop run (`runL1`, `runL2`, over `image`): the back edge re-establishes `Inv` at
`j + 1`, the exits satisfy `Post`.
-/

namespace ZesuExec.Fn.F2
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

set_option linter.unusedSimpArgs false

/-- Every leaf of a loop run: the back edge re-establishes the assertion at `j + 1` with
5 less budget; the exits satisfy `Post`. -/
theorem loop_leaves {pre head : Nat} {lst : Bool} {ls : List Leaf}
    (hls : ∀ l ∈ ls, LoopLeaf head lst l)
    (hpl : (pre = 183 ∧ lst = false) ∨ (pre = 247 ∧ lst = true))
    (hmemC : cutL pre head ∈ F2.plan.cuts) :
    ∀ l ∈ ls, LeafGoal F2.plan (cutL pre head) l := by
  intro l hl m mh hA hc
  dsimp only [cutL] at hA hc ⊢
  obtain ⟨hpre, hI⟩ := hA
  generalize wOf mh = w at hI hc ⊢
  generalize jOf m mh = j at hI hc ⊢
  have hinit := inv_init hpre hI
  have hsp := pre_sp hpre
  have hI' := hI
  obtain ⟨hpc, hjw, hw8, hwl, hfb, hkeep, h2, h8, h11, h14, h15, h13, hfra, hfrs, hso⟩ := hI'
  obtain ⟨hv32, hv33, hb0, hb1, hb2, hs1, hs2⟩ := envL_facts (m := m) (mh := mh) (j := j)
  have hro : RodataLoaded image mh := fun a v h => by
    rw [hso _ (pre_rodata hpre h)]; exact hpre.1 a v h
  have hv : ∀ i : Fin 32, (envL m mh j).vars i.val = mh.reg i := envL_var
  have hvk : ∀ i : Fin 32, i.val ∈ keepRegs → (envL m mh j).vars i.val = m.reg i :=
    fun i hi => (hv i).trans (hkeep i hi)
  have hv11 : (envL m mh j).vars 11 = m.reg 11 + BitVec.ofNat 64 (w + 1) := (hv 11).trans h11
  have hv14 : (envL m mh j).vars 14 = BitVec.ofNat 64 (w + 1) := (hv 14).trans h14
  have hv12 : (envL m mh j).vars 12 = m.reg 12 := hvk 12 (by decide)
  have hv1 : (envL m mh j).vars 1 = m.reg 1 := hvk 1 (by decide)
  -- length byte `j`
  have hdl : j < ((bytesOf m (m.reg 11) (m.reg 12).toNat).drop 1).length := by
    simp [bytesOf]; omega
  have hbyte : (envL m mh j).byte0 1 (1 + j) =
      ((bytesOf m (m.reg 11) (m.reg 12).toNat).drop 1)[j] := by
    have e := hinit 1 (1 + j) (by decide) (by rw [hs1]; omega)
    rw [hb1, hso _ (pre_notFrame_in hpre (by omega))] at e
    rw [bytesOf_drop_getElem _ _ _ _ (by omega), e]
    rfl
  have hacc : accSym.eval (envL m mh j) = BitVec.ofNat 64
      (bigEndian (((bytesOf m (m.reg 11) (m.reg 12).toNat).drop 1).take (j + 1))) := by
    rw [List.take_add_one, List.getElem?_eq_getElem hdl, Option.toList_some, bigEndian_append]
    have hlt : bigEndian (((bytesOf m (m.reg 11) (m.reg 12).toNat).drop 1).take j) < 2 ^ 56 := by
      refine Nat.lt_of_lt_of_le (bigEndian_lt _) ?_
      have : (((bytesOf m (m.reg 11) (m.reg 12).toNat).drop 1).take j).length ≤ 7 := by
        simp; omega
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) this) (by decide)
    have hv13 : (envL m mh j).vars 13 = mh.reg 13 := hv 13
    simp only [accSym, Sym.eval, BinOp.eval, ofBytes1, Nat.reduceMod, Nat.reducePow]
    simp only [hv32, hv13, h13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
      Nat.one_mul, hbyte]
    exact shl_or _ _ hlt
  have hend : endSym.eval (envL m mh j) = m.reg 11 + BitVec.ofNat 64 (j + 2) := by
    simp only [endSym, Sym.eval, BinOp.eval, hb1, hv32]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]; omega
  have hcmp : ∀ k, k ≤ 9 → (m.reg 11 + BitVec.ofNat 64 (j + 2) = m.reg 11 + BitVec.ofNat 64 k ↔
      j + 2 = k) := by
    intro k hk
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp [BitVec.toNat_add] at this
      have := (m.reg 11).isLt
      omega
    · intro h; rw [h]
  have hsp2 : (envL m mh j).base 0 + BitVec.ofInt 64 16 = m.reg 2 := by
    rw [hb0]; simp [BitVec.sub_add_cancel]
  have hsoL : ∀ m', SameOutside (InWritable (envL m mh j) SL) mh m' →
      SameOutside (fun a => InRange (m.reg 10) 40 a ∨ InRange (m.reg 2 - 16) 16 a) m m' := by
    intro m' hfr a ha
    by_cases hw : InWritable (envL m mh j) SL a
    · exact absurd (pre_writable hpre (mh := mh) (ov := ovL) (ks := knownL) hw) ha
    · rw [hfr a hw]; exact hso a fun h => ha (.inr h)
  have hret : ∀ m' (lS : SState), Match (envL m mh j) lS m' →
      m'.pc = retT.eval (envL m mh j) → savedOK lS (.var 33) = true → Returns m m' :=
    fun m' lS hm' hpc' hok => returns_of hm' hpc' hv1 hok hsp2 hv33 fun i hi => hvk i (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      simp only [keepRegs, List.mem_cons, List.not_mem_nil, or_false]; omega)
  have hal1 : (retT.eval (envL m mh j)).toNat % 4 = 0 := by
    simpa [retT, Sym.eval, BinOp.eval, notOne, hv1] using hpre.2.2.1
  have hbE : ∀ k < 40, (envL m mh j).byte0 2 k = (bytesOf m (m.reg 10) 40).getD k 0 := by
    intro k hk
    have e := hinit 2 k (by decide) (by rw [hs2]; exact hk)
    rw [hb2, hso _ (pre_notFrame_out hpre hk)] at e
    rw [bytesOf_getD _ _ _ _ hk, e]; rfl
  have hhead : firstByte m ≠ 128 := fun h => by
    rw [h] at hfb; rcases hpl with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at hfb <;> omega
  rcases hls l hl with
    ⟨hex, hcs, hob, hst, hmem, hreg, r2, r8, r10, r11, r14, r15, r13, rv⟩ |
    ⟨hex, hcs, hob, hst, hreg, hsv, hview⟩ | ⟨hex, hcs, hob, hst, hreg, hsv, hview⟩
  · -- back edge
    rw [hcs] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, SBool.eval, hend] at hc
    simp only [Sym.eval, hv11, bne_iff_ne, ne_eq] at hc
    have hne : j + 2 ≠ w + 1 := fun h => hc (by rw [h])
    refine ⟨?_, by rw [hst]; show 5 - 0 ≤ _; omega, fun m' hm' hex' hfr => ?_⟩
    · rw [hob]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Oblig.holds, Sym.eval, hv32,
        hs1, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]; omega
    · have hm'' : m'.mem = mh.mem := mem_eq_of_nowrite hm' hfr hmem (by rw [hreg]; rfl) hinit
      have hpc' : m'.pc.toNat = head := by rw [hex] at hex'; exact hex'
      rw [hex]
      suffices hI' : Inv m pre head w (j + 1) m' by
        obtain ⟨e1, e2⟩ := inv_ofs hI'
        refine ⟨cutL pre head, hmemC, hpc', ⟨hpre, by rw [e1, e2]; exact hI'⟩, ?_⟩
        show (wOf m' - 1 - jOf m m') * 5 + 17 ≤ (w - 1 - j) * 5 + 17 - (l.S.steps - 0)
        rw [e1, e2, hst]; omega
      refine ⟨hpc', by omega, hw8, hwl, hfb, fun i hi => ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, fun t ht => by rw [hm'']; exact hfra t ht, fun t ht => by rw [hm'']; exact hfrs t ht,
        fun a ha => by rw [hm'']; exact hso a ha⟩
      · rw [← hm'.regs i, ← hvk i hi]
        simp only [keepRegs, List.mem_cons, List.not_mem_nil, or_false] at hi
        by_cases h10 : i.val = 10
        · have hv10 : (envL m mh j).vars 10 = m.reg 10 := hvk 10 (by decide)
          rw [h10, r10, hv10]; simp [Sym.eval, hb2]
        · rw [rv i.val (by simp only [varRegs, List.mem_cons, List.not_mem_nil, or_false]; omega)]
          rfl
      · rw [← hm'.regs 2]; show (l.S.reg 2).eval _ = _
        rw [r2]; simp [Sym.eval, hb0]
      · rw [← hm'.regs 8]; show (l.S.reg 8).eval _ = _
        rw [r8]; simp [Sym.eval, hb0, BitVec.sub_add_cancel]
      · rw [← hm'.regs 11]; show (l.S.reg 11).eval _ = _
        rw [r11]; exact hv11
      · rw [← hm'.regs 14]; show (l.S.reg 14).eval _ = _
        rw [r14]; exact hv14
      · rw [← hm'.regs 15]; show (l.S.reg 15).eval _ = _
        rw [r15, hend]; congr 2; omega
      · rw [← hm'.regs 13]; show (l.S.reg 13).eval _ = _
        rw [r13]; exact hacc
  · -- error exit
    rw [hcs] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, SBool.eval,
      hend] at hc
    simp only [Sym.eval, hv11, beq_iff_eq] at hc
    obtain ⟨hc1, hc2⟩ := hc
    have hjw' : j + 1 = w := by have := (hcmp (w + 1) (by omega)).mp hc1; omega
    rw [hacc] at hc2
    simp only [Sym.eval, BinOp.eval, hv12, hv14] at hc2
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hc2
    refine ⟨?_, by show l.S.steps - 0 ≤ _; omega, fun m' hm' hex' hfr => ?_⟩
    · rw [hob]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        Oblig.holds, Sym.eval, hv32, hs1, BitVec.toNat_ofNat]
      refine ⟨?_, hal1⟩
      rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]; omega
    · rw [hex] at hex'
      have hdec : decode (bytesOf m (m.reg 11) (m.reg 12).toNat) = .error := by
        rw [decode_long' (input_head m (by omega)) hpl hfb (by omega) hw8
          (by rw [bytesOf_length]; omega), checkedPayload, if_neg]
        rw [bytesOf_length, ← hjw']
        omega
      rw [hex]
      exact post_of (hret m' _ hm' hex' hsv) (hsoL m' hfr)
        (bytes_err hm' (by rw [hreg]; rfl) hb2 hs2 hview hdec)
  · -- success exit
    rw [hcs] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, SBool.eval,
      hend] at hc
    simp only [Sym.eval, hv11, beq_iff_eq] at hc
    obtain ⟨hc1, hc2⟩ := hc
    have hjw' : j + 1 = w := by have := (hcmp (w + 1) (by omega)).mp hc1; omega
    rw [hacc] at hc2
    simp only [Sym.eval, BinOp.eval, hv12, hv14] at hc2
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hc2
    refine ⟨?_, by show l.S.steps - 0 ≤ _; omega, fun m' hm' hex' hfr => ?_⟩
    · rw [hob]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        Oblig.holds, Sym.eval, hv32, hs1, BitVec.toNat_ofNat]
      refine ⟨?_, hal1⟩
      rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]; omega
    · rw [hex] at hex'
      have hdec : decode (bytesOf m (m.reg 11) (m.reg 12).toNat) = .success lst (1 + w)
          (bigEndian (((bytesOf m (m.reg 11) (m.reg 12).toNat).drop 1).take (j + 1))) := by
        rw [decode_long' (input_head m (by omega)) hpl hfb (by omega) hw8
          (by rw [bytesOf_length]; omega), checkedPayload, if_pos, hjw']
        rw [bytesOf_length, ← hjw']
        omega
      rw [hex]
      refine post_of (hret m' _ hm' hex' hsv) (hsoL m' hfr)
        (bytes_succ hm' (by rw [hreg]; rfl) hb2 hs2 hview (by cases lst <;> rfl) hbE hdec ?_ hacc ?_)
      · rw [input_head m (by omega)]
        simp only [Sym.eval, hv11, Option.some.injEq, hhead, if_false]
        rw [Nat.add_comm]
      · simp only [Sym.eval, BinOp.eval, hv14]
        rw [hacc]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add]; omega

theorem cutL_ok (pre head : Nat) : CutOK F2.plan (cutL pre head) := by
  rintro m mh ⟨hpre, hI⟩
  have hso := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨(setVars_wf (pre_wf hpre mh ovL knownL) 32 _ : Env.WF (envL m mh (jOf m mh)) SL),
    inv_match hpre hI, fun a v h => by rw [hso _ (pre_rodata hpre h)]; exact hpre.1 a v h, hI.1⟩

/-! ## Items of the loop cuts, by hand -/

theorem F2.cut_c4 : CutOK F2.plan F2.plan.cuts[1]! := cutL_ok 183 loopHead1
theorem F2.cut_164 : CutOK F2.plan F2.plan.cuts[2]! := cutL_ok 247 loopHead2
theorem F2.leaf_c4_0 :
    LeafGoal F2.plan F2.plan.cuts[1]! ((F2.plan.leaves addr% F2 + 0xc4)[0]!) :=
  loop_leaves leavesL1 (.inl ⟨rfl, rfl⟩) (by simp [F2.plan, vcPlan, cL1]) _ (getElem!_mem _ 0 (by decide))
theorem F2.leaf_c4_1 :
    LeafGoal F2.plan F2.plan.cuts[1]! ((F2.plan.leaves addr% F2 + 0xc4)[1]!) :=
  loop_leaves leavesL1 (.inl ⟨rfl, rfl⟩) (by simp [F2.plan, vcPlan, cL1]) _ (getElem!_mem _ 1 (by decide))
theorem F2.leaf_c4_2 :
    LeafGoal F2.plan F2.plan.cuts[1]! ((F2.plan.leaves addr% F2 + 0xc4)[2]!) :=
  loop_leaves leavesL1 (.inl ⟨rfl, rfl⟩) (by simp [F2.plan, vcPlan, cL1]) _ (getElem!_mem _ 2 (by decide))
theorem F2.leaf_164_0 :
    LeafGoal F2.plan F2.plan.cuts[2]! ((F2.plan.leaves addr% F2 + 0x164)[0]!) :=
  loop_leaves leavesL2 (.inr ⟨rfl, rfl⟩) (by simp [F2.plan, vcPlan, cL2]) _ (getElem!_mem _ 0 (by decide))
theorem F2.leaf_164_1 :
    LeafGoal F2.plan F2.plan.cuts[2]! ((F2.plan.leaves addr% F2 + 0x164)[1]!) :=
  loop_leaves leavesL2 (.inr ⟨rfl, rfl⟩) (by simp [F2.plan, vcPlan, cL2]) _ (getElem!_mem _ 1 (by decide))
theorem F2.leaf_164_2 :
    LeafGoal F2.plan F2.plan.cuts[2]! ((F2.plan.leaves addr% F2 + 0x164)[2]!) :=
  loop_leaves leavesL2 (.inr ⟨rfl, rfl⟩) (by simp [F2.plan, vcPlan, cL2]) _ (getElem!_mem _ 2 (by decide))

end ZesuExec.Fn.F2
