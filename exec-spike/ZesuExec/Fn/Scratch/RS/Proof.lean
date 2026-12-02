import ZesuExec.Fn.Scratch.RS.Vc

/-!
# `scratch_arena.remap` (`RS+0x0`, 35 instructions) over its own image: `RS.rs_spec_of`

Plan `RS` (`Vc.lean`): the entry (budget 22) and `RS+0x8` after the null test (budget 20; region 0
the newest chunk's `cap` and `used` words, region 1 the frame). Seven leaves. `zesu_assemble RS`
gives `RS.reach` on `RS.image`; `Spec.of_sub` moves it to any image that contains `RS.image`
(programme plan S38.5). `Final.lean` states the end theorems at `zesuImage`.
-/

namespace ZesuExec.Fn.Scratch
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc ZesuExec.Fn.Scratch.RS

/-! ## Entry leaves -/

theorem RS.leaf_0_0 :
    LeafGoal RS.plan RS.plan.cuts[0]! (RS.plan.leaves addr% RS)[0]! := by
  leaf_intro
  intro e m hA hc
  have hcut := RS.cut_0 e m hA
  obtain ⟨rfl, -, hpre⟩ := hA
  have hch := chunks_eval rfl hcut.1 hcut.2.1
  have hv := envS_var shapeE m m
  refine ⟨by simp only [List.mem_singleton, forall_eq]; exact ret_oblig_S (hv 1) hpre.1,
    Nat.le_of_ble_eq_true rfl, fun m' hm' he hso => ?_⟩
  have hmm : m'.mem = m.mem := funext fun a =>
    written_only hcut.2.1 rfl hm' rfl hso a (by rintro ⟨w, hw, -⟩; cases hw)
  have h0 : chunks m = 0 := by
    have := hc _ (List.mem_singleton_self _)
    simp only [SBool.eval, Sym.eval_lit, beq_iff_eq] at this
    rw [← hch, this]; rfl
  refine ⟨returns_S hm' (by decide) (fun i _ => hv i) ((reg_var hm' 2 rfl).trans (hv 2)) he,
    ?_, fun a _ => by rw [hmm], fun h => absurd h0 h⟩
  rw [Match.reg_of hm' 10 (.lit 0) rfl]; simp [remapOut, h0, Sym.eval_lit]

theorem RS.leaf_0_1 :
    LeafGoal RS.plan RS.plan.cuts[0]! (RS.plan.leaves addr% RS)[1]! := by
  leaf_intro
  intro e m hA hc
  have hcut := RS.cut_0 e m hA
  obtain ⟨rfl, -, hpre⟩ := hA
  have hch := chunks_eval rfl hcut.1 hcut.2.1
  have hv := envS_var shapeE m m
  refine ⟨by simp, Nat.le_of_ble_eq_true rfl, fun m' hm' he hso => ?_⟩
  have hmm : m'.mem = m.mem := funext fun a =>
    written_only hcut.2.1 rfl hm' rfl hso a (by rintro ⟨w, hw, -⟩; cases hw)
  have hne : chunks m ≠ 0 := by
    have := hc _ (List.mem_singleton_self _)
    simp only [SBool.eval, Sym.eval_lit, bne_iff_ne, ne_eq] at this
    rw [← hch]; exact this
  refine ExitGoal.at_cut rfl ⟨rsJ, by simp [RS.plan, rsPlan], he, ⟨hpre, he, hmm, fun i hi => ?_,
    ?_, hne⟩, Nat.le_of_ble_eq_true rfl⟩
  · rcases Nat.eq_zero_or_pos i.val with h0 | h0
    · simp [Machine.reg, h0]
    by_cases h10 : i.val = 10
    · have : i = 10 := Fin.ext h10
      subst this
      rw [Match.reg_of hm' 10 (.ptr 0 (-16)) rfl]
      show m.reg 10 + 16 + BitVec.ofInt 64 (-16) = m.reg 10; simp; bv_omega
    rw [← hv i]; refine reg_var hm' i ?_
    revert h0 h10 hi; revert i; decide
  · rw [Match.reg_of hm' 13 _ rfl]; exact hch

/-! ## Leaves after the null test -/

theorem rsLeafJ {l : Leaf}
    (hex : l.exit = .ret (.bin .and (.var 1) (.lit 18446744073709551614)))
    (hob : l.obligs = [.aligned (.bin .and (.var 1) (.lit 18446744073709551614)) 4])
    (hst : l.S.steps ≤ 20) (hreg : l.S.regions = SRJ.regions)
    (hkeep : ∀ i ∈ keepS, l.S.reg i = .var i) (h2 : l.S.reg 2 = .ptr 1 16)
    (hw : l.S.mem.all (fun w => (w.r == 1 && decide (w.off + w.n ≤ 16)) ||
      (w.r == 0 && w.off == 8 && w.n == 8)) = true)
    {s10 sU : Sym} (h10 : l.S.reg 10 = s10) (hU : readConst l.S 0 8 8 = sU)
    (hval : ∀ e m, rsAJ e m → (∀ b ∈ l.conds, b.eval (envS shapeRJ e m) = true) →
      s10.eval (envS shapeRJ e m) = (remapOut e).1 ∧
      sU.eval (envS shapeRJ e m) = (remapOut e).2.getD (used e)) :
    LeafGoal rsPlan rsJ l := by
  intro e m hA hc
  have hcut := RS.cut_8 e m hA
  have hwf : Env.WF (rsJ.env e m) rsJ.S := hcut.1
  have hm : Match (rsJ.env e m) rsJ.S m := hcut.2.1
  have hv := hval e m hA hc
  obtain ⟨hpre, -, hmem, hreg', h13, hne⟩ := hA
  obtain ⟨hstk, hR, -, -⟩ := hpre.2.2 hne
  have hvar : ∀ i : Fin 32, i.val ∈ keepS → (rsJ.env e m).vars i = e.reg i := fun i hi =>
    (envS_var shapeRJ e m i).trans (hreg' i (by revert hi; revert i; decide))
  refine ⟨?_, by show l.S.steps - 0 ≤ 20; omega, fun m' hm' he hso => ?_⟩
  · rw [hob]; simp only [List.mem_singleton, forall_eq]
    exact ret_oblig_S (hvar 1 (by decide)) hpre.1
  rw [hex] at he ⊢
  have e0 : (rsJ.env e m).base 0 = chunks e + 8 := by
    show m.reg 13 + 8 = _; rw [h13]
  have e1 : (rsJ.env e m).base 1 = e.reg 2 - 16 := by
    show m.reg 2 - 16 = _; rw [hreg' 2 (by decide)]
  have hc8 := hR.2; unfold Layout.ramHi at hc8
  have hs16 := sp16 hstk
  have hshi := hstk.2.2.1; unfold Layout.ramHi at hshi
  have hslo := hstk.2.1; unfold Layout.ramLo at hslo
  have hret : Returns e m' := returns_S hm' hkeep hvar
    (by rw [Match.reg_of hm' 2 _ h2]; show (rsJ.env e m).base 1 + BitVec.ofInt 64 16 = _
        rw [e1]; simp [BitVec.sub_add_cancel]) he
  have hwo := written_only hm rfl hm' hreg hso
  refine ⟨hret, by rw [Match.reg_of hm' 10 _ h10]; exact hv.1, fun a ha => ?_, fun _ => ?_⟩
  · rw [hwo a ?_, hmem]
    rintro ⟨w, hwm, j, hj1, hj2, rfl⟩
    have hw' := List.all_eq_true.mp hw w hwm
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw'
    rcases hw' with ⟨hr, hn⟩ | ⟨⟨hr, ho⟩, hn⟩
    · refine absurd (.inr ?_) ha; rw [hr, e1]
      exact inRange_add (n := 16) (by rw [hs16]; omega) (by omega)
    · refine absurd (.inl ⟨hne, ?_⟩) ha; rw [hr, e0]
      have h8 : chunks e + 8 + BitVec.ofNat 64 j = chunks e + 16 + BitVec.ofNat 64 (j - 8) := by
        rw [show j = 8 + (j - 8) by omega, ← BitVec.ofNat_add_ofNat]; simp; bv_omega
      rw [h8]
      have hc16 : (chunks e + 16).toNat = (chunks e + 8).toNat + 8 := by
        rw [show chunks e + 16 = chunks e + 8 + BitVec.ofNat 64 8 by bv_omega,
          toNat_add_ofNat (by omega)]
      exact inRange_add (n := 8) (by omega) (by omega)
  · have h := word_cst (wf_regions hwf hreg) hm' (r := 0) (off := 8) (R := capR)
      (by rw [hreg]; rfl) (by show 8 + 8 ≤ 16; decide)
    rw [show (rsJ.env e m).base 0 + BitVec.ofNat 64 8 = chunks e + 16 by rw [e0]; bv_omega] at h
    rw [h, hU]; exact hv.2

theorem rsJ_facts {e m : Machine} (hA : rsAJ e m) :
    (envS shapeRJ e m).vars 11 = e.reg 11 ∧ (envS shapeRJ e m).vars 12 = e.reg 12 ∧
    (envS shapeRJ e m).vars 14 = e.reg 14 ∧
    (envS shapeRJ e m).base 0 + BitVec.ofInt 64 (-8) = chunks e ∧
    (Sym.init 0 0 8).eval (envS shapeRJ e m) = cap e ∧
    (Sym.init 0 8 8).eval (envS shapeRJ e m) = used e := by
  have hcut := RS.cut_8 e m hA
  have hwf : Env.WF (envS shapeRJ e m) SRJ := hcut.1
  have hm : Match (envS shapeRJ e m) SRJ m := hcut.2.1
  obtain ⟨-, -, hmem, hreg, h13, -⟩ := hA
  have e0 : (envS shapeRJ e m).base 0 = chunks e + 8 := by show m.reg 13 + 8 = _; rw [h13]
  have hc := word_cst hwf hm (r := 0) (off := 0) (R := capR) rfl (by show 0 + 8 ≤ 16; decide)
  have hu := word_cst hwf hm (r := 0) (off := 8) (R := capR) rfl (by show 8 + 8 ≤ 16; decide)
  rw [e0, show chunks e + 8 + BitVec.ofNat 64 0 = chunks e + 8 by simp,
    show readConst SRJ 0 0 8 = Sym.init 0 0 8 by decide] at hc
  rw [e0, show chunks e + 8 + BitVec.ofNat 64 8 = chunks e + 16 by bv_omega,
    show readConst SRJ 0 8 8 = Sym.init 0 8 8 by decide] at hu
  refine ⟨(envS_var shapeRJ e m 11).trans (hreg 11 (by decide)),
    (envS_var shapeRJ e m 12).trans (hreg 12 (by decide)),
    (envS_var shapeRJ e m 14).trans (hreg 14 (by decide)), by rw [e0]; simp; bv_omega, ?_, ?_⟩
  · rw [← hc]; unfold cap word; rw [load_same hmem]
  · rw [← hu]; unfold used word; rw [load_same hmem]

set_option hygiene false in
macro "rs_sem" : tactic => `(tactic| (
  intro e m hA hc
  obtain ⟨h11, h12, h14, hb, hcap, hu⟩ := rsJ_facts hA
  have hne := hA.2.2.2.2.2
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, SBool.eval,
    Sym.eval_bin, Sym.eval_var, Sym.eval_ptr, BinOp.eval, beq_iff_eq, bne_iff_ne, ne_eq,
    BitVec.ult, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, ← Nat.not_le,
    Classical.not_not, h11, h12, h14, hb, hcap, hu] at hc
  refine ⟨?_, ?_⟩ <;>
  simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_ptr, Sym.eval_lit, BinOp.eval, h11, h12, h14, hb,
    hcap, hu, remapOut, if_neg hne] <;>
  (try simp_all [BitVec.le_def, BitVec.add_comm])
  all_goals ((try split) <;> (try simp_all [BitVec.le_def, BitVec.add_comm]) <;> omega)))

theorem RS.leaf_8_0 :
    LeafGoal RS.plan RS.plan.cuts[1]! (RS.plan.leaves addr% RS + 0x8)[0]! := by
  leaf_intro
  refine rsLeafJ (s10 := .var 11) (sU := .init 0 8 8) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  rs_sem

theorem RS.leaf_8_1 :
    LeafGoal RS.plan RS.plan.cuts[1]! (RS.plan.leaves addr% RS + 0x8)[1]! := by
  leaf_intro
  refine rsLeafJ (s10 := .lit 0) (sU := .init 0 8 8) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  rs_sem

theorem RS.leaf_8_2 :
    LeafGoal RS.plan RS.plan.cuts[1]! (RS.plan.leaves addr% RS + 0x8)[2]! := by
  leaf_intro
  refine rsLeafJ (s10 := .var 11) (sU := .bin .sub (.bin .add (.var 14) (.var 11)) (.ptr 0 (-8)))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_
  rs_sem

theorem RS.leaf_8_3 :
    LeafGoal RS.plan RS.plan.cuts[1]! (RS.plan.leaves addr% RS + 0x8)[3]! := by
  leaf_intro
  refine rsLeafJ (s10 := .var 11) (sU := .bin .sub (.bin .add (.var 14) (.var 11)) (.ptr 0 (-8)))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_
  rs_sem

theorem RS.leaf_8_4 :
    LeafGoal RS.plan RS.plan.cuts[1]! (RS.plan.leaves addr% RS + 0x8)[4]! := by
  leaf_intro
  refine rsLeafJ (s10 := .lit 0) (sU := .init 0 8 8) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  rs_sem

zesu_assemble RS

theorem RS.rs_spec_image : Spec RS.image remapEntry RS.bound RemapPre RemapPost := fun m hpc hpre =>
  RS.reach rsE (by simp [RS.plan, rsPlan]) m m ⟨rfl, hpc, hpre⟩

theorem RS.rs_spec_of (img : Image) (h : RS.image.Sub img) : RS.Contract img :=
  Spec.of_sub h RS.rs_spec_image fun _ hp => hp

end ZesuExec.Fn.Scratch
