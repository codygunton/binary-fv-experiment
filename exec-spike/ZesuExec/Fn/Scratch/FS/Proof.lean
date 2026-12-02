import ZesuExec.Fn.Scratch.FS.Vc

/-!
# `scratch_arena.free` (`FS+0x0`, 16 instructions) over its own image: `FS.fs_spec_of`

Four leaves: two at the entry (`chunks` null: return; else to `FS+0x8`), two after the null
test (the buffer is or is not the most recent allocation). `zesu_assemble FS` gives `FS.reach`
on `FS.image`; `Spec.of_sub` moves it to any image that contains `FS.image` (programme plan
S38.5). `Final.lean` states it at `zesuImage`.
-/

namespace ZesuExec.Fn.Scratch
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc ZesuExec.Fn.Scratch.FS

/-! ## Entry leaves -/

theorem FS.leaf_0_0 :
    LeafGoal FS.plan FS.plan.cuts[0]! (FS.plan.leaves addr% FS)[0]! := by
  leaf_intro
  intro e m hA hc
  have hcut := FS.cut_0 e m hA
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
  refine ⟨returns_S hm' (by decide) (fun i _ => hv i) ?_ he, fun a _ => by rw [hmm],
    fun h => absurd h0 h⟩
  exact (reg_var hm' 2 rfl).trans (hv 2)

theorem FS.leaf_0_1 :
    LeafGoal FS.plan FS.plan.cuts[0]! (FS.plan.leaves addr% FS)[1]! := by
  leaf_intro
  intro e m hA hc
  have hcut := FS.cut_0 e m hA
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
  refine ExitGoal.at_cut rfl ⟨fsJ, by simp [FS.plan, fsPlan], he, ⟨hpre, he, hmm, fun i hi => ?_,
    ?_, hne⟩, Nat.le_of_ble_eq_true rfl⟩
  · rcases Nat.eq_zero_or_pos i.val with h0 | h0
    · simp [Machine.reg, h0]
    rw [← hv i]; refine reg_var hm' i ?_
    revert h0 hi; revert i; decide
  · rw [Match.reg_of hm' 10 _ rfl]; exact hch

/-! ## Leaves after the null test -/

theorem fsLeafJ {l : Leaf}
    (hex : l.exit = .ret (.bin .and (.var 1) (.lit 18446744073709551614)))
    (hob : l.obligs = [.aligned (.bin .and (.var 1) (.lit 18446744073709551614)) 4])
    (hst : l.S.steps ≤ 14) (hreg : l.S.regions = SFJ.regions)
    (hkeep : ∀ i ∈ keepS, l.S.reg i = .var i) (h2 : l.S.reg 2 = .ptr 1 16)
    (hw : l.S.mem.all (fun w => (w.r == 1 && decide (w.off + w.n ≤ 16)) ||
      (w.r == 0 && w.off == 0 && w.n == 8)) = true)
    (hval : ∀ e m, fsAJ e m → (∀ b ∈ l.conds, b.eval (envS shapeFJ e m) = true) →
      (readConst l.S 0 0 8).eval (envS shapeFJ e m) =
        if e.reg 11 + e.reg 12 = chunks e + used e then e.reg 11 - chunks e else used e) :
    LeafGoal fsPlan fsJ l := by
  intro e m hA hc
  have hcut := FS.cut_8 e m hA
  have hwf : Env.WF (fsJ.env e m) fsJ.S := hcut.1
  have hm : Match (fsJ.env e m) fsJ.S m := hcut.2.1
  have hv := hval e m hA hc
  obtain ⟨hpre, -, hmem, hreg', h10, hne⟩ := hA
  obtain ⟨hstk, hR, -, -⟩ := hpre.2.2 hne
  have hvar : ∀ i : Fin 32, i.val ∈ keepS → (fsJ.env e m).vars i = e.reg i := fun i hi =>
    (envS_var shapeFJ e m i).trans (hreg' i (by revert hi; revert i; decide))
  refine ⟨?_, by show l.S.steps - 0 ≤ 14; omega, fun m' hm' he hso => ?_⟩
  · rw [hob]; simp only [List.mem_singleton, forall_eq]
    exact ret_oblig_S (hvar 1 (by decide)) hpre.1
  rw [hex] at he ⊢
  have e0 : (fsJ.env e m).base 0 = chunks e + 16 := by
    show m.reg 10 + 16 = _; rw [h10]
  have e1 : (fsJ.env e m).base 1 = e.reg 2 - 16 := by
    show m.reg 2 - 16 = _; rw [hreg' 2 (by decide)]
  have hc8 := hR.2; unfold Layout.ramHi at hc8
  have hs16 := sp16 hstk
  have hshi := hstk.2.2.1; unfold Layout.ramHi at hshi
  have hslo := hstk.2.1; unfold Layout.ramLo at hslo
  have hret : Returns e m' := returns_S hm' hkeep hvar
    (by rw [Match.reg_of hm' 2 _ h2]; show (fsJ.env e m).base 1 + BitVec.ofInt 64 16 = _
        rw [e1]; simp [BitVec.sub_add_cancel]) he
  have hwo := written_only hm rfl hm' hreg hso
  refine ⟨hret, fun a ha => ?_, fun _ => ?_⟩
  · rw [hwo a ?_, hmem]
    rintro ⟨w, hwm, j, hj1, hj2, rfl⟩
    have hw' := List.all_eq_true.mp hw w hwm
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw'
    rcases hw' with ⟨hr, hn⟩ | ⟨⟨hr, ho⟩, hn⟩
    · refine absurd (.inr ?_) ha; rw [hr, e1]
      exact inRange_add (n := 16) (by rw [hs16]; omega) (by omega)
    · refine absurd (.inl ⟨hne, ?_⟩) ha; rw [hr, e0]
      exact inRange_add (n := 8) (by omega) (by omega)
  · have h := word_cst (wf_regions hwf hreg) hm' (r := 0) (off := 0) (R := wordR)
      (by rw [hreg]; rfl) (by show 0 + 8 ≤ 8; decide)
    rw [show (fsJ.env e m).base 0 + BitVec.ofNat 64 0 = chunks e + 16 by rw [e0]; simp] at h
    rw [h]; exact hv

theorem used_eval {e m : Machine} (hA : fsAJ e m) :
    (Sym.init 0 0 8).eval (envS shapeFJ e m) = used e := by
  have hcut := FS.cut_8 e m hA
  have hwf : Env.WF (envS shapeFJ e m) SFJ := hcut.1
  have hm : Match (envS shapeFJ e m) SFJ m := hcut.2.1
  have h := word_cst hwf hm (r := 0) (off := 0) (R := wordR) rfl (by show 0 + 8 ≤ 8; decide)
  obtain ⟨-, -, hmem, -, h10, -⟩ := hA
  rw [show (envS shapeFJ e m).base 0 + BitVec.ofNat 64 0 = chunks e + 16 by
    show m.reg 10 + 16 + _ = _; rw [h10]; simp] at h
  rw [show readConst SFJ 0 0 8 = Sym.init 0 0 8 by decide] at h
  rw [← h]; unfold used chunks word; rw [load_same hmem]

theorem fsJ_vars {e m : Machine} (hA : fsAJ e m) :
    (envS shapeFJ e m).vars 11 = e.reg 11 ∧ (envS shapeFJ e m).vars 12 = e.reg 12 ∧
    (envS shapeFJ e m).base 0 + BitVec.ofInt 64 (-16) = chunks e := by
  obtain ⟨-, -, -, hreg, h10, -⟩ := hA
  refine ⟨(envS_var shapeFJ e m 11).trans (hreg 11 (by decide)),
    (envS_var shapeFJ e m 12).trans (hreg 12 (by decide)), ?_⟩
  show m.reg 10 + 16 + _ = _; rw [h10]; simp; bv_omega

theorem FS.leaf_8_0 :
    LeafGoal FS.plan FS.plan.cuts[1]! (FS.plan.leaves addr% FS + 0x8)[0]! := by
  leaf_intro
  refine fsLeafJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) fun e m hA hc => ?_
  obtain ⟨h11, h12, hb⟩ := fsJ_vars hA
  have hu := used_eval hA
  have c := hc _ (List.mem_singleton_self _)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_ptr, BinOp.eval, bne_iff_ne, ne_eq,
    h11, h12, hb, hu] at c
  rw [show readConst _ 0 0 8 = Sym.init 0 0 8 by decide, hu, if_neg (by rwa [BitVec.add_comm])]

theorem FS.leaf_8_1 :
    LeafGoal FS.plan FS.plan.cuts[1]! (FS.plan.leaves addr% FS + 0x8)[1]! := by
  leaf_intro
  refine fsLeafJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) fun e m hA hc => ?_
  obtain ⟨h11, h12, hb⟩ := fsJ_vars hA
  have hu := used_eval hA
  have c := hc _ (List.mem_singleton_self _)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_ptr, BinOp.eval, beq_iff_eq,
    h11, h12, hb, hu] at c
  rw [show readConst _ 0 0 8 = Sym.bin .sub (.var 11) (.ptr 0 (-16)) by decide,
    if_pos (by rwa [BitVec.add_comm])]
  simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_ptr, BinOp.eval, h11, hb]

zesu_assemble FS

theorem FS.fs_spec_image : Spec FS.image freeEntry FS.bound FreePre FreePost := fun m hpc hpre =>
  FS.reach fsE (by simp [FS.plan, fsPlan]) m m ⟨rfl, hpc, hpre⟩

theorem FS.fs_spec_of (img : Image) (h : FS.image.Sub img) : FS.Contract img :=
  Spec.of_sub h FS.fs_spec_image fun _ hp => hp

end ZesuExec.Fn.Scratch
