import ZesuExec.Fn.Interp.Exits

/-!
# `runDispatch`: the dispatch (plan S34 step 3)

The joins `D` after `ADD` and `PUSH1` (`addD`, `push1D`) and the dispatch head `disp` run the
same code: `continue_execution` zero → the epilogue; `pending` set → the epilogue (impossible
under `Inv`); else the computed goto through `RD.jt0` to the handler of the frame's opcode
(`jump_goal`), or of `STOP` past the end of the code. The epilogue returns (`epi_post`).
-/

namespace ZesuExec.Fn.Interp
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Machine
open ZesuExec.Fn.MergeInPlace (w FrameU64 ovL mem_nowrite)

section
variable {σ : Sig} {mh m' : Machine}

theorem reg_keep {env : Env} {S lS : SState} (hm : Match env S mh) (hm' : Match env lS m') {i : Nat}
    (hi : i < 32) (h : lS.reg i = S.reg i) : m'.reg (Fin.ofNat 32 i) = mh.reg (Fin.ofNat 32 i) := by
  have a := hm'.regs ⟨i, hi⟩
  have b := hm.regs ⟨i, hi⟩
  simp only at a b
  rw [show (Fin.ofNat 32 i : Fin 32) = ⟨i, hi⟩ from Fin.ext (by simp [Nat.mod_eq_of_lt hi]), ← a, ← b, h]

/-- Bytes of `SH`'s writable regions are present. -/
theorem presH (hI : Inv σ mh) : ∀ a, InWritable (envH σ mh) SH a → (mh.mem a).isSome := by
  rintro a ⟨r, R, j, hR, -, hj, he⟩
  subst he
  have hr : r < 5 := (List.getElem?_eq_some_iff.mp hR).1
  exact lay_present hI.lay r j hr hj

/-- A leaf from an `SH` cut that writes nothing leaves memory alone. -/
theorem memH {lS : SState} (hI : Inv σ mh) (hm' : Match (envH σ mh) lS m')
    (hso : SameOutside (InWritable (envH σ mh) SH) mh m') (hmem : lS.mem = [])
    (hlen : lS.regions.length = 5) : m'.mem = mh.mem :=
  funext (mem_nowrite hm' hso hmem (by rw [hlen]; rfl) (presH hI))

theorem bud_le {r r' : Nat} {g : Nat} (h : r' + g ≤ r) (σ : Sig) (mh : Machine) :
    bud r' σ mh + g ≤ bud r σ mh := by unfold bud; omega

theorem byte_ne_zero {b : Byte} (h : (w b.toNat == BitVec.ofNat 64 0) = false) : b ≠ 0 := by
  intro hb; subst hb; simp at h

theorem byte_eq_zero {b : Byte} (h : (w b.toNat == BitVec.ofNat 64 0) = true) : b = 0 := by
  simp only [beq_iff_eq] at h
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h
  simp [w] at this; rw [Nat.mod_eq_of_lt (by have := b.isLt; omega)] at this; simpa using this

theorem pend_of {b : Byte} (h : (w b.toNat &&& BitVec.ofNat 64 3 == BitVec.ofNat 64 0) = false)
    (hp : b &&& 3 = 0) : False := by
  apply absurd h; simp only [Bool.not_eq_false, beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat hp
  simp [w, BitVec.toNat_and] at this ⊢
  rw [Nat.mod_eq_of_lt (by have := b.isLt; omega)]; exact this

end

/-! ## The join leaves -/

set_option maxHeartbeats 400000

/-- `continue_execution = 0`: the epilogue. -/
theorem d_halt {rem : Nat} {σ : Sig} {mh m' : Machine} (hI : Inv σ mh)
    (hF : ∃ F, Steps (F0 σ) F ∧ Sim F (absF mh σ.I)) (hc : contB mh σ.I = 0)
    (hmem : m'.mem = mh.mem) (hr : ∀ i ∈ loopRegs, m'.reg (Fin.ofNat 32 i) = mh.reg (Fin.ofNat 32 i))
    (hpc : m'.pc.toNat = epi) (hb : 32 ≤ rem) : ExitGoal RD.plan σ m' rem (.at epi) := by
  have e := absF_eq hmem σ.I
  refine epi_goal (inv_same hI hmem hr) hpc ?_ (by rw [e]; exact hF) hb
  rw [e]; simp [absF, hc]


/-- The frame of a join with `continue_execution ≠ 0` is running and reached by `Steps`. -/
theorem run_of {σ : Sig} {mh : Machine} (hF : ∃ F, Steps (F0 σ) F ∧ Sim F (absF mh σ.I))
    (hc : contB mh σ.I ≠ 0) : Steps (F0 σ) (absF mh σ.I) := by
  obtain ⟨F, hs, hsim⟩ := hF
  unfold Sim at hsim
  split at hsim
  · rw [hsim]; exact hs
  · exact absurd (by simpa [absF] using hsim.1) hc

/-- The computed goto from a state whose memory is the join's. -/
theorem d_jump {rem : Nat} {σ : Sig} {mh m' : Machine} {t : Sym} (hI : Inv σ mh)
    (hs : Steps (F0 σ) (absF mh σ.I)) (hc : contB mh σ.I ≠ 0)
    (hmem : m'.mem = mh.mem) (hr : ∀ i ∈ loopRegs, m'.reg (Fin.ofNat 32 i) = mh.reg (Fin.ofNat 32 i))
    (hpc : m'.pc = w (tgt (absF mh σ.I).op)) (hb : bud 200 σ mh ≤ rem) :
    ExitGoal RD.plan σ m' rem (.jumpInd t) := by
  have e := absF_eq hmem σ.I
  have hf := fields_eq hmem σ.I
  have hlt := (handlers_even _ (tgt_mem _ (op_lt mh σ.I))).1
  refine jump_goal (inv_same hI hmem hr) ?_ ?_ (by rw [e]; exact hs) ?_
  · rw [hpc, e]; simp [w, Nat.mod_eq_of_lt hlt]
  · rw [hf.2.2.2.2.2.2.2.2.2.2.1]; exact hc
  · unfold bud at hb ⊢; rw [hf.2.2.2.2.1]; exact hb

/-- A join cut (`DA pc`). -/
abbrev cD (pc : Nat) : Cut Sig := ⟨pc, SH, DA pc, envH, bud 300⟩

theorem keepH {σ : Sig} {mh m' : Machine} {lS : SState} (hm : Match (envH σ mh) SH mh)
    (hm' : Match (envH σ mh) lS m') (h : (loopRegs.all fun i => lS.reg i == SH.reg i) = true) :
    ∀ i ∈ loopRegs, m'.reg (Fin.ofNat 32 i) = mh.reg (Fin.ofNat 32 i) := by
  intro i hi
  have := List.all_eq_true.mp h i hi
  simp only [beq_iff_eq] at this
  exact reg_keep hm hm' (by simp [loopRegs] at hi; omega) this

/-- Leaf 3 of a join: `continue_execution = 0`. -/
theorem D_leaf3 (pc : Nat) : LeafGoal RD.plan (cD pc) runAddD_leaves[3]! := by
  leaf_intro
  intro σ mh hA hc
  dsimp only at hA hc ⊢
  obtain ⟨hI, -, hF⟩ := hA
  obtain ⟨-, hm⟩ := cutH_facts hI
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, SBool.eval, envH_init1,
    Sym.eval_lit] at hc
  refine ⟨by simp, by unfold bud; omega, fun m' hm' he hso => ?_⟩
  exact d_halt hI hF (byte_eq_zero hc) (memH hI hm' hso rfl rfl) (keepH hm hm' (by decide)) he
    (by unfold bud; omega)

/-- Leaf 2 of a join: `pending` set, impossible under `Inv`. -/
theorem D_leaf2 (pc : Nat) : LeafGoal RD.plan (cD pc) runAddD_leaves[2]! := by
  leaf_intro
  intro σ mh hA hc
  dsimp only at hA hc ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, SBool.eval,
    envH_init1, Sym.eval_lit, Sym.eval_bin, BinOp.eval] at hc
  exact (pend_of (by simpa using hc.2) hA.1.pend).elim

/-- Leaf 1 of a join: the computed goto inside the code. -/
theorem D_leaf1 (pc : Nat) : LeafGoal RD.plan (cD pc) runAddD_leaves[1]! := by
  leaf_intro
  intro σ mh hA hc
  dsimp only at hA hc ⊢
  obtain ⟨hI, -, hF⟩ := hA
  obtain ⟨-, hm⟩ := cutH_facts hI
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, SBool.eval,
    envH_init1, envH_init8, envH_var, Sym.eval_lit, Sym.eval_bin, BinOp.eval] at hc
  obtain ⟨hcont, -, hlt⟩ := hc
  have hc0 := byte_ne_zero (by simpa using hcont)
  have h22 : mh.reg (Fin.ofNat 32 22) = codeLen mh σ.I := hI.rg.2.2.2.2.2.1
  rw [h22] at hlt
  have hlt' : (pcF mh σ.I).toNat < (codeLen mh σ.I).toNat := by
    simpa [BitVec.ult, pcF] using hlt
  have hx : ((Sym.initx 3 0 (.init 1 488 8) 1 1).eval (envH σ mh)).toNat < 256 := by
    rw [envH_code]; simp only [w, BitVec.toNat_ofNat]; have := (bt mh (codePtr mh σ.I +
      BitVec.ofNat 64 ((Sym.init 1 488 8).eval (envH σ mh)).toNat)).isLt; omega
  have hop : ((Sym.initx 3 0 (.init 1 488 8) 1 1).eval (envH σ mh)).toNat = (absF mh σ.I).op := by
    rw [envH_code, envH_init8]
    simp only [Frame.op, absF, codeL_getD, if_pos hlt', w, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (bt mh _).isLt (by decide))
  have ht := target_eval (σ := σ) hI.lay.1 hx
  rw [hop] at ht
  refine ⟨?_, by unfold bud; omega, fun m' hm' he hso => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Oblig.holds]
    refine ⟨?_, ?_, ?_⟩
    · rw [envH_init8]; simp [Env.size, envH, entryEnv, shapeH]; exact hlt'
    · show 0 + 8 * ((Sym.initx 3 0 (.init 1 488 8) 1 1).eval (envH σ mh)).toNat + 8 ≤
        (envH σ mh).size 4
      rw [show (envH σ mh).size 4 = 2048 from rfl]; omega
    · rw [ht]; have := handlers_even _ (tgt_mem _ (op_lt mh σ.I))
      simp [w, Nat.mod_eq_of_lt this.1]; exact this.2.1
  · exact d_jump hI (run_of hF hc0) hc0 (memH hI hm' hso rfl rfl) (keepH hm hm' (by decide))
      (by rw [he]; exact ht) (by unfold bud; omega)

/-- Leaf 0 of a join: past the end of the code, opcode `STOP`. -/
theorem D_leaf0 (pc : Nat) : LeafGoal RD.plan (cD pc) runAddD_leaves[0]! := by
  leaf_intro
  intro σ mh hA hc
  dsimp only at hA hc ⊢
  obtain ⟨hI, -, hF⟩ := hA
  obtain ⟨-, hm⟩ := cutH_facts hI
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, SBool.eval,
    envH_init1, envH_init8, envH_var, Sym.eval_lit, Sym.eval_bin, BinOp.eval] at hc
  obtain ⟨hcont, -, hge⟩ := hc
  have hc0 := byte_ne_zero (by simpa using hcont)
  have h22 : mh.reg (Fin.ofNat 32 22) = codeLen mh σ.I := hI.rg.2.2.2.2.2.1
  rw [h22] at hge
  have hge' : ¬ (pcF mh σ.I).toNat < (codeLen mh σ.I).toNat := by
    simpa [BitVec.ult, pcF] using hge
  have hop : (absF mh σ.I).op = 0 := by
    simp only [Frame.op, absF, codeL_getD, if_neg hge']
  have ht : (Sym.bin .and (.initx 4 0 (.lit 0) 8 8) (.lit 18446744073709551614)).eval (envH σ mh) =
      w (tgt 0) := target_eval (σ := σ) (mh := mh) hI.lay.1 (x := .lit 0) (by rw [Sym.eval_lit]; decide)
  have ht' : (Sym.bin .and (.init 4 0 8) (.lit 18446744073709551614)).eval (envH σ mh) =
      w (tgt (absF mh σ.I).op) := by
    rw [hop, ← ht]; rfl
  refine ⟨?_, by unfold bud; omega, fun m' hm' he hso => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Oblig.holds]
    rw [ht']; have := handlers_even _ (tgt_mem _ (op_lt mh σ.I))
    simp [w, Nat.mod_eq_of_lt this.1]; exact this.2.1
  · exact d_jump hI (run_of hF hc0) hc0 (memH hI hm' hso rfl rfl) (keepH hm hm' (by decide))
      (by rw [he]; exact ht') (by unfold bud; omega)

end ZesuExec.Fn.Interp
