import ZesuExec.Fn.Interp.Lemmas

/-!
# `runDispatch`: exits shared by every handler (plan S34 step 3)

* `*_eq`: everything `absF`, `Inv` and the assertions read of memory, under equal memories;
* `inv_same`: `Inv` across a leaf that writes no memory and keeps the loop registers;
* `epi_goal`: the exit to the epilogue of a halted frame;
* `jump_goal`: the computed goto to the handler of the frame's opcode (`tgt_mem`).
-/

namespace ZesuExec.Fn.Interp
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Machine
open ZesuExec.Fn.MergeInPlace (w FrameU64 ovL)

section
variable {m m' mh : Machine}

theorem bt_eq (h : m'.mem = m.mem) : bt m' = bt m := by funext a; simp [bt, h]
theorem u64_eq (h : m'.mem = m.mem) : u64 m' = u64 m := by funext a; simp [u64, bt_eq h]

theorem slot_eq (h : m'.mem = m.mem) (I : Word) : slot m' I = slot m I := by
  funext k; simp only [slot, limb, dataF, fld, u64_eq h]

theorem memB_eq (h : m'.mem = m.mem) (I : Word) : memB m' I = memB m I := by
  funext j; simp only [memB, memLen, memPtr, fld, u64_eq h, bt_eq h]

/-- `m'` with `m`'s registers and `pc` is `m`. -/
theorem with_mem (h : m'.mem = m.mem) : ({ m' with regs := m.regs, pc := m.pc } : Machine) = m := by
  cases m; cases m'; simp_all

theorem absF_eq (h : m'.mem = m.mem) (I : Word) : absF m' I = absF m I := by
  calc absF m' I = absF { m' with regs := m.regs, pc := m.pc } I := rfl
    _ = absF m I := by rw [with_mem h]

theorem fields_eq (h : m'.mem = m.mem) (I : Word) :
    codePtr m' I = codePtr m I ∧ codeLen m' I = codeLen m I ∧ dataF m' I = dataF m I ∧
    lenF m' I = lenF m I ∧ gasF m' I = gasF m I ∧ pcF m' I = pcF m I ∧ capF m' I = capF m I ∧
    memPtr m' I = memPtr m I ∧ memLen m' I = memLen m I ∧ memCap m' I = memCap m I ∧
    contB m' I = contB m I ∧ pendB m' I = pendB m I ∧ tagB m' I = tagB m I ∧
    specB m' I = specB m I := by
  simp only [codePtr, codeLen, dataF, lenF, gasF, pcF, capF, memPtr, memLen, memCap, contB, pendB,
    tagB, specB, fld, u64_eq h, bt_eq h, and_self]

/-- The registers `Inv` reads. -/
def loopRegs : List Nat := [2, 8, 9, 18, 19, 21, 22, 24]

theorem inv_same {σ : Sig} (hI : Inv σ mh) (hm : m'.mem = mh.mem)
    (hr : ∀ i ∈ loopRegs, m'.reg (Fin.ofNat 32 i) = mh.reg (Fin.ofNat 32 i)) : Inv σ m' := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := fields_eq hm σ.I
  have hu := u64_eq hm
  obtain ⟨hpre, ⟨h2, h8, h9, h18, h21, h22, h24, h19, hsv⟩, hlay, hfld, hpend, hcode, hdata, hso⟩ := hI
  simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr
  obtain ⟨r2, r8, r9, r18, r19, r21, r22, r24⟩ := hr
  refine ⟨hpre, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact r2.trans h2
  · exact r8.trans h8
  · exact r9.trans h9
  · exact r18.trans h18
  · rw [e1]; exact r21.trans h21
  · rw [e2]; exact r22.trans h22
  · exact r24.trans h24
  · rw [e14]; exact r19.trans h19
  · intro s hs t ht; rw [hm]; exact hsv s hs t ht
  · obtain ⟨hro, hal, hdj, hram, hpr⟩ := hlay
    have hr6 : regs6 σ m' = regs6 σ mh := by simp only [regs6, e1, e2, e3, e8, e10]
    refine ⟨fun a b hb => ?_, hal, hr6 ▸ hdj, hr6 ▸ hram, ?_⟩
    · rw [hm]; exact hro a b hb
    · rw [hr6]; intro p hp j hj; rw [hm]; exact hpr p hp j hj
  · obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hfld
    exact ⟨by rw [hu]; exact f1, by rw [e13]; exact f2, by rw [e7]; exact f3, by rw [e4]; exact f4,
      by rw [e9, e10]; exact f5, by rw [e9]; exact f6⟩
  · rw [e12]; exact hpend
  · rw [e1, e2]; exact hcode
  · rw [e3]; exact hdata
  · intro a ha; rw [hm]; exact hso a ha

end

/-! ## Opcodes -/

theorem codeL_getD (m : Machine) (I : Word) (p : Nat) :
    (codeL m I).getD p 0 = if p < (codeLen m I).toNat then (bt m (codePtr m I + w p)).toNat else 0 := by
  unfold codeL
  split
  · rename_i h; simp [List.getD_eq_getElem?_getD, h]
  · rename_i h; simp [List.getD_eq_getElem?_getD, List.getElem?_range, h]

theorem op_lt (m : Machine) (I : Word) : (absF m I).op < 256 := by
  simp only [Frame.op, absF, codeL_getD]
  split
  · exact (bt m _).isLt
  · omega

/-! ## Exits -/

theorem cuts_eq : RD.plan.cuts = cE :: cDisp :: cEpi :: handlers.map cH ++ [cAddB, cAddD, cPushB, cPushD] := rfl

theorem epi_goal {σ : Sig} {m' : Machine} {rem : Nat} (hI : Inv σ m') (hpc : m'.pc.toNat = epi)
    (hrun : (absF m' σ.I).running = false) (hF : ∃ F, Steps (F0 σ) F ∧ Sim F (absF m' σ.I))
    (hb : 32 ≤ rem) : ExitGoal RD.plan σ m' rem (.at epi) := by
  apply ExitGoal.at_cut rfl
  exact ⟨cEpi, by rw [cuts_eq]; simp, hpc, ⟨hI, hpc, hrun, hF⟩, hb⟩

theorem jump_goal {σ : Sig} {m' : Machine} {rem : Nat} {t : Sym} (hI : Inv σ m')
    (hpc : m'.pc.toNat = tgt (absF m' σ.I).op) (hrun : contB m' σ.I ≠ 0)
    (hs : Steps (F0 σ) (absF m' σ.I)) (hb : bud 200 σ m' ≤ rem) :
    ExitGoal RD.plan σ m' rem (.jumpInd t) := by
  have hmem := tgt_mem _ (op_lt m' σ.I)
  refine ⟨cH (tgt (absF m' σ.I).op), ?_, hpc, ⟨hI, hpc, hrun, hs, rfl⟩, hb⟩
  rw [cuts_eq]
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
  exact .inr (.inr (.inr (.inl ⟨_, hmem, rfl⟩)))

/-! ## Values in `envH` -/

section
variable {σ : Sig} {mh : Machine}

theorem envH_init8 (off : Nat) : (Sym.init 1 off 8).eval (envH σ mh) = fld mh σ.I off := by
  simp only [envH, init_u64, shapeH, List.getD_cons_succ, List.getD_cons_zero, fld]

theorem envH_init1 (off : Nat) :
    (Sym.init 1 off 1).eval (envH σ mh) = w (bt mh (σ.I + w off)).toNat := by
  simp only [envH, init1_bt, shapeH, List.getD_cons_succ, List.getD_cons_zero]

theorem envH_var (i : Nat) : (Sym.var i).eval (envH σ mh) = mh.reg (Fin.ofNat 32 i) := rfl

/-- The code byte at `pc`. -/
theorem envH_code (x : Sym) :
    (Sym.initx 3 0 x 1 1).eval (envH σ mh) =
      w (bt mh (codePtr mh σ.I + w (x.eval (envH σ mh)).toNat)).toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [Sym.eval, byteList, ofBytesLE, Env.byte0, envH, entryEnv, shapeH, bt]

theorem handlers_even : ∀ p ∈ handlers, p < 2 ^ 64 ∧ p % 4 = 0 ∧
    w p &&& BitVec.ofNat 64 18446744073709551614 = w p := by decide

/-- The table word of an opcode. -/
theorem envH_table (hro : RodataLoaded zesuImage mh) {x : Sym} (hx : (x.eval (envH σ mh)).toNat < 256) :
    (Sym.initx 4 0 x 8 8).eval (envH σ mh) = w (tgt (x.eval (envH σ mh)).toNat) := by
  have ht := tbl_present
  have e0 : (Sym.initx 4 0 x 8 8).eval (envH σ mh) =
      ofBytesLE (byteList ((envH σ mh).byte0 4) (0 + 8 * (x.eval (envH σ mh)).toNat) 8) := rfl
  rw [e0]
  generalize (x.eval (envH σ mh)).toNat = k at hx ⊢
  simp only [tgt, w, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  congr 1
  apply ZesuExec.Fn.MergeInPlace.byteList_shift
  intro t htt
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (ht (8 * k + t) (by omega))
  rw [← Nat.add_assoc] at hb
  have e := hro _ _ hb
  have ea : (envH σ mh).byte0 4 (0 + 8 * k + t) = (mh.mem (BitVec.ofNat 64 (tbl + 8 * k + t))).getD 0 := by
    simp only [Env.byte0, envH, entryEnv, shapeH, List.getD_cons_succ, List.getD_cons_zero,
      Nat.zero_add, w]
    rw [← BitVec.ofNat_add, Nat.add_assoc]
  rw [ea, e]
  simp [hb]

/-- The computed goto's target. -/
theorem target_eval (hro : RodataLoaded zesuImage mh) {x : Sym} (hx : (x.eval (envH σ mh)).toNat < 256) :
    (Sym.bin .and (.initx 4 0 x 8 8) (.lit 18446744073709551614)).eval (envH σ mh) =
      w (tgt (x.eval (envH σ mh)).toNat) := by
  rw [Sym.eval_bin, envH_table hro hx, Sym.eval_lit]
  exact (handlers_even _ (tgt_mem _ hx)).2.2

end

end ZesuExec.Fn.Interp
