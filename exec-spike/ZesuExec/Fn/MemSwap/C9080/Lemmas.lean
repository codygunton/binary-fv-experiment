import ZesuExec.Fn.MemSwap.C9080.Vc
import ZesuExec.Fn.MergeInPlace.Steps
import ZesuExec.Fn.MergeInPlace.Lemmas
import ZesuExec.Fn.MergeInPlace.Bytes

/-!
# `mem.swap__anon_9080`: lemmas for the cut lemmas and leaves

* frame and element facts from `Pre`; `cutE_facts`, `cutQ_facts` (what `CutOK` needs at the two
  entry cuts);
* `swapB`, `sameB`: the leaf's write list, read with `memSrc`, exchanges the two elements
  (`S0`) or leaves the one element as it was (`SQ`), checked by `decide`;
* `E_post`, `Q_post`: the return is `Post`.
-/

namespace ZesuExec.Fn.MemSwap.C9080
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Machine
open ZesuExec.Fn.MergeInPlace (ovL match_ovL keepsB keeps_of reg_at inW_entry mem_of_src memSrc)

section
variable {m : Machine}

/-! ## The frame and the elements -/

theorem pre_frame (h : Pre m) : (frame m).toNat = (m.reg 2).toNat - fs ∧
    Layout.ramLo ≤ (frame m).toNat ∧ (m.reg 2).toNat ≤ Layout.ramHi ∧
    Layout.ramLo + fs ≤ (m.reg 2).toNat := by
  obtain ⟨-, ⟨-, hlo, hhi, -⟩, -⟩ := h
  unfold frame
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  simp only [Layout.ramLo, Layout.ramHi] at hlo hhi ⊢
  have : (m.reg 2).toNat < 2 ^ 64 := (m.reg 2).isLt
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem in_frame (h : Pre m) {j : Nat} (hj : j < fs) : InRange (frame m) fs (frame m + w j) := by
  obtain ⟨hf, hlo, hhi, hsp⟩ := pre_frame h
  unfold InRange
  rw [toNat_add_ofNat (by unfold Layout.ramHi at hhi; omega)]; omega

theorem frame_ok (h : Pre m) : RegionOk ((frame m, fs), frameR) := by
  obtain ⟨hf, hlo, hhi, hsp⟩ := pre_frame h
  have := h.2.1.1
  refine ⟨by simp [frameR], ?_, ?_⟩
  · simp only [frameR]; rw [hf]; unfold fs at *; omega
  · simp [frameR, Machine.writable, Machine.inRange]; unfold Layout.ramLo Layout.ramHi at *; omega

theorem elem_fit {p : Word} (h : ElemOk m p) : p.toNat + E ≤ Layout.ramHi := by
  have := h.1
  simp [Machine.writable, Machine.inRange] at this; omega

theorem in_elem {p : Word} (h : ElemOk m p) {j : Nat} (hj : j < E) : InRange p E (p + w j) := by
  have := elem_fit h
  unfold InRange
  rw [toNat_add_ofNat (by unfold Layout.ramHi at this; omega)]; omega

theorem elem_ok {p : Word} (h : ElemOk m p) : RegionOk ((p, E), elemR) :=
  ⟨by simp [elemR], by simp [elemR, Nat.mod_one], by simpa [elemR] using h.1⟩

theorem s0_eval (b : Word) : b - w fs + BitVec.ofInt 64 (fs : Int) = b := by
  rw [BitVec.ofInt_natCast]; exact BitVec.sub_add_cancel b _

/-- An entry byte of an element, as the machine holds it. -/
theorem elem_byte {p : Word} (h : ElemOk m p) {j : Nat} (hj : j < E) :
    some ((m.mem (p + w j)).getD 0) = m.mem (p + w j) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h.2 j hj)
  rw [hb]; rfl

/-! ## Cut facts -/

theorem cutE_facts (h : Pre m) (hd : Disjoint (m.reg 10, E) (m.reg 11, E)) :
    Env.WF (env0 m) S0 ∧ Match (env0 m) S0 m := by
  have hh := h
  obtain ⟨-, hst, -, hx, hy, -, hdxf, hdyf⟩ := hh
  refine ⟨entry_wf (m := m) [((frame m, fs), frameR), ((m.reg 10, E), elemR),
      ((m.reg 11, E), elemR)] ?_ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl)
    · exact frame_ok h
    · exact elem_ok hx
    · exact elem_ok hy
  · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    unfold Disjoint at *
    refine ⟨⟨?_, ?_⟩, hd, fun _ h => h.elim⟩ <;> simp only at * <;> omega
  · refine match_ovL ?_ (fun r j hr hj => ?_) (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl)
      · simp only [Sym.eval, entryEnv, Env.base, List.getD_cons_zero]; exact s0_eval _
      · simp [Sym.eval, entryEnv, Env.base]
      · simp [Sym.eval, entryEnv, Env.base]
    · simp at hr
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
      · simpa [entryEnv, Env.base, frame] using hst.2.2.2 j (by simpa [entryEnv, Env.size] using hj)
      · simpa [entryEnv, Env.base] using hx.2 j (by simpa [entryEnv, Env.size] using hj)
      · simpa [entryEnv, Env.base] using hy.2 j (by simpa [entryEnv, Env.size] using hj)

theorem cutQ_facts (h : Pre m) (he : m.reg 10 = m.reg 11) :
    Env.WF (envQ m) SQ ∧ Match (envQ m) SQ m := by
  have hh := h
  obtain ⟨-, hst, -, hx, -, -, hdxf, -⟩ := hh
  refine ⟨entry_wf (m := m) [((frame m, fs), frameR), ((m.reg 10, E), elemR)] ?_ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    · exact frame_ok h
    · exact elem_ok hx
  · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq, List.Pairwise.nil, and_true]
    unfold Disjoint at *
    refine ⟨?_, fun _ h => h.elim⟩; simp only at *; omega
  · refine match_ovL ?_ (fun r j hr hj => ?_) (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl)
      · simp only [Sym.eval, entryEnv, Env.base, List.getD_cons_zero]; exact s0_eval _
      · simp [Sym.eval, entryEnv, Env.base]
      · simp [Sym.eval, entryEnv, Env.base, he]
    · simp at hr
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · simpa [entryEnv, Env.base, frame] using hst.2.2.2 j (by simpa [entryEnv, Env.size] using hj)
      · simpa [entryEnv, Env.base] using hx.2 j (by simpa [entryEnv, Env.size] using hj)

/-! ## The return -/

/-- The leaf's write list exchanges the elements (regions 1 and 2). -/
def swapB (ws : List Write) : Bool :=
  (List.range E).all fun j => memSrc ws 1 j == some (2, j) && memSrc ws 2 j == some (1, j)

/-- The leaf's write list leaves the element (region 1) as it was. -/
def sameB (ws : List Write) : Bool :=
  (List.range E).all fun j => memSrc ws 1 j == some (1, j)

/-- `sp` back at `frame + fs`, the other callee-saved registers kept, `pc` the return address. -/
theorem ret_of {regs : List (Word × Nat)} {lS : SState} {m' : Machine}
    (hm : Match (entryEnv m regs) lS m') (hb0 : (regs.getD 0 (0, 0)).1 = frame m)
    (hpc : m'.pc = (Sym.bin .and (.var 1) (.lit 18446744073709551614)).eval (entryEnv m regs))
    (hsp : lS.reg 2 = .ptr 0 fs) (hcs : keepsB lS ((calleeSaved.map (·.val)).erase 2) = true) :
    Returns m m' := by
  have hk := keeps_of hm (fun _ _ => rfl) hcs
  refine ⟨by rw [hpc]; rfl, fun i hi => ?_⟩
  by_cases h2 : i.val = 2
  · have : i = 2 := Fin.ext h2
    subst this
    show m'.reg (Fin.ofNat 32 2) = _
    rw [reg_at hm 2, hsp]; simp only [Sym.eval_ptr, entryEnv, Env.base, hb0]
    exact s0_eval _
  · have := hk i.val ((List.mem_erase_of_ne h2).mpr (List.mem_map.mpr ⟨i, hi, rfl⟩))
    simpa [Fin.ofNat, Nat.mod_eq_of_lt i.isLt] using this

theorem E_post {lS : SState} {m' : Machine} (h : Pre m)
    (hm : Match (env0 m) lS m') (hso : SameOutside (InWritable (env0 m) S0) m m')
    (hpc : m'.pc = (Sym.bin .and (.var 1) (.lit 18446744073709551614)).eval (env0 m))
    (hsp : lS.reg 2 = .ptr 0 fs) (hcs : keepsB lS ((calleeSaved.map (·.val)).erase 2) = true)
    (hlen : lS.regions.length = 3) (hsw : swapB lS.mem = true) : Post m m' := by
  have hx := h.2.2.2.1
  have hy := h.2.2.2.2.1
  simp only [swapB, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hsw
  refine ⟨ret_of hm rfl hpc hsp hcs, fun a ha => ?_, fun j hj => ⟨?_, ?_⟩⟩
  · apply hso; intro hw
    obtain ⟨k, R, j, hR, -, hj, rfl⟩ := inW_entry hw
    rcases k with _ | _ | _ | k
    · exact ha (.inr (.inr (in_frame h (by simpa using hj))))
    · exact ha (.inl (in_elem hx (by simpa using hj)))
    · exact ha (.inr (.inl (in_elem hy (by simpa using hj))))
    · simp at hR
  · have := mem_of_src hm (k := 1) (by omega) (by simp [env0, entryEnv, Env.size]; omega)
      (hsw j hj).1
    simp only [env0, entryEnv, Env.base, Env.byte0, List.getD_cons_succ, List.getD_cons_zero]
      at this
    rw [this]; exact elem_byte hy hj
  · have := mem_of_src hm (k := 2) (by omega) (by simp [env0, entryEnv, Env.size]; omega)
      (hsw j hj).2
    simp only [env0, entryEnv, Env.base, Env.byte0, List.getD_cons_succ, List.getD_cons_zero]
      at this
    rw [this]; exact elem_byte hx hj

theorem Q_post {lS : SState} {m' : Machine} (h : Pre m) (he : m.reg 10 = m.reg 11)
    (hm : Match (envQ m) lS m') (hso : SameOutside (InWritable (envQ m) SQ) m m')
    (hpc : m'.pc = (Sym.bin .and (.var 1) (.lit 18446744073709551614)).eval (envQ m))
    (hsp : lS.reg 2 = .ptr 0 fs) (hcs : keepsB lS ((calleeSaved.map (·.val)).erase 2) = true)
    (hlen : lS.regions.length = 2) (hsm : sameB lS.mem = true) : Post m m' := by
  have hx := h.2.2.2.1
  simp only [sameB, List.all_eq_true, List.mem_range, beq_iff_eq] at hsm
  have hkeep : ∀ j < E, m'.mem (m.reg 10 + w j) = m.mem (m.reg 10 + w j) := by
    intro j hj
    have := mem_of_src hm (k := 1) (by omega) (by simp [envQ, entryEnv, Env.size]; omega) (hsm j hj)
    simp only [envQ, entryEnv, Env.base, Env.byte0, List.getD_cons_succ, List.getD_cons_zero]
      at this
    rw [this]; exact elem_byte hx hj
  refine ⟨ret_of hm rfl hpc hsp hcs, fun a ha => ?_, fun j hj => ?_⟩
  · apply hso; intro hw
    obtain ⟨k, R, j, hR, -, hj, rfl⟩ := inW_entry hw
    rcases k with _ | _ | k
    · exact ha (.inr (.inr (in_frame h (by simpa using hj))))
    · exact ha (.inl (in_elem hx (by simpa using hj)))
    · simp at hR
  · rw [← he]; exact ⟨hkeep j hj, hkeep j hj⟩

end

end ZesuExec.Fn.MemSwap.C9080
