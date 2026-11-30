import ZesuExec.Fn.Interp.Vc
import ZesuExec.Fn.MergeInPlace.Lemmas
import ZesuExec.Fn.MergeInPlace.Steps
import ZesuExec.Vc.Tactics

/-!
# `runDispatch`: lemmas for the cut lemmas and leaves

* `u64` and the bytes it reads; `init` loads of an entry environment as `u64`;
* `cutH_facts`: what `CutOK` needs at every cut whose state is `SH`;
* the table: `tgt_mem` (every opcode's word is a handler head).
-/

namespace ZesuExec.Fn.Interp
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Machine
open ZesuExec.Fn.MergeInPlace (w FrameU64 match_ovL byteList_shift byteOf_byteList' ovL)

/-! ## Bytes -/

theorem w_add (a : Word) (i j : Nat) : a + w i + w j = a + w (i + j) := by
  simp only [w, BitVec.ofNat_add, BitVec.add_assoc]

/-- The `n ≤ 8` bytes at `base + off` of an entry environment's region `k`. -/
theorem init_u64 (mh : Machine) (regs : List (Word × Nat)) (k off : Nat) :
    (Sym.init k off 8).eval (entryEnv mh regs) = u64 mh ((regs.getD k (0, 0)).1 + w off) := by
  simp only [Sym.eval, u64]
  congr 1
  apply byteList_shift
  intro t _
  simp only [Env.byte0, entryEnv, bt, Nat.zero_add, w_add]

theorem init1_bt (mh : Machine) (regs : List (Word × Nat)) (k off : Nat) :
    (Sym.init k off 1).eval (entryEnv mh regs) = w (bt mh ((regs.getD k (0, 0)).1 + w off)).toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [Sym.eval, byteList, ofBytesLE, Env.byte0, entryEnv, bt]

/-- Byte `t < 8` of the `u64` at `a`, when the eight bytes are present. -/
theorem mem_u64 {m : Machine} {a : Word} (h : ∀ t < 8, (m.mem (a + w t)).isSome) {t : Nat}
    (ht : t < 8) : m.mem (a + w t) = some (byteOf (u64 m a) t) := by
  unfold u64
  rw [byteOf_byteList' (by omega) ht]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h t ht)
  simp [bt, hb]

theorem u64_of {m : Machine} {a : Word} {v : Word} (h : ∀ t < 8, m.mem (a + w t) = some (byteOf v t)) :
    u64 m a = v := by
  unfold u64
  rw [← ZesuExec.Sym.ofBytesLE_bytes8 v]
  congr 1
  apply byteList_shift
  intro t ht
  simp [bt, h t ht]

theorem u64_congr {m m' : Machine} {a : Word} (h : ∀ t < 8, m'.mem (a + w t) = m.mem (a + w t)) :
    u64 m' a = u64 m a := by
  unfold u64; congr 1; apply byteList_shift; intro t ht; simp [bt, h t ht]

theorem bt_congr {m m' : Machine} {a : Word} (h : m'.mem a = m.mem a) : bt m' a = bt m a := by
  simp [bt, h]

/-! ## The table -/

set_option maxRecDepth 100000 in
/-- Every opcode's table word is a handler head of the plan. -/
theorem tgt_mem : ∀ op < 256, tgt op ∈ handlers := by decide +kernel

theorem tbl_present : ∀ j < 2048, (zesuImage.rodataByte? (tbl + j)).isSome := by decide +kernel

theorem tbl_range : Layout.rodataLo ≤ tbl ∧ tbl + 2048 ≤ Layout.rodataHi := by decide

/-! ## Regions -/

section
variable {σ : Sig} {mh : Machine}

/-- The five regions of `SH`. -/
def shapeFull (σ : Sig) (mh : Machine) : Shape :=
  [((σ.frame, fs), frameR), ((σ.I, 688), interpR), ((σ.C, 16), ctxR),
    ((codePtr mh σ.I, (codeLen mh σ.I).toNat), codeR), ((w tbl, 2048), tableR)]

theorem lay_ram (h : Lay σ mh) : ∀ p ∈ regs6 σ mh, Layout.ramLo ≤ p.1.toNat ∧ p.1.toNat + p.2 ≤ Layout.ramHi := by
  intro p hp
  have := h.2.2.2.1 p hp
  simp [writable, inRange] at this; exact this

theorem lay_regionOk (h : Lay σ mh) : ∀ p ∈ shapeFull σ mh, RegionOk p := by
  have hr := lay_ram h
  have hw := h.2.2.2.1
  simp only [shapeFull, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨by simp [frameR], h.2.1,
      by simpa [frameR] using hw (σ.frame, fs) (by simp [regs6])⟩
  · exact ⟨by simp [interpR], by simp [interpR, Nat.mod_one],
      by simpa [interpR] using hw (σ.I, 688) (by simp [regs6])⟩
  · have := hw _ (show (σ.C, 16) ∈ regs6 σ mh by simp [regs6])
    refine ⟨by simp [ctxR], by simp [ctxR, Nat.mod_one], ?_⟩
    simp [ctxR, readable, writable, inRange] at this ⊢; omega
  · have := hw _ (show (codePtr mh σ.I, (codeLen mh σ.I).toNat) ∈ regs6 σ mh by simp [regs6])
    refine ⟨by simp [codeR], by simp [codeR, Nat.mod_one], ?_⟩
    simp [codeR, readable, writable, inRange] at this ⊢; omega
  · refine ⟨by simp [tableR], by simp [tableR, Nat.mod_one], ?_⟩
    have := tbl_range
    simp [tableR, readable, inRange, w]
    left; unfold Layout.rodataLo Layout.rodataHi at *; omega

theorem lay_disj (h : Lay σ mh) : ((shapeFull σ mh).map (·.1)).Pairwise Disjoint := by
  have hp := h.2.2.1
  have hr := lay_ram h
  have ht := tbl_range
  have hT : ∀ p ∈ regs6 σ mh, Disjoint p (w tbl, 2048) := by
    intro p hp'
    have := hr p hp'
    unfold Disjoint; right
    simp only [w, BitVec.toNat_ofNat]
    unfold Layout.ramLo Layout.rodataHi at *
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have t0 := hT (σ.frame, fs) (by simp [regs6])
  have t1 := hT (σ.I, 688) (by simp [regs6])
  have t2 := hT (σ.C, 16) (by simp [regs6])
  have t3 := hT (codePtr mh σ.I, (codeLen mh σ.I).toNat) (by simp [regs6])
  simp only [regs6, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hp
  have d01 := hp.1.1; have d02 := hp.1.2.1; have d03 := hp.1.2.2.1
  have d12 := hp.2.1.1; have d13 := hp.2.1.2.1; have d23 := hp.2.2.1.1
  show List.Pairwise Disjoint [(σ.frame, fs), (σ.I, 688), (σ.C, 16),
    (codePtr mh σ.I, (codeLen mh σ.I).toNat), (w tbl, 2048)]
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons (fun _ h => absurd h List.not_mem_nil) .nil)))) <;>
    simp only [List.forall_mem_cons]
  · exact ⟨d01, d02, d03, t0, fun _ h => absurd h List.not_mem_nil⟩
  · exact ⟨d12, d13, t1, fun _ h => absurd h List.not_mem_nil⟩
  · exact ⟨d23, t2, fun _ h => absurd h List.not_mem_nil⟩
  · exact ⟨t3, fun _ h => absurd h List.not_mem_nil⟩

theorem lay_present (h : Lay σ mh) :
    ∀ r j, r < 5 → j < (((shapeFull σ mh).map (·.1)).getD r (0, 0)).2 →
      (mh.mem ((((shapeFull σ mh).map (·.1)).getD r (0, 0)).1 + w j)).isSome := by
  intro r j hr hj
  have hpr := h.2.2.2.2
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    simp only [shapeFull, List.map_cons, List.map_nil, List.getD_cons_succ,
      List.getD_cons_zero] at hj ⊢
  · exact hpr (σ.frame, fs) (by simp [regs6]) j hj
  · exact hpr (σ.I, 688) (by simp [regs6]) j hj
  · exact hpr (σ.C, 16) (by simp [regs6]) j hj
  · exact hpr (codePtr mh σ.I, (codeLen mh σ.I).toNat) (by simp [regs6]) j hj
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (tbl_present j hj)
    have := h.1 _ _ hb
    rw [show w tbl + w j = BitVec.ofNat 64 (tbl + j) by simp [w, BitVec.ofNat_add], this]; rfl

theorem ofInt_zero_add (b : Word) : b + BitVec.ofInt 64 (0 : Int) = b := by simp

theorem frame_fs (σ : Sig) : σ.frame + BitVec.ofInt 64 (fs : Int) = σ.m.reg 2 := by
  unfold Sig.frame; rw [BitVec.ofInt_natCast]; exact BitVec.sub_add_cancel _ _

/-- The known words of `SH` hold. -/
theorem known_H (h : Inv σ mh) : ∀ k ∈ headKnown, ∀ t < k.n,
    (envH σ mh).byte0 k.r (k.off + t) = byteOf (k.v.eval (envH σ mh)) t := by
  have hpr := h.lay.2.2.2.2
  have hC : ∀ t < 8, (mh.mem (σ.C + w t)).isSome := fun t ht =>
    hpr (σ.C, 16) (by simp [regs6]) t (by omega)
  have hI : ∀ t < 8, (mh.mem (σ.I + w 432 + w t)).isSome := fun t ht => by
    rw [w_add]; exact hpr (σ.I, 688) (by simp [regs6]) _ (by omega)
  simp only [headKnown, List.mem_cons, List.not_mem_nil, or_false]
  rintro k (rfl | rfl | rfl) t ht
  · simp only [envH, shapeH, Env.byte0, entryEnv, List.getD_cons_succ, List.getD_cons_zero,
      Nat.zero_add, Sym.eval_ptr, Env.base, ofInt_zero_add]
    rw [mem_u64 hC ht, h.fld.1]; rfl
  · simp only [envH, shapeH, Env.byte0, entryEnv, List.getD_cons_succ, List.getD_cons_zero,
      Sym.eval_ptr, Env.base, ofInt_zero_add]
    rw [← w_add, mem_u64 hI ht]; rfl
  · simp only [envH, shapeH, Env.byte0, entryEnv, List.getD_cons_succ, List.getD_cons_zero,
      Sym.eval_var]
    rw [← w_add, mem_u64 (fun t ht => by rw [w_add]; exact hpr (σ.I, 688) (by simp [regs6]) _ (by omega)) ht,
      show mh.reg (Fin.ofNat 32 22) = codeLen mh σ.I from h.rg.2.2.2.2.2.1]
    rfl

/-- What `CutOK` needs at every cut with state `SH`. -/
theorem cutH_facts (h : Inv σ mh) : Env.WF (envH σ mh) SH ∧ Match (envH σ mh) SH mh := by
  refine ⟨entry_wf (ov := ovL headRegs) (ks := headKnown) (shapeFull σ mh) (lay_regionOk h.lay)
    (lay_disj h.lay), match_ovL ?_ ?_ (known_H h)⟩
  · obtain ⟨h2, h8, h9, h18, h21, -, h24, -⟩ := h.rg
    simp only [headRegs, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp only [Sym.eval_ptr, Env.base, entryEnv, shapeH, List.getD_cons_succ,
        List.getD_cons_zero, ofInt_zero_add, frame_fs]
    · exact h2.symm
    · exact h8.symm
    · exact h9.symm
    · exact h18.symm
    · exact h21.symm
    · exact h24.symm
  · intro r j hr hj
    exact lay_present h.lay r j (by simpa [SH, entryState, baseRegions] using hr) hj

end

end ZesuExec.Fn.Interp


