import ZesuExec.Fn.SortBlock.C10553.NetRuns

/-!
# `sort.block.block__anon_10553`: start states of the pair loop's byte loops (programme plan S28, P3)

The in-place pair loop swaps elements byte by byte (`mem.swap`, `blockSwap`, the reversals of the
inlined `mem.rotate`). A run of one iteration of such a loop touches the two current bytes only.
`SBK c r0 k0 r1 k1` starts there: region 0 the current byte of the first element, region 1 the
current byte of the second, region 2 the frame (`sp`, `s0`). Register `ri` addresses region `i`:

* `ki = none`: `ri` moves with the byte (`lbu x, 0(ri)`; `addi ri, ri, 1`), `ri = ptr i 0`;
* `ki = some k`: `ri` is the element's base and register `k` the byte counter (`add t, ri, k`),
  `ri = ptr i 0 − var k`, which `mkAdd` folds back to `ptr i 0` (`Sym.addFold`).
-/

namespace ZesuExec.Fn.SortBlock
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Machine
open ZesuExec.Fn.Rotate (SliceIs)

section
variable (c : Cfg)

/-- One writable byte. -/
def byteR : Region := ⟨some 1, 1, true⟩

/-- Register for region `i`: the current byte, or the base below a counter `k`. -/
def bkReg (i : Nat) : Option Nat → Sym
  | none => .ptr i 0
  | some k => .bin .sub (.ptr i 0) (.var k)

/-- A byte-swap loop: `r0`, `r1` address the two current bytes (`k0`, `k1` their counters). -/
def SBK (r0 : Nat) (k0 : Option Nat) (r1 : Nat) (k1 : Option Nat) : SState :=
  entryState (fun i => if i = r0 then some (bkReg 0 k0) else if i = r1 then some (bkReg 1 k1)
    else if i = 2 then some (.ptr 2 0) else if i = 8 then some (.ptr 2 c.fs) else none)
    [byteR, byteR, frameR c] []

/-- The current byte's address: `r`, or `r + k`. -/
def bkAddr (mh : Machine) (r : Nat) : Option Nat → Word
  | none => mh.reg (Fin.ofNat 32 r)
  | some k => mh.reg (Fin.ofNat 32 r) + mh.reg (Fin.ofNat 32 k)

def envBK (r0 : Nat) (k0 : Option Nat) (r1 : Nat) (k1 : Option Nat) (m mh : Machine) : Env :=
  entryEnv mh [(bkAddr mh r0 k0, 1), (bkAddr mh r1 k1, 1), (frame c m, c.fs)]


/-- A byte loop whose two addresses coincide (`blockSwap` of a block with itself): `r0` (counter
`k0`) and `r1` both at the one current byte; region 1 the frame. -/
def SB1 (r0 : Nat) (k0 : Option Nat) (r1 : Nat) : SState :=
  entryState (fun i => if i = r0 then some (bkReg 0 k0) else if i = r1 then some (.ptr 0 0)
    else if i = 2 then some (.ptr 1 0) else if i = 8 then some (.ptr 1 c.fs) else none)
    [byteR, frameR c] []

def envB1 (r0 : Nat) (k0 : Option Nat) (m mh : Machine) : Env :=
  entryEnv mh [(bkAddr mh r0 k0, 1), (frame c m, c.fs)]

end

section
variable {c : Cfg} {m mh : Machine}

theorem bkReg_eval (mh : Machine) (L : List (Word × Nat)) (i r : Nat) (k : Option Nat)
    (hb : (L.getD i (0, 0)).1 = bkAddr mh r k) :
    (bkReg i k).eval (entryEnv mh L) = mh.reg (Fin.ofNat 32 r) := by
  have h0 : BitVec.ofInt 64 (0 : Int) = 0#64 := rfl
  cases k with
  | none =>
    rw [bkReg, Sym.eval_ptr]
    simp only [entryEnv, Env.base, hb, bkAddr, h0]
    exact BitVec.add_zero _
  | some k =>
    rw [bkReg, Sym.eval_bin, Sym.eval_ptr, Sym.eval_var]
    show ((entryEnv mh L).base i + BitVec.ofInt 64 0) - (entryEnv mh L).vars k = _
    simp only [entryEnv, Env.base, hb, bkAddr, h0]
    rw [BitVec.add_zero]; exact BitVec.add_sub_cancel _ _

/-- The cut facts of a byte loop: the two current bytes are distinct item bytes `qx`, `qy`. -/
theorem cutBK_facts {r0 r1 : Nat} {k0 k1 : Option Nat} {qx qy : Nat} {G : Nat → Nat → Byte}
    (h : PreI c m) (hc : Common c m mh)
    (h0 : r0 < 32) (h1 : r1 < 32) (h01 : r0 ≠ r1) (h02 : r0 ≠ 2) (h08 : r0 ≠ 8)
    (h12 : r1 ≠ 2) (h18 : r1 ≠ 8) (hx : qx < c.E * len m) (hy : qy < c.E * len m) (hxy : qx ≠ qy)
    (hs : SliceIs c.E (len m) (ptr m) mh G)
    (hbx : bkAddr mh r0 k0 = ptr m + w qx) (hby : bkAddr mh r1 k1 = ptr m + w qy) :
    Env.WF (envBK c r0 k0 r1 k1 m mh) (SBK c r0 k0 r1 k1) ∧
      Match (envBK c r0 k0 r1 k1 m mh) (SBK c r0 k0 r1 k1) mh := by
  have hfs := c.fs_le
  obtain ⟨-, h2, h8, -, hpres, -⟩ := hc
  have hfit := pre_hfit h
  have hram := pre_ram h
  have hd := h.2.2.2.2.2.2.1
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  have hxn : (ptr m + w qx).toNat = (ptr m).toNat + qx := toNat_add_ofNat (by omega)
  have hyn : (ptr m + w qy).toNat = (ptr m).toNat + qy := toNat_add_ofNat (by omega)
  refine ⟨entry_wf (m := mh) [((bkAddr mh r0 k0, 1), byteR), ((bkAddr mh r1 k1, 1), byteR),
    ((frame c m, c.fs), frameR c)] ?_ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl)
    · refine ⟨by simp [byteR], by simp [byteR, Nat.mod_one], ?_⟩
      simp only [byteR, if_true]
      rw [hbx]; simp only [Machine.writable, Machine.inRange, hxn, Bool.and_eq_true, decide_eq_true_eq]
      unfold Layout.ramLo Layout.ramHi at *; omega
    · refine ⟨by simp [byteR], by simp [byteR, Nat.mod_one], ?_⟩
      simp only [byteR, if_true]
      rw [hby]; simp only [Machine.writable, Machine.inRange, hyn, Bool.and_eq_true, decide_eq_true_eq]
      unfold Layout.ramLo Layout.ramHi at *; omega
    · exact frame_regionOk h
  · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons,
      forall_eq_or_imp, forall_eq, List.not_mem_nil, List.Pairwise.nil, and_true, Disjoint,
      false_implies, implies_true]
    rw [hbx, hby, hxn, hyn]; unfold Disjoint at hd; simp only at hd
    refine ⟨⟨by omega, by omega⟩, by omega⟩
  · refine entry_match (fun i _ s hs' => ?_) (fun r' j hr' hj => ?_) (by simp)
    · by_cases e0 : i.val = r0
      · simp only [e0, if_true, Option.some.injEq] at hs'; subst hs'
        have : i = Fin.ofNat 32 r0 := by apply Fin.ext; simp [Fin.ofNat]; omega
        subst this
        exact bkReg_eval mh _ 0 r0 k0 rfl
      · by_cases e1 : i.val = r1
        · simp only [e0, e1, if_true, if_false, Option.some.injEq, Ne.symm h01] at hs'; subst hs'
          have : i = Fin.ofNat 32 r1 := by apply Fin.ext; simp [Fin.ofNat]; omega
          subst this
          exact bkReg_eval mh _ 1 r1 k1 rfl
        · by_cases e2 : i.val = 2
          · simp only [e0, e1, e2, if_true, if_false, Option.some.injEq, Ne.symm h02, Ne.symm h12] at hs'
            subst hs'
            have : i = 2 := Fin.ext e2
            subst this
            simp [Sym.eval, entryEnv, Env.base, h2]
          · by_cases e8 : i.val = 8
            · simp only [e0, e1, e2, e8, if_true, if_false, Option.some.injEq,
                show (8 : Nat) ≠ 2 by decide, Ne.symm h08, Ne.symm h18] at hs'
              subst hs'
              have : i = 8 := Fin.ext e8
              subst this
              simp only [Sym.eval_ptr, entryEnv, Env.base, List.getD_cons_zero, List.getD_cons_succ]
              rw [show mh.reg 8 = m.reg 2 from h8]; unfold frame; exact ofInt_cancel _ _
            · simp [e0, e1, e2, e8] at hs'
    · simp at hr'
      rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl
      · have hj' : j < 1 := by simpa [entryEnv, Env.size] using hj
        simp only [entryEnv, Env.base, List.getD_cons_zero]
        rw [hbx, add_w_add]; exact slice_some hs (by omega)
      · have hj' : j < 1 := by simpa [entryEnv, Env.size] using hj
        simp only [entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
        rw [hby, add_w_add]; exact slice_some hs (by omega)
      · have hj' : j < c.fs := by simpa [entryEnv, Env.size] using hj
        simp only [entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
        rw [frame_eq_low h hj']; exact hpres _ (by omega)

/-- The cut facts of a one-byte loop (`SB1`): `r0` (counter `k0`) and `r1` both at item byte `qx`. -/
theorem cutB1_facts {r0 r1 : Nat} {k0 : Option Nat} {qx : Nat} {G : Nat → Nat → Byte}
    (h : PreI c m) (hc : Common c m mh)
    (h0 : r0 < 32) (h1 : r1 < 32) (h01 : r0 ≠ r1) (h02 : r0 ≠ 2) (h08 : r0 ≠ 8)
    (h12 : r1 ≠ 2) (h18 : r1 ≠ 8) (hx : qx < c.E * len m)
    (hs : SliceIs c.E (len m) (ptr m) mh G)
    (hbx : bkAddr mh r0 k0 = ptr m + w qx) (hby : mh.reg (Fin.ofNat 32 r1) = ptr m + w qx) :
    Env.WF (envB1 c r0 k0 m mh) (SB1 c r0 k0 r1) ∧ Match (envB1 c r0 k0 m mh) (SB1 c r0 k0 r1) mh := by
  have hfs := c.fs_le
  obtain ⟨-, h2, h8, -, hpres, -⟩ := hc
  have hfit := pre_hfit h
  have hram := pre_ram h
  have hd := h.2.2.2.2.2.2.1
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  have hxn : (ptr m + w qx).toNat = (ptr m).toNat + qx := toNat_add_ofNat (by omega)
  have h00 : BitVec.ofInt 64 (0 : Int) = 0#64 := rfl
  refine ⟨entry_wf (m := mh) [((bkAddr mh r0 k0, 1), byteR), ((frame c m, c.fs), frameR c)] ?_ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    · refine ⟨by simp [byteR], by simp [byteR, Nat.mod_one], ?_⟩
      simp only [byteR, if_true]
      rw [hbx]; simp only [Machine.writable, Machine.inRange, hxn, Bool.and_eq_true, decide_eq_true_eq]
      unfold Layout.ramLo Layout.ramHi at *; omega
    · exact frame_regionOk h
  · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons,
      forall_eq_or_imp, forall_eq, List.not_mem_nil, List.Pairwise.nil, and_true, Disjoint,
      false_implies, implies_true]
    rw [hbx, hxn]; unfold Disjoint at hd; simp only at hd
    omega
  · refine entry_match (fun i _ s hs' => ?_) (fun r' j hr' hj => ?_) (by simp)
    · by_cases e0 : i.val = r0
      · simp only [e0, if_true, Option.some.injEq] at hs'; subst hs'
        have : i = Fin.ofNat 32 r0 := by apply Fin.ext; simp [Fin.ofNat]; omega
        subst this
        exact bkReg_eval mh _ 0 r0 k0 rfl
      · by_cases e1 : i.val = r1
        · simp only [e0, e1, if_true, if_false, Option.some.injEq, Ne.symm h01] at hs'; subst hs'
          have : i = Fin.ofNat 32 r1 := by apply Fin.ext; simp [Fin.ofNat]; omega
          subst this
          rw [Sym.eval_ptr]
          simp only [entryEnv, Env.base, List.getD_cons_zero, h00, BitVec.add_zero]
          rw [hbx, hby]
        · by_cases e2 : i.val = 2
          · simp only [e0, e1, e2, if_true, if_false, Option.some.injEq, Ne.symm h02, Ne.symm h12] at hs'
            subst hs'
            have : i = 2 := Fin.ext e2
            subst this
            simp [Sym.eval, entryEnv, Env.base, h2]
          · by_cases e8 : i.val = 8
            · simp only [e0, e1, e2, e8, if_true, if_false, Option.some.injEq,
                show (8 : Nat) ≠ 2 by decide, Ne.symm h08, Ne.symm h18] at hs'
              subst hs'
              have : i = 8 := Fin.ext e8
              subst this
              simp only [Sym.eval_ptr, entryEnv, Env.base, List.getD_cons_zero, List.getD_cons_succ]
              rw [show mh.reg 8 = m.reg 2 from h8]; unfold frame; exact ofInt_cancel _ _
            · simp [e0, e1, e2, e8] at hs'
    · simp at hr'
      rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl
      · have hj' : j < 1 := by simpa [entryEnv, Env.size] using hj
        simp only [entryEnv, Env.base, List.getD_cons_zero]
        rw [hbx, add_w_add]; exact slice_some hs (by omega)
      · have hj' : j < c.fs := by simpa [entryEnv, Env.size] using hj
        simp only [entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
        rw [frame_eq_low h hj']; exact hpres _ (by omega)

end

end ZesuExec.Fn.SortBlock
