import ZesuExec.Fn.SortBlock.C9057.IpS4Items

/-!
# `sort.block.block__anon_9057`: start states of the rolling loop's element loops (S33 segment 4)

The uneven rotation's three reversals (`B9057+0x6bd4`, `B9057+0x6dc8`, `B9057+0x6f78`), the roll's
`blockSwap` (`B9057+0x7180`) and `mergeInternal`'s closing `blockSwap` (`B9057+0x7664`) exchange two
24-byte items per iteration. `SIx r0 s0 r1 s1` starts there: region 0 the first item, region 1 the
second, region 2 the frame (`sp`, `s0`); register `r0` holds `s0` and `r1` holds `s1`, symbolic
in the region bases and the other registers. The reversal and roll loops address an item as a
base register plus `24·k` of a counter `k` (`(k << 5) − (k << 3)`, `ix24`, or of `¬k`, `ix24n`),
so the base is `ptr i 0 − 24·k` and `mkAdd` folds the sum back to `ptr i 0` (`Sym.addFold`);
`mergeInternal`'s loop moves its two pointers (`ptr i 11`, as `SSw`).

`cutIx_facts` (as `cutSw_facts` of `LvElemFacts.lean`, which this module cannot import): the two
items in RAM, apart from each other and from the frame, their bytes present. The generator
`tools/sortnet/ip9057.py` writes the runs into `Ip1Runs.lean`, below this module, so the
segment's `FORMS` spell these states out (`entryState …`); they unfold to `SIx`.
-/

namespace ZesuExec.Fn.SortBlock.C9057.S4
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.Rotate (SliceIs)

/-- `24·¬r` as the code computes it (`not`, then `(t << 5) − (t << 3)`). -/
def ix24n (r : Nat) : Sym :=
  .bin .sub (.bin .sll (.bin .xor (.var r) (.lit 18446744073709551615)) (.lit 5))
    (.bin .sll (.bin .xor (.var r) (.lit 18446744073709551615)) (.lit 3))

/-- Two items exchanged per iteration: region 0 at `b0`, region 1 at `b1`, region 2 the frame. -/
def SIx (r0 : Nat) (s0 : Sym) (r1 : Nat) (s1 : Sym) : SState :=
  entryState (fun i => if i = r0 then some s0 else if i = r1 then some s1
    else if i = 2 then some (.ptr 2 0) else if i = 8 then some (.ptr 2 cfg.fs) else none)
    [elemW, elemW, frameR cfg] []

def envIx (b0 b1 : Word) (m mh : Machine) : Env :=
  entryEnv mh [(b0, 24), (b1, 24), (frame cfg m, cfg.fs)]

section
variable {m mh : Machine}

theorem ix_ptr0 {L : List (Word × Nat)} {i : Nat} {v : Word} (hb : (L.getD i (0, 0)).1 = v) :
    (Sym.ptr i 0).eval (entryEnv mh L) = v := by
  rw [Sym.eval_ptr]; simp only [entryEnv, Env.base, hb]
  exact BitVec.add_zero _

theorem ix_ptrO {L : List (Word × Nat)} {i o : Nat} {v : Word} (hb : (L.getD i (0, 0)).1 = v - w o) :
    (Sym.ptr i (o : Int)).eval (entryEnv mh L) = v := by
  rw [Sym.eval_ptr]; simp only [entryEnv, Env.base, hb]
  exact ofInt_cancel _ _

theorem cutIx_facts {r0 r1 : Nat} {s0 s1 : Sym} {b0 b1 : Word} (h : Pre cfg m) (hc : Common cfg m mh)
    (h0 : r0 < 32) (h1 : r1 < 32) (h01 : r0 ≠ r1) (h02 : r0 ≠ 2) (h08 : r0 ≠ 8) (h12 : r1 ≠ 2)
    (h18 : r1 ≠ 8)
    (hs0 : s0.eval (envIx b0 b1 m mh) = mh.reg (Fin.ofNat 32 r0))
    (hs1 : s1.eval (envIx b0 b1 m mh) = mh.reg (Fin.ofNat 32 r1))
    (hram : ∀ p ∈ [b0, b1], Layout.ramLo ≤ p.toNat ∧ p.toNat + 24 ≤ Layout.ramHi)
    (hdisj : [(b0, 24), (b1, 24), (frame cfg m, cfg.fs)].Pairwise Disjoint)
    (hpr : ∀ p ∈ [b0, b1], ∀ j < 24, (mh.mem (p + w j)).isSome) :
    Env.WF (envIx b0 b1 m mh) (SIx r0 s0 r1 s1) ∧ Match (envIx b0 b1 m mh) (SIx r0 s0 r1 s1) mh := by
  have hfs := cfg.fs_le
  obtain ⟨-, h2, h8, -, hpres, -⟩ := hc
  refine ⟨entry_wf (m := mh) [((b0, 24), elemW), ((b1, 24), elemW), ((frame cfg m, cfg.fs), frameR cfg)]
    ?_ hdisj, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    have hr0 := hram b0 (by simp)
    have hr1 := hram b1 (by simp)
    rintro p (rfl | rfl | rfl)
    · refine ⟨by simp [elemW], by simp [elemW, Nat.mod_one], ?_⟩
      simp only [elemW, if_true, Machine.writable, Machine.inRange, Bool.and_eq_true, decide_eq_true_eq]
      exact hr0
    · refine ⟨by simp [elemW], by simp [elemW, Nat.mod_one], ?_⟩
      simp only [elemW, if_true, Machine.writable, Machine.inRange, Bool.and_eq_true, decide_eq_true_eq]
      exact hr1
    · exact frame_regionOk h
  · refine entry_match (fun i _ s hs' => ?_) (fun r' j hr' hj => ?_) (by simp)
    · by_cases e0 : i.val = r0
      · simp only [SIx, e0, if_true, Option.some.injEq] at hs'; subst hs'
        have : i = Fin.ofNat 32 r0 := by apply Fin.ext; simp [Fin.ofNat]; omega
        subst this; exact hs0
      by_cases e1 : i.val = r1
      · simp only [SIx, e0, e1, if_true, if_false, Option.some.injEq, Ne.symm h01] at hs'; subst hs'
        have : i = Fin.ofNat 32 r1 := by apply Fin.ext; simp [Fin.ofNat]; omega
        subst this; exact hs1
      by_cases e2 : i.val = 2
      · simp only [SIx, e0, e1, e2, if_true, if_false, Option.some.injEq, Ne.symm h02, Ne.symm h12] at hs'
        subst hs'
        have : i = 2 := Fin.ext e2
        subst this; exact (ix_ptr0 rfl).trans h2.symm
      by_cases e8 : i.val = 8
      · simp only [SIx, e0, e1, e2, e8, if_true, if_false, Option.some.injEq, Ne.symm h08,
          Ne.symm h18, show (8 : Nat) ≠ 2 by decide] at hs'
        subst hs'
        have : i = 8 := Fin.ext e8
        subst this
        refine ix_ptrO (o := cfg.fs) ?_
        rw [show mh.reg 8 = m.reg 2 from h8]; rfl
      · simp [SIx, e0, e1, e2, e8] at hs'
    · simp [SIx] at hr'
      rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl
      · have : j < 24 := by simpa [envIx, entryEnv, Env.size] using hj
        simpa [envIx, entryEnv, Env.base] using hpr b0 (by simp) j this
      · have : j < 24 := by simpa [envIx, entryEnv, Env.size] using hj
        simpa [envIx, entryEnv, Env.base] using hpr b1 (by simp) j this
      · have hj2 : j < cfg.fs := by simpa [envIx, entryEnv, Env.size] using hj
        have hp := hpres (cfg.stack - cfg.fs + j) (by omega)
        rw [← frame_eq_low h hj2] at hp
        simpa [envIx, entryEnv, Env.base] using hp

/-- The items and the frame in RAM, apart. -/
theorem ix_layout (h : Pre cfg m) :
    Layout.ramLo ≤ (ptr m).toNat ∧ (ptr m).toNat + 24 * len m ≤ Layout.ramHi ∧
    Layout.ramLo ≤ (frame cfg m).toNat ∧ (frame cfg m).toNat + 13104 ≤ Layout.ramHi ∧
    ((ptr m).toNat + 24 * len m ≤ (frame cfg m).toNat ∨ (frame cfg m).toNat + 13104 ≤ (ptr m).toNat) := by
  have hr := pre_ram h
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  have hd := h.2.2.2.2.2.2.1
  unfold Disjoint at hd
  simp only [cfgE, cfg_stack, cfg_fs] at *
  omega

theorem ix_ip (h : Pre cfg m) {e : Nat} (he : e < len m) : (ip m e).toNat = (ptr m).toNat + 24 * e :=
  toNat_add_ofNat (by have := pre_hfit h; rw [cfgE] at this; omega)

theorem ix_item_ok {G : Nat → Nat → Byte} (hs : SliceIs cfg.E (len m) (ptr m) mh G)
    {e : Nat} (he : e < len m) : ∀ j < 24, (mh.mem (ip m e + w j)).isSome := by
  intro j hj
  rw [ip, add_w_add]; exact slice_some hs (by rw [cfgE]; omega)

/-- Two distinct items `x`, `y` at `b0 = ip x`, `b1 = ip y`: the `SIx` cut facts. -/
theorem ix_facts {r0 r1 : Nat} {s0 s1 : Sym} {x y : Nat} {G : Nat → Nat → Byte} (hpre : Pre cfg m)
    (hcom : Common cfg m mh) (hs : SliceIs cfg.E (len m) (ptr m) mh G) (hxy : x ≠ y)
    (hx : x < len m) (hy : y < len m)
    (h0 : r0 < 32) (h1 : r1 < 32) (h01 : r0 ≠ r1) (h02 : r0 ≠ 2) (h08 : r0 ≠ 8) (h12 : r1 ≠ 2)
    (h18 : r1 ≠ 8)
    (hs0 : s0.eval (envIx (ip m x) (ip m y) m mh) = mh.reg (Fin.ofNat 32 r0))
    (hs1 : s1.eval (envIx (ip m x) (ip m y) m mh) = mh.reg (Fin.ofNat 32 r1)) :
    Env.WF (envIx (ip m x) (ip m y) m mh) (SIx r0 s0 r1 s1) ∧
      Match (envIx (ip m x) (ip m y) m mh) (SIx r0 s0 r1 s1) mh := by
  obtain ⟨L1, L2, L3, L4, L5⟩ := ix_layout hpre
  have ex := ix_ip hpre (m := m) hx
  have ey := ix_ip hpre (m := m) hy
  refine cutIx_facts hpre hcom h0 h1 h01 h02 h08 h12 h18 hs0 hs1 ?_ ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl) <;> simp only [ex, ey] <;> omega
  · simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, forall_eq, List.not_mem_nil,
      List.Pairwise.nil, and_true, Disjoint, false_implies, implies_true, ex, ey, cfg_fs]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    · exact ix_item_ok hs hx
    · exact ix_item_ok hs hy

end

end ZesuExec.Fn.SortBlock.C9057.S4
