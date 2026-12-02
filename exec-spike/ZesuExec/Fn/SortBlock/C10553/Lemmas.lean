import ZesuExec.Fn.SortBlock.C10553.Vc

/-!
# `sort.block.block__anon_10553`: lemmas for the cut lemmas and leaves

* `sub_off`: a swap register minus its offset is the first byte exchanged (for `cutW_facts` and
  `swap_step`);
* the comparator: `key_at` (the key the comparator reads is the element's `cfg.key`),
  `call_pre` (its `Pre` at a call on two elements), `call_post` (after it: `Common`, the items,
  `a0` = `lt`, the callee-saved registers);
* the model: the rows of `G0`, `G1`, `G2` and of a swap, and the sorted permutations at the
  epilogue (`sp_short`, `sp2_keep`, `sp2_swap`, `sp3_a`, `sp3_b`, `sp3_c`, `sp3_keep2`,
  `sp3_swap2`; `lt_G1_0`: after the first conditional swap element 1 is not below element 0);
* leaf helpers: `res_ne`/`res_eq` (the comparator's result tested by `andi a0, a0, 1`),
  `kOf_eq` (a swap loop's byte index read off its register), `revAt_last` (a finished swap),
  `step_ne`/`step_eq` (a swap loop's exit test).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy lexLt)
open ZesuExec.Fn.Rotate (SliceIs revAt rev)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

theorem sub_off (p : Word) (a off k : Nat) : p + w (a + off + k) - w off = p + w (a + k) := by
  rw [show a + off + k = (a + k) + off by omega, ← add_w_add, BitVec.add_sub_cancel]

theorem cfgE : cfg.E = 104 := rfl
theorem cfg_fs : cfg.fs = 54800 := rfl
theorem cfg_stack : cfg.stack = 55008 := rfl

/-! ## The comparator -/

section
variable {m mh : Machine}

theorem key_at {n : Nat} {p : Word} {G : Nat → Nat → Byte} (hs : SliceIs cfg.E n p mh G) {e : Nat}
    (he : e < n) : BaLessThan.keyAt mh (p + w (cfg.E * e)) = cfg.key (row cfg.E G e) := by
  apply List.ext_getElem
  · simp [BaLessThan.keyAt, cfg, BaLessThan.key, row, BaLessThan.klen, BaLessThan.off]
  · intro j h1 h2
    simp only [BaLessThan.keyAt, List.getElem_map, List.getElem_range] at h1 ⊢
    simp only [BaLessThan.klen, List.length_map, List.length_range] at h1
    rw [show (p + w (cfg.E * e) + BaLessThan.w (BaLessThan.off + j)) = p + w (cfg.E * e + (80 + j))
      from add_w_add _ _ _, hs e he (80 + j) (by simp [cfg]; omega)]
    simp [cfg, BaLessThan.key, row, BaLessThan.off]

theorem low_eq (_ : Pre cfg m) : frame cfg m - w 208 = low cfg m := by
  unfold frame low; rw [BitVec.sub_sub]; rfl

theorem field_toNat (h : Pre cfg m) {e j : Nat} (he : e < len m) (hj : j ≤ 100) :
    (ptr m + w (cfg.E * e + j)).toNat = (ptr m).toNat + (cfg.E * e + j) := by
  have := pre_hfit h
  have : cfg.E * e + j < cfg.E * len m := by simp only [cfgE] at *; omega
  exact toNat_add_ofNat (by omega)

theorem field_ok (h : Pre cfg m) {G : Nat → Nat → Byte} (hs : SliceIs cfg.E (len m) (ptr m) mh G)
    {e : Nat} (he : e < len m) : BaLessThan.FieldOk mh (ptr m + w (cfg.E * e)) := by
  have hram := pre_ram h
  have hlt : cfg.E * e + 100 ≤ cfg.E * len m := by simp only [cfgE] at *; omega
  refine ⟨?_, fun j hj => ?_⟩
  · rw [add_w_add, field_toNat h he (by simp [BaLessThan.off])]
    simp only [Machine.readable, Machine.inRange, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    right
    simp only [BaLessThan.off, BaLessThan.klen] at *; omega
  · rw [add_w_add, add_w_add]
    exact slice_some hs (by simp only [BaLessThan.off, BaLessThan.klen] at *; omega)

/-- The comparator's `Pre` at a call on elements `e1` (`a0`) and `e0` (`a1`). -/
theorem call_pre (h : Pre cfg m) (hc : Common cfg m mh) {G : Nat → Nat → Byte}
    (hs : SliceIs cfg.E (len m) (ptr m) mh G) {e1 e0 : Nat} (h1 : e1 < len m) (h0 : e0 < len m)
    (hne : e1 ≠ e0) (ha0 : mh.reg 10 = ptr m + w (cfg.E * e1))
    (ha1 : mh.reg 11 = ptr m + w (cfg.E * e0)) (hra : RetAligned mh) : BaLessThan.PreAt imageC mh ∧ Ctx := by
  refine ⟨?_, h.ctx⟩
  obtain ⟨hro, h2, -, -, hpres, -⟩ := hc
  obtain ⟨hl, hf, hlo, hhi, hal⟩ := pre_stack h
  have hfr : BaLessThan.frame mh = low cfg m := by
    unfold BaLessThan.frame; rw [h2]; exact low_eq h
  have hd := h.2.2.2.2.2.2.1
  have t1 := field_toNat h h1 (j := BaLessThan.off) (by decide)
  have t0 := field_toNat h h0 (j := BaLessThan.off) (by decide)
  have hE1 : cfg.E * e1 + 100 ≤ cfg.E * len m := by simp only [cfgE] at *; omega
  have hE0 : cfg.E * e0 + 100 ≤ cfg.E * len m := by simp only [cfgE] at *; omega
  have hsep : cfg.E * e1 + 20 ≤ cfg.E * e0 ∨ cfg.E * e0 + 20 ≤ cfg.E * e1 := by
    simp only [cfgE]; omega
  refine ⟨hro, ⟨?_, ?_, ?_, fun j hj => ?_⟩, hra, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h2, hf]; simp only [cfg_fs] at *; omega
  · rw [h2, hf, cfg_fs]
    have h' : Layout.ramLo + 55008 ≤ (m.reg 2).toNat := by rw [← cfg_stack]; exact hlo
    show Layout.ramLo + 208 ≤ (m.reg 2).toNat - 54800
    exact Nat.le_sub_of_add_le (by rw [Nat.add_assoc]; exact h')
  · rw [h2, hf]; omega
  · rw [h2, show BitVec.ofNat 64 BaLessThan.fs = w 208 from rfl, low_eq h]
    exact hpres j (by simp [cfg_stack, BaLessThan.fs] at *; omega)
  · rw [ha0]; exact field_ok h hs h1
  · rw [ha1]; exact field_ok h hs h0
  · unfold Disjoint; dsimp only; rw [ha0, ha1, add_w_add, add_w_add, t1, t0]
    simp only [BaLessThan.off, BaLessThan.klen]; omega
  · unfold Disjoint; dsimp only; rw [ha0, hfr, add_w_add, t1]
    unfold Disjoint at hd; simp only [BaLessThan.off, BaLessThan.klen, BaLessThan.fs, cfg_stack] at *
    omega
  · unfold Disjoint; dsimp only; rw [ha1, hfr, add_w_add, t0]
    unfold Disjoint at hd; simp only [BaLessThan.off, BaLessThan.klen, BaLessThan.fs, cfg_stack] at *
    omega

/-- After the comparator call on elements `e1` and `e0`: `Common`, the items kept, `a0` the
result, the return address and the callee-saved registers. -/
theorem call_post {m'' : Machine} (h : Pre cfg m) (hc : Common cfg m mh) {G : Nat → Nat → Byte}
    (hs : SliceIs cfg.E (len m) (ptr m) mh G) {e1 e0 : Nat} (h1 : e1 < len m) (h0 : e0 < len m)
    (ha0 : mh.reg 10 = ptr m + w (cfg.E * e1)) (ha1 : mh.reg 11 = ptr m + w (cfg.E * e0))
    (hp : BaLessThan.Post mh m'' ∧ Fn.Preserved mh m'') :
    Common cfg m m'' ∧ SliceIs cfg.E (len m) (ptr m) m'' G ∧
      m''.reg 10 = BaLessThan.res (ltBy cfg.key (row cfg.E G e1) (row cfg.E G e0)) ∧
      m''.pc = (mh.reg 1 &&& ~~~(1 : Word)) ∧ ∀ i ∈ calleeSaved, m''.reg i = mh.reg i := by
  obtain ⟨⟨⟨hpc, hcs⟩, hso, h10⟩, hpr⟩ := hp
  have h2 := hc.2.1
  have hfr : BaLessThan.frame mh = low cfg m := by
    unfold BaLessThan.frame; rw [h2]; exact low_eq h
  have hR : ∀ a, InRange (BaLessThan.frame mh) BaLessThan.fs a →
      InRange (low cfg m) (cfg.stack - cfg.fs) a := fun a ha => by rw [hfr] at ha; exact ha
  have hmono : ∀ a, InRange (low cfg m) (cfg.stack - cfg.fs) a → InRange (low cfg m) cfg.stack a :=
    fun a ha => by unfold InRange at *; omega
  refine ⟨common_call h hc hR hso hpr (hcs 2 (by decide)) (hcs 8 (by decide)),
    hs.keep fun e he o ho => hso _ fun ha =>
      items_not_stack h (in_items h he ho) (hmono _ (hR _ ha)), ?_, hpc, hcs⟩
  rw [h10, ha0, ha1, key_at hs h1, key_at hs h0]; rfl

end

/-! ## The model -/

section
variable (G : Nat → Nat → Byte)

theorem rows0 : rows cfg.E G 0 = [] := rfl
theorem rows1 : rows cfg.E G 1 = [row cfg.E G 0] := rfl
theorem rows2 : rows cfg.E G 2 = [row cfg.E G 0, row cfg.E G 1] := rfl
theorem rows3 : rows cfg.E G 3 = [row cfg.E G 0, row cfg.E G 1, row cfg.E G 2] := rfl

theorem row_rev0_0 : row cfg.E (rev 0 2 G) 0 = row cfg.E G 1 := by simp [row, rev]
theorem row_rev0_1 : row cfg.E (rev 0 2 G) 1 = row cfg.E G 0 := by simp [row, rev]
theorem row_rev0_2 : row cfg.E (rev 0 2 G) 2 = row cfg.E G 2 := by simp [row, rev]
theorem row_rev1_0 : row cfg.E (rev 1 2 G) 0 = row cfg.E G 0 := by simp [row, rev]
theorem row_rev1_1 : row cfg.E (rev 1 2 G) 1 = row cfg.E G 2 := by simp [row, rev]
theorem row_rev1_2 : row cfg.E (rev 1 2 G) 2 = row cfg.E G 1 := by simp [row, rev]

theorem lt_0 : lt G 0 = ltBy cfg.key (row cfg.E G 1) (row cfg.E G 0) := rfl
theorem lt_1 : lt G 1 = ltBy cfg.key (row cfg.E G 2) (row cfg.E G 1) := rfl

end

section
variable {m : Machine}

theorem sp_short (hn : len m ≤ 1) :
    SortedPerm cfg.key (rows cfg.E (G0 cfg m) (len m)) (rows cfg.E (G0 cfg m) (len m)) := by
  rcases (show len m = 0 ∨ len m = 1 by omega) with h | h <;> rw [h]
  · exact sortedPerm_nil
  · exact sortedPerm_one _

theorem sp2_keep (h : lt (G0 cfg m) 0 = false) :
    SortedPerm cfg.key (rows cfg.E (G0 cfg m) 2) (rows cfg.E (G0 cfg m) 2) := by
  have := sortedPerm_two (key := cfg.key) (row cfg.E (G0 cfg m) 0) (row cfg.E (G0 cfg m) 1)
  rw [lt_0] at h
  simpa [rows2, h] using this

theorem sp2_swap (h : lt (G0 cfg m) 0 = true) :
    SortedPerm cfg.key (rows cfg.E (G0 cfg m) 2) (rows cfg.E (rev 0 2 (G0 cfg m)) 2) := by
  have := sortedPerm_two (key := cfg.key) (row cfg.E (G0 cfg m) 0) (row cfg.E (G0 cfg m) 1)
  rw [lt_0] at h
  simpa [rows2, row_rev0_0, row_rev0_1, h] using this

theorem sp3_a (h : lt (G1 m) 1 = false) :
    SortedPerm cfg.key (rows cfg.E (G0 cfg m) 3) (rows cfg.E (G1 m) 3) := by
  have hs := sortedPerm_three (key := cfg.key) (row cfg.E (G0 cfg m) 0) (row cfg.E (G0 cfg m) 1)
    (row cfg.E (G0 cfg m) 2)
  rw [rows3, rows3]
  rw [lt_1] at h
  unfold G1 at h ⊢
  by_cases h0 : lt (G0 cfg m) 0 = true
  · rw [if_pos h0] at h ⊢
    rw [row_rev0_2, row_rev0_1] at h
    rw [row_rev0_0, row_rev0_1, row_rev0_2]
    rw [lt_0] at h0
    simpa [ins3, h0, h] using hs
  · rw [if_neg h0] at h ⊢
    rw [lt_0] at h0
    simpa [ins3, h0, h] using hs

theorem sp3_b (h1 : lt (G1 m) 1 = true) (h2 : lt (G2 m) 0 = false) :
    SortedPerm cfg.key (rows cfg.E (G0 cfg m) 3) (rows cfg.E (G2 m) 3) := by
  have hs := sortedPerm_three (key := cfg.key) (row cfg.E (G0 cfg m) 0) (row cfg.E (G0 cfg m) 1)
    (row cfg.E (G0 cfg m) 2)
  rw [rows3, rows3]
  have hG2 : G2 m = rev 1 2 (G1 m) := by unfold G2; rw [if_pos h1]
  rw [hG2] at h2 ⊢
  rw [lt_1] at h1; rw [lt_0] at h2
  rw [row_rev1_1, row_rev1_0] at h2
  rw [row_rev1_0, row_rev1_1, row_rev1_2]
  unfold G1 at h1 h2 ⊢
  by_cases h0 : lt (G0 cfg m) 0 = true
  · rw [if_pos h0] at h1 h2 ⊢
    rw [row_rev0_2, row_rev0_1] at h1
    rw [row_rev0_2, row_rev0_0] at h2
    rw [row_rev0_0, row_rev0_1, row_rev0_2]
    rw [lt_0] at h0
    simpa [ins3, h0, h1, h2] using hs
  · rw [if_neg h0] at h1 h2 ⊢
    rw [lt_0] at h0
    simpa [ins3, h0, h1, h2] using hs

theorem sp3_c (h1 : lt (G1 m) 1 = true) (h2 : lt (G2 m) 0 = true) :
    SortedPerm cfg.key (rows cfg.E (G0 cfg m) 3) (rows cfg.E (rev 0 2 (G2 m)) 3) := by
  have hs := sortedPerm_three (key := cfg.key) (row cfg.E (G0 cfg m) 0) (row cfg.E (G0 cfg m) 1)
    (row cfg.E (G0 cfg m) 2)
  rw [rows3, rows3, row_rev0_0, row_rev0_1, row_rev0_2]
  have hG2 : G2 m = rev 1 2 (G1 m) := by unfold G2; rw [if_pos h1]
  rw [hG2] at h2 ⊢
  rw [lt_1] at h1; rw [lt_0] at h2
  rw [row_rev1_1, row_rev1_0] at h2
  rw [row_rev1_0, row_rev1_1, row_rev1_2]
  unfold G1 at h1 h2 ⊢
  by_cases h0 : lt (G0 cfg m) 0 = true
  · rw [if_pos h0] at h1 h2 ⊢
    rw [row_rev0_2, row_rev0_1] at h1
    rw [row_rev0_2, row_rev0_0] at h2
    rw [row_rev0_0, row_rev0_1, row_rev0_2]
    rw [lt_0] at h0
    simpa [ins3, h0, h1, h2] using hs
  · rw [if_neg h0] at h1 h2 ⊢
    rw [lt_0] at h0
    simpa [ins3, h0, h1, h2] using hs

/-- After the first conditional swap, element 1 is not below element 0. -/
theorem lt_G1_0 : lt (G1 m) 0 = false := by
  unfold G1
  by_cases h0 : lt (G0 cfg m) 0 = true
  · rw [if_pos h0, lt_0, row_rev0_1, row_rev0_0]
    rw [lt_0] at h0
    exact MergeInPlace.leBy_of_lt h0
  · rw [if_neg h0]; simpa using h0

/-- The epilogue after the last comparison of three found no swap. -/
theorem sp3_keep2 (h2 : lt (G2 m) 0 = false) :
    SortedPerm cfg.key (rows cfg.E (G0 cfg m) 3) (rows cfg.E (G2 m) 3) := by
  by_cases h1 : lt (G1 m) 1 = true
  · exact sp3_b h1 h2
  · have hG2 : G2 m = G1 m := by unfold G2; rw [if_neg h1]
    rw [hG2]; exact sp3_a (by simpa using h1)

/-- The epilogue after the last swap of three. -/
theorem sp3_swap2 (h2 : lt (G2 m) 0 = true) :
    SortedPerm cfg.key (rows cfg.E (G0 cfg m) 3) (rows cfg.E (rev 0 2 (G2 m)) 3) := by
  by_cases h1 : lt (G1 m) 1 = true
  · exact sp3_c h1 h2
  · have hG2 : G2 m = G1 m := by unfold G2; rw [if_neg h1]
    rw [hG2, lt_G1_0] at h2; exact absurd h2 (by decide)

end

/-! ## Leaf helpers -/

/-- The comparator's result tested by `andi a0, a0, 1; bnez`. -/
theorem res_ne {b : Bool} {x : Word} (hx : x = BaLessThan.res b) (h : ¬ (x &&& 1#64) = 0#64) :
    b = true := by
  cases b
  · rw [hx] at h; exact absurd (by decide) h
  · rfl

/-- The comparator's result tested by `andi a0, a0, 1; beqz`. -/
theorem res_eq {b : Bool} {x : Word} (hx : x = BaLessThan.res b) (h : (x &&& 1#64) = 0#64) :
    b = false := by
  cases b
  · rfl
  · rw [hx] at h; exact absurd h (by decide)

theorem kOf_eq {lo a k : Nat} {m mh : Machine} (hlo : mh.reg (Fin.ofNat 32 lo) = ptr m + w (a + k))
    (hX : a + k < 2 ^ 64) : kOf lo a m mh = k := by
  unfold kOf; rw [hlo, BitVec.add_comm, BitVec.add_sub_cancel]; simp [Nat.mod_eq_of_lt hX]

/-- A swap's last byte done is the whole swap. -/
theorem revAt_last {i : Nat} (G : Nat → Nat → Byte) :
    ∀ e < 3, ∀ o < cfg.E, revAt i 2 0 cfg.E G e o = rev i 2 G e o := by
  intro e _ o ho
  rw [Rotate.revAt_next G (by omega) ho]
  have := Rotate.revAt_full i 2 G
  simp only [show (2 : Nat) / 2 = 1 by rfl] at this
  rw [this]

/-- A swap loop's exit test `x + d ≠ p + t` with `x` the byte address `p + a`. -/
theorem step_ne {p x : Word} {a d t : Nat} (hx : x = p + w a) (h : ¬ x + w d = p + w t) :
    a + d ≠ t := by
  intro he; apply h; rw [hx, add_w_add, he]

theorem step_eq {p x : Word} {a d t : Nat} (hx : x = p + w a) (h : x + w d = p + w t)
    (h1 : a + d < 2 ^ 64) (h2 : t < 2 ^ 64) : a + d = t := by
  rw [hx, add_w_add] at h
  have h' := congrArg (· - p) h
  simp only [BitVec.add_comm p, BitVec.add_sub_cancel] at h'
  have := congrArg BitVec.toNat h'
  simp [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
  exact this

end ZesuExec.Fn.SortBlock.C10553
