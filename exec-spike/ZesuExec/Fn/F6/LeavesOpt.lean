import ZesuExec.Fn.F6.Vc

/-! # F6 leaves of fields 12..18 (the optional fields) and their items -/

namespace ZesuExec.Fn.F6
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

set_option linter.unusedSimpArgs false

variable {img : Image}

/-! ## Field 18 (`F6+0x59c`, after the third nextUint64) -/

theorem leaves18 : ∀ l ∈ run18_leaves, LeafGoal (F6.plan img) c18 l := by
  intro l hl
  refine lg rfl fun g mh hA hcs => ?_
  obtain ⟨m, _, _, _, _⟩ := g
  dsimp only [c18, cutR] at hA
  obtain ⟨e, hpc, o, r, v0, v1, v2, v3, v4, hs, r23, r24, r18, r21, r22, r20, w160, t168, w232,
    t240, hr, hw⟩ := hA
  have n := e.nums
  dsimp only [c18, cutR] at hcs ⊢
  have hN := nout_of (c := c0) hs
  have hne : sl m o r ≠ [] := fun h => by rw [sl_nil hs.fit] at h; omega
  rw [fw_next hne rfl] at hw
  simp only [run18_leaves, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · conds
    cases hn : F3.nextUint64 (sl m o r) with
    | some vc =>
      obtain ⟨v, c⟩ := vc
      exfalso; simp [(nout_ok hN hn).1, Sym.eval_lit] at hcs
    | none =>
      rw [hn] at hw
      refine ⟨by simpa using retT_aligned e mh c0, by decide, fun m' hm' hex hfr => ?_⟩
      exact ret_goal (err_exit n hs.fr hm' hfr hex (by decide) (by decide) (by decide)
        (nout_err hN hn) hw)
  · cases hn : F3.nextUint64 (sl m o r) with
    | none => conds; exfalso; simp [nout_err hN hn, Sym.eval_lit] at hcs
    | some vc =>
      obtain ⟨v, c⟩ := vc
      rw [hn] at hw
      simp only [fieldWalk] at hw
      have ho := nout_ok hN hn
      refine ⟨by simpa using retT_aligned e mh c0, by decide, fun m' hm' hex hfr => ?_⟩
      refine ret_goal (succ_exit' n hs.fr hm' hfr hex (by decide) hw ?_ ?_ ?_ ?_ ?_ ?_)
      · exact (var_eval 21).trans r21
      · exact (var_eval 22).trans r22
      · exact (var_eval 20).trans r20
      · exact ⟨tag_eval t168, fun k hk => by cases hk; exact fw_eval w160⟩
      · exact ⟨tag_eval t240, fun k hk => by cases hk; exact fw_eval w232⟩
      · refine ⟨tag1_eval (by decide) _, fun k hk => ?_⟩
        cases hk
        show (Sym.init 0 248 8).eval _ = _
        rw [ho.2]; simp

/-! ## Field 17 (`F6+0x568`, after the second nextUint64) -/

theorem leaves17 : ∀ l ∈ run17_leaves, LeafGoal (F6.plan img) c17 l := by
  intro l hl
  refine lg rfl fun g mh hA hcs => ?_
  obtain ⟨m, _, _, _, _⟩ := g
  dsimp only [c17, cutR] at hA
  obtain ⟨e, hpc, o, r, v0, v1, v2, v3, hs, r23, r24, r21, r22, r20, w160, t168, hr, hw⟩ := hA
  have n := e.nums
  dsimp only [c17, cutR] at hcs ⊢
  have hN := nout_of (c := c0) hs
  have ef := envC_facts m mh c0
  obtain ⟨old, hslc⟩ := hs.slc
  have hS : SOut (envC m mh c0) (m.reg 11 + BitVec.ofNat 64 o) (BitVec.ofNat 64 r) (sl m o r) :=
    ⟨old, fun j hj => byte0_of (hslc j hj)⟩
  have hne : sl m o r ≠ [] := fun h => by rw [sl_nil hs.fit] at h; omega
  have hr64 : r < 2 ^ 64 := by have := hs.fit; have := n.inHi; unfold Layout.inputHi at this; omega
  rw [fw_next hne rfl] at hw
  simp only [run17_leaves, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · conds
    cases hn : F3.nextUint64 (sl m o r) with
    | some vc =>
      obtain ⟨v, c⟩ := vc
      exfalso; simp [(nout_ok hN hn).1, Sym.eval_lit] at hcs
    | none =>
      rw [hn] at hw
      refine ⟨by simpa using retT_aligned e mh c0, by decide, fun m' hm' hex hfr => ?_⟩
      exact ret_goal (err_exit n hs.fr hm' hfr hex (by decide) (by decide) (by decide)
        (nout_err hN hn) hw)
  all_goals
    conds
    obtain ⟨v, c, hn⟩ : ∃ v c, F3.nextUint64 (sl m o r) = some (v, c) := by
      cases hn : F3.nextUint64 (sl m o r) with
      | none => exfalso; simp [nout_err hN hn, Sym.eval_lit] at hcs
      | some vc => exact ⟨vc.1, vc.2, rfl⟩
    simp only [hn] at hw
    have ho := nout_ok hN hn
    have hso := sout_ok hS hn
    have hc := next_le hn
    rw [sl_length m hs.fit] at hc
    rw [sl_drop] at hw
    obtain ⟨-, h56⟩ := hcs
    rw [hso.2, adv_len hr64 hc] at h56
  · -- success: nothing left after field 17
    simp only [Sym.eval_lit, beq_iff_eq] at h56
    have hr0 : r - c % 2 ^ 64 = 0 := by
      have := (len_eq (r := r - c % 2 ^ 64) (x := 0) (by omega)).mp h56; simpa using this
    rw [hr0, (sl_nil (by have := hs.fit; omega)).mpr rfl] at hw
    simp only [fw_nil, Kind.required, Bool.false_eq_true, if_false] at hw
    refine ⟨by simpa using retT_aligned e mh c0, by decide, fun m' hm' hex hfr => ?_⟩
    refine ret_goal (succ_exit' n hs.fr hm' hfr hex (by decide) hw ?_ ?_ ?_ ?_ ?_ ?_)
    · exact (var_eval 21).trans r21
    · exact (var_eval 22).trans r22
    · exact (var_eval 20).trans r20
    · exact ⟨tag_eval t168, fun k hk => by cases hk; exact fw_eval w160⟩
    · refine ⟨tag1_eval (by decide) _, fun k hk => ?_⟩
      cases hk
      show (Sym.init 0 216 8).eval _ = _
      rw [ho.2]; simp
    · exact opt_none rfl
  · -- the third nextUint64
    simp only [Sym.eval_lit, bne_iff_ne, ne_eq] at h56
    have hr0 : r - c % 2 ^ 64 ≠ 0 := fun h0 => h56 (by rw [h0])
    refine ⟨by simp, by decide, fun m1 hm1 hex hfr => ?_⟩
    refine call_goal (k := kN) (x := ()) (c' := c18) rfl hex (mem_cut (by simp [vcPlan])) rfl
      (fun _ => Nat.le_of_ble_eq_true rfl)
      (call_n n e hs.fr hm1 hfr (by decide) (roff := 248) (o := o + c % 2 ^ 64)
        (r := r - c % 2 ^ 64) (ret := ret18) (by decide) (by decide) (by decide)
        (by have := hs.fit; omega) rfl (by decide) (by decide) rfl rfl
        (fun t ht => ?_) (fun t ht => ?_) fun m2 hs2 hpc2 hregs hmem => ⟨hpc2, ?_⟩)
    · rw [mb_none (by revert t; decide), byte0_of (hslc t (by omega))]
      simp only [F3.sliceByte, hn, if_pos ht]
      rw [adv_ptr]
    · rw [mb_none (by revert t; decide), show 56 + t = 48 + (8 + t) by omega,
        byte0_of (hslc (8 + t) (by omega))]
      simp only [F3.sliceByte, hn, if_neg (show ¬ 8 + t < 8 by omega)]
      rw [show 8 + t - 8 = t by omega, adv_len hr64 hc]
    refine ⟨e, hpc2, _, _, _, _, _, _, _, hs2, ?_, ?_, ?_, ?_, ?_, ?_,
      fw_keep (fun t ht => hmem _ (by omega) (by omega)) (by decide) w160,
      tag_keep (hmem _ (by decide) (by decide)) (by decide) t168,
      fw_write (s := .init 0 216 8) (fun t ht => hmem _ (by omega) (by omega)) (by decide)
        (ho.2.trans (by simp)),
      tag_write (hmem _ (by decide) (by decide)) (by decide), by omega, hw⟩
    · rw [hregs 23 (by decide)]; rfl
    · rw [hregs 24 (by decide)]; show (Sym.ptr 0 160).eval _ = _; simp [Sym.eval, ef.b0]
    · rw [hregs 18 (by decide)]; show (Sym.ptr 0 232).eval _ = _; simp [Sym.eval, ef.b0]
    · rw [hregs 21 (by decide)]; exact (var_eval 21).trans r21
    · rw [hregs 22 (by decide)]; exact (var_eval 22).trans r22
    · rw [hregs 20 (by decide)]; exact (var_eval 20).trans r20

/-! ## Field 16 (`F6+0x4e4`, the optional skip after the base fee) -/

theorem leaves16 : ∀ l ∈ run16_leaves, LeafGoal (F6.plan img) c16 l := by
  intro l hl
  refine lg rfl fun g mh hA hcs => ?_
  obtain ⟨m, _, _, _, _⟩ := g
  dsimp only [c16, cutR] at hA
  obtain ⟨e, hpc, o, r, v0, v1, v2, v3, hs, r19, r18, r23, r24, r21, r22, r20, w160, t168, hr,
    hw⟩ := hA
  have n := e.nums
  dsimp only [c16, cutR] at hcs ⊢
  have hO : Out (envC m mh c0) 176 (m.reg 11 + BitVec.ofNat 64 o) (sl m o r) := out_of hs.out
  have ef := envC_facts m mh c0
  have hne : sl m o r ≠ [] := fun h => by rw [sl_nil hs.fit] at h; omega
  have hr64 := hs.r64 n
  have v18 : (Sym.var 18).eval (envC m mh c0) = BitVec.ofNat 64 r := (var_eval 18).trans r18
  simp only [run16_leaves, List.mem_cons, List.not_mem_nil, or_false] at hl
  cases hd : F2.decode (sl m o r) with
  | error =>
    have hst := out_err hO hd
    rw [fw_err hne hd] at hw
    rcases hl with rfl | rfl | rfl
    · conds; exfalso; simp [hst, Sym.eval_lit] at hcs
    · conds; exfalso; simp [hst, Sym.eval_lit] at hcs
    · exact ⟨by simp, by decide, fun m' hm' hex hfr =>
        mc_goal (memcpy_exit n e hs.fr hm' hfr (by decide) hw) hex (by decide)⟩
  | success b h p =>
    obtain ⟨hst, -, -, hcw, -⟩ := out_ok hO hd
    have hcw' : (Sym.init 0 200 8).eval (envC m mh c0) = BitVec.ofNat 64 (h + p) := hcw
    have hc := (F3.decode_success hd).2.1
    rw [sl_length m hs.fit] at hc
    rw [fw_ok hne hd] at hw
    simp only [Kind.isInt, Bool.false_eq_true, if_false, sl_drop] at hw
    rcases hl with rfl | rfl | rfl
    · -- the second nextUint64
      conds
      obtain ⟨-, h1⟩ := hcs
      rw [v18, hcw'] at h1
      have hrc := cond_len' hr64 h1
      refine ⟨by simp, by decide, fun m1 hm1 hex hfr => ?_⟩
      refine call_goal (k := kN) (x := ()) (c' := c17) rfl hex (mem_cut (by simp [vcPlan])) rfl
        (fun _ => Nat.le_of_ble_eq_true rfl)
        (call_n n e hs.fr hm1 hfr (by decide) (roff := 216)
          (o := o + (h + p) % 2 ^ 64) (r := r - (h + p) % 2 ^ 64) (ret := ret17) (by decide)
          (by decide) (by decide) (by have := hs.fit; omega) rfl (by decide) (by decide) rfl rfl
          (fun t ht => ?_) (fun t ht => ?_) fun m2 hs2 hpc2 hregs hmem => ⟨hpc2, ?_⟩)
      · rw [mb_some (v := .bin .add (.var 19) (.init 0 200 8)) (k := t) (by revert t; decide)]
        show byteOf ((Sym.var 19).eval _ + (Sym.init 0 200 8).eval _) t = _
        have v19 : (Sym.var 19).eval (envC m mh c0) = m.reg 11 + BitVec.ofNat 64 o :=
          (var_eval 19).trans r19
        rw [v19, hcw', adv_ptr]
      · rw [mb_some (v := .bin .sub (.var 18) (.init 0 200 8)) (k := t) (by revert t; decide)]
        show byteOf ((Sym.var 18).eval _ - (Sym.init 0 200 8).eval _) t = _
        rw [v18, hcw', adv_len hr64 hc]
      refine ⟨e, hpc2, _, _, _, _, _, _, hs2, ?_, ?_, ?_, ?_, ?_,
        fw_keep (fun t ht => hmem _ (by omega) (by omega)) (by decide) w160,
        tag_keep (hmem _ (by decide) (by decide)) (by decide) t168, by omega, hw⟩
      · rw [hregs 23 (by decide)]; rfl
      · rw [hregs 24 (by decide)]; show (Sym.ptr 0 160).eval _ = _; simp [Sym.eval, ef.b0, r24]
      · rw [hregs 21 (by decide)]; exact (var_eval 21).trans r21
      · rw [hregs 22 (by decide)]; exact (var_eval 22).trans r22
      · rw [hregs 20 (by decide)]; exact (var_eval 20).trans r20
    · -- success: nothing left after field 16
      conds
      obtain ⟨-, h1⟩ := hcs
      rw [v18, hcw'] at h1
      have hrc := cond_len hr64 h1
      rw [show r - (h + p) % 2 ^ 64 = 0 by omega, (sl_nil (by have := hs.fit; omega)).mpr rfl] at hw
      simp only [fw_nil, Kind.required, Bool.false_eq_true, if_false] at hw
      refine ⟨by simpa using retT_aligned e mh c0, by decide, fun m' hm' hex hfr => ?_⟩
      refine ret_goal (succ_exit' n hs.fr hm' hfr hex (by decide) hw ?_ ?_ ?_ ?_ ?_ ?_)
      · exact (var_eval 21).trans r21
      · exact (var_eval 22).trans r22
      · exact (var_eval 20).trans r20
      · exact ⟨tag_eval t168, fun k hk => by cases hk; exact fw_eval w160⟩
      · exact opt_none rfl
      · exact opt_none rfl
    · conds; exfalso; simp [hst, Sym.eval_lit] at hcs

/-! ## Field 15 (`F6+0x4a8`, after the first nextUint64: the base fee) -/

theorem leaves15 : ∀ l ∈ run15_leaves, LeafGoal (F6.plan img) c15 l := by
  intro l hl
  refine lg rfl fun g mh hA hcs => ?_
  obtain ⟨m, _, _, _, _⟩ := g
  dsimp only [c15, cutR] at hA
  obtain ⟨e, hpc, o, r, v0, v1, v2, hs, r23, r21, r22, r20, hr, hw⟩ := hA
  have n := e.nums
  dsimp only [c15, cutR] at hcs ⊢
  have hN := nout_of (c := c0) hs
  have ef := envC_facts m mh c0
  obtain ⟨old, hslc⟩ := hs.slc
  have hS : SOut (envC m mh c0) (m.reg 11 + BitVec.ofNat 64 o) (BitVec.ofNat 64 r) (sl m o r) :=
    ⟨old, fun j hj => byte0_of (hslc j hj)⟩
  have hne : sl m o r ≠ [] := fun h => by rw [sl_nil hs.fit] at h; omega
  have hr64 : r < 2 ^ 64 := by have := hs.fit; have := n.inHi; unfold Layout.inputHi at this; omega
  rw [fw_next hne rfl] at hw
  simp only [run15_leaves, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · conds
    cases hn : F3.nextUint64 (sl m o r) with
    | some vc =>
      obtain ⟨v, c⟩ := vc
      exfalso; simp [(nout_ok hN hn).1, Sym.eval_lit] at hcs
    | none =>
      rw [hn] at hw
      refine ⟨by simpa using retT_aligned e mh c0, by decide, fun m' hm' hex hfr => ?_⟩
      exact ret_goal (err_exit n hs.fr hm' hfr hex (by decide) (by decide) (by decide)
        (nout_err hN hn) hw)
  all_goals
    conds
    obtain ⟨v, c, hn⟩ : ∃ v c, F3.nextUint64 (sl m o r) = some (v, c) := by
      cases hn : F3.nextUint64 (sl m o r) with
      | none => exfalso; simp [nout_err hN hn, Sym.eval_lit] at hcs
      | some vc => exact ⟨vc.1, vc.2, rfl⟩
    simp only [hn] at hw
    have ho := nout_ok hN hn
    have hso := sout_ok hS hn
    have hc := next_le hn
    rw [sl_length m hs.fit] at hc
    rw [sl_drop] at hw
    obtain ⟨-, h56⟩ := hcs
    rw [hso.2, adv_len hr64 hc] at h56
  · -- success: nothing left after field 15
    simp only [Sym.eval_lit, beq_iff_eq] at h56
    have hr0 : r - c % 2 ^ 64 = 0 := by
      have := (len_eq (r := r - c % 2 ^ 64) (x := 0) (by omega)).mp h56; simpa using this
    rw [hr0, (sl_nil (by have := hs.fit; omega)).mpr rfl] at hw
    simp only [fw_nil, Kind.required, Bool.false_eq_true, if_false] at hw
    refine ⟨by simpa using retT_aligned e mh c0, by decide, fun m' hm' hex hfr => ?_⟩
    refine ret_goal (succ_exit' n hs.fr hm' hfr hex (by decide) hw ?_ ?_ ?_ ?_ ?_ ?_)
    · exact (var_eval 21).trans r21
    · exact (var_eval 22).trans r22
    · exact (var_eval 20).trans r20
    · refine ⟨tag1_eval (by decide) _, fun k hk => ?_⟩
      cases hk
      show (Sym.init 0 144 8).eval _ = _
      rw [ho.2]; simp
    · exact opt_none rfl
    · exact opt_none rfl
  · -- decodeItem for field 16
    simp only [Sym.eval_lit, bne_iff_ne, ne_eq] at h56
    have hr0 : r - c % 2 ^ 64 ≠ 0 := fun h0 => h56 (by rw [h0])
    have h48 : (Sym.init 0 48 8).eval (envC m mh c0) = m.reg 11 + BitVec.ofNat 64 (o + c % 2 ^ 64) := by
      rw [hso.1, adv_ptr]
    have h56' : (Sym.init 0 56 8).eval (envC m mh c0) = BitVec.ofNat 64 (r - c % 2 ^ 64) := by
      rw [hso.2, adv_len hr64 hc]
    refine ⟨by simp, by decide, fun m1 hm1 hex hfr => ?_⟩
    refine call_goal (k := kD) (x := ()) (c' := c16) rfl hex (mem_cut (by simp [vcPlan])) rfl
      (fun _ => Nat.le_of_ble_eq_true rfl)
      (call_d n e hs.fr hm1 hfr (by decide) (off := 176)
        (o := o + c % 2 ^ 64) (r := r - c % 2 ^ 64) (ret := ret16) (by decide) (by decide)
        (by have := hs.fit; omega) rfl (by decide) (by decide)
        (by show (Sym.ptr 0 176).eval _ = _; simp [Sym.eval, ef.b0]) h48 h56'
        fun m2 hs2 hpc2 hregs hmem => ⟨hpc2, ?_⟩)
    refine ⟨e, hpc2, _, _, _, _, _, _, hs2, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fw_write (s := .init 0 144 8) (fun t ht => hmem _ (by omega) (by omega)) (by decide)
        (ho.2.trans (by simp)),
      tag_write (hmem _ (by decide) (by decide)) (by decide), by omega, hw⟩
    · rw [hregs 19 (by decide)]; exact h48
    · rw [hregs 18 (by decide)]; exact h56'
    · rw [hregs 23 (by decide)]; rfl
    · rw [hregs 24 (by decide)]; show (Sym.ptr 0 160).eval _ = _; simp [Sym.eval, ef.b0]
    · rw [hregs 21 (by decide)]; exact (var_eval 21).trans r21
    · rw [hregs 22 (by decide)]; exact (var_eval 22).trans r22
    · rw [hregs 20 (by decide)]; exact (var_eval 20).trans r20

/-! ## Fields 12..14 (optional skips at `F6+0x400`, `F6+0x438`, `F6+0x464`) -/

theorem leaves14 : ∀ l ∈ run14_leaves, LeafGoal (F6.plan img) c14 l := by
  intro l hl
  refine lg rfl fun g mh hA hcs => ?_
  obtain ⟨m, _, _, _, _⟩ := g
  dsimp only [c14, cutR] at hA
  obtain ⟨e, hpc, o, r, v0, v1, v2, hs⟩ := hA
  have n := e.nums
  dsimp only [c14, cutR] at hcs ⊢
  have hr64 := hs.d.r64 n
  have v18 : (Sym.var 18).eval (envC m mh c0) = BitVec.ofNat 64 r := (var_eval 18).trans hs.r18
  have v19 : (Sym.var 19).eval (envC m mh c0) = m.reg 11 + BitVec.ofNat 64 o :=
    (var_eval 19).trans hs.r19
  simp only [run14_leaves, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hs.step rfl with ⟨hd, hw, hst⟩ | ⟨h, p, hst, hcw, hc, hw⟩
  · rcases hl with rfl | rfl | rfl
    · exact ⟨by simp, by decide, fun m' hm' hex hfr =>
        mc_goal (memcpy_exit n e hs.d.fr hm' hfr (by decide) hw) hex (by decide)⟩
    all_goals leaf_infeasible
  rcases hl with rfl | rfl | rfl
  · leaf_infeasible
  · -- the first nextUint64
    conds
    obtain ⟨-, h1⟩ := hcs
    rw [v18, hcw] at h1
    have hrc := cond_len' hr64 h1
    refine ⟨by simp, by decide, fun m1 hm1 hex hfr => ?_⟩
    refine call_goal (k := kN) (x := ()) (c' := c15) rfl hex (mem_cut (by simp [vcPlan])) rfl
      (fun _ => Nat.le_of_ble_eq_true rfl)
      (call_n n e hs.d.fr hm1 hfr (by decide) (roff := 144) (o := o + (h + p) % 2 ^ 64)
        (r := r - (h + p) % 2 ^ 64) (ret := ret15) (by decide) (by decide) (by decide)
        (by have := hs.d.fit; omega) rfl (by decide) (by decide) rfl rfl (fun t ht => ?_)
        (fun t ht => ?_) fun m2 hs2 hpc2 hregs hmem => ⟨hpc2, ?_⟩)
    · rw [mb_some (v := .bin .add (.var 19) (.init 0 128 8)) (k := t) (by revert t; decide)]
      show byteOf ((Sym.var 19).eval _ + (Sym.init 0 128 8).eval _) t = _
      rw [v19, hcw, adv_ptr]
    · rw [mb_some (v := .bin .sub (.var 18) (.init 0 128 8)) (k := t) (by revert t; decide)]
      show byteOf ((Sym.var 18).eval _ - (Sym.init 0 128 8).eval _) t = _
      rw [v18, hcw, adv_len hr64 hc]
    refine ⟨e, hpc2, _, _, _, _, _, hs2, ?_, ?_, ?_, ?_, by omega, hw⟩
    · rw [hregs 23 (by decide)]; rfl
    · rw [hregs 21 (by decide)]; exact (var_eval 21).trans hs.r21
    · rw [hregs 22 (by decide)]; exact (var_eval 22).trans hs.r22
    · rw [hregs 20 (by decide)]; exact (var_eval 20).trans hs.r20
  · -- success: nothing left after field 14
    conds
    obtain ⟨-, h1⟩ := hcs
    rw [v18, hcw] at h1
    have hrc := cond_len hr64 h1
    rw [show r - (h + p) % 2 ^ 64 = 0 by omega, (sl_nil (by have := hs.d.fit; omega)).mpr rfl] at hw
    simp only [schedule, List.drop, fw_nil, Kind.required, Bool.false_eq_true, if_false] at hw
    refine ⟨by simpa using retT_aligned e mh c0, by decide, fun m' hm' hex hfr => ?_⟩
    refine ret_goal (succ_exit' n hs.d.fr hm' hfr hex (by decide) hw ?_ ?_ ?_ ?_ ?_ ?_)
    · exact (var_eval 21).trans hs.r21
    · exact (var_eval 22).trans hs.r22
    · exact (var_eval 20).trans hs.r20
    · exact opt_none rfl
    · exact opt_none rfl
    · exact opt_none rfl

/-- Fields 12 and 13: the error tail, the missing-field success, or the next decodeItem. -/
theorem opt_leaves {k pc ret B' : Nat} {ls : List Leaf} (hk : schedule[k]? = some .optSkip)
    (hk1 : (schedule.drop (k + 1)).head?.map Kind.required = some false)
    (hls : ∀ l ∈ ls,
      (l.exit = .at Layout.memcpyEntry ∧ l.conds = [.ne (.init 0 136 2) (.lit 0)] ∧
        memcpyOK l.S = true ∧ l.S.steps = 20 ∧ l.obligs = []) ∨
      (l.exit = .ret retT ∧
        l.conds = [.eq (.init 0 136 2) (.lit 0), .eq (.var 18) (.init 0 128 8)] ∧
        succOK l.S [.var 21, .var 22, .var 20, .lit 0, .lit 0, .lit 0, .lit 0, .lit 0, .lit 0] = true ∧
        l.S.steps = 27 ∧ l.obligs = [.aligned retT 4]) ∨
      (l.exit = .call F2.entry ret ∧
        l.conds = [.eq (.init 0 136 2) (.lit 0), .ne (.var 18) (.init 0 128 8)] ∧
        keepOK l.S = true ∧ l.S.steps = 11 ∧ l.obligs = [] ∧ l.S.reg 1 = .lit ret ∧
        l.S.reg 10 = .ptr 0 104 ∧ l.S.reg 11 = .bin .add (.var 19) (.init 0 128 8) ∧
        l.S.reg 12 = .bin .sub (.var 18) (.init 0 128 8) ∧ l.S.reg 19 = l.S.reg 11 ∧
        l.S.reg 18 = l.S.reg 12 ∧ l.S.reg 21 = .var 21 ∧ l.S.reg 22 = .var 22 ∧
        l.S.reg 20 = .var 20))
    (hra : (BitVec.ofNat 64 ret &&& ~~~(1 : Word)).toNat % 4 = 0)
    (hrp : (BitVec.ofNat 64 ret &&& ~~~(1 : Word)).toNat = ret)
    (hc' : cutR ret xN (AO img (k + 1) ret) B' ∈ (F6.plan img).cuts)
    (hret : (F6.plan img).callee ret = some kD) :
    ∀ l ∈ ls, LeafGoal (F6.plan img) (cutR pc xN (AO img k pc) (11 + 75 + B')) l := by
  intro l hl
  refine lg rfl fun g mh hA hcs => ?_
  obtain ⟨m, _, _, _, _⟩ := g
  dsimp only [cutR] at hA
  obtain ⟨e, hpc, o, r, v0, v1, v2, hs⟩ := hA
  have n := e.nums
  dsimp only [cutR] at hcs ⊢
  have hr64 := hs.d.r64 n
  have v18 : (Sym.var 18).eval (envC m mh c0) = BitVec.ofNat 64 r := (var_eval 18).trans hs.r18
  have v19 : (Sym.var 19).eval (envC m mh c0) = m.reg 11 + BitVec.ofNat 64 o :=
    (var_eval 19).trans hs.r19
  rcases hls l hl with ⟨hex0, hc0, hk0, hst0, hob0⟩ | ⟨hex0, hc0, hk0, hst0, hob0⟩ |
    ⟨hex0, hc0, hk0, hst0, hob0, g1, g10, g11, g12, g19, g18, g21, g22, g20⟩ <;> rw [hc0] at hcs
  · conds
    rcases hs.step hk with ⟨hd, hw, hst⟩ | ⟨h, p, hst, -⟩
    · refine ⟨by simp [hob0], by omega, fun m' hm' hex hfr => ?_⟩
      rw [hex0] at hex ⊢
      exact mc_goal (memcpy_exit n e hs.d.fr hm' hfr hk0 hw) hex (by omega)
    · exfalso; simp [hst, Sym.eval_lit] at hcs
  · conds
    rcases hs.step hk with ⟨hd, hw, hst⟩ | ⟨h, p, hst, hcw, hc, hw⟩
    · exfalso; simp [hst, Sym.eval_lit] at hcs
    obtain ⟨-, h1⟩ := hcs
    rw [v18, hcw] at h1
    have hrc := cond_len hr64 h1
    rw [show r - (h + p) % 2 ^ 64 = 0 by omega, (sl_nil (by have := hs.d.fit; omega)).mpr rfl] at hw
    have hw' : walk (inputOf m) = some [v0, v1, v2] := by
      rw [hw]
      cases hd' : schedule.drop (k + 1) with
      | nil => rfl
      | cons k' later =>
        rw [hd'] at hk1
        simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hk1
        simp [fw_nil, hk1]
    refine ⟨by simp [hob0, retT_aligned e mh c0], by omega, fun m' hm' hex hfr => ?_⟩
    rw [hex0] at hex ⊢
    refine ret_goal (succ_exit n hs.d.fr hm' hfr hex hk0 hw' ?_ ?_ ?_ (opt_none rfl)
      (opt_none rfl) (opt_none rfl))
    · exact (var_eval 21).trans hs.r21
    · exact (var_eval 22).trans hs.r22
    · exact (var_eval 20).trans hs.r20
  · conds
    rcases hs.step hk with ⟨hd, hw, hst⟩ | ⟨h, p, hst, hcw, hc, hw⟩
    · exfalso; simp [hst, Sym.eval_lit] at hcs
    obtain ⟨-, h1⟩ := hcs
    rw [v18, hcw] at h1
    have hrc := cond_len' hr64 h1
    have e11 : (l.S.reg 11).eval (envC m mh c0) =
        m.reg 11 + BitVec.ofNat 64 (o + (h + p) % 2 ^ 64) := by
      rw [g11]; show (Sym.var 19).eval _ + (Sym.init 0 128 8).eval _ = _; rw [v19, hcw, adv_ptr]
    have e12 : (l.S.reg 12).eval (envC m mh c0) = BitVec.ofNat 64 (r - (h + p) % 2 ^ 64) := by
      rw [g12]; show (Sym.var 18).eval _ - (Sym.init 0 128 8).eval _ = _
      rw [v18, hcw, adv_len hr64 hc]
    refine ⟨by simp [hob0], by omega, fun m1 hm1 hex hfr => ?_⟩
    rw [hex0] at hex ⊢
    refine call_goal (k := kD) (x := ()) hret hex hc' rfl (fun _ => by simp only [kD, cutR, F2.bound]; omega)
      (call_d n e hs.d.fr hm1 hfr hk0 (off := 104) (by decide) (by decide)
        (by have := hs.d.fit; omega) g1 hra hrp
        (by rw [g10]; simp [Sym.eval, (envC_facts m mh c0).b0]) e11 e12
        fun m2 hs2 hpc2 hregs _ => ⟨hpc2, e, hpc2, _, _, _, _, _,
          ⟨hs2, ?_, ?_, ?_, ?_, ?_, by omega, hw⟩⟩)
    · rw [hregs 19 (by decide)]; show (l.S.reg 19).eval _ = _; rw [g19]; exact e11
    · rw [hregs 18 (by decide)]; show (l.S.reg 18).eval _ = _; rw [g18]; exact e12
    · rw [hregs 21 (by decide)]; show (l.S.reg 21).eval _ = _; rw [g21]
      exact (var_eval 21).trans hs.r21
    · rw [hregs 22 (by decide)]; show (l.S.reg 22).eval _ = _; rw [g22]
      exact (var_eval 22).trans hs.r22
    · rw [hregs 20 (by decide)]; show (l.S.reg 20).eval _ = _; rw [g20]
      exact (var_eval 20).trans hs.r20

theorem leaves13 :
    ∀ l ∈ run13_leaves, LeafGoal (F6.plan img) (cutR ret13 xN (AO img 13 ret13) (11 + 75 + 646)) l :=
  opt_leaves (k := 13) (pc := ret13) (ret := ret14) (B' := 646) rfl rfl (by decide) (by decide) (by decide)
    (mem_cut (by simp [vcPlan, c14])) rfl

theorem leaves12 :
    ∀ l ∈ run12_leaves, LeafGoal (F6.plan img) (cutR ret12 xN (AO img 12 ret12) (11 + 75 + 732)) l :=
  opt_leaves (k := 12) (pc := ret12) (ret := ret13) (B' := 732) rfl rfl (by decide) (by decide) (by decide)
    (mem_cut (by simp [vcPlan, c13])) rfl

/-! ## Leaf items of fields 12..18 -/

theorem F6.leaf_400_0 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[14]!
    (((F6.plan img).leaves addr% F6 + 0x400)[0]!) := fun _ => leaves12 _ (getElem!_mem _ 0 (by decide))
theorem F6.leaf_400_1 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[14]!
    (((F6.plan img).leaves addr% F6 + 0x400)[1]!) := fun _ => leaves12 _ (getElem!_mem _ 1 (by decide))
theorem F6.leaf_400_2 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[14]!
    (((F6.plan img).leaves addr% F6 + 0x400)[2]!) := fun _ => leaves12 _ (getElem!_mem _ 2 (by decide))
theorem F6.leaf_438_0 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[15]!
    (((F6.plan img).leaves addr% F6 + 0x438)[0]!) := fun _ => leaves13 _ (getElem!_mem _ 0 (by decide))
theorem F6.leaf_438_1 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[15]!
    (((F6.plan img).leaves addr% F6 + 0x438)[1]!) := fun _ => leaves13 _ (getElem!_mem _ 1 (by decide))
theorem F6.leaf_438_2 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[15]!
    (((F6.plan img).leaves addr% F6 + 0x438)[2]!) := fun _ => leaves13 _ (getElem!_mem _ 2 (by decide))
theorem F6.leaf_464_0 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[16]!
    (((F6.plan img).leaves addr% F6 + 0x464)[0]!) := fun _ => leaves14 _ (getElem!_mem _ 0 (by decide))
theorem F6.leaf_464_1 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[16]!
    (((F6.plan img).leaves addr% F6 + 0x464)[1]!) := fun _ => leaves14 _ (getElem!_mem _ 1 (by decide))
theorem F6.leaf_464_2 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[16]!
    (((F6.plan img).leaves addr% F6 + 0x464)[2]!) := fun _ => leaves14 _ (getElem!_mem _ 2 (by decide))
theorem F6.leaf_4a8_0 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[17]!
    (((F6.plan img).leaves addr% F6 + 0x4a8)[0]!) := fun _ => leaves15 _ (getElem!_mem _ 0 (by decide))
theorem F6.leaf_4a8_1 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[17]!
    (((F6.plan img).leaves addr% F6 + 0x4a8)[1]!) := fun _ => leaves15 _ (getElem!_mem _ 1 (by decide))
theorem F6.leaf_4a8_2 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[17]!
    (((F6.plan img).leaves addr% F6 + 0x4a8)[2]!) := fun _ => leaves15 _ (getElem!_mem _ 2 (by decide))
theorem F6.leaf_4e4_0 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[18]!
    (((F6.plan img).leaves addr% F6 + 0x4e4)[0]!) := fun _ => leaves16 _ (getElem!_mem _ 0 (by decide))
theorem F6.leaf_4e4_1 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[18]!
    (((F6.plan img).leaves addr% F6 + 0x4e4)[1]!) := fun _ => leaves16 _ (getElem!_mem _ 1 (by decide))
theorem F6.leaf_4e4_2 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[18]!
    (((F6.plan img).leaves addr% F6 + 0x4e4)[2]!) := fun _ => leaves16 _ (getElem!_mem _ 2 (by decide))
theorem F6.leaf_568_0 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[19]!
    (((F6.plan img).leaves addr% F6 + 0x568)[0]!) := fun _ => leaves17 _ (getElem!_mem _ 0 (by decide))
theorem F6.leaf_568_1 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[19]!
    (((F6.plan img).leaves addr% F6 + 0x568)[1]!) := fun _ => leaves17 _ (getElem!_mem _ 1 (by decide))
theorem F6.leaf_568_2 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[19]!
    (((F6.plan img).leaves addr% F6 + 0x568)[2]!) := fun _ => leaves17 _ (getElem!_mem _ 2 (by decide))
theorem F6.leaf_59c_0 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[20]!
    (((F6.plan img).leaves addr% F6 + 0x59c)[0]!) := fun _ => leaves18 _ (getElem!_mem _ 0 (by decide))
theorem F6.leaf_59c_1 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[20]!
    (((F6.plan img).leaves addr% F6 + 0x59c)[1]!) := fun _ => leaves18 _ (getElem!_mem _ 1 (by decide))

end ZesuExec.Fn.F6
