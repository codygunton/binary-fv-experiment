import ZesuExec.Fn.SortBlock.C9057.IpS1Leaves

/-!
# `sort.block.block__anon_9057`: the pair's first comparison and its outcomes (S33 segment 1; plan 319, 320)

* `B9057+0x4ae8` → `lt(items[B.end - 1], items[A.start])` → `B9057+0x4b38` (`c`), slots 208/384 stored;
* `B9057+0x4b38`: false → `lt(items[A.end], items[A.end - 1])` → `B9057+0x50a0` (`k`); true → the
  rotation's first reversal `B9057+0x4bc8` (`rA`, `t = 0`); the exits that skip a reversal need a
  run of fewer than 2 elements and are infeasible (arithmetic: `|A|, |B| ≥ 2`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs revAt rev)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR w_ult w_add pa pb pe pn0 pnn pfl)

set_option maxRecDepth 8000

/-- A frame slot's value as a number. -/
theorem s1IS {m mh : Machine} {L : List (Nat × Word)} (hsl : SlotsAre mh (frame cfg m) L) {off x : Nat}
    (hin : (off, w x) ∈ L) (hx : x < 2 ^ 64) : iS off m mh = x := by
  unfold iS; rw [MergeInPlace.u64_frame (SlotsAre.get hsl hin)]; exact C10553.w_toNat hx

/-- The body's work measure from slots 208 and 384. -/
theorem s1WP {m mh : Machine} {g D j s : Nat} {L : List (Nat × Word)}
    (hsl : SlotsAre mh (frame cfg m) (ip9BS m g D j s ++ L)) (hl : len m < 2 ^ 28)
    (he : pe m D g j ≤ len m) (ha : ia m D g s j ≤ pe m D g j) :
    iS 208 m mh = pe m D g j ∧ wP m mh = pe m D g j - ia m D g s j ∧ iS 384 m mh = 24 * ia m D g s j := by
  have h208 := s1IS hsl (off := 208) (x := pe m D g j) (by simp [ip9BS]) (by omega)
  have h384 := s1IS hsl (off := 384) (x := 24 * ia m D g s j) (by simp [ip9BS]) (by omega)
  refine ⟨h208, ?_, h384⟩
  unfold wP; rw [h208, h384]; omega

/-! ## `B9057+0x4ae8` → `lt(items[B.end - 1], items[A.start])` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_4ae8_0 : LeafGoal B9057.plan B9057.plan.cuts[319]! (B9057.plan.leaves addr% B9057 + 0x4ae8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, hpre, hpc, hcom, hlv, hip, hsl, hit, hr⟩ := ih9F_iff.mp hA
  obtain ⟨h1, -, h3, h4, hl28, hpa, -⟩ := ip9_bounds hpre hlv hip
  have hr' := hr
  simp only [IpH9.regs, RegsAre] at hr'
  obtain ⟨r1, r9, r10, r19, r22, r27, -⟩ := hr'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hS := lvSlS hsl (by simp [ip3S, i1B, IpH9.slots]) hlv hl28
  have s256 : (Sym.init 0 256 8).eval (envF cfg m mh) = pmk m 24 :=
    lvSlot hsl (by simp [ip3S, i1B, Lv.slots, lvBase, IpH9.slots])
  have e384 : (Sym.bin .sub (.bin .sll (.var 19) (.lit 5)) (.bin .sll (.var 19) (.lit 3))).eval (envF cfg m mh) =
      w (24 * ia m D g s j) := by
    simp only [Sym.eval_bin, Sym.eval_lit, Sym.eval_var, BinOp.eval, v 19 (by decide), r19]; exact w24 _ (by omega)
  have e18 : (Sym.bin .sub (.bin .sll (.var 9) (.lit 5)) (.bin .sll (.var 9) (.lit 3))).eval (envF cfg m mh) =
      w (24 * pe m D g j) := by
    simp only [Sym.eval_bin, Sym.eval_lit, Sym.eval_var, BinOp.eval, v 9 (by decide), r9]; exact w24 _ (by omega)
  refine ⟨by simp, by dsimp only; unfold bPb; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hik⟩ := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hk0 := lvSlotsKeep hm' (by decide) (by rfl) hsl
  have f208 := lvU64Val hm' (by decide) (off := 208) rfl (by decide)
    ((Sym.eval_var _ _).trans ((v 1 (by decide)).trans r1))
  have f384 := lvU64Val hm' (by decide) (off := 384) rfl (by decide) e384
  have hsl' : SlotsAre m' (frame cfg m) (Ip9B.slots m g D j s .c) := by
    simp only [Ip9B.slots, ip9BS]
    exact SlotsAre.append hk0 ⟨f208, f384, trivial⟩
  obtain ⟨G1, Gc, hG1, hp, hs⟩ := hit
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hik
  have g1 : m'.reg 1 = w addr% B9057 + 0x4b38 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = ip m (pe m D g j - 1) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, Rotate.reg_at hm' 10]
    show (Sym.bin .add (.init 0 256 8) (.bin .sub (.bin .sll (.var 9) (.lit 5)) (.bin .sll (.var 9) (.lit 3)))).eval _ = _
    rw [Sym.eval_bin, e18, s256]
    show pmk m 24 + w (24 * pe m D g j) = _
    rw [pmk_add (by decide) (by omega)]; exact pw_congr (by omega)
  have e20 : (Sym.bin .add (.var 27) (.bin .sub (.bin .sll (.var 19) (.lit 5)) (.bin .sll (.var 19) (.lit 3)))).eval
      (envF cfg m mh) = ip m (ia m D g s j) :=
    w24v (b := .var 27) ((v 27 (by decide)).trans r27) r19 (by decide) (by omega)
  have g11 : m'.reg 11 = ip m (ia m D g s j) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, Rotate.reg_at hm' 11]; exact e20
  have hR : RegsAre m' (Ip9B.regs m g D j s 0 .c) := by
    simp only [Ip9B.regs, RegsAre]
    refine ⟨(Rotate.reg_at hm' 9).trans r9, ?_, (Rotate.reg_at hm' 19).trans r19, ?_,
      (Rotate.reg_at hm' 22).trans r22, (Rotate.reg_at hm' 27).trans r27, trivial⟩
    · rw [Rotate.reg_at hm' 18]; exact e18
    · rw [Rotate.reg_at hm' 20]; exact e20
  have E1 : EAt m m' (m'.reg 10) Gc (pe m D g j - 1) := .inl ⟨hs', by omega, g10⟩
  have E0 : EAt m m' (m'.reg 11) Gc (ia m D g s j) := .inl ⟨hs', by omega, g11⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callE_pre hpre hcom' E1 E0 (by rw [g10, g11]; exact ip_ne (by omega) (by omega) (by omega))
      (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', h10'', hpc'', hcs, hfk, hik'⟩ := callE_post hpre hcom' E1 E0 hpost
  all_goals have hsl'' := slots_frame hfk (by simp [Ip9B.slots, ip9BS, ip3S, i1B, Lv.slots, lvBase, ipPull,
    IpH9.slots]) hsl'
  all_goals have hR'' := qRegsSaved hcs (by simp [Ip9B.regs]) hR
  · rw [hpc'', g1]; decide
  · exact ip9BF_iff.mpr ⟨g, D, j, s, 0, hpre, by rw [hpc'', g1]; decide, hcom'', hlv, hip, hsl'',
      ⟨G1, Gc, hG1, hp, hs'.keep hik', h10''⟩, hR''⟩
  · have hS'' := lvSlS hsl'' (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
    obtain ⟨h208, hwp, h384⟩ := s1WP (L := []) (by simpa [Ip9B.slots] using hsl'') hl28 h4 (by omega)
    unfold bQ9 bPb bI0; dsimp only
    rw [hS, hS'', h208, hwp, h384, show mh.reg (Fin.ofNat 32 10) = w (pa m D g j) from r10,
      C10553.w_toNat (by omega)]
    simp only [ltC, AeLessThan.bound]
    omega

/-! ## `B9057+0x4b38` -/

/-- The first reversal's half `(A.end − A.start) / 2` is not `0`. -/
theorem s1_c_hA {m mh : Machine} (hA : (ip9BF addr% B9057 + 0x4b38 .c).A m mh)
    (h : (((mh.reg (Fin.ofNat 32 22) - mh.reg (Fin.ofNat 32 19)) >>> ((BitVec.ofNat 64 1).toNat % 64)) == 0#64) = true) :
    False := by
  obtain ⟨g, D, j, s, t, hpre, hpc, hcom, hlv, hip, hsl, -, hr⟩ := ip9BF_iff.mp hA
  obtain ⟨h1, -, h3, h4, hl28, -⟩ := ip9_bounds hpre hlv hip
  simp only [Ip9B.regs, RegsAre] at hr
  obtain ⟨-, -, r19, -, r22, -⟩ := hr
  rw [r19, r22, wsub (by omega) (by omega), pwSrl1 (by omega), pwEq0 (by omega)] at h
  omega

theorem B9057.leaf_4b38_1 : LeafGoal B9057.plan B9057.plan.cuts[320]! (B9057.plan.leaves addr% B9057 + 0x4b38)[1]! := by
  -- infeasible (arithmetic): `|A| ≥ 2`
  leaf_intro
  intro m mh hA hc
  exfalso
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh 22 (by decide),
    envF_vars cfg m mh 19 (by decide)] at hc1
  exact s1_c_hA hA hc1

theorem B9057.leaf_4b38_2 : LeafGoal B9057.plan B9057.plan.cuts[320]! (B9057.plan.leaves addr% B9057 + 0x4b38)[2]! := by
  -- infeasible (arithmetic): `|A| ≥ 2`
  leaf_intro
  intro m mh hA hc
  exfalso
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh 22 (by decide),
    envF_vars cfg m mh 19 (by decide)] at hc1
  exact s1_c_hA hA hc1

theorem B9057.leaf_4b38_3 : LeafGoal B9057.plan B9057.plan.cuts[320]! (B9057.plan.leaves addr% B9057 + 0x4b38)[3]! := by
  -- infeasible (arithmetic): `|A| ≥ 2`
  leaf_intro
  intro m mh hA hc
  exfalso
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh 22 (by decide),
    envF_vars cfg m mh 19 (by decide)] at hc1
  exact s1_c_hA hA hc1

-- `lt(items[B.end-1], items[A.start])` true: the rotation's first reversal, `t = 0`.
set_option maxHeartbeats 400000 in
theorem B9057.leaf_4b38_4 : LeafGoal B9057.plan B9057.plan.cuts[320]! (B9057.plan.leaves addr% B9057 + 0x4b38)[4]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, t, hpre, hpc, hcom, hlv, hip, hsl, ⟨G1, Gc, hG1, hp, hs, h10⟩, hr⟩ := ip9BF_iff.mp hA
  obtain ⟨h1, -, h3, h4, hl28, -⟩ := ip9_bounds hpre hlv hip
  simp only [Ip9B.regs, RegsAre] at hr
  obtain ⟨r9, r18, r19, r20, r22, r27, -⟩ := hr
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s224 : (Sym.init 0 224 8).eval (envF cfg m mh) = pmk m 12 :=
    lvSlot hsl (by simp [Ip9B.slots, ip9BS, ip3S, i1B, Lv.slots, lvBase])
  have s240 : (Sym.init 0 240 8).eval (envF cfg m mh) = ptr m + w 11 :=
    lvSlot hsl (by simp [Ip9B.slots, ip9BS, ip3S, i1B, Lv.slots, lvBase])
  have s384 : (Sym.init 0 384 8).eval (envF cfg m mh) = w (24 * ia m D g s j) :=
    lvSlot hsl (by simp [Ip9B.slots, ip9BS])
  have hS := lvSlS hsl (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
  obtain ⟨h208, hwp, h384⟩ := s1WP (L := []) (by simpa [Ip9B.slots] using hsl) hl28 h4 (by omega)
  have eba : (Sym.bin .sub (.var 22) (.var 19)).eval (envF cfg m mh) = w (pb m D g j - ia m D g s j) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), v 19 (by decide), r22, r19]
    exact wsub (by omega) (by omega)
  refine ⟨by simp, by dsimp only; unfold bQ9; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hik⟩ := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hk := lvSlotsKeep hm' (by decide) (by rfl) hsl
  have f352 := lvU64Val hm' (by decide) (off := 352) rfl (by decide)
    ((Sym.eval_var _ _).trans ((v 22 (by decide)).trans r22))
  have f184 := lvU64Val hm' (by decide) (off := 184) rfl (by decide)
    ((Sym.eval_var _ _).trans ((v 9 (by decide)).trans r9))
  have f328 := lvU64Val hm' (by decide) (off := 328) rfl (by decide)
    ((Sym.eval_var _ _).trans ((v 19 (by decide)).trans r19))
  have hsl' : SlotsAre m' (frame cfg m) (Ip9B.slots m g D j s .rA) := by
    simp only [Ip9B.slots]
    exact SlotsAre.append (by simpa [Ip9B.slots] using hk) ⟨f352, f184, f328, trivial⟩
  have g10 : m'.reg (Fin.ofNat 32 10) = ip m (ia m D g s j + 0) + w 11 := by
    rw [Rotate.reg_at hm' 10]
    show (Sym.bin .add (.init 0 240 8) (.init 0 384 8)).eval _ = _
    simp only [Sym.eval_bin, BinOp.eval, s240, s384, ip, add_w_add]
    exact pw_congr (by omega)
  have g11 : m'.reg (Fin.ofNat 32 11) = w (pb m D g j - ia m D g s j) := by
    rw [Rotate.reg_at hm' 11]; exact eba
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (pb m D g j - 1 - 0) + w 12 := by
    rw [Rotate.reg_at hm' 12]
    show (Sym.bin .add (.init 0 224 8) (.bin .sub (.bin .sll (.var 22) (.lit 5)) (.bin .sll (.var 22) (.lit 3)))).eval _ = _
    rw [w24v s224 r22 (by decide) (by omega), pmk_add (by decide) (by omega), ip, add_w_add]
    exact pw_congr (by omega)
  have g13 : m'.reg (Fin.ofNat 32 13) = ip m (ia m D g s j + (pb m D g j - ia m D g s j) / 2) + w 11 := by
    rw [Rotate.reg_at hm' 13]
    show (Sym.bin .add (.bin .add (.init 0 240 8) (.init 0 384 8)) (.bin .sub
      (.bin .sll (.bin .srl (.bin .sub (.var 22) (.var 19)) (.lit 1)) (.lit 5))
      (.bin .sll (.bin .srl (.bin .sub (.var 22) (.var 19)) (.lit 1)) (.lit 3)))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_lit, Sym.eval_var, BinOp.eval, v 22 (by decide), v 19 (by decide), r22, r19,
      s240, s384]
    rw [wsub (by omega) (by omega), pwSrl1 (by omega), w24 _ (by omega), add_w_add, add_w_add, ip, add_w_add]
    exact pw_congr (by omega)
  have g18 := (Rotate.reg_at hm' 18).trans r18
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip9BF_iff.mpr ⟨g, D, j, s, 0, hpre, he, hcom', hlv, ⟨hip, by omega⟩, hsl',
      ⟨G1, Gc, hG1, hp, by rw [Rotate.revAt_zero]; exact hs.keep hik, hlt⟩, ?_⟩
    simp only [Ip9B.regs, RegsAre]
    exact ⟨g10, g11, g12, g13, g18, trivial⟩
  · obtain ⟨h208', hwp', h384'⟩ := s1WP (L := [(352, _), (184, _), (328, _)]) (by simpa [Ip9B.slots] using hsl') hl28 h4
      (by omega)
    have hS' := lvSlS hsl' (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
    have hw := ipDiff24 m (c := 11)
      (show ia m D g s j + 0 ≤ ia m D g s j + (pb m D g j - ia m D g s j) / 2 by omega) (by omega)
    unfold bQ9 wR bI0; dsimp only
    rw [hS, hS', h208, h208', hwp, hwp', h384, h384', g13, g10, hw]
    omega

end ZesuExec.Fn.SortBlock.C9057
