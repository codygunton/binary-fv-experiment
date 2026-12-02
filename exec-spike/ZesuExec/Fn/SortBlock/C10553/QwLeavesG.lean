import ZesuExec.Fn.SortBlock.C10553.QwModel

/-!
# `sort.block.block__anon_10553`: the 4-way cache branch's quad end (programme plan S28)

The quad loop's end, from `r4` (`B10553+0x2580`: `lt(A2.first, B1.last)` false, the quad is already
sorted: `quad_keep`), `qd` (`B10553+0x2b9c`) and `qdm` (`B10553+0x2bc8`): the next quad (`B10553+0x226c`,
`e < len`) or the level's end (`B10553+0x21d0`, every quad merged: `qinv_end`, level `2g`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Inv MergeOf)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

section
variable {m : Machine} {g D j : Nat}

/-- `e < len`: another quad follows. -/
theorem qwG_quad_next (hlv : LvOk m g D) (hlt : qv m D g j 4 < len m) : 4 * (j + 1) * g < D := by
  have hR : sR m D < D := Nat.mod_lt _ hlv.1
  rcases Nat.lt_or_ge (4 * (j + 1) * g) D with h | h
  · exact h
  · have := decAt_mono (S := sS m D) hR
      (show D ≤ (4 * j + 4) * g by rw [show 4 * j + 4 = 4 * (j + 1) by omega]; exact h)
    rw [decAt_D hR] at this
    have hl : len m = D * sS m D + sR m D := (Nat.div_add_mod _ _).symm
    simp only [qv, lv] at hlt; omega

/-- `e ≥ len`: the level is done. -/
theorem qwG_quad_last (hlv : LvOk m g D) (hge : len m ≤ qv m D g j 4) : D ≤ 4 * (j + 1) * g := by
  have hR : sR m D < D := Nat.mod_lt _ hlv.1
  have hS : 0 < sS m D := by
    have := (Nat.le_div_iff_mul_le hlv.1).2 (show 4 * D ≤ len m from hlv.2.1); simp only [sS]; omega
  rcases Nat.lt_or_ge (4 * (j + 1) * g) D with h | h
  · have := decAt_lt_len (S := sS m D) hR hS (k := (4 * j + 4) * g)
      (by rw [show 4 * j + 4 = 4 * (j + 1) by omega]; exact h)
    have hl : len m = D * sS m D + sR m D := (Nat.div_add_mod _ _).symm
    simp only [qv, lv] at hge; omega
  · exact h

theorem qwG_qv_next : qv m D g (j + 1) 0 = qv m D g j 4 := by
  simp only [qv, show 4 * (j + 1) + 0 = 4 * j + 4 by omega]

theorem qwG_qn_next : qn m D g (j + 1) 0 = qn m D g j 4 := by
  simp only [qn, show 4 * (j + 1) + 0 = 4 * j + 4 by omega]

/-- `numerator` of the next quad: `s7 - ((f - 1) & D)`. -/
theorem qwG_n_next (hlv : LvOk m g D) (hl : len m < 2 ^ 26) :
    w (qs7 m D g j) - (qfl m D g j + BitVec.ofNat 64 18446744073709551615 &&& w D) =
      w (qn m D g (j + 1) 0) := by
  have hD := hlv.1
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; omega
  have h3 := numAt_lt (R := sR m D) hD ((4 * j + 3) * g)
  have h4 := numAt_lt (R := sR m D) hD g
  have s3 := (quad_succ (m := m) (g := g) (j := j) hD 3).2
  simp only [show (3 : Nat) + 1 = 4 from rfl] at s3
  rw [qwG_qn_next, s3]
  simp only [qfl, qs7, qn, lR] at *
  rw [w_ite01, w_add, w_subcarry _ (by omega) (by omega) (fun h => by omega)]
  by_cases h : numAt (sR m D) D ((4 * j + 3) * g) + numAt (sR m D) D g < D <;>
    simp only [h, if_true, if_false] <;> congr 1 <;> omega

/-- The level after a 4-way level of group size `g`: `2g`. -/
theorem qwG_lvOk (hlv : LvOk m g D) (hq : QwOk m g D) : LvOk m (2 * g) D :=
  ⟨hlv.1, hlv.2.1, hlv.2.2.1, hlv.2.2.2.1, by have := hlv.2.2.2.2.1; omega,
    by have := q4_le hlv hq; have := hlv.2.2.2.2.1; omega, (lv_two_le hlv).2⟩

theorem qwG_r14_hi (hlv : LvOk m g D) (hl : len m < 2 ^ 26) (h : D ≤ 2 * lR m D g) :
    w (lR m D g) <<< ((BitVec.ofNat 64 1).toNat % 64) - w D = w (lR m D (2 * g)) := by
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; omega
  have hn := numAt_lt (R := sR m D) hlv.1 g
  show _ = w (numAt (sR m D) D (2 * g))
  rw [shl1, (decAt_grp (S := 0) (g := g) (lv_sR hlv)).2, if_neg (by simp only [lR] at h; omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [lR] at *
  simp only [BitVec.toNat_sub, w, BitVec.toNat_ofNat]
  omega

theorem qwG_r14_lo (hlv : LvOk m g D) (h : 2 * lR m D g < D) :
    w (lR m D g) <<< ((BitVec.ofNat 64 1).toNat % 64) = w (lR m D (2 * g)) := by
  show _ = w (numAt (sR m D) D (2 * g))
  rw [shl1, (decAt_grp (S := 0) (g := g) (lv_sR hlv)).2, if_pos (by simp only [lR] at h; omega)]

theorem qwG_r15_hi (hlv : LvOk m g D) (h : D ≤ 2 * lR m D g) :
    w (2 * lS m D g) + BitVec.ofNat 64 1 = w (lS m D (2 * g)) := by
  show _ = w (decAt (sS m D) (sR m D) D (2 * g))
  rw [(decAt_grp (S := sS m D) (g := g) (lv_sR hlv)).1, if_neg (by simp only [lR] at h; omega)]
  exact w_add _ _

theorem qwG_r15_lo (hlv : LvOk m g D) (h : 2 * lR m D g < D) :
    w (2 * lS m D g) = w (lS m D (2 * g)) := by
  show _ = w (decAt (sS m D) (sR m D) D (2 * g))
  rw [(decAt_grp (S := sS m D) (g := g) (lv_sR hlv)).1, if_pos (by simp only [lR] at h; omega)]
  rfl

end

section
variable {m m' : Machine} {g D j : Nat} {Gc : Nat → Nat → Byte}

/-- The next quad's head form. -/
theorem qwG_hd (hpre : Pre cfg m) (hpc : m'.pc.toNat = addr% B10553 + 0x226c) (hcom : Common cfg m m')
    (hlv : LvOk m g D) (hq : QwOk m g D) (hlt : qv m D g j 4 < len m)
    (hsl : SlotsAre m' (frame cfg m) (qBase m g D))
    (hinv : QInv cfg (G0 cfg m) (sS m D) (sR m D) D g (j + 1) Gc)
    (hs : SliceIs cfg.E (len m) (ptr m) m' Gc) (hb : RegsAre m' (pwBase m))
    (r10 : m'.reg (Fin.ofNat 32 10) = w (qn m D g (j + 1) 0))
    (r14 : m'.reg (Fin.ofNat 32 14) = w (lR m D g)) (r15 : m'.reg (Fin.ofNat 32 15) = w (lS m D g))
    (r20 : m'.reg (Fin.ofNat 32 20) = w D) (r24 : m'.reg (Fin.ofNat 32 24) = w (qv m D g j 4))
    (r25 : m'.reg (Fin.ofNat 32 25) = pm m) : (qwF addr% B10553 + 0x226c .head).A m m' := by
  refine qwF_iff.mpr ⟨g, D, j + 1, 0, 0, 0, hpre, hpc, hcom, hlv, ⟨hq, qwG_quad_next hlv hlt⟩, hsl,
    ⟨Gc, hinv, hs⟩, hb, ?_⟩
  simp only [Qw.regs, RegsAre]
  exact ⟨r10, r14, r15, r20, by rw [qwG_qv_next]; exact r24, r25, trivial⟩

/-- The level's end form (level `2g`). -/
theorem qwG_lv (hpre : Pre cfg m) (hpc : m'.pc.toNat = addr% B10553 + 0x21d0) (hcom : Common cfg m m')
    (hlv : LvOk m g D) (hq : QwOk m g D) (hge : len m ≤ qv m D g j 4)
    (hsl : SlotsAre m' (frame cfg m) (lvSlots m D))
    (hinv : QInv cfg (G0 cfg m) (sS m D) (sR m D) D g (j + 1) Gc)
    (hs : SliceIs cfg.E (len m) (ptr m) m' Gc) (hb : RegsAre m' (pwBase m))
    (r14 : m'.reg (Fin.ofNat 32 14) = w (lR m D (2 * g)))
    (r15 : m'.reg (Fin.ofNat 32 15) = w (lS m D (2 * g)))
    (r20 : m'.reg (Fin.ofNat 32 20) = w D) (r25 : m'.reg (Fin.ofNat 32 25) = pm m) :
    (lvF addr% B10553 + 0x21d0 true).A m m' := by
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hI : LvItems m m' (2 * (2 * g)) D := by
    rw [show 2 * (2 * g) = 4 * g by omega]
    exact ⟨Gc, qinv_end hlv.2.2.2.2.1 hinv (qwG_quad_last hlv hge), hs⟩
  refine lvF_iff.mpr ⟨2 * g, D, hpre, hpc, hcom, qwG_lvOk hlv hq, hsl, hI, ?_⟩
  simp only [lvRegs, RegsAre]
  exact ⟨r9, r14, r15, r18, r20, r25, r27, trivial⟩

end

/-! ## `r4`: the quad already sorted -/

theorem B10553.leaf_2580_0 : LeafGoal B10553.plan B10553.plan.cuts[227]! (B10553.plan.leaves addr% B10553 + 0x2580)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, ⟨hinv, hs⟩, -, hlb, hld, h10⟩, hb, hr⟩ :=
    qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have hlc := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb0 := bQ_eq (W := 3) (K := 3500) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s232 := slot_init hsl (off := 232) (v := w (len m)) (by simp [Qw.slots, qBase, lvSlots])
  have s264 := slot_init hsl (off := 264) (v := w (lR m D g)) (by simp [Qw.slots, qBase])
  have s272 := slot_init hsl (off := 272) (v := w D) (by simp [Qw.slots, qBase, lvSlots])
  have s280 := slot_init hsl (off := 280) (v := w (lS m D g)) (by simp [Qw.slots, qBase])
  have s376 := slot_init hsl (off := 376) (v := qfl m D g j) (by simp [Qw.slots, qGeo])
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_var, v 24 (by decide), r24, s232] at hc1
  have hlt : qv m D g j 4 < len m := by rw [w_ult (by omega) (by omega)] at hc1; simpa using hc1
  have hinv' := quad_keep hlv hq hj hinv hlb hlc hld
  have e10 : (Sym.bin .sub (.var 23) (.bin .and (.bin .add (.init 0 376 8) (.lit 18446744073709551615))
      (.init 0 272 8))).eval (envF cfg m mh) = w (qn m D g (j + 1) 0) := by
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 23 (by decide), r23, s376, s272]
    exact qwG_n_next hlv hl26
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkb := regs_run_keep hm' (by rfl) hb
  have g24 : m'.reg (Fin.ofNat 32 24) = w (qv m D g j 4) := (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwG_hd hpre he hst.1 hlv hq hlt (slots_sub hsl' (by mem_sub)) hinv' (hs.keep hst.2) hkb
      ((ZesuExec.Fn.Rotate.reg_at hm' 10).trans e10) ((ZesuExec.Fn.Rotate.reg_at hm' 14).trans s264)
      ((ZesuExec.Fn.Rotate.reg_at hm' 15).trans s280) ((ZesuExec.Fn.Rotate.reg_at hm' 20).trans s272) g24
      ((ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25)
  · have hb1 := bQh_eq (K := 2 ^ 20) hsl' (by simp [Qw.slots, qBase]) hlv hl26 g24 hel
    rw [hb0, hb1]; simp only [prZ]; omega

theorem B10553.leaf_2580_1 : LeafGoal B10553.plan B10553.plan.cuts[227]! (B10553.plan.leaves addr% B10553 + 0x2580)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, ⟨hinv, hs⟩, -, hlb, hld, h10⟩, hb, hr⟩ :=
    qwF_iff.mp hA
  have hl26 := len_lt hpre
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; omega
  have hn : lR m D g < D := numAt_lt hlv.1 _
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have hlc := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb0 := bQ_eq (W := 3) (K := 3500) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s232 := slot_init hsl (off := 232) (v := w (len m)) (by simp [Qw.slots, qBase, lvSlots])
  have s256 := slot_init hsl (off := 256) (v := w (2 * lS m D g)) (by simp [Qw.slots, qBase])
  have s264 := slot_init hsl (off := 264) (v := w (lR m D g)) (by simp [Qw.slots, qBase])
  have s272 := slot_init hsl (off := 272) (v := w D) (by simp [Qw.slots, qBase, lvSlots])
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_var, v 24 (by decide), r24, s232] at hc1
  have hge : len m ≤ qv m D g j 4 := by rw [w_ult (by omega) (by omega)] at hc1; simpa using hc1
  have hc2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s264, s272, shl1] at hc2
  have h2 : D ≤ 2 * lR m D g := by rw [w_ult (by omega) (by omega)] at hc2; simpa using hc2
  have hinv' := quad_keep hlv hq hj hinv hlb hlc hld
  have e14 : (Sym.bin .sub (.bin .sll (.init 0 264 8) (.lit 1)) (.init 0 272 8)).eval (envF cfg m mh) =
      w (lR m D (2 * g)) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s264, s272]; exact qwG_r14_hi hlv hl26 h2
  have e15 : (Sym.bin .add (.init 0 256 8) (.lit 1)).eval (envF cfg m mh) = w (lS m D (2 * g)) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s256]; exact qwG_r15_hi hlv h2
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkb := regs_run_keep hm' (by rfl) hb
  have g15 : m'.reg (Fin.ofNat 32 15) = w (lS m D (2 * g)) := (ZesuExec.Fn.Rotate.reg_at hm' 15).trans e15
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwG_lv hpre he hst.1 hlv hq hge (slots_sub hsl' (by mem_sub)) hinv' (hs.keep hst.2) hkb
      ((ZesuExec.Fn.Rotate.reg_at hm' 14).trans e14) g15 ((ZesuExec.Fn.Rotate.reg_at hm' 20).trans s272)
      ((ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25)
  · unfold bLe
    rw [show m'.reg 15 = m'.reg (Fin.ofNat 32 15) from rfl, g15, lv_reg15 (qwG_lvOk hlv hq) hl26, hb0]
    have := log2_lS hlv
    have := log2_lS_lt hlv hl26
    simp only [prZ]; omega

theorem B10553.leaf_2580_2 : LeafGoal B10553.plan B10553.plan.cuts[227]! (B10553.plan.leaves addr% B10553 + 0x2580)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, ⟨hinv, hs⟩, -, hlb, hld, h10⟩, hb, hr⟩ :=
    qwF_iff.mp hA
  have hl26 := len_lt hpre
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; omega
  have hn : lR m D g < D := numAt_lt hlv.1 _
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have hlc := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb0 := bQ_eq (W := 3) (K := 3500) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s232 := slot_init hsl (off := 232) (v := w (len m)) (by simp [Qw.slots, qBase, lvSlots])
  have s256 := slot_init hsl (off := 256) (v := w (2 * lS m D g)) (by simp [Qw.slots, qBase])
  have s264 := slot_init hsl (off := 264) (v := w (lR m D g)) (by simp [Qw.slots, qBase])
  have s272 := slot_init hsl (off := 272) (v := w D) (by simp [Qw.slots, qBase, lvSlots])
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_var, v 24 (by decide), r24, s232] at hc1
  have hge : len m ≤ qv m D g j 4 := by rw [w_ult (by omega) (by omega)] at hc1; simpa using hc1
  have hc2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s264, s272, shl1] at hc2
  have h2 : 2 * lR m D g < D := by rw [w_ult (by omega) (by omega)] at hc2; simpa using hc2
  have hinv' := quad_keep hlv hq hj hinv hlb hlc hld
  have e14 : (Sym.bin .sll (.init 0 264 8) (.lit 1)).eval (envF cfg m mh) = w (lR m D (2 * g)) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s264]; exact qwG_r14_lo hlv h2
  have e15 : (Sym.init 0 256 8).eval (envF cfg m mh) = w (lS m D (2 * g)) := s256.trans (qwG_r15_lo hlv h2)
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkb := regs_run_keep hm' (by rfl) hb
  have g15 : m'.reg (Fin.ofNat 32 15) = w (lS m D (2 * g)) := (ZesuExec.Fn.Rotate.reg_at hm' 15).trans e15
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwG_lv hpre he hst.1 hlv hq hge (slots_sub hsl' (by mem_sub)) hinv' (hs.keep hst.2) hkb
      ((ZesuExec.Fn.Rotate.reg_at hm' 14).trans e14) g15 ((ZesuExec.Fn.Rotate.reg_at hm' 20).trans s272)
      ((ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25)
  · unfold bLe
    rw [show m'.reg 15 = m'.reg (Fin.ofNat 32 15) from rfl, g15, lv_reg15 (qwG_lvOk hlv hq) hl26, hb0]
    have := log2_lS hlv
    have := log2_lS_lt hlv hl26
    simp only [prZ]; omega

/-! ## `qd`: the quad merged, `e` in register 24 -/

theorem B10553.leaf_2b9c_0 : LeafGoal B10553.plan B10553.plan.cuts[251]! (B10553.plan.leaves addr% B10553 + 0x2b9c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, hinv', hs⟩, hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r24, r25, -⟩ := hr'
  have hb0 := bQ_eq (W := 0) (K := 5000) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s232 := slot_init hsl (off := 232) (v := w (len m)) (by simp [Qw.slots, qBase, lvSlots])
  have s264 := slot_init hsl (off := 264) (v := w (lR m D g)) (by simp [Qw.slots, qBase])
  have s272 := slot_init hsl (off := 272) (v := w D) (by simp [Qw.slots, qBase, lvSlots])
  have s280 := slot_init hsl (off := 280) (v := w (lS m D g)) (by simp [Qw.slots, qBase])
  have s368 := slot_init hsl (off := 368) (v := w (qs7 m D g j)) (by simp [Qw.slots])
  have s376 := slot_init hsl (off := 376) (v := qfl m D g j) (by simp [Qw.slots, qGeo])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, v 24 (by decide), r24, s232] at hc0
  have hlt : qv m D g j 4 < len m := by rw [w_ult (by omega) (by omega)] at hc0; simpa using hc0
  have e10 : (Sym.bin .sub (.init 0 368 8) (.bin .and (.bin .add (.init 0 376 8) (.lit 18446744073709551615))
      (.init 0 272 8))).eval (envF cfg m mh) = w (qn m D g (j + 1) 0) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s368, s376, s272]
    exact qwG_n_next hlv hl26
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkb := regs_run_keep hm' (by rfl) hb
  have g24 : m'.reg (Fin.ofNat 32 24) = w (qv m D g j 4) := (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwG_hd hpre he hst.1 hlv hq hlt (slots_sub hsl' (by mem_sub)) hinv' (hs.keep hst.2) hkb
      ((ZesuExec.Fn.Rotate.reg_at hm' 10).trans e10) ((ZesuExec.Fn.Rotate.reg_at hm' 14).trans s264)
      ((ZesuExec.Fn.Rotate.reg_at hm' 15).trans s280) ((ZesuExec.Fn.Rotate.reg_at hm' 20).trans s272) g24
      ((ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25)
  · have hb1 := bQh_eq (K := 2 ^ 20) hsl' (by simp [Qw.slots, qBase]) hlv hl26 g24 hel
    rw [hb0, hb1]; simp only [prZ]; omega

theorem B10553.leaf_2b9c_1 : LeafGoal B10553.plan B10553.plan.cuts[251]! (B10553.plan.leaves addr% B10553 + 0x2b9c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, hinv', hs⟩, hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; omega
  have hn : lR m D g < D := numAt_lt hlv.1 _
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r24, r25, -⟩ := hr'
  have hb0 := bQ_eq (W := 0) (K := 5000) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s232 := slot_init hsl (off := 232) (v := w (len m)) (by simp [Qw.slots, qBase, lvSlots])
  have s256 := slot_init hsl (off := 256) (v := w (2 * lS m D g)) (by simp [Qw.slots, qBase])
  have s264 := slot_init hsl (off := 264) (v := w (lR m D g)) (by simp [Qw.slots, qBase])
  have s272 := slot_init hsl (off := 272) (v := w D) (by simp [Qw.slots, qBase, lvSlots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, v 24 (by decide), r24, s232] at hc0
  have hge : len m ≤ qv m D g j 4 := by rw [w_ult (by omega) (by omega)] at hc0; simpa using hc0
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s264, s272, shl1] at hc1
  have h2 : D ≤ 2 * lR m D g := by rw [w_ult (by omega) (by omega)] at hc1; simpa using hc1
  have e14 : (Sym.bin .sub (.bin .sll (.init 0 264 8) (.lit 1)) (.init 0 272 8)).eval (envF cfg m mh) =
      w (lR m D (2 * g)) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s264, s272]; exact qwG_r14_hi hlv hl26 h2
  have e15 : (Sym.bin .add (.init 0 256 8) (.lit 1)).eval (envF cfg m mh) = w (lS m D (2 * g)) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s256]; exact qwG_r15_hi hlv h2
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkb := regs_run_keep hm' (by rfl) hb
  have g15 : m'.reg (Fin.ofNat 32 15) = w (lS m D (2 * g)) := (ZesuExec.Fn.Rotate.reg_at hm' 15).trans e15
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwG_lv hpre he hst.1 hlv hq hge (slots_sub hsl' (by mem_sub)) hinv' (hs.keep hst.2) hkb
      ((ZesuExec.Fn.Rotate.reg_at hm' 14).trans e14) g15 ((ZesuExec.Fn.Rotate.reg_at hm' 20).trans s272)
      ((ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25)
  · unfold bLe
    rw [show m'.reg 15 = m'.reg (Fin.ofNat 32 15) from rfl, g15, lv_reg15 (qwG_lvOk hlv hq) hl26, hb0]
    have := log2_lS hlv
    have := log2_lS_lt hlv hl26
    simp only [prZ]; omega

theorem B10553.leaf_2b9c_2 : LeafGoal B10553.plan B10553.plan.cuts[251]! (B10553.plan.leaves addr% B10553 + 0x2b9c)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, hinv', hs⟩, hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; omega
  have hn : lR m D g < D := numAt_lt hlv.1 _
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r24, r25, -⟩ := hr'
  have hb0 := bQ_eq (W := 0) (K := 5000) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s232 := slot_init hsl (off := 232) (v := w (len m)) (by simp [Qw.slots, qBase, lvSlots])
  have s256 := slot_init hsl (off := 256) (v := w (2 * lS m D g)) (by simp [Qw.slots, qBase])
  have s264 := slot_init hsl (off := 264) (v := w (lR m D g)) (by simp [Qw.slots, qBase])
  have s272 := slot_init hsl (off := 272) (v := w D) (by simp [Qw.slots, qBase, lvSlots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, v 24 (by decide), r24, s232] at hc0
  have hge : len m ≤ qv m D g j 4 := by rw [w_ult (by omega) (by omega)] at hc0; simpa using hc0
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s264, s272, shl1] at hc1
  have h2 : 2 * lR m D g < D := by rw [w_ult (by omega) (by omega)] at hc1; simpa using hc1
  have e14 : (Sym.bin .sll (.init 0 264 8) (.lit 1)).eval (envF cfg m mh) = w (lR m D (2 * g)) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s264]; exact qwG_r14_lo hlv h2
  have e15 : (Sym.init 0 256 8).eval (envF cfg m mh) = w (lS m D (2 * g)) := s256.trans (qwG_r15_lo hlv h2)
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkb := regs_run_keep hm' (by rfl) hb
  have g15 : m'.reg (Fin.ofNat 32 15) = w (lS m D (2 * g)) := (ZesuExec.Fn.Rotate.reg_at hm' 15).trans e15
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwG_lv hpre he hst.1 hlv hq hge (slots_sub hsl' (by mem_sub)) hinv' (hs.keep hst.2) hkb
      ((ZesuExec.Fn.Rotate.reg_at hm' 14).trans e14) g15 ((ZesuExec.Fn.Rotate.reg_at hm' 20).trans s272)
      ((ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25)
  · unfold bLe
    rw [show m'.reg 15 = m'.reg (Fin.ofNat 32 15) from rfl, g15, lv_reg15 (qwG_lvOk hlv hq) hl26, hb0]
    have := log2_lS hlv
    have := log2_lS_lt hlv hl26
    simp only [prZ]; omega

/-! ## `qdm`: the quad merged, `e` in slot 408 -/

theorem B10553.leaf_2bc8_0 : LeafGoal B10553.plan B10553.plan.cuts[252]! (B10553.plan.leaves addr% B10553 + 0x2bc8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, hinv', hs⟩, hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have hb0 := bQ_eq (W := 0) (K := 5000) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have s232 := slot_init hsl (off := 232) (v := w (len m)) (by simp [Qw.slots, qBase, lvSlots])
  have s264 := slot_init hsl (off := 264) (v := w (lR m D g)) (by simp [Qw.slots, qBase])
  have s272 := slot_init hsl (off := 272) (v := w D) (by simp [Qw.slots, qBase, lvSlots])
  have s280 := slot_init hsl (off := 280) (v := w (lS m D g)) (by simp [Qw.slots, qBase])
  have s368 := slot_init hsl (off := 368) (v := w (qs7 m D g j)) (by simp [Qw.slots])
  have s376 := slot_init hsl (off := 376) (v := qfl m D g j) (by simp [Qw.slots, qGeo])
  have s408 := slot_init hsl (off := 408) (v := w (qv m D g j 4)) (by simp [Qw.slots, qGeo])
  have s416 := slot_init hsl (off := 416) (v := ptr m + w (2 ^ 64 - 104)) (by simp [Qw.slots, qBase, lvSlots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, s408, s232] at hc0
  have hlt : qv m D g j 4 < len m := by rw [w_ult (by omega) (by omega)] at hc0; simpa using hc0
  have e10 : (Sym.bin .sub (.init 0 368 8) (.bin .and (.bin .add (.init 0 376 8) (.lit 18446744073709551615))
      (.init 0 272 8))).eval (envF cfg m mh) = w (qn m D g (j + 1) 0) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s368, s376, s272]
    exact qwG_n_next hlv hl26
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkb := regs_run_keep hm' (by rfl) hb
  have g24 : m'.reg (Fin.ofNat 32 24) = w (qv m D g j 4) := (ZesuExec.Fn.Rotate.reg_at hm' 24).trans s408
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwG_hd hpre he hst.1 hlv hq hlt (slots_sub hsl' (by mem_sub)) hinv' (hs.keep hst.2) hkb
      ((ZesuExec.Fn.Rotate.reg_at hm' 10).trans e10) ((ZesuExec.Fn.Rotate.reg_at hm' 14).trans s264)
      ((ZesuExec.Fn.Rotate.reg_at hm' 15).trans s280) ((ZesuExec.Fn.Rotate.reg_at hm' 20).trans s272) g24
      ((ZesuExec.Fn.Rotate.reg_at hm' 25).trans s416)
  · have hb1 := bQh_eq (K := 2 ^ 20) hsl' (by simp [Qw.slots, qBase]) hlv hl26 g24 hel
    rw [hb0, hb1]; simp only [prZ]; omega

theorem B10553.leaf_2bc8_1 : LeafGoal B10553.plan B10553.plan.cuts[252]! (B10553.plan.leaves addr% B10553 + 0x2bc8)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, hinv', hs⟩, hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; omega
  have hn : lR m D g < D := numAt_lt hlv.1 _
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have hb0 := bQ_eq (W := 0) (K := 5000) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have s232 := slot_init hsl (off := 232) (v := w (len m)) (by simp [Qw.slots, qBase, lvSlots])
  have s256 := slot_init hsl (off := 256) (v := w (2 * lS m D g)) (by simp [Qw.slots, qBase])
  have s264 := slot_init hsl (off := 264) (v := w (lR m D g)) (by simp [Qw.slots, qBase])
  have s272 := slot_init hsl (off := 272) (v := w D) (by simp [Qw.slots, qBase, lvSlots])
  have s408 := slot_init hsl (off := 408) (v := w (qv m D g j 4)) (by simp [Qw.slots, qGeo])
  have s416 := slot_init hsl (off := 416) (v := ptr m + w (2 ^ 64 - 104)) (by simp [Qw.slots, qBase, lvSlots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, s408, s232] at hc0
  have hge : len m ≤ qv m D g j 4 := by rw [w_ult (by omega) (by omega)] at hc0; simpa using hc0
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s264, s272, shl1] at hc1
  have h2 : D ≤ 2 * lR m D g := by rw [w_ult (by omega) (by omega)] at hc1; simpa using hc1
  have e14 : (Sym.bin .sub (.bin .sll (.init 0 264 8) (.lit 1)) (.init 0 272 8)).eval (envF cfg m mh) =
      w (lR m D (2 * g)) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s264, s272]; exact qwG_r14_hi hlv hl26 h2
  have e15 : (Sym.bin .add (.init 0 256 8) (.lit 1)).eval (envF cfg m mh) = w (lS m D (2 * g)) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s256]; exact qwG_r15_hi hlv h2
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkb := regs_run_keep hm' (by rfl) hb
  have g15 : m'.reg (Fin.ofNat 32 15) = w (lS m D (2 * g)) := (ZesuExec.Fn.Rotate.reg_at hm' 15).trans e15
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwG_lv hpre he hst.1 hlv hq hge (slots_sub hsl' (by mem_sub)) hinv' (hs.keep hst.2) hkb
      ((ZesuExec.Fn.Rotate.reg_at hm' 14).trans e14) g15 ((ZesuExec.Fn.Rotate.reg_at hm' 20).trans s272)
      ((ZesuExec.Fn.Rotate.reg_at hm' 25).trans s416)
  · unfold bLe
    rw [show m'.reg 15 = m'.reg (Fin.ofNat 32 15) from rfl, g15, lv_reg15 (qwG_lvOk hlv hq) hl26, hb0]
    have := log2_lS hlv
    have := log2_lS_lt hlv hl26
    simp only [prZ]; omega

theorem B10553.leaf_2bc8_2 : LeafGoal B10553.plan B10553.plan.cuts[252]! (B10553.plan.leaves addr% B10553 + 0x2bc8)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, hinv', hs⟩, hb, hr⟩ := qwF_iff.mp hA
  have hl26 := len_lt hpre
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; omega
  have hn : lR m D g < D := numAt_lt hlv.1 _
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, -⟩ := quad_bounds hlv hq hj
  have hb0 := bQ_eq (W := 0) (K := 5000) (pr := prZ) (e := qv m D g j 4) hsl (by simp [Qw.slots, qBase])
    (by simp [Qw.slots, qGeo]) hlv hl26 hel
  have s232 := slot_init hsl (off := 232) (v := w (len m)) (by simp [Qw.slots, qBase, lvSlots])
  have s256 := slot_init hsl (off := 256) (v := w (2 * lS m D g)) (by simp [Qw.slots, qBase])
  have s264 := slot_init hsl (off := 264) (v := w (lR m D g)) (by simp [Qw.slots, qBase])
  have s272 := slot_init hsl (off := 272) (v := w D) (by simp [Qw.slots, qBase, lvSlots])
  have s408 := slot_init hsl (off := 408) (v := w (qv m D g j 4)) (by simp [Qw.slots, qGeo])
  have s416 := slot_init hsl (off := 416) (v := ptr m + w (2 ^ 64 - 104)) (by simp [Qw.slots, qBase, lvSlots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, s408, s232] at hc0
  have hge : len m ≤ qv m D g j 4 := by rw [w_ult (by omega) (by omega)] at hc0; simpa using hc0
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s264, s272, shl1] at hc1
  have h2 : 2 * lR m D g < D := by rw [w_ult (by omega) (by omega)] at hc1; simpa using hc1
  have e14 : (Sym.bin .sll (.init 0 264 8) (.lit 1)).eval (envF cfg m mh) = w (lR m D (2 * g)) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s264]; exact qwG_r14_lo hlv h2
  have e15 : (Sym.init 0 256 8).eval (envF cfg m mh) = w (lS m D (2 * g)) := s256.trans (qwG_r15_lo hlv h2)
  refine ⟨by simp, by dsimp only; rw [hb0]; simp only [prZ]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkb := regs_run_keep hm' (by rfl) hb
  have g15 : m'.reg (Fin.ofNat 32 15) = w (lS m D (2 * g)) := (ZesuExec.Fn.Rotate.reg_at hm' 15).trans e15
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwG_lv hpre he hst.1 hlv hq hge (slots_sub hsl' (by mem_sub)) hinv' (hs.keep hst.2) hkb
      ((ZesuExec.Fn.Rotate.reg_at hm' 14).trans e14) g15 ((ZesuExec.Fn.Rotate.reg_at hm' 20).trans s272)
      ((ZesuExec.Fn.Rotate.reg_at hm' 25).trans s416)
  · unfold bLe
    rw [show m'.reg 15 = m'.reg (Fin.ofNat 32 15) from rfl, g15, lv_reg15 (qwG_lvOk hlv hq) hl26, hb0]
    have := log2_lS hlv
    have := log2_lS_lt hlv hl26
    simp only [prZ]; omega

end ZesuExec.Fn.SortBlock.C10553
