import ZesuExec.Fn.SortBlock.C10553.LoopLeaves

/-!
# `sort.block.block__anon_10553`: the merge levels' head and end (programme plan S28)

* The networks' end → the first level head (`len ≥ 8`, leaf 1 of the range's end `0x80077158`):
  the networks' invariant after `D` ranges is the levels' invariant at group size 1
  (`minv_of_loop`).
* The level's end `0x800790a0` (`iterator.nextLevel()`): `decimal_step`, `numerator_step` of group
  size `2g` (`decAt_grp`), to the next level head while `decimal_step < len`, else (`2g = D`) to
  the epilogue with the items sorted (`minv_done`).
* The cut lemmas of the level head `0x800790d4` and the level's end. The level head's leaves (the
  cache branches and the in-place branch) are open (GO.md S28).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy SlotsAre)
open ZesuExec.Fn.Rotate (SliceIs RegsAre)

set_option maxRecDepth 4000

/-! ## Words of `nextLevel` -/

section
variable {S R D g : Nat}

theorem shl1 (x : Nat) : (w x <<< ((BitVec.ofNat 64 1).toNat % 64)) = w (2 * x) := by
  rw [show (BitVec.ofNat 64 1).toNat % 64 = 1 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, w, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.pow_one]
  omega

theorem or_one_even (x : Nat) : w (2 * x) ||| 1#64 = w (2 * x + 1) := by
  rw [← BitVec.add_eq_or_of_and_eq_zero]
  · simp [w, BitVec.ofNat_add]
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    simp only [w, BitVec.toNat_ofNat]
    rw [show 1 % 2 ^ 64 = 1 from rfl, Nat.and_one_is_mod]
    omega

/-- `decimal_step` of the next level: `(s << 1) | !(2r < D)`. -/
theorem lv_S2 (hR : R < D) (hD : D < 2 ^ 26) (hs : decAt S R D g < 2 ^ 26) :
    w (decAt S R D g) <<< ((BitVec.ofNat 64 1).toNat % 64) |||
      ((if (w (numAt R D g) <<< ((BitVec.ofNat 64 1).toNat % 64)).ult (w D) then 1 else 0) ^^^ 1) =
      w (decAt S R D (2 * g)) := by
  have hn := numAt_lt (R := R) (by omega : 0 < D) g
  rw [shl1, shl1, (decAt_grp (S := S) (g := g) hR).1]
  by_cases h : 2 * numAt R D g < D
  · have e : (w (2 * numAt R D g)).ult (w D) = true := by
      simp only [BitVec.ult, w, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
    rw [e, if_pos h, if_pos rfl, Nat.add_zero]
    simp
  · have e : (w (2 * numAt R D g)).ult (w D) = false := by
      simp only [BitVec.ult, w, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
    rw [e, if_neg h, if_neg (by decide), show ((0 : Word) ^^^ 1) = 1#64 by decide]
    exact or_one_even _

/-- `numerator_step` of the next level: `(r << 1) - ((2r < D) - 1 & D)`. -/
theorem lv_R2 (hR : R < D) (hD : D < 2 ^ 26) :
    w (numAt R D g) <<< ((BitVec.ofNat 64 1).toNat % 64) -
      (((if (w (numAt R D g) <<< ((BitVec.ofNat 64 1).toNat % 64)).ult (w D) then 1 else 0) +
        BitVec.ofNat 64 18446744073709551615) &&& w D) = w (numAt R D (2 * g)) := by
  have hn := numAt_lt (R := R) (by omega : 0 < D) g
  rw [shl1, (decAt_grp (S := 0) (g := g) hR).2]
  by_cases h : 2 * numAt R D g < D
  · have e : (w (2 * numAt R D g)).ult (w D) = true := by
      simp only [BitVec.ult, w, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
    rw [e, if_pos rfl, if_pos h]
    apply BitVec.eq_of_toNat_eq
    simp only [show ((1 : Word) + BitVec.ofNat 64 18446744073709551615) = 0#64 from by decide,
      BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_and, w]
    omega
  · have e : (w (2 * numAt R D g)).ult (w D) = false := by
      simp only [BitVec.ult, w, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
    rw [e, if_neg (by decide), if_neg h,
      show ((0 : Word) + BitVec.ofNat 64 18446744073709551615) = BitVec.allOnes 64 from by decide,
      BitVec.allOnes_and]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, w, BitVec.toNat_ofNat]
    omega

end

/-! ## Facts of a level -/

section
variable {m mh m' : Machine} {g D : Nat}

theorem lv_sR (h : LvOk m g D) : sR m D < D := Nat.mod_lt _ h.1

theorem lv_len (h : LvOk m g D) : len m = D * sS m D + sR m D := (Nat.div_add_mod (len m) D).symm

/-- `decimal_step` of a level below `D` ranges is below `len`, at least `4`. -/
theorem lS_bounds (h : LvOk m g D) : 4 ≤ lS m D g ∧ lS m D g < len m := by
  obtain ⟨hD0, hD4, hD8, -, hg0, hgD, -⟩ := h
  have hR : sR m D < D := Nat.mod_lt _ hD0
  have hS : 4 ≤ sS m D := (Nat.le_div_iff_mul_le hD0).2 (by omega)
  have h1 : decAt (sS m D) (sR m D) D 1 ≤ decAt (sS m D) (sR m D) D g := decAt_mono hR hg0
  have h2 : decAt (sS m D) (sR m D) D (g + 1) ≤ decAt (sS m D) (sR m D) D D := decAt_mono hR hgD
  rw [decAt_succ hR, decAt_D hR] at h2
  have e1 : decAt (sS m D) (sR m D) D 1 = sS m D := by simp [decAt, Nat.div_eq_of_lt hR]
  have hl : len m = D * sS m D + sR m D := (Nat.div_add_mod _ _).symm
  show 4 ≤ decAt (sS m D) (sR m D) D g ∧ decAt (sS m D) (sR m D) D g < len m
  omega

/-- The level after `g`: `2g` (a power of two, `2g ≤ D`). -/
theorem lv_two_le (h : LvOk m g D) : 2 * g ≤ D ∧ 2 * g = 2 ^ Nat.log2 (2 * g) := by
  obtain ⟨hD0, -, -, hDp, hg0, hgD, hgp⟩ := h
  refine ⟨?_, by rw [Nat.log2_two_mul (by omega), Nat.pow_succ, ← hgp]; omega⟩
  have := pair_le (j := 0) hDp hgp hgD (by omega)
  omega

/-- `log2 decimal_step` grows by one per level. -/
theorem log2_lS (h : LvOk m g D) :
    Nat.log2 (lS m D g) + 1 ≤ Nat.log2 (lS m D (2 * g)) := by
  have hR := lv_sR h
  have hb1 : 4 ≤ decAt (sS m D) (sR m D) D g := (lS_bounds h).1
  have e := (decAt_grp (S := sS m D) (g := g) hR).1
  show Nat.log2 (decAt (sS m D) (sR m D) D g) + 1 ≤ Nat.log2 (decAt (sS m D) (sR m D) D (2 * g))
  rw [← Nat.log2_two_mul (by omega)]
  apply (Nat.le_log2 (by omega)).2
  exact Nat.le_trans (Nat.log2_self_le (by omega)) (by omega)

theorem log2_lS_lt (h : LvOk m g D) (hl : len m < 2 ^ 26) : Nat.log2 (lS m D g) < 26 :=
  (Nat.log2_lt (by have := lS_bounds h; omega)).2 (by have := lS_bounds h; omega)

theorem lv_reg15 (h : LvOk m g D) (hl : len m < 2 ^ 26) : (w (lS m D g)).toNat = lS m D g := by
  have := lS_bounds h; simp only [w, BitVec.toNat_ofNat]; omega

end


/-! ## Runs that write no memory -/

section
variable {m mh m' : Machine}

theorem stepF_nil {lS : SState} (h : Pre cfg m) (hc : Common cfg m mh)
    (hm : Match (envF cfg m mh) lS m') (hso : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m')
    (hw : lS.mem = []) (hr : 0 < lS.regions.length) : ∀ a, m'.mem a = mh.mem a := by
  intro a
  by_cases hw' : InWritable (envF cfg m mh) (SF cfg) a
  · obtain ⟨j, hj, rfl⟩ := inW_F hw'
    rw [show frame cfg m = (envF cfg m mh).base 0 by simp [envF, entryEnv, Env.base],
      hm.mem 0 j hr (by simpa [envF, entryEnv, Env.size] using hj), hw]
    simp only [memByte, List.find?_nil, Env.byte0, envF, entryEnv, Env.base, List.getD_cons_zero]
    have := hc.2.2.2.2.1 (cfg.stack - cfg.fs + j) (by have := cfg.fs_le; omega)
    rw [← frame_eq_low h hj] at this
    obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp this
    simp [hb']
  · exact hso a hw'

theorem lvItems_same {g D : Nat} (hall : ∀ a, m'.mem a = mh.mem a) (h : LvItems m mh g D) :
    LvItems m m' g D := by
  obtain ⟨Gc, hi, hs⟩ := h; exact ⟨Gc, hi, hs.keep fun e _ o _ => hall _⟩

/-- `Sorts` from the levels' invariant at `g = D`. -/
theorem sorts_of_minv {D : Nat} (hR : sR m D < D)
    (h : LvItems m mh D D) : Sorts m mh := by
  obtain ⟨Gc, hi, hs⟩ := h
  have := minv_done hR hi
  have hr : ∀ G : Nat → Nat → Byte, rowsAt cfg.E G 0 (len m) = rows cfg.E G (len m) := fun G => by
    simp [rowsAt, rows]
  have e : D * sS m D + sR m D = len m := Nat.div_add_mod _ _
  rw [e, hr, hr] at this
  exact ⟨Gc, hs, this⟩

end

/-! ## The level's end -/

theorem B10553.leaf_800790a0_0 : LeafGoal B10553.plan B10553.plan.cuts[203]! (B10553.plan.leaves 0x800790a0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, hpre, hpc, hcom, hlv, hsl, hit, hr⟩ := lvF_iff.mp hA
  simp only [if_true] at hit
  have hR := lv_sR hlv
  have hl26 := len_lt hpre
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; omega
  have hb := lS_bounds hlv
  have hR0 := hr
  simp only [lvRegs, RegsAre] at hR0
  obtain ⟨g9, g14, g15, g18, g20, g25, g27, -⟩ := hR0
  have s232 : (Sym.init 0 232 8).eval (envF cfg m mh) = w (len m) :=
    init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [lvSlots]))
  have hS2 : (Sym.bin .or (.bin .sll (.var 15) (.lit 1)) (.bin .xor (.bin .sltu (.bin .sll (.var 14)
      (.lit 1)) (.var 20)) (.lit 1))).eval (envF cfg m mh) = w (lS m D (2 * g)) := by
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh _ (by decide : 15 < 32),
      envF_vars cfg m mh _ (by decide : 14 < 32), envF_vars cfg m mh _ (by decide : 20 < 32), g14, g15, g20]
    exact lv_S2 hR hD26 (Nat.lt_trans hb.2 hl26)
  have hR2 : (Sym.bin .sub (.bin .sll (.var 14) (.lit 1)) (.bin .and (.bin .add (.bin .sltu
      (.bin .sll (.var 14) (.lit 1)) (.var 20)) (.lit 18446744073709551615)) (.var 20))).eval
      (envF cfg m mh) = w (lR m D (2 * g)) := by
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval,
      envF_vars cfg m mh _ (by decide : 14 < 32), envF_vars cfg m mh _ (by decide : 20 < 32), g14, g20]
    exact lv_R2 hR hD26
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval] at hc0
  rw [hS2, s232] at hc0
  have h1 : lS m D (2 * g) ≤ len m := by
    have := decAt_mono (S := sS m D) hR (lv_two_le hlv).1
    rw [decAt_D hR, ← lv_len hlv] at this; exact this
  have hlt : lS m D (2 * g) < len m := by
    simp only [BitVec.ult, w, BitVec.toNat_ofNat, decide_eq_true_eq] at hc0; omega
  have h2g : 2 * g < D := by
    rcases Nat.lt_or_ge (2 * g) D with h' | h'
    · exact h'
    · have e : 2 * g = D := by have := (lv_two_le hlv).1; omega
      have := lv_len hlv
      simp only [lS, e, decAt_D hR] at hlt; omega
  have hlv' : LvOk m (2 * g) D :=
    ⟨hlv.1, hlv.2.1, hlv.2.2.1, hlv.2.2.2.1, by have := hlv.2.2.2.2.1; omega, h2g, (lv_two_le hlv).2⟩
  refine ⟨by simp, by dsimp only; unfold bLe; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := stepF_nil hpre hcom hm' hso rfl (by decide)
  have hs2 := sp_s0_kept hcom hm' (by simp [envF, entryEnv, Env.base]) rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have r14 : m'.reg (Fin.ofNat 32 14) = w (lR m D (2 * g)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 14]; exact hR2
  have r15 : m'.reg (Fin.ofNat 32 15) = w (lS m D (2 * g)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 15]; exact hS2
  exit_intro
  all_goals dsimp only
  · exact he
  · refine lvF_iff.mpr ⟨2 * g, D, hpre, he, hcom', hlv', SlotsAre.same hall hsl,
      by simpa using lvItems_same hall hit, ?_⟩
    simp only [lvRegs, RegsAre]
    exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans g9, r14, r15, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans g18,
      (ZesuExec.Fn.Rotate.reg_at hm' 20).trans g20, (ZesuExec.Fn.Rotate.reg_at hm' 25).trans g25,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans g27, trivial⟩
  · unfold bLv bLe
    rw [show m'.reg 15 = m'.reg (Fin.ofNat 32 15) from rfl, r15, lv_reg15 hlv' hl26,
      show mh.reg 15 = mh.reg (Fin.ofNat 32 15) from rfl, g15, lv_reg15 hlv hl26]
    have := log2_lS hlv
    have := log2_lS_lt hlv hl26
    omega

theorem B10553.leaf_800790a0_1 : LeafGoal B10553.plan B10553.plan.cuts[203]! (B10553.plan.leaves 0x800790a0)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, hpre, hpc, hcom, hlv, hsl, hit, hr⟩ := lvF_iff.mp hA
  simp only [if_true] at hit
  have hR := lv_sR hlv
  have hl26 := len_lt hpre
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; omega
  have hb := lS_bounds hlv
  have hR0 := hr
  simp only [lvRegs, RegsAre] at hR0
  obtain ⟨g9, g14, g15, g18, g20, g25, g27, -⟩ := hR0
  have s232 : (Sym.init 0 232 8).eval (envF cfg m mh) = w (len m) :=
    init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [lvSlots]))
  have hS2 : (Sym.bin .or (.bin .sll (.var 15) (.lit 1)) (.bin .xor (.bin .sltu (.bin .sll (.var 14)
      (.lit 1)) (.var 20)) (.lit 1))).eval (envF cfg m mh) = w (lS m D (2 * g)) := by
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh _ (by decide : 15 < 32),
      envF_vars cfg m mh _ (by decide : 14 < 32), envF_vars cfg m mh _ (by decide : 20 < 32), g14, g15, g20]
    exact lv_S2 hR hD26 (Nat.lt_trans hb.2 hl26)
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval] at hc0
  rw [hS2, s232] at hc0
  have h2g : 2 * g = D := by
    rcases Nat.lt_or_ge (2 * g) D with h' | h'
    · exfalso
      have hlv' : LvOk m (2 * g) D :=
        ⟨hlv.1, hlv.2.1, hlv.2.2.1, hlv.2.2.2.1, by have := hlv.2.2.2.2.1; omega, h', (lv_two_le hlv).2⟩
      have := (lS_bounds hlv').2
      simp [BitVec.ult, w] at hc0; omega
    · have := (lv_two_le hlv).1; omega
  rw [h2g] at hit
  refine ⟨by simp, by dsimp only; unfold bLe; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := stepF_nil hpre hcom hm' hso rfl (by decide)
  have hs2 := sp_s0_kept hcom hm' (by simp [envF, entryEnv, Env.base]) rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  exit_intro
  all_goals dsimp only
  · exact he
  · exact epiF_iff.mpr ⟨hpre, he, hcom', sorts_of_minv hR (lvItems_same hall hit)⟩
  · unfold bLe; omega

/-! ## The networks' end → the first level -/

theorem B10553.leaf_80077158_1 : LeafGoal B10553.plan B10553.plan.cuts[17]! (B10553.plan.leaves 0x80077158)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨k, D, kb, hpre, hpc, hcom, hlo, hn, hsl, hP, hr1, hr2⟩ := netF_iff.mp hA
  have hR0 := hr2
  simp only [RegsAre, List.map, NT.eval] at hR0
  obtain ⟨h9, h12, h14, h15, h19, h24, h27, -⟩ := hR0
  have s416 := slot_eval (off := 416) (t := .carry) hsl (by decide)
  simp only [NT.eval] at s416
  have hr := sR_lt hlo
  have hS := S_bounds hlo
  have hl26 := len_lt hpre
  have hsucc := decAt_succ (S := sS m D) hr k
  have hdec : mh.reg (Fin.ofNat 32 24) + mh.reg (Fin.ofNat 32 15) +
      (Sym.init 0 416 8).eval (envF cfg m mh) = w (dec m D (k + 1)) := by
    rw [h24, h15, s416]
    simp only [dec, hsucc]
    by_cases h : numAt (sR m D) D k + sR m D < D <;>
      simp [nc, num, h, w, BitVec.ofNat_add, Nat.add_assoc, BitVec.add_assoc]
  have hc0 := hc _ List.mem_cons_self
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval,
    envF_vars cfg m mh _ (by decide : 24 < 32), envF_vars cfg m mh _ (by decide : 15 < 32),
    envF_vars cfg m mh _ (by decide : 12 < 32)] at hc0 hc1
  rw [hdec, h12] at hc0
  rw [h12] at hc1
  have hdl := dec_le_len hlo
  have hge : len m ≤ dec m D (k + 1) := by
    simp [BitVec.ult, w] at hc0; omega
  have h8 : 8 ≤ len m := by
    simp [BitVec.ult, w] at hc1; omega
  have hk : k + 1 = D := by
    rcases Nat.lt_or_ge (k + 1) D with h' | h'
    · have := decAt_lt_len (S := sS m D) hr (by omega) h'
      rw [← len_eq hlo] at this; simp only [dec] at hge; omega
    · have := hlo.2.2.2.1; omega
  have hlv : LvOk m 1 D := ⟨hlo.1, hlo.2.1, hlo.2.2.1, hlo.2.2.2.2, by decide,
    by have := hlo.2.2.1; omega, by decide⟩
  have hb0 := bN_dc (rd := 24) (L := bLB) hr2 (by decide) hpre hlo
  refine ⟨by simp, by dsimp only; rw [hb0]; unfold netB bLB; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hR := regs_of_chk (fr := 0) (sub := id) (red := redOf 0 0) (j' := 0)
    (tgt := [(9, .ptrc 0), (14, .dR), (15, .dS), (18, .c (2 ^ 64 - 104)), (20, .dD), (25, .ptrc (2 ^ 64 - 104)), (27, .c 104)])
    hm' (envF_vars cfg m mh) hr2 hsl (fun _ => rfl) sub_id redOf_ok hlo (len_lt hpre) (by decide)
  have hS := slots_of_chk (fr := 0) (sub := id) (red := redOf 0 0) (j' := 0)
    (tgt := [(0, .c (2 ^ 62)), (232, .ln), (272, .dD), (360, .ptrc (2 ^ 64 - 208)), (384, .ptrc 104), (416, .ptrc (2 ^ 64 - 104))])
    hm' (envF_vars cfg m mh) hr2 hsl (fun _ => rfl) (by decide) (by simp [envF, entryEnv, Env.size, cfg_fs])
    (by simp [envF, entryEnv, Env.base]) sub_id redOf_ok hlo (len_lt hpre) (by decide)
  have hlS : lS m D 1 = sS m D := by simp [lS, decAt, Nat.div_eq_of_lt hr]
  have hlR : lR m D 1 = sR m D := by simp [lR, numAt, Nat.mod_eq_of_lt hr]
  have hit : LvItems m m' 1 D := by
    obtain ⟨Gc, hi, hs⟩ := invItems_keep_mem hst.2 hP
    simp only [if_true, hk] at hi
    exact ⟨Gc, minv_of_loop hr hi, hs⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · refine lvF_iff.mpr ⟨1, D, hpre, he, hst.1, hlv, ?_, by simpa using hit, ?_⟩
    · simpa [SlotsOk, lvSlots, NT.eval] using hS
    · simp only [lvRegs, hlS, hlR]; simpa [NT.eval] using hR
  · rw [hb0]; unfold bLv netB bLB
    omega


/-! ## Cut lemmas -/

theorem B10553.cut_800790d4 : CutOK B10553.plan B10553.plan.cuts[202]! := by
  cut_intro
  intro m mh hA
  obtain ⟨g, D, hpre, hpc, hcom, -⟩ := lvF_iff.mp hA
  exact ⟨(cutF_facts hpre hcom).1, (cutF_facts hpre hcom).2, hcom.1, hpc⟩

theorem B10553.cut_800790a0 : CutOK B10553.plan B10553.plan.cuts[203]! := by
  cut_intro
  intro m mh hA
  obtain ⟨g, D, hpre, hpc, hcom, -⟩ := lvF_iff.mp hA
  exact ⟨(cutF_facts hpre hcom).1, (cutF_facts hpre hcom).2, hcom.1, hpc⟩

end ZesuExec.Fn.SortBlock.C10553
