import ZesuExec.Fn.SortBlock.C9057.IpS3Forms
import ZesuExec.Fn.SortBlock.C9057.LvElemCuts

/-!
# `sort.block.block__anon_9057`: cut facts of segment 3's element-state cuts (S33)

`ir` (`SEl 22 21 9`: `items[la + ll + bi + t]`, `cache[ai]`, `items[la + ai + bi + t]`), `bs2`
(`SSw 12 11 11 11`: `items[la + ai + bi + i]`, `buffer2[ai + i]`), `b2`/`bb` (`SBw`: one element
at a register less 11, one at a base register plus `24·index`) and `ir2` (`SIr`: `items[B]`,
`items[insert]`, the frame, `buffer2[ai]` through slot 368). The indices are apart by the drop's
numbers (`drop_nums`: `PairOk`, `RollOk`, the split).
-/

namespace ZesuExec.Fn.SortBlock.C9057.S3
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe)

theorem rows_len {E : Nat} (G : Nat → Nat → Byte) (a n : Nat) : (rowsAt E G a n).length = n := by
  simp [rowsAt]

section
variable {m mh : Machine} {x : Vars}

/-- `lastA` is at most a block. -/
theorem ll_le (hK : 0 < xK m x) : xll m x ≤ xK m x := by
  simp only [xll, RPar.ll]
  split
  · exact Nat.le_of_lt (Nat.mod_lt _ hK)
  · exact Nat.le_refl _

/-- The drop's numbers. -/
theorem drop_nums {F : (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) →
    (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop}
    (hlv : LvOk m (x 0) (x 1)) (hip : IpOk9 m (x 0) (x 1) (x 3) (x 2)) (hX : XDrop m mh x F) :
    xe m x ≤ len m ∧ 0 < xK m x ∧ (xP m x).b2e ≤ (xP m x).a ∧ (xP m x).a ≤ xla m x ∧
      (xP m x).b2s ≤ (xP m x).b2e ∧
      (512 < xK m x → xK m x ≤ (xP m x).b2e - (xP m x).b2s) ∧
      xla m x + xll m x ≤ x 10 ∧ x 10 ≤ xbs m x ∧ xbs m x + xK m x ≤ xe m x ∧ xll m x ≤ xK m x ∧
      (512 < xll m x → xll m x ≤ (xP m x).b2e - (xP m x).b2s) := by
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, ⟨-, -, hok⟩, -, -, ⟨hri, -, hix, -⟩, hsp, -, -⟩ := hX
  obtain ⟨-, -, -, -, -, hK, haA, hAe, -, hb12, hb2a, hb2, -, -, h512⟩ := hok
  obtain ⟨⟨-, -, hlbl, hlblK, hmA, hbAe, hbs⟩, -, -, -, -, -, -, -, -, -⟩ := hri
  obtain ⟨hs1, hs2, -, -⟩ := hsp
  obtain ⟨-, -, hel, -⟩ := C10553.pair_bounds hlv hip.2.2
  have hll := ll_le (m := m) (x := x) hK
  have hKn : xK m x ≤ ((xP m x).n - x 9) * xK m x := Nat.le_mul_of_pos_left _ (by omega)
  simp only [xla, xll, xbs, xK, xe, xP, RPar.bs, RPar.la] at *
  refine ⟨hel, hK, hb2a, by omega, hb12, fun h => (hb2 (h512 h)).2, by omega, hs2, by omega, hll,
    fun h => ?_⟩
  have := (hb2 (h512 (by omega))).2
  omega

/-- `ir`: `items[la + ll + bi + t]`, `cache[ai]`, `items[la + ai + bi + t]`. -/
theorem s3ir_cut (hA : (s3F .ir).A m mh) :
    Env.WF (envEl 22 21 9 m mh) (SEl 22 21 9) ∧ Match (envEl 22 21 9 m mh) (SEl 22 21 9) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = S3.pc .ir := by
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, -, hP, hr⟩ := s3F_A hA
  have hn := drop_nums hlv hip hP
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, -, hs, -, -, -, -, ⟨h512, -, -⟩, hal, hbt, -⟩ := hP
  rw [rows_len] at hbt
  obtain ⟨he, hK, -, -, -, -, hl1, hl2, hl3, -, -⟩ := hn
  simp only [S3.regs, RegsAre] at hr
  obtain ⟨r9, -, -, -, r21, r22, -⟩ := hr
  obtain ⟨L1, L2, L3, L4, L5⟩ := el_layout hpre
  have e21 := el_cp hpre (m := m) (k := x 12) (by omega)
  have e22 := el_ip hpre (m := m) (e := xla m x + xll m x + x 13 + x 14) (by omega)
  have e9 := el_ip hpre (m := m) (e := xla m x + x 12 + x 13 + x 14) (by omega)
  have ⟨wf, mt⟩ := cutEl_facts (r0 := 22) (r1 := 21) (rd := 9) hpre hcom (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl | rfl) <;>
      simp only [r9, r21, r22, e9, e21, e22] <;> omega)
    (by simp only [r9, r21, r22, List.pairwise_cons, List.mem_cons, forall_eq_or_imp, forall_eq,
        List.not_mem_nil, List.Pairwise.nil, and_true, Disjoint, false_implies, implies_true, e9, e21, e22]
        omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl | rfl)
        · rw [r22]; exact el_item_ok hpre hs (by omega)
        · rw [r21]; exact el_cache_ok hpre hcom (by omega)
        · rw [r9]; exact el_item_ok hpre hs (by omega))
  exact ⟨wf, mt, hcom.1, hpc⟩

/-- `bs2`: `items[la + ai + bi + i]` (`a2 − 11`), `buffer2[ai + i]` (`a1 − 11`). -/
theorem s3bs2_cut (hA : (s3F .bs2).A m mh) :
    Env.WF (envSw 12 11 11 11 m mh) (SSw 12 11 11 11) ∧ Match (envSw 12 11 11 11 m mh) (SSw 12 11 11 11) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = S3.pc .bs2 := by
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, -, hP, hr⟩ := s3F_A hA
  have hn := drop_nums hlv hip hP
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, -, hs, -, -, -, -, h512, Gm, ⟨-, hai, -⟩, -, hbi, hi, -⟩ := hP
  rw [rows_len] at hbi
  obtain ⟨he, hK, hb2a, hal, -, -, hl1, hl2, hl3, -, hb2⟩ := hn
  have hb2' := hb2 h512
  simp only [S3.regs, RegsAre] at hr
  obtain ⟨-, -, r11, r12, -⟩ := hr
  have ⟨wf, mt⟩ := sw_facts (rX := 12) (rY := 11) hpre hcom hs (x := xb2s m x + x 12 + x 14)
    (y := xla m x + x 12 + x 13 + x 14) (by simp only [xb2s] at *; omega) (by omega) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r12 r11
  exact ⟨wf, mt, hcom.1, hpc⟩

/-- `rB − 24·rI` evaluates back to `rB`'s base. -/
theorem bw_base (rB rI : Nat) (L : List (Word × Nat)) (b : Word)
    (hb : (L.getD 1 (0, 0)).1 = b + w (24 * (mh.reg (Fin.ofNat 32 rI)).toNat)) :
    (Sym.bin .sub (.ptr 1 0) (ix24 rI)).eval (entryEnv mh L) = b := by
  simp only [ix24, Sym.eval_bin, Sym.eval_ptr, Sym.eval_var, Sym.eval_lit, BinOp.eval, entryEnv, Env.base, hb]
  rw [ix24_eval]
  rw [show BitVec.ofInt 64 0 = (0 : Word) from rfl]
  rw [show ∀ x y : Word, x + y + 0 - y = x from fun x y => by
    show x + y + 0#64 - y = x; rw [BitVec.add_zero, BitVec.add_sub_cancel]]

/-- The `SBw` cut facts. -/
theorem cutBw_facts {rX oX rB rI : Nat} (h : Pre cfg m) (hc : Common cfg m mh)
    (hX : rX < 32) (hB : rB < 32) (hXB : rX ≠ rB) (hX2 : rX ≠ 2) (hX8 : rX ≠ 8) (hB2 : rB ≠ 2) (hB8 : rB ≠ 8)
    (hram : ∀ p ∈ [mh.reg (Fin.ofNat 32 rX) - w oX,
      mh.reg (Fin.ofNat 32 rB) + w (24 * (mh.reg (Fin.ofNat 32 rI)).toNat)],
      Layout.ramLo ≤ p.toNat ∧ p.toNat + 24 ≤ Layout.ramHi)
    (hdisj : [(mh.reg (Fin.ofNat 32 rX) - w oX, 24),
      (mh.reg (Fin.ofNat 32 rB) + w (24 * (mh.reg (Fin.ofNat 32 rI)).toNat), 24),
      (frame cfg m, cfg.fs)].Pairwise Disjoint)
    (hpr : ∀ p ∈ [mh.reg (Fin.ofNat 32 rX) - w oX,
      mh.reg (Fin.ofNat 32 rB) + w (24 * (mh.reg (Fin.ofNat 32 rI)).toNat)], ∀ j < 24,
      (mh.mem (p + w j)).isSome) :
    Env.WF (envBw rX oX rB rI m mh) (SBw rX oX rB rI) ∧
      Match (envBw rX oX rB rI m mh) (SBw rX oX rB rI) mh := by
  have hfs := cfg.fs_le
  obtain ⟨-, h2, h8, -, hpres, -⟩ := hc
  refine ⟨entry_wf (m := mh) [((mh.reg (Fin.ofNat 32 rX) - w oX, 24), elemW),
    ((mh.reg (Fin.ofNat 32 rB) + w (24 * (mh.reg (Fin.ofNat 32 rI)).toNat), 24), elemW),
    ((frame cfg m, cfg.fs), frameR cfg)] ?_ hdisj, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    have hr0 := hram (mh.reg (Fin.ofNat 32 rX) - w oX) (by simp)
    have hr1 := hram (mh.reg (Fin.ofNat 32 rB) + w (24 * (mh.reg (Fin.ofNat 32 rI)).toNat)) (by simp)
    rintro p (rfl | rfl | rfl)
    · refine ⟨by simp [elemW], by simp [elemW, Nat.mod_one], ?_⟩
      simp only [elemW, if_true, Machine.writable, Machine.inRange, Bool.and_eq_true, decide_eq_true_eq]
      exact hr0
    · refine ⟨by simp [elemW], by simp [elemW, Nat.mod_one], ?_⟩
      simp only [elemW, if_true, Machine.writable, Machine.inRange, Bool.and_eq_true, decide_eq_true_eq]
      exact hr1
    · exact frame_regionOk h
  · refine entry_match (fun i _ s hs' => ?_) (fun r' j hr' hj => ?_) (by simp)
    · by_cases e0 : i.val = rX
      · simp only [SBw, e0, if_true, Option.some.injEq] at hs'; subst hs'
        have : i = Fin.ofNat 32 rX := by apply Fin.ext; simp [Fin.ofNat]; omega
        subst this; exact el_ptrO rfl
      by_cases e1 : i.val = rB
      · simp only [SBw, e0, e1, if_true, if_false, Option.some.injEq, Ne.symm hXB] at hs'; subst hs'
        have : i = Fin.ofNat 32 rB := by apply Fin.ext; simp [Fin.ofNat]; omega
        subst this; exact bw_base rB rI _ _ rfl
      by_cases e2 : i.val = 2
      · simp only [SBw, e0, e1, e2, if_true, if_false, Option.some.injEq, Ne.symm hX2, Ne.symm hB2] at hs'
        subst hs'
        have : i = 2 := Fin.ext e2
        subst this; exact (el_ptr0 rfl).trans h2.symm
      by_cases e8 : i.val = 8
      · simp only [SBw, e0, e1, e2, e8, if_true, if_false, Option.some.injEq, Ne.symm hX8,
          Ne.symm hB8, show (8 : Nat) ≠ 2 by decide] at hs'
        subst hs'
        have : i = 8 := Fin.ext e8
        subst this
        refine el_ptrO (o := cfg.fs) ?_
        rw [show mh.reg 8 = m.reg 2 from h8]; rfl
      · simp [SBw, e0, e1, e2, e8] at hs'
    · simp [SBw] at hr'
      rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl
      · have : j < 24 := by simpa [entryEnv, Env.size] using hj
        simpa [entryEnv, Env.base] using hpr _ (by simp) j this
      · have : j < 24 := by simpa [entryEnv, Env.size] using hj
        simpa [entryEnv, Env.base] using
          hpr (mh.reg (Fin.ofNat 32 rB) + w (24 * (mh.reg (Fin.ofNat 32 rI)).toNat)) (by simp) j this
      · have hj2 : j < cfg.fs := by simpa [entryEnv, Env.size] using hj
        have hp := hpres (cfg.stack - cfg.fs + j) (by omega)
        rw [← frame_eq_low h hj2] at hp
        simpa [entryEnv, Env.base] using hp

/-- `ip m a` plus `24·i` from a register holding `i`. -/
theorem ip_step {a i : Nat} {r : Word} (hr : r = w i) (hi : i < 2 ^ 32) :
    ip m a + w (24 * r.toNat) = ip m (a + i) := by
  rw [hr, show (w i).toNat = i from by simp only [w, BitVec.toNat_ofNat]; omega, ip, ip, add_w_add]
  congr 2; omega

/-- `b2`: `buffer2[i]` (`a1 − 11`) and `items[bs + i]` (`ra + 24·a0`). -/
theorem s3b2_cut (hA : (s3F .b2).A m mh) :
    Env.WF (envBw 11 11 1 10 m mh) (SBw 11 11 1 10) ∧ Match (envBw 11 11 1 10 m mh) (SBw 11 11 1 10) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = S3.pc .b2 := by
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, -, hP, hr⟩ := s3F_A hA
  have hn := drop_nums hlv hip hP
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, -, hs, -, -, -, -, G4, -, -, h512, hi⟩ := hP
  obtain ⟨he, hK, hb2a, hal, hb12, hb2, hl1, hl2, hl3, -, -⟩ := hn
  have hb2' := hb2 h512
  have hl28 : len m < 2 ^ 28 := by have := hpre.2.2.2.1; simp only [cfgE] at this; omega
  simp only [S3.regs, RegsAre] at hr
  obtain ⟨r1, r10, r11, -⟩ := hr
  have hla : xla m x ≤ xbs m x := by simp only [xla, xbs, RPar.bs]; omega
  have c0 : mh.reg (Fin.ofNat 32 11) - w 11 = ip m (xb2s m x + x 12) := by
    rw [r11]; exact BitVec.add_sub_cancel _ _
  have c1 : mh.reg (Fin.ofNat 32 1) + w (24 * (mh.reg (Fin.ofNat 32 10)).toNat) = ip m (xbs m x + x 12) := by
    rw [r1]; exact ip_step r10 (by omega)
  obtain ⟨L1, L2, L3, L4, L5⟩ := el_layout hpre
  have ex := el_ip hpre (m := m) (e := xb2s m x + x 12) (by simp only [xb2s] at *; omega)
  have ey := el_ip hpre (m := m) (e := xbs m x + x 12) (by omega)
  have ⟨wf, mt⟩ := cutBw_facts (rX := 11) (oX := 11) (rB := 1) (rI := 10) hpre hcom (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [c0, c1]; simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl) <;> simp only [ex, ey] <;> simp only [xb2s] at * <;> omega)
    (by rw [c0, c1]
        simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
          List.Pairwise.nil, and_true, Disjoint, false_implies, implies_true, ex, ey, cfg_fs]
        simp only [xb2s] at *
        omega)
    (by rw [c0, c1]; simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl)
        · exact el_item_ok hpre hs (by simp only [xb2s] at *; omega)
        · exact el_item_ok hpre hs (by omega))
  exact ⟨wf, mt, hcom.1, hpc⟩

/-- `bb`: `items[bsp + i]` (`a2 − 11`) and `items[bs + K − (bs − bsp) + i]` (`a1 + 24·a0`). -/
theorem s3bb_cut (hA : (s3F .bb).A m mh) :
    Env.WF (envBw 12 11 11 10 m mh) (SBw 12 11 11 10) ∧ Match (envBw 12 11 11 10 m mh) (SBw 12 11 11 10) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = S3.pc .bb := by
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, -, hP, hr⟩ := s3F_A hA
  have hn := drop_nums hlv hip hP
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, -, hs, -, -, -, -, G5, -, -, hi⟩ := hP
  obtain ⟨he, hK, hb2a, hal, hb12, hb2, hl1, hl2, hl3, -, -⟩ := hn
  have hl28 : len m < 2 ^ 28 := by have := hpre.2.2.2.1; simp only [cfgE] at this; omega
  simp only [S3.regs, RegsAre] at hr
  obtain ⟨r10, r11, r12, -⟩ := hr
  have c0 : mh.reg (Fin.ofNat 32 12) - w 11 = ip m (x 10 + x 12) := by
    rw [r12]; exact BitVec.add_sub_cancel _ _
  have c1 : mh.reg (Fin.ofNat 32 11) + w (24 * (mh.reg (Fin.ofNat 32 10)).toNat) =
      ip m (xbs m x + xK m x - (xbs m x - x 10) + x 12) := by
    rw [r11]; exact ip_step r10 (by omega)
  obtain ⟨L1, L2, L3, L4, L5⟩ := el_layout hpre
  have ex := el_ip hpre (m := m) (e := x 10 + x 12) (by omega)
  have ey := el_ip hpre (m := m) (e := xbs m x + xK m x - (xbs m x - x 10) + x 12) (by omega)
  have ⟨wf, mt⟩ := cutBw_facts (rX := 12) (oX := 11) (rB := 11) (rI := 10) hpre hcom (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [c0, c1]; simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl) <;> simp only [ex, ey] <;> omega)
    (by rw [c0, c1]
        simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
          List.Pairwise.nil, and_true, Disjoint, false_implies, implies_true, ex, ey, cfg_fs]
        omega)
    (by rw [c0, c1]; simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl)
        · exact el_item_ok hpre hs (by omega)
        · exact el_item_ok hpre hs (by omega))
  exact ⟨wf, mt, hcom.1, hpc⟩

/-- The `SIr` cut facts: two items, the frame, and the element slot 368 points at. -/
theorem cutIr_facts {v : Word} (h : Pre cfg m) (hc : Common cfg m mh)
    (h368 : FrameU64 mh (frame cfg m) 368 v)
    (hram : ∀ p ∈ [mh.reg 22, mh.reg 23 - w 11, v], Layout.ramLo ≤ p.toNat ∧ p.toNat + 24 ≤ Layout.ramHi)
    (hdisj : [(mh.reg 22, 24), (mh.reg 23 - w 11, 24), (frame cfg m, cfg.fs), (v, 24)].Pairwise Disjoint)
    (hpr : ∀ p ∈ [mh.reg 22, mh.reg 23 - w 11, v], ∀ j < 24, (mh.mem (p + w j)).isSome) :
    Env.WF (envIr m mh) SIr ∧ Match (envIr m mh) SIr mh := by
  have hfs := cfg.fs_le
  have hv : w (MergeInPlace.u64 mh (frame cfg m) 368) = v := by
    rw [MergeInPlace.u64_frame h368]; simp [w]
  unfold envIr; rw [hv]
  obtain ⟨-, h2, h8, -, hpres, -⟩ := hc
  refine ⟨entry_wf (m := mh) [((mh.reg 22, 24), elemW), ((mh.reg 23 - w 11, 24), elemW),
    ((frame cfg m, cfg.fs), frameR cfg), ((v, 24), elemW)] ?_ hdisj, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    have hr0 := hram (mh.reg 22) (by simp)
    have hr1 := hram (mh.reg 23 - w 11) (by simp)
    have hr3 := hram v (by simp)
    rintro p (rfl | rfl | rfl | rfl)
    · refine ⟨by simp [elemW], by simp [elemW, Nat.mod_one], ?_⟩
      simp only [elemW, if_true, Machine.writable, Machine.inRange, Bool.and_eq_true, decide_eq_true_eq]
      exact hr0
    · refine ⟨by simp [elemW], by simp [elemW, Nat.mod_one], ?_⟩
      simp only [elemW, if_true, Machine.writable, Machine.inRange, Bool.and_eq_true, decide_eq_true_eq]
      exact hr1
    · exact frame_regionOk h
    · refine ⟨by simp [elemW], by simp [elemW, Nat.mod_one], ?_⟩
      simp only [elemW, if_true, Machine.writable, Machine.inRange, Bool.and_eq_true, decide_eq_true_eq]
      exact hr3
  · refine entry_match (fun i _ s hs' => ?_) (fun r' j hr' hj => ?_) ?_
    · by_cases e0 : i.val = 22
      · simp only [SIr, e0, if_true, Option.some.injEq] at hs'; subst hs'
        have : i = 22 := Fin.ext e0
        subst this; exact el_ptr0 rfl
      by_cases e1 : i.val = 23
      · simp only [SIr, e0, e1, if_true, if_false, Option.some.injEq,
          show (23 : Nat) ≠ 22 by decide] at hs'; subst hs'
        have : i = 23 := Fin.ext e1
        subst this; exact el_ptrO rfl
      by_cases e2 : i.val = 2
      · simp only [SIr, e0, e1, e2, if_true, if_false, Option.some.injEq,
          show (2 : Nat) ≠ 22 by decide, show (2 : Nat) ≠ 23 by decide] at hs'
        subst hs'
        have : i = 2 := Fin.ext e2
        subst this; exact (el_ptr0 rfl).trans h2.symm
      by_cases e8 : i.val = 8
      · simp only [SIr, e0, e1, e2, e8, if_true, if_false, Option.some.injEq,
          show (8 : Nat) ≠ 22 by decide, show (8 : Nat) ≠ 23 by decide, show (8 : Nat) ≠ 2 by decide] at hs'
        subst hs'
        have : i = 8 := Fin.ext e8
        subst this
        refine el_ptrO (o := cfg.fs) ?_
        rw [show mh.reg 8 = m.reg 2 from h8]; rfl
      · simp [SIr, e0, e1, e2, e8] at hs'
    · simp [SIr] at hr'
      rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl | rfl
      · have : j < 24 := by simpa [entryEnv, Env.size] using hj
        simpa [entryEnv, Env.base] using hpr (mh.reg 22) (by simp) j this
      · have : j < 24 := by simpa [entryEnv, Env.size] using hj
        simpa [entryEnv, Env.base] using hpr (mh.reg 23 - w 11) (by simp) j this
      · have hj2 : j < cfg.fs := by simpa [entryEnv, Env.size] using hj
        have hp := hpres (cfg.stack - cfg.fs + j) (by omega)
        rw [← frame_eq_low h hj2] at hp
        simpa [entryEnv, Env.base] using hp
      · have : j < 24 := by simpa [entryEnv, Env.size] using hj
        simpa [entryEnv, Env.base] using hpr v (by simp) j this
    · intro k hk t ht
      simp only [List.mem_singleton] at hk; subst hk
      have hp3 : (Sym.ptr 3 0).eval (entryEnv mh [(mh.reg 22, 24), (mh.reg 23 - w 11, 24),
          (frame cfg m, cfg.fs), (v, 24)]) = v := el_ptr0 rfl
      rw [hp3]
      simp only [Env.byte0, entryEnv, List.getD_cons_succ, List.getD_cons_zero, Env.base] at ht ⊢
      rw [h368 t ht]; rfl

/-- `ir2`: `items[la + ll + bi]`, `items[la + ai + bi]`, `buffer2[ai]` (slot 368). -/
theorem s3ir2_cut (hA : (s3F .ir2).A m mh) :
    Env.WF (envIr m mh) SIr ∧ Match (envIr m mh) SIr mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = S3.pc .ir2 := by
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s3F_A hA
  have hn := drop_nums hlv hip hP
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, -, hs, -, -, -, -, ⟨h512, -, -⟩, hal, hbt, -⟩ := hP
  rw [rows_len] at hbt
  obtain ⟨he, hK, hb2a, hla, hb12, -, hl1, hl2, hl3, -, hb2⟩ := hn
  have hb2' := hb2 h512
  have h368 : FrameU64 mh (frame cfg m) 368 (ip m (xb2s m x + x 12)) :=
    hsl.get (by simp [S3.slots])
  simp only [S3.regs, RegsAre] at hr
  obtain ⟨-, -, r22, r23, -⟩ := hr
  have c1 : mh.reg 23 - w 11 = ip m (xla m x + x 12 + x 13) := by
    rw [show (23 : Fin 32) = Fin.ofNat 32 23 from rfl, r23]; exact BitVec.add_sub_cancel _ _
  have c0 : mh.reg 22 = ip m (xla m x + xll m x + x 13) := r22
  obtain ⟨L1, L2, L3, L4, L5⟩ := el_layout hpre
  have e0 := el_ip hpre (m := m) (e := xla m x + xll m x + x 13) (by omega)
  have e1 := el_ip hpre (m := m) (e := xla m x + x 12 + x 13) (by omega)
  have e3 := el_ip hpre (m := m) (e := xb2s m x + x 12) (by simp only [xb2s] at *; omega)
  have ⟨wf, mt⟩ := cutIr_facts hpre hcom h368
    (by rw [c0, c1]; simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl | rfl) <;> simp only [e0, e1, e3] <;> simp only [xb2s] at * <;> omega)
    (by rw [c0, c1]
        simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
          List.Pairwise.nil, and_true, Disjoint, false_implies, implies_true, e0, e1, e3, cfg_fs]
        simp only [xb2s] at *
        omega)
    (by rw [c0, c1]; simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl | rfl)
        · exact el_item_ok hpre hs (by omega)
        · exact el_item_ok hpre hs (by omega)
        · exact el_item_ok hpre hs (by simp only [xb2s] at *; omega))
  exact ⟨wf, mt, hcom.1, hpc⟩

end

end ZesuExec.Fn.SortBlock.C9057.S3
