import ZesuExec.Fn.SortBlock.C9057.IpS5Forms
import ZesuExec.Fn.SortBlock.C9057.IpRotCuts

/-!
# `sort.block.block__anon_9057`: the cut facts of segment 5's start states (S33)

`SPl` (`pl`, as `IpP2Forms.lean`'s `i3p_cut`), `SRl` (`rl`: `SF` with `a2 = &pull[0]`), `SIs` (`ir`:
the elements `bs+j-1`, `bs+j` at `s3`) and `SSw` (the reversal loops, `sw_facts`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR sS sR)

/-- `B9057+0x7950` in `SPl`: `a2 = &pull[p]` (40 bytes) and the frame below `pull`. -/
theorem s5l_cut {pc : Nat} {m mh : Machine} (hA : (s5F pc .pl).A m mh) :
    Env.WF (envPl m mh) SPl ∧ Match (envPl m mh) SPl mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨g, D, s, a, b, c, d, hp, hpc, hc, -, -, -, hP, hr⟩ := s5F_iff.mp hA
  have h12 : mh.reg 12 = frame cfg m + w (12680 + 40 * a) := hr.2.1
  have ha : a ≤ 1 := by rcases hP with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hfs : cfg.fs = 13104 := rfl
  obtain ⟨hl, hf, hlo, hhi, hal⟩ := pre_stack hp
  have hfa : (frame cfg m + w (12680 + 40 * a)).toNat = (frame cfg m).toNat + (12680 + 40 * a) :=
    frame_addr hp (by rw [hfs]; omega)
  have hrod := hc.1
  obtain ⟨-, h2, h8, -, hpres, -⟩ := hc
  refine ⟨entry_wf (m := mh) [((mh.reg 12, 40), pullR), ((frame cfg m, 12680), framePlR)] ?_ ?_,
    ?_, hrod, hpc⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    · refine ⟨by simp [pullR], ?_, ?_⟩
      · show (mh.reg 12).toNat % 8 = 0
        rw [h12, hfa]; have := cfg.fs_align; rw [hfs] at this hf; omega
      · show Machine.writable (mh.reg 12).toNat 40 = true
        rw [h12, hfa]; simp [Machine.writable, Machine.inRange]
        unfold Layout.ramLo Layout.ramHi at *; rw [hfs] at hf; have := cfg.fs_le; omega
    · refine ⟨by simp [framePlR], ?_, ?_⟩
      · show (frame cfg m).toNat % 16 = 0
        have := cfg.fs_align; rw [hfs] at this hf; omega
      · show Machine.writable (frame cfg m).toNat 12680 = true
        simp [Machine.writable, Machine.inRange]; unfold Layout.ramLo Layout.ramHi at *
        rw [hfs] at hf; have := cfg.fs_le; omega
  · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_singleton, forall_eq,
      List.not_mem_nil, List.Pairwise.nil, and_true, Disjoint, false_implies, implies_true]
    rw [h12, hfa]; omega
  · refine entry_match (fun i _ s hs => ?_) (fun r j hr' hj => ?_) (by simp)
    · by_cases e12 : i.val = 12
      · simp only [e12, if_true, Option.some.injEq] at hs; subst hs
        have : i = 12 := Fin.ext e12
        subst this
        simp [Sym.eval, envPl, entryEnv, Env.base]
      · by_cases e2 : i.val = 2
        · simp only [e12, e2, if_true, if_false, show (2 : Nat) ≠ 12 by decide, Option.some.injEq] at hs
          subst hs
          have : i = 2 := Fin.ext e2
          subst this
          simp [Sym.eval, envPl, entryEnv, Env.base, h2]
        · by_cases e8 : i.val = 8
          · simp only [e12, e2, e8, if_true, if_false, show (8 : Nat) ≠ 12 by decide,
              show (8 : Nat) ≠ 2 by decide, Option.some.injEq] at hs
            subst hs
            have : i = 8 := Fin.ext e8
            subst this
            simp only [Sym.eval_ptr, envPl, entryEnv, Env.base, List.getD_cons_zero,
              List.getD_cons_succ]
            rw [show mh.reg 8 = m.reg 2 from h8]; unfold frame; exact ofInt_cancel _ _
          · simp [e12, e2, e8] at hs
    · simp [SPl, entryState] at hr'
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · have hj' : j < 40 := by simpa [envPl, entryEnv, Env.size] using hj
        simp only [envPl, entryEnv, Env.base, List.getD_cons_zero]
        rw [h12, add_w_add, frame_eq_low hp (by rw [hfs]; omega)]
        exact hpres _ (by have := cfg.fs_le; rw [hfs] at *; omega)
      · have hj' : j < 12680 := by simpa [envPl, entryEnv, Env.size] using hj
        simp only [envPl, entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
        rw [frame_eq_low hp (by rw [hfs]; omega)]
        exact hpres _ (by have := cfg.fs_le; rw [hfs] at *; omega)

/-- The first pair's end lies in the items. -/
theorem s5_Elen {m : Machine} {g D s : Nat} {Gs : Nat → Nat → Byte} (hlv : LvOk m g D)
    (h : RdB9 m g D s Gs) : iE9 m D g ≤ len m := by
  have : iE9 m D g ≤ D * sS m D + sR m D :=
    lv_one_le (S := sS m D) (R := sR m D) (Nat.mod_lt (len m) hlv.1) h.2.2.2.2.2
  have hN : D * sS m D + sR m D = len m := Nat.div_add_mod _ _
  omega

/-- `B9057+0x79e0` in `SRl` (as `IpPlForms.lean`'s `i4e_cut`): the frame with `a2 = &pull[0]`,
the element `items[bS]`. -/
theorem s5r_cut {pc : Nat} {m mh : Machine} (hA : (s5F pc .rl).A m mh) :
    Env.WF (envRl m mh) SRl ∧ Match (envRl m mh) SRl mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨g, D, s, a, b, c, d, hp, hpc, hc, hlv, -, -, hit, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hB, ⟨-, -, hbe⟩, -⟩, hs, hb0⟩ := hit
  have hEn : a + b ≤ len m := Nat.le_trans hbe (s5_Elen hlv hB)
  have r12 : mh.reg (Fin.ofNat 32 12) = frame cfg m + w 12680 := hr.1
  have r13 : mh.reg (Fin.ofNat 32 13) = w a := hr.2.1
  have r27 : mh.reg (Fin.ofNat 32 27) = ptr m := hr.2.2.2.2.2.1
  have hl28 : len m < 2 ^ 28 := by have := hp.2.2.2.1; simp only [cfgE] at this; omega
  have he : a < len m := by omega
  have hbase : mh.reg (Fin.ofNat 32 27) + w (24 * (mh.reg (Fin.ofNat 32 13)).toNat) =
      ptr m + w (24 * a) := by
    rw [r27, r13]; simp only [w, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have hia : ∀ j < 24, (ptr m + w (24 * a + j)).toNat = (ptr m).toNat + (24 * a + j) :=
    fun j hj => item_addr hp he (by simp only [cfgE]; omega)
  have hb0 := hia 0 (by decide)
  rw [Nat.add_zero] at hb0
  have hfs := cfg.fs_le
  have hrod := hc.1
  obtain ⟨-, h2, h8, -, hpres, -⟩ := hc
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack hp
  have hram := pre_ram hp
  have hd := hp.2.2.2.2.2.2.1
  simp only [cfgE] at hram hd
  refine ⟨?_, ?_, hrod, hpc⟩
  · unfold envRl SRl
    rw [hbase]
    refine entry_wf (m := mh)
      [((frame cfg m, cfg.fs), frameR cfg), ((ptr m + w (24 * a), 24), elemR)] ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl)
      · exact frame_regionOk hp
      · refine ⟨by simp [elemR], by simp [elemR, Nat.mod_one], ?_⟩
        simp only [elemR, Bool.false_eq_true, if_false, Machine.readable, Machine.inRange, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq]
        refine .inr ⟨by omega, ?_⟩
        have : 24 * a + 24 ≤ 24 * len m := by omega
        omega
    · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_singleton, forall_eq,
        List.not_mem_nil, List.Pairwise.nil, and_true, Disjoint]
      refine ⟨?_, fun _ h => h.elim⟩
      unfold Disjoint at hd; simp only at hd
      have : 24 * a + 24 ≤ 24 * len m := by omega
      omega
  · refine entry_match (fun i _ s hs' => ?_) (fun r' j hr' hj => ?_) (by simp)
    · by_cases e2 : i.val = 2
      · simp only [e2, if_true, Option.some.injEq] at hs'; subst hs'
        have : i = 2 := Fin.ext e2
        subst this; simp [Sym.eval, envRl, entryEnv, Env.base, h2]
      by_cases e8 : i.val = 8
      · simp only [e2, e8, if_true, if_false, Option.some.injEq, show (8 : Nat) ≠ 2 by decide] at hs'
        subst hs'
        have : i = 8 := Fin.ext e8
        subst this
        simp only [Sym.eval_ptr, envRl, entryEnv, Env.base, List.getD_cons_zero]
        rw [show mh.reg 8 = m.reg 2 from h8]; unfold frame; exact ofInt_cancel _ _
      by_cases e12 : i.val = 12
      · simp only [e2, e8, e12, if_true, if_false, Option.some.injEq, show (12 : Nat) ≠ 2 by decide,
          show (12 : Nat) ≠ 8 by decide] at hs'
        subst hs'
        have : i = 12 := Fin.ext e12
        subst this
        simp only [Sym.eval_ptr, envRl, entryEnv, Env.base, List.getD_cons_zero]
        rw [show mh.reg 12 = mh.reg (Fin.ofNat 32 12) from rfl, r12]; rfl
      by_cases e27 : i.val = 27
      · simp only [e2, e8, e12, e27, if_true, if_false, Option.some.injEq, show (27 : Nat) ≠ 2 by decide,
          show (27 : Nat) ≠ 8 by decide, show (27 : Nat) ≠ 12 by decide] at hs'
        subst hs'
        have : i = 27 := Fin.ext e27
        subst this
        simp only [ix24, Sym.eval_bin, Sym.eval_ptr, Sym.eval_var, Sym.eval_lit, BinOp.eval, envRl, entryEnv,
          Env.base, List.getD_cons_succ, List.getD_cons_zero]
        rw [ix24_eval, show BitVec.ofInt 64 0 = (0 : Word) from rfl,
          show ∀ x y : Word, x + y + 0 - y = x from fun x y => by
            show x + y + 0#64 - y = x; rw [BitVec.add_zero, BitVec.add_sub_cancel]]
        rfl
      · simp [e2, e8, e12, e27] at hs'
    · simp at hr'
      rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl
      · have hj' : j < cfg.fs := by simpa [envRl, entryEnv, Env.size] using hj
        simp only [envRl, entryEnv, Env.base, List.getD_cons_zero]
        rw [frame_eq_low hp hj']; exact hpres _ (by omega)
      · have hj' : j < 24 := by simpa [envRl, entryEnv, Env.size] using hj
        have := hs a he j (by simp only [cfgE]; omega)
        simp only [cfgE] at this
        simp only [envRl, entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero, hbase, add_w_add,
          this]
        rfl

/-- `B9057+0x781c` in `SIs`: the elements `bs+j-1`, `bs+j` at `s3` (48 bytes) and the frame. -/
theorem s5i_cut {pc : Nat} {m mh : Machine} (hA : (s5F pc .ir).A m mh) :
    Env.WF (envIs m mh) SIs ∧ Match (envIs m mh) SIs mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, ⟨hL5, hsq⟩, -, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨-, Gc, Gi, -, ⟨-, -, -, -, hji, hin⟩, hs, hb1, -⟩ := hP
  have hFL : iF m D g s ≤ lS m D g := ipFind_le hsq hL5
  have hLn := (C10553.lS_bounds hlv).2
  simp only [S5.regs, RegsAre, List.cons_append, List.nil_append] at hr
  have h19 : mh.reg 19 = ip m (iB m D g s + b - 1) := hr.2.2.2.2.2.1
  obtain ⟨L1, L2, L3, L4, L5⟩ := el_layout hpre
  have hy : iB m D g s + b < len m := by omega
  have ex := el_ip hpre (m := m) (e := iB m D g s + b - 1) (by omega)
  have hrod := hcom.1
  obtain ⟨-, h2, h8, -, hpres, -⟩ := hcom
  refine ⟨entry_wf (m := mh) [((mh.reg 19, 48), ⟨some 48, 1, true⟩),
    ((frame cfg m, cfg.fs), frameR cfg)] ?_ ?_, ?_, hrod, hpc⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    · refine ⟨by simp, by simp [Nat.mod_one], ?_⟩
      simp only [if_true, Machine.writable, Machine.inRange, Bool.and_eq_true, decide_eq_true_eq]
      rw [h19, ex]; simp only [cfgE] at *; omega
    · exact frame_regionOk hpre
  · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_singleton, forall_eq,
      List.not_mem_nil, List.Pairwise.nil, and_true, Disjoint, false_implies, implies_true]
    rw [h19, ex, cfg_fs]; omega
  · refine entry_match (fun i _ s hs => ?_) (fun r j hr' hj => ?_) (by simp)
    · by_cases e19 : i.val = 19
      · simp only [e19, if_true, Option.some.injEq] at hs; subst hs
        have : i = 19 := Fin.ext e19
        subst this
        simp [Sym.eval, envIs, entryEnv, Env.base]
      · by_cases e2 : i.val = 2
        · simp only [e19, e2, if_true, if_false, show (2 : Nat) ≠ 19 by decide, Option.some.injEq] at hs
          subst hs
          have : i = 2 := Fin.ext e2
          subst this
          simp [Sym.eval, envIs, entryEnv, Env.base, h2]
        · by_cases e8 : i.val = 8
          · simp only [e19, e2, e8, if_true, if_false, show (8 : Nat) ≠ 19 by decide,
              show (8 : Nat) ≠ 2 by decide, Option.some.injEq] at hs
            subst hs
            have : i = 8 := Fin.ext e8
            subst this
            simp only [Sym.eval_ptr, envIs, entryEnv, Env.base, List.getD_cons_zero,
              List.getD_cons_succ]
            rw [show mh.reg 8 = m.reg 2 from h8]; unfold frame; exact ofInt_cancel _ _
          · simp [e19, e2, e8] at hs
    · simp [SIs, entryState] at hr'
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · have hj' : j < 48 := by simpa [envIs, entryEnv, Env.size] using hj
        simp only [envIs, entryEnv, Env.base, List.getD_cons_zero]
        rw [h19, ip, add_w_add]
        exact slice_some hs (by rw [cfgE]; omega)
      · have hj2 : j < cfg.fs := by simpa [envIs, entryEnv, Env.size] using hj
        simp only [envIs, entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
        have hp := hpres (cfg.stack - cfg.fs + j) (by have := cfg.fs_le; omega)
        rw [← frame_eq_low hpre hj2] at hp
        exact hp

/-- The first reversal's loop (`B9057+0x7bec`, `SSw 13 12 12 11`). -/
theorem s5w1_cut {pc : Nat} {m mh : Machine} (hA : (s5F pc .r1o).A m mh) :
    Env.WF (envSw 13 12 12 11 m mh) (SSw 13 12 12 11) ∧
      Match (envSw 13 12 12 11 m mh) (SSw 13 12 12 11) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, -, -, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨⟨hB, -, -⟩, -, -, -, hbc, hcE⟩, hs, ht⟩ := hP
  have hEn := s5_Elen hlv hB
  simp only [S5.regs, RegsAre] at hr
  obtain ⟨r12, r13, -⟩ := hr
  have ⟨wf, mt⟩ := sw_facts (rX := 13) (rY := 12) hpre hcom hs (x := a + d) (y := a + b - 1 - d)
    (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) r13 r12
  exact ⟨wf, mt, hcom.1, hpc⟩

/-- The second reversal's loop (`B9057+0x7de0`, `SSw 11 12 10 11`). -/
theorem s5w2_cut {pc : Nat} {m mh : Machine} (hA : (s5F pc .r2o).A m mh) :
    Env.WF (envSw 11 12 10 11 m mh) (SSw 11 12 10 11) ∧
      Match (envSw 11 12 10 11 m mh) (SSw 11 12 10 11) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, -, -, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨⟨hB, -, -⟩, -, -, -, hbc, hcE⟩, hs, ht⟩ := hP
  have hEn := s5_Elen hlv hB
  simp only [S5.regs, RegsAre] at hr
  obtain ⟨r10, r11, -⟩ := hr
  have ⟨wf, mt⟩ := sw_facts (rX := 11) (rY := 10) hpre hcom hs (x := a + b + d) (y := c - 1 - d)
    (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) r11 r10
  exact ⟨wf, mt, hcom.1, hpc⟩

/-- The third reversal's loop (`B9057+0x7f90`, `SSw 11 12 10 11`). -/
theorem s5w3_cut {pc : Nat} {m mh : Machine} (hA : (s5F pc .r3o).A m mh) :
    Env.WF (envSw 11 12 10 11 m mh) (SSw 11 12 10 11) ∧
      Match (envSw 11 12 10 11 m mh) (SSw 11 12 10 11) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, -, -, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨⟨hB, -, -⟩, -, -, -, hbc, hcE⟩, hs, ht⟩ := hP
  have hEn := s5_Elen hlv hB
  simp only [S5.regs, RegsAre] at hr
  obtain ⟨r10, r11, -⟩ := hr
  have ⟨wf, mt⟩ := sw_facts (rX := 11) (rY := 10) hpre hcom hs (x := a + d) (y := c - 1 - d)
    (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) r11 r10
  exact ⟨wf, mt, hcom.1, hpc⟩

end ZesuExec.Fn.SortBlock.C9057
