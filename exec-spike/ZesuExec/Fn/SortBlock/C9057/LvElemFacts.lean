import ZesuExec.Fn.SortBlock.C9057.LvLib

/-!
# `sort.block.block__anon_9057`: the cut facts of the element-copy and element-swap states

`cutEl_facts` (state `SEl r0 r1 rd`) and `cutSw_facts` (state `SSw rX oX rY oY`), modelled on
10553's `cutBK_facts` (`C10553/Ip3States.lean`): the regions in RAM, pairwise disjoint (and
disjoint from the frame part they use), their bytes present.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.Rotate (SliceIs)

section
variable {m mh : Machine}

/-- A region's register value. -/
theorem el_ptr0 {L : List (Word × Nat)} {i : Nat} {v : Word} (hb : (L.getD i (0, 0)).1 = v) :
    (Sym.ptr i 0).eval (entryEnv mh L) = v := by
  rw [Sym.eval_ptr]; simp only [entryEnv, Env.base, hb]
  exact BitVec.add_zero _

theorem el_ptrO {L : List (Word × Nat)} {i o : Nat} {v : Word} (hb : (L.getD i (0, 0)).1 = v - w o) :
    (Sym.ptr i (o : Int)).eval (entryEnv mh L) = v := by
  rw [Sym.eval_ptr]; simp only [entryEnv, Env.base, hb]
  exact ofInt_cancel _ _

theorem el_frame (h : Pre cfg m) (hc : Common cfg m mh) {j : Nat} (hj : j < cfg.fs) :
    (mh.mem (frame cfg m + w j)).isSome := by
  have hfs := cfg.fs_le
  rw [frame_eq_low h hj]; exact hc.2.2.2.2.1 _ (by omega)

theorem cutEl_facts {r0 r1 rd : Nat} (h : Pre cfg m) (hc : Common cfg m mh)
    (h0 : r0 < 32) (h1 : r1 < 32) (hd' : rd < 32) (h01 : r0 ≠ r1) (h0d : r0 ≠ rd) (h1d : r1 ≠ rd)
    (h02 : r0 ≠ 2) (h08 : r0 ≠ 8) (h12 : r1 ≠ 2) (h18 : r1 ≠ 8) (hd2 : rd ≠ 2) (hd8 : rd ≠ 8)
    (hram : ∀ r ∈ [r0, r1, rd], Layout.ramLo ≤ (mh.reg (Fin.ofNat 32 r)).toNat ∧
      (mh.reg (Fin.ofNat 32 r)).toNat + 24 ≤ Layout.ramHi)
    (hdisj : [(mh.reg (Fin.ofNat 32 r0), 24), (mh.reg (Fin.ofNat 32 r1), 24),
      (mh.reg (Fin.ofNat 32 rd), 24), (frame cfg m, 392)].Pairwise Disjoint)
    (hpr : ∀ r ∈ [r0, r1, rd], ∀ j < 24, (mh.mem (mh.reg (Fin.ofNat 32 r) + w j)).isSome) :
    Env.WF (envEl r0 r1 rd m mh) (SEl r0 r1 rd) ∧ Match (envEl r0 r1 rd m mh) (SEl r0 r1 rd) mh := by
  have hfs := cfg.fs_le
  obtain ⟨-, h2, h8, -, hpres, -⟩ := hc
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  have hfr := frame_regionOk h
  refine ⟨entry_wf (m := mh) [((mh.reg (Fin.ofNat 32 r0), 24), elemR), ((mh.reg (Fin.ofNat 32 r1), 24), elemR),
    ((mh.reg (Fin.ofNat 32 rd), 24), elemW), ((frame cfg m, 392), frameLoR)] ?_ hdisj, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    have hr0 := hram r0 (by simp); have hr1 := hram r1 (by simp); have hrd := hram rd (by simp)
    rintro p (rfl | rfl | rfl | rfl)
    · refine ⟨by simp [elemR], by simp [elemR, Nat.mod_one], ?_⟩
      simp only [elemR, Bool.false_eq_true, if_false, Machine.readable, Machine.inRange, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      exact .inr hr0
    · refine ⟨by simp [elemR], by simp [elemR, Nat.mod_one], ?_⟩
      simp only [elemR, Bool.false_eq_true, if_false, Machine.readable, Machine.inRange, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      exact .inr hr1
    · refine ⟨by simp [elemW], by simp [elemW, Nat.mod_one], ?_⟩
      simp only [elemW, if_true, Machine.writable, Machine.inRange, Bool.and_eq_true, decide_eq_true_eq]
      exact hrd
    · obtain ⟨-, hal, hw⟩ := hfr
      refine ⟨by simp [frameLoR], by simpa [frameLoR, frameR] using hal, ?_⟩
      simp only [frameR, if_true] at hw
      simp only [frameLoR, if_true, Machine.writable, Machine.inRange, Bool.and_eq_true,
        decide_eq_true_eq] at hw ⊢
      rw [cfg_fs] at hw; omega
  · refine entry_match (fun i _ s hs' => ?_) (fun r' j hr' hj => ?_) (by simp)
    · by_cases e0 : i.val = r0
      · simp only [SEl, e0, if_true, Option.some.injEq] at hs'; subst hs'
        have : i = Fin.ofNat 32 r0 := by apply Fin.ext; simp [Fin.ofNat]; omega
        subst this; exact el_ptr0 rfl
      by_cases e1 : i.val = r1
      · simp only [SEl, e0, e1, if_true, if_false, Option.some.injEq, Ne.symm h01] at hs'; subst hs'
        have : i = Fin.ofNat 32 r1 := by apply Fin.ext; simp [Fin.ofNat]; omega
        subst this; exact el_ptr0 rfl
      by_cases ed : i.val = rd
      · simp only [SEl, e0, e1, ed, if_true, if_false, Option.some.injEq, Ne.symm h0d, Ne.symm h1d] at hs'
        subst hs'
        have : i = Fin.ofNat 32 rd := by apply Fin.ext; simp [Fin.ofNat]; omega
        subst this; exact el_ptr0 rfl
      by_cases e2 : i.val = 2
      · simp only [SEl, e0, e1, ed, e2, if_true, if_false, Option.some.injEq, Ne.symm h02, Ne.symm h12,
          Ne.symm hd2] at hs'
        subst hs'
        have : i = 2 := Fin.ext e2
        subst this; exact (el_ptr0 rfl).trans h2.symm
      by_cases e8 : i.val = 8
      · simp only [SEl, e0, e1, ed, e2, e8, if_true, if_false, Option.some.injEq, Ne.symm h08,
          Ne.symm h18, Ne.symm hd8, show (8 : Nat) ≠ 2 by decide] at hs'
        subst hs'
        have : i = 8 := Fin.ext e8
        subst this
        refine el_ptrO (o := cfg.fs) ?_
        rw [show mh.reg 8 = m.reg 2 from h8]; rfl
      · simp [SEl, e0, e1, ed, e2, e8] at hs'
    · simp [SEl] at hr'
      rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl | rfl
      · have : j < 24 := by simpa [entryEnv, Env.size] using hj
        simpa [entryEnv, Env.base] using hpr r0 (by simp) j this
      · have : j < 24 := by simpa [entryEnv, Env.size] using hj
        simpa [entryEnv, Env.base] using hpr r1 (by simp) j this
      · have : j < 24 := by simpa [entryEnv, Env.size] using hj
        simpa [entryEnv, Env.base] using hpr rd (by simp) j this
      · have : j < 392 := by simpa [entryEnv, Env.size] using hj
        have := hpres (cfg.stack - cfg.fs + j) (by rw [cfg_stack, cfg_fs]; omega)
        rw [← frame_eq_low h (by rw [cfg_fs]; omega)] at this
        simpa [entryEnv, Env.base] using this
theorem cutSw_facts {rX oX rY oY : Nat} (h : Pre cfg m) (hc : Common cfg m mh)
    (hX : rX < 32) (hY : rY < 32) (hXY : rX ≠ rY) (hX2 : rX ≠ 2) (hX8 : rX ≠ 8) (hY2 : rY ≠ 2) (hY8 : rY ≠ 8)
    (hram : ∀ p ∈ [mh.reg (Fin.ofNat 32 rX) - w oX, mh.reg (Fin.ofNat 32 rY) - w oY],
      Layout.ramLo ≤ p.toNat ∧ p.toNat + 24 ≤ Layout.ramHi)
    (hdisj : [(mh.reg (Fin.ofNat 32 rX) - w oX, 24), (mh.reg (Fin.ofNat 32 rY) - w oY, 24),
      (frame cfg m, cfg.fs)].Pairwise Disjoint)
    (hpr : ∀ p ∈ [mh.reg (Fin.ofNat 32 rX) - w oX, mh.reg (Fin.ofNat 32 rY) - w oY], ∀ j < 24,
      (mh.mem (p + w j)).isSome) :
    Env.WF (envSw rX oX rY oY m mh) (SSw rX oX rY oY) ∧
      Match (envSw rX oX rY oY m mh) (SSw rX oX rY oY) mh := by
  have hfs := cfg.fs_le
  obtain ⟨-, h2, h8, -, hpres, -⟩ := hc
  refine ⟨entry_wf (m := mh) [((mh.reg (Fin.ofNat 32 rX) - w oX, 24), elemW),
    ((mh.reg (Fin.ofNat 32 rY) - w oY, 24), elemW), ((frame cfg m, cfg.fs), frameR cfg)] ?_ hdisj, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    have hr0 := hram (mh.reg (Fin.ofNat 32 rX) - w oX) (by simp)
    have hr1 := hram (mh.reg (Fin.ofNat 32 rY) - w oY) (by simp)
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
      · simp only [SSw, e0, if_true, Option.some.injEq] at hs'; subst hs'
        have : i = Fin.ofNat 32 rX := by apply Fin.ext; simp [Fin.ofNat]; omega
        subst this; exact el_ptrO rfl
      by_cases e1 : i.val = rY
      · simp only [SSw, e0, e1, if_true, if_false, Option.some.injEq, Ne.symm hXY] at hs'; subst hs'
        have : i = Fin.ofNat 32 rY := by apply Fin.ext; simp [Fin.ofNat]; omega
        subst this; exact el_ptrO rfl
      by_cases e2 : i.val = 2
      · simp only [SSw, e0, e1, e2, if_true, if_false, Option.some.injEq, Ne.symm hX2, Ne.symm hY2] at hs'
        subst hs'
        have : i = 2 := Fin.ext e2
        subst this; exact (el_ptr0 rfl).trans h2.symm
      by_cases e8 : i.val = 8
      · simp only [SSw, e0, e1, e2, e8, if_true, if_false, Option.some.injEq, Ne.symm hX8,
          Ne.symm hY8, show (8 : Nat) ≠ 2 by decide] at hs'
        subst hs'
        have : i = 8 := Fin.ext e8
        subst this
        refine el_ptrO (o := cfg.fs) ?_
        rw [show mh.reg 8 = m.reg 2 from h8]; rfl
      · simp [SSw, e0, e1, e2, e8] at hs'
    · simp [SSw] at hr'
      rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl
      · have : j < 24 := by simpa [entryEnv, Env.size] using hj
        simpa [entryEnv, Env.base] using hpr _ (by simp) j this
      · have : j < 24 := by simpa [entryEnv, Env.size] using hj
        simpa [entryEnv, Env.base] using hpr (mh.reg (Fin.ofNat 32 rY) - w oY) (by simp) j this
      · have hj2 : j < cfg.fs := by simpa [entryEnv, Env.size] using hj
        have hp := hpres (cfg.stack - cfg.fs + j) (by omega)
        rw [← frame_eq_low h hj2] at hp
        simpa [entryEnv, Env.base] using hp

end

end ZesuExec.Fn.SortBlock.C9057
