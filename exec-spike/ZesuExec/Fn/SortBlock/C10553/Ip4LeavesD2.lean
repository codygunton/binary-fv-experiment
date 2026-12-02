import ZesuExec.Fn.SortBlock.C10553.Ip4LeavesD

/-!
# `sort.block.block__anon_10553`: the first reversal's byte loop `B10553+0x59b4` (S28)
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Inv)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs rev revAt)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

theorem rev_ptr0 {mh : Machine} {lo hi : Nat} {p : Word} {j : Nat} (h : mh.reg (Fin.ofNat 32 lo) = p + w j) :
    (Sym.ptr 0 1).eval (Rotate.envI lo hi mh) = p + w (j + 1) := by
  rw [Sym.eval_ptr, show (Rotate.envI lo hi mh).base 0 = mh.reg (Fin.ofNat 32 lo) by
    simp [Rotate.envI, entryEnv, Env.base], h, show BitVec.ofInt 64 1 = w 1 from rfl, add_w_add]

theorem rev_ptr1 {mh : Machine} {lo hi : Nat} {p : Word} {j : Nat} (h : mh.reg (Fin.ofNat 32 hi) = p + w j) :
    (Sym.ptr 1 1).eval (Rotate.envI lo hi mh) = p + w (j + 1) := by
  rw [Sym.eval_ptr, show (Rotate.envI lo hi mh).base 1 = mh.reg (Fin.ofNat 32 hi) by
    simp [Rotate.envI, entryEnv, Env.base], h, show BitVec.ofInt 64 1 = w 1 from rfl, add_w_add]

/-- `&items[x] + 104`. -/
theorem ip_succ (m : Machine) (x : Nat) : ip m x + BitVec.ofNat 64 104 = ip m (x + 1) := by
  rw [ip, show BitVec.ofNat 64 104 = w 104 from rfl, add_w_add, ip, Nat.mul_add, Nat.mul_one]

/-- The facts of the first reversal's byte loop. -/
theorem r1i_facts {m mh : Machine} (hA : (ip4F addr% B10553 + 0x59b4 .r1i).A m mh) :
    ∃ g D s a b c d k Gs Gi, Pre cfg m ∧ Common cfg m mh ∧ LvOk m g D ∧ Ip4Ok m g D s ∧
      SlotsAre mh (frame cfg m) (Ip4.slots m g D s a b .r1i) ∧
      (RdS m D g s Gs Gi a b ∧ 0 < b ∧ Below Gi a (a + b) c ∧ NotBelow m D g Gi a c ∧ a + b ≤ c ∧ c ≤ iE m D g) ∧
      ItIs m mh (revAt a b d k Gi) ∧ 2 * d + 2 ≤ b ∧ k < 104 ∧
      RegsAre mh (pwBase m) ∧ RegsAre mh (Ip4.regs m g D s a b c d k .r1i) := by
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, Gi, hro, hsI, hd2, hk⟩ := hP
  exact ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hcom, hlv, hip, hsl, hro, hsI, hd2, hk, hb, hr⟩

theorem B10553.leaf_59b4_0 : LeafGoal B10553.plan B10553.plan.cuts[271]! (B10553.plan.leaves addr% B10553 + 0x59b4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hcom, hlv, hip, hsl, hro, hsI, hd2, hk, hb, hr⟩ := r1i_facts hA
  obtain ⟨hrs, hb0, hbl, hnb, habc, hcE⟩ := hro
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hF := hrs.2.2
  obtain ⟨r22, r23, r24⟩ := rb_regs (Or.inr (Or.inr (Or.inl rfl))) hr
  have r15 : mh.reg (Fin.ofNat 32 15) = ip m (a + b - d) := regsAre_get hr (by simp [Ip4.regs])
  have r16 : mh.reg (Fin.ofNat 32 16) = ptr m + w (104 * (a + d) + k) := regsAre_get hr (by simp [Ip4.regs])
  have r17 : mh.reg (Fin.ofNat 32 17) = ptr m + w (104 * (a + b - 1 - d) + k) := regsAre_get hr (by simp [Ip4.regs])
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, bne_iff_ne, ne_eq, Sym.eval_var] at c1
  have hk1 : k + 1 ≠ 104 := fun h => c1 ((rev_test (lo := 16) (e := a + b - 1 - d) hpre (by omega) hk r17
    (by rw [show a + b - 1 - d + 1 = a + b - d by omega]; exact r15)).mpr h)
  have q := bRt_of hpre hlv hip hsl (by simp) (by omega) r24 (by omega)
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hc', hs', hsl'⟩ := rev_run (lo := 16) (hi := 17) (l0 := a) (L := b) (i := d) hpre hcom (by omega) hd2 hk hsI
    (by rw [r16]) (by rw [r17, show a + (b - 1 - d) = a + b - 1 - d by omega]) hm' rfl rfl hso rfl rfl hsl (by rfl)
  have hkr : ∀ r ∈ [9, 10, 11, 12, 13, 14, 15, 18, 19, 21, 22, 23, 24, 25, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g16 : m'.reg (Fin.ofNat 32 16) = ptr m + w (104 * (a + d) + (k + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 16]; show (Sym.ptr 0 1).eval _ = _; rw [rev_ptr0 r16, Nat.add_assoc]
  have g17 : m'.reg (Fin.ofNat 32 17) = ptr m + w (104 * (a + b - 1 - d) + (k + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 17]; show (Sym.ptr 1 1).eval _ = _; rw [rev_ptr1 r17, Nat.add_assoc]
  have hR' : RegsAre m' (pwBase m ++ Ip4.regs m g D s a b c d (k + 1) .r1i) := by
    have := hr
    have hb' := hb
    simp only [pwBase, Ip4.regs, RegsAre, List.cons_append, List.nil_append] at this hb' ⊢
    obtain ⟨q9, q18, q27, -⟩ := hb'
    obtain ⟨q10, q11, q12, q13, q14, q19, q21, q22, q23, q24, q25, q15, -, -, -⟩ := this
    exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27,
      (hkr 10 (by simp)).trans q10, (hkr 11 (by simp)).trans q11, (hkr 12 (by simp)).trans q12,
      (hkr 13 (by simp)).trans q13, (hkr 14 (by simp)).trans q14, (hkr 19 (by simp)).trans q19,
      (hkr 21 (by simp)).trans q21, (hkr 22 (by simp)).trans q22, (hkr 23 (by simp)).trans q23,
      (hkr 24 (by simp)).trans q24, (hkr 25 (by simp)).trans q25, (hkr 15 (by simp)).trans q15, g16, g17, trivial⟩
  rw [regsAre_append] at hR'
  have q' := bRt_of hpre hlv hip hsl' (by simp) (by omega) ((hkr 24 (by simp)).trans r24) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ip4F_iff.mpr ⟨g, D, s, a, b, c, d, k + 1, hpre, he, hc', hlv, hip, hsl',
      ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, hs', hd2, by omega⟩, hR'.1, hR'.2⟩
  · simp only [bI4, h2, h3]
    have r10 : mh.reg (Fin.ofNat 32 10) = w (b / 2) := regsAre_get hr (by simp [Ip4.regs])
    have r12 : mh.reg (Fin.ofNat 32 12) = w d := regsAre_get hr (by simp [Ip4.regs])
    have e15 : rg mh 15 = (ptr m).toNat + 104 * (a + b - d) := by
      unfold rg; rw [r15, show ip m (a + b - d) = ptr m + w (104 * (a + b - d) + 0) by simp [ip],
        ip_toNat' hpre (by omega), Nat.add_zero]
    have e17 : rg mh 17 = (ptr m).toNat + (104 * (a + b - 1 - d) + k) := by
      unfold rg; rw [r17, ipk_toNat hpre (by omega) (by omega)]
    have e17' : rg m' 17 = (ptr m).toNat + (104 * (a + b - 1 - d) + (k + 1)) := by
      unfold rg; rw [g17, ipk_toNat hpre (by omega) (by omega)]
    have e15' : rg m' 15 = rg mh 15 := by unfold rg; rw [hkr 15 (by simp)]
    have hm : 104 * (a + b - d) = 104 * (a + b - 1 - d) + 104 := by
      rw [show a + b - d = a + b - 1 - d + 1 by omega, Nat.mul_add]
    rw [q, q', e15', e15, e17, e17', rg_of ((hkr 22 (by simp)).trans r22) (by omega),
      rg_of ((hkr 23 (by simp)).trans r23) (by omega),
      rg_of ((hkr 24 (by simp)).trans r24) (by omega), rg_of r22 (by omega), rg_of r23 (by omega),
      rg_of r24 (by omega), rg_of ((hkr 10 (by simp)).trans r10) (by omega),
      rg_of ((hkr 12 (by simp)).trans r12) (by omega), rg_of r10 (by omega), rg_of r12 (by omega)]
    omega

theorem B10553.leaf_59b4_1 : LeafGoal B10553.plan B10553.plan.cuts[271]! (B10553.plan.leaves addr% B10553 + 0x59b4)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hcom, hlv, hip, hsl, hro, hsI, hd2, hk, hb, hr⟩ := r1i_facts hA
  obtain ⟨hrs, hb0, hbl, hnb, habc, hcE⟩ := hro
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hF := hrs.2.2
  obtain ⟨r22, r23, r24⟩ := rb_regs (Or.inr (Or.inr (Or.inl rfl))) hr
  have r10 : mh.reg (Fin.ofNat 32 10) = w (b / 2) := regsAre_get hr (by simp [Ip4.regs])
  have r12 : mh.reg (Fin.ofNat 32 12) = w d := regsAre_get hr (by simp [Ip4.regs])
  have r13 : mh.reg (Fin.ofNat 32 13) = ip m (a + b - 1 - d) := regsAre_get hr (by simp [Ip4.regs])
  have r14 : mh.reg (Fin.ofNat 32 14) = ip m (a + d) := regsAre_get hr (by simp [Ip4.regs])
  have r15 : mh.reg (Fin.ofNat 32 15) = ip m (a + b - d) := regsAre_get hr (by simp [Ip4.regs])
  have r16 : mh.reg (Fin.ofNat 32 16) = ptr m + w (104 * (a + d) + k) := regsAre_get hr (by simp [Ip4.regs])
  have r17 : mh.reg (Fin.ofNat 32 17) = ptr m + w (104 * (a + b - 1 - d) + k) := regsAre_get hr (by simp [Ip4.regs])
  have v : ∀ i < 32, (Rotate.envI 16 17 mh).vars i = mh.reg (Fin.ofNat 32 i) := Rotate.entryEnv_vars_lt _ _
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, beq_iff_eq, Sym.eval_var] at c1
  have hk3 : k + 1 = 104 := (rev_test (lo := 16) (e := a + b - 1 - d) hpre (by omega) hk r17
    (by rw [show a + b - 1 - d + 1 = a + b - d by omega]; exact r15)).mp c1
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 12 (by decide), v 10 (by decide),
    r12, r10, bne_iff_ne, ne_eq] at c2
  have hd1 : d + 1 ≠ b / 2 := fun h => c2 (by rw [← h, show BitVec.ofNat 64 1 = w 1 from rfl, w_add])
  have q := bRt_of hpre hlv hip hsl (by simp) (by omega) r24 (by omega)
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hc', hs', hsl'⟩ := rev_run (lo := 16) (hi := 17) (l0 := a) (L := b) (i := d) hpre hcom (by omega) hd2 hk hsI
    (by rw [r16]) (by rw [r17, show a + (b - 1 - d) = a + b - 1 - d by omega]) hm' rfl rfl hso rfl rfl hsl (by rfl)
  have hkr : ∀ r ∈ [9, 10, 11, 18, 19, 21, 22, 23, 24, 25, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g12 : m'.reg (Fin.ofNat 32 12) = w (d + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 12]; show (Sym.bin .add (.var 12) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 12 (by decide), r12]
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]
  have g13 : m'.reg (Fin.ofNat 32 13) = ip m (a + b - 1 - (d + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 13]; show (Sym.bin .add (.var 13) (.lit 18446744073709551512)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 13 (by decide), r13, ip]
    rw [ip_pred _ (by omega), show a + b - 1 - d - 1 = a + b - 1 - (d + 1) by omega]
  have g14 : m'.reg (Fin.ofNat 32 14) = ip m (a + (d + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 14]; show (Sym.bin .add (.var 14) (.lit 104)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 14 (by decide), r14]
    rw [ip_succ, Nat.add_assoc]
  have hs'' : ItIs m m' (revAt a b (d + 1) 0 Gi) := by
    rw [hk3] at hs'; exact Rotate.slice_next (E := cfg.E) hs' hd2
  have hd2' : 2 * (d + 1) + 2 ≤ b := by omega
  have hR' : RegsAre m' (pwBase m ++ Ip4.regs m g D s a b c (d + 1) 0 .r1o) := by
    have := hr
    have hb' := hb
    simp only [pwBase, Ip4.regs, RegsAre, List.cons_append, List.nil_append] at this hb' ⊢
    obtain ⟨q9, q18, q27, -⟩ := hb'
    obtain ⟨q10, q11, -, -, -, q19, q21, q22, q23, q24, q25, -⟩ := this
    exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27,
      (hkr 10 (by simp)).trans q10, (hkr 11 (by simp)).trans q11, g12, g13, g14, (hkr 19 (by simp)).trans q19,
      (hkr 21 (by simp)).trans q21, (hkr 22 (by simp)).trans q22, (hkr 23 (by simp)).trans q23,
      (hkr 24 (by simp)).trans q24, (hkr 25 (by simp)).trans q25, trivial⟩
  rw [regsAre_append] at hR'
  have hsl'' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .r1o) := hsl'
  have q' := bRt_of hpre hlv hip hsl'' (by simp) (by omega) ((hkr 24 (by simp)).trans r24) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ip4F_iff.mpr ⟨g, D, s, a, b, c, d + 1, 0, hpre, he, hc', hlv, hip, hsl'',
      ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, hs'', hd2'⟩, hR'.1, hR'.2⟩
  · simp only [bI4, h2, h3]
    have e15 : rg mh 15 = (ptr m).toNat + 104 * (a + b - d) := by
      unfold rg; rw [r15, show ip m (a + b - d) = ptr m + w (104 * (a + b - d) + 0) by simp [ip],
        ip_toNat' hpre (by omega), Nat.add_zero]
    have e17 : rg mh 17 = (ptr m).toNat + (104 * (a + b - 1 - d) + k) := by
      unfold rg; rw [r17, ipk_toNat hpre (by omega) (by omega)]
    have hm : 104 * (a + b - d) = 104 * (a + b - 1 - d) + 104 := by
      rw [show a + b - d = a + b - 1 - d + 1 by omega, Nat.mul_add]
    rw [q, q', e15, e17, rg_of ((hkr 22 (by simp)).trans r22) (by omega),
      rg_of ((hkr 23 (by simp)).trans r23) (by omega),
      rg_of ((hkr 24 (by simp)).trans r24) (by omega), rg_of r22 (by omega), rg_of r23 (by omega),
      rg_of r24 (by omega), rg_of ((hkr 10 (by simp)).trans r10) (by omega),
      rg_of g12 (by omega), rg_of r10 (by omega), rg_of r12 (by omega)]
    omega

theorem B10553.leaf_59b4_2 : LeafGoal B10553.plan B10553.plan.cuts[271]! (B10553.plan.leaves addr% B10553 + 0x59b4)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, Gs, Gi, hpre, hcom, hlv, hip, hsl, hro, hsI, hd2, hk, hb, hr⟩ := r1i_facts hA
  obtain ⟨hrs, hb0, hbl, hnb, habc, hcE⟩ := hro
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hF := hrs.2.2
  obtain ⟨r22, r23, r24⟩ := rb_regs (Or.inr (Or.inr (Or.inl rfl))) hr
  have r10 : mh.reg (Fin.ofNat 32 10) = w (b / 2) := regsAre_get hr (by simp [Ip4.regs])
  have r12 : mh.reg (Fin.ofNat 32 12) = w d := regsAre_get hr (by simp [Ip4.regs])
  have r15 : mh.reg (Fin.ofNat 32 15) = ip m (a + b - d) := regsAre_get hr (by simp [Ip4.regs])
  have r16 : mh.reg (Fin.ofNat 32 16) = ptr m + w (104 * (a + d) + k) := regsAre_get hr (by simp [Ip4.regs])
  have r17 : mh.reg (Fin.ofNat 32 17) = ptr m + w (104 * (a + b - 1 - d) + k) := regsAre_get hr (by simp [Ip4.regs])
  have v : ∀ i < 32, (Rotate.envI 16 17 mh).vars i = mh.reg (Fin.ofNat 32 i) := Rotate.entryEnv_vars_lt _ _
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, beq_iff_eq, Sym.eval_var] at c1
  have hk3 : k + 1 = 104 := (rev_test (lo := 16) (e := a + b - 1 - d) hpre (by omega) hk r17
    (by rw [show a + b - 1 - d + 1 = a + b - d by omega]; exact r15)).mp c1
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 12 (by decide), v 10 (by decide),
    r12, r10, beq_iff_eq] at c2
  have hd1 : d + 1 = b / 2 := w_add_eq (y := 1) c2 (by omega) (by decide) (by omega)
  have q := bRt_of hpre hlv hip hsl (by simp) (by omega) r24 (by omega)
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hc', hs', hsl'⟩ := rev_run (lo := 16) (hi := 17) (l0 := a) (L := b) (i := d) hpre hcom (by omega) hd2 hk hsI
    (by rw [r16]) (by rw [r17, show a + (b - 1 - d) = a + b - 1 - d by omega]) hm' rfl rfl hso rfl rfl hsl (by rfl)
  have hkr : ∀ r ∈ [9, 11, 18, 19, 21, 22, 23, 24, 25, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have hs'' : ItIs m m' (rev a b Gi) := by
    rw [hk3] at hs'; exact Rotate.slice_end (E := cfg.E) hs' hd2 hd1
  have hR' : RegsAre m' (pwBase m ++ Ip4.regs m g D s a b c d 0 .r2s) := by
    have := hr
    have hb' := hb
    simp only [pwBase, Ip4.regs, RegsAre, List.cons_append, List.nil_append] at this hb' ⊢
    obtain ⟨q9, q18, q27, -⟩ := hb'
    obtain ⟨-, q11, -, -, -, q19, q21, q22, q23, q24, q25, -⟩ := this
    exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27,
      (hkr 11 (by simp)).trans q11, (hkr 19 (by simp)).trans q19,
      (hkr 21 (by simp)).trans q21, (hkr 22 (by simp)).trans q22, (hkr 23 (by simp)).trans q23,
      (hkr 24 (by simp)).trans q24, (hkr 25 (by simp)).trans q25, trivial⟩
  rw [regsAre_append] at hR'
  have hsl'' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .r2s) := hsl'
  have q' := bRt_of hpre hlv hip hsl'' (by simp) (by omega) ((hkr 24 (by simp)).trans r24) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ip4F_iff.mpr ⟨g, D, s, a, b, c, d, 0, hpre, he, hc', hlv, hip, hsl'',
      ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, hs''⟩, hR'.1, hR'.2⟩
  · simp only [bI4, h2, h3]
    have e15 : rg mh 15 = (ptr m).toNat + 104 * (a + b - d) := by
      unfold rg; rw [r15, show ip m (a + b - d) = ptr m + w (104 * (a + b - d) + 0) by simp [ip],
        ip_toNat' hpre (by omega), Nat.add_zero]
    have e17 : rg mh 17 = (ptr m).toNat + (104 * (a + b - 1 - d) + k) := by
      unfold rg; rw [r17, ipk_toNat hpre (by omega) (by omega)]
    have hm : 104 * (a + b - d) = 104 * (a + b - 1 - d) + 104 := by
      rw [show a + b - d = a + b - 1 - d + 1 by omega, Nat.mul_add]
    rw [q, q', e15, e17, rg_of ((hkr 22 (by simp)).trans r22) (by omega),
      rg_of ((hkr 23 (by simp)).trans r23) (by omega),
      rg_of ((hkr 24 (by simp)).trans r24) (by omega), rg_of r22 (by omega), rg_of r23 (by omega),
      rg_of r24 (by omega), rg_of r10 (by omega), rg_of r12 (by omega)]
    omega

end ZesuExec.Fn.SortBlock.C10553
