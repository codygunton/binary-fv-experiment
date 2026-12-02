import ZesuExec.Fn.SortBlock.C10553.Ip4LeavesC3

/-!
# `sort.block.block__anon_10553`: the redistribution's rotation, its first reversal (S28)

`mem.rotate(items[bS..idx], cnt)` inlined as three reversals; this file: the rotation's start
`B10553+0x597c` and the first reversal `[bS, bS + cnt)` (`B10553+0x59a0` outer, `B10553+0x59b4` its byte
loop, `stepRev`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Inv)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs rev revAt)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

/-! ## A reversal byte loop's run -/

/-- A run from a reversal's byte loop: `Common`, the items one byte on, the frame slots kept. -/
theorem rev_run {m mh m' : Machine} {lS : SState} {lo hi l0 L i k : Nat} {F : Nat → Nat → Byte}
    (hpre : Pre cfg m) (hcom : Common cfg m mh) (hL : l0 + L ≤ len m) (hi2 : 2 * i + 2 ≤ L) (hk : k < 104)
    (hs : ItIs m mh (revAt l0 L i k F))
    (hlo : mh.reg (Fin.ofNat 32 lo) = ptr m + w (104 * (l0 + i) + k))
    (hhi : mh.reg (Fin.ofNat 32 hi) = ptr m + w (104 * (l0 + (L - 1 - i)) + k))
    (hm : Match (Rotate.envI lo hi mh) lS m') (hr : lS.regions.length = 2) (hw : lS.mem = Rotate.swapW)
    (hso : SameOutside (InWritable (Rotate.envI lo hi mh) (Rotate.SI lo hi)) mh m')
    (h2 : lS.reg 2 = .var 2) (h8 : lS.reg 8 = .var 8) {L' : List (Nat × Word)}
    (hsl : SlotsAre mh (frame cfg m) L') (hL' : (L'.all fun p => decide (p.1 + 8 ≤ 54800)) = true) :
    Common cfg m m' ∧ ItIs m m' (revAt l0 L i (k + 1) F) ∧ SlotsAre m' (frame cfg m) L' := by
  have e2 : m'.reg 2 = mh.reg 2 := by
    rw [show m'.reg 2 = m'.reg (Fin.ofNat 32 2) from rfl, ZesuExec.Fn.Rotate.reg_at hm 2, h2]; rfl
  have e8 : m'.reg 8 = mh.reg 8 := by
    rw [show m'.reg 8 = m'.reg (Fin.ofNat 32 8) from rfl, ZesuExec.Fn.Rotate.reg_at hm 8, h8]; rfl
  obtain ⟨hc', hs', hout⟩ := stepRev hpre hcom hL hi2 (by rw [cfgE]; exact hk) hs (by rw [hlo, cfgE])
    (by rw [hhi, cfgE]) hm hr hw hso e2 e8
  exact ⟨hc', hs', slots_keep_frame (frame_keep_items hpre hout) hL' hsl⟩

/-- The byte loop's exit test `hi + 1 = end` (the end the byte after the swap's high element). -/
theorem rev_test {m mh : Machine} {lo hi e k : Nat} {x : Word} (hpre : Pre cfg m) (he : e + 1 ≤ len m) (hk : k < 104)
    (hhi : mh.reg (Fin.ofNat 32 hi) = ptr m + w (104 * e + k)) (hx : x = ip m (e + 1)) :
    ((Sym.ptr 1 1).eval (Rotate.envI lo hi mh) = x ↔ k + 1 = 104) := by
  have hb1 : (Rotate.envI lo hi mh).base 1 = mh.reg (Fin.ofNat 32 hi) := by
    simp [Rotate.envI, entryEnv, Env.base]
  rw [Sym.eval_ptr, hb1, hhi, hx, show BitVec.ofInt 64 1 = w 1 from rfl, add_w_add, ip]
  have hfit := pre_hfit hpre
  have : 104 * (e + 1) ≤ 104 * len m := Nat.mul_le_mul_left _ he
  constructor
  · intro h
    have := step_eq (p := ptr m) (x := ptr m + w (104 * e + k)) rfl
      (show ptr m + w (104 * e + k) + w 1 = ptr m + w (104 * (e + 1)) by rw [add_w_add]; exact h)
      (by simp only [cfgE] at hfit; omega) (by simp only [cfgE] at hfit; omega)
    omega
  · intro h; congr 2; omega

/-- The new byte pointer of a reversal loop. -/
theorem rev_ptr {mh : Machine} {lo hi r : Nat} {p : Word} {j : Nat} (hr : r = lo ∨ r = hi)
    (h : mh.reg (Fin.ofNat 32 r) = p + w j) :
    (Sym.ptr (if r = lo then 0 else 1) 1).eval (Rotate.envI lo hi mh) = p + w (j + 1) := by
  rcases hr with rfl | rfl
  · simp only [if_true, Sym.eval_ptr]
    rw [show (Rotate.envI r hi mh).base 0 = mh.reg (Fin.ofNat 32 r) by simp [Rotate.envI, entryEnv, Env.base], h,
      show BitVec.ofInt 64 1 = w 1 from rfl, add_w_add]
  · by_cases e : r = lo
    · subst e; simp only [if_true, Sym.eval_ptr]
      rw [show (Rotate.envI r r mh).base 0 = mh.reg (Fin.ofNat 32 r) by simp [Rotate.envI, entryEnv, Env.base], h,
        show BitVec.ofInt 64 1 = w 1 from rfl, add_w_add]
    · simp only [e, if_false, Sym.eval_ptr]
      rw [show (Rotate.envI lo r mh).base 1 = mh.reg (Fin.ofNat 32 r) by simp [Rotate.envI, entryEnv, Env.base], h,
        show BitVec.ofInt 64 1 = w 1 from rfl, add_w_add]

/-- An element address of the items (or one past them) as a number. -/
theorem ip_toNat' {m : Machine} (hpre : Pre cfg m) {e : Nat} (he : e ≤ len m) :
    (ptr m + w (104 * e + 0)).toNat = (ptr m).toNat + (104 * e + 0) := by
  have := pre_hfit hpre
  have : 104 * e ≤ 104 * len m := Nat.mul_le_mul_left _ he
  exact toNat_add_ofNat (by simp only [cfgE] at *; omega)

/-! ## The rotation's facts -/

/-- The facts of a rotation phase. -/
theorem ro_facts {m mh : Machine} {pc : Nat} {ph : Ip4} (hA : (ip4F pc ph).A m mh) :
    ∃ g D s a b c d k, Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧ LvOk m g D ∧ Ip4Ok m g D s ∧
      SlotsAre mh (frame cfg m) (Ip4.slots m g D s a b ph) ∧ ph.P m mh g D s a b c d k ∧
      RegsAre mh (pwBase m) ∧ RegsAre mh (Ip4.regs m g D s a b c d k ph) :=
  ip4F_iff.mp hA

/-- The rotation's common registers `rb`. -/
theorem rb_regs {m mh : Machine} {g D s a b c d k : Nat} {ph : Ip4}
    (hph : ph = .ro ∨ ph = .r1o ∨ ph = .r1i ∨ ph = .r2s ∨ ph = .r2o ∨ ph = .r2i ∨ ph = .r3s ∨ ph = .r3o ∨
      ph = .r3i ∨ ph = .rn)
    (hr : RegsAre mh (Ip4.regs m g D s a b c d k ph)) :
    mh.reg (Fin.ofNat 32 22) = w (a + b) ∧ mh.reg (Fin.ofNat 32 23) = w a ∧
      mh.reg (Fin.ofNat 32 24) = w c := by
  rcases hph with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨regsAre_get hr (by simp [Ip4.regs]), regsAre_get hr (by simp [Ip4.regs]),
      regsAre_get hr (by simp [Ip4.regs])⟩

/-- The budget of a rotation phase read off: `bRt` and the pair counters. -/
theorem bRt_of {m mh : Machine} {g D s a b c : Nat} {ph : Ip4} (hpre : Pre cfg m) (hlv : LvOk m g D)
    (hip : Ip4Ok m g D s) (hsl : SlotsAre mh (frame cfg m) (Ip4.slots m g D s a b ph))
    (hph : ph ≠ .ih ∧ ph ≠ .ij ∧ ph ≠ .ir ∧ ph ≠ .isw ∧ ph ≠ .rd0 ∧ ph ≠ .pd ∧ ph ≠ .pl)
    (hb : 2 * b < 2 ^ 26) (r24 : mh.reg (Fin.ofNat 32 24) = w c) (hc : c < 2 ^ 26) :
    bRt m mh = 2 ^ 56 * (31 - Nat.log2 (lS m D g)) + 2 ^ 20 + 2 ^ 28 * (2 * b - 2) +
      2 ^ 11 * (iE m D g - c) := by
  have hE := iE_le' hlv
  have hz := ip_sizes hpre hlv hip
  have hBR := bBR_of hsl hpre hlv hip
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hph
  have hs : ∀ p ∈ [(400, w (iE m D g)), (408, w (2 * b))], p ∈ Ip4.slots m g D s a b ph := by
    intro p hp; cases ph <;> simp_all [Ip4.slots]
  unfold bRt
  rw [hBR.1, sl_of hsl (hs (408, w (2 * b)) (by simp)) (by omega),
    sl_of hsl (hs (400, w (iE m D g)) (by simp)) (by omega), rg_of r24 (by omega)]

/-! ## `B10553+0x597c`: the rotation's start -/

theorem B10553.leaf_597c_0 : LeafGoal B10553.plan B10553.plan.cuts[269]! (B10553.plan.leaves addr% B10553 + 0x597c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ro_facts hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, hsI⟩ := hP
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hF := hrs.2.2
  obtain ⟨r22, r23, r24⟩ := rb_regs (Or.inl rfl) hr
  have r21 : mh.reg (Fin.ofNat 32 21) = w b := regsAre_get hr (by simp [Ip4.regs])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 21 (by decide), r21,
    w_shr1 (show b < 2 ^ 64 by omega), beq_iff_eq] at c1
  have hb2 : b / 2 = 0 := (w_eq_zero (by omega)).mp c1
  have hb1 : b = 1 := by omega
  have q := bRt_of hpre hlv hip hsl (by simp) (by omega) r24 (by omega)
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .r2s) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkr : ∀ r ∈ [9, 18, 19, 21, 22, 23, 24, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g11 : m'.reg (Fin.ofNat 32 11) = w (104 * (a + b)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.bin .mul (.var 22) (.var 27)).eval _ = _
    have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hb (by simp [pwBase])
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), v 27 (by decide), r22, r27, w_mul,
      Nat.mul_comm]
  have g25 : m'.reg (Fin.ofNat 32 25) = pm m := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 25]; show (Sym.init 0 416 8).eval _ = _
    exact slot_init hsl (by simp [Ip4.slots, ip4Base, lvSlots])
  have q' := bRt_of hpre hlv hip hsl' (by simp) (by omega) ((hkr 24 (by simp)).trans r24) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, a, b, c, d, k, hpre, he, hst.1, hlv, hip, hsl',
      ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, by rw [Rotate.rev_short _ hb2]; exact hsI.keep hst.2⟩, ?_, ?_⟩
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨q9, q18, q27, -⟩ := hb'
      exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27, trivial⟩
    · have r19 : mh.reg (Fin.ofNat 32 19) = ip m a := regsAre_get hr (by simp [Ip4.regs])
      simp only [Ip4.regs, RegsAre]
      exact ⟨g11, (hkr 19 (by simp)).trans r19, (hkr 21 (by simp)).trans r21, (hkr 22 (by simp)).trans r22,
        (hkr 23 (by simp)).trans r23, (hkr 24 (by simp)).trans r24, g25, trivial⟩
  · simp only [bI4, h2, h3]
    rw [q, q', rg_of ((hkr 22 (by simp)).trans r22) (by omega), rg_of ((hkr 23 (by simp)).trans r23) (by omega),
      rg_of ((hkr 24 (by simp)).trans r24) (by omega), rg_of r22 (by omega), rg_of r23 (by omega),
      rg_of r24 (by omega), sl_of hsl (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64)]
    omega

theorem B10553.leaf_597c_1 : LeafGoal B10553.plan B10553.plan.cuts[269]! (B10553.plan.leaves addr% B10553 + 0x597c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ro_facts hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, hsI⟩ := hP
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hF := hrs.2.2
  obtain ⟨r22, r23, r24⟩ := rb_regs (Or.inl rfl) hr
  have r19 : mh.reg (Fin.ofNat 32 19) = ip m a := regsAre_get hr (by simp [Ip4.regs])
  have r21 : mh.reg (Fin.ofNat 32 21) = w b := regsAre_get hr (by simp [Ip4.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hb (by simp [pwBase])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 21 (by decide), r21,
    w_shr1 (show b < 2 ^ 64 by omega), bne_iff_ne, ne_eq] at c1
  have hb2 : b / 2 ≠ 0 := fun h0 => c1 ((w_eq_zero (by omega)).mpr h0)
  have q := bRt_of hpre hlv hip hsl (by simp) (by omega) r24 (by omega)
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .r1o) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkr : ∀ r ∈ [9, 18, 19, 21, 22, 23, 24, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have s416 : (Sym.init 0 416 8).eval (envF cfg m mh) = pm m := slot_init hsl (by simp [Ip4.slots, ip4Base, lvSlots])
  have g10 : m'.reg (Fin.ofNat 32 10) = w (b / 2) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .srl (.var 21) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 21 (by decide), r21]
    exact w_shr1 (by omega)
  have g11 : m'.reg (Fin.ofNat 32 11) = w (104 * (a + b)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.bin .mul (.var 22) (.var 27)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), v 27 (by decide), r22, r27, w_mul,
      Nat.mul_comm]
  have g12 : m'.reg (Fin.ofNat 32 12) = w 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 12]; rfl
  have g13 : m'.reg (Fin.ofNat 32 13) = ip m (a + b - 1 - 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 13]
    show (Sym.bin .add (.init 0 416 8) (.bin .mul (.var 22) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, s416, v 22 (by decide), v 27 (by decide), r22, r27, pm, ip]
    rw [pm_mul _ (by omega), Nat.sub_zero]
  have g14 : m'.reg (Fin.ofNat 32 14) = ip m (a + 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 14]; show (Sym.var 19).eval _ = _
    rw [Sym.eval_var, v 19 (by decide), r19, Nat.add_zero]
  have g25 : m'.reg (Fin.ofNat 32 25) = pm m := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 25]; exact s416
  have q' := bRt_of hpre hlv hip hsl' (by simp) (by omega) ((hkr 24 (by simp)).trans r24) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, a, b, c, 0, k, hpre, he, hst.1, hlv, hip, hsl',
      ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, by rw [Rotate.revAt_zero]; exact hsI.keep hst.2, by omega⟩, ?_, ?_⟩
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨q9, q18, q27, -⟩ := hb'
      exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27, trivial⟩
    · simp only [Ip4.regs, RegsAre, List.cons_append, List.nil_append]
      exact ⟨g10, g11, g12, g13, g14, (hkr 19 (by simp)).trans r19, (hkr 21 (by simp)).trans r21,
        (hkr 22 (by simp)).trans r22, (hkr 23 (by simp)).trans r23, (hkr 24 (by simp)).trans r24, g25, trivial⟩
  · simp only [bI4, h2, h3]
    rw [q, q', rg_of ((hkr 22 (by simp)).trans r22) (by omega), rg_of ((hkr 23 (by simp)).trans r23) (by omega),
      rg_of ((hkr 24 (by simp)).trans r24) (by omega), rg_of r22 (by omega), rg_of r23 (by omega),
      rg_of r24 (by omega), rg_of g10 (by omega), rg_of g12 (by omega),
      sl_of hsl (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64)]
    omega

/-! ## The first reversal -/

theorem B10553.leaf_59a0_0 : LeafGoal B10553.plan B10553.plan.cuts[270]! (B10553.plan.leaves addr% B10553 + 0x59a0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ro_facts hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, hsI, hd2⟩ := hP
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hF := hrs.2.2
  obtain ⟨r22, r23, r24⟩ := rb_regs (Or.inr (Or.inl rfl)) hr
  have r11 : mh.reg (Fin.ofNat 32 11) = w (104 * (a + b)) := regsAre_get hr (by simp [Ip4.regs])
  have r12 : mh.reg (Fin.ofNat 32 12) = w d := regsAre_get hr (by simp [Ip4.regs])
  have r13 : mh.reg (Fin.ofNat 32 13) = ip m (a + b - 1 - d) := regsAre_get hr (by simp [Ip4.regs])
  have r14 : mh.reg (Fin.ofNat 32 14) = ip m (a + d) := regsAre_get hr (by simp [Ip4.regs])
  have r9 : mh.reg (Fin.ofNat 32 9) = ptr m + w 0 := regsAre_get hb (by simp [pwBase])
  have r18 : mh.reg (Fin.ofNat 32 18) = w (2 ^ 64 - 104) := regsAre_get hb (by simp [pwBase])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := bRt_of hpre hlv hip hsl (by simp) (by omega) r24 (by omega)
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .r1i) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkr : ∀ r ∈ [9, 10, 11, 12, 13, 14, 18, 19, 21, 22, 23, 24, 25, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g15 : m'.reg (Fin.ofNat 32 15) = ip m (a + b - d) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 15]
    show (Sym.bin .add (.var 9) (.bin .add (.var 11) (.bin .mul (.var 12) (.var 18)))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 11 (by decide), v 12 (by decide),
      v 18 (by decide), r9, r11, r12, r18, ip]
    rw [show ptr m + w 0 = ptr m by simp, ip_back _ (by omega) (by omega)]
  have g16 : m'.reg (Fin.ofNat 32 16) = ptr m + w (104 * (a + d) + 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 16]; show (Sym.var 14).eval _ = _
    rw [Sym.eval_var, v 14 (by decide), r14, ip, Nat.add_zero]
  have g17 : m'.reg (Fin.ofNat 32 17) = ptr m + w (104 * (a + b - 1 - d) + 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 17]; show (Sym.var 13).eval _ = _
    rw [Sym.eval_var, v 13 (by decide), r13, ip, Nat.add_zero]
  have q' := bRt_of hpre hlv hip hsl' (by simp) (by omega) ((hkr 24 (by simp)).trans r24) (by omega)
  have hR' : RegsAre m' (pwBase m ++ Ip4.regs m g D s a b c d 0 .r1i) := by
    have := hr
    have hb' := hb
    simp only [pwBase, Ip4.regs, RegsAre, List.cons_append, List.nil_append] at this hb' ⊢
    obtain ⟨q9, q18, q27, -⟩ := hb'
    obtain ⟨q10, q11, q12, q13, q14, q19, q21, q22, q23, q24, q25, -⟩ := this
    exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27,
      (hkr 10 (by simp)).trans q10, (hkr 11 (by simp)).trans q11, (hkr 12 (by simp)).trans q12,
      (hkr 13 (by simp)).trans q13, (hkr 14 (by simp)).trans q14, (hkr 19 (by simp)).trans q19,
      (hkr 21 (by simp)).trans q21, (hkr 22 (by simp)).trans q22, (hkr 23 (by simp)).trans q23,
      (hkr 24 (by simp)).trans q24, (hkr 25 (by simp)).trans q25, g15, g16, g17, trivial⟩
  rw [regsAre_append] at hR'
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ip4F_iff.mpr ⟨g, D, s, a, b, c, d, 0, hpre, he, hst.1, hlv, hip, hsl',
      ⟨Gs, Gi, ⟨hrs, hb0, hbl, hnb, habc, hcE⟩, hsI.keep hst.2, hd2, by decide⟩, hR'.1, hR'.2⟩
  · simp only [bI4, h2, h3]
    have r10 : mh.reg (Fin.ofNat 32 10) = w (b / 2) := regsAre_get hr (by simp [Ip4.regs])
    have t : rg m' 15 - rg m' 17 = 104 := by
      unfold rg; rw [g15, g17, ipk_toNat hpre (e := a + b - 1 - d) (by omega) (by decide)]
      rw [show ip m (a + b - d) = ptr m + w (104 * (a + b - d) + 0) by simp [ip],
        ip_toNat' hpre (e := a + b - d) (by omega)]
      omega
    rw [q, q', t, rg_of ((hkr 22 (by simp)).trans r22) (by omega), rg_of ((hkr 23 (by simp)).trans r23) (by omega),
      rg_of ((hkr 24 (by simp)).trans r24) (by omega), rg_of r22 (by omega), rg_of r23 (by omega),
      rg_of r24 (by omega), rg_of ((hkr 10 (by simp)).trans r10) (by omega),
      rg_of ((hkr 12 (by simp)).trans r12) (by omega), rg_of r10 (by omega), rg_of r12 (by omega)]
    omega

end ZesuExec.Fn.SortBlock.C10553
