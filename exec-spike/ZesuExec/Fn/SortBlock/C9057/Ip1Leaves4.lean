import ZesuExec.Fn.SortBlock.C9057.Ip1Leaves3
import ZesuExec.Fn.SortBlock.C9057.IpPlForms

/-!
# `sort.block.block__anon_9057`: the pull loop's search leaves (S28, P2; plan 303–309)

`pull[0]`'s first count (`B9057+0x35d4` → `B9057+0x36a0`), a count done (`B9057+0x362c`), the frame copy
of `items[find - a - 1]` (`B9057+0x36a0`) and `findFirstBackward` (`B9057+0x36f0` … `B9057+0x37ac`), as
`C10553/Ip1LeavesB.lean` with this copy's registers. The comparator gets the item in `a0` and the
frame copy (offset 12808) in `a1` (`callX_pre`, `callX_post`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR w_ult w_add)

set_option maxRecDepth 8000

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

/-! ## The comparator on an item (`a0`) and the frame copy at 12808 (`a1`) -/

section
variable {m mh m'' : Machine}

theorem vcqN (h : Pre cfg m) {j : Nat} (hj : j ≤ 24) :
    (frame cfg m + w 12808 + w j).toNat = (low cfg m).toNat + 448 + 12808 + j := by
  rw [add_w_add, frame_low h, add_w_add, lowN h (by rw [cfg_stack]; omega)]; omega

theorem vcq_field (h : Pre cfg m) {G : Nat → Nat → Byte} {x : Nat} (hv : VCq m mh G x) :
    AeLessThan.FieldOk mh (frame cfg m + w 12808) := by
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  refine ⟨?_, fun j hj => ?_⟩
  · rw [show (frame cfg m + w 12808 + AeLessThan.w AeLessThan.off) = frame cfg m + w 12808 + w 4 from rfl,
      vcqN h (by decide)]
    simp only [Machine.readable, Machine.inRange, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    right
    rw [cfg_stack] at hl hlo
    simp only [AeLessThan.klen, Layout.ramLo, Layout.ramHi] at *
    omega
  · rw [add_w_add]
    have := slice_some hv (q := 4 + j) (by simp only [AeLessThan.off, AeLessThan.klen, cfgE] at *; omega)
    simpa [AeLessThan.off] using this

/-- The comparator's `Pre` on item `e` (`a0`) and the frame copy at 12808 (`a1`). -/
theorem callX_pre (h : Pre cfg m) (hc : Common cfg m mh) {G : Nat → Nat → Byte} {e x : Nat}
    (hI : SliceIs cfg.E (len m) (ptr m) mh G) (he : e < len m) (hv : VCq m mh G x)
    (ha0 : mh.reg 10 = ptr m + w (cfg.E * e)) (ha1 : mh.reg 11 = frame cfg m + w 12808)
    (hra : RetAligned mh) : AeLessThan.PreAt imageC mh ∧ Ctx := by
  refine ⟨?_, h.ctx⟩
  have hfr := lt_frame h hc
  obtain ⟨hl, hf, hlo, hhi, hal⟩ := pre_stack h
  have hsp : mh.reg 2 = low cfg m + w 448 := hc.2.1.trans (frame_low h)
  have hsN := lowN h (j := 448) (by decide)
  have hfN := lowN h (j := 240) (by decide)
  have hd := items_stack h
  have r1 := vcqN h (j := AeLessThan.off) (by decide)
  have r0 := itemN h he (j := AeLessThan.off) (by decide)
  have hlt : cfg.E * e + 24 ≤ cfg.E * len m := by simp only [cfgE] at *; omega
  rw [cfg_stack] at hl hlo hd
  have e2 : (mh.reg 2).toNat = (low cfg m).toNat + 448 := by rw [hsp, hsN]
  refine ⟨hc.1, ⟨?_, ?_, ?_, fun j hj => ?_⟩, hra, ha0 ▸ field_ok h hI he, ha1 ▸ vcq_field h hv, ?_, ?_, ?_⟩
  · simp only [Layout.ramLo, Layout.ramHi, AeLessThan.fs] at hlo hhi ⊢; omega
  · simp only [Layout.ramLo, Layout.ramHi, AeLessThan.fs] at hlo hhi ⊢; omega
  · simp only [Layout.ramLo, Layout.ramHi, AeLessThan.fs] at hlo hhi ⊢; omega
  · show (mh.mem (AeLessThan.frame mh + w j)).isSome = true
    rw [hfr, add_w_add]
    exact hc.2.2.2.2.1 _ (by simp only [AeLessThan.fs] at hj; simp only [cfg_stack]; omega)
  · unfold Disjoint; dsimp only; rw [ha0, ha1, r1, add_w_add, r0]
    simp only [AeLessThan.off, AeLessThan.klen, cfgE] at *
    omega
  · unfold Disjoint; dsimp only; rw [ha0, add_w_add, r0, hfr, hfN]
    simp only [AeLessThan.off, AeLessThan.klen, AeLessThan.fs, cfgE] at *
    omega
  · unfold Disjoint; dsimp only; rw [ha1, r1, hfr, hfN]
    simp only [AeLessThan.off, AeLessThan.klen, AeLessThan.fs, cfgE] at *
    omega

/-- After the comparator on item `e` (`a0`) and the frame copy at 12808 (`a1`). -/
theorem callX_post (h : Pre cfg m) (hc : Common cfg m mh) {G : Nat → Nat → Byte} {e x : Nat}
    (hI : SliceIs cfg.E (len m) (ptr m) mh G) (he : e < len m) (hv : VCq m mh G x)
    (ha0 : mh.reg 10 = ptr m + w (cfg.E * e)) (ha1 : mh.reg 11 = frame cfg m + w 12808)
    (hp : AeLessThan.Post mh m'' ∧ Fn.Preserved mh m'') :
    Common cfg m m'' ∧ m''.reg 10 = AeLessThan.res (ltR G e x) ∧
      m''.pc = (mh.reg 1 &&& ~~~(1 : Word)) ∧ (∀ i ∈ calleeSaved, m''.reg i = mh.reg i) ∧
      (∀ j < cfg.fs, m''.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) ∧
      ∀ e < len m, ∀ o < cfg.E, m''.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)) := by
  obtain ⟨⟨⟨hpc, hcs⟩, hso, h10⟩, hpr⟩ := hp
  have hfr := lt_frame h hc
  have hfN := lowN h (j := 240) (by decide)
  have hR : ∀ a, InRange (AeLessThan.frame mh) AeLessThan.fs a →
      InRange (low cfg m) (cfg.stack - cfg.fs) a := fun a ha => by
    rw [hfr] at ha; unfold InRange at *; rw [hfN] at ha
    simp only [AeLessThan.fs, cfg_stack, cfg_fs] at *; omega
  have hmono : ∀ a, InRange (low cfg m) (cfg.stack - cfg.fs) a → InRange (low cfg m) cfg.stack a :=
    fun a ha => by unfold InRange at *; omega
  have hframe : ∀ j < cfg.fs, m''.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
    intro j hj
    refine hso _ fun hr => ?_
    have hj' : j < 13104 := by rw [cfg_fs] at hj; exact hj
    rw [hfr] at hr; unfold InRange at hr
    rw [hfN, frame_low h, add_w_add, lowN h (j := 448 + j) (by rw [cfg_stack]; omega)] at hr
    simp only [AeLessThan.fs] at hr; omega
  refine ⟨common_call h hc hR hso hpr (hcs 2 (by decide)) (hcs 8 (by decide)), ?_, hpc, hcs,
    hframe, fun e he o ho => hso _ fun ha =>
      items_not_stack h (in_items h he ho) (hmono _ (hR _ ha))⟩
  rw [h10, ha0, ha1, key_at hI he]
  have k2 := key_at hv (e := 0) (by decide)
  rw [show frame cfg m + w 12808 + w (cfg.E * 0) = frame cfg m + w 12808 by simp] at k2
  rw [k2]; rfl

theorem vcq_keep {m' : Machine} {G : Nat → Nat → Byte} {x : Nat}
    (hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) (hv : VCq m mh G x) :
    VCq m m' G x :=
  hv.keep fun e he o ho => by
    rw [add_w_add]; exact hk _ (by simp only [cfg_fs, cfgE] at *; omega)

end

theorem ltR_self (G : Nat → Nat → Byte) (x : Nat) : ltR G x x = false := by
  simp only [ltR, ltBy]; exact MergeInPlace.lexLt_irrefl _

theorem iF_lt {m : Machine} {g D s : Nat} (hlv : LvOk m g D) (hL : 512 ≤ lS m D g) (hs : IsSqrt (lS m D g) s)
    (hl : len m < 2 ^ 28) : iF m D g s < 2 ^ 16 := by
  have h21 := sqrt_ge hs hL
  have hd := div_sqrt_le hs (by omega)
  have hb := C10553.lS_bounds hlv
  have hss : s < 2 ^ 14 := by
    rcases Nat.lt_or_ge s (2 ^ 14) with h | h
    · exact h
    · have := Nat.mul_le_mul h h; have := hs.1; omega
  simp only [iF, ipFind, ipBuf]; split <;> omega

/-! ## `findFirstBackward` -/

/-- `pull[0].count` (slot 184) read off the pull loop's slots. -/
theorem u184 {m mh : Machine} {g D s a : Nat} {ph : P3} (hs : SlotsAre mh (frame cfg m) (P3.slots m g D s a ph))
    (hF : iF m D g s < 2 ^ 64) : MergeInPlace.u64 mh (frame cfg m) 184 = iF m D g s := by
  rw [MergeInPlace.u64_frame (v := w (iF m D g s)) (hs.get (by cases ph <;> simp [P3.slots, i3L]))]
  simp only [w, BitVec.toNat_ofNat]; omega

/-- The facts of a search phase. -/
theorem pl_facts {pc : Nat} {ph : P3} {m mh : Machine} (hA : (i4F pc ph).A m mh) :
    ∃ g D s a, Pre cfg m ∧ LvOk m g D ∧ 512 ≤ lS m D g ∧ IsSqrt (lS m D g) s ∧ 1 ≤ a ∧ a < iF m D g s ∧
      iF m D g s ≤ lS m D g ∧ lS m D g < len m ∧ len m < 2 ^ 28 ∧ iF m D g s < 2 ^ 16 := by
  obtain ⟨g, D, s, a, hpre, -, -, hlv, hL, -⟩ := i4F_iff.mp hA
  have hl28 := lvLen hpre
  cases ph <;> obtain ⟨hL5, hsq, ha1, haF⟩ := hL <;>
    exact ⟨g, D, s, a, hpre, hlv, hL5, hsq, ha1, by omega, ipFind_le hsq hL5, (C10553.lS_bounds hlv).2, hl28,
      iF_lt hlv hL5 hsq hl28⟩

theorem B9057.leaf_36f0_0 : LeafGoal B9057.plan B9057.plan.cuts[306]! (B9057.plan.leaves addr% B9057 + 0x36f0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i4F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hF16 := iF_lt hlv hL5 hsq (lvLen hpre)
  have hl28 := lvLen hpre
  have hB := bI1_112 hsl (by simp [P3.slots, i3L, i3P, i3D, i1B]) hlv hl28
  have hr' := hr
  simp only [P3.regs, RegsAre] at hr'
  obtain ⟨g9, g18, g19, g20, g21, g23, g24, g27, -⟩ := hr'
  have v := envF_vars cfg m mh
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 21 (by decide), v 18 (by decide),
    v 9 (by decide), g21, g18, g9] at hc0
  rw [w_sub' (by omega) (by omega), w_ult (by omega) (by omega)] at hc0
  have haF1 : a + 1 = iF m D g s := by simp at hc0; omega
  refine ⟨by simp, by dsimp only; unfold bPl; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hsl' := SlotsAre.same hall hsl
  have hkr := ip_regs_keep hm' (l := [(9, w 1), (20, w a), (23, w (iF m D g s - 1)), (24, pmk m 24),
    (27, ptr m)]) (by rfl) ⟨g9, g20, g23, g24, g27, trivial⟩
  have g21' : m'.reg (Fin.ofNat 32 21) = w (iF m D g s - a - 1) := by
    rd hm' 21
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 18 (by decide), v 9 (by decide), g18, g9]
    rw [w_sub' (by omega) (by omega)]; try (congr 1; omega)
  obtain ⟨G1, hi, hs, hv⟩ := hP
  exit_intro
  all_goals dsimp only
  · exact he
  · obtain ⟨k9, k20, k23, k24, k27, -⟩ := hkr
    exact i4F_iff.mpr ⟨g, D, s, a, hpre, he, hst.1, hlv, ⟨hL5, hsq, ha1, haF⟩, hsl',
      ⟨G1, hi, hs.keep fun _ _ _ _ => hall _, hv.keep fun _ _ _ _ => hall _⟩,
      ⟨k9, k20, g21', k23, k24, k27, trivial⟩⟩
  · unfold bPl
    rw [bI1_112 hsl' (by simp [P3.slots, i3L, i3P, i3D, i1B]) hlv hl28, hB, rN1_w hkr.2.1 (by omega),
      rN1_w g20 (by omega), u184 hsl' (by omega), u184 hsl (by omega)]
    omega

theorem B9057.leaf_36f0_1 : LeafGoal B9057.plan B9057.plan.cuts[306]! (B9057.plan.leaves addr% B9057 + 0x36f0)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i4F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hF16 := iF_lt hlv hL5 hsq (lvLen hpre)
  have hl28 := lvLen hpre
  have hLn := (C10553.lS_bounds hlv).2
  have hFL : iF m D g s ≤ lS m D g := ipFind_le hsq hL5
  have hB := bI1_112 hsl (by simp [P3.slots, i3L, i3P, i3D, i1B]) hlv hl28
  have hr' := hr
  simp only [P3.regs, RegsAre] at hr'
  obtain ⟨g9, g18, g19, g20, g21, g23, g24, g27, -⟩ := hr'
  have v := envF_vars cfg m mh
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 21 (by decide), v 18 (by decide),
    v 9 (by decide), g21, g18, g9] at hc0
  rw [w_sub' (by omega) (by omega), w_ult (by omega) (by omega)] at hc0
  have haF1 : a + 1 < iF m D g s := by simp at hc0; omega
  obtain ⟨G1, hi, hs, hv⟩ := hP
  refine ⟨by simp, by dsimp only; unfold bPl; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs' : SliceIs cfg.E (len m) (ptr m) m' G1 := hs.keep fun _ _ _ _ => hall _
  have hv' : VCq m m' G1 (iF m D g s - a - 1) := hv.keep fun _ _ _ _ => hall _
  have hsl' := SlotsAre.same hall hsl
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B9057 + 0x3714 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g11 : m'.reg 11 = frame cfg m + w 12808 := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl]
    rd hm' 11; simp [Sym.eval, envF, entryEnv, Env.base]
  have g18' : m'.reg (Fin.ofNat 32 18) = w (iF m D g s - a - 1) := by
    rd hm' 18
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 18 (by decide), v 9 (by decide), g18, g9]
    rw [w_sub' (by omega) (by omega)]; try (congr 1; omega)
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (iF m D g s - a - 2)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl]
    rd hm' 10
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 24 (by decide), v 18 (by decide),
      v 9 (by decide), g24, g18, g9]
    rw [w_sub' (by omega) (by omega), ix24_eval, w24n (by omega), ip_pmk (by omega) (by omega)]
    rw [show iF m D g s - a - 1 - 1 = iF m D g s - a - 2 by omega]
  have hkr := ip_regs_keep hm' (l := [(9, w 1), (19, w 1), (20, w a), (21, w 0), (23, w (iF m D g s - 1)),
    (24, pmk m 24), (27, ptr m)]) (by rfl) ⟨g9, g19, g20, g21, g23, g24, g27, trivial⟩
  have hR' : RegsAre m' (P3.regs m g D s a .pr) := by
    obtain ⟨k9, k19, k20, k21, k23, k24, k27, -⟩ := hkr
    exact ⟨k9, g18', k19, k20, k21, k23, k24, k27, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callX_pre (e := iF m D g s - a - 2) hpre hst.1 hs' (by omega) hv' g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := callX_post (e := iF m D g s - a - 2) hpre hst.1 hs' (by omega) hv' g10 g11 hpost
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x3714 := by rw [hq'.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' := slots_keepF hq'.2.2.2.2.1 (by rfl) hsl'
  all_goals have hR'' : RegsAre m'' (P3.regs m g D s a .pr) := regs_saved hq'.2.2.2.1 (by rfl) hR'
  · exact hpc''
  · exact i4F_iff.mpr ⟨g, D, s, a, hpre, hpc'', hq'.1, hlv, ⟨hL5, hsq, ha1, haF1⟩, hS'',
      ⟨G1, hi, hs'.keep hq'.2.2.2.2.2, vcq_keep hq'.2.2.2.2.1 hv', hq'.2.1⟩, hR''⟩
  · obtain ⟨-, -, -, q20, -⟩ := hR''
    unfold bPl; simp only [ltC, AeLessThan.bound]
    rw [bI1_112 hS'' (by simp [P3.slots, i3L, i3P, i3D, i1B]) hlv hl28, hB, rN1_w q20 (by omega),
      rN1_w g20 (by omega), u184 hS'' (by omega), u184 hsl (by omega)]
    omega

/-- At `B9057+0x3714` the comparison `lt(items[find - a - 2], value)` returned true. -/
theorem pr_res {pc : Nat} {m mh : Machine} (hA : (i4F pc .pr).A m mh) : mh.reg 10 = 1 := by
  obtain ⟨g, D, s, a, hpre, -, -, hlv, hL, -, hP, -⟩ := i4F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hFL : iF m D g s ≤ lS m D g := ipFind_le hsq hL5
  obtain ⟨G1, hi, -, -, h10⟩ := hP
  rw [h10, ip_strict hpre hlv hi (by omega) (by omega)]; rfl

/-- At `B9057+0x37ac` the comparison `lt(items[find - a - 1], value)` returned false. -/
theorem pq_res {pc : Nat} {m mh : Machine} (hA : (i4F pc .pq).A m mh) : mh.reg 10 = 0 := by
  obtain ⟨g, D, s, a, hpre, -, -, hlv, hL, -, hP, -⟩ := i4F_iff.mp hA
  obtain ⟨G1, hi, -, -, h10⟩ := hP
  rw [h10, ltR_self]; rfl

theorem B9057.leaf_3714_1 : LeafGoal B9057.plan B9057.plan.cuts[307]! (B9057.plan.leaves addr% B9057 + 0x3714)[1]! := by
  -- infeasible (distinct keys)
  leaf_intro
  intro m mh hA hc
  have h10 := pr_res hA
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, Sym.eval_bin, BinOp.eval,
    envF_vars cfg m mh 10 (by decide)] at hc0
  rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10] at hc0
  exact absurd hc0 (by decide)

theorem B9057.leaf_3714_2 : LeafGoal B9057.plan B9057.plan.cuts[307]! (B9057.plan.leaves addr% B9057 + 0x3714)[2]! := by
  -- infeasible (distinct keys)
  leaf_intro
  intro m mh hA hc
  have h10 := pr_res hA
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, Sym.eval_bin, BinOp.eval,
    envF_vars cfg m mh 10 (by decide)] at hc0
  rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10] at hc0
  exact absurd hc0 (by decide)

theorem B9057.leaf_3714_0 : LeafGoal B9057.plan B9057.plan.cuts[307]! (B9057.plan.leaves addr% B9057 + 0x3714)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i4F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hF16 := iF_lt hlv hL5 hsq (lvLen hpre)
  have hl28 := lvLen hpre
  have hB := bI1_112 hsl (by simp [P3.slots, i3L, i3P, i3D, i1B]) hlv hl28
  have hr' := hr
  simp only [P3.regs, RegsAre] at hr'
  obtain ⟨g9, g18, g19, g20, g21, g23, g24, g27, -⟩ := hr'
  have v := envF_vars cfg m mh
  refine ⟨by simp, by dsimp only; unfold bPl; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hsl' := SlotsAre.same hall hsl
  have hkr := ip_regs_keep hm' (l := [(9, w 1), (20, w a), (23, w (iF m D g s - 1)), (24, pmk m 24),
    (27, ptr m)]) (by rfl) ⟨g9, g20, g23, g24, g27, trivial⟩
  have g21' : m'.reg (Fin.ofNat 32 21) = w (iF m D g s - a - 1) := by
    rd hm' 21; simp only [Sym.eval_var, v 18 (by decide), g18]
  obtain ⟨G1, hi, hs, hv, -⟩ := hP
  exit_intro
  all_goals dsimp only
  · exact he
  · obtain ⟨k9, k20, k23, k24, k27, -⟩ := hkr
    exact i4F_iff.mpr ⟨g, D, s, a, hpre, he, hst.1, hlv, ⟨hL5, hsq, ha1, by omega⟩, hsl',
      ⟨G1, hi, hs.keep fun _ _ _ _ => hall _, hv.keep fun _ _ _ _ => hall _⟩,
      ⟨k9, k20, g21', k23, k24, k27, trivial⟩⟩
  · unfold bPl
    rw [bI1_112 hsl' (by simp [P3.slots, i3L, i3P, i3D, i1B]) hlv hl28, hB, rN1_w hkr.2.1 (by omega),
      rN1_w g20 (by omega), u184 hsl' (by omega), u184 hsl (by omega)]
    omega

theorem B9057.leaf_377c_0 : LeafGoal B9057.plan B9057.plan.cuts[308]! (B9057.plan.leaves addr% B9057 + 0x377c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i4F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hF16 := iF_lt hlv hL5 hsq (lvLen hpre)
  have hl28 := lvLen hpre
  have hLn := (C10553.lS_bounds hlv).2
  have hFL : iF m D g s ≤ lS m D g := ipFind_le hsq hL5
  have hB := bI1_112 hsl (by simp [P3.slots, i3L, i3P, i3D, i1B]) hlv hl28
  have hr' := hr
  simp only [P3.regs, RegsAre] at hr'
  obtain ⟨g9, g20, g21, g23, g24, g27, -⟩ := hr'
  have v := envF_vars cfg m mh
  obtain ⟨G1, hi, hs, hv⟩ := hP
  refine ⟨by simp, by dsimp only; unfold bPl; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs' : SliceIs cfg.E (len m) (ptr m) m' G1 := hs.keep fun _ _ _ _ => hall _
  have hv' : VCq m m' G1 (iF m D g s - a - 1) := hv.keep fun _ _ _ _ => hall _
  have hsl' := SlotsAre.same hall hsl
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B9057 + 0x37ac := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g11 : m'.reg 11 = frame cfg m + w 12808 := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl]
    rd hm' 11; simp [Sym.eval, envF, entryEnv, Env.base]
  have g18' : m'.reg (Fin.ofNat 32 18) = w 0 := by
    rd hm' 18
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 9 (by decide), g9]
    rfl
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (iF m D g s - a - 1)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl]
    rd hm' 10
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 27 (by decide), v 21 (by decide),
      v 9 (by decide), g27, g21, g9, ix24_eval]
    rw [show (w 1 >>> ((BitVec.ofNat 64 1).toNat % 64)) = w 0 from rfl, w24n (by omega)]
    rw [show (w 0).toNat = 0 from rfl, Nat.mul_zero, BitVec.add_assoc, w_add, Nat.add_zero, cfgE]
  have hkr := ip_regs_keep hm' (l := [(9, w 1), (20, w a), (21, w (iF m D g s - a - 1)),
    (23, w (iF m D g s - 1)), (24, pmk m 24), (27, ptr m)]) (by rfl) ⟨g9, g20, g21, g23, g24, g27, trivial⟩
  have hR' : RegsAre m' (P3.regs m g D s a .pq) := by
    obtain ⟨k9, k20, k21, k23, k24, k27, -⟩ := hkr
    exact ⟨k9, g18', k20, k21, k23, k24, k27, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callX_pre (e := iF m D g s - a - 1) hpre hst.1 hs' (by omega) hv' g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := callX_post (e := iF m D g s - a - 1) hpre hst.1 hs' (by omega) hv' g10 g11 hpost
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x37ac := by rw [hq'.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' := slots_keepF hq'.2.2.2.2.1 (by rfl) hsl'
  all_goals have hR'' : RegsAre m'' (P3.regs m g D s a .pq) := regs_saved hq'.2.2.2.1 (by rfl) hR'
  · exact hpc''
  · exact i4F_iff.mpr ⟨g, D, s, a, hpre, hpc'', hq'.1, hlv, ⟨hL5, hsq, ha1, haF⟩, hS'',
      ⟨G1, hi, hs'.keep hq'.2.2.2.2.2, vcq_keep hq'.2.2.2.2.1 hv', hq'.2.1⟩, hR''⟩
  · obtain ⟨-, -, q20, -⟩ := hR''
    unfold bPl; simp only [ltC, AeLessThan.bound]
    rw [bI1_112 hS'' (by simp [P3.slots, i3L, i3P, i3D, i1B]) hlv hl28, hB, rN1_w q20 (by omega),
      rN1_w g20 (by omega), u184 hS'' (by omega), u184 hsl (by omega)]
    omega

theorem B9057.leaf_37ac_0 : LeafGoal B9057.plan B9057.plan.cuts[309]! (B9057.plan.leaves addr% B9057 + 0x37ac)[0]! := by
  -- infeasible (arithmetic): `sz = 1 / 2 = 0`
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i4F_iff.mp hA
  simp only [P3.regs, RegsAre] at hr
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, envF_vars cfg m mh 18 (by decide), hr.2.1] at hc0
  exact absurd hc0 (by decide)

theorem B9057.leaf_37ac_2 : LeafGoal B9057.plan B9057.plan.cuts[309]! (B9057.plan.leaves addr% B9057 + 0x37ac)[2]! := by
  -- infeasible (arithmetic): the rotation amount `from - index - count` is zero (`< 2`)
  leaf_intro
  intro m mh hA hc
  have h10 := pq_res hA
  obtain ⟨g, D, s, a, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i4F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hF16 := iF_lt hlv hL5 hsq (lvLen hpre)
  simp only [P3.regs, RegsAre] at hr
  obtain ⟨g9, g18, g20, g21, g23, g24, g27, -⟩ := hr
  have v := envF_vars cfg m mh
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide),
    v 9 (by decide), v 18 (by decide), v 20 (by decide), v 21 (by decide), v 23 (by decide),
    g9, g18, g20, g21, g23] at hc1
  rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10] at hc1
  rw [show ((0 : Word) <<< ((BitVec.ofNat 64 63).toNat % 64)).sshiftRight ((BitVec.ofNat 64 63).toNat % 64) = 0
    from rfl, show ∀ x : Word, (0 : Word) &&& x = 0 from fun x => by simp,
    show ∀ x : Word, (0 : Word) + x = x from fun x => by simp,
    w_sub' (by omega) (by omega), w_sub' (by omega) (by omega),
    show (BitVec.ofNat 64 2 : Word) = w 2 from rfl, w_ult (by omega) (by omega)] at hc1
  simp at hc1; omega

/-! ## A count done (`B9057+0x362c`, `SPd`) -/

/-- The slots of `B9057+0x362c`, as appended. -/
theorem pd_slots {m mh : Machine} {g D s a : Nat} (hsl : SlotsAre mh (frame cfg m) (P3.slots m g D s a .pd)) :
    SlotsAre mh (frame cfg m) (((((i1B m g D ++ [(64, w (iB m D g s)), (72, w 0)]) ++ ipPull m g D s) ++
      [(88, w (b2e m g D s)), (96, w (b2s m g D s))]) ++
      [(80, w 1), (184, w (iF m D g s)), (192, frame cfg m + w 12680), (208, w (2 ^ 64 - a))]) ++
      [(216, w a), (200, w (iF m D g s - a - 1))]) := hsl

theorem B9057.leaf_362c_0 : LeafGoal B9057.plan B9057.plan.cuts[304]! (B9057.plan.leaves addr% B9057 + 0x362c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i4F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hF16 := iF_lt hlv hL5 hsq (lvLen hpre)
  have hl28 := lvLen hpre
  have hB := bI1_112 hsl (by simp [P3.slots, i3L, i3P, i3D, i1B]) hlv hl28
  have sl : ∀ {off : Nat} {x : Word}, (off, x) ∈ P3.slots m g D s a .pd →
      (Sym.init 0 off 8).eval (envF cfg m mh) = x := fun h => lvSlot hsl h
  have s216 := sl (off := 216) (x := w a) (by simp [P3.slots])
  have s200 := sl (off := 200) (x := w (iF m D g s - a - 1)) (by simp [P3.slots])
  have s184 := sl (off := 184) (x := w (iF m D g s)) (by simp [P3.slots, i3L])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s216, s184] at hc0
  rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add, w_beq (by omega) (by omega)] at hc0
  have haF' : a + 1 = iF m D g s := by simpa using hc0
  have u216 : MergeInPlace.u64 mh (frame cfg m) 216 = a := by
    rw [MergeInPlace.u64_frame (v := w a) (hsl.get (by simp [P3.slots]))]; simp only [w, BitVec.toNat_ofNat]; omega
  refine ⟨by simp, by dsimp only; unfold bPd; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl0 := pd_slots hsl
  have hpl : SlotsAre m' (frame cfg m) (ipPull m g D s) := by
    have hq : SlotsAre mh (frame cfg m) (ipPull m g D s) := hsl0.left.left.left.right
    unfold ipPull at hq ⊢
    refine ⟨lvU64Val hm' (by decide) rfl (by decide) ?_, lvSlotsKeep hm' (by decide) (by rfl) hq.2⟩
    simp only [Sym.eval_bin, BinOp.eval, s200, s216, w_add]; rw [show iF m D g s - a - 1 + a = iF m D g s - 1 by omega]
  have hsl' : SlotsAre m' (frame cfg m) (P2.slots m g D s 0 .pn) :=
    SlotsAre.append (SlotsAre.append (SlotsAre.append
      (lvSlotsKeep hm' (by decide) (by rfl) hsl0.left.left.left.left) hpl)
      (lvSlotsKeep hm' (by decide) (by rfl) hsl0.left.left.right))
      ⟨lvU64Keep hm' (by decide) rfl hsl0.left.right.1, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_iff.mpr ⟨g, D, s, 0, hpre, he, hst.1, hlv, ⟨hL5, hsq, by omega⟩, hsl', lvItems_keep hst.2 hP, ?_, ?_, trivial⟩
    · rd hm' 24; exact sl (by simp [P3.slots, i3L, i3P, i3D, i1B, Lv.slots, lvBase])
    · rd hm' 27; exact sl (by simp [P3.slots, i3L, i3P, i3D, i1B, Lv.slots, lvBase])
  · have u80 : MergeInPlace.u64 m' (frame cfg m) 80 = 1 := by
      rw [MergeInPlace.u64_frame (v := w (1 - 0)) (hsl'.get (by simp [P2.slots]))]; rfl
    unfold bPd bPn
    rw [bI1_112 hsl' (by simp [P2.slots, i3P, i3D, i1B]) hlv hl28, hB, u80, u184 hsl (by omega), u216]
    omega

/-! ## The pull loop's element copy (`B9057+0x36a0`, `SEj`): the infeasible arms -/

theorem pe_to {pc : Nat} {m mh : Machine} (hA : (i4F pc .pe).A m mh) :
    ∃ F a, 1 ≤ a ∧ a < F ∧ F < 2 ^ 16 ∧ (Sym.init 0 12688 8).eval (envEj m mh) = w 0 ∧
      mh.reg (Fin.ofNat 32 20) = w a ∧ mh.reg (Fin.ofNat 32 23) = w (F - 1) := by
  obtain ⟨g, D, s, a, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i4F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hF16 := iF_lt hlv hL5 hsq (lvLen hpre)
  simp only [P3.regs, RegsAre] at hr
  refine ⟨iF m D g s, a, ha1, haF, hF16, C10553.init_frame (fun _ => by simp [envEj, entryEnv, Env.byte0, Env.base])
    (hsl.get (by simp [P3.slots, i3L, i3P, i3D, ipPull])), hr.2.2.2.1, hr.2.2.2.2.1⟩

theorem B9057.leaf_36a0_0 : LeafGoal B9057.plan B9057.plan.cuts[305]! (B9057.plan.leaves addr% B9057 + 0x36a0)[0]! := by
  -- infeasible (arithmetic): `from - count + 1 = find - a ≠ 0 = to`
  leaf_intro
  intro m mh hA hc
  obtain ⟨F, a, ha1, haF, hF, s12688, g20, g23⟩ := pe_to hA
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envEj, entryEnv_vars, g20, g23] at hc0
  simp only [envEj] at s12688
  rw [s12688, w_sub' (by omega) (by omega), show BitVec.ofNat 64 1 = w 1 from rfl, w_add,
    w_beq (by omega) (by omega)] at hc0
  simp at hc0 <;> omega

theorem B9057.leaf_36a0_1 : LeafGoal B9057.plan B9057.plan.cuts[305]! (B9057.plan.leaves addr% B9057 + 0x36a0)[1]! := by
  -- infeasible (arithmetic): `from - count + 1 = find - a ≠ 0 = to`
  leaf_intro
  intro m mh hA hc
  obtain ⟨F, a, ha1, haF, hF, s12688, g20, g23⟩ := pe_to hA
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envEj, entryEnv_vars, g20, g23] at hc0
  simp only [envEj] at s12688
  rw [s12688, w_sub' (by omega) (by omega), show BitVec.ofNat 64 1 = w 1 from rfl, w_add,
    w_beq (by omega) (by omega)] at hc0
  simp at hc0 <;> omega

end ZesuExec.Fn.SortBlock.C9057
