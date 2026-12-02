import ZesuExec.Fn.SortBlock.C10553.PwLeaves5

/-!
# `sort.block.block__anon_10553`: the 2-way cache branch's merge steps (programme plan S28)

* `B10553+0x34fc` → the comparator on `items[B.start + bi + t]` and the cache's `A[ai]` →
  `B10553+0x3510` (`call_pre_gen`/`call_post_gen`: one argument in the frame's cache);
* `B10553+0x3510`, `B` element first: `memmove` it to the insertion point → `B10553+0x352c`
  (`inv_first`);
* `B10553+0x3510`, `A` element first: `memcpy` it from the cache → `B10553+0x3550` (`inv_last`);
* `B10553+0x3610`: `memcpy` the rest of the cache after the merged elements → `B10553+0x3648`, the pair
  merged (`inv_done`, `pinv_step`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy lexLt Sorted Inv inv_first inv_last inv_done)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 4000

/-! ## The comparator on any two address fields -/

section
variable {m mh : Machine}

/-- The comparator's `Pre` from its arguments' address fields (`q0`, `q1`: where they start). -/
theorem call_pre_gen (h : Pre cfg m) (hc : Common cfg m mh) {p0 p1 : Word} {q0 q1 : Nat}
    (ha0 : mh.reg 10 = p0) (ha1 : mh.reg 11 = p1)
    (t0 : (p0 + w 80).toNat = q0) (t1 : (p1 + w 80).toNat = q1)
    (hf0 : BaLessThan.FieldOk mh p0) (hf1 : BaLessThan.FieldOk mh p1)
    (hq : q0 + 20 ≤ q1 ∨ q1 + 20 ≤ q0)
    (hq0 : q0 + 20 ≤ (low cfg m).toNat ∨ (low cfg m).toNat + 208 ≤ q0)
    (hq1 : q1 + 20 ≤ (low cfg m).toNat ∨ (low cfg m).toNat + 208 ≤ q1)
    (hra : RetAligned mh) : BaLessThan.PreAt imageC mh ∧ Ctx := by
  refine ⟨?_, h.ctx⟩
  obtain ⟨hro, h2, -, -, hpres, -⟩ := hc
  obtain ⟨hl, hf, hlo, hhi, hal⟩ := pre_stack h
  have hfr : BaLessThan.frame mh = low cfg m := by
    unfold BaLessThan.frame; rw [h2]; exact low_eq h
  refine ⟨hro, ⟨?_, ?_, ?_, fun j hj => ?_⟩, hra, by rw [ha0]; exact hf0, by rw [ha1]; exact hf1, ?_, ?_, ?_⟩
  · rw [h2, hf]; simp only [cfg_fs] at *; omega
  · rw [h2, hf, cfg_fs]
    have h' : Layout.ramLo + 55008 ≤ (m.reg 2).toNat := by rw [← cfg_stack]; exact hlo
    show Layout.ramLo + 208 ≤ (m.reg 2).toNat - 54800
    exact Nat.le_sub_of_add_le (by rw [Nat.add_assoc]; exact h')
  · rw [h2, hf]; omega
  · rw [h2, show BitVec.ofNat 64 BaLessThan.fs = w 208 from rfl, low_eq h]
    exact hpres j (by simp [cfg_stack, BaLessThan.fs] at *; omega)
  · unfold Disjoint; dsimp only; rw [ha0, ha1]
    simp only [BaLessThan.off, BaLessThan.klen, BaLessThan.w] at *
    rw [t0, t1]; exact hq
  · unfold Disjoint; dsimp only; rw [ha0, hfr]
    simp only [BaLessThan.off, BaLessThan.klen, BaLessThan.w, BaLessThan.fs] at *
    rw [t0]; exact hq0
  · unfold Disjoint; dsimp only; rw [ha1, hfr]
    simp only [BaLessThan.off, BaLessThan.klen, BaLessThan.w, BaLessThan.fs] at *
    rw [t1]; exact hq1

/-- After the comparator: `Common`, memory kept off its frame, `a0` its result. -/
theorem call_post_gen {m'' : Machine} (h : Pre cfg m) (hc : Common cfg m mh)
    (hp : BaLessThan.Post mh m'' ∧ Fn.Preserved mh m'') :
    Common cfg m m'' ∧ (∀ x, ¬ InRange (low cfg m) 208 x → m''.mem x = mh.mem x) ∧
      m''.reg 10 = BaLessThan.res (lexLt (BaLessThan.keyAt mh (mh.reg 10)) (BaLessThan.keyAt mh (mh.reg 11))) ∧
      m''.pc = (mh.reg 1 &&& ~~~(1 : Word)) ∧ ∀ i ∈ calleeSaved, m''.reg i = mh.reg i := by
  obtain ⟨⟨⟨hpc, hcs⟩, hso, h10⟩, hpr⟩ := hp
  have h2 := hc.2.1
  have hfr : BaLessThan.frame mh = low cfg m := by
    unfold BaLessThan.frame; rw [h2]; exact low_eq h
  have hR : ∀ a, InRange (BaLessThan.frame mh) BaLessThan.fs a →
      InRange (low cfg m) (cfg.stack - cfg.fs) a := fun a ha => by rw [hfr] at ha; exact ha
  refine ⟨common_call h hc hR hso hpr (hcs 2 (by decide)) (hcs 8 (by decide)),
    fun x hx => hso x (by rw [hfr]; exact hx), h10, hpc, hcs⟩

/-- A frame byte at or above offset 0 is off the comparator's frame. -/
theorem frame_off_call (h : Pre cfg m) {j : Nat} (hj : j < cfg.fs) :
    ¬ InRange (low cfg m) 208 (frame cfg m + w j) := by
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  unfold InRange; rw [frame_addr h hj]; simp only [cfg_fs, cfg_stack] at *; omega

/-- The address field of a frame element. -/
theorem field_ok_frame (h : Pre cfg m) (hc : Common cfg m mh) {j : Nat} (hj : j + 100 ≤ cfg.fs) :
    BaLessThan.FieldOk mh (frame cfg m + w j) := by
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  refine ⟨?_, fun t ht => ?_⟩
  · simp only [BaLessThan.w, BaLessThan.off, BaLessThan.klen]
    rw [add_w_add, frame_addr h (by omega)]
    simp only [Machine.readable, Machine.inRange, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    right
    simp only [cfg_fs, cfg_stack] at *; unfold Layout.ramLo Layout.ramHi at *; omega
  · simp only [BaLessThan.w, BaLessThan.off, BaLessThan.klen] at ht ⊢
    rw [add_w_add, add_w_add, frame_eq_low h (by omega)]
    exact hc.2.2.2.2.1 _ (by simp only [cfg_fs, cfg_stack] at *; omega)

end

/-! ## The comparator in the merge loop -/

theorem cbase_add (m : Machine) (x : Nat) : cbase m + w x = frame cfg m + w (424 + x) := by
  unfold cbase; rw [add_w_add]

theorem B10553.leaf_34fc_0 : LeafGoal B10553.plan B10553.plan.cuts[210]! (B10553.plan.leaves addr% B10553 + 0x34fc)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨hms, hj, hai, hbt⟩, hb, hr⟩ := pwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, hj2⟩ := pair_bounds hlv hj
  have hlA := pairA_le (j := j) hlv h512
  have hr' := hr
  simp only [Pw.regs, RegsAre] at hr'
  obtain ⟨r10, r19, r20, r21, r22, r23, r24, r26, -⟩ := hr'
  have hb0 := bM_some (ri := 24) (rt := 10) (K := 5000) hsl (by simp [Pw.slots]) hlv hl26 r22 hel r24
    (by omega) r10 (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hkr : ∀ r ∈ [9, 18, 19, 20, 21, 22, 23, 24, 26, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hms' : MS m m' D g j ai (bi + t) :=
    ms_keep hst.2 (cache_keep hm' (by decide) (by rfl) hcom hpre hlA) hms
  obtain ⟨Gc, Gm, hinv, hs, hcache, hout, hI, hle1, hle2⟩ := hms'
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x3510 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (pb m D g j + (bi + t))) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 21).eval _ = _
    rw [Sym.eval_var, v 21 (by decide), r21, cfgE, Nat.add_assoc]
  have g11 : m'.reg 11 = cbase m + w (cfg.E * ai) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 19).eval _ = _
    rw [Sym.eval_var, v 19 (by decide), r19, cfgE]
  have g25 : m'.reg (Fin.ofNat 32 25) = neg t := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 25]; show (Sym.var 10).eval _ = _; rw [Sym.eval_var, v 10 (by decide), r10]
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack hpre
  have hfit := pre_hfit hpre
  have hdj := hpre.2.2.2.2.2.2.1
  unfold Disjoint at hdj; simp only at hdj
  have hB : pb m D g j + (bi + t) < len m := by omega
  have t0 : (ptr m + w (cfg.E * (pb m D g j + (bi + t))) + w 80).toNat =
      (ptr m).toNat + 104 * (pb m D g j + (bi + t)) + 80 := by
    rw [add_w_add, field_toNat hpre hB (by decide), cfgE]; omega
  have t1 : (cbase m + w (cfg.E * ai) + w 80).toNat = (frame cfg m).toNat + 424 + 104 * ai + 80 := by
    rw [cbase_add, add_w_add, frame_addr hpre (by simp only [cfg_fs, cfgE]; omega), cfgE]; omega
  have hR' : RegsAre m' (pwBase m ++ Pw.regs m g D j ai bi t .ir) := by
    have hb' := hb
    simp only [pwBase, RegsAre] at hb'
    obtain ⟨r9, r18, r27, -⟩ := hb'
    simp only [pwBase, Pw.regs, List.cons_append, List.nil_append, RegsAre]
    exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27,
      (hkr 19 (by simp)).trans r19, (hkr 20 (by simp)).trans r20, (hkr 21 (by simp)).trans r21,
      (hkr 22 (by simp)).trans r22, (hkr 23 (by simp)).trans r23, (hkr 24 (by simp)).trans r24, g25,
      (hkr 26 (by simp)).trans r26, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · refine call_pre_gen hpre hst.1 g10 g11 t0 t1 (field_ok hpre hs hB)
      (by rw [cbase_add, cfgE]; exact field_ok_frame hpre hst.1 (by simp only [cfg_fs]; omega)) ?_ ?_ ?_
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
    all_goals simp only [cfg_fs, cfg_stack, cfgE] at *; omega
  all_goals rename_i m'' hpost
  all_goals have hq := call_post_gen hpre hst.1 hpost
  · rw [hq.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hR'' := regsW_call hq.2.2.2.2 rfl hR'
    rw [regsAre_append] at hR''
    have hkI : ∀ e < len m, ∀ o < cfg.E,
        m''.mem (ptr m + w (cfg.E * e + o)) = m'.mem (ptr m + w (cfg.E * e + o)) := fun e he o ho =>
      hq.2.1 _ (fun hx => items_not_stack hpre (in_items hpre he ho)
        (by unfold InRange at hx ⊢; simp only [cfg_stack]; omega))
    have hkC : ∀ e < pb m D g j - pa m D g j, ∀ o < cfg.E,
        m''.mem (cbase m + w (cfg.E * e + o)) = m'.mem (cbase m + w (cfg.E * e + o)) := fun e he o ho => by
      rw [cbase_add]
      exact hq.2.1 _ (frame_off_call hpre (by simp only [cfg_fs, cfgE] at *; omega))
    have hrow : row cfg.E Gm (pb m D g j + (bi + t)) = row cfg.E Gc (pb m D g j + (bi + t)) := by
      unfold row; exact List.map_congr_left fun o _ => hout _ o (.inr (by omega))
    refine pwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre,
      by rw [hq.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hq.1, hlv, h512, slotsW_call hpre hst.1 hpost hsl' rfl,
      ⟨⟨Gc, Gm, hinv, hs.keep hkI, hcache.keep hkC, hout, hI, hle1, hle2, ?_⟩, hj, hai, hbt⟩, hR''.1, hR''.2⟩
    rw [hq.2.2.1, g10, g11, key_at hs hB, key_at hcache (by omega), hrow]; rfl
  · have hS'' := slotsW_call (L := Pw.slots m g D j ai .ir) hpre hst.1 hpost hsl' rfl
    have hR'' := regsW_call hq.2.2.2.2 rfl hR'
    rw [regsAre_append] at hR''
    have hb1 := bM_some (ri := 24) (rt := 25) (K := 4500) (e := pe m D g j) (x := pa m D g j + ai + bi) (t := t)
      hS'' (by simp [Pw.slots]) hlv hl26
      (regsAre_get hR''.2 (by simp [Pw.regs])) hel (regsAre_get hR''.2 (by simp [Pw.regs])) (by omega)
      (regsAre_get hR''.2 (by simp [Pw.regs])) (by omega)
    rw [hb0, hb1]; simp only [ltC, BaLessThan.bound]; omega

/-! ## One element moved by `memcpy`/`memmove` -/

section
variable {m mh m'' : Machine}

/-- An element `e0` of the items written from 104 source bytes `S`. -/
theorem cpy_elem (h : Pre cfg m) (hp : ziskMemcpy mh = some m'') {Gm : Nat → Nat → Byte}
    (hs : SliceIs cfg.E (len m) (ptr m) mh Gm) {e0 : Nat} (he0 : e0 < len m) {S : Nat → Byte}
    (h10 : mh.reg 10 = ptr m + w (cfg.E * e0)) (h12 : mh.reg 12 = w 104) (hne : mh.reg 10 ≠ mh.reg 11)
    (hsfit : (mh.reg 11).toNat + 104 ≤ 2 ^ 64)
    (hsrc : ∀ o < 104, ¬ InRange (BitVec.ofNat 64 Layout.extraParams) 8 (mh.reg 11 + w o) ∧
      mh.mem (mh.reg 11 + w o) = some (S o)) :
    SliceIs cfg.E (len m) (ptr m) m'' (fun e o => if e = e0 then S o else Gm e o) := by
  have hfit := pre_hfit h
  have h12' : (mh.reg 12).toNat = 104 := by rw [h12]; rfl
  have hd0 : (mh.reg 10).toNat = (ptr m).toNat + 104 * e0 := by
    rw [h10]; have := field_toNat h he0 (j := 0) (by decide); simpa [cfgE] using this
  intro e he o ho
  have ho' : o < 104 := by rw [cfgE] at ho; exact ho
  by_cases hee : e = e0
  · subst hee
    simp only [if_true]
    show m''.mem (ptr m + w (cfg.E * e + o)) = _
    rw [← add_w_add, ← h10]
    rw [memcpy_dst hp (by rw [h12']; exact ho') hne (by rw [h12', hd0]; simp only [cfgE] at hfit; omega)
      (by rw [h12']; exact hsfit) (hsrc o ho').1]
    exact (hsrc o ho').2
  · simp only [hee, if_false]
    show m''.mem (ptr m + w (cfg.E * e + o)) = _
    rw [memcpy_out hp (fun hx => by
        unfold InRange at hx
        rw [h12', hd0, item_addr h he ho, cfgE] at hx
        apply hee
        rcases Nat.lt_or_ge e e0 with h1 | h1
        · have : 104 * (e + 1) ≤ 104 * e0 := Nat.mul_le_mul_left _ h1
          omega
        · rcases Nat.lt_or_ge e0 e with h2 | h2
          · have : 104 * (e0 + 1) ≤ 104 * e := Nat.mul_le_mul_left _ h2
            omega
          · omega)
      (items_not_scratch h (in_items h he ho))]
    exact hs e he o ho

/-- An element of the items as a `memcpy` destination: inside the items. -/
theorem dst_item (h : Pre cfg m) {e0 : Nat} (he0 : e0 < len m) (h10 : mh.reg 10 = ptr m + w (cfg.E * e0))
    (h12 : mh.reg 12 = w 104) :
    ∀ x, InRange (mh.reg 10) (mh.reg 12).toNat x → InRange (ptr m) (cfg.E * len m) x := by
  intro x hx
  have hd0 : (mh.reg 10).toNat = (ptr m).toNat + 104 * e0 := by
    rw [h10]; have := field_toNat h he0 (j := 0) (by decide); simpa [cfgE] using this
  unfold InRange at *
  rw [h12, hd0] at hx
  simp only [cfgE, BitVec.toNat_ofNat] at *
  have : 104 * (e0 + 1) ≤ 104 * len m := Nat.mul_le_mul_left _ he0
  omega

/-- The rows of `[a, a + n + 1)` after element `a + n` was set to the row `r`. -/
theorem rowsAt_set {E : Nat} (G : Nat → Nat → Byte) (a n : Nat) (S : Nat → Byte) :
    rowsAt E (fun e o => if e = a + n then S o else G e o) a (n + 1) =
      rowsAt E G a n ++ [(List.range E).map S] := by
  rw [rowsAt_snoc]
  congr 1
  · exact rowsAt_congr fun t ht o => by simp only [show a + t ≠ a + n by omega, if_false]
  · simp [row]

end

/-! ## `B10553+0x3510`: the comparison's two outcomes -/

theorem B10553.leaf_3510_1 : LeafGoal B10553.plan B10553.plan.cuts[211]! (B10553.plan.leaves addr% B10553 + 0x3510)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨hms, hj, hai, hbt⟩, hb, hr⟩ := pwF_iff.mp hA
  obtain ⟨Gc, Gm, hinv, hs, hcache, hout, hI, hle1, hle2, h10r⟩ := hms
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, hj2⟩ := pair_bounds hlv hj
  have hlA := pairA_le (j := j) hlv h512
  have hr' := hr
  simp only [Pw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r24, r25, r26, -⟩ := hr'
  have hlt := res_ne h10r (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hb0 := bM_some (ri := 24) (rt := 25) (K := 4500) hsl (by simp [Pw.slots]) hlv hl26 r22 hel r24
    (by omega) r25 (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hs' := hs.keep hst.2
  have hcache' := hcache.keep (cache_keep hm' (by decide) (by rfl) hcom hpre hlA)
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hkr : ∀ r ∈ [9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x352c := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (pa m D g j + ai + bi + t)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 20).eval _ = _
    rw [Sym.eval_var, v 20 (by decide), r20, cfgE]
  have g11 : m'.reg 11 = ptr m + w (cfg.E * (pb m D g j + (bi + t))) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 21).eval _ = _
    rw [Sym.eval_var, v 21 (by decide), r21, cfgE, Nat.add_assoc]
  have g12 : m'.reg 12 = w 104 := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]; rfl
  have hfit := pre_hfit hpre
  have hram := pre_ram hpre
  have hE1 : pb m D g j + (bi + t) < len m := by omega
  have hE0 : pa m D g j + ai + bi + t < len m := by omega
  have t1 : (m'.reg 11).toNat = (ptr m).toNat + 104 * (pb m D g j + (bi + t)) := by
    rw [g11]; have := field_toNat hpre hE1 (j := 0) (by decide); simpa [cfgE] using this
  have t0 : (m'.reg 10).toNat = (ptr m).toNat + 104 * (pa m D g j + ai + bi + t) := by
    rw [g10]; have := field_toNat hpre hE0 (j := 0) (by decide); simpa [cfgE] using this
  have hne : m'.reg 10 ≠ m'.reg 11 := fun heq => by
    have := congrArg BitVec.toNat heq; rw [t0, t1] at this; omega
  have h104 : 104 * (pb m D g j + (bi + t)) + 104 ≤ 104 * len m := by
    have := Nat.mul_le_mul_left 104 hE1; omega
  have hdI := dst_item hpre hE0 g10 g12
  exit_intro
  all_goals dsimp only
  · exact he
  · refine cpy_pre (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
      hst.1.2.2.2.2.2.2 fun _ => ⟨?_, ?_, ?_, ?_⟩
    · rw [t1, g12]; simp only [cfgE] at hram; simp only [w, BitVec.toNat_ofNat]; omega
    · intro i hi; rw [g12] at hi; simp only [w, BitVec.toNat_ofNat] at hi; rw [g11, add_w_add]
      exact slice_some hs' (by simp only [cfgE]; omega)
    · have := Nat.mul_le_mul_left 104 hE0
      rw [t0, g12]; simp only [cfgE] at hram; simp only [w, BitVec.toNat_ofNat]; omega
    · intro i hi; rw [g12] at hi; simp only [w, BitVec.toNat_ofNat] at hi; rw [g10, add_w_add]
      have := Nat.mul_le_mul_left 104 hE0
      exact slice_some hs' (by simp only [cfgE]; omega)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals have hk : ∀ r, m''.reg r = m'.reg r := memcpy_reg hpost
  · rw [memcpy_eq hpost]; dsimp only
    rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hS : SliceIs cfg.E (len m) (ptr m) m''
        (fun e o => if e = pa m D g j + ai + bi + t then Gm (pb m D g j + (bi + t)) o else Gm e o) := by
      refine cpy_elem hpre hpost hs' hE0 g10 g12 hne (by rw [t1]; simp only [cfgE] at hfit; omega) fun o ho => ⟨?_, ?_⟩
      · rw [g11, add_w_add]
        exact items_not_scratch hpre (in_items hpre hE1 (by rw [cfgE]; exact ho))
      · rw [g11, add_w_add]; exact hs' _ hE1 o (by rw [cfgE]; exact ho)
    have hkC : ∀ e < pb m D g j - pa m D g j, ∀ o < cfg.E,
        m''.mem (cbase m + w (cfg.E * e + o)) = m'.mem (cbase m + w (cfg.E * e + o)) := fun e he o ho => by
      rw [cbase_add]
      have hst' := frame_in_stack hpre (show 424 + (cfg.E * e + o) < cfg.fs by simp only [cfg_fs, cfgE] at *; omega)
      exact cpy_keep hpre hpost (.inr hst') fun hx => items_not_stack hpre (hdI _ hx) hst'
    have hXA := lvRows_A (m := m) (g := g) (D := D) (j := j) (Gc := Gc)
    have hYB := lvRows_B (m := m) (g := g) (D := D) (j := j) (Gc := Gc)
    have hI' : Inv cfg.key (lvRows cfg.E Gc (sS m D) (sR m D) D g (2 * j))
        (lvRows cfg.E Gc (sS m D) (sR m D) D g (2 * j + 1))
        (rowsAt cfg.E (fun e o => if e = pa m D g j + ai + bi + t then Gm (pb m D g j + (bi + t)) o else Gm e o)
          (pa m D g j) (ai + (bi + t + 1)))
        ((lvRows cfg.E Gc (sS m D) (sR m D) D g (2 * j)).drop ai)
        ((lvRows cfg.E Gc (sS m D) (sR m D) D g (2 * j + 1)).drop (bi + t + 1)) := by
      rw [show ai + (bi + t + 1) = (ai + (bi + t)) + 1 by omega,
        show pa m D g j + ai + bi + t = pa m D g j + (ai + (bi + t)) by omega, rowsAt_set]
      rw [hXA, hYB] at hI ⊢
      rw [drop_rowsAt_cons _ (show ai < pb m D g j - pa m D g j by omega)] at hI ⊢
      rw [drop_rowsAt_cons _ (show bi + t < pe m D g j - pb m D g j by omega)] at hI
      have hrow : (List.range cfg.E).map (Gm (pb m D g j + (bi + t))) = row cfg.E Gc (pb m D g j + (bi + t)) := by
        unfold row; exact List.map_congr_left fun o _ => hout _ o (.inr (by omega))
      rw [hrow]
      exact inv_first (B₁ := [row cfg.E Gc (pb m D g j + (bi + t))]) hI (by simpa using hlt)
    refine pwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, ?_, ?_, hlv, h512, ?_,
      ⟨⟨Gc, _, hinv, hS, hcache'.keep hkC, fun e o he' => ?_, hI', hle1, by omega⟩, hj, hai⟩, ?_, ?_⟩
    · rw [memcpy_eq hpost]; dsimp only
      rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
    · exact common_cpy hpre hst.1 hpost fun x hx => .inl (hdI x hx)
    · exact slots_cpy (lo := cfg.fs) hpre hpost (fun x hx => .inl (hdI x hx)) hsl' rfl (Nat.le_refl _)
    · simp only [show e ≠ pa m D g j + ai + bi + t by omega, if_false]
      exact hout e o (by omega)
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨r9, r18, r27, -⟩ := hb'
      exact ⟨(hk _).trans ((hkr 9 (by simp)).trans r9), (hk _).trans ((hkr 18 (by simp)).trans r18),
        (hk _).trans ((hkr 27 (by simp)).trans r27), trivial⟩
    · simp only [Pw.regs, RegsAre]
      exact ⟨(hk _).trans ((hkr 19 (by simp)).trans r19), (hk _).trans ((hkr 20 (by simp)).trans r20),
        (hk _).trans ((hkr 21 (by simp)).trans r21), (hk _).trans ((hkr 22 (by simp)).trans r22),
        (hk _).trans ((hkr 23 (by simp)).trans r23), (hk _).trans ((hkr 24 (by simp)).trans r24),
        (hk _).trans ((hkr 25 (by simp)).trans r25), (hk _).trans ((hkr 26 (by simp)).trans r26), trivial⟩
  · have hS'' := slots_cpy (lo := cfg.fs) hpre hpost (fun x hx => .inl (hdI x hx)) hsl' rfl (Nat.le_refl _)
    have hb1 := bM_some (ri := 24) (rt := 25) (K := 1000) (e := pe m D g j) (x := pa m D g j + ai + bi) (t := t)
      hS'' (by simp [Pw.slots]) hlv hl26 ((hk _).trans ((hkr 22 (by simp)).trans r22)) hel
      ((hk _).trans ((hkr 24 (by simp)).trans r24)) (by omega) ((hk _).trans ((hkr 25 (by simp)).trans r25)) (by omega)
    rw [hb0, hb1]; simp only [memmoveC, Memmove.bound]; omega

theorem B10553.leaf_3510_0 : LeafGoal B10553.plan B10553.plan.cuts[211]! (B10553.plan.leaves addr% B10553 + 0x3510)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨hms, hj, hai, hbt⟩, hb, hr⟩ := pwF_iff.mp hA
  obtain ⟨Gc, Gm, hinv, hs, hcache, hout, hI, hle1, hle2, h10r⟩ := hms
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, hj2⟩ := pair_bounds hlv hj
  have hlA := pairA_le (j := j) hlv h512
  have hr' := hr
  simp only [Pw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r24, r25, r26, -⟩ := hr'
  have hge := res_eq h10r (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hb0 := bM_some (ri := 24) (rt := 25) (K := 4500) hsl (by simp [Pw.slots]) hlv hl26 r22 hel r24
    (by omega) r25 (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hs' := hs.keep hst.2
  have hcache' := hcache.keep (cache_keep hm' (by decide) (by rfl) hcom hpre hlA)
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hkr : ∀ r ∈ [9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x3550 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (pa m D g j + ai + bi + t)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 20).eval _ = _
    rw [Sym.eval_var, v 20 (by decide), r20, cfgE]
  have g11 : m'.reg 11 = frame cfg m + w (424 + cfg.E * ai) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 19).eval _ = _
    rw [Sym.eval_var, v 19 (by decide), r19, cbase_add, cfgE]
  have g12 : m'.reg 12 = w 104 := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]; rfl
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack hpre
  have hfit := pre_hfit hpre
  have hram := pre_ram hpre
  have hdj := hpre.2.2.2.2.2.2.1
  unfold Disjoint at hdj; simp only at hdj
  have hE0 : pa m D g j + ai + bi + t < len m := by omega
  have hai' : 424 + cfg.E * ai + 104 ≤ cfg.fs := by simp only [cfgE, cfg_fs]; omega
  have t1 : (m'.reg 11).toNat = (frame cfg m).toNat + 424 + 104 * ai := by
    rw [g11, frame_addr hpre (by omega), cfgE]; omega
  have t0 : (m'.reg 10).toNat = (ptr m).toNat + 104 * (pa m D g j + ai + bi + t) := by
    rw [g10]; have := field_toNat hpre hE0 (j := 0) (by decide); simpa [cfgE] using this
  have hne : m'.reg 10 ≠ m'.reg 11 := fun heq => by
    have := congrArg BitVec.toNat heq; rw [t0, t1] at this
    simp only [cfg_fs, cfg_stack, cfgE] at *; omega
  have hdI := dst_item hpre hE0 g10 g12
  exit_intro
  all_goals dsimp only
  · exact he
  · refine cpy_pre (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
      hst.1.2.2.2.2.2.2 fun _ => ⟨?_, ?_, ?_, ?_⟩
    · rw [t1, g12]; simp only [w, BitVec.toNat_ofNat]
      simp only [cfg_fs, cfg_stack, cfgE] at *; unfold Layout.ramLo Layout.ramHi at *; omega
    · intro i hi; rw [g12] at hi; simp only [w, BitVec.toNat_ofNat] at hi; rw [g11, add_w_add,
        frame_eq_low hpre (by omega)]
      exact hst.1.2.2.2.2.1 _ (by simp only [cfg_fs, cfg_stack, cfgE] at *; omega)
    · have := Nat.mul_le_mul_left 104 hE0
      rw [t0, g12]; simp only [cfgE] at hram; simp only [w, BitVec.toNat_ofNat]; omega
    · intro i hi; rw [g12] at hi; simp only [w, BitVec.toNat_ofNat] at hi; rw [g10, add_w_add]
      have := Nat.mul_le_mul_left 104 hE0
      exact slice_some hs' (by simp only [cfgE]; omega)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals have hk : ∀ r, m''.reg r = m'.reg r := memcpy_reg hpost
  · rw [memcpy_eq hpost]; dsimp only
    rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hS : SliceIs cfg.E (len m) (ptr m) m''
        (fun e o => if e = pa m D g j + ai + bi + t then Gc (pa m D g j + ai) o else Gm e o) := by
      refine cpy_elem hpre hpost hs' hE0 g10 g12 hne (by rw [t1]; simp only [cfg_fs] at *; unfold Layout.ramHi at hhi; omega)
        fun o ho => ⟨?_, ?_⟩
      · rw [g11, add_w_add]
        exact stack_not_scratch hpre (frame_in_stack hpre (by omega))
      · rw [g11, add_w_add, show 424 + cfg.E * ai + o = 424 + (cfg.E * ai + o) by omega, ← cbase_add]
        exact hcache' ai (by omega) o (by rw [cfgE]; exact ho)
    have hkC : ∀ e < pb m D g j - pa m D g j, ∀ o < cfg.E,
        m''.mem (cbase m + w (cfg.E * e + o)) = m'.mem (cbase m + w (cfg.E * e + o)) := fun e he o ho => by
      rw [cbase_add]
      have hst' := frame_in_stack hpre (show 424 + (cfg.E * e + o) < cfg.fs by simp only [cfg_fs, cfgE] at *; omega)
      exact cpy_keep hpre hpost (.inr hst') fun hx => items_not_stack hpre (hdI _ hx) hst'
    have hXA := lvRows_A (m := m) (g := g) (D := D) (j := j) (Gc := Gc)
    have hYB := lvRows_B (m := m) (g := g) (D := D) (j := j) (Gc := Gc)
    have hI' : Inv cfg.key (lvRows cfg.E Gc (sS m D) (sR m D) D g (2 * j))
        (lvRows cfg.E Gc (sS m D) (sR m D) D g (2 * j + 1))
        (rowsAt cfg.E (fun e o => if e = pa m D g j + ai + bi + t then Gc (pa m D g j + ai) o else Gm e o)
          (pa m D g j) (ai + 1 + (bi + t)))
        ((lvRows cfg.E Gc (sS m D) (sR m D) D g (2 * j)).drop (ai + 1))
        ((lvRows cfg.E Gc (sS m D) (sR m D) D g (2 * j + 1)).drop (bi + t)) := by
      rw [show ai + 1 + (bi + t) = (ai + (bi + t)) + 1 by omega,
        show pa m D g j + ai + bi + t = pa m D g j + (ai + (bi + t)) by omega, rowsAt_set]
      rw [hXA, hYB] at hI ⊢
      rw [drop_rowsAt_cons _ (show ai < pb m D g j - pa m D g j by omega)] at hI
      rw [drop_rowsAt_cons _ (show bi + t < pe m D g j - pb m D g j by omega)] at hI ⊢
      exact inv_last (A₁ := []) (A₂ := (rowsAt cfg.E Gc (pa m D g j) (pb m D g j - pa m D g j)).drop (ai + 1))
        hI (by simp) hge
    refine pwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, ?_, ?_, hlv, h512, ?_,
      ⟨⟨Gc, _, hinv, hS, hcache'.keep hkC, fun e o he' => ?_, hI', by omega, hle2⟩, hj, hbt⟩, ?_, ?_⟩
    · rw [memcpy_eq hpost]; dsimp only
      rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
    · exact common_cpy hpre hst.1 hpost fun x hx => .inl (hdI x hx)
    · exact slots_cpy (lo := cfg.fs) hpre hpost (fun x hx => .inl (hdI x hx)) hsl' rfl (Nat.le_refl _)
    · simp only [show e ≠ pa m D g j + ai + bi + t by omega, if_false]
      exact hout e o (by omega)
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨r9, r18, r27, -⟩ := hb'
      exact ⟨(hk _).trans ((hkr 9 (by simp)).trans r9), (hk _).trans ((hkr 18 (by simp)).trans r18),
        (hk _).trans ((hkr 27 (by simp)).trans r27), trivial⟩
    · simp only [Pw.regs, RegsAre]
      exact ⟨(hk _).trans ((hkr 22 (by simp)).trans r22), (hk _).trans ((hkr 24 (by simp)).trans r24),
        (hk _).trans ((hkr 25 (by simp)).trans r25), (hk _).trans ((hkr 26 (by simp)).trans r26), trivial⟩
  · have hS'' := slots_cpy (lo := cfg.fs) hpre hpost (fun x hx => .inl (hdI x hx)) hsl' rfl (Nat.le_refl _)
    have hb1 := bM_some (ri := 24) (rt := 25) (K := 1100) (e := pe m D g j) (x := pa m D g j + ai + bi) (t := t)
      hS'' (by simp [Pw.slots]) hlv hl26 ((hk _).trans ((hkr 22 (by simp)).trans r22)) hel
      ((hk _).trans ((hkr 24 (by simp)).trans r24)) (by omega) ((hk _).trans ((hkr 25 (by simp)).trans r25)) (by omega)
    rw [hb0, hb1]; simp only [Callee.memcpy]; omega

/-! ## `B10553+0x3610`: the rest of the cache copied back -/

section
variable {m mh m'' : Machine}

/-- Elements `[e0, e0 + n)` of the items written from `n` source elements `S`. -/
theorem cpy_range (h : Pre cfg m) (hp : ziskMemcpy mh = some m'') {Gm : Nat → Nat → Byte}
    (hs : SliceIs cfg.E (len m) (ptr m) mh Gm) {e0 n : Nat} (hen : e0 + n ≤ len m) {S : Nat → Nat → Byte}
    (h10 : mh.reg 10 = ptr m + w (cfg.E * e0)) (h12 : mh.reg 12 = w (104 * n)) (hne : mh.reg 10 ≠ mh.reg 11)
    (hsfit : (mh.reg 11).toNat + 104 * n ≤ 2 ^ 64)
    (hsrc : ∀ e < n, ∀ o < 104, ¬ InRange (BitVec.ofNat 64 Layout.extraParams) 8 (mh.reg 11 + w (104 * e + o)) ∧
      mh.mem (mh.reg 11 + w (104 * e + o)) = some (S e o)) :
    SliceIs cfg.E (len m) (ptr m) m'' (fun e o => if e0 ≤ e ∧ e < e0 + n then S (e - e0) o else Gm e o) := by
  have hfit := pre_hfit h
  have hl26 := len_lt h
  have h12' : (mh.reg 12).toNat = 104 * n := by
    rw [h12]; simp only [w, BitVec.toNat_ofNat]; simp only [cfgE] at hfit; omega
  have hd0 : (mh.reg 10).toNat = (ptr m).toNat + 104 * e0 := by
    rw [h10, cfgE]; exact toNat_add_ofNat (by simp only [cfgE] at hfit; omega)
  intro e he o ho
  have ho' : o < 104 := by rw [cfgE] at ho; exact ho
  by_cases hin : e0 ≤ e ∧ e < e0 + n
  · simp only [hin, and_self, if_true]
    show m''.mem (ptr m + w (cfg.E * e + o)) = _
    rw [show cfg.E * e + o = cfg.E * e0 + (104 * (e - e0) + o) by rw [cfgE]; omega, ← add_w_add, ← h10]
    have hi : 104 * (e - e0) + o < 104 * n := by
      have : 104 * (e - e0 + 1) ≤ 104 * n := Nat.mul_le_mul_left _ (by omega)
      omega
    rw [memcpy_dst hp (by rw [h12']; exact hi) hne (by rw [h12', hd0]; simp only [cfgE] at hfit; omega)
      (by rw [h12']; exact hsfit) (hsrc _ (by omega) o ho').1]
    exact (hsrc _ (by omega) o ho').2
  · simp only [hin, if_false]
    show m''.mem (ptr m + w (cfg.E * e + o)) = _
    rw [memcpy_out hp (fun hx => by
        unfold InRange at hx
        rw [h12', hd0, item_addr h he ho, cfgE] at hx
        apply hin
        constructor
        · rcases Nat.lt_or_ge e e0 with h1 | h1
          · have : 104 * (e + 1) ≤ 104 * e0 := Nat.mul_le_mul_left _ h1
            omega
          · exact h1
        · rcases Nat.lt_or_ge e (e0 + n) with h2 | h2
          · exact h2
          · have : 104 * (e0 + n) ≤ 104 * e := Nat.mul_le_mul_left _ h2
            omega)
      (items_not_scratch h (in_items h he ho))]
    exact hs e he o ho

/-- A range of the items as a `memcpy` destination: inside the items. -/
theorem dst_range (h : Pre cfg m) {e0 n : Nat} (hen : e0 + n ≤ len m) (h10 : mh.reg 10 = ptr m + w (cfg.E * e0))
    (h12 : mh.reg 12 = w (104 * n)) :
    ∀ x, InRange (mh.reg 10) (mh.reg 12).toNat x → InRange (ptr m) (cfg.E * len m) x := by
  intro x hx
  have hfit := pre_hfit h
  have hl26 := len_lt h
  have hd0 : (mh.reg 10).toNat = (ptr m).toNat + 104 * e0 := by
    rw [h10, cfgE]; exact toNat_add_ofNat (by simp only [cfgE] at hfit; omega)
  unfold InRange at *
  rw [h12, hd0] at hx
  simp only [cfgE, w, BitVec.toNat_ofNat] at *
  rw [Nat.mod_eq_of_lt (by omega)] at hx
  omega

end

theorem B10553.leaf_3610_0 : LeafGoal B10553.plan B10553.plan.cuts[214]! (B10553.plan.leaves addr% B10553 + 0x3610)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨hms, hj, hfin⟩, hb, hr⟩ := pwF_iff.mp hA
  obtain ⟨Gc, Gm, hinv, hs, hcache, hout, hI, hle1, hle2⟩ := hms
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, hj2⟩ := pair_bounds hlv hj
  have hlA := pairA_le (j := j) hlv h512
  have hR : sR m D < D := Nat.mod_lt _ hlv.1
  have hr' := hr
  simp only [Pw.regs, RegsAre] at hr'
  obtain ⟨r12, r20, r21, r22, r23, r24, r25, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hb0 := bM_none (ri := 24) (K := 4000) hsl (by simp [Pw.slots]) hlv hl26 r22 hel r24 (by omega)
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hs' := hs.keep hst.2
  have hcache' := hcache.keep (cache_keep hm' (by decide) (by rfl) hcom hpre hlA)
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hkr : ∀ r ∈ [9, 18, 20, 21, 22, 23, 24, 25, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x3648 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (pa m D g j + ai + bi)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .add (.var 9) (.bin .mul (.var 24) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 24 (by decide), v 27 (by decide),
      r9, r24, r27, ptr_mul, BitVec.add_assoc, w_add, Nat.zero_add, cfgE]
  have g11 : m'.reg 11 = frame cfg m + w (424 + cfg.E * ai) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.bin .add (.ptr 0 424) (.bin .mul (.var 12) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 12 (by decide), v 27 (by decide), r12, r27,
      cbase_eq, ptr_mul, cbase_add, cfgE]
  have g12 : m'.reg 12 = w (104 * (pb m D g j - pa m D g j - ai)) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .mul (.bin .sub (.init 0 408 8) (.var 12)) (.var 27)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 12 (by decide), v 27 (by decide), r12, r27,
      slot_init hsl (off := 408) (v := w (pb m D g j - pa m D g j)) (by simp [Pw.slots])]
    rw [w_sub (by omega) (by omega), w_mul, Nat.mul_comm]
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack hpre
  have hfit := pre_hfit hpre
  have hram := pre_ram hpre
  have hdj := hpre.2.2.2.2.2.2.1
  unfold Disjoint at hdj; simp only at hdj
  have hn : pa m D g j + ai + bi + (pb m D g j - pa m D g j - ai) ≤ len m := by omega
  have hcf : 424 + 104 * (pb m D g j - pa m D g j) ≤ cfg.fs := by simp only [cfg_fs]; omega
  have t1 : (m'.reg 11).toNat = (frame cfg m).toNat + 424 + 104 * ai := by
    rw [g11, frame_addr hpre (by simp only [cfgE, cfg_fs]; omega), cfgE]; omega
  have t0 : (m'.reg 10).toNat = (ptr m).toNat + 104 * (pa m D g j + ai + bi) := by
    rw [g10, cfgE]; exact toNat_add_ofNat (by simp only [cfgE] at hfit; omega)
  have h12' : (m'.reg 12).toNat = 104 * (pb m D g j - pa m D g j - ai) := by
    rw [g12]; simp only [w, BitVec.toNat_ofNat]; omega
  have hne : m'.reg 10 ≠ m'.reg 11 := fun heq => by
    have := congrArg BitVec.toNat heq; rw [t0, t1] at this
    simp only [cfg_fs, cfg_stack, cfgE] at *; omega
  have hdI := dst_range hpre hn g10 g12
  have hslp : ∀ m'', ziskMemcpy m' = some m'' → SlotsAre m'' (frame cfg m) (Pw.slots m g D j 0 .done) := by
    intro m'' hpost
    have h1 := slots_cpy (lo := cfg.fs) hpre hpost (fun x hx => .inl (hdI x hx)) hsl' rfl (Nat.le_refl _)
    simp only [Pw.slots] at h1 ⊢
    exact SlotsAre.append (SlotsAre.left h1) ⟨SlotsAre.get h1 (by simp), SlotsAre.get h1 (by simp), trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · refine cpy_pre (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
      hst.1.2.2.2.2.2.2 fun _ => ⟨?_, ?_, ?_, ?_⟩
    · rw [t1, h12']
      simp only [cfg_fs, cfg_stack, cfgE] at *; unfold Layout.ramLo Layout.ramHi at *; omega
    · intro i hi; rw [h12'] at hi; rw [g11, add_w_add, frame_eq_low hpre (by simp only [cfgE] at *; omega)]
      exact hst.1.2.2.2.2.1 _ (by simp only [cfg_fs, cfg_stack, cfgE] at *; omega)
    · have := Nat.mul_le_mul_left 104 hn
      rw [t0, h12']; simp only [cfgE] at hram; omega
    · intro i hi; rw [h12'] at hi; rw [g10, add_w_add]
      have := Nat.mul_le_mul_left 104 hn
      exact slice_some hs' (by simp only [cfgE]; omega)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals have hk : ∀ r, m''.reg r = m'.reg r := memcpy_reg hpost
  all_goals have hsl'' := hslp m'' hpost
  · rw [memcpy_eq hpost]; dsimp only
    rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hS := cpy_range (S := fun e o => Gc (pa m D g j + ai + e) o) hpre hpost hs' hn g10 g12 hne
      (by rw [t1]; simp only [cfg_fs] at *; unfold Layout.ramHi at hhi; omega) fun e he o ho => ⟨?_, ?_⟩
    rotate_left
    · rw [g11, add_w_add]
      exact stack_not_scratch hpre (frame_in_stack hpre (by
        have : 104 * (e + 1) ≤ 104 * (pb m D g j - pa m D g j - ai) := Nat.mul_le_mul_left _ he
        simp only [cfgE, cfg_fs] at *; omega))
    · rw [g11, add_w_add, show 424 + cfg.E * ai + (104 * e + o) = 424 + (cfg.E * (ai + e) + o) by
        rw [cfgE, Nat.mul_add]; omega, ← cbase_add, hcache' (ai + e) (by omega) o (by rw [cfgE]; exact ho)]
      simp only [Nat.add_assoc]
    obtain ⟨X, hX⟩ : ∃ X, pa m D g j + ai + bi = X := ⟨_, rfl⟩
    obtain ⟨n, hnn⟩ : ∃ n, pb m D g j - pa m D g j - ai = n := ⟨_, rfl⟩
    rw [hX, hnn] at hS
    have hXn : X + n = pb m D g j + bi := by omega
    have hpair : SortedPerm cfg.key (lvRows cfg.E Gc (sS m D) (sR m D) D (2 * g) j)
        (lvRows cfg.E (fun e o => if X ≤ e ∧ e < X + n then Gc (pa m D g j + ai + (e - X)) o else Gm e o)
          (sS m D) (sR m D) D (2 * g) j) := by
      rw [lvRows_two Gc hR, lvRows_A, lvRows_B]
      have e2 : ∀ G : Nat → Nat → Byte, lvRows cfg.E G (sS m D) (sR m D) D (2 * g) j =
          rowsAt cfg.E G (pa m D g j) (pe m D g j - pa m D g j) := fun G => by
        simp only [lvRows, lv_two, pa, pe, show 2 * (j + 1) = 2 * j + 2 by omega]
      rw [e2, show pe m D g j - pa m D g j = (ai + bi) + n + (pe m D g j - pb m D g j - bi) by omega,
        rowsAt_add, rowsAt_add]
      have p1 : rowsAt cfg.E (fun e o => if X ≤ e ∧ e < X + n then Gc (pa m D g j + ai + (e - X)) o else Gm e o)
          (pa m D g j) (ai + bi) = rowsAt cfg.E Gm (pa m D g j) (ai + bi) :=
        rowsAt_congr fun t ht o => by simp only [show ¬ (X ≤ pa m D g j + t ∧ pa m D g j + t < X + n) by omega, if_false]
      have p2 : rowsAt cfg.E (fun e o => if X ≤ e ∧ e < X + n then Gc (pa m D g j + ai + (e - X)) o else Gm e o)
          (pa m D g j + (ai + bi)) n = rowsAt cfg.E Gc (pa m D g j + ai) n := by
        simp only [rowsAt]
        refine List.map_congr_left fun t ht => ?_
        simp only [List.mem_range] at ht
        unfold row
        refine List.map_congr_left fun o _ => ?_
        simp only [show X ≤ pa m D g j + (ai + bi) + t ∧ pa m D g j + (ai + bi) + t < X + n by omega, and_self, if_true]
        congr 1; omega
      have p3 : rowsAt cfg.E (fun e o => if X ≤ e ∧ e < X + n then Gc (pa m D g j + ai + (e - X)) o else Gm e o)
          (pa m D g j + (ai + bi + n)) (pe m D g j - pb m D g j - bi) =
          rowsAt cfg.E Gc (pb m D g j + bi) (pe m D g j - pb m D g j - bi) := by
        rw [show pa m D g j + (ai + bi + n) = pb m D g j + bi by omega]
        exact rowsAt_congr fun t ht o => by
          simp only [show ¬ (X ≤ pb m D g j + bi + t ∧ pb m D g j + bi + t < X + n) by omega, if_false]
          exact hout _ o (.inr (by omega))
      rw [p1, p2, p3]
      rw [lvRows_A, lvRows_B, drop_rowsAt, drop_rowsAt, hnn] at hI
      have hAB : rowsAt cfg.E Gc (pa m D g j + ai) n = [] ∨
          rowsAt cfg.E Gc (pb m D g j + bi) (pe m D g j - pb m D g j - bi) = [] := by
        rcases hfin with h | h
        · left; rw [show n = 0 by omega]; rfl
        · right; rw [show pe m D g j - pb m D g j - bi = 0 by omega]; rfl
      obtain ⟨hp, hsrt⟩ := inv_done hI hAB
      exact ⟨hp, hsrt⟩
    refine pwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, ?_, ?_, hlv, h512, hsl'',
      ⟨⟨_, pinv_step hR hinv hj2 (fun e o he' => ?_) hpair, hS⟩, hj⟩, ?_, ?_⟩
    · rw [memcpy_eq hpost]; dsimp only
      rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
    · exact common_cpy hpre hst.1 hpost fun x hx => .inl (hdI x hx)
    · have he2 : e < pa m D g j ∨ pe m D g j ≤ e := he'
      have : ¬ (X ≤ e ∧ e < X + n) := by omega
      simp only [this, if_false]
      exact hout e o (by omega)
    · simp only [pwBase, RegsAre]
      exact ⟨(hk _).trans ((hkr 9 (by simp)).trans r9), (hk _).trans ((hkr 18 (by simp)).trans r18),
        (hk _).trans ((hkr 27 (by simp)).trans r27), trivial⟩
    · simp only [Pw.regs, RegsAre]
      exact ⟨(hk _).trans ((hkr 20 (by simp)).trans r20), (hk _).trans ((hkr 21 (by simp)).trans r21),
        (hk _).trans ((hkr 22 (by simp)).trans r22), (hk _).trans ((hkr 23 (by simp)).trans r23),
        (hk _).trans ((hkr 25 (by simp)).trans r25), trivial⟩
  · have hb1 := bP_eq (rp := 22) (K := 1300) (p := pe m D g j) hsl'' (by simp [Pw.slots]) hlv hl26
      ((hk _).trans ((hkr 22 (by simp)).trans r22)) hel
    rw [hb0, hb1]; simp only [Callee.memcpy]; omega

end ZesuExec.Fn.SortBlock.C10553
