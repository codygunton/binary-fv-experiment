import ZesuExec.Fn.SortBlock.C10553.IpLeafLib

/-!
# `sort.block.block__anon_10553`: the in-place level's pull-out leaves (S28, P2)
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs RegsAre)

set_option maxRecDepth 8000

/-! ## Helpers -/

section
variable {m mh m' : Machine} {g D s : Nat}

/-- Every phase's slots contain the level's. -/
private theorem i1B_sub {q : I1} : ∀ p ∈ i1B m g D, p ∈ q.slots m g D s := by
  intro p hp
  cases q <;> simp only [I1.slots, i1M, i1I, i1S, i1D, i1P, i1L, List.mem_append] <;> simp [hp]

/-- `bI1` read off slot 280. -/
private theorem bI1_of {q : I1} (hs : SlotsAre mh (frame cfg m) (q.slots m g D s)) (hlv : LvOk m g D)
    (hl : len m < 2 ^ 26) :
    bI1 m mh = 2 ^ 56 * (31 - Nat.log2 (lS m D g)) + 2 ^ 20 + 2 ^ 53 + 2 ^ 29 * len m + 2 ^ 21 := by
  unfold bI1 bI0
  rw [slS_eq hs (i1B_sub _ (by simp [i1B])) hlv hl]

/-- The items across a step that keeps them. -/
private theorem it_keep {Gt : (Nat → Nat → Byte) → Nat → Nat → Byte} {Q : (Nat → Nat → Byte) → Prop}
    (h : I1It m mh g D Gt Q)
    (hk : ∀ e < len m, ∀ o < cfg.E, m'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o))) :
    I1It m m' g D Gt Q := by
  obtain ⟨G1, h1, h2, h3⟩ := h
  exact ⟨G1, h1, h2.keep hk, h3⟩

end

theorem B10553.leaf_8007a5f4_0 : LeafGoal B10553.plan B10553.plan.cuts[324]! (B10553.plan.leaves 0x8007a5f4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  refine ⟨by simp, by dsimp only; simp only [bPh]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .sd2) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hB' := bI1_of hsl' hlv hl26
  have g15 : m'.reg (Fin.ofNat 32 15) = w D := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 15]; show (Sym.init 0 272 8).eval _ = _
    exact slot_init hsl (by simp [I1.slots, i1D, i1B, lvSlots])
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, b, kb, hpre, he, hst.1, hlv, hL, hsl', it_keep hP hst.2,
      regs_run_keep hm' (by rfl) hb, ?_⟩
    have hr' := regs_run_keep hm' (l := [(11, w (b2s m D g s)), (23, w (b2e m D g s)), (25, pm m)])
      (by rfl) (by simpa [I1.regs] using hr)
    simp only [I1.regs, RegsAre] at hr' ⊢
    exact ⟨hr'.1, g15, hr'.2.1, hr'.2.2.1, trivial⟩
  · simp only [bPh]; rw [hB, hB']; omega

/-- A run's register, its symbolic value read off the leaf's state. -/
local macro "rsym " h:ident : tactic =>
  `(tactic| simp only [SState.reg, reduceIte, Nat.reduceEqDiff, List.getD_eq_getElem?_getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at $h:ident)

private theorem w_div_self {x : Nat} (h0 : 0 < x) (hx : x < 2 ^ 64) : w x / w x = 1#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, w_toNat hx, Nat.div_self h0]; rfl

private theorem w_ne0 {x : Nat} (h0 : 0 < x) (hx : x < 2 ^ 64) : w x ≠ 0 := by
  intro h; have := congrArg BitVec.toNat h; rw [w_toNat hx] at this; simp at this; omega

/-- `F - 1 - a + 1 = F - a` in words. -/
private theorem w_sub1_add {F a : Nat} (ha : a < F) (hF : F < 2 ^ 64) : w (F - 1) - w a + 1#64 = w (F - a) := by
  rw [w_sub (by omega) (by omega), show (1#64) = w 1 from rfl, w_add]; congr 1; omega

/-- The frame copy at `+53960`, kept by a run from `SF` writing below it. -/
private theorem vc_keepF {ss : SState} {m mh m' : Machine} (hm : Match (envF cfg m mh) ss m')
    (hr : 0 < ss.regions.length)
    (hw : (ss.mem.all fun x => x.r != 0 || decide (x.off + x.n ≤ 53960)) = true)
    (hc : Common cfg m mh) (h : Pre cfg m) {x : Nat} {G : Nat → Nat → Byte} (hv : VCopy m mh 53960 x G) :
    VCopy m m' 53960 x G :=
  fr_keep (lo := 0) (hi := 53960) (by simp only [cfg_fs]; omega) (.inr (Nat.le_refl _))
    (fun j hj _ => frame_keep_hi hm hr hw hc h (by omega) hj) hv

private theorem iF_lt15 {m : Machine} {g D s : Nat} (hlv : LvOk m g D) (hL5 : 512 ≤ lS m D g)
    (hsq : IsSqrt (lS m D g) s) (hl : len m < 2 ^ 26) : iF m D g s < 2 ^ 15 :=
  ipFind_lt hsq hL5 (by have := lS_bounds hlv; omega)

private theorem w_shr1 {x : Nat} (hx : x < 2 ^ 64) : w x >>> ((1#64).toNat % 64) = w (x / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, w_toNat hx, w_toNat (x := x / 2) (by omega), Nat.shiftRight_eq_div_pow]; rfl

private theorem w_eq0 {x : Nat} (hx : x < 2 ^ 64) : w x = 0#64 ↔ x = 0 := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; rwa [w_toNat hx] at this
  · rintro rfl; rfl

private theorem w_sub104 {x b : Nat} (h : b ≤ x) (hx : 104 * x < 2 ^ 64) :
    w (104 * x) + w b * w (2 ^ 64 - 104) = w (104 * (x - b)) := by
  have hn : w (2 ^ 64 - 104) = -(w 104) := by decide
  rw [hn, BitVec.mul_neg, w_mul, ← BitVec.sub_eq_add_neg, w_sub (by omega) (by omega)]
  congr 1; rw [Nat.mul_sub]; omega

theorem B10553.leaf_8007a600_0 : LeafGoal B10553.plan B10553.plan.cuts[325]! (B10553.plan.leaves 0x8007a600)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq⟩ := hL
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r11, r15, r23, r25, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  refine ⟨by simp, by dsimp only; simp only [bPh]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl0 := slotsAre_keep hm' (by decide) (by rfl) hsl
  have f216 : FrameU64 m' (frame cfg m) 216 (w (b2s m D g s)) :=
    frameU64_val hm' (by decide) (sv := .var 11) rfl (by decide) (by rw [Sym.eval_var, v 11 (by decide), r11])
  have f256 : FrameU64 m' (frame cfg m) 256 (w (b2e m D g s)) :=
    frameU64_val hm' (by decide) (sv := .var 23) rfl (by decide) (by rw [Sym.eval_var, v 23 (by decide), r23])
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .ph) :=
    slots_sub (L := (216, w (b2s m D g s)) :: (256, w (b2e m D g s)) :: I1.slots m g D s .sd2)
      ⟨f216, f256, hsl0⟩ (by
        intro p hp
        simp only [I1.slots, i1P, List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hp ⊢
        rcases hp with h | (h | h) | h <;> simp [h])
  have hB' := bI1_of hsl' hlv hl26
  have hkr : ∀ r ∈ [9, 15, 18, 23, 25, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have g11 : m'.reg (Fin.ofNat 32 11) = w (1 - 0) := by rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; rfl
  have g12 : m'.reg (Fin.ofNat 32 12) = fp m (53672 + 40 * 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 12]; simp [envF, entryEnv]; rfl
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, 0, b, kb, hpre, he, hst.1, hlv, ⟨hL5, hsq, by omega⟩, hsl',
      it_keep hP hst.2, ?_, ?_⟩
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [I1.regs, RegsAre]
      exact ⟨g11, g12, (hkr 15 (by simp)).trans r15, (hkr 23 (by simp)).trans r23,
        (hkr 25 (by simp)).trans r25, trivial⟩
  · simp only [bPh, bPf, rN1]
    rw [hB, hB', g11]
    simp only [Nat.sub_zero, w, BitVec.toNat_ofNat]
    omega

theorem B10553.leaf_8007a624_0 : LeafGoal B10553.plan B10553.plan.cuts[326]! (B10553.plan.leaves 0x8007a624)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq⟩ := hL
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r19, r24, r25, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  refine ⟨by simp, by dsimp only; simp only [bPh]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl0 : SlotsAre mh (frame cfg m) (i1P m g D s ++ (ipPull m g D s).tail) :=
    slots_sub hsl (by
      intro p hp
      simp only [I1.slots, i1L, List.mem_append] at hp ⊢
      rcases hp with h | h
      · exact .inl (.inl h)
      · exact .inr (List.mem_of_mem_tail h))
  have hsl1 := slotsAre_keep hm' (by decide) (by rfl) hsl0
  have f0 : FrameU64 m' (frame cfg m) 53672 (w (iF m D g s - 1)) :=
    frameU64_val hm' (by decide) (sv := .var 24) rfl (by decide) (by rw [Sym.eval_var, v 24 (by decide), r24])
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .pn) :=
    slots_sub (L := (53672, w (iF m D g s - 1)) :: (i1P m g D s ++ (ipPull m g D s).tail)) ⟨f0, hsl1⟩ (by
      intro p hp
      simp only [I1.slots, List.mem_append, List.mem_cons] at hp ⊢
      rcases hp with h | h
      · exact .inr (.inl h)
      · simp only [ipPull, List.mem_cons, List.tail_cons] at h ⊢
        rcases h with h | h
        · exact .inl h
        · exact .inr (.inr h))
  have hB' := bI1_of hsl' hlv hl26
  have hkr : ∀ r ∈ [9, 18, 25, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl <;> rfl
  have g11 : m'.reg (Fin.ofNat 32 11) = w (1 - 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; show (Sym.init 0 376 8).eval _ = _
    exact slot_init hsl (by simp [I1.slots, i1L])
  have g15 : m'.reg (Fin.ofNat 32 15) = w D := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 15]; show (Sym.init 0 272 8).eval _ = _
    exact slot_init hsl (by simp [I1.slots, i1L, i1P, i1D, i1B, lvSlots])
  have g23 : m'.reg (Fin.ofNat 32 23) = w (b2e m D g s) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 23]; show (Sym.init 0 256 8).eval _ = _
    exact slot_init hsl (by simp [I1.slots, i1L, i1P])
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, 0, b, kb, hpre, he, hst.1, hlv, ⟨hL5, hsq, by omega⟩, hsl',
      it_keep hP hst.2, ?_, ?_⟩
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [I1.regs, RegsAre]
      exact ⟨g11, g15, g23, (hkr 25 (by simp)).trans r25, trivial⟩
  · simp only [bPh, bPf, rN1]
    rw [hB, hB', g11]
    simp only [w, BitVec.toNat_ofNat]
    omega

theorem B10553.leaf_8007a658_1 : LeafGoal B10553.plan B10553.plan.cuts[327]! (B10553.plan.leaves 0x8007a658)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha⟩ := hL
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r11, r15, r23, r25, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 11 (by decide), r11] at c1
  obtain rfl : a = 0 := by
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · rfl
    · exact absurd c1 (by decide)
  refine ⟨by simp, by dsimp only; simp only [bPf]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr : ∀ r ∈ [9, 15, 18, 23, 25, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have g11 : m'.reg (Fin.ofNat 32 11) = w (1 - 1) := by rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; rfl
  have g12 : m'.reg (Fin.ofNat 32 12) = fp m (53672 + 40 * 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 12]; simp [envF, entryEnv]; rfl
  have r11' : mh.reg (Fin.ofNat 32 11) = 1#64 := r11
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, 1, b, kb, hpre, he, hst.1, hlv, ⟨hL5, hsq, by omega⟩, hsl',
      it_keep hP hst.2, ?_, ?_⟩
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [I1.regs, RegsAre]
      exact ⟨g11, g12, (hkr 15 (by simp)).trans r15, (hkr 23 (by simp)).trans r23,
        (hkr 25 (by simp)).trans r25, trivial⟩
  · simp only [bPf, rN1]
    rw [hB, hB', g11, r11']
    simp only [w, BitVec.toNat_ofNat]
    omega

theorem B10553.leaf_8007a6cc_0 : LeafGoal B10553.plan B10553.plan.cuts[329]! (B10553.plan.leaves 0x8007a6cc)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hl26 := len_lt hpre
  have hF := iF_le_len hlv hL5 hsq
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r23, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have h408 : (408, w (iF m D g s)) ∈ I1.slots m g D s .pd := by simp [I1.slots, i1L]
  have s408 : (Sym.init 0 408 8).eval (envF cfg m mh) = w (iF m D g s) := slot_init hsl h408
  have u408 : MergeInPlace.u64 mh (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl h408), w_toNat (by omega)]
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 19 (by decide), r19, s408,
    beq_iff_eq] at c1
  have haF' : a + 1 = iF m D g s := by
    rw [show (1#64) = w 1 from rfl, w_add] at c1
    have := congrArg BitVec.toNat c1
    rwa [w_toNat (by omega), w_toNat (by omega)] at this
  refine ⟨by simp, by dsimp only; simp only [bPl]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr : ∀ r ∈ [9, 18, 25, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl <;> rfl
  have g19 : m'.reg (Fin.ofNat 32 19) = w (iF m D g s) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 19]
    show (Sym.bin .add (.var 19) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 19 (by decide), r19]
    rw [← haF']; exact w_add a 1
  have g24 : m'.reg (Fin.ofNat 32 24) = w (iF m D g s - 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 24]
    show (Sym.bin .add (.var 20) (.var 19)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 19 (by decide), v 20 (by decide), r19, r20, w_add]
    congr 1; omega
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, b, kb, hpre, he, hst.1, hlv, ⟨hL5, hsq⟩, hsl',
      it_keep hP hst.2, ?_, ?_⟩
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [I1.regs, RegsAre]
      exact ⟨g19, g24, (hkr 25 (by simp)).trans r25, trivial⟩
  · simp only [bPl, bPh, inDone, rN1]
    rw [hB, hB', u408, r19, w_toNat (by omega)]
    omega

theorem B10553.leaf_8007a6cc_1 : LeafGoal B10553.plan B10553.plan.cuts[329]! (B10553.plan.leaves 0x8007a6cc)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hl26 := len_lt hpre
  have hF := iF_le_len hlv hL5 hsq
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r23, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have h408 : (408, w (iF m D g s)) ∈ I1.slots m g D s .pd := by simp [I1.slots, i1L]
  have s408 : (Sym.init 0 408 8).eval (envF cfg m mh) = w (iF m D g s) := slot_init hsl h408
  have u408 : MergeInPlace.u64 mh (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl h408), w_toNat (by omega)]
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 19 (by decide), r19, s408,
    bne_iff_ne, ne_eq] at c1
  have haF' : a + 1 < iF m D g s := by
    refine Nat.lt_of_le_of_ne (by omega) fun h => c1 ?_
    rw [← h]; exact w_add a 1
  refine ⟨by simp, by dsimp only; simp only [bPl]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hB' := bI1_of hsl' hlv hl26
  have u408' : MergeInPlace.u64 m' (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' h408), w_toNat (by omega)]
  have hkr : ∀ r ∈ [9, 18, 20, 23, 25, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have g19 : m'.reg (Fin.ofNat 32 19) = w (a + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 19]
    show (Sym.bin .add (.var 19) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 19 (by decide), r19]
    exact w_add a 1
  have g24 : m'.reg (Fin.ofNat 32 24) = w (iF m D g s - 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 24]
    show (Sym.bin .add (.var 20) (.var 19)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 19 (by decide), v 20 (by decide), r19, r20, w_add]
    congr 1; omega
  have g26 : m'.reg (Fin.ofNat 32 26) = neg (a + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 26]
    show (Sym.bin .add (.var 26) (.lit 18446744073709551615)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 26 (by decide), r26]
    exact neg_succ (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a + 1, b, kb, hpre, he, hst.1, hlv, ⟨hL5, hsq, by omega, haF'⟩, hsl',
      it_keep hP hst.2, ?_, ?_⟩
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [I1.regs, RegsAre]
      refine ⟨g19, (hkr 20 (by simp)).trans (r20.trans (by congr 1)), (hkr 23 (by simp)).trans r23,
        g24, (hkr 25 (by simp)).trans r25, g26, trivial⟩
  · simp only [bPl, inPre, inDone, rN1]
    rw [hB, hB', u408, u408', g19, r19, w_toNat (by omega), w_toNat (by omega)]
    omega

private theorem a700_ne {F a : Nat} (ha : a < F) (hF : F < 2 ^ 64) :
    ¬ (w (F - 1) - w a + 1#64 == w 0) = true := by
  rw [w_sub (by omega) (by omega), show (1#64) = w 1 from rfl, w_add, beq_iff_eq]
  intro h
  have := congrArg BitVec.toNat h
  rw [w_toNat (by omega), w_toNat (by omega)] at this
  omega

-- infeasible (arithmetic)
theorem B10553.leaf_8007a700_0 : LeafGoal B10553.plan B10553.plan.cuts[331]! (B10553.plan.leaves 0x8007a700)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hF := iF_le_len hlv hL5 hsq
  have hl26 := len_lt hpre
  simp only [I1.regs, RegsAre] at hr
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 19 (by decide), hr.1,
    v 23 (by decide), v 24 (by decide), hr.2.2.1, hr.2.2.2.1] at c1
  exact absurd c1 (a700_ne haF (by omega))

-- infeasible (arithmetic)
theorem B10553.leaf_8007a700_1 : LeafGoal B10553.plan B10553.plan.cuts[331]! (B10553.plan.leaves 0x8007a700)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hF := iF_le_len hlv hL5 hsq
  have hl26 := len_lt hpre
  simp only [I1.regs, RegsAre] at hr
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 19 (by decide), hr.1,
    v 23 (by decide), v 24 (by decide), hr.2.2.1, hr.2.2.2.1] at c1
  exact absurd c1 (a700_ne haF (by omega))

theorem B10553.leaf_8007a700_2 : LeafGoal B10553.plan B10553.plan.cuts[331]! (B10553.plan.leaves 0x8007a700)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hF := iF_le_len hlv hL5 hsq
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have h408 : (408, w (iF m D g s)) ∈ I1.slots m g D s .pv := by simp [I1.slots, i1L]
  have s408 : (Sym.init 0 408 8).eval (envF cfg m mh) = w (iF m D g s) := slot_init hsl h408
  refine ⟨by simp, by dsimp only; simp only [bPl]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have g20 := ZesuExec.Fn.Rotate.reg_at hm' 20
  have g21 := ZesuExec.Fn.Rotate.reg_at hm' 21
  have g22 := ZesuExec.Fn.Rotate.reg_at hm' 22
  rsym g20; rsym g21; rsym g22
  simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 19 (by decide), v 23 (by decide),
    v 24 (by decide), r19, r23, r24, s408] at g20 g21 g22
  have hFa : 0 < iF m D g s - a := by omega
  rw [w_sub1_add haF (by omega), w_sub (by omega) (by omega), BitVec.sub_zero, if_neg (w_ne0 hFa (by omega)),
    w_div_self hFa (by omega)] at g20 g21
  rw [w_sub1_add haF (by omega)] at g22
  simp only [show BitVec.ult (1#64) (1#64) = false from rfl, Bool.false_eq_true, reduceIte, BitVec.add_zero] at g20 g21
  replace g20 : m'.reg (Fin.ofNat 32 20) = w 1 := by rw [g20]; decide
  replace g21 : m'.reg (Fin.ofNat 32 21) = w 1 := by rw [g21]; decide
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr : ∀ r ∈ [9, 18, 19, 23, 24, 25, 26, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have u408 : MergeInPlace.u64 mh (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl h408), w_toNat (by omega)]
  have u408' : MergeInPlace.u64 m' (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' h408), w_toNat (by omega)]
  obtain ⟨G1, hG1, hS, hV⟩ := hP
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, b, kb, hpre, he, hst.1, hlv, ⟨hL5, hsq, ha1, haF⟩, hsl',
      ⟨G1, hG1, hS.keep hst.2, vc_keepF hm' (by decide) (by decide) hcom hpre hV⟩, ?_, ?_⟩
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [I1.regs, RegsAre]
      exact ⟨(hkr 19 (by simp)).trans r19, g20, g21, g22, (hkr 23 (by simp)).trans r23,
        (hkr 24 (by simp)).trans r24, (hkr 25 (by simp)).trans r25, (hkr 26 (by simp)).trans r26, trivial⟩
  · simp only [bPl, inPre, rN1]
    rw [hB, hB', u408, u408', hkr 19 (by simp), r19, w_toNat (by omega)]
    omega

theorem B10553.leaf_8007a734_0 : LeafGoal B10553.plan B10553.plan.cuts[332]! (B10553.plan.leaves 0x8007a734)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hF := iF_le_len hlv hL5 hsq
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have h408 : (408, w (iF m D g s)) ∈ I1.slots m g D s .pl := by simp [I1.slots, i1L]
  refine ⟨by simp, by dsimp only; simp only [bPl]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have g20 := ZesuExec.Fn.Rotate.reg_at hm' 20
  rsym g20
  simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 21 (by decide), v 22 (by decide),
    r21, r22, w_sub (by omega : 1 ≤ iF m D g s - a) (by omega)] at g20
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr : ∀ r ∈ [9, 18, 19, 21, 23, 24, 25, 26, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have u408 : MergeInPlace.u64 mh (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl h408), w_toNat (by omega)]
  have u408' : MergeInPlace.u64 m' (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' h408), w_toNat (by omega)]
  obtain ⟨G1, hG1, hS, hV⟩ := hP
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, b, kb, hpre, he, hst.1, hlv, ⟨hL5, hsq, ha1, haF⟩, hsl',
      ⟨G1, hG1, hS.keep hst.2, vc_keepF hm' (by decide) (by decide) hcom hpre hV⟩, ?_, ?_⟩
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [I1.regs, RegsAre]
      exact ⟨(hkr 19 (by simp)).trans r19, g20.trans (by congr 1), (hkr 21 (by simp)).trans r21,
        (hkr 23 (by simp)).trans r23, (hkr 24 (by simp)).trans r24, (hkr 25 (by simp)).trans r25,
        (hkr 26 (by simp)).trans r26, trivial⟩
  · simp only [bPl, inPre, rN1]
    rw [hB, hB', u408, u408', hkr 19 (by simp), r19, w_toNat (by omega)]
    omega

theorem B10553.leaf_8007a750_0 : LeafGoal B10553.plan B10553.plan.cuts[333]! (B10553.plan.leaves 0x8007a750)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have haF1 : a < iF m D g s := by omega
  have hF := iF_le_len hlv hL5 hsq
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have h408 : (408, w (iF m D g s)) ∈ I1.slots m g D s .pr := by simp [I1.slots, i1L]
  refine ⟨by simp, by dsimp only; simp only [bPl]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have g20 := ZesuExec.Fn.Rotate.reg_at hm' 20
  rsym g20
  simp only [Sym.eval_var, v 22 (by decide), r22] at g20
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr : ∀ r ∈ [9, 18, 19, 21, 23, 24, 25, 26, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have u408 : MergeInPlace.u64 mh (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl h408), w_toNat (by omega)]
  have u408' : MergeInPlace.u64 m' (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' h408), w_toNat (by omega)]
  obtain ⟨G1, hG1, hS, hV, -⟩ := hP
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, b, kb, hpre, he, hst.1, hlv, ⟨hL5, hsq, ha1, haF1⟩, hsl',
      ⟨G1, hG1, hS.keep hst.2, vc_keepF hm' (by decide) (by decide) hcom hpre hV⟩, ?_, ?_⟩
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [I1.regs, RegsAre]
      exact ⟨(hkr 19 (by simp)).trans r19, g20, (hkr 21 (by simp)).trans r21,
        (hkr 23 (by simp)).trans r23, (hkr 24 (by simp)).trans r24, (hkr 25 (by simp)).trans r25,
        (hkr 26 (by simp)).trans r26, trivial⟩
  · simp only [bPl, inPre, rN1]
    rw [hB, hB', u408, u408', hkr 19 (by simp), r19, w_toNat (by omega)]
    omega

/-- The `pr` comparator's result is `true` (distinct keys): `(a0 & 1) = 0` is impossible. -/
private theorem pr_true {m mh : Machine} {g D s a b kb : Nat} (hpre : Pre cfg m) (hlv : LvOk m g D)
    (hL : I1.L m g D s a b kb .pr) (hP : I1.P m mh g D s a b kb .pr) :
    mh.reg (Fin.ofNat 32 10) = 1#64 := by
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  obtain ⟨G1, hG1, -, -, h10⟩ := hP
  have hFL := ipFind_le hsq hL5
  have := ip_strict (x := iF m D g s - a - 2) (y := iF m D g s - a - 1) hpre hlv hG1 (by omega)
    (by simp only [iF] at *; omega)
  rw [show Fin.ofNat 32 10 = (10 : Fin 32) from rfl, h10, this]; rfl

-- infeasible (distinct keys)
theorem B10553.leaf_8007a750_1 : LeafGoal B10553.plan B10553.plan.cuts[333]! (B10553.plan.leaves 0x8007a750)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide),
    pr_true hpre hlv hL hP] at c1
  exact absurd c1 (by decide)

-- infeasible (distinct keys)
theorem B10553.leaf_8007a750_2 : LeafGoal B10553.plan B10553.plan.cuts[333]! (B10553.plan.leaves 0x8007a750)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide),
    pr_true hpre hlv hL hP] at c1
  exact absurd c1 (by decide)

-- infeasible (arithmetic)
theorem B10553.leaf_8007a7cc_0 : LeafGoal B10553.plan B10553.plan.cuts[337]! (B10553.plan.leaves 0x8007a7cc)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  simp only [I1.regs, RegsAre] at hr
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, v 22 (by decide), hr.2.2.2.1] at c1
  exact absurd c1 (by decide)

-- infeasible (arithmetic)
theorem B10553.leaf_8007a7cc_2 : LeafGoal B10553.plan B10553.plan.cuts[337]! (B10553.plan.leaves 0x8007a7cc)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hF := iF_le_len hlv hL5 hsq
  have hl26 := len_lt hpre
  simp only [I1.regs, RegsAre] at hr
  obtain ⟨r19, r20, r21, r22, r23, r24, r25, r26, -⟩ := hr
  obtain ⟨G1, hG1, hS, hV, h10⟩ := hP
  have r10 : mh.reg (Fin.ofNat 32 10) = 0#64 := by
    rw [show Fin.ofNat 32 10 = (10 : Fin 32) from rfl, h10]; simp [ltR, ltBy, MergeInPlace.lexLt_irrefl]; rfl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide),
    v 19 (by decide), v 20 (by decide), v 21 (by decide), v 22 (by decide), v 24 (by decide),
    r10, r19, r20, r21, r22, r24, BitVec.zero_shiftLeft, BitVec.zero_sshiftRight, BitVec.zero_and,
    BitVec.zero_add] at c2
  rw [w_sub (by omega) (by omega), w_sub (by omega) (by omega),
    show iF m D g s - 1 - (iF m D g s - a - 1) - a = 0 by omega] at c2
  exact absurd c2 (by decide)

theorem B10553.leaf_8007a7cc_1 : LeafGoal B10553.plan B10553.plan.cuts[337]! (B10553.plan.leaves 0x8007a7cc)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hF := iF_le_len hlv hL5 hsq
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  obtain ⟨G1, hG1, hS, hV, h10⟩ := hP
  have r10 : mh.reg (Fin.ofNat 32 10) = 0#64 := by
    rw [show Fin.ofNat 32 10 = (10 : Fin 32) from rfl, h10]; simp [ltR, ltBy, MergeInPlace.lexLt_irrefl]; rfl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have h408 : (408, w (iF m D g s)) ∈ I1.slots m g D s .pq := by simp [I1.slots, i1L]
  have s384 : (Sym.init 0 384 8).eval (envF cfg m mh) = ptr m + w 104 :=
    slot_init hsl (by simp [I1.slots, i1L, i1P, i1D, i1B, lvSlots])
  refine ⟨by simp, by dsimp only; simp only [bPl]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have g10 := ZesuExec.Fn.Rotate.reg_at hm' 10
  have g11 := ZesuExec.Fn.Rotate.reg_at hm' 11
  have g12 := ZesuExec.Fn.Rotate.reg_at hm' 12
  have g20 := ZesuExec.Fn.Rotate.reg_at hm' 20
  have g21 := ZesuExec.Fn.Rotate.reg_at hm' 21
  rsym g10; rsym g11; rsym g12; rsym g20; rsym g21
  simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide),
    v 20 (by decide), v 21 (by decide), v 22 (by decide), v 24 (by decide), v 26 (by decide), v 27 (by decide),
    r10, r20, r21, r22, r24, r26, r27, s384] at g10 g11 g12 g20 g21
  simp only [BitVec.zero_shiftLeft, BitVec.zero_sshiftRight, BitVec.zero_and, BitVec.zero_add] at g10 g11 g20
  replace g10 : m'.reg (Fin.ofNat 32 10) = ip m (iF m D g s - a) := by
    rw [g10, ptr_mul, add_w_add]; congr 2; omega
  replace g11 : m'.reg (Fin.ofNat 32 11) = w a := by
    rw [g11, w_sub (by omega) (by omega)]; congr 1; omega
  replace g12 : m'.reg (Fin.ofNat 32 12) = w (iF m D g s - 1 - a) := by
    rw [g12, BitVec.add_comm, neg_add_w (by omega), w_sub (by omega) (by omega)]
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr : ∀ r ∈ [9, 18, 19, 23, 24, 25, 26, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have u408 : MergeInPlace.u64 mh (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl h408), w_toNat (by omega)]
  have u408' : MergeInPlace.u64 m' (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' h408), w_toNat (by omega)]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, b, kb, hpre, he, hst.1, hlv, ⟨hL5, hsq, ha1, haF⟩, hsl',
      ⟨G1, hG1, hS.keep hst.2, trivial⟩, ?_, ?_⟩
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [I1.regs, RegsAre]
      exact ⟨g10, g11, g12, (hkr 19 (by simp)).trans r19, g20, (hkr 23 (by simp)).trans r23,
        (hkr 24 (by simp)).trans r24, (hkr 25 (by simp)).trans r25, (hkr 26 (by simp)).trans r26, trivial⟩
  · simp only [bPl, inPre, inR2h, rN1]
    rw [hB, hB', u408, u408', hkr 19 (by simp), r19, w_toNat (by omega)]
    have := iF_lt15 hlv hL5 hsq hl26
    omega

theorem B10553.leaf_8007a868_0 : LeafGoal B10553.plan B10553.plan.cuts[340]! (B10553.plan.leaves 0x8007a868)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hF := iF_le_len hlv hL5 hsq
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r10, r11, r12, r19, r20, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have h408 : (408, w (iF m D g s)) ∈ I1.slots m g D s .r2h := by simp [I1.slots, i1L]
  have s384 : (Sym.init 0 384 8).eval (envF cfg m mh) = ptr m + w 104 :=
    slot_init hsl (by simp [I1.slots, i1L, i1P, i1D, i1B, lvSlots])
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 19 (by decide), r19,
    w_shr1 (show a < 2 ^ 64 by omega), beq_iff_eq, w_eq0 (show a / 2 < 2 ^ 64 by omega)] at c1
  refine ⟨by simp, by dsimp only; simp only [bPl]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have g13 := ZesuExec.Fn.Rotate.reg_at hm' 13
  rsym g13
  simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 24 (by decide), v 27 (by decide), r24, r27] at g13
  rw [w_mul, Nat.mul_comm] at g13
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr : ∀ r ∈ [9, 10, 11, 18, 19, 20, 23, 24, 25, 26, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have u408 : MergeInPlace.u64 mh (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl h408), w_toNat (by omega)]
  have u408' : MergeInPlace.u64 m' (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' h408), w_toNat (by omega)]
  obtain ⟨G1, hG1, hS, -⟩ := hP
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, b, kb, hpre, he, hst.1, hlv, ⟨hL5, hsq, ha1, haF⟩, hsl',
      ⟨G1, hG1, ?_, trivial⟩, ?_, ?_⟩
    · simp only [rv2, c1, revG1_zero]; exact hS.keep hst.2
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [I1.regs, RegsAre]
      exact ⟨(hkr 10 (by simp)).trans r10, (hkr 11 (by simp)).trans r11, g13,
        (hkr 19 (by simp)).trans r19, (hkr 20 (by simp)).trans r20, (hkr 23 (by simp)).trans r23,
        (hkr 24 (by simp)).trans r24, (hkr 25 (by simp)).trans r25, (hkr 26 (by simp)).trans r26, trivial⟩
  · simp only [bPl, inR2h, inR3s, rN1]
    rw [hB, hB', u408, u408', hkr 19 (by simp), r19, w_toNat (by omega)]
    have := iF_lt15 hlv hL5 hsq hl26
    omega

theorem B10553.leaf_8007a868_1 : LeafGoal B10553.plan B10553.plan.cuts[340]! (B10553.plan.leaves 0x8007a868)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hF := iF_le_len hlv hL5 hsq
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r10, r11, r12, r19, r20, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have h408 : (408, w (iF m D g s)) ∈ I1.slots m g D s .r2h := by simp [I1.slots, i1L]
  have s384 : (Sym.init 0 384 8).eval (envF cfg m mh) = ptr m + w 104 :=
    slot_init hsl (by simp [I1.slots, i1L, i1P, i1D, i1B, lvSlots])
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 19 (by decide), r19,
    w_shr1 (show a < 2 ^ 64 by omega), bne_iff_ne, ne_eq, w_eq0 (show a / 2 < 2 ^ 64 by omega)] at c1
  refine ⟨by simp, by dsimp only; simp only [bPl]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have g12 := ZesuExec.Fn.Rotate.reg_at hm' 12
  have g13 := ZesuExec.Fn.Rotate.reg_at hm' 13
  have g14 := ZesuExec.Fn.Rotate.reg_at hm' 14
  have g15 := ZesuExec.Fn.Rotate.reg_at hm' 15
  have g16 := ZesuExec.Fn.Rotate.reg_at hm' 16
  have g17 := ZesuExec.Fn.Rotate.reg_at hm' 17
  rsym g12; rsym g13; rsym g14; rsym g15; rsym g16; rsym g17
  simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 9 (by decide), v 12 (by decide),
    v 19 (by decide), v 24 (by decide), v 27 (by decide), r9, r12, r19, r24, r27, s384] at g12 g13 g14 g15 g16 g17
  rw [ptr_mul, add_w_add, show 104 + 104 * (iF m D g s - 1 - a) = 104 * (iF m D g s - a + 0) by omega]
    at g12
  rw [w_mul, Nat.mul_comm] at g13
  rw [w_shr1 (by omega)] at g14
  rw [ptr_mul, add_w_add, show 0 + 104 * (iF m D g s - 1) = 104 * (iF m D g s - 1 - 0) by omega] at g16
  rw [w_mul, show (104#64) = w 104 from rfl, w_add, show (iF m D g s - 1) * 104 + 104 = 104 * iF m D g s by omega]
    at g17
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr : ∀ r ∈ [9, 10, 11, 18, 19, 20, 23, 24, 25, 26, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have u408 : MergeInPlace.u64 mh (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl h408), w_toNat (by omega)]
  have u408' : MergeInPlace.u64 m' (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' h408), w_toNat (by omega)]
  obtain ⟨G1, hG1, hS, -⟩ := hP
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, 0, kb, hpre, he, hst.1, hlv, ⟨hL5, hsq, ha1, haF, by omega⟩, hsl',
      ⟨G1, hG1, ?_, trivial⟩, ?_, ?_⟩
    · simp only [rv2, revG1_zero]; exact hS.keep hst.2
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [I1.regs, RegsAre]
      exact ⟨(hkr 10 (by simp)).trans r10, (hkr 11 (by simp)).trans r11, g12, g13, g14, g15, g16, g17,
        (hkr 19 (by simp)).trans r19, (hkr 20 (by simp)).trans r20, (hkr 23 (by simp)).trans r23,
        (hkr 24 (by simp)).trans r24, (hkr 25 (by simp)).trans r25, (hkr 26 (by simp)).trans r26, trivial⟩
  · simp only [bPl, inR2h, inR2, rN1]
    rw [hB, hB', u408, u408', hkr 19 (by simp), r19, g14, g15, w_toNat (by omega), w_toNat (by omega)]
    have := iF_lt15 hlv hL5 hsq hl26
    simp only [BitVec.toNat_ofNat]
    omega

theorem B10553.leaf_8007a894_0 : LeafGoal B10553.plan B10553.plan.cuts[341]! (B10553.plan.leaves 0x8007a894)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, hab⟩ := hL
  have hF := iF_le_len hlv hL5 hsq
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r10, r11, r12, r13, r14, r15, r16, r17, r19, r20, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have h408 : (408, w (iF m D g s)) ∈ I1.slots m g D s .r2o := by simp [I1.slots, i1L]
  refine ⟨by simp, by dsimp only; simp only [bPl]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have g5 := ZesuExec.Fn.Rotate.reg_at hm' 5
  have g6 := ZesuExec.Fn.Rotate.reg_at hm' 6
  have g7 := ZesuExec.Fn.Rotate.reg_at hm' 7
  rsym g5; rsym g6; rsym g7
  simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 12 (by decide),
    v 15 (by decide), v 16 (by decide), v 17 (by decide), v 18 (by decide), r9, r12, r15, r16, r17, r18] at g5 g6 g7
  rw [w_sub104 (by omega) (by omega), add_w_add, Nat.zero_add] at g5
  replace g6 : m'.reg (Fin.ofNat 32 6) = ip m (iF m D g s - a + b) + w 0 := by rw [g6]; simp
  replace g7 : m'.reg (Fin.ofNat 32 7) = ip m (iF m D g s - 1 - b) + w 0 := by rw [g7]; simp
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr : ∀ r ∈ [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> rfl
  have u408 : MergeInPlace.u64 mh (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl h408), w_toNat (by omega)]
  have u408' : MergeInPlace.u64 m' (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' h408), w_toNat (by omega)]
  obtain ⟨G1, hG1, hS, -⟩ := hP
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, b, 0, hpre, he, hst.1, hlv, ⟨hL5, hsq, ha1, haF, hab, by omega⟩, hsl',
      ⟨G1, hG1, ?_, trivial⟩, ?_, ?_⟩
    · simp only [xchB_zero]; exact hS.keep hst.2
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [I1.regs, RegsAre]
      exact ⟨g5, g6, g7, (hkr 10 (by simp)).trans r10, (hkr 11 (by simp)).trans r11, (hkr 12 (by simp)).trans r12,
        (hkr 13 (by simp)).trans r13, (hkr 14 (by simp)).trans r14, (hkr 15 (by simp)).trans r15,
        (hkr 16 (by simp)).trans r16, (hkr 17 (by simp)).trans r17,
        (hkr 19 (by simp)).trans r19, (hkr 20 (by simp)).trans r20, (hkr 23 (by simp)).trans r23,
        (hkr 24 (by simp)).trans r24, (hkr 25 (by simp)).trans r25, (hkr 26 (by simp)).trans r26, trivial⟩
  · simp only [bPl, inR2, inR2b, rN1]
    rw [hB, hB', u408, u408', hkr 19 (by simp), r19, hkr 14 (by simp), hkr 15 (by simp), r14, r15,
      show m'.reg 5 = _ from g5, show m'.reg 7 = _ from g7]
    rw [w_toNat (by omega), w_toNat (by omega), w_toNat (by omega)]
    have := iF_lt15 hlv hL5 hsq hl26
    have h104 : ip m (iF m D g s - b) - (ip m (iF m D g s - 1 - b) + w 0) = w 104 := by
      have e : ip m (iF m D g s - b) = w 104 + ip m (iF m D g s - 1 - b) := by
        rw [BitVec.add_comm (w 104), add_w_add]; show ptr m + w _ = _; congr 2; omega
      rw [BitVec.add_zero, e, BitVec.add_sub_cancel]
    rw [h104, w_toNat (by omega)]
    omega

theorem B10553.leaf_8007a8d4_0 : LeafGoal B10553.plan B10553.plan.cuts[343]! (B10553.plan.leaves 0x8007a8d4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hF := iF_le_len hlv hL5 hsq
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r10, r11, r13, r19, r20, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have h408 : (408, w (iF m D g s)) ∈ I1.slots m g D s .r3s := by simp [I1.slots, i1L]
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 11 (by decide), r11,
    w_shr1 (show a < 2 ^ 64 by omega), beq_iff_eq, w_eq0 (show a / 2 < 2 ^ 64 by omega)] at c1
  refine ⟨by simp, by dsimp only; simp only [bPl]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr : ∀ r ∈ [9, 18, 19, 20, 23, 25, 26, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have u408 : MergeInPlace.u64 mh (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl h408), w_toNat (by omega)]
  have u408' : MergeInPlace.u64 m' (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' h408), w_toNat (by omega)]
  obtain ⟨G1, hG1, hS, -⟩ := hP
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, b, kb, hpre, he, hst.1, hlv, ⟨hL5, hsq, ha1, haF⟩, hsl',
      ⟨G1, hG1, ?_, trivial⟩, ?_, ?_⟩
    · have hS' := hS.keep hst.2
      simp only [rv2, c1, revG1_zero] at hS'; exact hS'
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [I1.regs, RegsAre]
      exact ⟨(hkr 19 (by simp)).trans r19, (hkr 20 (by simp)).trans r20, (hkr 23 (by simp)).trans r23,
        (hkr 25 (by simp)).trans r25, (hkr 26 (by simp)).trans r26, trivial⟩
  · simp only [bPl, inR3s, inDone, rN1]
    rw [hB, hB', u408, u408', hkr 19 (by simp), r19, w_toNat (by omega)]
    omega

theorem B10553.leaf_8007a8d4_1 : LeafGoal B10553.plan B10553.plan.cuts[343]! (B10553.plan.leaves 0x8007a8d4)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hF := iF_le_len hlv hL5 hsq
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r10, r11, r13, r19, r20, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have h408 : (408, w (iF m D g s)) ∈ I1.slots m g D s .r3s := by simp [I1.slots, i1L]
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 11 (by decide), r11,
    w_shr1 (show a < 2 ^ 64 by omega), bne_iff_ne, ne_eq, w_eq0 (show a / 2 < 2 ^ 64 by omega)] at c1
  refine ⟨by simp, by dsimp only; simp only [bPl]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have g11 := ZesuExec.Fn.Rotate.reg_at hm' 11
  have g12 := ZesuExec.Fn.Rotate.reg_at hm' 12
  have g13 := ZesuExec.Fn.Rotate.reg_at hm' 13
  have g14 := ZesuExec.Fn.Rotate.reg_at hm' 14
  rsym g11; rsym g12; rsym g13; rsym g14
  simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 9 (by decide), v 11 (by decide),
    v 13 (by decide), r9, r11, r13, w_shr1 (show a < 2 ^ 64 by omega)] at g11 g12 g13 g14
  rw [show (104#64) = w 104 from rfl, w_add, show 104 * (iF m D g s - 1) + 104 = 104 * iF m D g s by omega] at g13
  rw [add_w_add, show 0 + 104 * (iF m D g s - 1) = 104 * (iF m D g s - 1 - 0) by omega] at g14
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr : ∀ r ∈ [9, 10, 18, 19, 20, 23, 24, 25, 26, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have u408 : MergeInPlace.u64 mh (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl h408), w_toNat (by omega)]
  have u408' : MergeInPlace.u64 m' (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' h408), w_toNat (by omega)]
  obtain ⟨G1, hG1, hS, -⟩ := hP
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, 0, kb, hpre, he, hst.1, hlv, ⟨hL5, hsq, ha1, haF, by omega⟩, hsl',
      ⟨G1, hG1, ?_, trivial⟩, ?_, ?_⟩
    · simp only [rv3, revG1_zero]; exact hS.keep hst.2
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [I1.regs, RegsAre, Nat.add_zero]
      exact ⟨(hkr 10 (by simp)).trans r10, g11, g12, g13, g14,
        (hkr 19 (by simp)).trans r19, (hkr 20 (by simp)).trans r20, (hkr 23 (by simp)).trans r23,
        (hkr 24 (by simp)).trans r24, (hkr 25 (by simp)).trans r25, (hkr 26 (by simp)).trans r26, trivial⟩
  · simp only [bPl, inR3s, inR3, rN1]
    rw [hB, hB', u408, u408', hkr 19 (by simp), r19, g11, g12, w_toNat (by omega), w_toNat (by omega)]
    have := iF_lt15 hlv hL5 hsq hl26
    simp only [BitVec.toNat_ofNat]
    omega

theorem B10553.leaf_8007a8e8_0 : LeafGoal B10553.plan B10553.plan.cuts[344]! (B10553.plan.leaves 0x8007a8e8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, hab⟩ := hL
  have hF := iF_le_len hlv hL5 hsq
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r10, r11, r12, r13, r14, r19, r20, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have h408 : (408, w (iF m D g s)) ∈ I1.slots m g D s .r3o := by simp [I1.slots, i1L]
  refine ⟨by simp, by dsimp only; simp only [bPl]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have g15 := ZesuExec.Fn.Rotate.reg_at hm' 15
  have g16 := ZesuExec.Fn.Rotate.reg_at hm' 16
  have g17 := ZesuExec.Fn.Rotate.reg_at hm' 17
  rsym g15; rsym g16; rsym g17
  simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 10 (by decide),
    v 12 (by decide), v 13 (by decide), v 14 (by decide), v 18 (by decide), r9, r10, r12, r13, r14, r18] at g15 g16 g17
  rw [w_sub104 (by omega) (by omega), add_w_add, Nat.zero_add] at g15
  replace g16 : m'.reg (Fin.ofNat 32 16) = ip m (iF m D g s - a + b) + w 0 := by rw [g16]; simp
  replace g17 : m'.reg (Fin.ofNat 32 17) = ip m (iF m D g s - 1 - b) + w 0 := by rw [g17]; simp
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr : ∀ r ∈ [9, 10, 11, 12, 13, 14, 18, 19, 20, 23, 24, 25, 26, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have u408 : MergeInPlace.u64 mh (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl h408), w_toNat (by omega)]
  have u408' : MergeInPlace.u64 m' (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' h408), w_toNat (by omega)]
  obtain ⟨G1, hG1, hS, -⟩ := hP
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, b, 0, hpre, he, hst.1, hlv, ⟨hL5, hsq, ha1, haF, hab, by omega⟩, hsl',
      ⟨G1, hG1, ?_, trivial⟩, ?_, ?_⟩
    · simp only [xchB_zero]; exact hS.keep hst.2
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [I1.regs, RegsAre]
      exact ⟨(hkr 10 (by simp)).trans r10, (hkr 11 (by simp)).trans r11, (hkr 12 (by simp)).trans r12,
        (hkr 13 (by simp)).trans r13, (hkr 14 (by simp)).trans r14, g15, g16, g17,
        (hkr 19 (by simp)).trans r19, (hkr 20 (by simp)).trans r20, (hkr 23 (by simp)).trans r23,
        (hkr 24 (by simp)).trans r24, (hkr 25 (by simp)).trans r25, (hkr 26 (by simp)).trans r26, trivial⟩
  · simp only [bPl, inR3, inR3b, rN1]
    rw [hB, hB', u408, u408', hkr 19 (by simp), r19, hkr 11 (by simp), hkr 12 (by simp), r11, r12, show m'.reg 15 = _ from g15, show m'.reg 17 = _ from g17]
    rw [w_toNat (by omega), w_toNat (by omega), w_toNat (by omega)]
    have := iF_lt15 hlv hL5 hsq hl26
    have h104 : ip m (iF m D g s - b) - (ip m (iF m D g s - 1 - b) + w 0) = w 104 := by
      have e : ip m (iF m D g s - b) = w 104 + ip m (iF m D g s - 1 - b) := by
        rw [BitVec.add_comm (w 104), add_w_add]; show ptr m + w _ = _; congr 2; omega
      rw [BitVec.add_zero, e, BitVec.add_sub_cancel]
    rw [h104, w_toNat (by omega)]
    omega

/-! ## Runs from the pull head (`SPl`) -/

section
variable {m mh m' : Machine} {lS : SState} {a : Nat}

/-- A run from `SPl` that leaves region 0 (`pull[a]`) alone keeps the frame from `pull` on. -/
private theorem pl_hi (h : Pre cfg m) (hc : Common cfg m mh)
    (hm : Match (envPl m mh) lS m') (hr : lS.regions.length = 2)
    (hb0 : ∀ j < 40, memByte (envPl m mh) lS.mem 0 j = (envPl m mh).byte0 0 j)
    (hso : SameOutside (InWritable (envPl m mh) SPl) mh m') :
    ∀ j, 53672 ≤ j → j < cfg.fs → m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
  intro j hj1 hj2
  have hfs := cfg.fs_le
  by_cases hW : InWritable (envPl m mh) SPl (frame cfg m + w j)
  · obtain ⟨r, R, j', hR, -, hj', he⟩ := hW
    rcases (show r = 0 ∨ r = 1 ∨ 2 ≤ r by omega) with rfl | rfl | hr'
    · have hj'' : j' < 40 := by simpa [envPl, entryEnv, Env.size] using hj'
      have hmem := hm.mem 0 j' (by omega) hj'
      rw [hb0 j' hj''] at hmem
      have hs' := hc.2.2.2.2.1 (cfg.stack - cfg.fs + j) (by omega)
      rw [← frame_eq_low h hj2, he] at hs'
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs'
      rw [he, hmem, hv]
      have e0 : (envPl m mh).byte0 0 j' = (mh.mem ((envPl m mh).base 0 + BitVec.ofNat 64 j')).getD 0 := rfl
      rw [e0, hv]; rfl
    · have hj'' : j' < 53672 := by simpa [envPl, entryEnv, Env.size] using hj'
      have he' : frame cfg m + w j = frame cfg m + w j' := by
        rw [he]; simp [envPl, entryEnv, Env.base, w]
      have := congrArg BitVec.toNat he'
      rw [frame_addr h hj2, frame_addr h (by omega)] at this
      omega
    · simp [SPl, entryState, List.getElem?_eq_none (show [pullR, frameLoR].length ≤ r by simp; omega)] at hR
  · exact hso _ hW

private theorem pl_sp (hc : Common cfg m mh) (hm : Match (envPl m mh) lS m') (h2 : lS.reg 2 = .ptr 1 0)
    (h8 : lS.reg 8 = .ptr 1 54800) : m'.reg 2 = mh.reg 2 ∧ m'.reg 8 = mh.reg 8 := by
  constructor
  · rw [show m'.reg 2 = m'.reg (Fin.ofNat 32 2) from rfl, ZesuExec.Fn.Rotate.reg_at hm 2, h2]
    simp [Sym.eval, envPl, entryEnv, Env.base, hc.2.1]
  · rw [show m'.reg 8 = m'.reg (Fin.ofNat 32 8) from rfl, ZesuExec.Fn.Rotate.reg_at hm 8, h8]
    simp only [Sym.eval_ptr, envPl, entryEnv, Env.base, List.getD_cons_zero, List.getD_cons_succ]
    rw [show mh.reg 8 = m.reg 2 from hc.2.2.1]; unfold frame
    exact ofInt_cancel _ 54800

/-- Slots kept by a run from `SPl`: below `pull` untouched by its writes, or from `pull` on. -/
private def plKeepB (ws : List Write) (off : Nat) : Bool :=
  (match slotR 1 off ws with | .keep => true | _ => false) && decide (off + 8 ≤ 53672) ||
    decide (53672 ≤ off) && decide (off + 8 ≤ 54800)

private theorem slotsAre_keepPl (h : Pre cfg m) (hm : Match (envPl m mh) lS m') (hr : lS.regions.length = 2)
    (hhi : ∀ j, 53672 ≤ j → j < cfg.fs → m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) :
    ∀ {L : List (Nat × Word)}, (L.all fun p => plKeepB lS.mem p.1) = true →
      SlotsAre mh (frame cfg m) L → SlotsAre m' (frame cfg m) L
  | [], _, _ => trivial
  | (o, v) :: L, hk, ⟨h1, h2⟩ => by
    simp only [List.all_cons, Bool.and_eq_true] at hk
    refine ⟨?_, slotsAre_keepPl h hm hr hhi hk.2 h2⟩
    have hk1 := hk.1
    simp only [plKeepB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk1
    rcases hk1 with ⟨hk1, hfs⟩ | ⟨hlo, hhi'⟩
    · exact plU64_keep1 hm hr (by split at hk1 <;> simp_all) hfs h1
    · intro t ht
      rw [hhi _ (by omega) (by simp only [cfg_fs]; omega)]
      exact h1 t ht

end

/-! ## `memcpy` and the comparator on the frame copy at `+53960` -/

section
variable {m mh m'' : Machine}

/-- `memcpy`'s `Pre` for item `e` into the frame element at `off`. -/
private theorem cpyF_pre {off : Nat} (hoff : off + 104 ≤ 0xd5a8) (h : Pre cfg m) (hc : Common cfg m mh)
    {G : Nat → Nat → Byte} (hI : SliceIs cfg.E (len m) (ptr m) mh G)
    {e : Nat} (he : e < len m) (h10 : mh.reg 10 = frame cfg m + w off) (h11 : mh.reg 11 = ip m e)
    (h12 : mh.reg 12 = w 104) (hra : RetAligned mh) : MemcpyPre mh := by
  have hfit := pre_hfit h
  have hram := pre_ram h
  have hfs := cfg.fs_le
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  simp only [cfgE] at hfit hram
  have h12' : (mh.reg 12).toNat = 104 := by rw [h12]; rfl
  refine cpy_pre hra hc.2.2.2.2.2.2 fun _ => ?_
  rw [h12']
  have hs := Nat.mul_le_mul_left 104 (show e + 1 ≤ len m by omega)
  have t10 : (mh.reg 10).toNat = (frame cfg m).toNat + off := by
    rw [h10]; exact frame_addr h (by simp only [cfg_fs]; omega)
  have t11 : (mh.reg 11).toNat = (ptr m).toNat + 104 * e := by rw [h11]; exact toNat_add_ofNat (by omega)
  refine ⟨⟨by omega, by omega⟩, fun i hi => ?_, ⟨by simp only [cfg_fs, cfg_stack] at *; unfold Layout.ramLo Layout.ramHi at *; omega,
    by simp only [cfg_fs, cfg_stack] at *; unfold Layout.ramLo Layout.ramHi at *; omega⟩, fun i hi => ?_⟩
  · rw [h11, add_w_add]; exact slice_some hI (by rw [cfgE]; omega)
  · rw [h10, add_w_add, frame_eq_low h (by simp only [cfg_fs]; omega)]
    exact hc.2.2.2.2.1 _ (by simp only [cfg_fs, cfg_stack] at *; omega)

/-- The comparator's `Pre` on item `e` (`a0`) and the frame element at `off` (`a1`). -/
private theorem callVF_pre {off : Nat} (hoff : off + 104 ≤ cfg.fs) (h : Pre cfg m) (hc : Common cfg m mh)
    {G : Nat → Nat → Byte} (hI : SliceIs cfg.E (len m) (ptr m) mh G) {e : Nat} (he : e < len m)
    (ha0 : mh.reg 10 = ip m e) (ha1 : mh.reg 11 = frame cfg m + w off)
    (hra : RetAligned mh) : BaLessThan.Pre mh := by
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  have hfit := pre_hfit h
  have hfs := cfg.fs_le
  have hdj := h.2.2.2.2.2.2.1
  unfold Disjoint at hdj; simp only at hdj
  have t0 : (ip m e + w 80).toNat = (ptr m).toNat + 104 * e + 80 := by
    rw [add_w_add]; have := field_toNat h he (j := 80) (by decide); rw [cfgE] at this; omega
  have t1 : (frame cfg m + w off + w 80).toNat = (frame cfg m).toNat + off + 80 := by
    rw [add_w_add, frame_addr h (by omega)]; omega
  refine call_pre_gen h hc ha0 ha1 t0 t1 (by have := field_ok h hI he; rwa [cfgE] at this)
    (field_ok_frame h hc (by omega)) ?_ ?_ ?_ hra
  all_goals simp only [cfg_fs, cfg_stack, cfgE] at *; omega

/-- After the comparator on item `e` (`a0`) and the frame element at `off` (`a1`). -/
private theorem callVF_post {off : Nat} (hoff : off + 104 ≤ cfg.fs) (h : Pre cfg m) (hc : Common cfg m mh)
    {G Gv : Nat → Nat → Byte} (hI : SliceIs cfg.E (len m) (ptr m) mh G) {e ev : Nat} (he : e < len m)
    (hv : FrIs m mh off Gv ev)
    (ha0 : mh.reg 10 = ip m e) (ha1 : mh.reg 11 = frame cfg m + w off)
    (hp : BaLessThan.Post mh m'' ∧ Fn.Preserved mh m'') :
    Common cfg m m'' ∧ SliceIs cfg.E (len m) (ptr m) m'' G ∧ FrIs m m'' off Gv ev ∧
      m''.reg 10 = BaLessThan.res (ltBy cfg.key (row cfg.E G e) (row cfg.E Gv ev)) ∧
      m''.pc = (mh.reg 1 &&& ~~~(1 : Word)) ∧ ∀ i ∈ calleeSaved, m''.reg i = mh.reg i := by
  have hfs := cfg.fs_le
  have hq := call_post_gen h hc hp
  refine ⟨hq.1, hI.keep fun e' he' o ho => hq.2.1 _ (fun hx => items_not_stack h (in_items h he' ho)
      (in_low_208 hx)), hv.keep fun e' he' o ho => hq.2.1 _ (fun hx => ?_), ?_, hq.2.2.2.1,
    hq.2.2.2.2⟩
  · obtain rfl : e' = 0 := by omega
    rw [add_w_add] at hx
    exact frame_off_call h (by simp only [cfgE] at *; omega) hx
  · rw [hq.2.2.1, ha0, ha1]
    have k1 := key_at hI he
    have k2 := key_at hv (show 0 < 1 by decide)
    rw [show ip m e = ptr m + w (cfg.E * e) by rw [cfgE]]
    rw [k1, show frame cfg m + w off = frame cfg m + w off + w (cfg.E * 0) by simp, k2]
    rfl

end

/-- `items.ptr - 104 + 104·x` is item `x - 1`. -/
private theorem pm_ip {m : Machine} {x : Nat} (hx : 1 ≤ x) : pm m + w x * w 104 = ip m (x - 1) := by
  rw [ptr_mul, BitVec.add_assoc, show 104 * x = 104 + 104 * (x - 1) by omega, ← w_add, ← BitVec.add_assoc (w _),
    show w (2 ^ 64 - 104) + w 104 = 0 by decide]; simp

theorem B10553.leaf_8007a668_0 : LeafGoal B10553.plan B10553.plan.cuts[328]! (B10553.plan.leaves 0x8007a668)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha⟩ := hL
  have hl26 := len_lt hpre
  have hF15 := iF_lt15 hlv hL5 hsq hl26
  have hF2 : 2 ≤ iF m D g s := Nat.le_trans (two_le_ipBuf hsq hL5) ipBuf_le_find
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r11, r12, r15, r23, r25, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have h12 : mh.reg 12 = frame cfg m + w (53672 + 40 * a) := r12
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval] at c1
  obtain rfl : a = 1 := by
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · simp only [pl_init hsl h12 (off := 0) (v := w (iF m D g s - 1)) (by simp [I1.slots, ipPull]),
        pl_init hsl h12 (off := 8) (v := w 0) (by simp [I1.slots, ipPull]),
        w_ult (a := 0) (b := iF m D g s - 1) (by omega) (by omega)] at c1
      simp at c1; omega
    · rfl
  refine ⟨by simp, by dsimp only; simp only [bPf]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hsp := pl_sp hcom hm' rfl rfl
  obtain ⟨hc', hout⟩ := stepPl hpre hcom (by omega) h12 hm' rfl hso hsp.1 hsp.2
  have hhi := pl_hi hpre hcom hm' rfl (by intro j hj; simp [memByte, Write.covers]) hso
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .pn) := slotsAre_keepPl hpre hm' rfl hhi (by rfl) hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr : ∀ r ∈ [9, 11, 15, 18, 23, 25, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨G1, hG1, hS, -⟩ := hP
  have hS' : SliceIs cfg.E (len m) (ptr m) m' G1 := hS.keep fun e he o ho => hout _ (by
    rintro ⟨j, hj, hq⟩; exact items_not_frame hpre he ho (by simp only [cfg_fs]; omega) hq)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, 1, b, kb, hpre, he, hc', hlv, ⟨hL5, hsq, Nat.le_refl _⟩, hsl',
      ⟨G1, hG1, hS', trivial⟩, ?_, ?_⟩
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [I1.regs, RegsAre]
      exact ⟨(hkr 11 (by simp)).trans r11, (hkr 15 (by simp)).trans r15, (hkr 23 (by simp)).trans r23,
        (hkr 25 (by simp)).trans r25, trivial⟩
  · simp only [bPf, rN1]
    rw [hB, hB', hkr 11 (by simp), r11]
    simp only [w, BitVec.toNat_ofNat]
    omega

-- infeasible (arithmetic)
theorem B10553.leaf_8007a668_1 : LeafGoal B10553.plan B10553.plan.cuts[328]! (B10553.plan.leaves 0x8007a668)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha⟩ := hL
  have hl26 := len_lt hpre
  have hF15 := iF_lt15 hlv hL5 hsq hl26
  have hF2 : 2 ≤ iF m D g s := Nat.le_trans (two_le_ipBuf hsq hL5) ipBuf_le_find
  have h12 : mh.reg 12 = frame cfg m + w (53672 + 40 * a) := hr.2.1
  have c1 := hc _ List.mem_cons_self
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval] at c1 c2
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · simp only [pl_init hsl h12 (off := 0) (v := w (iF m D g s - 1)) (by simp [I1.slots, ipPull]),
      pl_init hsl h12 (off := 8) (v := w 0) (by simp [I1.slots, ipPull]),
      w_ult (a := 0) (b := iF m D g s - 1) (by omega) (by omega),
      w_ult (a := iF m D g s - 1) (b := 0) (by omega) (by omega)] at c1 c2
    simp at c1 c2
  · simp only [pl_init hsl h12 (off := 0) (v := w 0) (by simp [I1.slots, ipPull]),
      pl_init hsl h12 (off := 8) (v := w 0) (by simp [I1.slots, ipPull])] at c1 c2
    exact absurd c2 (by decide)

-- infeasible (arithmetic)
theorem B10553.leaf_8007a668_2 : LeafGoal B10553.plan B10553.plan.cuts[328]! (B10553.plan.leaves 0x8007a668)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha⟩ := hL
  have hl26 := len_lt hpre
  have hF15 := iF_lt15 hlv hL5 hsq hl26
  have hF2 : 2 ≤ iF m D g s := Nat.le_trans (two_le_ipBuf hsq hL5) ipBuf_le_find
  have h12 : mh.reg 12 = frame cfg m + w (53672 + 40 * a) := hr.2.1
  have c1 := hc _ List.mem_cons_self
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval] at c1 c2
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · simp only [pl_init hsl h12 (off := 0) (v := w (iF m D g s - 1)) (by simp [I1.slots, ipPull]),
      pl_init hsl h12 (off := 8) (v := w 0) (by simp [I1.slots, ipPull]),
      w_ult (a := 0) (b := iF m D g s - 1) (by omega) (by omega),
      w_ult (a := iF m D g s - 1) (b := 0) (by omega) (by omega)] at c1 c2
    simp at c1 c2
  · simp only [pl_init hsl h12 (off := 0) (v := w 0) (by simp [I1.slots, ipPull]),
      pl_init hsl h12 (off := 8) (v := w 0) (by simp [I1.slots, ipPull])] at c1 c2
    exact absurd c2 (by decide)

-- infeasible (arithmetic)
theorem B10553.leaf_8007a668_3 : LeafGoal B10553.plan B10553.plan.cuts[328]! (B10553.plan.leaves 0x8007a668)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha⟩ := hL
  have hl26 := len_lt hpre
  have hF15 := iF_lt15 hlv hL5 hsq hl26
  have hF2 : 2 ≤ iF m D g s := Nat.le_trans (two_le_ipBuf hsq hL5) ipBuf_le_find
  have h12 : mh.reg 12 = frame cfg m + w (53672 + 40 * a) := hr.2.1
  have c1 := hc _ List.mem_cons_self
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval] at c1 c2
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · simp only [pl_init hsl h12 (off := 0) (v := w (iF m D g s - 1)) (by simp [I1.slots, ipPull]),
      pl_init hsl h12 (off := 8) (v := w 0) (by simp [I1.slots, ipPull]),
      Sym.eval_lit, pl_init hsl h12 (off := 16) (v := w (iF m D g s)) (by simp [I1.slots, ipPull]),
      w_ult (a := iF m D g s) (b := 2) (by omega) (by omega)] at c1 c2
    simp at c2
    omega
  · simp only [pl_init hsl h12 (off := 0) (v := w 0) (by simp [I1.slots, ipPull]),
      pl_init hsl h12 (off := 8) (v := w 0) (by simp [I1.slots, ipPull])] at c1 c2
    exact absurd c1 (by decide)

theorem B10553.leaf_8007a668_4 : LeafGoal B10553.plan B10553.plan.cuts[328]! (B10553.plan.leaves 0x8007a668)[4]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha⟩ := hL
  have hl26 := len_lt hpre
  have hF := iF_le_len hlv hL5 hsq
  have hF2 : 2 ≤ iF m D g s := Nat.le_trans (two_le_ipBuf hsq hL5) ipBuf_le_find
  have hF15 := iF_lt15 hlv hL5 hsq hl26
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r11, r12, r15, r23, r25, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have h12 : mh.reg 12 = frame cfg m + w (53672 + 40 * a) := r12
  have c1 := hc _ List.mem_cons_self
  obtain rfl : a = 0 := by
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · rfl
    · rw [SBool.eval, pl_init hsl h12 (off := 8) (v := w 0) (by simp [I1.slots, ipPull]),
        pl_init hsl h12 (off := 0) (v := w 0) (by simp [I1.slots, ipPull])] at c1
      exact absurd c1 (by decide)
  have v : ∀ i < 32, (envPl m mh).vars i = mh.reg (Fin.ofNat 32 i) := fun _ _ => rfl
  have e0 : (Sym.init 0 0 8).eval (envPl m mh) = w (iF m D g s - 1) := pl_init hsl h12 (by simp [I1.slots, ipPull])
  have e8 : (Sym.init 0 8 8).eval (envPl m mh) = w 0 := pl_init hsl h12 (by simp [I1.slots, ipPull])
  have e16 : (Sym.init 0 16 8).eval (envPl m mh) = w (iF m D g s) := pl_init hsl h12 (by simp [I1.slots, ipPull])
  refine ⟨by simp, by dsimp only; simp only [bPf]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hsp := pl_sp hcom hm' rfl rfl
  obtain ⟨hc', hout⟩ := stepPl hpre hcom (by omega) h12 hm' rfl hso hsp.1 hsp.2
  have hhi := pl_hi hpre hcom hm' rfl (by intro j hj; simp [memByte, Write.covers]) hso
  have hsl0 := slotsAre_keepPl hpre hm' rfl hhi (by rfl) hsl
  have f368 : FrameU64 m' (frame cfg m) 368 (fp m 53672) :=
    plU64_val1 hm' rfl (sv := .ptr 0 0) rfl (by decide) (by simp [Sym.eval, envPl, entryEnv, Env.base, h12])
  have f376 : FrameU64 m' (frame cfg m) 376 (w 1) :=
    plU64_val1 hm' rfl (sv := .var 11) rfl (by decide) (by rw [Sym.eval_var, v 11 (by decide), r11])
  have f400 : FrameU64 m' (frame cfg m) 400 (w 0) := plU64_val1 hm' rfl (sv := .init 0 8 8) rfl (by decide) e8
  have f408 : FrameU64 m' (frame cfg m) 408 (w (iF m D g s)) :=
    plU64_val1 hm' rfl (sv := .init 0 16 8) rfl (by decide) e16
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .pe) := by
    simp only [I1.slots, i1L, List.append_assoc]
    simp only [I1.slots] at hsl0
    exact slots_sub (L := (368, fp m 53672) :: (376, w 1) :: (400, w 0) :: (408, w (iF m D g s)) ::
      (i1P m g D s ++ ipPull m g D s)) ⟨f368, f376, f400, f408, hsl0⟩ (by
        intro p hp
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
        rcases hp with h | (h | h | h | h) | h <;> simp [h])
  have hB' := bI1_of hsl' hlv hl26
  have hkr : ∀ r ∈ [9, 18, 25, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl <;> rfl
  have g19 : m'.reg (Fin.ofNat 32 19) = w 1 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 19]; rfl
  have g20 : m'.reg (Fin.ofNat 32 20) = w (iF m D g s - 1) := by rw [ZesuExec.Fn.Rotate.reg_at hm' 20]; exact e0
  have g23 : m'.reg (Fin.ofNat 32 23) = w 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 23]; exact e8
  have g24 : m'.reg (Fin.ofNat 32 24) = w (iF m D g s - 1) := by rw [ZesuExec.Fn.Rotate.reg_at hm' 24]; exact e0
  have g26 : m'.reg (Fin.ofNat 32 26) = neg 1 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 26]; rfl
  have u408' : MergeInPlace.u64 m' (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame f408, w_toNat (by omega)]
  obtain ⟨G1, hG1, hS, -⟩ := hP
  have hS' : SliceIs cfg.E (len m) (ptr m) m' G1 := hS.keep fun e he o ho => hout _ (by
    rintro ⟨j, hj, hq⟩; exact items_not_frame hpre he ho (by simp only [cfg_fs]; omega) hq)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, 1, b, kb, hpre, he, hc', hlv, ⟨hL5, hsq, Nat.le_refl _, by omega⟩, hsl',
      ⟨G1, hG1, hS', trivial⟩, ?_, ?_⟩
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [I1.regs, RegsAre]
      exact ⟨g19, g20, g23, g24, (hkr 25 (by simp)).trans r25, g26, trivial⟩
  · simp only [bPf, bPl, inPre, rN1]
    rw [hB, hB', u408', g19, r11]
    simp only [w, BitVec.toNat_ofNat]
    omega

theorem B10553.leaf_8007a6e8_0 : LeafGoal B10553.plan B10553.plan.cuts[330]! (B10553.plan.leaves 0x8007a6e8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hl26 := len_lt hpre
  have hF := iF_le_len hlv hL5 hsq
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  refine ⟨by simp, by dsimp only; simp only [bPl]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have g11 := ZesuExec.Fn.Rotate.reg_at hm' 11
  rsym g11
  simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 20 (by decide), v 25 (by decide), v 27 (by decide),
    r20, r25, r27] at g11
  rw [pm_ip (by omega), show iF m D g s - a - 1 = iF m D g s - a - 1 from rfl] at g11
  have g1 : m'.reg (Fin.ofNat 32 1) = w 0x8007a700 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = frame cfg m + w 53960 := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.ptr 0 53960).eval _ = _
    simp [Sym.eval, envF, entryEnv, Env.base]
  have g12 : m'.reg 12 = w 104 := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]; rfl
  have hkr : ∀ r ∈ [9, 18, 19, 20, 23, 24, 25, 26, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨G1, hG1, hS, -⟩ := hP
  have hs' : SliceIs cfg.E (len m) (ptr m) m' G1 := hS.keep hst.2
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyF_pre (e := iF m D g s - a - 1) (by decide) hpre hst.1 hs' (by omega) g10 g11 g12
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hV'', -, hsk, hrk⟩ := cpy_fr (off := 53960) (e := iF m D g s - a - 1) (by decide) hpre hst.1 hpost hs'
                (by omega) g10 g11 g12
  all_goals have hpc'' : m''.pc.toNat = 0x8007a700 := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' : SlotsAre m'' (frame cfg m) (I1.slots m g D s .pv) := hsk (by simp [I1.slots, i1L, i1P, i1D, i1B, lvSlots, ipPull]) hsl'
  · exact hpc''
  · refine i1F_iff.mpr ⟨g, D, s, a, b, kb, hpre, hpc'', hcom'', hlv, ⟨hL5, hsq, ha1, haF⟩, hS'',
      ⟨G1, hG1, hI'', hV''⟩, ?_, ?_⟩
    · simp only [pwBase, RegsAre]
      exact ⟨(hrk _).trans ((hkr 9 (by simp)).trans r9), (hrk _).trans ((hkr 18 (by simp)).trans r18),
        (hrk _).trans ((hkr 27 (by simp)).trans r27), trivial⟩
    · simp only [I1.regs, RegsAre]
      exact ⟨(hrk _).trans ((hkr 19 (by simp)).trans r19), (hrk _).trans ((hkr 20 (by simp)).trans r20),
        (hrk _).trans ((hkr 23 (by simp)).trans r23), (hrk _).trans ((hkr 24 (by simp)).trans r24),
        (hrk _).trans ((hkr 25 (by simp)).trans r25), (hrk _).trans ((hkr 26 (by simp)).trans r26), trivial⟩
  · have h408 : (408, w (iF m D g s)) ∈ I1.slots m g D s .pv := by simp [I1.slots, i1L]
    have hF15 := iF_lt15 hlv hL5 hsq hl26
    simp only [bPl, inPre, rN1, Callee.memcpy]
    rw [bI1_of hS'' hlv hl26, hB, MergeInPlace.u64_frame (SlotsAre.get hS'' h408),
      MergeInPlace.u64_frame (SlotsAre.get hsl h408), (hrk _).trans ((hkr 19 (by simp)).trans r19), r19,
      w_toNat (by omega), w_toNat (by omega)]
    omega

theorem B10553.leaf_8007a734_1 : LeafGoal B10553.plan B10553.plan.cuts[332]! (B10553.plan.leaves 0x8007a734)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hF := iF_le_len hlv hL5 hsq
  have hl26 := len_lt hpre
  have hF15 := iF_lt15 hlv hL5 hsq hl26
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have h408 : (408, w (iF m D g s)) ∈ I1.slots m g D s .pl := by simp [I1.slots, i1L]
  have hsub : w (iF m D g s - a) - w 1 = w (iF m D g s - a - 1) := w_sub (by omega) (by omega)
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 21 (by decide), v 22 (by decide),
    v 23 (by decide), r21, r22, r23, hsub, w_ult (a := 0) (b := iF m D g s - a - 1) (by omega) (by omega),
    decide_eq_true_eq] at c1
  refine ⟨by simp, by dsimp only; simp only [bPl]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have g1 : m'.reg (Fin.ofNat 32 1) = w 0x8007a750 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 := ZesuExec.Fn.Rotate.reg_at hm' 10
  have g22 := ZesuExec.Fn.Rotate.reg_at hm' 22
  rsym g10; rsym g22
  simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 21 (by decide), v 22 (by decide), v 25 (by decide),
    v 27 (by decide), r21, r22, r25, r27, hsub] at g10 g22
  rw [pm_ip (by omega)] at g10
  have g10' : m'.reg 10 = ip m (iF m D g s - a - 2) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, g10,
      show iF m D g s - a - 1 - 1 = iF m D g s - a - 2 by omega]
  have g11 : m'.reg 11 = frame cfg m + w 53960 := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.ptr 0 53960).eval _ = _
    simp [Sym.eval, envF, entryEnv, Env.base]
  have hkr : ∀ r ∈ [9, 18, 19, 20, 21, 23, 24, 25, 26, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨G1, hG1, hS, hV⟩ := hP
  have hs' : SliceIs cfg.E (len m) (ptr m) m' G1 := hS.keep hst.2
  have hV' := vc_keepF hm' (by decide) (by decide) hcom hpre hV
  have hR' : RegsAre m' (pwBase m ++ I1.regs m g D s a 1 kb .pr) := by
    rw [regsAre_append]
    simp only [pwBase, I1.regs, RegsAre]
    exact ⟨⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩,
      (hkr 19 (by simp)).trans r19, (hkr 20 (by simp)).trans r20, (hkr 21 (by simp)).trans r21, g22,
      (hkr 23 (by simp)).trans r23, (hkr 24 (by simp)).trans r24, (hkr 25 (by simp)).trans r25,
      (hkr 26 (by simp)).trans r26, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callVF_pre (by simp only [cfg_fs]; omega) hpre hst.1 hs' (e := iF m D g s - a - 2) (by omega) g10' g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := callVF_post (off := 53960) (e := iF m D g s - a - 2) (by simp only [cfg_fs]; omega) hpre hst.1 hs' (by omega) hV' g10' g11 hpost
  · rw [hq'.2.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hR'' := regsW_call hq'.2.2.2.2.2 rfl hR'
    rw [regsAre_append] at hR''
    exact i1F_iff.mpr ⟨g, D, s, a, 1, kb, hpre,
      by rw [hq'.2.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hq'.1, hlv, ⟨hL5, hsq, ha1, by omega⟩, slotsW_call hpre hst.1 hpost hsl' rfl,
      ⟨G1, hG1, hq'.2.1, hq'.2.2.1, hq'.2.2.2.1⟩, hR''.1, hR''.2⟩
  · have hsl'' := slotsW_call hpre hst.1 hpost hsl' rfl
    have hR'' := regsW_call hq'.2.2.2.2.2 rfl hR'
    have p19 : m''.reg (Fin.ofNat 32 19) = w a := regsAre_get hR'' (by simp [I1.regs])
    simp only [bPl, inPre, rN1, ltC, BaLessThan.bound]
    rw [bI1_of hsl'' hlv hl26, hB, MergeInPlace.u64_frame (SlotsAre.get hsl'' h408),
      MergeInPlace.u64_frame (SlotsAre.get hsl h408), p19, r19, w_toNat (by omega), w_toNat (by omega)]
    omega

theorem B10553.leaf_8007a7ac_0 : LeafGoal B10553.plan B10553.plan.cuts[336]! (B10553.plan.leaves 0x8007a7ac)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hF := iF_le_len hlv hL5 hsq
  have hl26 := len_lt hpre
  have hF15 := iF_lt15 hlv hL5 hsq hl26
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have h408 : (408, w (iF m D g s)) ∈ I1.slots m g D s .pb := by simp [I1.slots, i1L]
  refine ⟨by simp, by dsimp only; simp only [bPl]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have g1 : m'.reg (Fin.ofNat 32 1) = w 0x8007a7cc := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 := ZesuExec.Fn.Rotate.reg_at hm' 10
  have g22 := ZesuExec.Fn.Rotate.reg_at hm' 22
  rsym g10; rsym g22
  simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 9 (by decide), v 20 (by decide),
    v 21 (by decide), v 27 (by decide), r9, r20, r21, r27, w_shr1 (show 1 < 2 ^ 64 by decide)] at g10 g22
  have g10' : m'.reg 10 = ip m (iF m D g s - a - 1) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, g10, show (1 : Nat) / 2 = 0 from rfl,
      show w 0 * w 104 = 0#64 by decide, BitVec.add_zero, ptr_mul, add_w_add]
    simp
  have g11 : m'.reg 11 = frame cfg m + w 53960 := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.ptr 0 53960).eval _ = _
    simp [Sym.eval, envF, entryEnv, Env.base]
  have hkr : ∀ r ∈ [9, 18, 19, 20, 21, 23, 24, 25, 26, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨G1, hG1, hS, hV⟩ := hP
  have hs' : SliceIs cfg.E (len m) (ptr m) m' G1 := hS.keep hst.2
  have hV' := vc_keepF hm' (by decide) (by decide) hcom hpre hV
  have hR' : RegsAre m' (pwBase m ++ I1.regs m g D s a b kb .pq) := by
    rw [regsAre_append]
    simp only [pwBase, I1.regs, RegsAre]
    exact ⟨⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩,
      (hkr 19 (by simp)).trans r19, (hkr 20 (by simp)).trans r20, (hkr 21 (by simp)).trans r21, g22,
      (hkr 23 (by simp)).trans r23, (hkr 24 (by simp)).trans r24, (hkr 25 (by simp)).trans r25,
      (hkr 26 (by simp)).trans r26, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callVF_pre (by simp only [cfg_fs]; omega) hpre hst.1 hs' (e := iF m D g s - a - 1) (by omega) g10' g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := callVF_post (off := 53960) (e := iF m D g s - a - 1) (by simp only [cfg_fs]; omega) hpre hst.1 hs' (by omega) hV' g10' g11 hpost
  · rw [hq'.2.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hR'' := regsW_call hq'.2.2.2.2.2 rfl hR'
    rw [regsAre_append] at hR''
    exact i1F_iff.mpr ⟨g, D, s, a, b, kb, hpre,
      by rw [hq'.2.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hq'.1, hlv, ⟨hL5, hsq, ha1, haF⟩, slotsW_call hpre hst.1 hpost hsl' rfl,
      ⟨G1, hG1, hq'.2.1, hq'.2.2.1, hq'.2.2.2.1⟩, hR''.1, hR''.2⟩
  · have hsl'' := slotsW_call hpre hst.1 hpost hsl' rfl
    have hR'' := regsW_call hq'.2.2.2.2.2 rfl hR'
    have p19 : m''.reg (Fin.ofNat 32 19) = w a := regsAre_get hR'' (by simp [I1.regs])
    simp only [bPl, inPre, rN1, ltC, BaLessThan.bound]
    rw [bI1_of hsl'' hlv hl26, hB, MergeInPlace.u64_frame (SlotsAre.get hsl'' h408),
      MergeInPlace.u64_frame (SlotsAre.get hsl h408), p19, r19, w_toNat (by omega), w_toNat (by omega)]
    omega

end ZesuExec.Fn.SortBlock.C10553
