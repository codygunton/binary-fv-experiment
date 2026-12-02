import ZesuExec.Fn.SortBlock.C10553.IpLeafLib

/-!
# `sort.block.block__anon_10553`: the in-place level's pull-out leaves (S28, P2)
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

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

theorem B10553.leaf_3724_0 : LeafGoal B10553.plan B10553.plan.cuts[324]! (B10553.plan.leaves addr% B10553 + 0x3724)[0]! := by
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

theorem B10553.leaf_3730_0 : LeafGoal B10553.plan B10553.plan.cuts[325]! (B10553.plan.leaves addr% B10553 + 0x3730)[0]! := by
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

theorem B10553.leaf_3754_0 : LeafGoal B10553.plan B10553.plan.cuts[326]! (B10553.plan.leaves addr% B10553 + 0x3754)[0]! := by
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

theorem B10553.leaf_3788_1 : LeafGoal B10553.plan B10553.plan.cuts[327]! (B10553.plan.leaves addr% B10553 + 0x3788)[1]! := by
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

theorem B10553.leaf_37fc_0 : LeafGoal B10553.plan B10553.plan.cuts[329]! (B10553.plan.leaves addr% B10553 + 0x37fc)[0]! := by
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

theorem B10553.leaf_37fc_1 : LeafGoal B10553.plan B10553.plan.cuts[329]! (B10553.plan.leaves addr% B10553 + 0x37fc)[1]! := by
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
theorem B10553.leaf_3830_0 : LeafGoal B10553.plan B10553.plan.cuts[331]! (B10553.plan.leaves addr% B10553 + 0x3830)[0]! := by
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
theorem B10553.leaf_3830_1 : LeafGoal B10553.plan B10553.plan.cuts[331]! (B10553.plan.leaves addr% B10553 + 0x3830)[1]! := by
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

theorem B10553.leaf_3830_2 : LeafGoal B10553.plan B10553.plan.cuts[331]! (B10553.plan.leaves addr% B10553 + 0x3830)[2]! := by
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

theorem B10553.leaf_3864_0 : LeafGoal B10553.plan B10553.plan.cuts[332]! (B10553.plan.leaves addr% B10553 + 0x3864)[0]! := by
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

theorem B10553.leaf_3880_0 : LeafGoal B10553.plan B10553.plan.cuts[333]! (B10553.plan.leaves addr% B10553 + 0x3880)[0]! := by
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
theorem B10553.leaf_3880_1 : LeafGoal B10553.plan B10553.plan.cuts[333]! (B10553.plan.leaves addr% B10553 + 0x3880)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide),
    pr_true hpre hlv hL hP] at c1
  exact absurd c1 (by decide)

-- infeasible (distinct keys)
theorem B10553.leaf_3880_2 : LeafGoal B10553.plan B10553.plan.cuts[333]! (B10553.plan.leaves addr% B10553 + 0x3880)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide),
    pr_true hpre hlv hL hP] at c1
  exact absurd c1 (by decide)

-- infeasible (arithmetic)
theorem B10553.leaf_38fc_0 : LeafGoal B10553.plan B10553.plan.cuts[337]! (B10553.plan.leaves addr% B10553 + 0x38fc)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  simp only [I1.regs, RegsAre] at hr
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, v 22 (by decide), hr.2.2.2.1] at c1
  exact absurd c1 (by decide)

-- infeasible (arithmetic)
theorem B10553.leaf_38fc_2 : LeafGoal B10553.plan B10553.plan.cuts[337]! (B10553.plan.leaves addr% B10553 + 0x38fc)[2]! := by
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

theorem B10553.leaf_38fc_1 : LeafGoal B10553.plan B10553.plan.cuts[337]! (B10553.plan.leaves addr% B10553 + 0x38fc)[1]! := by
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

theorem B10553.leaf_3998_0 : LeafGoal B10553.plan B10553.plan.cuts[340]! (B10553.plan.leaves addr% B10553 + 0x3998)[0]! := by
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

theorem B10553.leaf_3998_1 : LeafGoal B10553.plan B10553.plan.cuts[340]! (B10553.plan.leaves addr% B10553 + 0x3998)[1]! := by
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

theorem B10553.leaf_39c4_0 : LeafGoal B10553.plan B10553.plan.cuts[341]! (B10553.plan.leaves addr% B10553 + 0x39c4)[0]! := by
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

theorem B10553.leaf_3a04_0 : LeafGoal B10553.plan B10553.plan.cuts[343]! (B10553.plan.leaves addr% B10553 + 0x3a04)[0]! := by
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

theorem B10553.leaf_3a04_1 : LeafGoal B10553.plan B10553.plan.cuts[343]! (B10553.plan.leaves addr% B10553 + 0x3a04)[1]! := by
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

theorem B10553.leaf_3a18_0 : LeafGoal B10553.plan B10553.plan.cuts[344]! (B10553.plan.leaves addr% B10553 + 0x3a18)[0]! := by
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

/-! ## The reversals' byte loops (`B10553+0x39d8`, `B10553+0x3a2c`) -/

private theorem p2b_xchB_comm {a b : Nat} (k : Nat) (G : Nat → Nat → Byte) (h : a ≠ b) :
    xchB a b k G = xchB b a k G := by
  funext e o; simp only [xchB]
  by_cases h1 : e = a
  · subst h1; simp [h]
  · simp [h1]

private theorem p2b_gap {m : Machine} {x y k d : Nat} (h : 104 * y = 104 * x + k + d) :
    ip m y - (ip m x + w k) = w d := by
  simp only [ip]; rw [add_w_add, h, ← add_w_add, BitVec.add_comm _ (w d), BitVec.add_sub_cancel]

private theorem p2b_rev {lo n i x y : Nat} (hi : 2 * (i + 1) ≤ n) (hx : x = lo + n - 1 - i) (hy : y = lo + i)
    (G : Nat → Nat → Byte) (e o : Nat) (ho : o < 104) :
    xchB x y 104 (revG1 lo n i G) e o = revG1 lo n (i + 1) G e o := by
  subst hx hy; rw [revG_step hi]; simp only [xchB, if_pos ho]
  by_cases h1 : e = lo + i
  · rw [if_neg (by omega), if_pos h1, if_pos h1]
  · by_cases h2 : e = lo + n - 1 - i
    · rw [if_pos h2, if_neg h1, if_pos h2]
    · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2]

private theorem p2b_ip_succ (m : Machine) (k : Nat) : ip m k + w 104 = ip m (k + 1) := by
  simp only [ip]; rw [add_w_add]; congr 2

private theorem p2b_ip_pred (m : Machine) (k : Nat) : ip m (k + 1) + w (2 ^ 64 - 104) = ip m k := by
  rw [← p2b_ip_succ, BitVec.add_assoc, show w 104 + w (2 ^ 64 - 104) = 0#64 by decide, BitVec.add_zero]

set_option maxHeartbeats 400000 in
theorem B10553.leaf_39d8_0 : LeafGoal B10553.plan B10553.plan.cuts[342]! (B10553.plan.leaves addr% B10553 + 0x39d8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, hab, hkb⟩ := hL
  have hF := iF_le_len hlv hL5 hsq
  have hl26 := len_lt hpre
  have hF15 := iF_lt15 hlv hL5 hsq hl26
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r5, r6, r7, r10, r11, r12, r13, r14, r15, r16, r17, r19, r20, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have h408 : (408, w (iF m D g s)) ∈ I1.slots m g D s .r2b := by simp [I1.slots, i1L]
  have c1 : mh.reg (Fin.ofNat 32 7) + 1 ≠ mh.reg (Fin.ofNat 32 5) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, envBK, entryEnv, bkAddr, Env.base] using this
  have hkb1 : kb + 1 ≠ 104 := by
    intro h; apply c1
    rw [r7, r5, show (1 : Word) = w 1 from rfl, add_w_add, add_w_add]
    congr 2; omega
  refine ⟨by simp, by dsimp only; simp only [bPl]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 7 none 6 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hne : iF m D g s - 1 - b ≠ iF m D g s - a + b := by omega
  obtain ⟨G1, hG1, hS, -⟩ := hP
  dsimp only at hS
  rw [p2b_xchB_comm _ _ (Ne.symm hne)] at hS
  have hst := stepBK (a := iF m D g s - 1 - b) (b := iF m D g s - a + b) hpre hcom
    (by omega) (by omega) hne (by rw [cfgE]; exact hkb) hS (by simp only [bkAddr]; rw [r7, ip_byte])
    (by simp only [bkAddr]; rw [r6, ip_byte]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .r2b) :=
    slots_keep_frame hk (by simp [I1.slots, i1L, i1P, i1D, i1B, lvSlots, ipPull]) hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr : ∀ r ∈ [5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> rfl
  have k6 : m'.reg (Fin.ofNat 32 6) = ip m (iF m D g s - a + b) + w (kb + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 6]
    show mh.reg (Fin.ofNat 32 6) + BitVec.ofInt 64 1 = _
    rw [r6, show BitVec.ofInt 64 1 = w 1 from rfl, BitVec.add_assoc, w_add]
  have k7 : m'.reg (Fin.ofNat 32 7) = ip m (iF m D g s - 1 - b) + w (kb + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 7]
    show mh.reg (Fin.ofNat 32 7) + BitVec.ofInt 64 1 = _
    rw [r7, show BitVec.ofInt 64 1 = w 1 from rfl, BitVec.add_assoc, w_add]
  have u408 : MergeInPlace.u64 mh (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl h408), w_toNat (by omega)]
  have u408' : MergeInPlace.u64 m' (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' h408), w_toNat (by omega)]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, b, kb + 1, hpre, he, hst.1, hlv, ⟨hL5, hsq, ha1, haF, hab, by omega⟩, hsl',
      ⟨G1, hG1, ?_, trivial⟩, ?_, ?_⟩
    · dsimp only; rw [p2b_xchB_comm _ _ (Ne.symm hne)]; exact hst.2.1
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [I1.regs, RegsAre]
      exact ⟨(hkr 5 (by simp)).trans r5, k6, k7, (hkr 10 (by simp)).trans r10, (hkr 11 (by simp)).trans r11,
        (hkr 12 (by simp)).trans r12, (hkr 13 (by simp)).trans r13, (hkr 14 (by simp)).trans r14,
        (hkr 15 (by simp)).trans r15, (hkr 16 (by simp)).trans r16, (hkr 17 (by simp)).trans r17,
        (hkr 19 (by simp)).trans r19, (hkr 20 (by simp)).trans r20, (hkr 23 (by simp)).trans r23,
        (hkr 24 (by simp)).trans r24, (hkr 25 (by simp)).trans r25, (hkr 26 (by simp)).trans r26, trivial⟩
  · simp only [bPl, inR2b, rN1]
    rw [hB, hB', u408, u408', hkr 19 (by simp), r19, hkr 14 (by simp), hkr 15 (by simp), r14, r15,
      show m'.reg 5 = _ from (hkr 5 (by simp)).trans r5, show m'.reg 7 = _ from k7, show mh.reg 5 = _ from r5,
      show mh.reg 7 = _ from r7, p2b_gap (d := 104 - (kb + 1)) (by omega), p2b_gap (d := 104 - kb) (by omega)]
    rw [w_toNat (by omega), w_toNat (by omega), w_toNat (by omega), w_toNat (by omega)]
    rw [w_toNat (show 104 - kb < 2 ^ 64 by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B10553.leaf_39d8_1 : LeafGoal B10553.plan B10553.plan.cuts[342]! (B10553.plan.leaves addr% B10553 + 0x39d8)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, hab, hkb⟩ := hL
  have hF := iF_le_len hlv hL5 hsq
  have hl26 := len_lt hpre
  have hF15 := iF_lt15 hlv hL5 hsq hl26
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r5, r6, r7, r10, r11, r12, r13, r14, r15, r16, r17, r19, r20, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have h408 : (408, w (iF m D g s)) ∈ I1.slots m g D s .r2b := by simp [I1.slots, i1L]
  have c1 : mh.reg (Fin.ofNat 32 7) + 1 = mh.reg (Fin.ofNat 32 5) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, envBK, entryEnv, bkAddr, Env.base] using this
  have c2 : mh.reg (Fin.ofNat 32 15) + 1 ≠ mh.reg (Fin.ofNat 32 14) := by
    have := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [SBool.eval, Sym.eval, BinOp.eval, envBK, entryEnv, bkAddr, Env.base] using this
  have hkb1 : kb + 1 = 104 := by
    rw [r7, r5, show (1 : Word) = w 1 from rfl, add_w_add, ip, add_w_add] at c1
    have := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp c1)
    rw [w_toNat (by omega), w_toNat (by omega)] at this
    omega
  have hb1 : b + 1 ≠ a / 2 := by
    intro h; apply c2; rw [r15, r14, show (1 : Word) = w 1 from rfl, w_add, h]
  refine ⟨by simp, by dsimp only; simp only [bPl]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 7 none 6 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hne : iF m D g s - 1 - b ≠ iF m D g s - a + b := by omega
  obtain ⟨G1, hG1, hS, -⟩ := hP
  dsimp only at hS
  rw [p2b_xchB_comm _ _ (Ne.symm hne)] at hS
  have hst := stepBK (a := iF m D g s - 1 - b) (b := iF m D g s - a + b) hpre hcom
    (by omega) (by omega) hne (by rw [cfgE]; exact hkb) hS (by simp only [bkAddr]; rw [r7, ip_byte])
    (by simp only [bkAddr]; rw [r6, ip_byte]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .r2o) :=
    slots_keep_frame hk (by simp [I1.slots, i1L, i1P, i1D, i1B, lvSlots, ipPull]) hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr : ∀ r ∈ [9, 10, 11, 13, 14, 17, 18, 19, 20, 23, 24, 25, 26, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have k12 : m'.reg (Fin.ofNat 32 12) = ip m (iF m D g s - a + (b + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 12]
    show mh.reg (Fin.ofNat 32 12) + BitVec.ofNat 64 104 = _
    rw [r12, show BitVec.ofNat 64 104 = w 104 from rfl, p2b_ip_succ, Nat.add_assoc]
  have k15 : m'.reg (Fin.ofNat 32 15) = w (b + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 15]
    show mh.reg (Fin.ofNat 32 15) + BitVec.ofNat 64 1 = _
    rw [r15, show BitVec.ofNat 64 1 = w 1 from rfl, w_add]
  have k16 : m'.reg (Fin.ofNat 32 16) = ip m (iF m D g s - 1 - (b + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 16]
    show mh.reg (Fin.ofNat 32 16) + BitVec.ofNat 64 18446744073709551512 = _
    rw [r16, show BitVec.ofNat 64 18446744073709551512 = w (2 ^ 64 - 104) from rfl,
      show iF m D g s - 1 - b = iF m D g s - 1 - (b + 1) + 1 by omega, p2b_ip_pred]
  have u408 : MergeInPlace.u64 mh (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl h408), w_toNat (by omega)]
  have u408' : MergeInPlace.u64 m' (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (v := w (iF m D g s)) (by simp [I1.slots, i1L])), w_toNat (by omega)]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, b + 1, 0, hpre, he, hst.1, hlv, ⟨hL5, hsq, ha1, haF, by omega⟩, hsl',
      ⟨G1, hG1, ?_, trivial⟩, ?_, ?_⟩
    · have h1 := hst.2.1
      rw [hkb1, ← cfgE] at h1
      refine h1.congr fun e _ o ho => ?_
      exact p2b_rev (lo := iF m D g s - a) (n := a) (by omega) (by omega) (by omega) G1 e o (by rw [cfgE] at ho; exact ho)
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [I1.regs, RegsAre]
      exact ⟨(hkr 10 (by simp)).trans r10, (hkr 11 (by simp)).trans r11, k12, (hkr 13 (by simp)).trans r13,
        (hkr 14 (by simp)).trans r14, k15, k16, (hkr 17 (by simp)).trans r17,
        (hkr 19 (by simp)).trans r19, (hkr 20 (by simp)).trans r20, (hkr 23 (by simp)).trans r23,
        (hkr 24 (by simp)).trans r24, (hkr 25 (by simp)).trans r25, (hkr 26 (by simp)).trans r26, trivial⟩
  · simp only [bPl, inR2, inR2b, rN1]
    rw [hB, hB', u408, u408', hkr 19 (by simp), r19, hkr 14 (by simp), r14, k15, r15,
      show mh.reg 5 = _ from r5, show mh.reg 7 = _ from r7, p2b_gap (d := 104 - kb) (by omega)]
    rw [w_toNat (by omega), w_toNat (by omega), w_toNat (by omega), w_toNat (by omega), w_toNat (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B10553.leaf_39d8_2 : LeafGoal B10553.plan B10553.plan.cuts[342]! (B10553.plan.leaves addr% B10553 + 0x39d8)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, hab, hkb⟩ := hL
  have hF := iF_le_len hlv hL5 hsq
  have hl26 := len_lt hpre
  have hF15 := iF_lt15 hlv hL5 hsq hl26
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r5, r6, r7, r10, r11, r12, r13, r14, r15, r16, r17, r19, r20, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have h408 : (408, w (iF m D g s)) ∈ I1.slots m g D s .r2b := by simp [I1.slots, i1L]
  have c1 : mh.reg (Fin.ofNat 32 7) + 1 = mh.reg (Fin.ofNat 32 5) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, envBK, entryEnv, bkAddr, Env.base] using this
  have c2 : mh.reg (Fin.ofNat 32 15) + 1 = mh.reg (Fin.ofNat 32 14) := by
    have := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [SBool.eval, Sym.eval, BinOp.eval, envBK, entryEnv, bkAddr, Env.base] using this
  have hkb1 : kb + 1 = 104 := by
    rw [r7, r5, show (1 : Word) = w 1 from rfl, add_w_add, ip, add_w_add] at c1
    have := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp c1)
    rw [w_toNat (by omega), w_toNat (by omega)] at this
    omega
  have hb1 : b + 1 = a / 2 := by
    rw [r15, r14, show (1 : Word) = w 1 from rfl, w_add] at c2
    have := congrArg BitVec.toNat c2
    rw [w_toNat (by omega), w_toNat (by omega)] at this
    exact this
  refine ⟨by simp, by dsimp only; simp only [bPl]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 7 none 6 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hne : iF m D g s - 1 - b ≠ iF m D g s - a + b := by omega
  obtain ⟨G1, hG1, hS, -⟩ := hP
  dsimp only at hS
  rw [p2b_xchB_comm _ _ (Ne.symm hne)] at hS
  have hst := stepBK (a := iF m D g s - 1 - b) (b := iF m D g s - a + b) hpre hcom
    (by omega) (by omega) hne (by rw [cfgE]; exact hkb) hS (by simp only [bkAddr]; rw [r7, ip_byte])
    (by simp only [bkAddr]; rw [r6, ip_byte]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .r3s) :=
    slots_keep_frame hk (by simp [I1.slots, i1L, i1P, i1D, i1B, lvSlots, ipPull]) hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr : ∀ r ∈ [9, 10, 11, 13, 14, 17, 18, 19, 20, 23, 24, 25, 26, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have u408 : MergeInPlace.u64 mh (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl h408), w_toNat (by omega)]
  have u408' : MergeInPlace.u64 m' (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (v := w (iF m D g s)) (by simp [I1.slots, i1L])), w_toNat (by omega)]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, b, kb, hpre, he, hst.1, hlv, ⟨hL5, hsq, ha1, haF⟩, hsl',
      ⟨G1, hG1, ?_, trivial⟩, ?_, ?_⟩
    · have h1 := hst.2.1
      rw [hkb1, ← cfgE] at h1
      show SliceIs _ _ _ _ (revG1 _ _ (a / 2) G1)
      rw [← hb1]
      refine h1.congr fun e _ o ho => ?_
      exact p2b_rev (lo := iF m D g s - a) (n := a) (by omega) (by omega) (by omega) G1 e o (by rw [cfgE] at ho; exact ho)
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [I1.regs, RegsAre]
      exact ⟨(hkr 10 (by simp)).trans r10, (hkr 11 (by simp)).trans r11, (hkr 13 (by simp)).trans r13,
        (hkr 19 (by simp)).trans r19, (hkr 20 (by simp)).trans r20, (hkr 23 (by simp)).trans r23,
        (hkr 24 (by simp)).trans r24, (hkr 25 (by simp)).trans r25, (hkr 26 (by simp)).trans r26, trivial⟩
  · simp only [bPl, inR3s, inR2b, rN1]
    rw [hB, hB', u408, u408', hkr 19 (by simp), r19, r14, r15,
      show mh.reg 5 = _ from r5, show mh.reg 7 = _ from r7, p2b_gap (d := 104 - kb) (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B10553.leaf_3a2c_0 : LeafGoal B10553.plan B10553.plan.cuts[345]! (B10553.plan.leaves addr% B10553 + 0x3a2c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, hab, hkb⟩ := hL
  have hF := iF_le_len hlv hL5 hsq
  have hl26 := len_lt hpre
  have hF15 := iF_lt15 hlv hL5 hsq hl26
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r10, r11, r12, r13, r14, r15, r16, r17, r19, r20, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have h408 : (408, w (iF m D g s)) ∈ I1.slots m g D s .r3b := by simp [I1.slots, i1L]
  have c1 : mh.reg (Fin.ofNat 32 17) + 1 ≠ mh.reg (Fin.ofNat 32 15) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, envBK, entryEnv, bkAddr, Env.base] using this
  have hkb1 : kb + 1 ≠ 104 := by
    intro h; apply c1
    rw [r17, r15, show (1 : Word) = w 1 from rfl, add_w_add, add_w_add]
    congr 2; omega
  refine ⟨by simp, by dsimp only; simp only [bPl]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 17 none 16 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hne : iF m D g s - 1 - b ≠ iF m D g s - a + b := by omega
  obtain ⟨G1, hG1, hS, -⟩ := hP
  dsimp only at hS
  rw [p2b_xchB_comm _ _ (Ne.symm hne)] at hS
  have hst := stepBK (a := iF m D g s - 1 - b) (b := iF m D g s - a + b) hpre hcom
    (by omega) (by omega) hne (by rw [cfgE]; exact hkb) hS (by simp only [bkAddr]; rw [r17, ip_byte])
    (by simp only [bkAddr]; rw [r16, ip_byte]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .r3b) :=
    slots_keep_frame hk (by simp [I1.slots, i1L, i1P, i1D, i1B, lvSlots, ipPull]) hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr : ∀ r ∈ [9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 23, 24, 25, 26, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have k16 : m'.reg (Fin.ofNat 32 16) = ip m (iF m D g s - a + b) + w (kb + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 16]
    show mh.reg (Fin.ofNat 32 16) + BitVec.ofInt 64 1 = _
    rw [r16, show BitVec.ofInt 64 1 = w 1 from rfl, BitVec.add_assoc, w_add]
  have k17 : m'.reg (Fin.ofNat 32 17) = ip m (iF m D g s - 1 - b) + w (kb + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 17]
    show mh.reg (Fin.ofNat 32 17) + BitVec.ofInt 64 1 = _
    rw [r17, show BitVec.ofInt 64 1 = w 1 from rfl, BitVec.add_assoc, w_add]
  have u408 : MergeInPlace.u64 mh (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl h408), w_toNat (by omega)]
  have u408' : MergeInPlace.u64 m' (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' h408), w_toNat (by omega)]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, b, kb + 1, hpre, he, hst.1, hlv, ⟨hL5, hsq, ha1, haF, hab, by omega⟩, hsl',
      ⟨G1, hG1, ?_, trivial⟩, ?_, ?_⟩
    · dsimp only; rw [p2b_xchB_comm _ _ (Ne.symm hne)]; exact hst.2.1
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [I1.regs, RegsAre]
      exact ⟨(hkr 10 (by simp)).trans r10, (hkr 11 (by simp)).trans r11,
        (hkr 12 (by simp)).trans r12, (hkr 13 (by simp)).trans r13, (hkr 14 (by simp)).trans r14,
        (hkr 15 (by simp)).trans r15, k16, k17,
        (hkr 19 (by simp)).trans r19, (hkr 20 (by simp)).trans r20, (hkr 23 (by simp)).trans r23,
        (hkr 24 (by simp)).trans r24, (hkr 25 (by simp)).trans r25, (hkr 26 (by simp)).trans r26, trivial⟩
  · simp only [bPl, inR3b, rN1]
    rw [hB, hB', u408, u408', hkr 19 (by simp), r19, hkr 11 (by simp), hkr 12 (by simp), r11, r12,
      show m'.reg 15 = _ from (hkr 15 (by simp)).trans r15, show m'.reg 17 = _ from k17, show mh.reg 15 = _ from r15,
      show mh.reg 17 = _ from r17, p2b_gap (d := 104 - (kb + 1)) (by omega), p2b_gap (d := 104 - kb) (by omega)]
    rw [w_toNat (by omega), w_toNat (by omega), w_toNat (by omega), w_toNat (by omega)]
    rw [w_toNat (show 104 - kb < 2 ^ 64 by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B10553.leaf_3a2c_1 : LeafGoal B10553.plan B10553.plan.cuts[345]! (B10553.plan.leaves addr% B10553 + 0x3a2c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, hab, hkb⟩ := hL
  have hF := iF_le_len hlv hL5 hsq
  have hl26 := len_lt hpre
  have hF15 := iF_lt15 hlv hL5 hsq hl26
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r10, r11, r12, r13, r14, r15, r16, r17, r19, r20, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have h408 : (408, w (iF m D g s)) ∈ I1.slots m g D s .r3b := by simp [I1.slots, i1L]
  have c1 : mh.reg (Fin.ofNat 32 17) + 1 = mh.reg (Fin.ofNat 32 15) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, envBK, entryEnv, bkAddr, Env.base] using this
  have c2 : mh.reg (Fin.ofNat 32 12) + 1 ≠ mh.reg (Fin.ofNat 32 11) := by
    have := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [SBool.eval, Sym.eval, BinOp.eval, envBK, entryEnv, bkAddr, Env.base] using this
  have hkb1 : kb + 1 = 104 := by
    rw [r17, r15, show (1 : Word) = w 1 from rfl, add_w_add, ip, add_w_add] at c1
    have := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp c1)
    rw [w_toNat (by omega), w_toNat (by omega)] at this
    omega
  have hb1 : b + 1 ≠ a / 2 := by
    intro h; apply c2; rw [r12, r11, show (1 : Word) = w 1 from rfl, w_add, h]
  refine ⟨by simp, by dsimp only; simp only [bPl]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 17 none 16 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hne : iF m D g s - 1 - b ≠ iF m D g s - a + b := by omega
  obtain ⟨G1, hG1, hS, -⟩ := hP
  dsimp only at hS
  rw [p2b_xchB_comm _ _ (Ne.symm hne)] at hS
  have hst := stepBK (a := iF m D g s - 1 - b) (b := iF m D g s - a + b) hpre hcom
    (by omega) (by omega) hne (by rw [cfgE]; exact hkb) hS (by simp only [bkAddr]; rw [r17, ip_byte])
    (by simp only [bkAddr]; rw [r16, ip_byte]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .r3o) :=
    slots_keep_frame hk (by simp [I1.slots, i1L, i1P, i1D, i1B, lvSlots, ipPull]) hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr : ∀ r ∈ [9, 11, 13, 18, 19, 20, 23, 24, 25, 26, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have k10 : m'.reg (Fin.ofNat 32 10) = ip m (iF m D g s - a + (b + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 10]
    show mh.reg (Fin.ofNat 32 10) + BitVec.ofNat 64 104 = _
    rw [r10, show BitVec.ofNat 64 104 = w 104 from rfl, p2b_ip_succ, Nat.add_assoc]
  have k12 : m'.reg (Fin.ofNat 32 12) = w (b + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 12]
    show mh.reg (Fin.ofNat 32 12) + BitVec.ofNat 64 1 = _
    rw [r12, show BitVec.ofNat 64 1 = w 1 from rfl, w_add]
  have k14 : m'.reg (Fin.ofNat 32 14) = ip m (iF m D g s - 1 - (b + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 14]
    show mh.reg (Fin.ofNat 32 14) + BitVec.ofNat 64 18446744073709551512 = _
    rw [r14, show BitVec.ofNat 64 18446744073709551512 = w (2 ^ 64 - 104) from rfl,
      show iF m D g s - 1 - b = iF m D g s - 1 - (b + 1) + 1 by omega, p2b_ip_pred]
  have u408 : MergeInPlace.u64 mh (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl h408), w_toNat (by omega)]
  have u408' : MergeInPlace.u64 m' (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (v := w (iF m D g s)) (by simp [I1.slots, i1L])), w_toNat (by omega)]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, b + 1, 0, hpre, he, hst.1, hlv, ⟨hL5, hsq, ha1, haF, by omega⟩, hsl',
      ⟨G1, hG1, ?_, trivial⟩, ?_, ?_⟩
    · have h1 := hst.2.1
      rw [hkb1, ← cfgE] at h1
      refine h1.congr fun e _ o ho => ?_
      exact p2b_rev (lo := iF m D g s - a) (n := a) (by omega) (by omega) (by omega) _ e o (by rw [cfgE] at ho; exact ho)
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [I1.regs, RegsAre]
      exact ⟨k10, (hkr 11 (by simp)).trans r11, k12, (hkr 13 (by simp)).trans r13, k14,
        (hkr 19 (by simp)).trans r19, (hkr 20 (by simp)).trans r20, (hkr 23 (by simp)).trans r23,
        (hkr 24 (by simp)).trans r24, (hkr 25 (by simp)).trans r25, (hkr 26 (by simp)).trans r26, trivial⟩
  · simp only [bPl, inR3, inR3b, rN1]
    rw [hB, hB', u408, u408', hkr 19 (by simp), r19, hkr 11 (by simp), r11, k12, r12,
      show mh.reg 15 = _ from r15, show mh.reg 17 = _ from r17, p2b_gap (d := 104 - kb) (by omega)]
    rw [w_toNat (by omega), w_toNat (by omega), w_toNat (by omega), w_toNat (by omega), w_toNat (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B10553.leaf_3a2c_2 : LeafGoal B10553.plan B10553.plan.cuts[345]! (B10553.plan.leaves addr% B10553 + 0x3a2c)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, hab, hkb⟩ := hL
  have hF := iF_le_len hlv hL5 hsq
  have hl26 := len_lt hpre
  have hF15 := iF_lt15 hlv hL5 hsq hl26
  have hB := bI1_of hsl hlv hl26
  have hr' := hr
  simp only [I1.regs, RegsAre] at hr'
  obtain ⟨r10, r11, r12, r13, r14, r15, r16, r17, r19, r20, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have h408 : (408, w (iF m D g s)) ∈ I1.slots m g D s .r3b := by simp [I1.slots, i1L]
  have c1 : mh.reg (Fin.ofNat 32 17) + 1 = mh.reg (Fin.ofNat 32 15) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, envBK, entryEnv, bkAddr, Env.base] using this
  have c2 : mh.reg (Fin.ofNat 32 12) + 1 = mh.reg (Fin.ofNat 32 11) := by
    have := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [SBool.eval, Sym.eval, BinOp.eval, envBK, entryEnv, bkAddr, Env.base] using this
  have hkb1 : kb + 1 = 104 := by
    rw [r17, r15, show (1 : Word) = w 1 from rfl, add_w_add, ip, add_w_add] at c1
    have := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp c1)
    rw [w_toNat (by omega), w_toNat (by omega)] at this
    omega
  have hb1 : b + 1 = a / 2 := by
    rw [r12, r11, show (1 : Word) = w 1 from rfl, w_add] at c2
    have := congrArg BitVec.toNat c2
    rw [w_toNat (by omega), w_toNat (by omega)] at this
    exact this
  refine ⟨by simp, by dsimp only; simp only [bPl]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 17 none 16 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hne : iF m D g s - 1 - b ≠ iF m D g s - a + b := by omega
  obtain ⟨G1, hG1, hS, -⟩ := hP
  dsimp only at hS
  rw [p2b_xchB_comm _ _ (Ne.symm hne)] at hS
  have hst := stepBK (a := iF m D g s - 1 - b) (b := iF m D g s - a + b) hpre hcom
    (by omega) (by omega) hne (by rw [cfgE]; exact hkb) hS (by simp only [bkAddr]; rw [r17, ip_byte])
    (by simp only [bkAddr]; rw [r16, ip_byte]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .pd) :=
    slots_keep_frame hk (by simp [I1.slots, i1L, i1P, i1D, i1B, lvSlots, ipPull]) hsl
  have hB' := bI1_of hsl' hlv hl26
  have hkr : ∀ r ∈ [9, 11, 13, 18, 19, 20, 23, 24, 25, 26, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have u408 : MergeInPlace.u64 mh (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl h408), w_toNat (by omega)]
  have u408' : MergeInPlace.u64 m' (frame cfg m) 408 = iF m D g s := by
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (v := w (iF m D g s)) (by simp [I1.slots, i1L])), w_toNat (by omega)]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, b, kb, hpre, he, hst.1, hlv, ⟨hL5, hsq, ha1, haF⟩, hsl',
      ⟨G1, hG1, ?_, trivial⟩, ?_, ?_⟩
    · have h1 := hst.2.1
      rw [hkb1, ← cfgE] at h1
      show SliceIs _ _ _ _ G1
      rw [← revG_rev (iF m D g s - a) a G1]
      conv => arg 5; arg 3; rw [← hb1]
      refine h1.congr fun e _ o ho => ?_
      exact p2b_rev (lo := iF m D g s - a) (n := a) (by omega) (by omega) (by omega) _ e o (by rw [cfgE] at ho; exact ho)
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [I1.regs, RegsAre]
      exact ⟨(hkr 19 (by simp)).trans r19, (hkr 20 (by simp)).trans r20, (hkr 23 (by simp)).trans r23,
        (hkr 25 (by simp)).trans r25, (hkr 26 (by simp)).trans r26, trivial⟩
  · simp only [bPl, inDone, inR3b, rN1]
    rw [hB, hB', u408, u408', hkr 19 (by simp), r19, r11, r12,
      show mh.reg 15 = _ from r15, show mh.reg 17 = _ from r17, p2b_gap (d := 104 - kb) (by omega)]
    rw [w_toNat (show a < 2 ^ 64 by omega), w_toNat (show a / 2 < 2 ^ 64 by omega), w_toNat (show b < 2 ^ 64 by omega),
      w_toNat (show 104 - kb < 2 ^ 64 by omega)]
    omega

/-! ## After both pulls (`B10553+0x3788` → the pair loop's head `B10553+0x3f2c`, `j = 0`) -/

private theorem p2b_wdiv {x u : Nat} (hx : x < 2 ^ 64) (hu : u < 2 ^ 64) : w x / w u = w (x / u) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, w_toNat hx, w_toNat hu, w_toNat (by have := Nat.div_le_self x u; omega)]

private theorem p2b_or1 (c d : Bool) (h : c = true ∨ d = true) :
    ((if c then (1 : Word) else 0) ||| (if d then (1 : Word) else 0)) = w 1 := by
  cases c <;> cases d <;> simp at h <;> decide

private theorem p2b_k1 {k : Nat} (h : 1 ≤ k) : w (k - 1) + w 1 = w k := by
  rw [w_add, Nat.sub_add_cancel h]

private theorem p2b_xor_pos {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hab : a ≠ b) :
    (0#64).ult (w a ^^^ w b) = true := by
  have hne : w a ^^^ w b ≠ 0#64 := by
    intro h
    have h2 : w a = w b := by
      have := congrArg (· ^^^ w b) h
      simpa [BitVec.xor_assoc] using this
    have := congrArg BitVec.toNat h2
    rw [w_toNat ha, w_toNat hb] at this; exact hab this
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
  rcases Nat.eq_zero_or_pos (w a ^^^ w b).toNat with h | h
  · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hne
  · simpa using h

set_option maxHeartbeats 400000 in
theorem B10553.leaf_3788_0 : LeafGoal B10553.plan B10553.plan.cuts[327]! (B10553.plan.leaves addr% B10553 + 0x3788)[0]! := by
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
  obtain rfl : a = 1 := by
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · exact absurd c1 (by decide)
    · rfl
  have h21 := sqrt_ge hsq hL5
  have hlb := lS_bounds hlv
  have hFL : iF m D g s ≤ lS m D g := ipFind_le hsq hL5
  have h2B : 2 * iB m D g s ≤ lS m D g := two_buf_le hsq hL5
  have hBF : iB m D g s ≤ iF m D g s := ipBuf_le_find
  have hBdef : iB m D g s = lS m D g / s + 1 := rfl
  have hss : s ≤ lS m D g := Nat.le_trans (Nat.le_mul_self s) hsq.1
  have hpos : 0 < iB m D g s := Nat.succ_pos _
  have hdiv : lS m D g / iB m D g s < s := by
    rw [Nat.div_lt_iff_lt_mul hpos, hBdef, Nat.mul_add, Nat.mul_one, Nat.mul_comm]
    exact Nat.lt_div_mul_add (by omega)
  have hK : iK m D g s = lS m D g / iB m D g s + 1 := rfl
  have hK1 : 1 ≤ iK m D g s := Nat.succ_pos _
  have hKs : iK m D g s ≤ s := hdiv
  have hBne : w (iB m D g s) ≠ 0 := by
    intro h; have := congrArg BitVec.toNat h
    rw [w_toNat (show iB m D g s < 2 ^ 64 by omega)] at this
    have h0 : iB m D g s = 0 := by simpa using this
    omega
  have sl : ∀ {off : Nat} {x : Word}, (off, x) ∈ I1.slots m g D s .pn →
      (Sym.init 0 off 8).eval (envF cfg m mh) = x := fun h => slot_init hsl h
  have s280 : (Sym.init 0 280 8).eval (envF cfg m mh) = w (lS m D g) := sl (by simp [I1.slots, i1P, i1D, i1B])
  have s352 : (Sym.init 0 352 8).eval (envF cfg m mh) = w (iB m D g s) := sl (by simp [I1.slots, i1P, i1D])
  have s120 : (Sym.init 0 120 8).eval (envF cfg m mh) = w 0 := sl (by simp [I1.slots, i1P, i1D])
  have s216 : (Sym.init 0 216 8).eval (envF cfg m mh) = w (b2s m D g s) := sl (by simp [I1.slots, i1P])
  have p0 : (Sym.init 0 53672 8).eval (envF cfg m mh) = w (iF m D g s - 1) := sl (by simp [I1.slots, ipPull])
  have p1 : (Sym.init 0 53680 8).eval (envF cfg m mh) = w 0 := sl (by simp [I1.slots, ipPull])
  have p2 : (Sym.init 0 53688 8).eval (envF cfg m mh) = w (iF m D g s) := sl (by simp [I1.slots, ipPull])
  have p3 : (Sym.init 0 53696 8).eval (envF cfg m mh) = w 0 := sl (by simp [I1.slots, ipPull])
  have p5 : (Sym.init 0 53712 8).eval (envF cfg m mh) = w 0 := sl (by simp [I1.slots, ipPull])
  have p6 : (Sym.init 0 53720 8).eval (envF cfg m mh) = w 0 := sl (by simp [I1.slots, ipPull])
  have p7 : (Sym.init 0 53728 8).eval (envF cfg m mh) = w 0 := sl (by simp [I1.slots, ipPull])
  have p8 : (Sym.init 0 53736 8).eval (envF cfg m mh) = w 0 := sl (by simp [I1.slots, ipPull])
  have eD : (Sym.bin .divu (Sym.init 0 280 8) (Sym.bin .sub (Sym.init 0 352 8) (Sym.init 0 120 8))).eval
      (envF cfg m mh) = w (iK m D g s - 1) := by
    simp only [Sym.eval_bin, BinOp.eval, s280, s352, s120, if_neg hBne, BitVec.sub_zero]
    rw [p2b_wdiv (by omega) (by omega)]; congr 1
  have hdv : w (lS m D g) / w (iB m D g s) = w (iK m D g s - 1) := by
    rw [p2b_wdiv (by omega) (by omega)]; congr 1
  refine ⟨by simp, by dsimp only; simp only [bPf]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (ipSlots m g D s ++ ipPull m g D s ++ IpH.slots m g D 0 .head) := by
    simp only [ipSlots, ipPull, lvSlots, IpH.slots, List.append_nil, List.cons_append, List.nil_append, SlotsAre]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    all_goals first
      | exact frameU64_keep hm' (by decide) (by rfl)
          (SlotsAre.get hsl (by simp [I1.slots, i1P, i1D, i1B, lvSlots, ipPull]))
      | refine frameU64_val hm' (by decide) rfl (by decide) ?_
    all_goals try simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 9 (by decide),
      v 23 (by decide), v 27 (by decide), r9, r23, r27, s280, s352, s120, s216, p0, p1, p2, p3, p5, p6, p7, p8,
      BitVec.sub_zero, if_neg hBne, hdv, show (1#64) = w 1 from rfl]
    all_goals try (rw [w_mul, add_w_add, Nat.zero_add, Nat.mul_comm]; done)
    all_goals try (rw [w_add, Nat.add_zero]; done)
    all_goals try (rw [p2b_k1 (k := iK m D g s) (by omega)]; done)
    case refine_15 => rw [p2b_k1 (k := iK m D g s) (by omega), w_mul, Nat.mul_comm]
    case refine_21 =>
      apply p2b_or1
      by_cases hs5 : s ≤ 512
      · right
        rw [show (512#64) = w 512 from rfl, w_ult (a := iK m D g s - 1) (b := 512) (by omega) (by omega)]
        simp only [decide_eq_true_eq]; omega
      · left
        have hF2 : iF m D g s = 2 * iB m D g s := by simp [iF, iB, ipFind, hs5]
        simp only [b2s, b2e, if_neg hs5]
        exact p2b_xor_pos (a := iF m D g s) (b := iB m D g s) (by omega) (by omega) (by omega)
    all_goals rw [w_mul, show (104#64) = w 104 from rfl, w_add]; congr 1; omega
  have hsS : slS m m' = lS m D g := slS_eq hsl' (by simp [ipSlots]) hlv hl26
  obtain ⟨G1, hM, hS, -⟩ := hP
  have hD0 : 0 < D := hlv.1
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ihF_iff.mpr ⟨g, D, 0, s, hpre, he, hst.1, hlv, ⟨hL5, hsq, by omega⟩, hsl',
      ⟨G1, G1, hM, ⟨hM.1, rfl, List.Perm.refl _, fun h => (Nat.lt_irrefl 0 h).elim,
        fun i h1 h2 => (Nat.lt_irrefl 0 (Nat.lt_trans h1 h2)).elim, fun i _ h => hM.2 i h⟩, hS.keep hst.2⟩, ?_, ?_⟩
    · simp only [ipBase, regsAre_append]
      refine ⟨regs_run_keep hm' (by rfl) hb, ?_⟩
      simp only [RegsAre]
      refine ⟨?_, regs_run_keep hm' (l := [(25, pm m)]) (by rfl) ⟨r25, trivial⟩ |>.1, trivial⟩
      rw [ZesuExec.Fn.Rotate.reg_at hm' 23]
      show (Sym.bin .add (Sym.bin .divu (Sym.init 0 280 8) (Sym.bin .sub (Sym.init 0 352 8) (Sym.init 0 120 8)))
        (Sym.lit 1)).eval (envF cfg m mh) = _
      rw [Sym.eval_bin, eD, Sym.eval_lit]
      exact p2b_k1 hK1
    · simp only [IpH.regs, RegsAre]
      refine ⟨?_, ?_, regs_run_keep hm' (l := [(15, w D)]) (by rfl) ⟨r15, trivial⟩ |>.1, trivial⟩
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 7]
        show (Sym.lit 0).eval (envF cfg m mh) = _
        simp [pa, lv, decAt_zero]; rfl
      · rw [ZesuExec.Fn.Rotate.reg_at hm' 10]
        show (Sym.bin .and (Sym.var 11) (Sym.lit 1)).eval (envF cfg m mh) = _
        simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 11 (by decide), r11]
        simp [pn0, numAt]
  · simp only [bIh, bPf, bI0, rN1, hsS]
    have g7 : m'.reg 7 = 0#64 := ZesuExec.Fn.Rotate.reg_at hm' 7
    have r11' : mh.reg (Fin.ofNat 32 11) = 0#64 := r11
    rw [hB, g7, r11']
    simp only [BitVec.toNat_zero]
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
    (hra : RetAligned mh) : BaLessThan.PreAt imageC mh ∧ Ctx := by
  refine ⟨?_, h.ctx⟩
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

theorem B10553.leaf_3798_0 : LeafGoal B10553.plan B10553.plan.cuts[328]! (B10553.plan.leaves addr% B10553 + 0x3798)[0]! := by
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
theorem B10553.leaf_3798_1 : LeafGoal B10553.plan B10553.plan.cuts[328]! (B10553.plan.leaves addr% B10553 + 0x3798)[1]! := by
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
theorem B10553.leaf_3798_2 : LeafGoal B10553.plan B10553.plan.cuts[328]! (B10553.plan.leaves addr% B10553 + 0x3798)[2]! := by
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
theorem B10553.leaf_3798_3 : LeafGoal B10553.plan B10553.plan.cuts[328]! (B10553.plan.leaves addr% B10553 + 0x3798)[3]! := by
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

theorem B10553.leaf_3798_4 : LeafGoal B10553.plan B10553.plan.cuts[328]! (B10553.plan.leaves addr% B10553 + 0x3798)[4]! := by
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

theorem B10553.leaf_3818_0 : LeafGoal B10553.plan B10553.plan.cuts[330]! (B10553.plan.leaves addr% B10553 + 0x3818)[0]! := by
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
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x3830 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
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
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x3830 := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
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

theorem B10553.leaf_3864_1 : LeafGoal B10553.plan B10553.plan.cuts[332]! (B10553.plan.leaves addr% B10553 + 0x3864)[1]! := by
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
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x3880 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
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

theorem B10553.leaf_38dc_0 : LeafGoal B10553.plan B10553.plan.cuts[336]! (B10553.plan.leaves addr% B10553 + 0x38dc)[0]! := by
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
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x38fc := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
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
