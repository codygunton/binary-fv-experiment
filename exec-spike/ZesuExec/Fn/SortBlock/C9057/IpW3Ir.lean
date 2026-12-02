import ZesuExec.Fn.SortBlock.C9057.IpW3Cpy

/-!
# `sort.block.block__anon_9057`: `mergeInternal`'s swap step (S33 wave 2, W3)

`irStep`: a run from `S3.SIr` that exchanges two of its three element regions (`items[B]`, the
insertion point, `buffer2[ai]`) and writes nothing else, as `QwCpy.lean`'s `swStep`. The loop's
back edges from `B9057+0x6648` (`ir2`): `Y`'s element taken (`mergeAtI_takeY`) → `im`.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe neg cpyG)
open ZesuExec.Fn.SortBlock.C9057.S3

set_option maxRecDepth 8000

namespace W3

section
variable {m mh : Machine}

/-- The write list exchanges regions `ra` and `rb` (24 bytes each). -/
def swB2 (ra rb : Nat) (ws : List Write) : Bool :=
  (List.range 24).all fun j => MergeInPlace.memSrc ws ra j == some (rb, j) && MergeInPlace.memSrc ws rb j == some (ra, j)

/-- A run from `SIr` exchanging element regions `ra`, `rb` (the third, `rc`, and the frame
unwritten), all three regions items: `Common`, the items exchanged (`swG`), the frame kept. -/
theorem irStep {m' : Machine} {ra rb rc : Nat} {lS : SState} (h : Pre cfg m) (hc : Common cfg m mh)
    (hr : ra = 0 ∧ rb = 1 ∧ rc = 3 ∨ ra = 1 ∧ rb = 3 ∧ rc = 0)
    (hm : Match (envIr m mh) lS m') (hso : SameOutside (InWritable (envIr m mh) SIr) mh m')
    (hlen : lS.regions.length = 4) (hsw : swB2 ra rb lS.mem = true)
    (hnf : (lS.mem.all fun x => x.r != 2 && x.r != rc) = true)
    (h2 : lS.reg 2 = .ptr 2 0) (h8 : lS.reg 8 = .ptr 2 cfg.fs)
    {x y z : Nat} (hx : (envIr m mh).base ra = ip m x) (hy : (envIr m mh).base rb = ip m y)
    (hz : (envIr m mh).base rc = ip m z)
    (hxl : x < len m) (hyl : y < len m) (hzl : z < len m) (hxy : x ≠ y)
    {G : Nat → Nat → Byte} (hI : SliceIs cfg.E (len m) (ptr m) mh G) :
    Common cfg m m' ∧ SliceIs cfg.E (len m) (ptr m) m' (swG G x y) ∧
      (∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) := by
  have hb2 : (envIr m mh).base 2 = frame cfg m := by simp [envIr, entryEnv, Env.base]
  have hm0 : ∀ r j, (envIr m mh).byte0 r j = (mh.mem ((envIr m mh).base r + w j)).getD 0 := fun _ _ => rfl
  have hsz : ∀ r, r = 0 ∨ r = 1 ∨ r = 3 → (envIr m mh).size r = 24 := by
    rintro r (rfl | rfl | rfl) <;> simp [envIr, entryEnv, Env.size]
  simp only [swB2, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hsw
  have hnf2 : ∀ x ∈ lS.mem, x.r ≠ 2 := by
    simp only [List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hnf; exact fun x hx => (hnf x hx).1
  have hnfc : ∀ x ∈ lS.mem, x.r ≠ rc := by
    simp only [List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hnf; exact fun x hx => (hnf x hx).2
  have hrl : ra < 4 ∧ rb < 4 ∧ rc < 4 ∧ (ra = 0 ∨ ra = 1 ∨ ra = 3) ∧ (rb = 0 ∨ rb = 1 ∨ rb = 3) ∧
      (rc = 0 ∨ rc = 1 ∨ rc = 3) := by omega
  have hw0 : ∀ j < 24, m'.mem (ip m x + w j) = some ((mh.mem (ip m y + w j)).getD 0) := by
    intro j hj
    have := MergeInPlace.mem_of_src hm (by omega) (by rw [hsz ra hrl.2.2.2.1]; omega) (hsw j hj).1
    rw [hx, hm0, hy] at this; exact this
  have hw1 : ∀ j < 24, m'.mem (ip m y + w j) = some ((mh.mem (ip m x + w j)).getD 0) := by
    intro j hj
    have := MergeInPlace.mem_of_src hm (by omega) (by rw [hsz rb hrl.2.2.2.2.1]; omega) (hsw j hj).2
    rw [hy, hm0, hx] at this; exact this
  have hfk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
    intro j hj
    have := hm.mem 2 j (by omega) (by simp [envIr, entryEnv, Env.size]; omega)
    rw [hb2, memByte_none hnf2, hm0, hb2] at this
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (el_frame h hc hj)
    rw [this, hb]; rfl
  have hxN := itemN0 h hxl
  have hyN := itemN0 h hyl
  have hzN := itemN0 h hzl
  have hfit := pre_hfit h
  simp only [cfgE] at hxN hyN hzN hfit
  have hzk : ∀ j < 24, m'.mem (ip m z + w j) = mh.mem (ip m z + w j) := by
    intro j hj
    have := hm.mem rc j (by omega) (by rw [hsz rc hrl.2.2.2.2.2]; omega)
    rw [hz, memByte_none hnfc, hm0, hz] at this
    have hv := hI z hzl j (by simp only [cfgE]; omega)
    rw [show ptr m + BitVec.ofNat 64 (cfg.E * z + j) = ip m z + w j by rw [ip, add_w_add]; rfl] at hv
    rw [this, hv]; rfl
  have hin : ∀ {p : Nat}, p < len m → ∀ j < 24, InRange (ip m p) 24 (ip m p + w j) := fun {p} hp j hj => by
    have := itemN0 h hp
    simp only [cfgE] at this
    have e := toNat_add_ofNat (b := ip m p) (j := j) (by simp only [ip]; omega)
    unfold InRange; rw [e]; omega
  have hch : ∀ a, m'.mem a ≠ mh.mem a → InRange (ip m x) 24 a ∨ InRange (ip m y) 24 a := by
    intro a ha
    by_cases hW : InWritable (envIr m mh) SIr a
    · obtain ⟨k, R, j, hR, -, hj, rfl⟩ := MergeInPlace.inW_entry hW
      have hk4 : k < 4 := by
        have := List.getElem?_eq_some_iff.mp hR |>.1; simpa [SIr, entryState] using this
      have hk : k = 2 ∨ k = ra ∨ k = rb ∨ k = rc := by omega
      rcases hk with rfl | rfl | rfl | rfl
      · exact absurd (hfk j (by simpa [envIr, entryEnv, Env.size] using hj)) (by simpa [envIr, entryEnv, Env.base] using ha)
      · have hj' : j < 24 := by
          change j < (envIr m mh).size k at hj; rw [hsz _ hrl.2.2.2.1] at hj; exact hj
        refine .inl ?_
        change InRange _ 24 ((envIr m mh).base k + w j); rw [hx]; exact hin hxl j hj'
      · have hj' : j < 24 := by
          change j < (envIr m mh).size k at hj; rw [hsz _ hrl.2.2.2.2.1] at hj; exact hj
        refine .inr ?_
        change InRange _ 24 ((envIr m mh).base k + w j); rw [hy]; exact hin hyl j hj'
      · have hj' : j < 24 := by
          change j < (envIr m mh).size k at hj; rw [hsz _ hrl.2.2.2.2.2] at hj; exact hj
        refine absurd ?_ ha
        change m'.mem ((envIr m mh).base k + w j) = mh.mem ((envIr m mh).base k + w j)
        rw [hz]; exact hzk j hj'
    · exact absurd (hso a hW) ha
  have hsp : m'.reg 2 = mh.reg 2 ∧ m'.reg 8 = mh.reg 8 := by
    obtain ⟨-, hs2, hs8, -⟩ := hc
    constructor
    · rw [← hm.regs 2]; show Sym.eval _ (lS.reg 2) = _; rw [h2]; simp [Sym.eval, hb2, hs2]
    · rw [← hm.regs 8]; show Sym.eval _ (lS.reg 8) = _
      rw [h8, hs8]; simp only [Sym.eval, hb2]; unfold frame; exact ofInt_cancel _ _
  refine ⟨common_frame h hc (fun a ha => .inr ?_) (fun j hj => by rw [hfk j hj]; exact el_frame h hc hj)
    hsp.1 hsp.2, fun e he o ho => ?_, hfk⟩
  · rcases hch a ha with hr | hr
    · exact elem_in h hxl hr
    · exact elem_in h hyl hr
  · simp only [cfgE] at ho
    unfold swG
    by_cases ex : e = x
    · subst ex
      have hv := hI y hyl o (by simp only [cfgE]; omega)
      rw [if_pos rfl, show ptr m + w (cfg.E * e + o) = ip m e + w o by rw [ip, add_w_add]; rfl, hw0 o ho,
        ip, add_w_add, show ptr m + w (24 * y + o) = ptr m + BitVec.ofNat 64 (cfg.E * y + o) from rfl, hv]; rfl
    by_cases ey : e = y
    · subst ey
      have hv := hI x hxl o (by simp only [cfgE]; omega)
      rw [if_neg ex, if_pos rfl, show ptr m + w (cfg.E * e + o) = ip m e + w o by rw [ip, add_w_add]; rfl,
        hw1 o ho, ip, add_w_add, show ptr m + w (24 * x + o) = ptr m + BitVec.ofNat 64 (cfg.E * x + o) from rfl, hv]; rfl
    rw [if_neg ex, if_neg ey]
    refine (Classical.byContradiction fun hne => ?_ : m'.mem _ = mh.mem _).trans (hI e he o (by simp only [cfgE]; omega))
    rcases hch _ hne with hr | hr
    · exact ex (ip_range h hxl he ho hr)
    · exact ey (ip_range h hyl he ho hr)

end

theorem row_swG (G : Nat → Nat → Byte) (a b z : Nat) :
    row cfg.E (swG G a b) z = if z = a then row cfg.E G b else if z = b then row cfg.E G a else row cfg.E G z := by
  by_cases h1 : z = a
  · subst h1; simp [row, swG]
  · by_cases h2 : z = b
    · subst h2; simp [row, swG, h1]
    · simp [row, swG, h1, h2]

section
variable {m mh : Machine}

theorem irVars (i : Nat) : (envIr m mh).vars i = mh.reg (Fin.ofNat 32 i) := rfl
theorem irBase0 : (envIr m mh).base 0 = mh.reg 22 := by simp [envIr, entryEnv, Env.base]
theorem irBase1 : (envIr m mh).base 1 = mh.reg 23 - w 11 := by simp [envIr, entryEnv, Env.base]
theorem irBase3 {v : Word} (h : FrameU64 mh (frame cfg m) 368 v) : (envIr m mh).base 3 = v := by
  simp only [envIr, entryEnv, Env.base]
  show w (MergeInPlace.u64 mh (frame cfg m) 368) = v
  rw [MergeInPlace.u64_frame h]; simp [w]
theorem irSlot {L : List (Nat × Word)} (hsl : SlotsAre mh (frame cfg m) L) {off : Nat} {v : Word}
    (hin : (off, v) ∈ L) : (Sym.init 2 off 8).eval (envIr m mh) = v :=
  C10553.init_frame (fun _ => rfl) (SlotsAre.get hsl hin)

end

end W3

set_option maxHeartbeats 400000 in
theorem B9057.leaf_6648_3 : LeafGoal B9057.plan B9057.plan.cuts[353]! (B9057.plan.leaves addr% B9057 + 0x6648)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s3F_A8 hA
  have hn := drop_nums hlv hip hP
  have hl28 := lvLen hpre
  obtain ⟨he, hK, hb2a, hla, hb12, -, hl1, hl2, hl3, -, hb2⟩ := hn
  have hr' := hr
  simp only [S3.regs, RegsAre] at hr'
  obtain ⟨r18, r19, r22, r23, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hcc, hdp, hspl, hmt, ⟨h512, hMA, hMI⟩, hai, hbt, h10⟩ := hP
  have hb2' := hb2 h512
  have hbt' := hbt
  rw [rows_len] at hbt'
  have hE : S3.env m mh .ir2 = envIr m mh := rfl
  have h368 : FrameU64 mh (frame cfg m) 368 (ip m (xb2s m x + x 12)) := SlotsAre.get hsl (by simp [S3.slots])
  have s360 : (Sym.init 2 360 8).eval (envIr m mh) = w (x 10 - (xla m x + xll m x)) :=
    W3.irSlot hsl (by simp [S3.slots, iS2])
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, S3.env, envIr, entryEnv] using hc _ List.mem_cons_self)
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [hE, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, W3.irVars, r19, s360,
    C10553.w_add_one] at hc1
  rw [C10553.w_ult (by omega) (by omega)] at hc1
  simp only [decide_eq_true_eq] at hc1
  refine ⟨by simp, by dsimp only; simp only [S3.bud, bM, bF9, bI0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  change Match (envIr m mh) _ m' at hm'
  change SameOutside (InWritable (envIr m mh) SIr) mh m' at hso
  have hb0 : (envIr m mh).base 0 = ip m (xla m x + xll m x + x 13) := W3.irBase0.trans r22
  have hb1 : (envIr m mh).base 1 = ip m (xla m x + x 12 + x 13) := by
    rw [W3.irBase1]; exact (congrArg (· - w 11) r23).trans (pSubC _ _)
  have hb3 : (envIr m mh).base 3 = ip m (xb2s m x + x 12) := W3.irBase3 h368
  obtain ⟨hcom', hs', hfk⟩ := W3.irStep hpre hcom (.inl ⟨rfl, rfl, rfl⟩) hm' hso rfl (by decide) (by decide) rfl rfl
    hb0 hb1 hb3 (by omega) (by omega) (by simp only [xb2s] at *; omega) (by omega) hs
  obtain ⟨hMA', hMI'⟩ := mergeAtI_takeY (Gm' := swG G (xla m x + xll m x + x 13) (xla m x + x 12 + x 13))
    hMA hMI hai hbt (by omega) (by simp only [xb2s] at *; omega) hlt
    (fun z => by rw [W3.swG_comm, W3.row_swG])
  have hsl' := slots_frame hfk rfl hsl
  have g10 : m'.reg (Fin.ofNat 32 10) = w (x 12 + (x 13 + 1) + 1) := by
    refine (Rotate.reg_at hm' 10).trans ?_
    show (Sym.bin .add (.var 18) (.lit 1)).eval (envIr m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, W3.irVars, r18, C10553.w_add_one]
    exact congrArg w (by omega)
  have g19 : m'.reg (Fin.ofNat 32 19) = w (x 13 + 1) := by
    refine (Rotate.reg_at hm' 19).trans ?_
    show (Sym.bin .add (.var 19) (.lit 1)).eval (envIr m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, W3.irVars, r19, C10553.w_add_one]
  have g22 : m'.reg (Fin.ofNat 32 22) = ip m (xla m x + xll m x + (x 13 + 1)) := by
    refine (Rotate.reg_at hm' 22).trans ?_
    show (Sym.ptr 0 24).eval (envIr m mh) = _
    rw [Sym.eval_ptr, hb0, show BitVec.ofInt 64 24 = w (24 * 1) from rfl, ip_add]
    exact congrArg (ip m) (by omega)
  have g23 : m'.reg (Fin.ofNat 32 23) = ip m (xla m x + x 12 + (x 13 + 1)) + w 11 := by
    refine (Rotate.reg_at hm' 23).trans ?_
    show (Sym.ptr 1 35).eval (envIr m mh) = _
    rw [Sym.eval_ptr, hb1, ip, ip, add_w_add]; exact pAddInt (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s3F_of (ph := .im) (vset (v16 x) 13 (x 13 + 1)) (vset_tail x) hpre he hcom' hlv hip hsl' ?_ ?_ h8
    · refine ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', hcc.keep fun e he' o ho => ?_, hdp, hspl, hmt,
        ⟨h512, hMA', hMI'⟩, hai, ?_⟩
      · rw [cbase, add_w_add]; exact hfk _ (by simp only [cfg_fs, cfgE] at *; omega)
      · show x 13 + 1 < (xY m x (xG3 m x Gr)).length
        rw [rows_len]; omega
    · exact ⟨g10, g19, g22, g23, trivial⟩
  · have hd := W3.slots_dS (SlotsAre.left hsl)
    have hd' := W3.slots_dS (SlotsAre.left hsl')
    have n344 : sN 344 m mh = x 10 := by
      rw [sN_val hsl (v := w (x 10)) (by simp [S3.slots, iS2, dS])]; exact C10553.w_toNat (by omega)
    have n344' : sN 344 m m' = x 10 := by
      rw [sN_val hsl' (v := w (x 10)) (by simp [S3.slots, iS2, dS])]; exact C10553.w_toNat (by omega)
    have n328 : sN 328 m mh = xla m x := by
      rw [sN_val hsl (v := w (xla m x)) (by simp [S3.slots, iS2, dS, rS])]; exact C10553.w_toNat (by omega)
    have n328' : sN 328 m m' = xla m x := by
      rw [sN_val hsl' (v := w (xla m x)) (by simp [S3.slots, iS2, dS, rS])]; exact C10553.w_toNat (by omega)
    have n18 : rN 18 mh = x 12 + x 13 + 1 := by simp only [rN, r18, w, BitVec.toNat_ofNat]; omega
    have n10 : rN 10 m' = x 12 + (x 13 + 1) + 1 := by simp only [rN, g10, w, BitVec.toNat_ofNat]; omega
    simp only [S3.bud, n344, n344', n328, n328', n18, n10]
    rw [W3.bM_same hd hd']
    simp only [bM]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_6648_0 : LeafGoal B9057.plan B9057.plan.cuts[353]! (B9057.plan.leaves addr% B9057 + 0x6648)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s3F_A8 hA
  have hn := drop_nums hlv hip hP
  have hl28 := lvLen hpre
  obtain ⟨he, hK, hb2a, hla, hb12, -, hl1, hl2, hl3, -, hb2⟩ := hn
  have hr' := hr
  simp only [S3.regs, RegsAre] at hr'
  obtain ⟨r18, r19, r22, r23, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hcc, hdp, hspl, hmt, ⟨h512, hMA, hMI⟩, hai, hbt, h10⟩ := hP
  have hb2' := hb2 h512
  have hbt' := hbt
  rw [rows_len] at hbt'
  have hE : S3.env m mh .ir2 = envIr m mh := rfl
  have h368 : FrameU64 mh (frame cfg m) 368 (ip m (xb2s m x + x 12)) := SlotsAre.get hsl (by simp [S3.slots])
  have s192 : (Sym.init 2 192 8).eval (envIr m mh) = w (x 12) := W3.irSlot hsl (by simp [S3.slots])
  have s56 : (Sym.init 2 56 8).eval (envIr m mh) = w (xll m x) := W3.irSlot hsl (by simp [S3.slots, iS2])
  have s48 : (Sym.init 2 48 8).eval (envIr m mh) = ip m (xla m x) + w 11 := W3.irSlot hsl (by simp [S3.slots, iS2])
  have s40 : (Sym.init 2 40 8).eval (envIr m mh) = ip m (xla m x + xll m x) :=
    W3.irSlot hsl (by simp [S3.slots, iS2])
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, S3.env, envIr, entryEnv] using hc _ List.mem_cons_self)
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [hE, SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s192, s56, C10553.w_add_one] at hc1
  rw [C10553.w_ult (by omega) (by omega)] at hc1
  simp only [decide_eq_true_eq] at hc1
  refine ⟨by simp, by dsimp only; simp only [S3.bud, bM, bF9, bI0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  change Match (envIr m mh) _ m' at hm'
  change SameOutside (InWritable (envIr m mh) SIr) mh m' at hso
  have hb0 : (envIr m mh).base 0 = ip m (xla m x + xll m x + x 13) := W3.irBase0.trans r22
  have hb1 : (envIr m mh).base 1 = ip m (xla m x + x 12 + x 13) := by
    rw [W3.irBase1]; exact (congrArg (· - w 11) r23).trans (pSubC _ _)
  have hb3 : (envIr m mh).base 3 = ip m (xb2s m x + x 12) := W3.irBase3 h368
  obtain ⟨hcom', hs', hfk⟩ := W3.irStep hpre hcom (.inr ⟨rfl, rfl, rfl⟩) hm' hso rfl (by decide) (by decide) rfl rfl
    hb1 hb3 hb0 (by omega) (by simp only [xb2s] at *; omega) (by omega) (by simp only [xb2s] at *; omega) hs
  obtain ⟨hMA', hMI'⟩ := mergeAtI_takeX (Gm' := swG G (xla m x + x 12 + x 13) (xb2s m x + x 12))
    hMA hMI hai hbt (by omega) (by simp only [xb2s] at *; omega) hlt
    (fun z => by rw [W3.row_swG])
  have hsl' := slots_frame hfk rfl hsl
  have g16 : m'.reg (Fin.ofNat 32 16) = ip m (xla m x) + w 11 := (Rotate.reg_at hm' 16).trans s48
  have g17 : m'.reg (Fin.ofNat 32 17) = ip m (xla m x + xll m x) := (Rotate.reg_at hm' 17).trans s40
  have g18 : m'.reg (Fin.ofNat 32 18) = w (x 12 + 1 + x 13) :=
    (Rotate.reg_at hm' 18).trans (r18.trans (congrArg w (by omega)))
  have g19 : m'.reg (Fin.ofNat 32 19) = w (x 13) := (Rotate.reg_at hm' 19).trans r19
  have g30 : m'.reg (Fin.ofNat 32 30) = w (x 12 + 1) := by
    refine (Rotate.reg_at hm' 30).trans ?_
    show (Sym.bin .add (.init 2 192 8) (.lit 1)).eval (envIr m mh) = _
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s192, C10553.w_add_one]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s3F_of (ph := .ih2) (vset (v16 x) 12 (x 12 + 1)) (vset_tail x) hpre he hcom' hlv hip
      (SlotsAre.left hsl') ?_ ?_ h8
    · refine ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', hcc.keep fun e he' o ho => ?_, hdp, hspl, hmt,
        ⟨h512, hMA', hMI'⟩, (show x 12 + 1 < xll m x by omega), ?_⟩
      · rw [cbase, add_w_add]; exact hfk _ (by simp only [cfg_fs, cfgE] at *; omega)
      · show x 13 < (xY m x (xG3 m x Gr)).length
        rw [rows_len]; omega
    · exact ⟨g16, g17, g18, g19, g30, trivial⟩
  · have hd := W3.slots_dS (SlotsAre.left hsl)
    have hd' := W3.slots_dS (SlotsAre.left hsl')
    have n344 : sN 344 m mh = x 10 := by
      rw [sN_val hsl (v := w (x 10)) (by simp [S3.slots, iS2, dS])]; exact C10553.w_toNat (by omega)
    have n344' : sN 344 m m' = x 10 := by
      rw [sN_val hsl' (v := w (x 10)) (by simp [S3.slots, iS2, dS])]; exact C10553.w_toNat (by omega)
    have n328 : sN 328 m mh = xla m x := by
      rw [sN_val hsl (v := w (xla m x)) (by simp [S3.slots, iS2, dS, rS])]; exact C10553.w_toNat (by omega)
    have n328' : sN 328 m m' = xla m x := by
      rw [sN_val hsl' (v := w (xla m x)) (by simp [S3.slots, iS2, dS, rS])]; exact C10553.w_toNat (by omega)
    have n18 : rN 18 mh = x 12 + x 13 + 1 := by simp only [rN, r18, w, BitVec.toNat_ofNat]; omega
    have n18' : rN 18 m' = x 12 + 1 + x 13 := by simp only [rN, g18, w, BitVec.toNat_ofNat]; omega
    simp only [S3.bud, n344, n344', n328, n328', n18, n18']
    rw [W3.bM_same hd hd']
    simp only [bM]
    omega

end ZesuExec.Fn.SortBlock.C9057
