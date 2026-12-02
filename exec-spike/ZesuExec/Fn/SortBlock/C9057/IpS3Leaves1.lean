import ZesuExec.Fn.SortBlock.C9057.IpCuts
import ZesuExec.Fn.SortBlock.C9057.PwLeaves4
import ZesuExec.Fn.SortBlock.C9057.QwLeaves6

/-!
# `sort.block.block__anon_9057`: segment 3's step leaves (S33)

The leaves of the drop's merges that move no element (`IpS3Forms.lean`): the join after
`mergeExternal`'s `memcpy` (`B9057+0x5c70` → `B9057+0x5c7c`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe neg)
open ZesuExec.Fn.SortBlock.C9057.S3

set_option maxRecDepth 8000

namespace S3

/-- The first 16 variables, the rest `0`. -/
def v16 (x : Vars) : Vars := fun j => if j < 16 then x j else 0

theorem v16_tail (x : Vars) : ∀ j, 16 ≤ j → v16 x j = 0 := fun j hj => by
  simp only [v16]; rw [if_neg (by omega)]

/-- A drop's state over a machine whose memory is unchanged. -/
theorem xdrop_keep {m mh m' : Machine} {x : Vars} {F : (Nat → Nat → Byte) → (Nat → Nat → Byte) →
    (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop}
    (hall : ∀ a, m'.mem a = mh.mem a) (h : XDrop m mh x F) : XDrop m m' x F := by
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, h1, hs, hc, h2, h3, h4, h5⟩ := h
  exact ⟨G1, Gp, Chr, Gr, Ch, G, h1, hs.keep fun _ _ _ _ => hall _, hc.keep fun _ _ _ _ => hall _,
    h2, h3, h4, h5⟩

/-- A frame slot read over a machine whose memory is unchanged. -/
theorem sN_keep {m mh m' : Machine} (hall : ∀ a, m'.mem a = mh.mem a) (o : Nat) :
    sN o m m' = sN o m mh := by
  simp only [sN, MergeInPlace.u64, hall]

theorem bI0_keep {m mh m' : Machine} (hall : ∀ a, m'.mem a = mh.mem a) : bI0 m m' = bI0 m mh := by
  simp only [bI0, slS, MergeInPlace.u64, hall]

end S3

/-! ## `B9057+0x5c70` (`cr`) → `B9057+0x5c7c` (`md`) -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5c70_0 : LeafGoal B9057.plan B9057.plan.cuts[346]! (B9057.plan.leaves addr% B9057 + 0x5c70)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s3F_A8 hA
  have s384 : (Sym.init 0 384 8).eval (envF cfg m mh) = ip m (xbs m x) :=
    lvSlot hsl (by simp [S3.slots, dS])
  refine ⟨by simp, by dsimp only; simp only [S3.bud, bM, bF9, bI0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s3F_of (ph := .md) (v16 x) (v16_tail x) hpre he hcom' hlv hip (by simpa [S3.slots] using hsl') ?_ ?_ h8
    · have h' := xdrop_keep hall hP
      obtain ⟨G1, Gp, Chr, Gr, Ch, G, h1, hs, hcc, h2, h3, h4, -, h5⟩ := h'
      exact ⟨G1, Gp, Chr, Gr, Ch, G, h1, hs, hcc, h2, h3, h4, h5⟩
    · simp only [S3.regs, RegsAre]
      exact ⟨(Rotate.reg_at hm' 1).trans s384, trivial⟩
  · simp only [S3.bud, bM, pD, bF9, sN_keep hall, bI0_keep hall]
    omega

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

namespace S3

/-- `24·r` as the code computes it, for `r = w n`. -/
theorem ev24 {n : Nat} (hn : n < 2 ^ 32) :
    (w n) <<< ((BitVec.ofNat 64 5).toNat % 64) - (w n) <<< ((BitVec.ofNat 64 3).toNat % 64) = w (24 * n) := by
  rw [ix24_eval]; congr 1; simp only [w, BitVec.toNat_ofNat]; omega

theorem neg_add_w {a b : Nat} (hb : b ≤ 2 ^ 32) (ha : a < 2 ^ 32) : neg b + w a = w a - w b := by
  apply BitVec.eq_of_toNat_eq
  simp only [neg, w, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- `x` with variable `k` set to `v`. -/
def vset (x : Vars) (k v : Nat) : Vars := fun j => if j = k then v else x j

theorem vset_tail (x : Vars) {k v : Nat} (hk : k < 16 := by decide) :
    ∀ j, 16 ≤ j → vset (v16 x) k v j = 0 := fun j hj => by
  simp only [vset, v16]; rw [if_neg (by omega), if_neg (by omega)]

end S3

/-! ## `B9057+0x5a88` (`oh`) → `B9057+0x5ad0` (`ih`, `t = 0`) -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5a88_0 : LeafGoal B9057.plan B9057.plan.cuts[340]! (B9057.plan.leaves addr% B9057 + 0x5a88)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s3F_A8 hA
  have hn := drop_nums hlv hip hP
  have hl28 := lvLen hpre
  obtain ⟨he, hK, -, -, -, -, hl1, hl2, hl3, -, -⟩ := hn
  have hr' := hr
  simp only [S3.regs, RegsAre] at hr'
  obtain ⟨r18, r19, r20, r24, r25, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, -, -, -, -, -, -, -, hal, hbt⟩ := id hP
  rw [rows_len] at hbt
  have hs := fun (k : Nat) (hk : k < 2 ^ 32) => ev24 hk
  refine ⟨by simp, by dsimp only; simp only [S3.bud, bM, bF9, bI0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  change Match (envF cfg m mh) _ m' at hm'
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g9 : m'.reg (Fin.ofNat 32 9) = ip m (xla m x + x 12 + x 13) := by
    rd hm' 9
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 20 (by decide), v 25 (by decide), r20, r25]
    rw [hs _ (by omega)]
  have g10 : m'.reg (Fin.ofNat 32 10) = neg 0 := by rd hm' 10; rfl
  have g21 : m'.reg (Fin.ofNat 32 21) = cpk m (x 12) := by
    rd hm' 21
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 18 (by decide), r18, qPtr392]
    rw [hs _ (by omega)]
  have g22 : m'.reg (Fin.ofNat 32 22) = ip m (xla m x + xll m x + x 13) := by
    rd hm' 22
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 20 (by decide), v 24 (by decide), r20, r24]
    rw [hs _ (by omega)]
  have g24 : m'.reg (Fin.ofNat 32 24) = w (xla m x + xll m x + x 13) - w (x 10) := by
    rd hm' 24
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 19 (by decide), v 24 (by decide), r19, r24]
    exact neg_add_w (by omega) (by omega)
  have g18 : m'.reg (Fin.ofNat 32 18) = w (x 12) := (Rotate.reg_at hm' 18).trans r18
  have g19 : m'.reg (Fin.ofNat 32 19) = neg (x 10) := (Rotate.reg_at hm' 19).trans r19
  have g20 : m'.reg (Fin.ofNat 32 20) = ptr m := (Rotate.reg_at hm' 20).trans r20
  have g25 : m'.reg (Fin.ofNat 32 25) = w (xla m x + x 12 + x 13) := (Rotate.reg_at hm' 25).trans r25
  have g26 : m'.reg (Fin.ofNat 32 26) = w (xla m x + xll m x + x 13) := (Rotate.reg_at hm' 26).trans r24
  have g27 : m'.reg (Fin.ofNat 32 27) = w (xll m x) := (Rotate.reg_at hm' 27).trans r27
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s3F_of (ph := .ih) (vset (v16 x) 14 0) (vset_tail x) hpre he hcom' hlv hip hsl' (xdrop_keep hall hP) ?_ h8
    exact ⟨g9, g10, g18, g19, g20, g21, g22, g24, g25, g26, g27, trivial⟩
  · simp only [S3.bud, bM, pD, bF9, sN_keep hall, bI0_keep hall, rN, tN, g10, g25]
    simp only [r25, neg, w, BitVec.toNat_ofNat]
    omega

/-! ## `B9057+0x5c7c` (`md`): the arms with slot 280 = 0 (`buffer2.length > 0 or block_size ≤ 512`
is always true) -/

theorem S3.md_280 {m mh : Machine} (hA : (s3F .md).A m mh) :
    (Sym.init 0 280 8).eval (envF cfg m mh) = w 1 := by
  obtain ⟨x, -, -, -, -, -, hsl, -⟩ := s3F_A hA
  exact lvSlot hsl (by simp [S3.slots, pS, ip3S])

theorem B9057.leaf_5c7c_0 : LeafGoal B9057.plan B9057.plan.cuts[347]! (B9057.plan.leaves addr% B9057 + 0x5c7c)[0]! := by
  -- infeasible (arithmetic): slot 280 = 1
  leaf_intro
  intro m mh hA hc
  have p := S3.md_280 hA
  have c := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_lit] at c
  rw [show (S3.env m mh .md) = envF cfg m mh from rfl, p] at c
  exact absurd c (by decide)

theorem B9057.leaf_5c7c_1 : LeafGoal B9057.plan B9057.plan.cuts[347]! (B9057.plan.leaves addr% B9057 + 0x5c7c)[1]! := by
  -- infeasible (arithmetic): slot 280 = 1
  leaf_intro
  intro m mh hA hc
  have p := S3.md_280 hA
  have c := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_lit] at c
  rw [show (S3.env m mh .md) = envF cfg m mh from rfl, p] at c
  exact absurd c (by decide)

namespace S3

/-- A slot's value read as a number. -/
theorem sN_val {m mh : Machine} {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) {o : Nat}
    {v : Word} (h : (o, v) ∈ L) : sN o m mh = v.toNat :=
  MergeInPlace.u64_frame (hs.get h)

/-- A slot listed on both machines with the same value reads the same. -/
theorem sN_same {m mh m' : Machine} {L L' : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L)
    (hs' : SlotsAre m' (frame cfg m) L') (hLL : ∀ p ∈ L, p ∈ L') {o : Nat} (h : ∃ v, (o, v) ∈ L) :
    sN o m m' = sN o m mh := by
  obtain ⟨v, hv⟩ := h
  rw [sN_val hs' (hLL _ hv), sN_val hs hv]

/-- A drop's state with the items and the cache kept. -/
theorem xdrop_keep2 {m mh m' : Machine} {x : Vars} {F : (Nat → Nat → Byte) → (Nat → Nat → Byte) →
    (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop}
    (hit : ∀ e < len m, ∀ o < cfg.E, m'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)))
    (hca : ∀ Ch, CacheIs m mh Ch → CacheIs m m' Ch) (h : XDrop m mh x F) : XDrop m m' x F := by
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, h1, hs, hc, h2, h3, h4, h5⟩ := h
  exact ⟨G1, Gp, Chr, Gr, Ch, G, h1, hs.keep hit, hca Ch hc, h2, h3, h4, h5⟩

end S3

/-! ## `B9057+0x65d4` (`ih2`) → `B9057+0x662c` (`im`) -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_65d4_0 : LeafGoal B9057.plan B9057.plan.cuts[351]! (B9057.plan.leaves addr% B9057 + 0x65d4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s3F_A8 hA
  have hn := drop_nums hlv hip hP
  have hl28 := lvLen hpre
  obtain ⟨he, hK, hb2a, hla, hb12, -, hl1, hl2, hl3, -, hb2⟩ := hn
  have hr' := hr
  simp only [S3.regs, RegsAre] at hr'
  obtain ⟨r16, r17, r18, r19, r30, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, -, -, -, -, -, -, ⟨h512, -, -⟩, hal, hbt⟩ := id hP
  rw [rows_len] at hbt
  have hb2' := hb2 h512
  have hs := fun (k : Nat) (hk : k < 2 ^ 32) => ev24 hk
  have s160 : (Sym.init 0 160 8).eval (envF cfg m mh) = ip m (xb2s m x) :=
    lvSlot hsl (by simp [S3.slots, pS, ip3S])
  refine ⟨by simp, by dsimp only; simp only [S3.bud, bM, bF9, bI0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  change Match (envF cfg m mh) _ m' at hm'
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hsl' : SlotsAre m' (frame cfg m) (S3.slots m x .ih2 ++ [(192, w (x 12)), (368, ip m (xb2s m x + x 12))]) :=
    SlotsAre.append (lvSlotsKeep hm' (by decide) rfl hsl)
      ⟨lvU64Val hm' (by decide) rfl (by decide) (by simp only [Sym.eval_var, v 30 (by decide), r30]),
        lvU64Val hm' (by decide) rfl (by decide) (by
          simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 30 (by decide), r30, s160]
          rw [hs _ (by omega), ip_add]), trivial⟩
  have g10 : m'.reg (Fin.ofNat 32 10) = w (x 12 + x 13 + 1) := by
    rd hm' 10
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 18 (by decide), r18]
    exact C10553.w_add _ _
  have g22 : m'.reg (Fin.ofNat 32 22) = ip m (xla m x + xll m x + x 13) := by
    rd hm' 22
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 17 (by decide), v 19 (by decide), r17, r19]
    rw [hs _ (by omega), ip_add]
  have g23 : m'.reg (Fin.ofNat 32 23) = ip m (xla m x + x 12 + x 13) + w 11 := by
    rd hm' 23
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 16 (by decide), v 18 (by decide), r16, r18]
    rw [hs _ (by omega)]
    simp only [ip, add_w_add]; congr 2; omega
  have g19 : m'.reg (Fin.ofNat 32 19) = w (x 13) := (Rotate.reg_at hm' 19).trans r19
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s3F_of (ph := .im) (v16 x) (v16_tail x) hpre he hst.1 hlv hip hsl'
      (xdrop_keep2 hst.2 (fun Ch hC => cacheKeep9 hm' (by decide) rfl hC) hP) ?_ h8
    exact ⟨g10, g19, g22, g23, trivial⟩
  · have e := fun o h => sN_same hsl hsl' (fun p hp => List.mem_append_left _ hp) (o := o) h
    have eI : bI0 m m' = bI0 m mh := by
      have h112 := e 112 (by simp [S3.slots, pS, ip3S, i1B, exists_or, exists_eq', exists_eq])
      simp only [sN] at h112
      simp only [bI0, slS, h112]
    simp only [S3.bud, bM, pD, bF9, eI, rN, g10, r18,
      e 208 (by simp [S3.slots, pS, exists_or, exists_eq', exists_eq]), e 344 (by simp [S3.slots, iS2, dS, exists_or, exists_eq', exists_eq]), e 328 (by simp [S3.slots, iS2, dS, rS, exists_or, exists_eq', exists_eq]),
      e 336 (by simp [S3.slots, iS2, dS, rS, exists_or, exists_eq', exists_eq]), e 264 (by simp [S3.slots, iS2, dS, rS, exists_or, exists_eq', exists_eq]),
      e 272 (by simp [S3.slots, iS2, dS, rS, exists_or, exists_eq', exists_eq]), e 376 (by simp [S3.slots, iS2, dS, exists_or, exists_eq', exists_eq]),
      e 312 (by simp [S3.slots, pS, ip3S, exists_or, exists_eq', exists_eq])]
    simp only [w, BitVec.toNat_ofNat]
    omega

end ZesuExec.Fn.SortBlock.C9057
