import ZesuExec.Fn.SortBlock.C10553.IpMergeLib

/-!
# `sort.block.block__anon_10553`: the pair loop's tagging swaps, `firstA` into the cache or `buffer2`, the rolling loop's start and the final merge's start, leaves (S28, P3; plan 373–379)
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy Inv MergeOf Sorted)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

theorem B10553.leaf_4150_0 : LeafGoal B10553.plan B10553.plan.cuts[374]! (B10553.plan.leaves addr% B10553 + 0x4150)[0]! := by
  -- infeasible (arithmetic)
  leaf_intro
  intro m mh hA hc
  have c1 := hc _ List.mem_cons_self
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨x, hpre, -, -, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  obtain ⟨G1, Gp, G, ⟨-, -, hok⟩, -⟩ := hP
  obtain ⟨-, -, -, -, -, hK, ham, hme, -, -, h2a, -, -, -, h512⟩ := hok
  have hl26 := len_lt hpre
  have hpb := pair_bounds hlv hip.2.2
  have s256 := slot_init hsl (off := 256) (v := w (b2e m (x 1) (x 0) (x 3))) (by simp [ipSlots])
  have s216 := slot_init hsl (off := 216) (v := w (b2s m (x 1) (x 0) (x 3))) (by simp [ipSlots])
  have r10 : mh.reg (Fin.ofNat 32 10) = w (xf m x) := regsAre_get hR (by simp [I3.regs])
  have hf : xf m x < xK m x := Nat.mod_lt _ hK
  have hf' : xf m x ≤ xmA m x - xa m x := Nat.mod_le _ _
  have h2a' : b2e m (x 1) (x 0) (x 3) ≤ xa m x := h2a
  have h512' : 512 < xK m x → b2s m (x 1) (x 0) (x 3) < b2e m (x 1) (x 0) (x 3) := h512
  have hme' : xmA m x < pe m (x 1) (x 0) (x 2) := hme
  simp only [I3.env, SBool.eval, beq_iff_eq, Sym.eval_var, Sym.eval_lit, envF_vars cfg m mh 10 (by decide),
    r10, s256, s216] at c1 c2
  rw [show (513#64) = w 513 from rfl, w_ult (by omega) (by decide)] at c1
  have := congrArg BitVec.toNat c2
  simp only [w, BitVec.toNat_ofNat] at this
  simp at c1
  omega

/-! ## Helpers -/

section
variable {m mh m' : Machine} {ss : SState}

/-- A register a run from `SF` leaves alone. -/
theorem a2_keep (hm : Match (envF cfg m mh) ss m') {r : Nat} (hr : r < 32) (hS : ss.reg r = .var r) :
    m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
  rw [ZesuExec.Fn.Rotate.reg_at hm r hr, hS, Sym.eval_var, envF_vars cfg m mh r hr]

/-- A register a run from `SF` sets to another one's start value. -/
theorem a2_mv (hm : Match (envF cfg m mh) ss m') {r q : Nat} (hr : r < 32) (hq : q < 32)
    (hS : ss.reg r = .var q) : m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 q) := by
  rw [ZesuExec.Fn.Rotate.reg_at hm r hr, hS, Sym.eval_var, envF_vars cfg m mh q hq]

theorem a2_sN {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) {o v : Nat} (hm : (o, w v) ∈ L)
    (hv : v < 2 ^ 64) : sN o m mh = v := by
  unfold sN; rw [MergeInPlace.u64_frame (SlotsAre.get hs hm), w_toNat hv]

theorem a2_rN {r v : Nat} (h : mh.reg (Fin.ofNat 32 r) = w v) (hv : v < 2 ^ 64) : rN r mh = v := by
  unfold rN; rw [h, w_toNat hv]

/-- The cache, kept by a run from `SF` that writes only below offset 424. -/
theorem a2_cache (hm : Match (envF cfg m mh) ss m') (hr : 0 < ss.regions.length)
    (hw : (ss.mem.all fun x => x.r != 0 || decide (x.off + x.n ≤ 424)) = true)
    (hc : Common cfg m mh) (h : Pre cfg m) {Ch : Nat → Nat → Byte} (hC : CacheIs m mh Ch) :
    CacheIs m m' Ch :=
  hC.keep fun e he o ho => by
    rw [cbase_add]
    exact frame_keep_hi hm hr hw hc h (by omega) (by simp only [cfg_fs, cfgE] at *; omega)

/-- The rolling state, kept by a run that keeps the items and the cache. -/
theorem a2_xroll {x : Vars} {F : (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop}
    (hk : ∀ e < len m, ∀ o < cfg.E, m'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)))
    (hck : ∀ {Ch : Nat → Nat → Byte}, CacheIs m mh Ch → CacheIs m m' Ch) (h : XRoll m mh x F) :
    XRoll m m' x F := by
  obtain ⟨G1, Gp, Ch, G, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨G1, Gp, Ch, G, h1, h2.keep hk, hck h3, h4, h5, h6⟩

end

/-- The pair's numbers, stated over the variables' abbreviations (for `omega`). -/
theorem a2_nums {m : Machine} {x : Vars} {G1 Gp : Nat → Nat → Byte} (hpre : Pre cfg m)
    (hlv : LvOk m (x 0) (x 1)) (hip : IpOk m (x 0) (x 1) (x 3) (x 2))
    (hc : PCtx m (x 0) (x 1) (x 3) (x 2) G1 Gp) :
    0 < xK m x ∧ xa m x ≤ xmA m x ∧ xmA m x < xe m x ∧ xe m x ≤ len m ∧ len m < 2 ^ 26 ∧
      xf m x < xK m x ∧ xf m x + xK m x * xn m x = xmA m x - xa m x ∧ xn m x ≤ xa m x ∧
      (xP m x).b2e ≤ xa m x ∧ xb2s m x ≤ (xP m x).b2e ∧ (512 < xK m x → xb2s m x < (xP m x).b2e) ∧
      xe m x = pe m (x 1) (x 0) (x 2) ∧ xb2s m x = b2s m (x 1) (x 0) (x 3) ∧
      (xP m x).b2e = b2e m (x 1) (x 0) (x 3) := by
  obtain ⟨-, -, hok⟩ := hc
  obtain ⟨-, -, -, -, -, hK, ham, hme, hna, hb2, hb2a, -, -, -, hbig⟩ := hok
  have hpb := pair_bounds hlv hip.2.2
  exact ⟨hK, ham, hme, hpb.2.2.1, len_lt hpre, Nat.mod_lt _ hK, Nat.mod_add_div _ _, hna, hb2a, hb2, hbig,
    rfl, rfl, rfl⟩

theorem B10553.leaf_4178_0 : LeafGoal B10553.plan B10553.plan.cuts[375]! (B10553.plan.leaves addr% B10553 + 0x4178)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hpb := pair_bounds hlv hip.2.2
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud, bF, bI0]; omega
  dsimp only [I3.env] at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hR0 := hR
  simp only [I3.regs, RegsAre] at hR0
  obtain ⟨q9, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, -⟩ := hR0
  have hR' : RegsAre m' (I3.regs m x .b0c8) := by
    simp only [I3.regs, RegsAre]
    exact ⟨(a2_keep hm' (by decide) rfl).trans q9, (a2_keep hm' (by decide) rfl).trans q18,
      (a2_keep hm' (by decide) rfl).trans q19, (a2_keep hm' (by decide) rfl).trans q21,
      (a2_keep hm' (by decide) rfl).trans q22, (a2_keep hm' (by decide) rfl).trans q23,
      (a2_keep hm' (by decide) rfl).trans q24, (a2_keep hm' (by decide) rfl).trans q25,
      (a2_keep hm' (by decide) rfl).trans q26, (a2_keep hm' (by decide) rfl).trans q27,
      (a2_mv hm' (by decide) (by decide) rfl).trans q20, trivial⟩
  have hP' : I3.P m m' x .b0c8 := by
    obtain ⟨h1, h2⟩ := hP
    exact ⟨a2_xroll hst.2 (a2_cache hm' (by decide) (by decide) hcom hpre) h1, h2⟩
  exit_intro
  all_goals dsimp only
  · rw [he]; rfl
  · exact i3F_of (ph := .b0c8) (vars16 x) (vars16_tail x) hpre (by rw [he]; rfl) hst.1 hlv hip hsl' hP' hR'
  · simp only [I3.bud, bF, bI0]
    have e1 := slS_eq hsl' (by simp [ipSlots]) hlv hl26
    have e2 := slS_eq hsl (by simp [ipSlots]) hlv hl26
    have e3 := a2_sN hsl' (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
    have e4 := a2_sN hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
    have e5 : rN 19 m' = rN 19 mh := by unfold rN; rw [a2_keep hm' (by decide) rfl]
    rw [e1, e2, e3, e4, e5]
    omega

/-- `x` with variable `i` set to `v`. -/
def a2_setv (x : Vars) (i v : Nat) : Vars := fun j => if j = i then v else x j

theorem B10553.leaf_41ac_0 : LeafGoal B10553.plan B10553.plan.cuts[376]! (B10553.plan.leaves addr% B10553 + 0x41ac)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hpb := pair_bounds hlv hip.2.2
  have hR0 := hR
  simp only [I3.regs, RegsAre] at hR0
  obtain ⟨q9, q10, q11, q12, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q29, -⟩ := hR0
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud, bF, bI0]; omega
  dsimp only [I3.env] at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have g13 : m'.reg (Fin.ofNat 32 13) = ip m (xb2s m x + x 10 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 13 (by decide)]
    show (Sym.bin .add (.var 9) (.bin .add (.init 0 224 8) (.bin .mul (.var 11) (.var 27)))).eval _ = _
    rw [Sym.eval_bin, Sym.eval_bin, Sym.eval_bin, Sym.eval_var, Sym.eval_var, Sym.eval_var,
      envF_vars cfg m mh 9 (by decide), envF_vars cfg m mh 11 (by decide), envF_vars cfg m mh 27 (by decide),
      q9, q11, q27, slot_init hsl (off := 224) (v := w (104 * (b2s m (x 1) (x 0) (x 3) + 1))) (by simp [ipSlots])]
    simp only [BinOp.eval, w_mul, w_add, BitVec.add_zero, ip]
    congr 2
    show 104 * (b2s m (x 1) (x 0) (x 3) + 1) + x 10 * 104 = 104 * (b2s m (x 1) (x 0) (x 3) + x 10 + 1)
    omega
  have hR' : RegsAre m' (I3.regs m (a2_setv x 11 0) .b09c) := by
    simp only [I3.regs, RegsAre]
    refine ⟨(a2_keep hm' (by decide) rfl).trans q9, (a2_keep hm' (by decide) rfl).trans q10,
      (a2_keep hm' (by decide) rfl).trans q11, (a2_keep hm' (by decide) rfl).trans q12, g13,
      (a2_mv hm' (by decide) (by decide) rfl).trans (by rw [q20]; exact (BitVec.add_zero _).symm),
      (a2_mv hm' (by decide) (by decide) rfl).trans (by rw [q12]; exact (BitVec.add_zero _).symm),
      (a2_keep hm' (by decide) rfl).trans q18, (a2_keep hm' (by decide) rfl).trans q19,
      (a2_keep hm' (by decide) rfl).trans q20, (a2_keep hm' (by decide) rfl).trans q21,
      (a2_keep hm' (by decide) rfl).trans q22, (a2_keep hm' (by decide) rfl).trans q23,
      (a2_keep hm' (by decide) rfl).trans q24, (a2_keep hm' (by decide) rfl).trans q25,
      (a2_keep hm' (by decide) rfl).trans q26, (a2_keep hm' (by decide) rfl).trans q27,
      (a2_keep hm' (by decide) rfl).trans q29, trivial⟩
  have hP' : XTag m m' x (fun Gp G => G = xchB (xb2s m x + x 10) (xa m x + x 10) 0
      (bswapG (tagG Gp (xa m x + xf m x) (xK m x) (xn m x)) (xa m x) (xb2s m x) (x 10)) ∧
      x 10 < xf m x ∧ 512 < xf m x ∧ 0 < cfg.E) := by
    obtain ⟨G1, Gp, G, h1, h2, h3, hG, h4, h5⟩ := hP
    exact ⟨G1, Gp, G, h1, h2.keep hst.2, h3, by rw [xchB_zero]; exact hG, h4, h5, by decide⟩
  exit_intro
  all_goals dsimp only
  · rw [he]; rfl
  · exact i3F_of (ph := .b09c) (vars16 (a2_setv x 11 0)) (vars16_tail _) hpre (by rw [he]; rfl) hst.1
      hlv hip hsl' hP' hR'
  · simp only [I3.bud, bF, bI0]
    have e1 := slS_eq hsl' (by simp [ipSlots]) hlv hl26
    have e2 := slS_eq hsl (by simp [ipSlots]) hlv hl26
    have e3 := a2_sN hsl' (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
    have e4 := a2_sN hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
    have e5 : rN 19 m' = rN 19 mh := by unfold rN; rw [a2_keep hm' (by decide) rfl]
    have e6 : rN 10 m' = rN 10 mh := by unfold rN; rw [a2_keep hm' (by decide) rfl]
    have e7 : rN 11 m' = rN 11 mh := by unfold rN; rw [a2_keep hm' (by decide) rfl]
    have e8 : wd 15 12 m' = 0 := by
      unfold wd; rw [a2_mv hm' (r := 15) (q := 12) (by decide) (by decide) rfl, a2_keep hm' (by decide) rfl]
      simp
    rw [e1, e2, e3, e4, e5, e6, e7, e8]
    omega

/-- The rolling state's numbers at `B10553+0x41f8` (`lr = lbl = ix = 0`, `blockA.end = minA`). -/
theorem b0c8_st {m mh : Machine} {x : Vars} (hP : I3.P m mh x .b0c8) :
    xla m x = xa m x ∧ xll m x = xf m x ∧ xbs m x = xa m x + xf m x ∧ xlb0 m x = 0 ∧
      xlb1 m x = 0 := by
  obtain ⟨-, h4, h5, h6, h7, h8, h9⟩ := hP
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [xla, xll, xbs, xlb0, xlb1, RPar.bs, RPar.la, RPar.ll, RPar.Ac, h4, h6, h9]

theorem B10553.leaf_41f8_0 : LeafGoal B10553.plan B10553.plan.cuts[378]! (B10553.plan.leaves addr% B10553 + 0x41f8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hpb := pair_bounds hlv hip.2.2
  have hR0 := hR
  simp only [I3.regs, RegsAre] at hR0
  obtain ⟨q9, q18, q19, q21, q22, q23, q24, q25, q26, q27, q29, -⟩ := hR0
  obtain ⟨hla, hll, hbs, hlb0, hlb1⟩ := b0c8_st hP
  have hP0 := hP
  obtain ⟨⟨_, _, _, _, hctx, -⟩, h4, h5, h6, h7, h8, h9⟩ := hP0
  obtain ⟨hK, ham, hme, hel, -, hfK, hfn, -, -, -, -, hxe, -, -⟩ := a2_nums hpre hlv hip hctx
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, bne_iff_ne, ne_eq, Sym.eval_var, envF_vars cfg m mh 22 (by decide),
    envF_vars cfg m mh 29 (by decide), q22, q29] at c1
  have hn : 0 < xn m x := by
    rcases Nat.eq_zero_or_pos (xn m x) with h0 | h0
    · rw [h0, Nat.mul_zero] at hfn
      exact absurd (congrArg w (show xmA m x = xa m x + xf m x by omega)) c1
    · exact h0
  have hKn : xK m x ≤ xK m x * xn m x := Nat.le_mul_of_pos_right _ hn
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud, bF, bI0]; omega
  dsimp only [I3.env] at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have v24 : (Sym.var 24).eval (envF cfg m mh) = w (xe m x) := by
    rw [Sym.eval_var, envF_vars cfg m mh 24 (by decide), q24]
  have hsl0 := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b258) := by
    have hAB : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3)) :=
      slots_sub hsl0 fun p hp => List.mem_append_left _ hp
    have hC : SlotsAre m' (frame cfg m) (I3.slots m x .b0c8) :=
      slots_sub hsl0 fun p hp => List.mem_append_right _ hp
    simp only [I3.slots, SlotsAre] at hC
    refine SlotsAre.append hAB ?_
    simp only [I3.slots, SlotsAre]
    refine ⟨frameU64_val hm' (by decide) rfl (by omega)
        (by rw [Sym.eval_bin, v24, Sym.eval_var, envF_vars cfg m mh 23 (by decide), q23]
            exact w_sub (by omega) (by omega)),
      frameU64_val hm' (by decide) rfl (by omega) v24, hC.1, hC.2.1, hC.2.2.1,
      frameU64_val hm' (by decide) rfl (by omega) (by rw [Sym.eval_lit, hlb0]), trivial⟩
  have hR' : RegsAre m' (I3.regs m x .b258) := by
    simp only [I3.regs, RegsAre]
    refine ⟨(a2_keep hm' (by decide) rfl).trans q9, (a2_keep hm' (by decide) rfl).trans q18,
      (a2_keep hm' (by decide) rfl).trans (by rw [q19, hla]), ?_,
      (a2_keep hm' (by decide) rfl).trans (by rw [q22, h6]), ?_,
      (a2_keep hm' (by decide) rfl).trans q25, ?_, (a2_keep hm' (by decide) rfl).trans q27,
      (a2_keep hm' (by decide) rfl).trans (by rw [q29, hbs]),
      (a2_mv hm' (by decide) (by decide) rfl).trans (by rw [q29, hla, hll]),
      (a2_mv hm' (by decide) (by decide) rfl).trans (by rw [q22, h7]), trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 21 (by decide)]
      show (Sym.bin .add (.var 21) (.var 22)).eval _ = _
      rw [Sym.eval_bin, Sym.eval_var, Sym.eval_var, envF_vars cfg m mh 21 (by decide),
        envF_vars cfg m mh 22 (by decide), q21, q22, h8]
      simp only [BinOp.eval, w_add]; congr 1; omega
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 24 (by decide), h9]
      exact slot_init hsl (by simp [ipSlots])
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 26 (by decide), hlb1]; rfl
  have hP' : I3.P m m' x .b258 := by
    obtain ⟨G1, Gp, Ch, G, h1, h2, h3, h4', h5', -⟩ :=
      a2_xroll hst.2 (a2_cache hm' (by decide) (by decide) hcom hpre) hP.1
    exact ⟨G1, Gp, Ch, G, h1, h2, h3, h4', h5', by rw [h9]; exact hn⟩
  exit_intro
  all_goals dsimp only
  · rw [he]; rfl
  · exact i3F_of (ph := .b258) (vars16 x) (vars16_tail x) hpre (by rw [he]; rfl) hst.1 hlv hip hsl' hP' hR'
  · simp only [I3.bud, bF, bI0, psi]
    have e1 := slS_eq hsl' (by simp [ipSlots]) hlv hl26
    have e2 := slS_eq hsl (by simp [ipSlots]) hlv hl26
    have e3 := a2_sN hsl' (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
    have e4 := a2_sN hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
    have e6 := a2_sN hsl' (o := 344) (v := xlb0 m x) (by simp [I3.slots]) (by omega)
    have e7 := a2_rN (regsAre_get hR' (r := 19) (v := w (xla m x)) (by simp [I3.regs])) (by omega)
    have e8 := a2_rN (regsAre_get hR' (r := 29) (v := w (xbs m x)) (by simp [I3.regs])) (by omega)
    have e9 := a2_rN (regsAre_get hR' (r := 26) (v := w (xlb1 m x)) (by simp [I3.regs])) (by omega)
    have e10 := a2_rN q19 (by omega)
    rw [e1, e2, e3, e4, e6, e7, e8, e9, e10, hla, hbs, hlb0, hlb1]
    have : xe m x = pe m (x 1) (x 0) (x 2) := rfl
    split <;> omega

/-- At `B10553+0x41f8` with `blockA` empty (`minA = A.start + firstA`): the rolling state is the final
merge's (`ix = n = 0`), `lastA = firstA = A`. -/
theorem b0c8_fin {m mh : Machine} {x : Vars} (hP : I3.P m mh x .b0c8) (heq : xmA m x = xa m x + xf m x)
    {Q : Prop} (hQ : Q) :
    XFin m mh x (fun _ Chr Gr Ch G => G = Gr ∧ Ch = Chr ∧ Q) ∧ xla m x = xa m x ∧
      xll m x = xmA m x - xa m x := by
  obtain ⟨⟨G1, Gp, Ch, G, hc, hG, hC, hI, -, -⟩, h4, h5, h6, h7, h8, h9⟩ := hP
  have hK : 0 < (xP m x).K := hc.2.2.2.2.2.2.2.1
  have hf : (xP m x).f < (xP m x).K := Nat.mod_lt _ hK
  have heq' : (xP m x).mA = (xP m x).a + (xP m x).f := heq
  have hn : (xP m x).n = 0 := Nat.div_eq_of_lt (by omega)
  refine ⟨⟨G1, Gp, Ch, G, Ch, G, hc, hG, hC, hI, by rw [h9, hn], rfl, rfl, hQ⟩, ?_, ?_⟩
  · simp [xla, RPar.la, RPar.Ac, h4, h6, h9]
  · simp only [xll, RPar.ll, h9, ↓reduceIte]; simp only [xmA, xa, xf] at heq ⊢; omega

section
variable {m mh m' : Machine} {ss : SState}

theorem a2_slot_keep (hm : Match (envF cfg m mh) ss m') (hr : 0 < ss.regions.length)
    {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) {o : Nat} {v : Word} (hmem : (o, v) ∈ L)
    (hk : keepB ss.mem o = true) : FrameU64 m' (frame cfg m) o v :=
  frameU64_keep hm hr hk (SlotsAre.get hs hmem)

end

theorem B10553.leaf_41f8_1 : LeafGoal B10553.plan B10553.plan.cuts[378]! (B10553.plan.leaves addr% B10553 + 0x41f8)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hpb := pair_bounds hlv hip.2.2
  have hR0 := hR
  simp only [I3.regs, RegsAre] at hR0
  obtain ⟨q9, q18, q19, q21, q22, q23, q24, q25, q26, q27, q29, -⟩ := hR0
  obtain ⟨⟨_, _, _, _, hctx, -⟩, -⟩ := id hP
  obtain ⟨hK, ham, hme, hel, -, hfK, hfn, -, -, -, -, hxe, -, -⟩ := a2_nums hpre hlv hip hctx
  have hf' : xf m x ≤ xmA m x - xa m x := Nat.mod_le _ _
  have c1 := hc _ List.mem_cons_self
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval, beq_iff_eq, Sym.eval_var, Sym.eval_lit, envF_vars cfg m mh 22 (by decide),
    envF_vars cfg m mh 29 (by decide), envF_vars cfg m mh 26 (by decide), q22, q29, q26] at c1 c2
  rw [show (513#64) = w 513 from rfl, w_ult (by omega) (by decide)] at c2
  simp only [decide_eq_true_eq] at c2
  have heq : xmA m x = xa m x + xf m x := by
    have := congrArg BitVec.toNat c1
    simp only [w, BitVec.toNat_ofNat] at this
    omega
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud, bF, bI0]; omega
  dsimp only [I3.env] at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hP2 : I3.P m m' x .b0c8 := ⟨a2_xroll hst.2 (a2_cache hm' (by decide) (by decide) hcom hpre) hP.1, hP.2⟩
  obtain ⟨hX, hla, hll⟩ := b0c8_fin hP2 heq (Q := xll m x ≤ 512) (by
    rw [(b0c8_st hP).2.1]; omega)
  have hsl0 := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .c0e4) := by
    have hAB : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3)) :=
      slots_sub hsl0 fun p hp => List.mem_append_left _ hp
    have hC : SlotsAre m' (frame cfg m) (I3.slots m x .b0c8) :=
      slots_sub hsl0 fun p hp => List.mem_append_right _ hp
    simp only [I3.slots, SlotsAre] at hC
    refine SlotsAre.append hAB ?_
    simp only [I3.slots, SlotsAre]
    exact ⟨frameU64_val hm' (by decide) rfl (by omega)
        (by rw [Sym.eval_var, envF_vars cfg m mh 24 (by decide), q24]), hC⟩
  have hR' : RegsAre m' (I3.regs m x .c0e4) := by
    simp only [I3.regs, RegsAre]
    refine ⟨(a2_keep hm' (by decide) rfl).trans q9, (a2_keep hm' (by decide) rfl).trans q18,
      (a2_keep hm' (by decide) rfl).trans (by rw [q19, hla]), (a2_keep hm' (by decide) rfl).trans q23,
      (a2_keep hm' (by decide) rfl).trans q24, (a2_keep hm' (by decide) rfl).trans q25,
      (a2_keep hm' (by decide) rfl).trans (by rw [q26, hll]), (a2_keep hm' (by decide) rfl).trans q27,
      (a2_mv hm' (by decide) (by decide) rfl).trans (by rw [q22, hla, hll]; congr 1; omega), trivial⟩
  exit_intro
  all_goals dsimp only
  · rw [he]; rfl
  · exact i3F_of (ph := .c0e4) (vars16 x) (vars16_tail x) hpre (by rw [he]; rfl) hst.1 hlv hip hsl' hX hR'
  · simp only [I3.bud, bF, bI0]
    have e1 := slS_eq hsl' (by simp [ipSlots]) hlv hl26
    have e2 := slS_eq hsl (by simp [ipSlots]) hlv hl26
    have e3 := a2_sN hsl' (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
    have e4 := a2_sN hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
    have e5 : rN 19 m' = rN 19 mh := by unfold rN; rw [a2_keep hm' (by decide) rfl]
    rw [e1, e2, e3, e4, e5]
    omega

theorem B10553.leaf_41f8_2 : LeafGoal B10553.plan B10553.plan.cuts[378]! (B10553.plan.leaves addr% B10553 + 0x41f8)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hpb := pair_bounds hlv hip.2.2
  have hR0 := hR
  simp only [I3.regs, RegsAre] at hR0
  obtain ⟨q9, q18, q19, q21, q22, q23, q24, q25, q26, q27, q29, -⟩ := hR0
  obtain ⟨⟨_, _, _, _, hctx, -⟩, -⟩ := id hP
  obtain ⟨hK, ham, hme, hel, -, hfK, hfn, -, -, -, -, hxe, -, -⟩ := a2_nums hpre hlv hip hctx
  have hf' : xf m x ≤ xmA m x - xa m x := Nat.mod_le _ _
  have c1 := hc _ List.mem_cons_self
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval, beq_iff_eq, Sym.eval_var, Sym.eval_lit, envF_vars cfg m mh 22 (by decide),
    envF_vars cfg m mh 29 (by decide), envF_vars cfg m mh 26 (by decide), q22, q29, q26] at c1 c2
  rw [show (513#64) = w 513 from rfl, w_ult (by omega) (by decide)] at c2
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c2
  have heq : xmA m x = xa m x + xf m x := by
    have := congrArg BitVec.toNat c1
    simp only [w, BitVec.toNat_ofNat] at this
    omega
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud, bF, bI0]; omega
  dsimp only [I3.env] at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hP2 : I3.P m m' x .b0c8 := ⟨a2_xroll hst.2 (a2_cache hm' (by decide) (by decide) hcom hpre) hP.1, hP.2⟩
  obtain ⟨hX, hla, hll⟩ := b0c8_fin hP2 heq (Q := 512 < xll m x) (by
    rw [(b0c8_st hP).2.1]; omega)
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hR' : RegsAre m' (I3.regs m x .b0f0) := by
    simp only [I3.regs, RegsAre]
    refine ⟨(a2_keep hm' (by decide) rfl).trans q9, ?_, (a2_keep hm' (by decide) rfl).trans q18,
      (a2_keep hm' (by decide) rfl).trans (by rw [q19, hla]), (a2_keep hm' (by decide) rfl).trans q23,
      (a2_keep hm' (by decide) rfl).trans q24, (a2_keep hm' (by decide) rfl).trans q25,
      (a2_keep hm' (by decide) rfl).trans (by rw [q26, hll]), (a2_keep hm' (by decide) rfl).trans q27,
      (a2_mv hm' (by decide) (by decide) rfl).trans (by rw [q22, hla, hll]; congr 1; omega), trivial⟩
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11 (by decide)]
    exact slot_init hsl (by simp [ipSlots])
  exit_intro
  all_goals dsimp only
  · rw [he]; rfl
  · exact i3F_of (ph := .b0f0) (vars16 x) (vars16_tail x) hpre (by rw [he]; rfl) hst.1 hlv hip hsl' hX hR'
  · simp only [I3.bud, bF, bI0]
    have e1 := slS_eq hsl' (by simp [ipSlots]) hlv hl26
    have e2 := slS_eq hsl (by simp [ipSlots]) hlv hl26
    have e3 := a2_sN hsl' (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
    have e4 := a2_sN hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
    have e5 : rN 19 m' = rN 19 mh := by unfold rN; rw [a2_keep hm' (by decide) rfl]
    rw [e1, e2, e3, e4, e5]
    omega

/-- At `B10553+0x4220` (`lastA > 512`), `buffer2` is nonempty: slot 256 (`buffer2.end`) differs from
`a1 = buffer2.start`. -/
theorem b0f0_b2 {m mh : Machine} (hA : (i3F .b0f0).A m mh)
    (h : (Sym.init 0 256 8).eval (envF cfg m mh) = mh.reg (Fin.ofNat 32 11)) : False := by
  obtain ⟨x, hpre, -, -, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  have hfb := fin_bounds hlv hip hP
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hll⟩ := hP
  have hl26 := len_lt hpre
  have s256 := slot_init hsl (off := 256) (v := w (b2e m (x 1) (x 0) (x 3))) (by simp [ipSlots])
  have r11 : mh.reg (Fin.ofNat 32 11) = w (xb2s m x) := regsAre_get hR (by simp [I3.regs])
  have r11' : mh.reg (Fin.ofNat 32 11) = w (b2s m (x 1) (x 0) (x 3)) := r11
  rw [s256, r11'] at h
  have := congrArg BitVec.toNat h
  simp only [w, BitVec.toNat_ofNat] at this
  obtain ⟨he, h1, h2, h3, h5⟩ := hfb
  have h3' : b2e m (x 1) (x 0) (x 3) ≤ xa m x := h3
  have h5' : b2s m (x 1) (x 0) (x 3) + xll m x ≤ b2e m (x 1) (x 0) (x 3) := h5 hll
  omega

theorem B10553.leaf_4220_0 : LeafGoal B10553.plan B10553.plan.cuts[379]! (B10553.plan.leaves addr% B10553 + 0x4220)[0]! := by
  -- infeasible (arithmetic)
  leaf_intro
  intro m mh hA hc
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, beq_iff_eq] at c1
  exact (b0f0_b2 hA c1).elim

theorem B10553.leaf_4220_1 : LeafGoal B10553.plan B10553.plan.cuts[379]! (B10553.plan.leaves addr% B10553 + 0x4220)[1]! := by
  -- infeasible (arithmetic)
  leaf_intro
  intro m mh hA hc
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, beq_iff_eq] at c1
  exact (b0f0_b2 hA c1).elim

/-! ## The tagging loop's byte swap (`B10553+0x4114`) -/

section
variable {m mh m' : Machine}

private theorem a2_byteList_congr {f g : Nat → Byte} :
    ∀ (k n : Nat), (∀ j, k ≤ j → j < k + n → f j = g j) → byteList f k n = byteList g k n
  | _, 0, _ => rfl
  | k, n + 1, h => by
    simp only [byteList]
    rw [h k (Nat.le_refl _) (by omega),
      a2_byteList_congr (k + 1) n (fun j h1 h2 => h j (by omega) (by omega))]

theorem a2_sN_keep (hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j))
    {o : Nat} (ho : o + 8 ≤ cfg.fs) : sN o m m' = sN o m mh := by
  unfold sN MergeInPlace.u64
  rw [a2_byteList_congr o 8 fun j _ hj => by rw [hk j (by omega)]]

theorem a2_bI0_keep (hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) :
    bI0 m m' = bI0 m mh := by
  have := a2_sN_keep hk (o := 280) (by simp [cfg_fs])
  unfold sN at this
  simp only [bI0, slS, this]

theorem a2_rN_eq {r r' : Nat} (h : m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r')) :
    rN r m' = rN r' mh := by
  simp only [rN, h]

theorem a2_xchB_comm {a b : Nat} (k : Nat) (G : Nat → Nat → Byte) (h : a ≠ b) :
    xchB a b k G = xchB b a k G := by
  funext e o; simp only [xchB]
  by_cases h1 : e = a
  · subst h1; simp [h]
  · simp [h1]

/-- The tagging loop's numbers: block `x 10` inside `A`, after the tags. -/
theorem afe4_bounds {x : Vars} (hK : 0 < xK m x) (hfn : xf m x + xK m x * xn m x = xmA m x - xa m x)
    (ham : xa m x ≤ xmA m x) (hna : xn m x ≤ xa m x) (hx : x 10 < xn m x) :
    xa m x + xf m x + x 10 * xK m x + xK m x ≤ xmA m x ∧ x 10 < xa m x := by
  have := Nat.mul_le_mul_right (xK m x) (show x 10 + 1 ≤ xn m x by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (xn m x)] at this
  omega

end

theorem B10553.leaf_4114_0 : LeafGoal B10553.plan B10553.plan.cuts[373]! (B10553.plan.leaves addr% B10553 + 0x4114)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r13, r14, r15, r18, r19, r20, r22, r23, r24, r25, r26, r27, r29, -⟩ := hr'
  obtain ⟨G1, Gp, G, hctx, hG, hNeed, rfl, hx10, hx11⟩ := hP
  obtain ⟨hK, ham, hme, hel, hl26, hfK, hfn, hna, -⟩ := a2_nums hpre hlv hip hctx
  obtain ⟨hb1, hb2⟩ := afe4_bounds hK hfn ham hna hx10
  have c1 : mh.reg (Fin.ofNat 32 13) + 1 ≠ mh.reg (Fin.ofNat 32 27) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv] using this
  have hx13 : x 11 + 1 ≠ 104 := fun h => c1 (by
    rw [r13, r27, show (1 : Word) = w 1 from rfl, w_add, h])
  have h11' : x 11 < 104 := hx11
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [show rN 13 mh = x 11 from a2_rN r13 (by omega)]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 14 (some 13) 15 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hab : xa m x + xf m x + x 10 * xK m x ≠ x 10 := by omega
  rw [a2_xchB_comm _ _ (Ne.symm hab)] at hG
  have hst := stepBK (a := xa m x + xf m x + x 10 * xK m x) (b := x 10) hpre hcom
    (by omega) (by omega) hab hx11 hG (by simp only [bkAddr]; rw [r14, r13, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r15, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have kk : ∀ r ∈ [9, 10, 11, 12, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have k13 : m'.reg (Fin.ofNat 32 13) = w (x 11 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 13]
    show mh.reg (Fin.ofNat 32 13) + 1 = _
    rw [r13, show (1 : Word) = w 1 from rfl, w_add]
  have k14 : m'.reg (Fin.ofNat 32 14) = mh.reg (Fin.ofNat 32 14) :=
    (ZesuExec.Fn.Rotate.reg_at hm 14).trans (bkReg_eval mh _ 0 14 (some 13) rfl)
  have k15 : m'.reg (Fin.ofNat 32 15) = mh.reg (Fin.ofNat 32 15) + 1 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 15]
    show (Sym.ptr 1 1).eval (envBK cfg 14 (some 13) 15 none m mh) = _
    rfl
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (a2_setv x 11 (x 11 + 1))) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, _, hctx, hst.2.1, hNeed, a2_xchB_comm _ _ hab, hx10, show x 11 + 1 < 104 by omega⟩
    · simp only [I3.regs, RegsAre]
      refine ⟨(kk 9 (by simp)).trans r9, (kk 10 (by simp)).trans r10, (kk 11 (by simp)).trans r11,
        (kk 12 (by simp)).trans r12, k13, k14.trans r14, ?_, (kk 18 (by simp)).trans r18,
        (kk 19 (by simp)).trans r19, (kk 20 (by simp)).trans r20, (kk 22 (by simp)).trans r22,
        (kk 23 (by simp)).trans r23, (kk 24 (by simp)).trans r24, (kk 25 (by simp)).trans r25,
        (kk 26 (by simp)).trans r26, (kk 27 (by simp)).trans r27, (kk 29 (by simp)).trans r29, trivial⟩
      show _ = ip m (x 10) + w (x 11 + 1)
      rw [k15, r15, show (1 : Word) = w 1 from rfl, BitVec.add_assoc, w_add]
  · simp only [I3.bud, bF]
    rw [a2_bI0_keep hk, a2_sN_keep hk (o := 192) (by simp [cfg_fs]),
      a2_rN_eq (kk 19 (by simp)), a2_rN_eq (kk 22 (by simp)), a2_rN_eq (kk 12 (by simp)),
      a2_rN k13 (by omega), show rN 13 mh = x 11 from a2_rN r13 (by omega)]
    omega

theorem B10553.leaf_4114_1 : LeafGoal B10553.plan B10553.plan.cuts[373]! (B10553.plan.leaves addr% B10553 + 0x4114)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r13, r14, r15, r18, r19, r20, r22, r23, r24, r25, r26, r27, r29, -⟩ := hr'
  obtain ⟨G1, Gp, G, hctx, hG, hNeed, rfl, hx10, hx11⟩ := hP
  obtain ⟨hK, ham, hme, hel, hl26, hfK, hfn, hna, -⟩ := a2_nums hpre hlv hip hctx
  obtain ⟨hb1, hb2⟩ := afe4_bounds hK hfn ham hna hx10
  have h11' : x 11 < 104 := hx11
  have v : ∀ i < 32, (envBK cfg 14 (some 13) 15 none m mh).vars i = mh.reg (Fin.ofNat 32 i) :=
    ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 13 (by decide),
    v 27 (by decide), r13, r27, beq_iff_eq] at c1
  have hk1 : x 11 + 1 = 104 := by
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add] at c1
    have := congrArg BitVec.toNat c1
    simp only [w, BitVec.toNat_ofNat] at this
    omega
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 12 (by decide),
    v 23 (by decide), v 22 (by decide), r12, r23, r22, w_add] at c2
  rw [w_ult (by omega) (by omega)] at c2
  simp only [decide_eq_true_eq] at c2
  have hxn : x 10 + 1 < xn m x := by
    apply Nat.lt_of_mul_lt_mul_right (a := xK m x)
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.mul_comm (xK m x) (xn m x)
    omega
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [show rN 13 mh = x 11 from a2_rN r13 (by omega)]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 14 (some 13) 15 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hab : xa m x + xf m x + x 10 * xK m x ≠ x 10 := by omega
  rw [a2_xchB_comm _ _ (Ne.symm hab)] at hG
  have hst := stepBK (a := xa m x + xf m x + x 10 * xK m x) (b := x 10) hpre hcom
    (by omega) (by omega) hab hx11 hG (by simp only [bkAddr]; rw [r14, r13, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r15, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hs := hst.2.1
  rw [hk1, a2_xchB_comm _ _ hab] at hs
  have hs' : SliceIs cfg.E (len m) (ptr m) m' (tagG Gp (xa m x + xf m x) (xK m x) (x 10 + 1)) := by
    rw [← tagG_succ _ hK (by omega : x 10 < xa m x + xf m x)]
    exact hs.congr fun e _ o ho => xchB_full (E := 104) _ _ _ e o ho
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have kk : ∀ r ∈ [9, 10, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have k11 : m'.reg (Fin.ofNat 32 11) = ip m (x 10 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 11]
    show (Sym.bin .add (.var 11) (.lit 104)).eval (envBK cfg 14 (some 13) 15 none m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 11 (by decide), r11, ip]
    rw [show BitVec.ofNat 64 104 = w 104 from rfl, add_w_add]
    congr 2
  have k12 : m'.reg (Fin.ofNat 32 12) = w (xa m x + xf m x + (x 10 + 1) * xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 12]
    show (Sym.bin .add (.var 12) (.var 23)).eval (envBK cfg 14 (some 13) 15 none m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 12 (by decide), v 23 (by decide), r12, r23, w_add]
    congr 1
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (a2_setv x 10 (x 10 + 1))) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, _, hctx, hs', hNeed, rfl, hxn⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(kk 9 (by simp)).trans r9, (kk 10 (by simp)).trans r10, k11, k12,
        (kk 18 (by simp)).trans r18,
        (kk 19 (by simp)).trans r19, (kk 20 (by simp)).trans r20, (kk 22 (by simp)).trans r22,
        (kk 23 (by simp)).trans r23, (kk 24 (by simp)).trans r24, (kk 25 (by simp)).trans r25,
        (kk 26 (by simp)).trans r26, (kk 27 (by simp)).trans r27, (kk 29 (by simp)).trans r29, trivial⟩
  · simp only [I3.bud, bF]
    have hc2' : xa m x + xf m x + (x 10 + 1) * xK m x < xmA m x := by rw [Nat.add_mul, Nat.one_mul]; omega
    rw [a2_bI0_keep hk, a2_sN_keep hk (o := 192) (by simp [cfg_fs]),
      a2_rN_eq (kk 19 (by simp)), a2_rN_eq (kk 22 (by simp)), a2_rN k12 (by omega),
      show rN 12 mh = xa m x + xf m x + x 10 * xK m x from a2_rN r12 (by omega),
      show rN 13 mh = x 11 from a2_rN r13 (by omega), show rN 22 mh = xmA m x from a2_rN r22 (by omega)]
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem B10553.leaf_4114_2 : LeafGoal B10553.plan B10553.plan.cuts[373]! (B10553.plan.leaves addr% B10553 + 0x4114)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r13, r14, r15, r18, r19, r20, r22, r23, r24, r25, r26, r27, r29, -⟩ := hr'
  obtain ⟨G1, Gp, G, hctx, hG, hNeed, rfl, hx10, hx11⟩ := hP
  obtain ⟨hK, ham, hme, hel, hl26, hfK, hfn, hna, -⟩ := a2_nums hpre hlv hip hctx
  obtain ⟨hb1, hb2⟩ := afe4_bounds hK hfn ham hna hx10
  have h11' : x 11 < 104 := hx11
  have v : ∀ i < 32, (envBK cfg 14 (some 13) 15 none m mh).vars i = mh.reg (Fin.ofNat 32 i) :=
    ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 13 (by decide),
    v 27 (by decide), r13, r27, beq_iff_eq] at c1
  have hk1 : x 11 + 1 = 104 := by
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add] at c1
    have := congrArg BitVec.toNat c1
    simp only [w, BitVec.toNat_ofNat] at this
    omega
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 12 (by decide),
    v 23 (by decide), v 22 (by decide), r12, r23, r22, w_add] at c2
  rw [w_ult (by omega) (by omega)] at c2
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at c2
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 24 (by decide),
    v 23 (by decide), v 22 (by decide), r24, r23, r22, w_sub (Nat.le_of_lt hme) (by omega)] at c3
  rw [w_ult (by omega) (by omega)] at c3
  simp only [decide_eq_true_eq] at c3
  have hxn : x 10 + 1 = xn m x := by
    have : xn m x ≤ x 10 + 1 := by
      apply Nat.le_of_mul_le_mul_right (c := xK m x) _ hK
      rw [Nat.add_mul, Nat.one_mul]
      have := Nat.mul_comm (xK m x) (xn m x)
      omega
    omega
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [show rN 13 mh = x 11 from a2_rN r13 (by omega)]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 14 (some 13) 15 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hab : xa m x + xf m x + x 10 * xK m x ≠ x 10 := by omega
  rw [a2_xchB_comm _ _ (Ne.symm hab)] at hG
  have hst := stepBK (a := xa m x + xf m x + x 10 * xK m x) (b := x 10) hpre hcom
    (by omega) (by omega) hab hx11 hG (by simp only [bkAddr]; rw [r14, r13, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r15, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hs := hst.2.1
  rw [hk1, a2_xchB_comm _ _ hab] at hs
  have hs' : SliceIs cfg.E (len m) (ptr m) m' (tagG Gp (xa m x + xf m x) (xK m x) (xn m x)) := by
    rw [← hxn, ← tagG_succ _ hK (by omega : x 10 < xa m x + xf m x)]
    exact hs.congr fun e _ o ho => xchB_full (E := 104) _ _ _ e o ho
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have kk : ∀ r ∈ [9, 10, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have k21 : m'.reg (Fin.ofNat 32 21) = w (min (xK m x) (xe m x - xmA m x)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 21]
    show (Sym.var 23).eval (envBK cfg 14 (some 13) 15 none m mh) = _
    rw [Sym.eval_var, v 23 (by decide), r23, Nat.min_eq_left (by omega)]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 x) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, _, hctx, hs', hNeed, rfl⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(kk 9 (by simp)).trans r9, (kk 10 (by simp)).trans r10, (kk 18 (by simp)).trans r18,
        (kk 19 (by simp)).trans r19, (kk 20 (by simp)).trans r20, k21, (kk 22 (by simp)).trans r22,
        (kk 23 (by simp)).trans r23, (kk 24 (by simp)).trans r24, (kk 25 (by simp)).trans r25,
        (kk 26 (by simp)).trans r26, (kk 27 (by simp)).trans r27, (kk 29 (by simp)).trans r29, trivial⟩
  · simp only [I3.bud, bF]
    rw [a2_bI0_keep hk, a2_sN_keep hk (o := 192) (by simp [cfg_fs]),
      a2_rN_eq (kk 19 (by simp)), a2_rN_eq (kk 10 (by simp)),
      show rN 10 mh = xf m x from a2_rN r10 (by omega),
      show rN 12 mh = xa m x + xf m x + x 10 * xK m x from a2_rN r12 (by omega),
      show rN 13 mh = x 11 from a2_rN r13 (by omega), show rN 22 mh = xmA m x from a2_rN r22 (by omega)]
    omega

theorem B10553.leaf_4114_3 : LeafGoal B10553.plan B10553.plan.cuts[373]! (B10553.plan.leaves addr% B10553 + 0x4114)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r13, r14, r15, r18, r19, r20, r22, r23, r24, r25, r26, r27, r29, -⟩ := hr'
  obtain ⟨G1, Gp, G, hctx, hG, hNeed, rfl, hx10, hx11⟩ := hP
  obtain ⟨hK, ham, hme, hel, hl26, hfK, hfn, hna, -⟩ := a2_nums hpre hlv hip hctx
  obtain ⟨hb1, hb2⟩ := afe4_bounds hK hfn ham hna hx10
  have h11' : x 11 < 104 := hx11
  have v : ∀ i < 32, (envBK cfg 14 (some 13) 15 none m mh).vars i = mh.reg (Fin.ofNat 32 i) :=
    ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 13 (by decide),
    v 27 (by decide), r13, r27, beq_iff_eq] at c1
  have hk1 : x 11 + 1 = 104 := by
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add] at c1
    have := congrArg BitVec.toNat c1
    simp only [w, BitVec.toNat_ofNat] at this
    omega
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 12 (by decide),
    v 23 (by decide), v 22 (by decide), r12, r23, r22, w_add] at c2
  rw [w_ult (by omega) (by omega)] at c2
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at c2
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 24 (by decide),
    v 23 (by decide), v 22 (by decide), r24, r23, r22, w_sub (Nat.le_of_lt hme) (by omega)] at c3
  rw [w_ult (by omega) (by omega)] at c3
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at c3
  have hxn : x 10 + 1 = xn m x := by
    have : xn m x ≤ x 10 + 1 := by
      apply Nat.le_of_mul_le_mul_right (c := xK m x) _ hK
      rw [Nat.add_mul, Nat.one_mul]
      have := Nat.mul_comm (xK m x) (xn m x)
      omega
    omega
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [show rN 13 mh = x 11 from a2_rN r13 (by omega)]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 14 (some 13) 15 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hab : xa m x + xf m x + x 10 * xK m x ≠ x 10 := by omega
  rw [a2_xchB_comm _ _ (Ne.symm hab)] at hG
  have hst := stepBK (a := xa m x + xf m x + x 10 * xK m x) (b := x 10) hpre hcom
    (by omega) (by omega) hab hx11 hG (by simp only [bkAddr]; rw [r14, r13, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r15, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hs := hst.2.1
  rw [hk1, a2_xchB_comm _ _ hab] at hs
  have hs' : SliceIs cfg.E (len m) (ptr m) m' (tagG Gp (xa m x + xf m x) (xK m x) (xn m x)) := by
    rw [← hxn, ← tagG_succ _ hK (by omega : x 10 < xa m x + xf m x)]
    exact hs.congr fun e _ o ho => xchB_full (E := 104) _ _ _ e o ho
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have kk : ∀ r ∈ [9, 10, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have k21 : m'.reg (Fin.ofNat 32 21) = w (min (xK m x) (xe m x - xmA m x)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 21]
    show (Sym.bin .sub (.var 24) (.var 22)).eval (envBK cfg 14 (some 13) 15 none m mh) = _
    rw [Sym.eval_bin, Sym.eval_var, Sym.eval_var, v 24 (by decide), v 22 (by decide), r24, r22, BinOp.eval,
      w_sub (Nat.le_of_lt hme) (by omega), Nat.min_eq_right (by omega)]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 x) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, _, hctx, hs', hNeed, rfl⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(kk 9 (by simp)).trans r9, (kk 10 (by simp)).trans r10, (kk 18 (by simp)).trans r18,
        (kk 19 (by simp)).trans r19, (kk 20 (by simp)).trans r20, k21, (kk 22 (by simp)).trans r22,
        (kk 23 (by simp)).trans r23, (kk 24 (by simp)).trans r24, (kk 25 (by simp)).trans r25,
        (kk 26 (by simp)).trans r26, (kk 27 (by simp)).trans r27, (kk 29 (by simp)).trans r29, trivial⟩
  · simp only [I3.bud, bF]
    rw [a2_bI0_keep hk, a2_sN_keep hk (o := 192) (by simp [cfg_fs]),
      a2_rN_eq (kk 19 (by simp)), a2_rN_eq (kk 10 (by simp)),
      show rN 10 mh = xf m x from a2_rN r10 (by omega),
      show rN 12 mh = xa m x + xf m x + x 10 * xK m x from a2_rN r12 (by omega),
      show rN 13 mh = x 11 from a2_rN r13 (by omega), show rN 22 mh = xmA m x from a2_rN r22 (by omega)]
    omega

/-! ## The `blockSwap` of `firstA` into `buffer2` (`B10553+0x41cc`) and the rolling loop's start -/

section
variable {m mh : Machine}

/-- Register `r0` of a byte loop, one byte on. -/
theorem a2_ptr0 {r0 r1 : Nat} {k1 : Option Nat} :
    (Sym.ptr 0 1).eval (envBK cfg r0 none r1 k1 m mh) = mh.reg (Fin.ofNat 32 r0) + w 1 := by
  rw [Sym.eval_ptr, show (envBK cfg r0 none r1 k1 m mh).base 0 = mh.reg (Fin.ofNat 32 r0) by
    simp [envBK, entryEnv, Env.base, bkAddr], show BitVec.ofInt 64 1 = w 1 from rfl]

/-- Register `r1` of a byte loop, one byte on. -/
theorem a2_ptr1 {r0 r1 : Nat} {k0 : Option Nat} :
    (Sym.ptr 1 1).eval (envBK cfg r0 k0 r1 none m mh) = mh.reg (Fin.ofNat 32 r1) + w 1 := by
  rw [Sym.eval_ptr, show (envBK cfg r0 k0 r1 none m mh).base 1 = mh.reg (Fin.ofNat 32 r1) by
    simp [envBK, entryEnv, Env.base, bkAddr], show BitVec.ofInt 64 1 = w 1 from rfl]

theorem a2_wd {r r' v : Nat} {p : Word} (h : mh.reg (Fin.ofNat 32 r) = p + w v)
    (h' : mh.reg (Fin.ofNat 32 r') = p) (hv : v < 2 ^ 64) : wd r r' mh = v := by
  simp only [wd, h, h']
  rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp only [w, BitVec.toNat_ofNat]; omega

theorem a2_ptr_inj {a b : Nat} (h : ptr m + w a = ptr m + w b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    a = b := by
  have := congrArg (fun t => t - ptr m) h
  simp only [BitVec.add_comm (ptr m), BitVec.add_sub_cancel] at this
  have := congrArg BitVec.toNat this
  simp only [w, BitVec.toNat_ofNat] at this
  omega

end

/-- The variables of the rolling loop's start: `lr = lbl = ix = 0`, `blockA.end = blockB.start = minA`. -/
def a2_rv (m : Machine) (x : Vars) : Vars := fun j =>
  if j = 4 then 0 else if j = 5 then 0 else if j = 6 then xmA m x else if j = 7 then xmA m x
  else if j = 8 then min (xmA m x + xK m x) (xe m x) else if j = 9 then 0 else x j

/-- The rolling loop's start (`B10553+0x4178`, `B10553+0x41f8`): the tags swapped in, `firstA` in the cache
or block-swapped into `buffer2` (`roll_init`). -/
theorem a2_roll0 {m mh : Machine} {x : Vars} {G1 Gp Ch G : Nat → Nat → Byte}
    (hctx : PCtx m (x 0) (x 1) (x 3) (x 2) G1 Gp) (hG : ItG m mh G) (hC : ItC m mh Ch)
    (hI : xf m x ≤ 512 ∧ G = tagG Gp (xa m x + xf m x) (xK m x) (xn m x) ∧
        rowsAt cfg.E Ch 0 (xf m x) = rowsAt cfg.E Gp (xa m x) (xf m x) ∨
      512 < xf m x ∧ G = bswapG (tagG Gp (xa m x + xf m x) (xK m x) (xn m x)) (xa m x) (xb2s m x) (xf m x)) :
    I3.P m mh (vars16 (a2_rv m x)) .b0c8 :=
  ⟨⟨G1, Gp, Ch, G, hctx, hG, hC, roll_init hctx.2.2 hI, .inl ⟨rfl, rfl⟩, trivial⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem B10553.leaf_41cc_0 : LeafGoal B10553.plan B10553.plan.cuts[377]! (B10553.plan.leaves addr% B10553 + 0x41cc)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r13, r14, r15, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r29, -⟩ := hr'
  obtain ⟨G1, Gp, G, hctx, hG, hNeed, rfl, hx10, hf5, hx11⟩ := hP
  obtain ⟨hK, ham, hme, hel, hl26, hfK, hfn, hna, hb2a, hb2, hbig, -⟩ := a2_nums hpre hlv hip hctx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hb2n, -⟩ := hctx.2.2
  have hb2K : xn m x ≤ xb2s m x ∧ xK m x ≤ (xP m x).b2e - xb2s m x := hb2n (hbig (by omega))
  have hf' : xf m x ≤ xmA m x - xa m x := Nat.mod_le _ _
  have h11' : x 11 < 104 := hx11
  have v : ∀ i < 32, (envBK cfg 15 none 14 none m mh).vars i = mh.reg (Fin.ofNat 32 i) :=
    ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_var, a2_ptr0, v 13 (by decide), r15, r13, bne_iff_ne, ne_eq] at c1
  have hk1 : x 11 + 1 ≠ 104 := fun h => c1 (by rw [ip_byte, add_w_add, ip, cfgE]; congr 2; omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [a2_wd r15 r12 (by omega)]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 15 none 14 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hab : xb2s m x + x 10 ≠ xa m x + x 10 := by omega
  have hst := stepBK (a := xb2s m x + x 10) (b := xa m x + x 10) hpre hcom
    (by omega) (by omega) hab hx11 hG (by simp only [bkAddr]; rw [r15, ip_byte])
    (by simp only [bkAddr]; rw [r14, ip_byte]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have kk : ∀ r ∈ [9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have k14 : m'.reg (Fin.ofNat 32 14) = ip m (xa m x + x 10) + w (x 11 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 14]
    show (Sym.ptr 1 1).eval (envBK cfg 15 none 14 none m mh) = _
    rw [a2_ptr1, r14, add_w_add]
  have k15 : m'.reg (Fin.ofNat 32 15) = ip m (xb2s m x + x 10) + w (x 11 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 15]
    show (Sym.ptr 0 1).eval (envBK cfg 15 none 14 none m mh) = _
    rw [a2_ptr0, r15, add_w_add]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (a2_setv x 11 (x 11 + 1))) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, _, hctx, hst.2.1, hNeed, rfl, hx10, hf5, show x 11 + 1 < 104 by omega⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(kk 9 (by simp)).trans r9, (kk 10 (by simp)).trans r10, (kk 11 (by simp)).trans r11,
        (kk 12 (by simp)).trans r12, (kk 13 (by simp)).trans r13, k14, k15, (kk 18 (by simp)).trans r18,
        (kk 19 (by simp)).trans r19, (kk 20 (by simp)).trans r20, (kk 21 (by simp)).trans r21,
        (kk 22 (by simp)).trans r22, (kk 23 (by simp)).trans r23, (kk 24 (by simp)).trans r24,
        (kk 25 (by simp)).trans r25, (kk 26 (by simp)).trans r26, (kk 27 (by simp)).trans r27,
        (kk 29 (by simp)).trans r29, trivial⟩
  · simp only [I3.bud, bF]
    rw [a2_bI0_keep hk, a2_sN_keep hk (o := 192) (by simp [cfg_fs]),
      a2_rN_eq (kk 19 (by simp)), a2_rN_eq (kk 10 (by simp)), a2_rN_eq (kk 11 (by simp)),
      a2_wd k15 ((kk 12 (by simp)).trans r12) (by omega), a2_wd r15 r12 (by omega)]
    omega

theorem B10553.leaf_41cc_1 : LeafGoal B10553.plan B10553.plan.cuts[377]! (B10553.plan.leaves addr% B10553 + 0x41cc)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r13, r14, r15, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r29, -⟩ := hr'
  obtain ⟨G1, Gp, G, hctx, hG, hNeed, rfl, hx10, hf5, hx11⟩ := hP
  obtain ⟨hK, ham, hme, hel, hl26, hfK, hfn, hna, hb2a, hb2, hbig, -⟩ := a2_nums hpre hlv hip hctx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hb2n, -⟩ := hctx.2.2
  have hb2K : xn m x ≤ xb2s m x ∧ xK m x ≤ (xP m x).b2e - xb2s m x := hb2n (hbig (by omega))
  have hf' : xf m x ≤ xmA m x - xa m x := Nat.mod_le _ _
  have h11' : x 11 < 104 := hx11
  have v : ∀ i < 32, (envBK cfg 15 none 14 none m mh).vars i = mh.reg (Fin.ofNat 32 i) :=
    ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_var, a2_ptr0, v 13 (by decide), r15, r13, beq_iff_eq] at c1
  rw [ip_byte, add_w_add, ip, cfgE] at c1
  have hk1 : x 11 + 1 = 104 := by have := a2_ptr_inj c1 (by omega) (by omega); omega
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 11 (by decide),
    v 10 (by decide), r11, r10, bne_iff_ne, ne_eq] at c2
  have hx1 : x 10 + 1 ≠ xf m x := fun h => c2 (by rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add, h])
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [a2_wd r15 r12 (by omega)]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 15 none 14 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hab : xb2s m x + x 10 ≠ xa m x + x 10 := by omega
  have hst := stepBK (a := xb2s m x + x 10) (b := xa m x + x 10) hpre hcom
    (by omega) (by omega) hab hx11 hG (by simp only [bkAddr]; rw [r15, ip_byte])
    (by simp only [bkAddr]; rw [r14, ip_byte]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hs := hst.2.1
  rw [hk1, a2_xchB_comm _ _ hab] at hs
  have hs' : SliceIs cfg.E (len m) (ptr m) m'
      (bswapG (tagG Gp (xa m x + xf m x) (xK m x) (xn m x)) (xa m x) (xb2s m x) (x 10 + 1)) := by
    rw [← bswapG_succ _ hx10 (.inr (.inl (by omega)))]
    exact hs.congr fun e _ o ho => xchB_full (E := 104) _ _ _ e o ho
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have kk : ∀ r ∈ [9, 10, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have k11 : m'.reg (Fin.ofNat 32 11) = w (x 10 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 11]
    show (Sym.bin .add (.var 11) (.lit 1)).eval (envBK cfg 15 none 14 none m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 11 (by decide), r11]
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]
  have k12 : m'.reg (Fin.ofNat 32 12) = ip m (xb2s m x + (x 10 + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 12]
    show (Sym.bin .add (.var 12) (.lit 104)).eval (envBK cfg 15 none 14 none m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 12 (by decide), r12, ip]
    rw [show BitVec.ofNat 64 104 = w 104 from rfl, add_w_add]
    congr 2
  have k20 : m'.reg (Fin.ofNat 32 20) = ip m (xa m x + (x 10 + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 20]
    show (Sym.bin .add (.var 20) (.lit 104)).eval (envBK cfg 15 none 14 none m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 20 (by decide), r20, ip]
    rw [show BitVec.ofNat 64 104 = w 104 from rfl, add_w_add]
    congr 2
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (a2_setv x 10 (x 10 + 1))) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, _, hctx, hs', hNeed, rfl, show x 10 + 1 < xf m x by omega, hf5⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(kk 9 (by simp)).trans r9, (kk 10 (by simp)).trans r10, k11, k12,
        (kk 18 (by simp)).trans r18, (kk 19 (by simp)).trans r19, k20, (kk 21 (by simp)).trans r21,
        (kk 22 (by simp)).trans r22, (kk 23 (by simp)).trans r23, (kk 24 (by simp)).trans r24,
        (kk 25 (by simp)).trans r25, (kk 26 (by simp)).trans r26, (kk 27 (by simp)).trans r27,
        (kk 29 (by simp)).trans r29, trivial⟩
  · simp only [I3.bud, bF]
    rw [a2_bI0_keep hk, a2_sN_keep hk (o := 192) (by simp [cfg_fs]),
      a2_rN_eq (kk 19 (by simp)), a2_rN_eq (kk 10 (by simp)), a2_rN k11 (by omega),
      show rN 11 mh = x 10 from a2_rN r11 (by omega), show rN 10 mh = xf m x from a2_rN r10 (by omega),
      a2_wd r15 r12 (by omega)]
    omega

theorem B10553.leaf_41cc_2 : LeafGoal B10553.plan B10553.plan.cuts[377]! (B10553.plan.leaves addr% B10553 + 0x41cc)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r13, r14, r15, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r29, -⟩ := hr'
  obtain ⟨G1, Gp, G, hctx, hG, hNeed, rfl, hx10, hf5, hx11⟩ := hP
  obtain ⟨hK, ham, hme, hel, hl26, hfK, hfn, hna, hb2a, hb2, hbig, -⟩ := a2_nums hpre hlv hip hctx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hb2n, -⟩ := hctx.2.2
  have hb2K : xn m x ≤ xb2s m x ∧ xK m x ≤ (xP m x).b2e - xb2s m x := hb2n (hbig (by omega))
  have hf' : xf m x ≤ xmA m x - xa m x := Nat.mod_le _ _
  have h11' : x 11 < 104 := hx11
  have v : ∀ i < 32, (envBK cfg 15 none 14 none m mh).vars i = mh.reg (Fin.ofNat 32 i) :=
    ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_var, a2_ptr0, v 13 (by decide), r15, r13, beq_iff_eq] at c1
  rw [ip_byte, add_w_add, ip, cfgE] at c1
  have hk1 : x 11 + 1 = 104 := by have := a2_ptr_inj c1 (by omega) (by omega); omega
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 11 (by decide),
    v 10 (by decide), r11, r10, beq_iff_eq] at c2
  have hx1 : x 10 + 1 = xf m x := by
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add] at c2
    have := congrArg BitVec.toNat c2
    simp only [w, BitVec.toNat_ofNat] at this
    omega
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [a2_wd r15 r12 (by omega)]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 15 none 14 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hab : xb2s m x + x 10 ≠ xa m x + x 10 := by omega
  have hst := stepBK (a := xb2s m x + x 10) (b := xa m x + x 10) hpre hcom
    (by omega) (by omega) hab hx11 hG (by simp only [bkAddr]; rw [r15, ip_byte])
    (by simp only [bkAddr]; rw [r14, ip_byte]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hs := hst.2.1
  rw [hk1, a2_xchB_comm _ _ hab] at hs
  have hs'' : SliceIs cfg.E (len m) (ptr m) m'
      (bswapG (tagG Gp (xa m x + xf m x) (xK m x) (xn m x)) (xa m x) (xb2s m x) (x 10 + 1)) := by
    rw [← bswapG_succ _ (show x 10 < xf m x by omega) (.inr (.inl (by omega)))]
    exact hs.congr fun e _ o ho => xchB_full (E := 104) _ _ _ e o ho
  have hs' : SliceIs cfg.E (len m) (ptr m) m'
      (bswapG (tagG Gp (xa m x + xf m x) (xK m x) (xn m x)) (xa m x) (xb2s m x) (xf m x)) := by
    rwa [hx1] at hs''
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have kk : ∀ r ∈ [9, 10, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  obtain ⟨Ch, hCh⟩ := cache_any hpre hst.1
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (a2_rv m x)) (vars16_tail _) hpre he hst.1 hlv hip hsl'
      (a2_roll0 hctx hs' hCh (.inr ⟨by omega, rfl⟩)) ?_
    simp only [I3.regs, RegsAre]
    exact ⟨(kk 9 (by simp)).trans r9, (kk 18 (by simp)).trans r18, (kk 19 (by simp)).trans r19,
      (kk 21 (by simp)).trans r21, (kk 22 (by simp)).trans r22, (kk 23 (by simp)).trans r23,
      (kk 24 (by simp)).trans r24, (kk 25 (by simp)).trans r25, (kk 26 (by simp)).trans r26,
      (kk 27 (by simp)).trans r27, (kk 29 (by simp)).trans r29, trivial⟩
  · simp only [I3.bud, bF]
    rw [a2_bI0_keep hk, a2_sN_keep hk (o := 192) (by simp [cfg_fs]),
      a2_rN_eq (kk 19 (by simp)), a2_wd r15 r12 (by omega)]
    omega

theorem B10553.leaf_4150_1 : LeafGoal B10553.plan B10553.plan.cuts[374]! (B10553.plan.leaves addr% B10553 + 0x4150)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  have hR0 := hR
  simp only [I3.regs, RegsAre] at hR0
  obtain ⟨q9, q10, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q29, -⟩ := hR0
  obtain ⟨G1, Gp, G, hctx, hG, hNeed, rfl⟩ := hP
  obtain ⟨hK, ham, hme, hel, hl26, hfK, hfn, hna, -⟩ := a2_nums hpre hlv hip hctx
  have hf' : xf m x ≤ xmA m x - xa m x := Nat.mod_le _ _
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_var, Sym.eval_lit, envF_vars cfg m mh 10 (by decide), q10] at c1
  rw [show (513#64) = w 513 from rfl, w_ult (by omega) (by decide)] at c1
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at c1
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud, bF, bI0]; omega
  dsimp only [I3.env] at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have g11 : m'.reg (Fin.ofNat 32 11) = w 0 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11 (by decide)]; rfl
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (xb2s m x + 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 12 (by decide)]
    exact slot_init hsl (by simp [ipSlots])
  have hR' : RegsAre m' (I3.regs m (a2_setv x 10 0) .b07c) := by
    simp only [I3.regs, RegsAre]
    exact ⟨(a2_keep hm' (by decide) rfl).trans q9, (a2_keep hm' (by decide) rfl).trans q10, g11, g12,
      (a2_keep hm' (by decide) rfl).trans q18, (a2_keep hm' (by decide) rfl).trans q19,
      (a2_keep hm' (by decide) rfl).trans (by rw [q20]; rfl),
      (a2_keep hm' (by decide) rfl).trans q21, (a2_keep hm' (by decide) rfl).trans q22,
      (a2_keep hm' (by decide) rfl).trans q23, (a2_keep hm' (by decide) rfl).trans q24,
      (a2_keep hm' (by decide) rfl).trans q25, (a2_keep hm' (by decide) rfl).trans q26,
      (a2_keep hm' (by decide) rfl).trans q27, (a2_keep hm' (by decide) rfl).trans q29, trivial⟩
  have hP' : XTag m m' (a2_setv x 10 0) (fun Gp G => G = bswapG (tagG Gp (xa m x + xf m x) (xK m x) (xn m x))
      (xa m x) (xb2s m x) 0 ∧ 0 < xf m x ∧ 512 < xf m x) :=
    ⟨G1, Gp, _, hctx, hG.keep hst.2, hNeed, by rw [bswapG_zero], by omega, by omega⟩
  exit_intro
  all_goals dsimp only
  · rw [he]; rfl
  · exact i3F_of (ph := .b07c) (vars16 (a2_setv x 10 0)) (vars16_tail _) hpre (by rw [he]; rfl) hst.1
      hlv hip hsl' hP' hR'
  · simp only [I3.bud, bF, bI0]
    have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
    have e1 := slS_eq hsl' (by simp [ipSlots]) hlv hl26
    have e2 := slS_eq hsl (by simp [ipSlots]) hlv hl26
    have e3 := a2_sN hsl' (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
    have e4 := a2_sN hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
    have e5 : rN 19 m' = rN 19 mh := by unfold rN; rw [a2_keep hm' (by decide) rfl]
    have e6 : rN 10 m' = rN 10 mh := by unfold rN; rw [a2_keep hm' (by decide) rfl]
    have e7 : rN 11 m' = 0 := by unfold rN; rw [g11]; rfl
    rw [e1, e2, e3, e4, e5, e6, e7]
    omega

/-- Registers kept by a callee that keeps all of them. -/
theorem a2_regs_eq {m' m'' : Machine} (hk : ∀ r, m''.reg r = m'.reg r) :
    ∀ {L : List (Nat × Word)}, RegsAre m' L → RegsAre m'' L
  | [], _ => trivial
  | (_, _) :: _, ⟨h1, h2⟩ => ⟨(hk _).trans h1, a2_regs_eq hk h2⟩

theorem B10553.leaf_4150_2 : LeafGoal B10553.plan B10553.plan.cuts[374]! (B10553.plan.leaves addr% B10553 + 0x4150)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  have hR0 := hR
  simp only [I3.regs, RegsAre] at hR0
  obtain ⟨q9, q10, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q29, -⟩ := hR0
  obtain ⟨G1, Gp, G, hctx, hG, hNeed, rfl⟩ := hP
  obtain ⟨hK, ham, hme, hel, hl26, hfK, hfn, hna, -⟩ := a2_nums hpre hlv hip hctx
  have hf' : xf m x ≤ xmA m x - xa m x := Nat.mod_le _ _
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_var, Sym.eval_lit, envF_vars cfg m mh 10 (by decide), q10] at c1
  rw [show (513#64) = w 513 from rfl, w_ult (by omega) (by decide)] at c1
  simp only [decide_eq_true_eq] at c1
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud, bF, bI0]; omega
  dsimp only [I3.env] at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' _ := hG.keep hst.2
  obtain ⟨Ch, hC'⟩ := cache_any hpre hst.1
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x4178 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = cp m 0 := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.ptr 0 424).eval _ = _
    rw [cbase_eq]; simp [cp]
  have g11 : m'.reg 11 = ip m (xa m x) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 20).eval _ = _
    rw [Sym.eval_var, v 20 (by decide), q20]
  have g12 : m'.reg 12 = w (104 * xf m x) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .mul (.var 10) (.var 27)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 10 (by decide), v 27 (by decide), q10, q27, w_mul]
    rw [Nat.mul_comm]
  have hR' : RegsAre m' (I3.regs m (vars16 (a2_rv m x)) .b048) := by
    simp only [I3.regs, RegsAre]
    exact ⟨(a2_keep hm' (by decide) rfl).trans q9, (a2_keep hm' (by decide) rfl).trans q18,
      (a2_keep hm' (by decide) rfl).trans q19, (a2_mv hm' (by decide) (by decide) rfl).trans q29,
      (a2_keep hm' (by decide) rfl).trans q21, (a2_keep hm' (by decide) rfl).trans q22,
      (a2_keep hm' (by decide) rfl).trans q23, (a2_keep hm' (by decide) rfl).trans q24,
      (a2_keep hm' (by decide) rfl).trans q25, (a2_keep hm' (by decide) rfl).trans q26,
      (a2_keep hm' (by decide) rfl).trans q27, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega)
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', -, hrk⟩ := cpyIC hpre hst.1 hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x4178 := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hsl3 := cpyIC_slots hpre hpost g10 g12 (by omega) (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl'
  · exact hpc''
  · refine i3F_of (ph := .b048) (vars16 (a2_rv m x)) (vars16_tail _) hpre hpc'' hcom'' hlv hip hsl3
      (a2_roll0 hctx hI'' hC'' (.inl ⟨by omega, rfl, ?_⟩)) (a2_regs_eq hrk hR')
    rw [rowsAt_cpyG_in _ _ (Nat.le_refl 0) (by omega), Nat.sub_self, Nat.add_zero]
    exact rowsAt_of_row fun e h1 h2 => by rw [row_tagG, if_neg (by omega), if_neg (by omega)]
  · simp only [I3.bud, bF, bI0, Callee.memcpy]
    have e1 := slS_eq hsl3 (by simp [ipSlots]) hlv hl26
    have e2 := slS_eq hsl (by simp [ipSlots]) hlv hl26
    have e3 := a2_sN hsl3 (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
    have e4 := a2_sN hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
    have e5 : rN 19 m'' = rN 19 mh := by unfold rN; rw [hrk, a2_keep hm' (by decide) rfl]
    rw [e1, e2, e3, e4, e5]
    omega

theorem B10553.leaf_4220_2 : LeafGoal B10553.plan B10553.plan.cuts[379]! (B10553.plan.leaves addr% B10553 + 0x4220)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  have hl26 := len_lt hpre
  obtain ⟨hel, hla, hle, -, -⟩ := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hxe' : (xP m x).e = pe m (x 1) (x 0) (x 2) := rfl
  have hR0 := hR
  simp only [I3.regs, RegsAre] at hR0
  obtain ⟨q9, q11, q18, q19, q23, q24, q25, q26, q27, q30, -⟩ := hR0
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hI, hn, hGr, hCh, h5⟩ := hP
  rw [hGr] at hG
  rw [hCh] at hC
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval, Sym.eval_var, v 24 (by decide), v 30 (by decide), q24, q30,
    bne_iff_ne, ne_eq] at c2
  have hne : xe m x ≠ xla m x + xll m x := fun h => c2 (by rw [h])
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud, bF, bI0]; omega
  dsimp only [I3.env] at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have e14 : (Sym.bin .add (.bin .mul (.var 30) (.var 27)) (.lit 104)).eval (envF cfg m mh) =
      w (104 * (xla m x + xll m x) + 104) := by
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 30 (by decide), v 27 (by decide),
      q30, q27, w_mul]
    rw [show BitVec.ofNat 64 104 = w 104 from rfl, w_add, Nat.mul_comm]
  have e13 : (Sym.bin .add (.var 9) (.bin .mul (.var 19) (.var 27))).eval (envF cfg m mh) = ip m (xla m x) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 19 (by decide), v 27 (by decide),
      q9, q19, q27, ptr_mul, BitVec.add_zero]
  have e12 : (Sym.bin .add (.var 9) (.bin .mul (.var 30) (.var 27))).eval (envF cfg m mh) =
      ip m (xla m x + xll m x) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 30 (by decide), v 27 (by decide),
      q9, q30, q27, ptr_mul, BitVec.add_zero]
  have hsl0 := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hsl' : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++
      I3.slots m x .c2f0) := by
    have hAB : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3)) :=
      slots_sub hsl0 fun p hp => List.mem_append_left _ hp
    have hC0 : SlotsAre m' (frame cfg m) (I3.slots m x .b0f0) :=
      slots_sub hsl0 fun p hp => List.mem_append_right _ hp
    simp only [I3.slots, SlotsAre] at hC0
    refine SlotsAre.append hAB ?_
    simp only [I3.slots, SlotsAre]
    exact ⟨hC0.1, hC0.2.1, hC0.2.2.1, frameU64_val hm' (by decide) rfl (by omega) e14,
      frameU64_val hm' (by decide) rfl (by omega) e13,
      frameU64_val hm' (by decide) rfl (by omega) (by rw [Sym.eval_var, v 30 (by decide), q30]),
      frameU64_val hm' (by decide) rfl (by omega) (by rw [Sym.eval_var, v 26 (by decide), q26]),
      frameU64_val hm' (by decide) rfl (by omega)
        (by rw [Sym.eval_bin, Sym.eval_var, Sym.eval_var, v 24 (by decide), v 30 (by decide), q24, q30,
          BinOp.eval, w_sub hle (by omega)]), trivial⟩
  have hR' : RegsAre m' (I3.regs m (a2_setv (a2_setv x 10 0) 11 0) .c2f0) := by
    simp only [I3.regs, RegsAre]
    refine ⟨(a2_keep hm' (by decide) rfl).trans q9, ?_, ?_, ?_, ?_, ?_,
      (a2_keep hm' (by decide) rfl).trans q18, (a2_keep hm' (by decide) rfl).trans q19, ?_, ?_,
      (a2_keep hm' (by decide) rfl).trans q27, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 12 (by decide)]; exact e12
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 13 (by decide)]; exact e13
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 14 (by decide)]; exact e14
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 15 (by decide)]
      exact slot_init hsl (off := 368) (v := ip m (b2s m (x 1) (x 0) (x 3))) (by simp [ipSlots])
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 16 (by decide)]; rfl
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 22 (by decide)]; rfl
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 24 (by decide)]; rfl
  obtain ⟨fs1, -, fs3⟩ := fin_start hI hn
  have hP' : I3.P m m' (a2_setv (a2_setv x 10 0) 11 0) .c2f0 :=
    ⟨G1, Gp, Chr, Gr, Chr, Gr, hctx, hG.keep hst.2, a2_cache hm' (by decide) (by decide) hcom hpre hC, hI, hn,
      h5, fs1, fs3 h5, show 0 < xll m x by omega, show 0 < (xYf m x Gr).length by rw [length_rowsAt]; omega⟩
  exit_intro
  all_goals dsimp only
  · rw [he]; rfl
  · exact i3F_of (ph := .c2f0) (vars16 (a2_setv (a2_setv x 10 0) 11 0)) (vars16_tail _) hpre (by rw [he]; rfl)
      hst.1 hlv hip hsl' hP' hR'
  · simp only [I3.bud, bF, bI0]
    have e1 := slS_eq hsl' (by simp [ipSlots]) hlv hl26
    have e2 := slS_eq hsl (by simp [ipSlots]) hlv hl26
    have e3 := a2_sN hsl' (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
    have e4 := a2_sN hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
    have e5 : rN 19 m' = rN 19 mh := by unfold rN; rw [a2_keep hm' (by decide) rfl]
    have e6 : rN 22 m' = 0 := by unfold rN; rw [ZesuExec.Fn.Rotate.reg_at hm' 22 (by decide)]; rfl
    rw [e1, e2, e3, e4, e5, e6]
    omega

theorem B10553.leaf_4220_3 : LeafGoal B10553.plan B10553.plan.cuts[379]! (B10553.plan.leaves addr% B10553 + 0x4220)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  have hl26 := len_lt hpre
  obtain ⟨hel, hla, hle, -, -⟩ := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hxe' : (xP m x).e = pe m (x 1) (x 0) (x 2) := rfl
  have hR0 := hR
  simp only [I3.regs, RegsAre] at hR0
  obtain ⟨q9, q11, q18, q19, q23, q24, q25, q26, q27, q30, -⟩ := hR0
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hI, hn, hGr, hCh, h5⟩ := hP
  rw [hGr] at hG
  rw [hCh] at hC
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval, Sym.eval_var, v 24 (by decide), v 30 (by decide), q24, q30,
    beq_iff_eq] at c2
  have heq : xe m x = xla m x + xll m x := by
    have := congrArg BitVec.toNat c2
    simp only [w, BitVec.toNat_ofNat] at this
    omega
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud, bF, bI0]; omega
  dsimp only [I3.env] at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hR' : RegsAre m' (I3.regs m (a2_setv (a2_setv x 10 0) 11 0) .c500) := by
    simp only [I3.regs, RegsAre]
    refine ⟨?_, (a2_keep hm' (by decide) rfl).trans q9, ?_, (a2_keep hm' (by decide) rfl).trans q18,
      (a2_keep hm' (by decide) rfl).trans q19, ?_, (a2_keep hm' (by decide) rfl).trans q23,
      (a2_keep hm' (by decide) rfl).trans q25, (a2_keep hm' (by decide) rfl).trans q27, ?_, ?_,
      (a2_keep hm' (by decide) rfl).trans q30, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 7 (by decide)]; exact slot_init hsl (by simp [I3.slots, a2_setv])
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 16 (by decide)]; rfl
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 22 (by decide)]; rfl
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 28 (by decide)]; exact slot_init hsl (by simp [I3.slots, a2_setv])
    · rw [ZesuExec.Fn.Rotate.reg_at hm' 29 (by decide)]; exact slot_init hsl (by simp [I3.slots, a2_setv])
  obtain ⟨fs1, -, fs3⟩ := fin_start hI hn
  have hP' : I3.P m m' (a2_setv (a2_setv x 10 0) 11 0) .c500 :=
    ⟨G1, Gp, Chr, Gr, Chr, Gr, hctx, hG.keep hst.2, a2_cache hm' (by decide) (by decide) hcom hpre hC, hI, hn,
      h5, fs1, fs3 h5, .inr (show 0 = (xYf m x Gr).length by rw [length_rowsAt]; omega)⟩
  exit_intro
  all_goals dsimp only
  · rw [he]; rfl
  · exact i3F_of (ph := .c500) (vars16 (a2_setv (a2_setv x 10 0) 11 0)) (vars16_tail _) hpre (by rw [he]; rfl)
      hst.1 hlv hip hsl' hP' hR'
  · simp only [I3.bud, bF, bI0]
    have e1 := slS_eq hsl' (by simp [ipSlots]) hlv hl26
    have e2 := slS_eq hsl (by simp [ipSlots]) hlv hl26
    have e3 := a2_sN hsl' (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
    have e4 := a2_sN hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
    have e5 : rN 19 m' = rN 19 mh := by unfold rN; rw [a2_keep hm' (by decide) rfl]
    have e6 : rN 16 m' = 0 := by unfold rN; rw [ZesuExec.Fn.Rotate.reg_at hm' 16 (by decide)]; rfl
    have e7 : rN 30 m' = rN 30 mh := by unfold rN; rw [a2_keep hm' (by decide) rfl]
    rw [e1, e2, e3, e4, e5, e6, e7, a2_rN q30 (by omega), a2_rN q19 (by omega)]
    omega

end ZesuExec.Fn.SortBlock.C10553
