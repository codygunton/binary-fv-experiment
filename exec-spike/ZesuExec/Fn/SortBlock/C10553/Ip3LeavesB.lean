import ZesuExec.Fn.SortBlock.C10553.IpLeafLib

/-!
# `sort.block.block__anon_10553`: the rolling A blocks, drop search and block swap, leaves (S28, P3; plan 388–399)
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy SlotsAre FrameU64 Inv MergeOf Sorted)
open ZesuExec.Fn.Rotate (SliceIs RegsAre)

set_option maxRecDepth 8000

/-! ## Helpers -/

section
variable {m mh m' : Machine} {ss : SState}

private theorem sN_of {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) {o : Nat} {v : Word}
    (hm : (o, v) ∈ L) : sN o m mh = v.toNat :=
  MergeInPlace.u64_frame (SlotsAre.get hs hm)

private theorem slS_of {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) {v : Word}
    (hm : (280, v) ∈ L) : slS m mh = v.toNat :=
  MergeInPlace.u64_frame (SlotsAre.get hs hm)

private theorem rN_of {r : Nat} {v : Word} (h : mh.reg (Fin.ofNat 32 r) = v) : rN r mh = v.toNat := by
  unfold rN; rw [h]

private theorem ev_var {l : List (Nat × Word)} (hr : RegsAre mh l) {r : Nat} {v : Word}
    (hmem : (r, v) ∈ l) (h32 : r < 32) : (Sym.var r).eval (envF cfg m mh) = v := by
  rw [Sym.eval_var, envF_vars cfg m mh r h32]; exact regsAre_get hr hmem

private theorem reg_keep1 (hm : Match (envF cfg m mh) ss m') {l : List (Nat × Word)} (hr : RegsAre mh l)
    {r : Nat} {v : Word} (hmem : (r, v) ∈ l) (h32 : r < 32) (hv : ss.reg r = .var r) :
    m'.reg (Fin.ofNat 32 r) = v := by
  rw [ZesuExec.Fn.Rotate.reg_at hm r h32, hv]; exact ev_var hr hmem h32

private theorem slot_keep1 (hm : Match (envF cfg m mh) ss m') (hr : 0 < ss.regions.length)
    {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) {o : Nat} {v : Word} (hmem : (o, v) ∈ L)
    (hk : keepB ss.mem o = true) : FrameU64 m' (frame cfg m) o v :=
  frameU64_keep hm hr hk (SlotsAre.get hs hmem)

/-- The rolling state across a step that keeps the items and the cache. -/
private theorem xroll_keep {x : Vars} {F : (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop}
    (h : XRoll m mh x F)
    (hI : ∀ e < len m, ∀ o < cfg.E, m'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)))
    (hC : ∀ e < 512, ∀ o < cfg.E, m'.mem (cbase m + w (cfg.E * e + o)) = mh.mem (cbase m + w (cfg.E * e + o))) :
    XRoll m m' x F := by
  obtain ⟨G1, Gp, Ch, G, h1, h2, h3, h4⟩ := h
  exact ⟨G1, Gp, Ch, G, h1, h2.keep hI, h3.keep hC, h4⟩

end

/-! ## `0x8007b258` → `0x8007b29c` -/

theorem B10553.leaf_8007b258_0 : LeafGoal B10553.plan B10553.plan.cuts[388]! (B10553.plan.leaves 0x8007b258)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have v31 := ev_var (m := m) hr (r := 31) (v := w (x 7)) (by simp [I3.regs]) (by decide)
  have v27 := ev_var (m := m) hr (r := 27) (v := w 104) (by simp [I3.regs]) (by decide)
  have v9 := ev_var (m := m) hr (r := 9) (v := ptr m + w 0) (by simp [I3.regs]) (by decide)
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b29c) := by
    refine SlotsAre.append (slotsAre_keep hm (by decide) (by rfl) hsl.left) ?_
    simp only [I3.slots, SlotsAre]
    refine ⟨slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      frameU64_val hm (by decide) rfl (by omega) ?_,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      frameU64_val hm (by decide) rfl (by omega) v31,
      frameU64_val hm (by decide) rfl (by omega) (ev_var hr (by simp [I3.regs]) (by decide)),
      frameU64_val hm (by decide) rfl (by omega) (ev_var hr (by simp [I3.regs]) (by decide)), trivial⟩
    simp only [Sym.eval_bin, BinOp.eval, v31, v27, v9, ip, w_mul, BitVec.add_zero]
    rw [Nat.mul_comm]
  have hR' : RegsAre m' (I3.regs m x .b29c) := by
    simp only [I3.regs, RegsAre]
    refine ⟨reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, ?_,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, trivial⟩
    rw [ZesuExec.Fn.Rotate.reg_at hm 22 (by decide)]
    exact slot_init hsl (by simp [I3.slots])
  have hP' : I3.P m m' x .b29c := xroll_keep hP hst.2 hC
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i3F_of (vars16 x) (vars16_tail x) hpre he hst.1 hlv hip hsl' hP' hR'
  · simp only [I3.bud, bF, bI0, psi]
    rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl' (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl' (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl (o := 344) (v := w (xlb0 m x)) (by simp [I3.slots]),
      rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp [I3.regs])),
      rN_of (r := 29) (regsAre_get hR' (v := w (xbs m x)) (by simp [I3.regs])),
      rN_of (r := 26) (regsAre_get hR' (v := w (xlb1 m x)) (by simp [I3.regs])),
      rN_of (r := 22) (regsAre_get hR' (v := w (xlb0 m x)) (by simp [I3.regs])),
      rN_of (r := 19) (regsAre_get hr (v := w (xla m x)) (by simp [I3.regs])),
      rN_of (r := 29) (regsAre_get hr (v := w (xbs m x)) (by simp [I3.regs])),
      rN_of (r := 26) (regsAre_get hr (v := w (xlb1 m x)) (by simp [I3.regs])),
      rN_of (r := 31) (regsAre_get hr (v := w (x 7)) (by simp [I3.regs])),
      rN_of (r := 21) (regsAre_get hr (v := w (x 8)) (by simp [I3.regs]))]
    omega

/-! ## `0x8007b29c` → `0x8007b300` -/

theorem B10553.leaf_8007b29c_0 : LeafGoal B10553.plan B10553.plan.cuts[389]! (B10553.plan.leaves 0x8007b29c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have v24 := ev_var (m := m) hr (r := 24) (v := w (x 9)) (by simp [I3.regs]) (by decide)
  have v27 := ev_var (m := m) hr (r := 27) (v := w 104) (by simp [I3.regs]) (by decide)
  have v9 := ev_var (m := m) hr (r := 9) (v := ptr m + w 0) (by simp [I3.regs]) (by decide)
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b300) := by
    refine SlotsAre.append (slotsAre_keep hm (by decide) (by rfl) hsl.left) ?_
    simp only [I3.slots, SlotsAre]
    refine ⟨slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      frameU64_val hm (by decide) rfl (by omega) ?_,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl, trivial⟩
    simp only [Sym.eval_bin, BinOp.eval, v24, v27, v9, ip, w_mul, BitVec.add_zero]
    rw [Nat.mul_comm]
  have hR' : RegsAre m' (I3.regs m x .b300) := regs_run_keep hm (by rfl) hr
  have hP' : I3.P m m' x .b300 := xroll_keep hP hst.2 hC
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i3F_of (vars16 x) (vars16_tail x) hpre he hst.1 hlv hip hsl' hP' hR'
  · simp only [I3.bud, bF, bI0, psi]
    rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl' (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl' (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp [I3.regs])),
      rN_of (r := 29) (regsAre_get hR' (v := w (xbs m x)) (by simp [I3.regs])),
      rN_of (r := 26) (regsAre_get hR' (v := w (xlb1 m x)) (by simp [I3.regs])),
      rN_of (r := 22) (regsAre_get hR' (v := w (xlb0 m x)) (by simp [I3.regs])),
      rN_of (r := 19) (regsAre_get hr (v := w (xla m x)) (by simp [I3.regs])),
      rN_of (r := 29) (regsAre_get hr (v := w (xbs m x)) (by simp [I3.regs])),
      rN_of (r := 26) (regsAre_get hr (v := w (xlb1 m x)) (by simp [I3.regs])),
      rN_of (r := 22) (regsAre_get hr (v := w (xlb0 m x)) (by simp [I3.regs]))]
    omega

/-! ## `0x8007b410` → `0x8007b43c` -/

theorem B10553.leaf_8007b410_0 : LeafGoal B10553.plan B10553.plan.cuts[396]! (B10553.plan.leaves 0x8007b410)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hl26 := len_lt hpre
  have hel := (pair_bounds hlv hip.2.2).2.2.1
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hCh, hD, hS, hM, hF⟩ := hP
  have hbs : xbs m x ≤ xe m x := by
    obtain ⟨⟨-, -, -, -, -, hbe, hpos⟩, -⟩ := hD.1
    show (xP m x).bs (x 4) (x 6) (x 9) ≤ (xP m x).e
    omega
  have hK : 0 < xK m x := hctx.2.2.2.2.2.2.2.1
  have hsp : x 10 ≤ xbs m x := hS.2.1
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b410) :=
    slotsAre_keep hm (by decide) (by rfl) hsl
  have ve : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := hr
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r9, r18, r19, r20, r21, r23, r24, r25, r26, r27, -⟩ := q
  have hR' : RegsAre m' [(5, w ((xla m x) + (xll m x))), (6, w ((xbs m x) - x 10)), (9, ptr m + w 0),
      (10, ip m (x 11 + 0)), (13, w 0), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (20, ip m (xbs m x)),
      (21, w ((xK m x) - 1)), (23, w (xK m x)), (24, w (x 10)), (25, pm m), (26, w (xbs m x)), (27, w 104)] := by
    simp only [RegsAre]
    refine ⟨?_, ?_, reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, ?_, ?_,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, ?_, ?_,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, trivial⟩
    all_goals rw [ZesuExec.Fn.Rotate.reg_at hm _ (by decide)]
    · exact slot_init hsl (by simp [I3.slots])
    · show (Sym.bin .sub (.var 26) (.var 24)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 26 (by decide), ve 24 (by decide), r26, r24]
      exact w_sub hsp (by omega)
    · show (Sym.bin .add (.var 9) (.bin .mul (.var 21) (.var 27))).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 9 (by decide), ve 21 (by decide),
        ve 27 (by decide), r9, r21, r27, ip, w_mul, BitVec.add_zero, Nat.add_zero]
      rw [Nat.mul_comm]
    · rfl
    · show (Sym.bin .add (.var 9) (.var 20)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 9 (by decide), ve 20 (by decide), r9, r20,
        ip, BitVec.add_zero]
    · exact slot_init hsl (by simp [ipSlots])
  have hP' : I3.P m m' (vars16 fun j => if j = 12 then 0 else x j) .b43c :=
    ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG.keep hst.2, hCh.keep hC, hD, hS, hM,
      by show G = bswapG Gr (xbs m x) (x 11) 0; rw [hF.1, bswapG_zero], hK, hF.2⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i3F_of (vars16 fun j => if j = 12 then 0 else x j) (vars16_tail _) hpre he hst.1 hlv hip hsl' hP' hR'
  · simp only [I3.bud, bF, bI0, psi]
    rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots])]
    simp only [sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl' (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl' (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl' (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      sN_of hsl (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      sN_of hsl' (o := 296) (v := w (iK m (x 1) (x 0) (x 3))) (by simp [ipSlots]),
      sN_of hsl (o := 296) (v := w (iK m (x 1) (x 0) (x 3))) (by simp [ipSlots]),
      rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp)),
      rN_of (r := 24) (regsAre_get hR' (v := w (x 10)) (by simp)),
      rN_of (r := 13) (regsAre_get hR' (v := w 0) (by simp)),
      rN_of (r := 19) (regsAre_get hr (v := w (xla m x)) (by simp [I3.regs])),
      rN_of (r := 24) (regsAre_get hr (v := w (x 10)) (by simp [I3.regs]))]
    have : (w 0).toNat = 0 := rfl
    omega

/-! ## `0x8007b43c` → `0x8007b450` (alt `0` when `minA ≠ blockA.start`, alt `1` when equal) -/

set_option maxHeartbeats 400000 in
theorem B10553.leaf_8007b43c_0 : LeafGoal B10553.plan B10553.plan.cuts[397]! (B10553.plan.leaves 0x8007b43c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hCh, hD, hS, hM, hF⟩ := hP
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b43c) :=
    slotsAre_keep hm (by decide) (by rfl) hsl
  have ve : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := hr
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r5, r6, r9, r10, r13, r18, r19, r20, r21, r23, r24, r25, r26, r27, -⟩ := q
  have hR' : RegsAre m' [(5, w ((xla m x) + (xll m x))), (6, w ((xbs m x) - x 10)), (9, ptr m + w 0),
      (10, ip m (x 11 + x 12)), (11, w (x 12)), (12, w 0), (13, ip m ((xbs m x) + x 12)),
      (14, ip m (x 11 + x 12) + w 0), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (20, ip m (xbs m x)),
      (21, w ((xK m x) - 1)), (23, w (xK m x)), (24, w (x 10)), (25, pm m), (26, w (xbs m x)), (27, w 104)] := by
    simp only [RegsAre]
    refine ⟨reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, ?_, ?_, ?_, ?_,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, trivial⟩
    all_goals rw [ZesuExec.Fn.Rotate.reg_at hm _ (by decide)]
    · show (Sym.var 13).eval _ = _
      rw [Sym.eval_var, ve 13 (by decide), r13]
    · rfl
    · show (Sym.bin .add (.var 20) (.bin .mul (.var 13) (.var 27))).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 20 (by decide), ve 13 (by decide),
        ve 27 (by decide), r20, r13, r27, ip, w_mul, add_w_add]
      congr 2
      simp only [xbs, RPar.bs, RPar.la]
      omega
    · show (Sym.var 10).eval _ = _
      rw [Sym.eval_var, ve 10 (by decide), r10]; exact (BitVec.add_zero _).symm
  have hE : (0 : Nat) < cfg.E := by rw [cfgE]; decide
  by_cases hb : x 11 = xbs m x
  · have hP' : I3.P m m' (vars16 fun j => if j = 13 then 0 else x j) .b450b :=
      ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG.keep hst.2, hCh.keep hC, hD, hS, hM,
        by show G = Gr; rw [hF.1, hb, bswapG_self], hF.2.1, hE, hb, hF.2.2⟩
    refine ExitGoal.at_cut (by rfl)
      ⟨ci3_b450b, (Plan.getElem!_mem _ (i := 399) (by decide) : ci3_b450b ∈ _), ?_, ?_, ?_⟩
    · exact he
    · exact i3F_of (vars16 fun j => if j = 13 then 0 else x j) (vars16_tail _) hpre he hst.1 hlv hip hsl' hP' hR'
    · show I3.bud m m' .b450b ≤ I3.bud m mh .b43c - (5 - 0)
      simp only [I3.bud, bF, bI0, psi]
      rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
        slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots])]
      simp only [sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
        sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
        sN_of hsl' (o := 200) (v := w (x 7)) (by simp [I3.slots]),
        sN_of hsl' (o := 208) (v := w (x 8)) (by simp [I3.slots]),
        sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
        sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
        sN_of hsl' (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
        sN_of hsl (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
        sN_of hsl' (o := 296) (v := w (iK m (x 1) (x 0) (x 3))) (by simp [ipSlots]),
        sN_of hsl (o := 296) (v := w (iK m (x 1) (x 0) (x 3))) (by simp [ipSlots]),
        rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp)),
        rN_of (r := 24) (regsAre_get hR' (v := w (x 10)) (by simp)),
        rN_of (r := 11) (regsAre_get hR' (v := w (x 12)) (by simp)),
        rN_of (r := 12) (regsAre_get hR' (v := w 0) (by simp)),
        rN_of (r := 13) (regsAre_get hr (v := w (x 12)) (by simp [I3.regs])),
        rN_of (r := 19) (regsAre_get hr (v := w (xla m x)) (by simp [I3.regs])),
        rN_of (r := 24) (regsAre_get hr (v := w (x 10)) (by simp [I3.regs]))]
      have : (w 0).toNat = 0 := rfl
      omega
  · have hP' : I3.P m m' (vars16 fun j => if j = 13 then 0 else x j) .b450a :=
      ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG.keep hst.2, hCh.keep hC, hD, hS, hM,
        by show G = xchB ((xbs m x) + x 12) (x 11 + x 12) 0 (bswapG Gr (xbs m x) (x 11) (x 12))
           rw [xchB_zero]; exact hF.1, hF.2.1, hE, hb, hF.2.2⟩
    refine ExitGoal.at_cut (by rfl)
      ⟨ci3 .b450a, (Plan.getElem!_mem _ (i := 398) (by decide) : ci3 .b450a ∈ _), ?_, ?_, ?_⟩
    · exact he
    · exact i3F_of (vars16 fun j => if j = 13 then 0 else x j) (vars16_tail _) hpre he hst.1 hlv hip hsl' hP' hR'
    · show I3.bud m m' .b450a ≤ I3.bud m mh .b43c - (5 - 0)
      simp only [I3.bud, bF, bI0, psi]
      rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
        slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots])]
      simp only [sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
        sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
        sN_of hsl' (o := 200) (v := w (x 7)) (by simp [I3.slots]),
        sN_of hsl' (o := 208) (v := w (x 8)) (by simp [I3.slots]),
        sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
        sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
        sN_of hsl' (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
        sN_of hsl (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
        sN_of hsl' (o := 296) (v := w (iK m (x 1) (x 0) (x 3))) (by simp [ipSlots]),
        sN_of hsl (o := 296) (v := w (iK m (x 1) (x 0) (x 3))) (by simp [ipSlots]),
        rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp)),
        rN_of (r := 24) (regsAre_get hR' (v := w (x 10)) (by simp)),
        rN_of (r := 11) (regsAre_get hR' (v := w (x 12)) (by simp)),
        rN_of (r := 12) (regsAre_get hR' (v := w 0) (by simp)),
        rN_of (r := 13) (regsAre_get hr (v := w (x 12)) (by simp [I3.regs])),
        rN_of (r := 19) (regsAre_get hr (v := w (xla m x)) (by simp [I3.regs])),
        rN_of (r := 24) (regsAre_get hr (v := w (x 10)) (by simp [I3.regs]))]
      have : (w 0).toNat = 0 := rfl
      omega

/-! ## The block swap's byte loop `0x8007b450` -/

/-- `blockA.start`'s and the minimum block's bounds inside a drop. -/
private theorem drop_bounds {E : Nat} {key : List Byte → List Byte} {Gp G1 Chr Gr : Nat → Nat → Byte}
    {P : RPar} {lr lbl bAe ix bBs bBe mn : Nat}
    (hD : DropPre E key Gp G1 P Chr Gr lr lbl bAe ix bBs bBe)
    (hM : MinTag E key P Gr (P.bs lr bAe ix) (P.n - ix) mn) :
    P.bs lr bAe ix + P.K ≤ P.e ∧ mn + P.K ≤ P.e ∧ P.bs lr bAe ix ≤ mn ∧
      (mn = P.bs lr bAe ix ∨ P.bs lr bAe ix + P.K ≤ mn) := by
  obtain ⟨⟨⟨hK, hix, -, -, -, hbe, hpos⟩, -⟩, -, hixn, -⟩ := hD
  obtain ⟨i0, hi0, rfl, -⟩ := hM
  have h1 := Nat.mul_le_mul_right P.K (show i0 + 1 ≤ P.n - ix by omega)
  have h2 := Nat.mul_le_mul_right P.K (show 1 ≤ P.n - ix by omega)
  rw [Nat.add_mul] at h1
  rcases Nat.eq_zero_or_pos i0 with h0 | h0
  · subst h0; omega
  · have h3 := Nat.mul_le_mul_right P.K (show 1 ≤ i0 by omega)
    omega

private theorem reg_keepE {env : Env} (hm : Match env ss m')
    (hv : ∀ i < 32, env.vars i = mh.reg (Fin.ofNat 32 i)) {l : List (Nat × Word)} (hr : RegsAre mh l)
    {r : Nat} {v : Word} (hmem : (r, v) ∈ l) (h32 : r < 32) (hs : ss.reg r = .var r) :
    m'.reg (Fin.ofNat 32 r) = v := by
  rw [ZesuExec.Fn.Rotate.reg_at hm r h32, hs, Sym.eval_var, hv r h32]; exact regsAre_get hr hmem

set_option maxHeartbeats 400000 in
theorem B10553.leaf_8007b450_0 : LeafGoal B10553.plan B10553.plan.cuts[398]! (B10553.plan.leaves 0x8007b450)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hv : ∀ i < 32, (envBK cfg 13 (some 12) 14 none m mh).vars i = mh.reg (Fin.ofNat 32 i) :=
    fun _ _ => rfl
  have q := hr
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r5, r6, r9, r10, r11, r12, r13, r14, r18, r19, r20, r21, r23, r24, r25, r26, r27, -⟩ := q
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hCh, hD, hS, hM, hF⟩ := hP
  obtain ⟨hGe, hlt, hkE, hne, hChr⟩ := hF
  have hE : cfg.E = 104 := cfgE
  have hl26 := len_lt hpre
  have hel := (pair_bounds hlv hip.2.2).2.2.1
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hxbs : xbs m x = (xP m x).bs (x 4) (x 6) (x 9) := rfl
  have hxK : xK m x = (xP m x).K := rfl
  have hxe' : xe m x = (xP m x).e := rfl
  obtain ⟨hb1, hb2, hb3, -⟩ := drop_bounds hD hM
  have q12 : rN 12 mh = x 13 := by rw [rN_of r12, w_toNat (by omega)]
  refine ⟨by simp, by dsimp only; simp only [I3.bud, bF]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc0
  change (mh.reg (Fin.ofNat 32 12) + 1#64 != mh.reg (Fin.ofNat 32 27)) = true at hc0
  rw [r12, r27, show w (x 13) + 1#64 = w (x 13 + 1) from w_add _ _] at hc0
  have hk1 : x 13 + 1 ≠ 104 := by
    intro h; rw [h] at hc0; exact absurd hc0 (by decide)
  have hm : Match (envBK cfg 13 (some 12) 14 none m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envBK cfg 13 (some 12) 14 none m mh) (SBK cfg 13 (some 12) 14 none))
    mh m' := hso
  have h28 := sp_s0_kept (fr := 2) hcom hm (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hst := stepBK (a := xbs m x + x 12) (b := x 11 + x 12) (k := x 13) (G := bswapG Gr (xbs m x) (x 11) (x 12))
    hpre hcom (by omega) (by omega) (by omega) (by omega) (hGe ▸ hG)
    (by simp only [bkAddr]; rw [r13, r12, ip_byte])
    (by simp only [bkAddr]; rw [r14, ip_byte])
    hm rfl (by first | exact Or.inl rfl | exact Or.inr rfl) hso' h28.1 h28.2
  have hfk := frame_keep_items hpre hst.2.2
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b450a) :=
    slots_keep_frame hfk (by rfl) hsl
  have hR' : RegsAre m' [(5, w ((xla m x) + (xll m x))), (6, w ((xbs m x) - x 10)), (9, ptr m + w 0),
      (10, ip m (x 11 + x 12)), (11, w (x 12)), (12, w (x 13 + 1)), (13, ip m ((xbs m x) + x 12)),
      (14, ip m (x 11 + x 12) + w (x 13 + 1)), (18, w (2 ^ 64 - 104)), (19, w (xla m x)),
      (20, ip m (xbs m x)), (21, w ((xK m x) - 1)), (23, w (xK m x)), (24, w (x 10)), (25, pm m),
      (26, w (xbs m x)), (27, w 104)] := by
    simp only [RegsAre]
    refine ⟨reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl, ?_, ?_, ?_,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl, trivial⟩
    all_goals rw [ZesuExec.Fn.Rotate.reg_at hm _ (by decide)]
    · show (Sym.bin .add (.var 12) (.lit 1)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, hv 12 (by decide), r12]
      exact w_add _ _
    · show (bkReg 0 (some 12)).eval (entryEnv mh [(bkAddr mh 13 (some 12), 1), (bkAddr mh 14 none, 1),
        (frame cfg m, cfg.fs)]) = _
      rw [bkReg_eval mh _ 0 13 (some 12) rfl, r13]
    · show mh.reg (Fin.ofNat 32 14) + BitVec.ofInt 64 1 = _
      rw [r14, show BitVec.ofInt 64 1 = w 1 from rfl, ← w_add (x 13) 1]
      simp only [BitVec.add_assoc]
  have hP' : I3.P m m' (vars16 fun j => if j = 13 then x 13 + 1 else x j) .b450a :=
    ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hst.2.1, hCh.keep fun e he o ho => by
        rw [cbase_add]; exact hfk _ (by simp only [cfg_fs, cfgE] at *; omega),
      hD, hS, hM, rfl, hlt, by show x 13 + 1 < cfg.E; omega, hne, hChr⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i3F_of (vars16 fun j => if j = 13 then x 13 + 1 else x j) (vars16_tail _) hpre he hst.1 hlv hip hsl'
      hP' hR'
  · simp only [I3.bud, bF, bI0, psi]
    rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots])]
    simp only [sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl' (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl' (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl' (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      sN_of hsl (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      sN_of hsl' (o := 296) (v := w (iK m (x 1) (x 0) (x 3))) (by simp [ipSlots]),
      sN_of hsl (o := 296) (v := w (iK m (x 1) (x 0) (x 3))) (by simp [ipSlots]),
      rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp)),
      rN_of (r := 24) (regsAre_get hR' (v := w (x 10)) (by simp)),
      rN_of (r := 11) (regsAre_get hR' (v := w (x 12)) (by simp)),
      rN_of (r := 12) (regsAre_get hR' (v := w (x 13 + 1)) (by simp)),
      rN_of r11, q12, rN_of r19, rN_of r24, w_toNat (show x 13 + 1 < 2 ^ 64 by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B10553.leaf_8007b450_1 : LeafGoal B10553.plan B10553.plan.cuts[398]! (B10553.plan.leaves 0x8007b450)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hv : ∀ i < 32, (envBK cfg 13 (some 12) 14 none m mh).vars i = mh.reg (Fin.ofNat 32 i) :=
    fun _ _ => rfl
  have q := hr
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r5, r6, r9, r10, r11, r12, r13, r14, r18, r19, r20, r21, r23, r24, r25, r26, r27, -⟩ := q
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hCh, hD, hS, hM, hF⟩ := hP
  obtain ⟨hGe, hlt, hkE, hne, hChr⟩ := hF
  have hE : cfg.E = 104 := cfgE
  have hl26 := len_lt hpre
  have hel := (pair_bounds hlv hip.2.2).2.2.1
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hxbs : xbs m x = (xP m x).bs (x 4) (x 6) (x 9) := rfl
  have hxK : xK m x = (xP m x).K := rfl
  have hxe' : xe m x = (xP m x).e := rfl
  have hiK : iK m (x 1) (x 0) (x 3) = (xP m x).K := rfl
  obtain ⟨hb1, hb2, hb3, hb4⟩ := drop_bounds hD hM
  have q12 : rN 12 mh = x 13 := by rw [rN_of r12, w_toNat (by omega)]
  refine ⟨by simp, by dsimp only; simp only [I3.bud, bF]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hc0 := hc _ List.mem_cons_self
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc0 hc1
  change (mh.reg (Fin.ofNat 32 12) + 1#64 == mh.reg (Fin.ofNat 32 27)) = true at hc0
  change (mh.reg (Fin.ofNat 32 11) != mh.reg (Fin.ofNat 32 21)) = true at hc1
  rw [r12, r27, show w (x 13) + 1#64 = w (x 13 + 1) from w_add _ _, beq_iff_eq] at hc0
  rw [r11, r21] at hc1
  have hk1 : x 13 + 1 = cfg.E := by
    have := congrArg BitVec.toNat hc0; rw [w_toNat (by omega), w_toNat (by omega)] at this; omega
  have hk2 : x 12 + 1 < xK m x := by
    rcases Nat.lt_or_ge (x 12 + 1) (xK m x) with h | h
    · exact h
    · rw [show x 12 = xK m x - 1 by omega] at hc1; exact absurd hc1 (by simp)
  have hm : Match (envBK cfg 13 (some 12) 14 none m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envBK cfg 13 (some 12) 14 none m mh) (SBK cfg 13 (some 12) 14 none))
    mh m' := hso
  have h28 := sp_s0_kept (fr := 2) hcom hm (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hst := stepBK (a := xbs m x + x 12) (b := x 11 + x 12) (k := x 13) (G := bswapG Gr (xbs m x) (x 11) (x 12))
    hpre hcom (by omega) (by omega) (by omega) (by omega) (hGe ▸ hG)
    (by simp only [bkAddr]; rw [r13, r12, ip_byte])
    (by simp only [bkAddr]; rw [r14, ip_byte])
    hm rfl (by first | exact Or.inl rfl | exact Or.inr rfl) hso' h28.1 h28.2
  have hfk := frame_keep_items hpre hst.2.2
  have hG' : SliceIs cfg.E (len m) (ptr m) m' (bswapG Gr (xbs m x) (x 11) (x 12 + 1)) := by
    have h1 := hst.2.1
    rw [hk1] at h1
    rw [← bswapG_succ Gr (show x 12 < xK m x by omega) (by omega)]
    exact h1.congr fun e _ o ho => xchB_full _ _ _ e o ho
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b450a) :=
    slots_keep_frame hfk (by rfl) hsl
  have hR' : RegsAre m' [(5, w ((xla m x) + (xll m x))), (6, w ((xbs m x) - x 10)), (9, ptr m + w 0),
      (10, ip m (x 11 + (x 12 + 1))), (13, w (x 12 + 1)), (18, w (2 ^ 64 - 104)), (19, w (xla m x)),
      (20, ip m (xbs m x)), (21, w ((xK m x) - 1)), (23, w (xK m x)), (24, w (x 10)), (25, pm m),
      (26, w (xbs m x)), (27, w 104)] := by
    simp only [RegsAre]
    refine ⟨reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl, ?_, ?_,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl, trivial⟩
    all_goals rw [ZesuExec.Fn.Rotate.reg_at hm _ (by decide)]
    · show (Sym.bin .add (.var 10) (.lit 104)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, hv 10 (by decide), r10]
      rw [show BitVec.ofNat 64 104 = w 104 from rfl, ip, ip, add_w_add]
      congr 2
    · show (Sym.bin .add (.var 11) (.lit 1)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, hv 11 (by decide), r11]
      exact w_add _ _
  have hP' : I3.P m m' (vars16 fun j => if j = 12 then x 12 + 1 else x j) .b43c :=
    ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hG', hCh.keep fun e he o ho => by
        rw [cbase_add]; exact hfk _ (by simp only [cfg_fs, cfgE] at *; omega),
      hD, hS, hM, rfl, hk2, hChr⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i3F_of (vars16 fun j => if j = 12 then x 12 + 1 else x j) (vars16_tail _) hpre he hst.1 hlv hip hsl'
      hP' hR'
  · simp only [I3.bud, bF, bI0, psi]
    rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots])]
    simp only [sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl' (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl' (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl' (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      sN_of hsl (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      sN_of hsl' (o := 296) (v := w (iK m (x 1) (x 0) (x 3))) (by simp [ipSlots]),
      sN_of hsl (o := 296) (v := w (iK m (x 1) (x 0) (x 3))) (by simp [ipSlots]),
      rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp)),
      rN_of (r := 24) (regsAre_get hR' (v := w (x 10)) (by simp)),
      rN_of (r := 13) (regsAre_get hR' (v := w (x 12 + 1)) (by simp)),
      rN_of r11, q12, rN_of r19, rN_of r24, w_toNat (show x 12 + 1 < 2 ^ 64 by omega),
      w_toNat (show x 12 < 2 ^ 64 by omega), w_toNat (show iK m (x 1) (x 0) (x 3) < 2 ^ 64 by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B10553.leaf_8007b450_2 : LeafGoal B10553.plan B10553.plan.cuts[398]! (B10553.plan.leaves 0x8007b450)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hv : ∀ i < 32, (envBK cfg 13 (some 12) 14 none m mh).vars i = mh.reg (Fin.ofNat 32 i) :=
    fun _ _ => rfl
  have q := hr
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r5, r6, r9, r10, r11, r12, r13, r14, r18, r19, r20, r21, r23, r24, r25, r26, r27, -⟩ := q
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hCh, hD, hS, hM, hF⟩ := hP
  obtain ⟨hGe, hlt, hkE, hne, hChr⟩ := hF
  have hE : cfg.E = 104 := cfgE
  have hl26 := len_lt hpre
  have hel := (pair_bounds hlv hip.2.2).2.2.1
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hxbs : xbs m x = (xP m x).bs (x 4) (x 6) (x 9) := rfl
  have hxK : xK m x = (xP m x).K := rfl
  have hxe' : xe m x = (xP m x).e := rfl
  have hiK : iK m (x 1) (x 0) (x 3) = (xP m x).K := rfl
  obtain ⟨hb1, hb2, hb3, hb4⟩ := drop_bounds hD hM
  have q12 : rN 12 mh = x 13 := by rw [rN_of r12, w_toNat (by omega)]
  refine ⟨by simp, by dsimp only; simp only [I3.bud, bF]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hc0 := hc _ List.mem_cons_self
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc0 hc1
  change (mh.reg (Fin.ofNat 32 12) + 1#64 == mh.reg (Fin.ofNat 32 27)) = true at hc0
  change (mh.reg (Fin.ofNat 32 11) == mh.reg (Fin.ofNat 32 21)) = true at hc1
  rw [r12, r27, show w (x 13) + 1#64 = w (x 13 + 1) from w_add _ _, beq_iff_eq] at hc0
  rw [r11, r21, beq_iff_eq] at hc1
  have hk1 : x 13 + 1 = cfg.E := by
    have := congrArg BitVec.toNat hc0; rw [w_toNat (by omega), w_toNat (by omega)] at this; omega
  have hk2 : x 12 + 1 = xK m x := by
    have := congrArg BitVec.toNat hc1; rw [w_toNat (by omega), w_toNat (by omega)] at this; omega
  have hm : Match (envBK cfg 13 (some 12) 14 none m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envBK cfg 13 (some 12) 14 none m mh) (SBK cfg 13 (some 12) 14 none))
    mh m' := hso
  have h28 := sp_s0_kept (fr := 2) hcom hm (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hst := stepBK (a := xbs m x + x 12) (b := x 11 + x 12) (k := x 13) (G := bswapG Gr (xbs m x) (x 11) (x 12))
    hpre hcom (by omega) (by omega) (by omega) (by omega) (hGe ▸ hG)
    (by simp only [bkAddr]; rw [r13, r12, ip_byte])
    (by simp only [bkAddr]; rw [r14, ip_byte])
    hm rfl (by first | exact Or.inl rfl | exact Or.inr rfl) hso' h28.1 h28.2
  have hfk := frame_keep_items hpre hst.2.2
  have hG' : SliceIs cfg.E (len m) (ptr m) m' (bswapG Gr (xbs m x) (x 11) (xK m x)) := by
    have h1 := hst.2.1
    rw [hk1] at h1
    rw [← hk2, ← bswapG_succ Gr (show x 12 < xK m x by omega) (by omega)]
    exact h1.congr fun e _ o ho => xchB_full _ _ _ e o ho
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b450a) :=
    slots_keep_frame hfk (by rfl) hsl
  have hR' : RegsAre m' [(5, w ((xla m x) + (xll m x))), (6, w ((xbs m x) - x 10)), (9, ptr m + w 0),
      (10, w 0), (11, ip m (x 9) + w 0), (18, w (2 ^ 64 - 104)), (19, w (xla m x)),
      (20, ip m (xbs m x)), (21, w ((xK m x) - 1)), (23, w (xK m x)), (24, w (x 10)), (25, pm m),
      (26, w (xbs m x)), (27, w 104)] := by
    simp only [RegsAre]
    refine ⟨reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl, ?_, ?_,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl, trivial⟩
    all_goals rw [ZesuExec.Fn.Rotate.reg_at hm _ (by decide)]
    · rfl
    · rw [BitVec.add_zero]
      exact init_frame (fun _ => rfl) (SlotsAre.get hsl (v := ip m (x 9)) (by simp [I3.slots]))
  have hP' : I3.P m m' (vars16 fun j => if j = 13 then 0 else x j) .b48c :=
    ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hG', hCh.keep fun e he o ho => by
        rw [cbase_add]; exact hfk _ (by simp only [cfg_fs, cfgE] at *; omega),
      hD, hS, hM, by show _ = xchB (xbs m x) (x 9) 0 (bswapG Gr (xbs m x) (x 11) (xK m x)); rw [xchB_zero],
      by show 0 < cfg.E; omega, hChr⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i3F_of (vars16 fun j => if j = 13 then 0 else x j) (vars16_tail _) hpre he hst.1 hlv hip hsl'
      hP' hR'
  · simp only [I3.bud, bF, bI0, psi]
    rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots])]
    simp only [sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl' (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl' (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl' (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      sN_of hsl (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      sN_of hsl' (o := 296) (v := w (iK m (x 1) (x 0) (x 3))) (by simp [ipSlots]),
      sN_of hsl (o := 296) (v := w (iK m (x 1) (x 0) (x 3))) (by simp [ipSlots]),
      rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp)),
      rN_of (r := 24) (regsAre_get hR' (v := w (x 10)) (by simp)),
      rN_of (r := 10) (regsAre_get hR' (v := w 0) (by simp)),
      rN_of r11, q12, rN_of r19, rN_of r24,
      w_toNat (show x 12 < 2 ^ 64 by omega), w_toNat (show iK m (x 1) (x 0) (x 3) < 2 ^ 64 by omega)]
    have : (w 0).toNat = 0 := rfl
    omega

/-! ## The block swap of a block with itself (`0x8007b450` alt `1`, `SB1`) -/

section
variable {m mh m' : Machine} {lS : SState}

/-- The writable addresses of a one-byte loop state `SB1`: the byte, or the frame. -/
private theorem inW_B1 {r0 r1 : Nat} {k0 : Option Nat} {a : Word}
    (h : InWritable (envB1 cfg r0 k0 m mh) (SB1 cfg r0 k0 r1) a) :
    a = bkAddr mh r0 k0 ∨ ∃ j < cfg.fs, a = frame cfg m + w j := by
  obtain ⟨r, R, j, hR, -, hj, rfl⟩ := h
  have h00 : BitVec.ofNat 64 0 = 0#64 := rfl
  rcases (show r = 0 ∨ r = 1 ∨ 2 ≤ r by omega) with rfl | rfl | hr
  · have : j = 0 := by simp [envB1, entryEnv, Env.size] at hj; omega
    subst this; left; simp [envB1, entryEnv, Env.base]
  · right
    exact ⟨j, by simpa [envB1, entryEnv, Env.size] using hj, by simp [envB1, entryEnv, Env.base, w]⟩
  · simp [SB1, entryState, List.getElem?_eq_none (show [byteR, frameR cfg].length ≤ r by simp; omega)] at hR

/-- One byte of `blockSwap` of a block with itself (`SB1`: the byte stored back twice): memory kept. -/
private theorem stepB1 {r0 r1 : Nat} {k0 : Option Nat} {a k : Nat} {G : Nat → Nat → Byte}
    (h : Pre cfg m) (hc : Common cfg m mh) (ha : a < len m) (hk : k < cfg.E)
    (hs : SliceIs cfg.E (len m) (ptr m) mh G) (hx : bkAddr mh r0 k0 = ptr m + w (cfg.E * a + k))
    (hm : Match (envB1 cfg r0 k0 m mh) lS m') (hr : lS.regions.length = 2)
    (hw : lS.mem = [⟨0, 0, 1, .init 0 0 1⟩, ⟨0, 0, 1, .init 0 0 1⟩])
    (hso : SameOutside (InWritable (envB1 cfg r0 k0 m mh) (SB1 cfg r0 k0 r1)) mh m') :
    ∀ x, m'.mem x = mh.mem x := by
  have hfs := cfg.fs_le
  have hpres := hc.2.2.2.2.1
  have h00 : BitVec.ofNat 64 0 = 0#64 := rfl
  have hbt : ∀ b : Byte, byteOf (Machine.ofBytesLE [b]) 0 = b := fun b =>
    byteOf_ofBytesLE [b] (by simp) 0 (by simp)
  intro x
  by_cases hW : InWritable (envB1 cfg r0 k0 m mh) (SB1 cfg r0 k0 r1) x
  · rcases inW_B1 hW with rfl | ⟨j, hj, rfl⟩
    · have m0 := hm.mem 0 0 (by omega) (by simp [envB1, entryEnv, Env.size])
      rw [hw] at m0
      have e0 : m'.mem (bkAddr mh r0 k0) = some ((mh.mem (bkAddr mh r0 k0)).getD 0) := by
        simpa [memByte, Write.covers, Sym.eval, byteList, hbt, envB1, entryEnv, Env.base, Env.byte0, h00]
          using m0
      rw [e0, hx, hs a ha k hk]; rfl
    · have := hm.mem 1 j (by omega) (by simpa [envB1, entryEnv, Env.size] using hj)
      have hn : memByte (envB1 cfg r0 k0 m mh) lS.mem 1 j = (envB1 cfg r0 k0 m mh).byte0 1 j := by
        rw [hw]; simp [memByte, Write.covers]
      have hb1 : (envB1 cfg r0 k0 m mh).base 1 = frame cfg m := by simp [envB1, entryEnv, Env.base]
      rw [hn, hb1] at this
      have hs' := hpres (cfg.stack - cfg.fs + j) (by omega)
      rw [← frame_eq_low h hj] at hs'
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs'
      have hw' : w j = BitVec.ofNat 64 j := rfl
      rw [hw'] at hv ⊢
      rw [this, hv]
      simp [Env.byte0, envB1, entryEnv, hv]
  · exact hso x hW

end

set_option maxHeartbeats 400000 in
theorem B10553.leaf_8007b450_a1_0 :
    LeafGoal B10553.plan B10553.plan.cuts[399]! (B10553.plan.leavesAlt 0x8007b450 1)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hv : ∀ i < 32, (envB1 cfg 13 (some 12) m mh).vars i = mh.reg (Fin.ofNat 32 i) := fun _ _ => rfl
  have q := hr
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r5, r6, r9, r10, r11, r12, r13, r14, r18, r19, r20, r21, r23, r24, r25, r26, r27, -⟩ := q
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hCh, hD, hS, hM, hF⟩ := hP
  obtain ⟨hGe, hlt, hkE, hbeq, hChr⟩ := hF
  have hE : cfg.E = 104 := cfgE
  have hl26 := len_lt hpre
  have hel := (pair_bounds hlv hip.2.2).2.2.1
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hxbs : xbs m x = (xP m x).bs (x 4) (x 6) (x 9) := rfl
  have hxK : xK m x = (xP m x).K := rfl
  have hxe' : xe m x = (xP m x).e := rfl
  have hiK : iK m (x 1) (x 0) (x 3) = (xP m x).K := rfl
  obtain ⟨hb1, hb2, hb3, -⟩ := drop_bounds hD hM
  have q12 : rN 12 mh = x 13 := by rw [rN_of r12, w_toNat (by omega)]
  refine ⟨by simp, by dsimp only; simp only [ci3, I3.bud, bF]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc0
  change (mh.reg (Fin.ofNat 32 12) + 1#64 != mh.reg (Fin.ofNat 32 27)) = true at hc0
  rw [r12, r27, show w (x 13) + 1#64 = w (x 13 + 1) from w_add _ _] at hc0
  have hk1 : x 13 + 1 ≠ 104 := by
    intro h; rw [h] at hc0; exact absurd hc0 (by decide)
  have hm : Match (envB1 cfg 13 (some 12) m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envB1 cfg 13 (some 12) m mh) (SB1 cfg 13 (some 12) 14)) mh m' := hso
  have h28 := sp_s0_kept (fr := 1) hcom hm (by simp [envB1, entryEnv, Env.base]) rfl rfl
  have hall := stepB1 (a := xbs m x + x 12) (k := x 13) hpre hcom (by omega) (by omega) hG
    (by simp only [bkAddr]; rw [r13, r12, ip_byte]) hm rfl rfl hso'
  have hcm := common_items hpre hcom (fun y _ => hall y) h28.1 h28.2
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b450b) :=
    SlotsAre.same hall hsl
  have hR' : RegsAre m' [(5, w ((xla m x) + (xll m x))), (6, w ((xbs m x) - x 10)), (9, ptr m + w 0),
      (10, ip m (x 11 + x 12)), (11, w (x 12)), (12, w (x 13 + 1)), (13, ip m ((xbs m x) + x 12)),
      (14, ip m (x 11 + x 12) + w (x 13 + 1)), (18, w (2 ^ 64 - 104)), (19, w (xla m x)),
      (20, ip m (xbs m x)), (21, w ((xK m x) - 1)), (23, w (xK m x)), (24, w (x 10)), (25, pm m),
      (26, w (xbs m x)), (27, w 104)] := by
    simp only [RegsAre]
    refine ⟨reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl, ?_, ?_, ?_,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl,
      reg_keepE hm hv hr (by simp [I3.regs]) (by decide) rfl, trivial⟩
    all_goals rw [ZesuExec.Fn.Rotate.reg_at hm _ (by decide)]
    · show (Sym.bin .add (.var 12) (.lit 1)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, hv 12 (by decide), r12]
      exact w_add _ _
    · show (bkReg 0 (some 12)).eval (entryEnv mh [(bkAddr mh 13 (some 12), 1), (frame cfg m, cfg.fs)]) = _
      rw [bkReg_eval mh _ 0 13 (some 12) rfl, r13]
    · show mh.reg (Fin.ofNat 32 13) + mh.reg (Fin.ofNat 32 12) + BitVec.ofInt 64 1 = _
      rw [r13, r12, show BitVec.ofInt 64 1 = w 1 from rfl, ← hbeq, BitVec.add_assoc, w_add]
  have hP' : I3.P m m' (vars16 fun j => if j = 13 then x 13 + 1 else x j) .b450b :=
    ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG.keep fun _ _ _ _ => hall _, hCh.keep fun _ _ _ _ => hall _,
      hD, hS, hM, hGe, hlt, by show x 13 + 1 < cfg.E; omega, hbeq, hChr⟩
  refine ExitGoal.at_cut (by rfl)
    ⟨ci3_b450b, (Plan.getElem!_mem _ (i := 399) (by decide) : ci3_b450b ∈ _), ?_, ?_, ?_⟩
  · exact he
  · exact i3F_of (vars16 fun j => if j = 13 then x 13 + 1 else x j) (vars16_tail _) hpre he hcm hlv hip hsl'
      hP' hR'
  · show I3.bud m m' .b450b ≤ I3.bud m mh .b450b - (8 - 0)
    simp only [I3.bud, bF, bI0, psi]
    rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots])]
    simp only [sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl' (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl' (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl' (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      sN_of hsl (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      sN_of hsl' (o := 296) (v := w (iK m (x 1) (x 0) (x 3))) (by simp [ipSlots]),
      sN_of hsl (o := 296) (v := w (iK m (x 1) (x 0) (x 3))) (by simp [ipSlots]),
      rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp)),
      rN_of (r := 24) (regsAre_get hR' (v := w (x 10)) (by simp)),
      rN_of (r := 11) (regsAre_get hR' (v := w (x 12)) (by simp)),
      rN_of (r := 12) (regsAre_get hR' (v := w (x 13 + 1)) (by simp)),
      rN_of r11, q12, rN_of r19, rN_of r24, w_toNat (show x 13 + 1 < 2 ^ 64 by omega)]
    omega

end ZesuExec.Fn.SortBlock.C10553
