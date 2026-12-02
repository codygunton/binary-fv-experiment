import ZesuExec.Fn.SortBlock.C10553.IpLeafLib

/-!
# `sort.block.block__anon_10553`: the rolling A blocks, drop search and block swap, leaves (S28, P3; plan 388–399)
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy Inv MergeOf Sorted)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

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

/-! ## `B10553+0x4388` → `B10553+0x43cc` -/

theorem B10553.leaf_4388_0 : LeafGoal B10553.plan B10553.plan.cuts[388]! (B10553.plan.leaves addr% B10553 + 0x4388)[0]! := by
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

/-! ## `B10553+0x43cc` → `B10553+0x4430` -/

theorem B10553.leaf_43cc_0 : LeafGoal B10553.plan B10553.plan.cuts[389]! (B10553.plan.leaves addr% B10553 + 0x43cc)[0]! := by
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

/-! ## `B10553+0x4540` → `B10553+0x456c` -/

theorem B10553.leaf_4540_0 : LeafGoal B10553.plan B10553.plan.cuts[396]! (B10553.plan.leaves addr% B10553 + 0x4540)[0]! := by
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

/-! ## `B10553+0x456c` → `B10553+0x4580` (alt `0` when `minA ≠ blockA.start`, alt `1` when equal) -/

set_option maxHeartbeats 400000 in
theorem B10553.leaf_456c_0 : LeafGoal B10553.plan B10553.plan.cuts[397]! (B10553.plan.leaves addr% B10553 + 0x456c)[0]! := by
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

/-! ## The block swap's byte loop `B10553+0x4580` -/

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
theorem B10553.leaf_4580_0 : LeafGoal B10553.plan B10553.plan.cuts[398]! (B10553.plan.leaves addr% B10553 + 0x4580)[0]! := by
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
theorem B10553.leaf_4580_1 : LeafGoal B10553.plan B10553.plan.cuts[398]! (B10553.plan.leaves addr% B10553 + 0x4580)[1]! := by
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
theorem B10553.leaf_4580_2 : LeafGoal B10553.plan B10553.plan.cuts[398]! (B10553.plan.leaves addr% B10553 + 0x4580)[2]! := by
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

/-! ## The block swap of a block with itself (`B10553+0x4580` alt `1`, `SB1`) -/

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
theorem B10553.leaf_4580_a1_0 :
    LeafGoal B10553.plan B10553.plan.cuts[399]! (B10553.plan.leavesAlt addr% B10553 + 0x4580 1)[0]! := by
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

set_option maxHeartbeats 400000 in
theorem B10553.leaf_4580_a1_1 :
    LeafGoal B10553.plan B10553.plan.cuts[399]! (B10553.plan.leavesAlt addr% B10553 + 0x4580 1)[1]! := by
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
  have hm : Match (envB1 cfg 13 (some 12) m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envB1 cfg 13 (some 12) m mh) (SB1 cfg 13 (some 12) 14)) mh m' := hso
  have h28 := sp_s0_kept (fr := 1) hcom hm (by simp [envB1, entryEnv, Env.base]) rfl rfl
  have hall := stepB1 (a := xbs m x + x 12) (k := x 13) hpre hcom (by omega) (by omega) hG
    (by simp only [bkAddr]; rw [r13, r12, ip_byte]) hm rfl rfl hso'
  have hcm := common_items hpre hcom (fun y _ => hall y) h28.1 h28.2
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b43c) :=
    SlotsAre.same hall hsl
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
    ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG.keep fun _ _ _ _ => hall _, hCh.keep fun _ _ _ _ => hall _,
      hD, hS, hM, by show G = bswapG Gr (xbs m x) (x 11) (x 12 + 1); rw [hGe, hbeq, bswapG_self],
      hk2, hChr⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i3F_of (vars16 fun j => if j = 12 then x 12 + 1 else x j) (vars16_tail _) hpre he hcm hlv hip hsl'
      hP' hR'
  · simp only [ci3, I3.bud, bF, bI0, psi]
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
theorem B10553.leaf_4580_a1_2 :
    LeafGoal B10553.plan B10553.plan.cuts[399]! (B10553.plan.leavesAlt addr% B10553 + 0x4580 1)[2]! := by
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
  have hm : Match (envB1 cfg 13 (some 12) m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envB1 cfg 13 (some 12) m mh) (SB1 cfg 13 (some 12) 14)) mh m' := hso
  have h28 := sp_s0_kept (fr := 1) hcom hm (by simp [envB1, entryEnv, Env.base]) rfl rfl
  have hall := stepB1 (a := xbs m x + x 12) (k := x 13) hpre hcom (by omega) (by omega) hG
    (by simp only [bkAddr]; rw [r13, r12, ip_byte]) hm rfl rfl hso'
  have hcm := common_items hpre hcom (fun y _ => hall y) h28.1 h28.2
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b48c) :=
    SlotsAre.same hall hsl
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
    ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG.keep fun _ _ _ _ => hall _, hCh.keep fun _ _ _ _ => hall _,
      hD, hS, hM, by
        show G = xchB (xbs m x) (x 9) 0 (bswapG Gr (xbs m x) (x 11) (xK m x))
        rw [xchB_zero, hGe, hbeq, bswapG_self],
      by show 0 < cfg.E; omega, hChr⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i3F_of (vars16 fun j => if j = 13 then 0 else x j) (vars16_tail _) hpre he hcm hlv hip hsl'
      hP' hR'
  · simp only [ci3, I3.bud, bF, bI0, psi]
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

/-! ## `B10553+0x43e4`: after a drop (`lbl = lr`) -/

private theorem p3b_winj {a b : Nat} (h : w a = w b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : a = b := by
  have := congrArg BitVec.toNat h; rwa [w_toNat ha, w_toNat hb] at this

theorem B10553.leaf_43e4_2 : LeafGoal B10553.plan B10553.plan.cuts[390]! (B10553.plan.leaves addr% B10553 + 0x43e4)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have ve : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := hr
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r9, r18, r19, r22, r23, r25, r27, r29, -⟩ := q
  obtain ⟨G1, Gp, Ch, G, hctx, hG, hCh, hI, hB, h9, h54⟩ := hP
  have hl26 := len_lt hpre
  have hel := (pair_bounds hlv hip.2.2).2.2.1
  obtain ⟨hK, hixn, -, -, -, hbe, hbs⟩ := hI.1
  have hxe : xe m x = (xP m x).e := rfl
  have hxbs : xbs m x = (xP m x).bs (x 4) (x 6) (x 9) := rfl
  have hxK : xK m x = (xP m x).K := rfl
  have hxll : xll m x = xK m x := by simp only [xll, RPar.ll]; rw [if_neg (by omega)]
  have hbsl : xbs m x = xla m x + xll m x + x 4 := rfl
  have hxe2 : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hn0 : ¬(x 9 = 0 ∧ x 4 = 0) := by omega
  have hc0 := hc _ List.mem_cons_self
  have s408 := slot_init (m := m) hsl (show (408, w (x 6)) ∈ _ by simp [I3.slots])
  change (Sym.eval (envF cfg m mh) (Sym.init 0 408 8) != (envF cfg m mh).vars 29) = true at hc0
  rw [s408, ve 29 (by decide), r29] at hc0
  have hne : x 6 ≠ xbs m x := by
    intro h; rw [h] at hc0; simp at hc0
  have hlt : x 9 < xn m x := by
    rcases Nat.lt_or_ge (x 9) (xn m x) with h | h
    · exact h
    · exfalso; apply hne; rw [show xn m x - x 9 = 0 by omega, Nat.zero_mul] at hbs; omega
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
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
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval,
      slot_init (m := m) hsl (show (328, ip m (x 9 - 1)) ∈ _ by simp [I3.slots])]
    rw [ip, ip, show BitVec.ofNat 64 104 = w 104 from rfl, BitVec.add_assoc, w_add]
    congr 2; omega
  have hR' : RegsAre m' (I3.regs m x .b300) := by
    simp only [I3.regs, RegsAre]
    refine ⟨reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, ?_, ?_, ?_,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, ?_,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, ?_, trivial⟩
    all_goals rw [ZesuExec.Fn.Rotate.reg_at hm _ (by decide)]
    · show (Sym.bin .sub (.var 19) (.var 22)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 19 (by decide), ve 22 (by decide), r19, r22]
      rw [w_sub (by omega) (by omega), Nat.add_sub_cancel]
    · show (Sym.bin .add (.bin .sub (.var 19) (.var 22)) (.var 23)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 19 (by decide), ve 22 (by decide),
        ve 23 (by decide), r19, r22, r23]
      rw [w_sub (by omega) (by omega), w_add]
      simp only [xlb0, if_neg hn0]
      congr 1; omega
    · show (Sym.bin .add (.init 0 312 8) (.lit 1)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval,
        slot_init (m := m) hsl (show (312, w (x 9 - 1)) ∈ _ by simp [I3.slots])]
      exact (w_add _ 1).trans (by congr 1; omega)
    · show (Sym.var 29).eval _ = _
      rw [Sym.eval_var, ve 29 (by decide), r29]
      simp only [xlb1, if_neg hn0]
    · show (Sym.bin .add (.bin .sub (.var 19) (.var 22)) (.var 23)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 19 (by decide), ve 22 (by decide),
        ve 23 (by decide), r19, r22, r23]
      rw [w_sub (by omega) (by omega), w_add, hxll, Nat.add_sub_cancel]
  have hP' : I3.P m m' x .b300 := ⟨G1, Gp, Ch, G, hctx, hG.keep hst.2, hCh.keep hC, hI, hB, hlt⟩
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
      rN_of r19, rN_of r29, rN_of r22]
    simp only [xlb0, xlb1, if_neg hn0, w_toNat (show xla m x + x 4 < 2 ^ 64 by omega),
      w_toNat (show x 4 < 2 ^ 64 by omega), w_toNat (show xbs m x - x 5 < 2 ^ 64 by omega),
      w_toNat (show xbs m x < 2 ^ 64 by omega), w_toNat (show xla m x < 2 ^ 64 by omega)]
    omega

/-- `B10553+0x43e4` with `blockA` empty (`bAe = blockA.start`): the rolling state at `ix = n`, the
registers and slots of the final merge (`b0f0` for `K > 512`, `c0e4` otherwise). -/
private theorem p3b_fin {m mh m' : Machine} {x : Vars} {ss : SState} (hpre : Pre cfg m)
    (hlv : LvOk m (x 0) (x 1)) (hip : IpOk m (x 0) (x 1) (x 3) (x 2))
    (hsl : SlotsAre mh (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b2b4))
    (hP : I3.P m mh x .b2b4) (hr : RegsAre mh (I3.regs m x .b2b4))
    (hc0 : (Sym.eval (envF cfg m mh) (Sym.init 0 408 8) == (envF cfg m mh).vars 29) = true)
    (hm : Match (envF cfg m mh) ss m')
    (hk : ∀ e < len m, ∀ o < cfg.E, m'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)))
    (hC : ∀ e < 512, ∀ o < cfg.E, m'.mem (cbase m + w (cfg.E * e + o)) = mh.mem (cbase m + w (cfg.E * e + o)))
    (h19 : ss.reg 19 = .bin .sub (.var 19) (.var 22)) (h23 : ss.reg 23 = .var 23)
    (h26 : ss.reg 26 = .var 23) (h30 : ss.reg 30 = .bin .add (.bin .sub (.var 19) (.var 22)) (.var 23))
    (h24 : ss.reg 24 = .init 0 48 8) (h9 : ss.reg 9 = .var 9) (h18 : ss.reg 18 = .var 18)
    (h25 : ss.reg 25 = .var 25) (h27 : ss.reg 27 = .var 27) :
    x 9 = xn m x ∧ xll m x = xK m x ∧ xla m x + xll m x + x 4 ≤ xe m x ∧ xe m x ≤ len m ∧
    rN 19 mh = xla m x + x 4 ∧
    XFin m m' x (fun _ Chr Gr Ch G => G = Gr ∧ Ch = Chr) ∧
    RegsAre m' [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (23, w (xK m x)),
      (24, w (xe m x)), (25, pm m), (26, w (xll m x)), (27, w 104), (30, w ((xla m x) + (xll m x)))] := by
  have ve : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := hr
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r9, r18, r19, r22, r23, r25, r27, r29, -⟩ := q
  obtain ⟨G1, Gp, Ch, G, hctx, hG, hCh, hI, hB, h9', h54⟩ := hP
  have hl26 := len_lt hpre
  have hel := (pair_bounds hlv hip.2.2).2.2.1
  obtain ⟨hK, hixn, -, -, -, hbe, hbs⟩ := hI.1
  have hxe : xe m x = (xP m x).e := rfl
  have hxe2 : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hxK : xK m x = (xP m x).K := rfl
  have hxll : xll m x = xK m x := by simp only [xll, RPar.ll]; rw [if_neg (by omega)]
  have hbsl : xbs m x = xla m x + xll m x + x 4 := rfl
  have hxbs : xbs m x = (xP m x).bs (x 4) (x 6) (x 9) := rfl
  have hxn : xn m x = (xP m x).n := rfl
  have s408 := slot_init (m := m) hsl (show (408, w (x 6)) ∈ _ by simp [I3.slots])
  rw [s408, ve 29 (by decide), r29, beq_iff_eq] at hc0
  have h6 : x 6 = xbs m x := p3b_winj hc0 (by omega) (by omega)
  have hix : x 9 = xn m x := by
    have : ((xP m x).n - x 9) * (xP m x).K = 0 := by omega
    rcases Nat.mul_eq_zero.mp this with h | h <;> omega
  refine ⟨hix, hxll, by omega, by omega, by rw [rN_of r19, w_toNat (by omega)],
    ⟨G1, Gp, Ch, G, Ch, G, hctx, hG.keep hk, hCh.keep hC, hI, hix, rfl, rfl⟩, ?_⟩
  simp only [RegsAre]
  refine ⟨reg_keep1 hm hr (by simp [I3.regs]) (by decide) h9,
    reg_keep1 hm hr (by simp [I3.regs]) (by decide) h18, ?_,
    reg_keep1 hm hr (by simp [I3.regs]) (by decide) h23, ?_,
    reg_keep1 hm hr (by simp [I3.regs]) (by decide) h25, ?_,
    reg_keep1 hm hr (by simp [I3.regs]) (by decide) h27, ?_, trivial⟩
  all_goals rw [ZesuExec.Fn.Rotate.reg_at hm _ (by decide)]
  · rw [h19]
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 19 (by decide), ve 22 (by decide), r19, r22]
    rw [w_sub (by omega) (by omega), Nat.add_sub_cancel]
  · rw [h24]; exact slot_init hsl (by simp [I3.slots])
  · rw [h26, Sym.eval_var, ve 23 (by decide), r23, hxll]
  · rw [h30]
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 19 (by decide), ve 22 (by decide),
      ve 23 (by decide), r19, r22, r23]
    rw [w_sub (by omega) (by omega), w_add, hxll, Nat.add_sub_cancel]

theorem B10553.leaf_43e4_0 : LeafGoal B10553.plan B10553.plan.cuts[390]! (B10553.plan.leaves addr% B10553 + 0x43e4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hc0 := hc _ List.mem_cons_self
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  change (Sym.eval (envF cfg m mh) (Sym.init 0 408 8) == (envF cfg m mh).vars 29) = true at hc0
  have r23 : mh.reg (Fin.ofNat 32 23) = w (xK m x) := regsAre_get hr (by simp [I3.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = w (x 4) := regsAre_get hr (by simp [I3.regs])
  have hl26 := len_lt hpre
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  obtain ⟨hix, hxll, hle, hel, h19, hX, hR⟩ := p3b_fin hpre hlv hip hsl hP hr hc0 hm hst.2 hC
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
  change (!BitVec.ult (Sym.eval (envF cfg m mh) (Sym.var 23)) (Sym.eval (envF cfg m mh) (Sym.lit 513))) = true
    at hc1
  rw [Sym.eval_var, envF_vars cfg m mh 23 (by decide), r23, Sym.eval_lit,
    show BitVec.ofNat 64 513 = w 513 from rfl, w_ult (by omega) (by decide)] at hc1
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hc1
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hCh, hI, hn, f1, f2⟩ := hX
  have hP' : I3.P m m' (vars16 x) .b0f0 :=
    ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hCh, hI, hn, f1, f2, by show 512 < xll m x; omega⟩
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b0f0) := by
    refine SlotsAre.append (slotsAre_keep hm (by decide) (by rfl) hsl.left) ?_
    simp only [I3.slots, SlotsAre]
    exact ⟨slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl, trivial⟩
  have hR' : RegsAre m' (I3.regs m x .b0f0) := by
    simp only [RegsAre] at hR
    obtain ⟨g9, g18, g19, g23, g24, g25, g26, g27, g30, -⟩ := hR
    simp only [I3.regs, RegsAre]
    refine ⟨g9, ?_, g18, g19, g23, g24, g25, g26, g27, g30, trivial⟩
    rw [ZesuExec.Fn.Rotate.reg_at hm _ (by decide)]
    exact slot_init hsl (by simp [ipSlots])
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i3F_of (vars16 x) (vars16_tail x) hpre he hst.1 hlv hip hsl' hP' hR'
  · simp only [I3.bud, bF, bI0, psi]
    rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp [I3.regs])), h19, rN_of r22,
      w_toNat (show xla m x < 2 ^ 64 by omega), w_toNat (show x 4 < 2 ^ 64 by omega)]
    omega

theorem B10553.leaf_43e4_1 : LeafGoal B10553.plan B10553.plan.cuts[390]! (B10553.plan.leaves addr% B10553 + 0x43e4)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hc0 := hc _ List.mem_cons_self
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  change (Sym.eval (envF cfg m mh) (Sym.init 0 408 8) == (envF cfg m mh).vars 29) = true at hc0
  have r23 : mh.reg (Fin.ofNat 32 23) = w (xK m x) := regsAre_get hr (by simp [I3.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = w (x 4) := regsAre_get hr (by simp [I3.regs])
  have hl26 := len_lt hpre
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  obtain ⟨hix, hxll, hle, hel, h19, hX, hR⟩ := p3b_fin hpre hlv hip hsl hP hr hc0 hm hst.2 hC
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
  change (BitVec.ult (Sym.eval (envF cfg m mh) (Sym.var 23)) (Sym.eval (envF cfg m mh) (Sym.lit 513))) = true
    at hc1
  rw [Sym.eval_var, envF_vars cfg m mh 23 (by decide), r23, Sym.eval_lit,
    show BitVec.ofNat 64 513 = w 513 from rfl, w_ult (by omega) (by decide)] at hc1
  simp only [decide_eq_true_eq] at hc1
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hCh, hI, hn, f1, f2⟩ := hX
  have hP' : I3.P m m' (vars16 x) .c0e4 :=
    ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hCh, hI, hn, f1, f2, by show xll m x ≤ 512; omega⟩
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .c0e4) := by
    refine SlotsAre.append (slotsAre_keep hm (by decide) (by rfl) hsl.left) ?_
    simp only [I3.slots, SlotsAre]
    exact ⟨slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl, trivial⟩
  have hR' : RegsAre m' (I3.regs m x .c0e4) := hR
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i3F_of (vars16 x) (vars16_tail x) hpre he hst.1 hlv hip hsl' hP' hR'
  · simp only [I3.bud, bF, bI0, psi]
    rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp [I3.regs])), h19, rN_of r22,
      w_toNat (show xla m x < 2 ^ 64 by omega), w_toNat (show x 4 < 2 ^ 64 by omega)]
    omega

/-! ## `B10553+0x4430`: the rolling loop's step -/

private theorem p3b_shr1 {d : Nat} (hd : d < 2 ^ 64) : w d >>> ((BitVec.ofNat 64 1).toNat % 64) = w (d / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, w, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hd]; simp; omega

/-- `lastB`'s length as the registers hold it. -/
private theorem p3b_lbw {m : Machine} {x : Vars} (h54 : x 5 ≤ x 4) (hb : x 4 ≤ xbs m x) (hlt : xbs m x < 2 ^ 64) :
    w (xlb1 m x) - w (xlb0 m x) = w (x 5) ∧ xlb0 m x ≤ xlb1 m x ∧ xlb1 m x - xlb0 m x = x 5 ∧ xlb1 m x ≤ xbs m x := by
  by_cases hz : x 9 = 0 ∧ x 4 = 0
  · simp only [xlb0, xlb1, if_pos hz]
    rw [show x 5 = 0 by omega]; exact ⟨rfl, Nat.le_refl _, rfl, Nat.zero_le _⟩
  · simp only [xlb0, xlb1, if_neg hz]
    exact ⟨by rw [w_sub (by omega) hlt]; congr 1; omega, by omega, by omega, Nat.le_refl _⟩

/-- The rolling state at `B10553+0x4430`: its numbers and slots. -/
private theorem p3b_b300 {m mh : Machine} {x : Vars} (hpre : Pre cfg m) (hlv : LvOk m (x 0) (x 1))
    (hip : IpOk m (x 0) (x 1) (x 3) (x 2)) (hP : I3.P m mh x .b300) :
    len m < 2 ^ 26 ∧ xe m x ≤ len m ∧ 0 < xK m x ∧ x 9 < xn m x ∧ x 5 ≤ x 4 ∧ x 6 ≤ xe m x ∧
      xbs m x + xK m x ≤ x 6 ∧ xbs m x = xla m x + xll m x + x 4 ∧
      (x 7 = x 6 ∧ x 8 = min (x 6 + xK m x) (xe m x) ∨ x 7 = x 8 ∧ x 6 = xe m x) ∧
      w (xlb1 m x) - w (xlb0 m x) = w (x 5) ∧ xlb0 m x ≤ xlb1 m x ∧ xlb1 m x - xlb0 m x = x 5 ∧
      xlb1 m x ≤ xbs m x ∧ xe m x = pe m (x 1) (x 0) (x 2) ∧ iK m (x 1) (x 0) (x 3) = xK m x ∧
      (xP m x).n ≤ (xP m x).a ∧ (xP m x).a ≤ xla m x := by
  obtain ⟨G1, Gp, Ch, G, hctx, -, -, hI, hB, hlt⟩ := hP
  have hl26 := len_lt hpre
  have hel := (pair_bounds hlv hip.2.2).2.2.1
  obtain ⟨hK, hixn, h54, -, -, hbe, hbs⟩ := hI.1
  have hpo := hctx.2.2
  have hna : (xP m x).n ≤ (xP m x).a := hpo.2.2.2.2.2.2.2.2.1
  have hxbs : xbs m x = (xP m x).bs (x 4) (x 6) (x 9) := rfl
  have hxK : xK m x = (xP m x).K := rfl
  have hxn : xn m x = (xP m x).n := rfl
  have hxe : xe m x = (xP m x).e := rfl
  have hxe2 : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hKm : (xP m x).K ≤ ((xP m x).n - x 9) * (xP m x).K := Nat.le_mul_of_pos_left _ (by omega)
  have hbsl : xbs m x = xla m x + xll m x + x 4 := rfl
  have hla : (xP m x).a ≤ xla m x := by simp only [xla, RPar.la]; omega
  have hlb := p3b_lbw (m := m) (x := x) h54 (by omega) (by omega)
  refine ⟨hl26, by omega, hK, hlt, h54, hbe, by omega, hbsl, ?_, hlb.1, hlb.2.1, hlb.2.2.1, hlb.2.2.2, hxe2, rfl,
    hna, hla⟩
  rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, h2⟩
  · exact .inr ⟨h1, h2⟩

theorem B10553.leaf_4430_3 : LeafGoal B10553.plan B10553.plan.cuts[391]! (B10553.plan.leaves addr% B10553 + 0x4430)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have ve : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := hr
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r9, r18, r19, r22, r24, r25, r26, r27, r29, r30, -⟩ := q
  obtain ⟨hl26, hel, hK, hlt, h54, h6e, hbs6, hbsl, hB, hlbw, hlb0, hlb1, hlb2, hxe2, hiK, -, -⟩ :=
    p3b_b300 hpre hlv hip hP
  have s200 := slot_init (m := m) hsl (show (200, w (x 7)) ∈ _ by simp [I3.slots])
  have s208 := slot_init (m := m) hsl (show (208, w (x 8)) ∈ _ by simp [I3.slots])
  have s288 := slot_init (m := m) hsl (show (288, w (iK m (x 1) (x 0) (x 3) - 1)) ∈ _ by simp [ipSlots])
  have s32 := slot_init (m := m) hsl (show (32, ip m (x 7)) ∈ _ by simp [I3.slots])
  have s408 := slot_init (m := m) hsl (show (408, w (x 6)) ∈ _ by simp [I3.slots])
  rw [hiK] at s288
  have c0 := hc _ List.mem_cons_self
  have c1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have c2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  change (SBool.eq (.bin .sub (.var 26) (.var 22)) (.lit 0)).eval (envF cfg m mh) = true at c0
  change (SBool.ne (.init 0 208 8) (.init 0 200 8)).eval (envF cfg m mh) = true at c1
  change (SBool.geu (.init 0 288 8) (.bin .sub (.init 0 208 8) (.init 0 200 8))).eval (envF cfg m mh) = true at c2
  change (SBool.ne (.bin .srl (.bin .sub (.init 0 200 8) (.var 29)) (.lit 1)) (.lit 0)).eval (envF cfg m mh) = true
    at c3
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, ve 26 (by decide),
    ve 22 (by decide), ve 29 (by decide), r26, r22, r29, s200, s208, s288, hlbw] at c0 c1 c2 c3
  have h50 : x 5 = 0 := p3b_winj (beq_iff_eq.mp c0) (by omega) (by decide)
  have h78 : x 8 ≠ x 7 := fun h => by rw [h] at c1; simp at c1
  obtain ⟨h76, h8⟩ : x 7 = x 6 ∧ x 8 = min (x 6 + xK m x) (xe m x) := by
    rcases hB with h | h
    · exact h
    · exact absurd h.1.symm h78
  rw [w_sub (show x 7 ≤ x 8 by omega) (by omega), w_ult (by omega) (by omega)] at c2
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at c2
  rw [w_sub (show xbs m x ≤ x 7 by omega) (by omega), p3b_shr1 (by omega), bne_iff_ne, ne_eq] at c3
  have hc3 : (x 7 - xbs m x) / 2 ≠ 0 := fun h => c3 (by rw [h])
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .bef8) := by
    refine SlotsAre.append (slotsAre_keep hm (by decide) (by rfl) hsl.left) ?_
    simp only [I3.slots, SlotsAre]
    exact ⟨slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      frameU64_val hm (by decide) rfl (by omega) (ev_var hr (by simp [I3.regs]) (by decide)), trivial⟩
  have hR' : RegsAre m' [(9, ptr m + w 0), (10, ip m (xbs m x)), (11, w (x 8 - x 7)), (12, w (x 7 - xbs m x)),
      (13, w ((x 7 - xbs m x) / 2)), (14, w 0), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (20, ip m (x 7)),
      (22, w (xbs m x)), (24, w (x 9)), (25, pm m), (27, w 104), (29, w (x 8)), (30, w (x 6)), (31, w (x 7))] := by
    simp only [RegsAre]
    refine ⟨reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, ?_, ?_, ?_, ?_, ?_,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, ?_, ?_,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, ?_, ?_, ?_, trivial⟩
    all_goals rw [ZesuExec.Fn.Rotate.reg_at hm _ (by decide)]
    · show (Sym.bin .add (.var 9) (.bin .mul (.var 29) (.var 27))).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 9 (by decide), ve 29 (by decide),
        ve 27 (by decide), r9, r29, r27, ip, w_mul, BitVec.add_zero]
      rw [Nat.mul_comm]
    · show (Sym.bin .sub (.init 0 208 8) (.init 0 200 8)).eval _ = _
      simp only [Sym.eval_bin, BinOp.eval, s208, s200]
      exact w_sub (by omega) (by omega)
    · show (Sym.bin .sub (.init 0 200 8) (.var 29)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 29 (by decide), r29, s200]
      exact w_sub (by omega) (by omega)
    · show (Sym.bin .srl (.bin .sub (.init 0 200 8) (.var 29)) (.lit 1)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, ve 29 (by decide), r29, s200]
      rw [w_sub (by omega) (by omega), p3b_shr1 (by omega)]
    · rfl
    · show (Sym.init 0 32 8).eval _ = _
      exact s32
    · show (Sym.var 29).eval _ = _
      rw [Sym.eval_var, ve 29 (by decide), r29]
    · show (Sym.init 0 208 8).eval _ = _
      exact s208
    · show (Sym.init 0 408 8).eval _ = _
      exact s408
    · show (Sym.init 0 200 8).eval _ = _
      exact s200
  have hP' : I3.P m m' (vars16 fun j => if j = 12 then 0 else x j) .bef8 := by
    obtain ⟨G1, Gp, Ch, G, hctx, hG, hCh, hI, hBB, hix⟩ := hP
    exact ⟨G1, Gp, Ch, G, Ch, G, hctx, hG.keep hst.2, hCh.keep hC, hI, hBB, hix, by show x 7 < x 8; omega,
      .inl h50, rfl, by show x 8 - x 7 < xK m x; omega, by show 0 < (x 7 - xbs m x) / 2; omega,
      (revG_zero _ _ _).symm⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i3F_of (vars16 fun j => if j = 12 then 0 else x j) (vars16_tail _) hpre he hst.1 hlv hip hsl' hP' hR'
  · simp only [I3.bud, bF, bI0, psi]
    rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp)),
      rN_of (r := 22) (regsAre_get hR' (v := w (xbs m x)) (by simp)),
      rN_of (r := 11) (regsAre_get hR' (v := w (x 8 - x 7)) (by simp)),
      rN_of (r := 12) (regsAre_get hR' (v := w (x 7 - xbs m x)) (by simp)),
      rN_of (r := 13) (regsAre_get hR' (v := w ((x 7 - xbs m x) / 2)) (by simp)),
      rN_of (r := 14) (regsAre_get hR' (v := w 0) (by simp)),
      rN_of r19, rN_of r29, rN_of r26, rN_of r22]
    have hu : ((w (x 7)).toNat != (w (x 8)).toNat) = true := by
      rw [w_toNat (by omega), w_toNat (by omega)]; simpa using Ne.symm h78
    simp only [hu, ↓reduceIte, Bool.false_eq_true, w_toNat (show xla m x < 2 ^ 64 by omega),
      w_toNat (show pe m (x 1) (x 0) (x 2) < 2 ^ 64 by omega),
      w_toNat (show xbs m x < 2 ^ 64 by omega), w_toNat (show x 8 - x 7 < 2 ^ 64 by omega),
      w_toNat (show x 7 - xbs m x < 2 ^ 64 by omega), w_toNat (show (x 7 - xbs m x) / 2 < 2 ^ 64 by omega),
      w_toNat (show xlb1 m x < 2 ^ 64 by omega), w_toNat (show xlb0 m x < 2 ^ 64 by omega)]
    have : (w 0).toNat = 0 := rfl
    omega

private theorem p3b_pm (m : Machine) {k : Nat} (hk : 1 ≤ k) (hk2 : k < 2 ^ 26) :
    pm m + w k * w 104 = ip m (k - 1) := by
  unfold pm ip; rw [w_mul, BitVec.add_assoc, w_add]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [w, BitVec.toNat_ofNat]; omega

theorem B10553.leaf_4430_0 : LeafGoal B10553.plan B10553.plan.cuts[391]! (B10553.plan.leaves addr% B10553 + 0x4430)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have ve : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := hr
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r9, r18, r19, r22, r24, r25, r26, r27, r29, r30, -⟩ := q
  obtain ⟨hl26, hel, hK, hlt, h54, h6e, hbs6, hbsl, hB, hlbw, hlb0, hlb1, hlb2, hxe2, hiK, -, -⟩ :=
    p3b_b300 hpre hlv hip hP
  have s200 := slot_init (m := m) hsl (show (200, w (x 7)) ∈ _ by simp [I3.slots])
  have s208 := slot_init (m := m) hsl (show (208, w (x 8)) ∈ _ by simp [I3.slots])
  have s288 := slot_init (m := m) hsl (show (288, w (iK m (x 1) (x 0) (x 3) - 1)) ∈ _ by simp [ipSlots])
  have s296 := slot_init (m := m) hsl (show (296, w (iK m (x 1) (x 0) (x 3))) ∈ _ by simp [ipSlots])
  have s32 := slot_init (m := m) hsl (show (32, ip m (x 7)) ∈ _ by simp [I3.slots])
  have s48 := slot_init (m := m) hsl (show (48, w (xe m x)) ∈ _ by simp [I3.slots])
  have s408 := slot_init (m := m) hsl (show (408, w (x 6)) ∈ _ by simp [I3.slots])
  rw [hiK] at s288 s296
  have c0 := hc _ List.mem_cons_self
  have c1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have c2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  change (SBool.eq (.bin .sub (.var 26) (.var 22)) (.lit 0)).eval (envF cfg m mh) = true at c0
  change (SBool.ne (.init 0 208 8) (.init 0 200 8)).eval (envF cfg m mh) = true at c1
  change (SBool.ltu (.init 0 288 8) (.bin .sub (.init 0 208 8) (.init 0 200 8))).eval (envF cfg m mh) = true at c2
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, ve 26 (by decide),
    ve 22 (by decide), r26, r22, s200, s208, s288, hlbw] at c0 c1 c2
  have h50 : x 5 = 0 := p3b_winj (beq_iff_eq.mp c0) (by omega) (by decide)
  have h78 : x 8 ≠ x 7 := fun h => by rw [h] at c1; simp at c1
  obtain ⟨h76, h8⟩ : x 7 = x 6 ∧ x 8 = min (x 6 + xK m x) (xe m x) := by
    rcases hB with h | h
    · exact h
    · exact absurd h.1.symm h78
  rw [w_sub (show x 7 ≤ x 8 by omega) (by omega), w_ult (by omega) (by omega)] at c2
  simp only [decide_eq_true_eq] at c2
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .c050) := by
    refine SlotsAre.append (slotsAre_keep hm (by decide) (by rfl) hsl.left) ?_
    simp only [I3.slots, SlotsAre]
    exact ⟨slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      frameU64_val hm (by decide) rfl (by omega) (ev_var hr (by simp [I3.regs]) (by decide)), trivial⟩
  have hR' : RegsAre m' [(6, w (xK m x - 1)), (7, w (xK m x)), (9, ptr m + w 0), (10, ip m (xbs m x)), (13, w 0),
      (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (21, w (xe m x)), (22, w (x 6)), (24, w (x 9)), (25, pm m),
      (27, w 104), (28, ip m (x 7)), (29, w (x 8)), (30, w (xla m x + xll m x)), (31, w (x 7))] := by
    simp only [RegsAre]
    refine ⟨?_, ?_, reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, ?_, ?_,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, ?_, ?_,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, ?_, ?_,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, ?_, trivial⟩
    all_goals rw [ZesuExec.Fn.Rotate.reg_at hm _ (by decide)]
    · show (Sym.init 0 288 8).eval _ = _
      exact s288
    · show (Sym.init 0 296 8).eval _ = _
      exact s296
    · show (Sym.bin .add (.var 9) (.bin .mul (.var 29) (.var 27))).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 9 (by decide), ve 29 (by decide),
        ve 27 (by decide), r9, r29, r27, ip, w_mul, BitVec.add_zero]
      rw [Nat.mul_comm]
    · rfl
    · show (Sym.init 0 48 8).eval _ = _
      exact s48
    · show (Sym.init 0 408 8).eval _ = _
      exact s408
    · show (Sym.init 0 32 8).eval _ = _
      exact s32
    · show (Sym.init 0 208 8).eval _ = _
      exact s208
    · show (Sym.init 0 200 8).eval _ = _
      exact s200
  have hP' : I3.P m m' (vars16 fun j => if j = 12 then 0 else x j) .c050 := by
    obtain ⟨G1, Gp, Ch, G, hctx, hG, hCh, hI, hBB, hix⟩ := hP
    exact ⟨G1, Gp, Ch, G, Ch, G, hctx, hG.keep hst.2, hCh.keep hC, hI, hBB, hix, by show x 7 < x 8; omega,
      .inl h50, rfl, by show xK m x ≤ x 8 - x 7; omega, by show 0 < xK m x; omega,
      (bswapG_zero _ _ _).symm⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i3F_of (vars16 fun j => if j = 12 then 0 else x j) (vars16_tail _) hpre he hst.1 hlv hip hsl' hP' hR'
  · simp only [I3.bud, bF, bI0, psi]
    rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl' (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp)),
      rN_of (r := 7) (regsAre_get hR' (v := w (xK m x)) (by simp)),
      rN_of (r := 13) (regsAre_get hR' (v := w 0) (by simp)),
      rN_of r19, rN_of r29, rN_of r26, rN_of r22]
    have hu : ((w (x 7)).toNat != (w (x 8)).toNat) = true := by
      rw [w_toNat (by omega), w_toNat (by omega)]; simpa using Ne.symm h78
    simp only [hu, ↓reduceIte, w_toNat (show xla m x < 2 ^ 64 by omega),
      w_toNat (show pe m (x 1) (x 0) (x 2) < 2 ^ 64 by omega),
      w_toNat (show xbs m x < 2 ^ 64 by omega), w_toNat (show xK m x < 2 ^ 64 by omega),
      w_toNat (show xlb1 m x < 2 ^ 64 by omega), w_toNat (show xlb0 m x < 2 ^ 64 by omega)]
    have : (w 0).toNat = 0 := rfl
    omega

theorem B10553.leaf_4430_1 : LeafGoal B10553.plan B10553.plan.cuts[391]! (B10553.plan.leaves addr% B10553 + 0x4430)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have ve : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := hr
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r9, r18, r19, r22, r24, r25, r26, r27, r29, r30, -⟩ := q
  obtain ⟨hl26, hel, hK, hlt, h54, h6e, hbs6, hbsl, hB, hlbw, hlb0, hlb1, hlb2, hxe2, hiK, -, -⟩ :=
    p3b_b300 hpre hlv hip hP
  have s200 := slot_init (m := m) hsl (show (200, w (x 7)) ∈ _ by simp [I3.slots])
  have s208 := slot_init (m := m) hsl (show (208, w (x 8)) ∈ _ by simp [I3.slots])
  have s288 := slot_init (m := m) hsl (show (288, w (iK m (x 1) (x 0) (x 3) - 1)) ∈ _ by simp [ipSlots])
  have s408 := slot_init (m := m) hsl (show (408, w (x 6)) ∈ _ by simp [I3.slots])
  rw [hiK] at s288
  have c0 := hc _ List.mem_cons_self
  have c1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have c2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have c4 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  change (SBool.eq (.bin .sub (.var 26) (.var 22)) (.lit 0)).eval (envF cfg m mh) = true at c0
  change (SBool.ne (.init 0 208 8) (.init 0 200 8)).eval (envF cfg m mh) = true at c1
  change (SBool.geu (.init 0 288 8) (.bin .sub (.init 0 208 8) (.init 0 200 8))).eval (envF cfg m mh) = true at c2
  change (SBool.eq (.bin .srl (.bin .sub (.init 0 200 8) (.var 29)) (.lit 1)) (.lit 0)).eval (envF cfg m mh) = true
    at c3
  change (SBool.eq (.bin .srl (.bin .sub (.bin .sub (.init 0 208 8) (.var 29)) (.bin .sub (.init 0 200 8) (.var 29)))
    (.lit 1)) (.lit 0)).eval (envF cfg m mh) = true at c4
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, ve 26 (by decide),
    ve 22 (by decide), ve 29 (by decide), r26, r22, r29, s200, s208, s288, hlbw] at c0 c1 c2 c3 c4
  have h50 : x 5 = 0 := p3b_winj (beq_iff_eq.mp c0) (by omega) (by decide)
  have h78 : x 8 ≠ x 7 := fun h => by rw [h] at c1; simp at c1
  obtain ⟨h76, h8⟩ : x 7 = x 6 ∧ x 8 = min (x 6 + xK m x) (xe m x) := by
    rcases hB with h | h
    · exact h
    · exact absurd h.1.symm h78
  rw [w_sub (show x 7 ≤ x 8 by omega) (by omega), w_ult (by omega) (by omega)] at c2
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at c2
  rw [w_sub (show xbs m x ≤ x 7 by omega) (by omega), p3b_shr1 (by omega)] at c3
  have hsub : x 8 - xbs m x - (x 7 - xbs m x) = x 8 - x 7 := by omega
  rw [w_sub (show xbs m x ≤ x 8 by omega) (by omega), w_sub (show xbs m x ≤ x 7 by omega) (by omega),
    w_sub (show x 7 - xbs m x ≤ x 8 - xbs m x by omega) (by omega), p3b_shr1 (by omega), hsub] at c4
  have hc3 : (x 7 - xbs m x) / 2 = 0 := p3b_winj (beq_iff_eq.mp c3) (by omega) (by decide)
  have hc4 : (x 8 - x 7) / 2 = 0 := p3b_winj (beq_iff_eq.mp c4) (by omega) (by decide)
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .bf90) := by
    refine SlotsAre.append (slotsAre_keep hm (by decide) (by rfl) hsl.left) ?_
    simp only [I3.slots, SlotsAre]
    exact ⟨slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      frameU64_val hm (by decide) rfl (by omega) (ev_var hr (by simp [I3.regs]) (by decide)), trivial⟩
  have hR' : RegsAre m' [(9, ptr m + w 0), (10, ip m (xbs m x)), (11, w (x 8 - x 7)), (12, w (104 * x 8)),
      (13, w (x 8 - xbs m x)), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (22, w (xbs m x)), (24, w (x 9)),
      (25, pm m), (27, w 104), (30, w (x 6)), (31, w (x 7))] := by
    simp only [RegsAre]
    refine ⟨reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, ?_, ?_, ?_, ?_,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, ?_,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, ?_, ?_, trivial⟩
    all_goals rw [ZesuExec.Fn.Rotate.reg_at hm _ (by decide)]
    · show (Sym.bin .add (.var 9) (.bin .mul (.var 29) (.var 27))).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 9 (by decide), ve 29 (by decide),
        ve 27 (by decide), r9, r29, r27, ip, w_mul, BitVec.add_zero]
      rw [Nat.mul_comm]
    · show (Sym.bin .sub (.init 0 208 8) (.init 0 200 8)).eval _ = _
      simp only [Sym.eval_bin, BinOp.eval, s208, s200]
      exact w_sub (by omega) (by omega)
    · show (Sym.bin .mul (.init 0 208 8) (.var 27)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 27 (by decide), r27, s208, w_mul]
      rw [Nat.mul_comm]
    · show (Sym.bin .sub (.init 0 208 8) (.var 29)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 29 (by decide), r29, s208]
      exact w_sub (by omega) (by omega)
    · show (Sym.var 29).eval _ = _
      rw [Sym.eval_var, ve 29 (by decide), r29]
    · show (Sym.init 0 408 8).eval _ = _
      exact s408
    · show (Sym.init 0 200 8).eval _ = _
      exact s200
  have hP' : I3.P m m' (vars16 x) .bf90 := by
    obtain ⟨G1, Gp, Ch, G, hctx, hG, hCh, hI, hBB, hix⟩ := hP
    exact ⟨G1, Gp, Ch, G, Ch, G, hctx, hG.keep hst.2, hCh.keep hC, hI, hBB, hix, by show x 7 < x 8; omega,
      .inl h50, rfl, by show x 8 - x 7 < xK m x; omega,
      by show G = revG (revG G (xbs m x) (x 7 - xbs m x) ((x 7 - xbs m x) / 2)) (x 7) (x 8 - x 7) ((x 8 - x 7) / 2)
         rw [hc3, hc4, revG_zero, revG_zero]⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i3F_of (vars16 x) (vars16_tail _) hpre he hst.1 hlv hip hsl' hP' hR'
  · simp only [I3.bud, bF, bI0, psi]
    rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp)),
      rN_of (r := 22) (regsAre_get hR' (v := w (xbs m x)) (by simp)),
      rN_of (r := 11) (regsAre_get hR' (v := w (x 8 - x 7)) (by simp)),
      rN_of (r := 13) (regsAre_get hR' (v := w (x 8 - xbs m x)) (by simp)),
      rN_of r19, rN_of r29, rN_of r26, rN_of r22]
    have hu : ((w (x 7)).toNat != (w (x 8)).toNat) = true := by
      rw [w_toNat (by omega), w_toNat (by omega)]; simpa using Ne.symm h78
    simp only [hu, ↓reduceIte, Bool.false_eq_true, w_toNat (show xla m x < 2 ^ 64 by omega),
      w_toNat (show pe m (x 1) (x 0) (x 2) < 2 ^ 64 by omega),
      w_toNat (show xbs m x < 2 ^ 64 by omega), w_toNat (show x 8 - x 7 < 2 ^ 64 by omega),
      w_toNat (show x 8 - xbs m x < 2 ^ 64 by omega),
      w_toNat (show xlb1 m x < 2 ^ 64 by omega), w_toNat (show xlb0 m x < 2 ^ 64 by omega)]
    omega

theorem B10553.leaf_4430_2 : LeafGoal B10553.plan B10553.plan.cuts[391]! (B10553.plan.leaves addr% B10553 + 0x4430)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have ve : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := hr
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r9, r18, r19, r22, r24, r25, r26, r27, r29, r30, -⟩ := q
  obtain ⟨hl26, hel, hK, hlt, h54, h6e, hbs6, hbsl, hB, hlbw, hlb0, hlb1, hlb2, hxe2, hiK, -, -⟩ :=
    p3b_b300 hpre hlv hip hP
  have s200 := slot_init (m := m) hsl (show (200, w (x 7)) ∈ _ by simp [I3.slots])
  have s208 := slot_init (m := m) hsl (show (208, w (x 8)) ∈ _ by simp [I3.slots])
  have s288 := slot_init (m := m) hsl (show (288, w (iK m (x 1) (x 0) (x 3) - 1)) ∈ _ by simp [ipSlots])
  have s32 := slot_init (m := m) hsl (show (32, ip m (x 7)) ∈ _ by simp [I3.slots])
  have s408 := slot_init (m := m) hsl (show (408, w (x 6)) ∈ _ by simp [I3.slots])
  rw [hiK] at s288
  have c0 := hc _ List.mem_cons_self
  have c1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have c2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have c4 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  change (SBool.eq (.bin .sub (.var 26) (.var 22)) (.lit 0)).eval (envF cfg m mh) = true at c0
  change (SBool.ne (.init 0 208 8) (.init 0 200 8)).eval (envF cfg m mh) = true at c1
  change (SBool.geu (.init 0 288 8) (.bin .sub (.init 0 208 8) (.init 0 200 8))).eval (envF cfg m mh) = true at c2
  change (SBool.eq (.bin .srl (.bin .sub (.init 0 200 8) (.var 29)) (.lit 1)) (.lit 0)).eval (envF cfg m mh) = true
    at c3
  change (SBool.ne (.bin .srl (.bin .sub (.bin .sub (.init 0 208 8) (.var 29)) (.bin .sub (.init 0 200 8) (.var 29)))
    (.lit 1)) (.lit 0)).eval (envF cfg m mh) = true at c4
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, ve 26 (by decide),
    ve 22 (by decide), ve 29 (by decide), r26, r22, r29, s200, s208, s288, hlbw] at c0 c1 c2 c3 c4
  have h50 : x 5 = 0 := p3b_winj (beq_iff_eq.mp c0) (by omega) (by decide)
  have h78 : x 8 ≠ x 7 := fun h => by rw [h] at c1; simp at c1
  obtain ⟨h76, h8⟩ : x 7 = x 6 ∧ x 8 = min (x 6 + xK m x) (xe m x) := by
    rcases hB with h | h
    · exact h
    · exact absurd h.1.symm h78
  rw [w_sub (show x 7 ≤ x 8 by omega) (by omega), w_ult (by omega) (by omega)] at c2
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at c2
  rw [w_sub (show xbs m x ≤ x 7 by omega) (by omega), p3b_shr1 (by omega)] at c3
  have hsub : x 8 - xbs m x - (x 7 - xbs m x) = x 8 - x 7 := by omega
  rw [w_sub (show xbs m x ≤ x 8 by omega) (by omega), w_sub (show xbs m x ≤ x 7 by omega) (by omega),
    w_sub (show x 7 - xbs m x ≤ x 8 - xbs m x by omega) (by omega), p3b_shr1 (by omega), hsub,
    bne_iff_ne, ne_eq] at c4
  have hc3 : (x 7 - xbs m x) / 2 = 0 := p3b_winj (beq_iff_eq.mp c3) (by omega) (by decide)
  have hc4 : (x 8 - x 7) / 2 ≠ 0 := fun h => c4 (by rw [h])
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .bf54) := by
    refine SlotsAre.append (slotsAre_keep hm (by decide) (by rfl) hsl.left) ?_
    simp only [I3.slots, SlotsAre]
    exact ⟨slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      frameU64_val hm (by decide) rfl (by omega) (ev_var hr (by simp [I3.regs]) (by decide)), trivial⟩
  have hR' : RegsAre m' [(9, ptr m + w 0), (10, ip m (xbs m x)), (11, w (x 8 - x 7)), (12, w (104 * x 8)),
      (13, w (x 8 - xbs m x)), (14, w ((x 8 - x 7) / 2)), (15, w 0), (16, ip m (x 8 - 1 - 0)),
      (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (20, ip m (x 7)), (22, w (xbs m x)), (24, w (x 9)),
      (25, pm m), (27, w 104), (30, w (x 6)), (31, w (x 7))] := by
    simp only [RegsAre]
    refine ⟨reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, ?_, ?_,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, ?_, ?_, trivial⟩
    all_goals rw [ZesuExec.Fn.Rotate.reg_at hm _ (by decide)]
    · show (Sym.bin .add (.var 9) (.bin .mul (.var 29) (.var 27))).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 9 (by decide), ve 29 (by decide),
        ve 27 (by decide), r9, r29, r27, ip, w_mul, BitVec.add_zero]
      rw [Nat.mul_comm]
    · show (Sym.bin .sub (.init 0 208 8) (.init 0 200 8)).eval _ = _
      simp only [Sym.eval_bin, BinOp.eval, s208, s200]
      exact w_sub (by omega) (by omega)
    · show (Sym.bin .mul (.init 0 208 8) (.var 27)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 27 (by decide), r27, s208, w_mul]
      rw [Nat.mul_comm]
    · show (Sym.bin .sub (.init 0 208 8) (.var 29)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 29 (by decide), r29, s208]
      exact w_sub (by omega) (by omega)
    · show (Sym.bin .srl (.bin .sub (.bin .sub (.init 0 208 8) (.var 29)) (.bin .sub (.init 0 200 8) (.var 29)))
        (.lit 1)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, ve 29 (by decide), r29, s208, s200]
      rw [w_sub (show xbs m x ≤ x 8 by omega) (by omega), w_sub (show xbs m x ≤ x 7 by omega) (by omega),
        w_sub (show x 7 - xbs m x ≤ x 8 - xbs m x by omega) (by omega), p3b_shr1 (by omega), hsub]
    · rfl
    · show (Sym.bin .add (.var 25) (.bin .mul (.init 0 208 8) (.var 27))).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 25 (by decide), ve 27 (by decide), r25, r27, s208]
      rw [p3b_pm m (by omega) (by omega), Nat.sub_zero]
    · show (Sym.init 0 32 8).eval _ = _
      exact s32
    · show (Sym.var 29).eval _ = _
      rw [Sym.eval_var, ve 29 (by decide), r29]
    · show (Sym.init 0 408 8).eval _ = _
      exact s408
    · show (Sym.init 0 200 8).eval _ = _
      exact s200
  have hP' : I3.P m m' (vars16 fun j => if j = 12 then 0 else x j) .bf54 := by
    obtain ⟨G1, Gp, Ch, G, hctx, hG, hCh, hI, hBB, hix⟩ := hP
    exact ⟨G1, Gp, Ch, G, Ch, G, hctx, hG.keep hst.2, hCh.keep hC, hI, hBB, hix, by show x 7 < x 8; omega,
      .inl h50, rfl, by show x 8 - x 7 < xK m x; omega, by show 0 < (x 8 - x 7) / 2; omega,
      by show G = revG (revG G (xbs m x) (x 7 - xbs m x) ((x 7 - xbs m x) / 2)) (x 7) (x 8 - x 7) 0
         rw [hc3, revG_zero, revG_zero]⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i3F_of (vars16 fun j => if j = 12 then 0 else x j) (vars16_tail _) hpre he hst.1 hlv hip hsl' hP' hR'
  · simp only [I3.bud, bF, bI0, psi]
    rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp)),
      rN_of (r := 22) (regsAre_get hR' (v := w (xbs m x)) (by simp)),
      rN_of (r := 11) (regsAre_get hR' (v := w (x 8 - x 7)) (by simp)),
      rN_of (r := 13) (regsAre_get hR' (v := w (x 8 - xbs m x)) (by simp)),
      rN_of (r := 14) (regsAre_get hR' (v := w ((x 8 - x 7) / 2)) (by simp)),
      rN_of (r := 15) (regsAre_get hR' (v := w 0) (by simp)),
      rN_of r19, rN_of r29, rN_of r26, rN_of r22]
    have hu : ((w (x 7)).toNat != (w (x 8)).toNat) = true := by
      rw [w_toNat (by omega), w_toNat (by omega)]; simpa using Ne.symm h78
    simp only [hu, ↓reduceIte, Bool.false_eq_true, w_toNat (show xla m x < 2 ^ 64 by omega),
      w_toNat (show pe m (x 1) (x 0) (x 2) < 2 ^ 64 by omega),
      w_toNat (show xbs m x < 2 ^ 64 by omega), w_toNat (show x 8 - x 7 < 2 ^ 64 by omega),
      w_toNat (show x 8 - xbs m x < 2 ^ 64 by omega), w_toNat (show (x 8 - x 7) / 2 < 2 ^ 64 by omega),
      w_toNat (show xlb1 m x < 2 ^ 64 by omega), w_toNat (show xlb0 m x < 2 ^ 64 by omega)]
    have : (w 0).toNat = 0 := rfl
    omega

/-- `memcpy` of item `e` into the frame element at `off`: its precondition. -/
private theorem p3b_cpyPre {m mh : Machine} {off : Nat} (hoff : off + 104 ≤ 0xd5a8) (h : Pre cfg m)
    (hc : Common cfg m mh) {G : Nat → Nat → Byte} (hI : SliceIs cfg.E (len m) (ptr m) mh G)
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

/-- The cache across a comparator call. -/
private theorem p3b_cache_call {m mh m'' : Machine} (h : Pre cfg m) (hc : Common cfg m mh)
    (hp : BaLessThan.Post mh m'' ∧ Fn.Preserved mh m'') {Ch : Nat → Nat → Byte} (hC : CacheIs m mh Ch) :
    CacheIs m m'' Ch := by
  have hfr : BaLessThan.frame mh = low cfg m := by
    unfold BaLessThan.frame; rw [hc.2.1]; exact low_eq h
  exact cacheQ_call h (fun x hx => hp.1.2.1 x (by rw [hfr]; exact hx)) hC

theorem B10553.leaf_4430_4 : LeafGoal B10553.plan B10553.plan.cuts[391]! (B10553.plan.leaves addr% B10553 + 0x4430)[4]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have ve : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := hr
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r9, r18, r19, r22, r24, r25, r26, r27, r29, r30, -⟩ := q
  obtain ⟨hl26, hel, hK, hlt, h54, h6e, hbs6, hbsl, hB, hlbw, hlb0, hlb1, hlb2, hxe2, hiK, hna, hla⟩ :=
    p3b_b300 hpre hlv hip hP
  have hxn : xn m x = (xP m x).n := rfl
  have s200 := slot_init (m := m) hsl (show (200, w (x 7)) ∈ _ by simp [I3.slots])
  have s208 := slot_init (m := m) hsl (show (208, w (x 8)) ∈ _ by simp [I3.slots])
  have c0 := hc _ List.mem_cons_self
  have c1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  change (SBool.eq (.bin .sub (.var 26) (.var 22)) (.lit 0)).eval (envF cfg m mh) = true at c0
  change (SBool.eq (.init 0 208 8) (.init 0 200 8)).eval (envF cfg m mh) = true at c1
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, ve 26 (by decide),
    ve 22 (by decide), r26, r22, s200, s208, hlbw] at c0 c1
  have h50 : x 5 = 0 := p3b_winj (beq_iff_eq.mp c0) (by omega) (by decide)
  have h87 : x 8 = x 7 := by
    rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact p3b_winj (beq_iff_eq.mp c1) (by omega) (by omega)
    · exact h1.symm
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hsl1 : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b380) := by
    refine SlotsAre.append (slotsAre_keep hm (by decide) (by rfl) hsl.left) ?_
    simp only [I3.slots, SlotsAre]
    exact ⟨slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      frameU64_val hm (by decide) rfl (by omega) (ev_var hr (by simp [I3.regs]) (by decide)),
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      frameU64_val hm (by decide) rfl (by omega) (ev_var hr (by simp [I3.regs]) (by decide)),
      frameU64_val hm (by decide) rfl (by omega) (ev_var hr (by simp [I3.regs]) (by decide)),
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl, trivial⟩
  have hR1 : RegsAre m' (I3.regs m x .b380) := by
    simp only [I3.regs, RegsAre]
    refine ⟨reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, ?_, ?_,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, trivial⟩
    all_goals rw [ZesuExec.Fn.Rotate.reg_at hm _ (by decide)]
    · show (Sym.bin .mul (.var 29) (.var 27)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 29 (by decide), ve 27 (by decide), r29, r27, w_mul]
      rw [Nat.mul_comm]
    · show (Sym.bin .sub (.var 26) (.var 22)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 26 (by decide), ve 22 (by decide), r26, r22, hlbw]
  have g10 : m'.reg 10 = frame cfg m + w 54168 := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm 10]
    show (Sym.ptr 0 54168).eval _ = _
    simp [Sym.eval, envF, entryEnv, Env.base]
  have g11 : m'.reg 11 = ip m (x 9) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm 11]
    show (Sym.bin .add (.var 9) (.bin .mul (.var 24) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 9 (by decide), ve 24 (by decide),
      ve 27 (by decide), r9, r24, r27, ip, w_mul, BitVec.add_zero]
    rw [Nat.mul_comm]
  have g12 : m'.reg 12 = w 104 := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm 12]; rfl
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x44b0 := by rw [ZesuExec.Fn.Rotate.reg_at hm 1]; rfl
  obtain ⟨G1, Gp, Ch, G, hctx, hG, hCh, hI, hBB, hix⟩ := hP
  have hG' := hG.keep hst.2
  have hC' := hCh.keep hC
  have h9 : x 9 < len m := by omega
  exit_intro
  all_goals dsimp only
  · exact he
  · exact p3b_cpyPre (off := 54168) (by decide) hpre hst.1 hG' h9 g10 g11 g12
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals
    rename_i m'' hpost
    change ziskMemcpy m' = some m'' at hpost
    obtain ⟨hcom'', hI'', hV'', hfr, hsk, hrk⟩ :=
      cpy_fr (off := 54168) (e := x 9) (by decide) hpre hst.1 hpost hG' h9 g10 g11 g12
    have hpc'' : m''.pc.toNat = addr% B10553 + 0x44b0 := by
      rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
    have hS'' := hsk (by simp [ipSlots, ipPull, I3.slots, lvSlots]) hsl1
    have hR'' : RegsAre m'' (I3.regs m x .b380) := by
      have h1 := hR1
      simp only [I3.regs, RegsAre] at h1 ⊢
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ := h1
      exact ⟨(hrk _).trans a1, (hrk _).trans a2, (hrk _).trans a3, (hrk _).trans a4, (hrk _).trans a5,
        (hrk _).trans a6, (hrk _).trans a7, (hrk _).trans a8, (hrk _).trans a9, trivial⟩
  · exact hpc''
  · refine i3F_of (vars16 x) (vars16_tail _) hpre hpc'' hcom'' hlv hip hS'' ?_ hR''
    exact ⟨G1, Gp, Ch, G, hctx, hI'', hC'.keep fun e he o ho => by
        rw [cbase_add]
        exact hfr _ (by simp only [cfg_fs, cfgE] at *; omega) (.inl (by simp only [cfgE] at *; omega)),
      hI, hBB, hix, .inr h87.symm, hV''⟩
  · simp only [I3.bud, bF, bI0, psi, Callee.memcpy]
    rw [slS_of hS'' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      sN_of hS'' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hS'' (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hS'' (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hS'' (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      rN_of (r := 19) (regsAre_get hR'' (v := w (xla m x)) (by simp [I3.regs])),
      rN_of (r := 21) (regsAre_get hR'' (v := w (x 5)) (by simp [I3.regs])),
      rN_of r19, rN_of r29, rN_of r26, rN_of r22, h87]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, w_toNat (show xla m x < 2 ^ 64 by omega),
      w_toNat (show pe m (x 1) (x 0) (x 2) < 2 ^ 64 by omega),
      w_toNat (show xbs m x < 2 ^ 64 by omega), w_toNat (show x 5 < 2 ^ 64 by omega),
      w_toNat (show xlb1 m x < 2 ^ 64 by omega), w_toNat (show xlb0 m x < 2 ^ 64 by omega)]
    omega

theorem B10553.leaf_4430_5 : LeafGoal B10553.plan B10553.plan.cuts[391]! (B10553.plan.leaves addr% B10553 + 0x4430)[5]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have ve : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := hr
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r9, r18, r19, r22, r24, r25, r26, r27, r29, r30, -⟩ := q
  obtain ⟨hl26, hel, hK, hlt, h54, h6e, hbs6, hbsl, hB, hlbw, hlb0, hlb1, hlb2, hxe2, hiK, hna, hla⟩ :=
    p3b_b300 hpre hlv hip hP
  have hxn : xn m x = (xP m x).n := rfl
  have c0 := hc _ List.mem_cons_self
  change (SBool.ne (.bin .sub (.var 26) (.var 22)) (.lit 0)).eval (envF cfg m mh) = true at c0
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, ve 26 (by decide),
    ve 22 (by decide), r26, r22, hlbw] at c0
  have h50 : x 5 ≠ 0 := fun h => by rw [h] at c0; simp at c0
  have hxlb1 : xlb1 m x = xbs m x := by
    simp only [xlb1]; rw [if_neg (by omega)]
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b33c) := by
    refine SlotsAre.append (slotsAre_keep hm (by decide) (by rfl) hsl.left) ?_
    simp only [I3.slots, SlotsAre]
    exact ⟨slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      frameU64_val hm (by decide) rfl (by omega) (ev_var hr (by simp [I3.regs]) (by decide)),
      frameU64_val hm (by decide) rfl (by omega) (ev_var hr (by simp [I3.regs]) (by decide)),
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl, trivial⟩
  have hR' : RegsAre m' (I3.regs m x .b33c) := by
    simp only [I3.regs, RegsAre]
    refine ⟨reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, ?_, ?_,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, ?_,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, trivial⟩
    all_goals rw [ZesuExec.Fn.Rotate.reg_at hm _ (by decide)]
    · show (Sym.bin .mul (.var 29) (.var 27)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 29 (by decide), ve 27 (by decide), r29, r27, w_mul]
      rw [Nat.mul_comm]
    · show (Sym.bin .sub (.var 26) (.var 22)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 26 (by decide), ve 22 (by decide), r26, r22, hlbw]
    · show (Sym.bin .mul (.var 24) (.var 27)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 24 (by decide), ve 27 (by decide), r24, r27, w_mul]
      rw [Nat.mul_comm]
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x446c := by rw [ZesuExec.Fn.Rotate.reg_at hm 1]; rfl
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (xbs m x - 1)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm 10]
    show (Sym.bin .add (.var 25) (.bin .mul (.var 26) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 25 (by decide), ve 26 (by decide),
      ve 27 (by decide), r25, r26, r27]
    rw [hxlb1, p3b_pm m (by omega) (by omega), cfgE]
  have g11 : m'.reg 11 = ptr m + w (cfg.E * x 9) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm 11]
    show (Sym.bin .add (.var 9) (.bin .mul (.var 24) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, ve 9 (by decide), ve 24 (by decide),
      ve 27 (by decide), r9, r24, r27, w_mul, BitVec.add_zero, cfgE]
    rw [Nat.mul_comm]
  obtain ⟨G1, Gp, Ch, G, hctx, hG, hCh, hI, hBB, hix⟩ := hP
  have hG' := hG.keep hst.2
  have hC' := hCh.keep hC
  have e1lt : xbs m x - 1 < len m := by omega
  have e0lt : x 9 < len m := by omega
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hG' e1lt e0lt (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := call_post hpre hst.1 hG' e1lt e0lt g10 g11 hpost
  · rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · refine i3F_of (vars16 x) (vars16_tail x) hpre
      (by rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
      hq'.1 hlv hip (slotsW_call hpre hst.1 hpost hsl' rfl) ?_ (regsW_call hq'.2.2.2.2 rfl hR')
    exact ⟨G1, Gp, Ch, G, hctx, hq'.2.1, p3b_cache_call hpre hst.1 hpost hC', hI, hBB, hix,
      by show 0 < x 5; omega, hq'.2.2.1⟩
  · have hsl'' := slotsW_call hpre hst.1 hpost hsl' rfl
    have hR'' := regsW_call hq'.2.2.2.2 rfl hR'
    simp only [I3.bud, bF, bI0, psi, ltC, BaLessThan.bound]
    rw [slS_of hsl'' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      sN_of hsl'' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl'' (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl'' (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      rN_of (r := 19) (regsAre_get hR'' (v := w (xla m x)) (by simp [I3.regs])),
      rN_of (r := 26) (regsAre_get hR'' (v := w (xlb1 m x)) (by simp [I3.regs])),
      rN_of (r := 21) (regsAre_get hR'' (v := w (x 5)) (by simp [I3.regs])),
      rN_of r19, rN_of r29, rN_of r26, rN_of r22, hxlb1]
    simp only [w_toNat (show xla m x < 2 ^ 64 by omega),
      w_toNat (show pe m (x 1) (x 0) (x 2) < 2 ^ 64 by omega),
      w_toNat (show xbs m x < 2 ^ 64 by omega), w_toNat (show x 5 < 2 ^ 64 by omega),
      w_toNat (show xlb0 m x < 2 ^ 64 by omega)]
    omega

end ZesuExec.Fn.SortBlock.C10553
