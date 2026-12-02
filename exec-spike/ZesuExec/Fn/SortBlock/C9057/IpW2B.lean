import ZesuExec.Fn.SortBlock.C9057.IpW2A

/-!
# `sort.block.block__anon_9057`: `lastB`'s comparator returned, into the drop (S33 wave 2, W2)

`B9057+0x5664` → `B9057+0x56b8`: `items[indexA]` copied to the frame's temporary (`+12856`),
`s6 = lastB.start`; the drop is taken because `lt(lastB.last, items[indexA])` is false
(`5664_0`) or `blockB` is empty (`5664_2`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe pnn pfl w_ult)
open ZesuExec.Fn.SortBlock.C9057.S2

set_option maxRecDepth 8000

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

namespace W2

/-- The comparator's result masked: `res b & 1 = 0` iff `b` is false. -/
theorem res_and1 (b : Bool) : (AeLessThan.res b &&& 1#64 == 0#64) = !b := by
  cases b <;> decide

/-- A slot with the same value before and after. -/
theorem sNeq {m mh m' : Machine} {L : List (Nat × Word)} (h1 : SlotsAre m' (frame cfg m) L)
    (h2 : SlotsAre mh (frame cfg m) L) {o : Nat} {v : Word} (hin : (o, v) ∈ L) : sN2 o m m' = sN2 o m mh := by
  unfold sN2; rw [MergeInPlace.u64_frame (SlotsAre.get h1 hin), MergeInPlace.u64_frame (SlotsAre.get h2 hin)]

end W2

set_option maxHeartbeats 400000 in
/-- `B9057+0x5664` → `B9057+0x56b8`, given the drop's condition: the run's common part. -/
theorem W2.ebc_f10 {m mh m' : Machine} {x : Vars} {lS : SState}
    (hpre : Pre cfg m) (hcom : Common cfg m mh) (hlv : LvOk m (x 0) (x 1))
    (hip : IpOk9 m (x 0) (x 1) (x 3) (x 2)) (hsl : SlotsAre mh (frame cfg m) (s2Base m x ++ S2.slots m x .ebc))
    (hP : S2.P m mh x .ebc) (hr : RegsAre mh (S2.regs m x .ebc))
    (hD : ∀ G : Nat → Nat → Byte, mh.reg 10 = AeLessThan.res (lt2 G (ybs m x - 1) (x 9)) →
      DropCond cfg.E cfg.key (s2P m x) G (x 4) (x 5) (x 6) (x 9) (x 7) (x 8))
    (hm : Match (S2.envIx ixRet m mh) lS m')
    (hso : SameOutside (InWritable (S2.envIx ixRet m mh) (S2.SIx (.bin .sub (.var 22) (.var 21)))) mh m')
    (hreg : lS.regions.length = 2) (hnc : noCover lS.mem 0 (savedOffs cfg) = true)
    (h2 : lS.reg 2 = .ptr 0 0) (h8 : lS.reg 8 = .ptr 0 cfg.fs)
    (hkeep : ∀ i ∈ [9, 18, 19, 20, 23, 24, 25, 26], lS.reg i = .var i)
    (h21 : lS.reg 21 = .ptr 1 0) (h22 : lS.reg 22 = .var 20)
    (h27 : lS.reg 27 = .bin .sub (.ptr 1 0) (.bin .sub (.var 22) (.var 21)))
    (hsk : ((s2Base m x ++ S2.slots m x .f10).all fun p => lvKeepB lS.mem p.1) = true)
    (hck : (lS.mem.all fun x => x.r != 0 || decide (x.off + x.n ≤ 392) || decide (12680 ≤ x.off)) = true)
    (t0 : C10553.slotR 0 12856 lS.mem = .val (.init 1 0 8))
    (t1 : C10553.slotR 0 12864 lS.mem = .val (.init 1 8 8))
    (t2 : C10553.slotR 0 12872 lS.mem = .val (.init 1 16 8)) :
    S2.P m m' x .f10 ∧ RegsAre m' (S2.regs m x .f10) ∧ SlotsAre m' (frame cfg m) (s2Base m x ++ S2.slots m x .f10) ∧
      Common cfg m m' ∧ (∀ r ∈ [9, 25], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r)) := by
  obtain ⟨G1, Gp, Ch, G, hctx, hs, hC, hR, hB, h8e, hix, h5, hres⟩ := hP
  obtain ⟨hel, hl28, h6e, h78, -, hlabs, hbs6, h54, hala⟩ := s2roll_nums hpre hlv hip hctx hR hB h8e
  obtain ⟨-, hamA, hmAe, hna, -⟩ := s2_pair hctx
  have hix' : x 9 < yn m x := hix
  have hr' := hr
  simp only [S2.regs, s2RollR, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r9, r20, r21, r22, r18, r19, r23, r24, r25, r26, r27, -⟩ := hr'
  have hm2 : Match (W2.fE m mh [(mh.reg 27 + ixRet mh, 24)]) lS m' := hm
  have hst := W2.ixRun hpre hcom hm hso (by omega) hnc h2 h8
  have hoff : ixRet mh = w (24 * x 9) := by
    simp only [ixRet]
    rw [show (22 : Fin 32) = Fin.ofNat 32 22 from rfl, show (21 : Fin 32) = Fin.ofNat 32 21 from rfl, r21, r22]
    apply BitVec.eq_of_toNat_eq
    simp only [w, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hb1 : mh.reg 27 + ixRet mh = ip m (x 9) := by
    rw [show (27 : Fin 32) = Fin.ofNat 32 27 from rfl, r27, hoff]
  have kp : ∀ i ∈ [9, 18, 19, 20, 23, 24, 25, 26], m'.reg (Fin.ofNat 32 i) = mh.reg (Fin.ofNat 32 i) := by
    intro i hi
    have h32 : i < 32 := by simp at hi; omega
    rw [ZesuExec.Fn.Rotate.reg_at hm i h32, hkeep i hi]; rfl
  have g21 : m'.reg (Fin.ofNat 32 21) = ip m (x 9) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 21 (by decide), h21]
    simp only [Sym.eval_ptr, S2.envIx, entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
    rw [← hb1]; exact BitVec.add_zero _
  have g22 : m'.reg (Fin.ofNat 32 22) = w (ylb0 m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 22 (by decide), h22]; exact r20
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 27 (by decide), h27]
    simp only [Sym.eval_bin, Sym.eval_ptr, Sym.eval_var, BinOp.eval, S2.envIx, entryEnv, Env.base,
      List.getD_cons_succ, List.getD_cons_zero]
    rw [show (BitVec.ofInt 64 0 : Word) = 0 from rfl, show mh.reg (Fin.ofNat 32 22) - mh.reg (Fin.ofNat 32 21) =
      ixRet mh from rfl]
    have r27' : mh.reg 27 = ptr m := r27
    rw [← r27']; bv_omega
  have hsl' : SlotsAre m' (frame cfg m) (s2Base m x ++ S2.slots m x .f10) := W2.slotsKeep hm2 (by omega) hsk hsl
  refine ⟨⟨G1, Gp, Ch, G, hctx, hs.keep hst.2, W2.cacheKeep hpre hcom hm2 (by omega) hck hC, hR, hB, h8e, hix,
      hD G hres,
      W2.tmpOf hm2 (by omega) hb1 (by omega) hs t0 t1 t2⟩, ?_, hsl', hst.1, ?_⟩
  · simp only [S2.regs, s2RollR, RegsAre, List.cons_append, List.nil_append]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at kp
    obtain ⟨k9, k18, k19, k20, k23, k24, k25, k26⟩ := kp
    exact ⟨k9.trans r9, k20.trans r20, g21, g22, k18.trans r18, k19.trans r19, k23.trans r23,
      k24.trans r24, k25.trans r25, k26.trans r26, g27, trivial⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact kp 9 (by simp)
    · exact kp 25 (by simp)

/-! ## `B9057+0x5664` → `B9057+0x56b8` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5664_0 : LeafGoal B9057.plan B9057.plan.cuts[333]! (B9057.plan.leaves addr% B9057 + 0x5664)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  have h5 : 0 < x 5 := by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hP; exact h
  have c0 := hc _ List.mem_cons_self
  simp only [S2.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at c0
  have c0' : (mh.reg 10 &&& 1#64 == 0#64) = true := c0
  have hD : ∀ G : Nat → Nat → Byte, mh.reg 10 = AeLessThan.res (lt2 G (ybs m x - 1) (x 9)) →
      DropCond cfg.E cfg.key (s2P m x) G (x 4) (x 5) (x 6) (x 9) (x 7) (x 8) := fun G h10 => by
    rw [h10, W2.res_and1] at c0'
    exact .inl ⟨h5, by simpa using c0'⟩
  have hS := lvSlS hsl (by simp [s2Base, ip3S, i1B]) hlv (lvLen hpre)
  refine ⟨by simp, by simp only [S2.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.env] at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hP', hR', hsl', hcom', hk⟩ := W2.ebc_f10 hpre hcom hlv hip hsl hP hr hD hm' hso rfl (by decide)
    rfl rfl (by decide) rfl rfl rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  have hS' := lvSlS hsl' (by simp [s2Base, ip3S, i1B]) hlv (lvLen hpre)
  have k9 : rN2 9 m' = rN2 9 mh := by unfold rN2; rw [hk 9 (by simp)]
  have k25 : rN2 25 m' = rN2 25 mh := by unfold rN2; rw [hk 25 (by simp)]
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s2F_of (ph := .f10) (s2vars x) (s2vars_tail x) hpre he hcom' hlv hip hsl' hP' hR'
  · simp only [S2.bud, bF2, bI0]
    rw [hS, hS', k9, k25, W2.sNeq hsl' hsl (o := 184) (v := w (ye m x)) (by simp [s2Base]),
      W2.sNeq hsl' hsl (o := 328) (v := w (yla m x)) (by simp [S2.slots, s2Head]),
      W2.sNeq hsl' hsl (o := 264) (v := w (x 7)) (by simp [S2.slots, s2Loop]),
      W2.sNeq hsl' hsl (o := 272) (v := w (x 8)) (by simp [S2.slots, s2Loop])]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5664_2 : LeafGoal B9057.plan B9057.plan.cuts[333]! (B9057.plan.leaves addr% B9057 + 0x5664)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  have s264 : (Sym.init 0 264 8).eval (S2.envIx ixRet m mh) = w (x 7) :=
    W2.slotRd hsl (by simp [S2.slots, s2Loop])
  have s272 : (Sym.init 0 272 8).eval (S2.envIx ixRet m mh) = w (x 8) :=
    W2.slotRd hsl (by simp [S2.slots, s2Loop])
  have hP0 := hP
  obtain ⟨G1, Gp, Ch, G, hctx, hs, hC, hR, hB, h8e, -⟩ := hP0
  obtain ⟨hel, hl28, h6e, h78, -, -⟩ := s2roll_nums hpre hlv hip hctx hR hB h8e
  have b8 : x 8 ≤ ye m x := h8e
  have c1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [S2.env, SBool.eval, beq_iff_eq, s264, s272] at c1
  have e78 : x 8 = x 7 := W2.winj c1 (by omega) (by omega)
  have hD : ∀ G : Nat → Nat → Byte, mh.reg 10 = AeLessThan.res (lt2 G (ybs m x - 1) (x 9)) →
      DropCond cfg.E cfg.key (s2P m x) G (x 4) (x 5) (x 6) (x 9) (x 7) (x 8) := fun _ _ => .inr e78.symm
  have hS := lvSlS hsl (by simp [s2Base, ip3S, i1B]) hlv (lvLen hpre)
  refine ⟨by simp, by simp only [S2.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.env] at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hP', hR', hsl', hcom', hk⟩ := W2.ebc_f10 hpre hcom hlv hip hsl hP hr hD hm' hso rfl (by decide)
    rfl rfl (by decide) rfl rfl rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  have hS' := lvSlS hsl' (by simp [s2Base, ip3S, i1B]) hlv (lvLen hpre)
  have k9 : rN2 9 m' = rN2 9 mh := by unfold rN2; rw [hk 9 (by simp)]
  have k25 : rN2 25 m' = rN2 25 mh := by unfold rN2; rw [hk 25 (by simp)]
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s2F_of (ph := .f10) (s2vars x) (s2vars_tail x) hpre he hcom' hlv hip hsl' hP' hR'
  · simp only [S2.bud, bF2, bI0]
    rw [hS, hS', k9, k25, W2.sNeq hsl' hsl (o := 184) (v := w (ye m x)) (by simp [s2Base]),
      W2.sNeq hsl' hsl (o := 328) (v := w (yla m x)) (by simp [S2.slots, s2Head]),
      W2.sNeq hsl' hsl (o := 264) (v := w (x 7)) (by simp [S2.slots, s2Loop]),
      W2.sNeq hsl' hsl (o := 272) (v := w (x 8)) (by simp [S2.slots, s2Loop])]
    omega

end ZesuExec.Fn.SortBlock.C9057
