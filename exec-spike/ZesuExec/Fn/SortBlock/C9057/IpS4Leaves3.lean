import ZesuExec.Fn.SortBlock.C9057.IpS4Leaves2

/-!
# `sort.block.block__anon_9057`: segment 4's leaves, the rotation's joins (S33)

`B9057+0x6f28` (`rj`, the second reversal done) into the third reversal `B9057+0x6f78` or, when it is
empty, straight to `B9057+0x70d8` (`rd`); both runs write no memory (`lvStepNil`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe neg)
open ZesuExec.Fn.SortBlock.C9057.S4

set_option maxRecDepth 8000

/-- The witness with variable 12 set to `v`. -/
def set12 (x : Vars) (v : Nat) : Vars := vars13 (fun i => if i = 12 then v else x i)

theorem set12_ne {x : Vars} {v i : Nat} (hi : i < 12) : set12 x v i = x i := by
  simp only [set12, vars13, if_pos (show i < 13 by omega), if_neg (show i ≠ 12 by omega)]

theorem set12_12 (x : Vars) (v : Nat) : set12 x v 12 = v := by simp [set12, vars13]

/-- `&items[e − 1] + 12` as the third reversal's set-up computes it. -/
theorem ip_e12 {m : Machine} {e : Nat} (h1 : 1 ≤ e) (he : 32 * e < 2 ^ 64) :
    pmk m 12 + (w (32 * e) - w (8 * e)) = ip m (e - 1) + w 12 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [wsub (by omega) he, show 32 * (e' + 1) - 8 * (e' + 1) = 24 * e' + 24 by omega, Nat.add_sub_cancel,
    ← C10553.w_add]
  simp only [pmk, ip]
  have h : w (2 ^ 64 - 12) + w 24 = w 12 := by decide
  rw [show ptr m + w (2 ^ 64 - 12) + (w (24 * e') + w 24) = ptr m + w (24 * e') + (w (2 ^ 64 - 12) + w 24) by
    ac_rfl, h]

theorem s4_srl1 {x : Nat} (hx : x < 2 ^ 64) : w x >>> ((BitVec.ofNat 64 1).toNat % 64) = w (x / 2) := by
  rw [show (BitVec.ofNat 64 1).toNat % 64 = 1 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, w, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hx]
  have : x / 2 ^ 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  rw [Nat.mod_eq_of_lt (by simpa using this)]

theorem w_eq0 {k : Nat} (hk : k < 2 ^ 64) (h : (w k == 0#64) = true) : k = 0 := by
  have := congrArg BitVec.toNat (beq_iff_eq.mp h)
  simp only [w, BitVec.toNat_ofNat] at this; simpa [Nat.mod_eq_of_lt hk] using this

theorem w_bne0 {k : Nat} (h : (w k != 0#64) = true) : k ≠ 0 := by
  rintro rfl; simp at h

/-- A run that writes no memory keeps the slot words. -/
theorem sN4_same {m mh m' : Machine} (hall : ∀ a, m'.mem a = mh.mem a) (o : Nat) : sN4 o m m' = sN4 o m mh := by
  simp only [sN4, MergeInPlace.u64, hall]

theorem bI0_same {m mh m' : Machine} (hall : ∀ a, m'.mem a = mh.mem a) : bI0 m m' = bI0 m mh := by
  simp only [bI0, slS, MergeInPlace.u64, hall]

set_option maxHeartbeats 400000 in
theorem B9057.leaf_6f28_0 : LeafGoal B9057.plan B9057.plan.cuts[357]! (B9057.plan.leaves addr% B9057 + 0x6f28)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨h78, h8l, hb6, h67, -⟩ := s4_step_bounds hP hlv hip.2.2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hbb, hix, h78', hlb, hCh, hK, hG⟩ := hP
  have hc0 := hc _ List.mem_cons_self
  have s344 := lvSlot hsl (off := 344) (v := w (x 8 - ybs m x)) (by simp [S4.slots, s4RT])
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval] at hc0
  rw [show S4.rj.env m mh = envF cfg m mh from rfl, s344, show (1#64) = BitVec.ofNat 64 1 from rfl,
    s4_srl1 (show x 8 - ybs m x < 2 ^ 64 by omega)] at hc0
  have hq : (x 8 - ybs m x) / 2 = 0 := w_eq0 (by omega) hc0
  refine ⟨by simp, by simp only [S4.bud, bRd]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hcom' := (lvStepF hpre hcom hm' hso ⟨rfl, rfl, rfl, rfl⟩).1
  have hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := fun j _ => hall _
  exit_intro
  all_goals dsimp only
  · exact he
  · have u : ∀ i, i < 12 → set12 x 0 i = x i := fun i hi => set12_ne hi
    have hsl' := slots_frame hk (by simp [S4.slots, s4RS, s4RT, ip3S, i1B, Lv.slots, lvBase, ipPull,
      IpH9.slots]) hsl
    have eS : S4.slots m (set12 x 0) S4.rd = S4.slots m x S4.rj := by
      simp only [S4.slots, s4RS, s4RT, IpH9.slots, ye, yK, yla, yll, ybs, yP, u 0 (by decide), u 1 (by decide),
        u 2 (by decide), u 3 (by decide), u 4 (by decide), u 6 (by decide),
        u 7 (by decide), u 8 (by decide), u 9 (by decide)]
    refine s4F_of (set12 x 0) (vars13_tail _) hpre he hcom' ?_ ?_ ?_ ?_ trivial
    · rw [u 0 (by decide), u 1 (by decide)]; exact hlv
    · rw [u 0 (by decide), u 1 (by decide), u 2 (by decide), u 3 (by decide)]; exact hip
    · rw [eS, u 0 (by decide), u 1 (by decide), u 3 (by decide)]; exact hsl'
    · simp only [S4.P, YStep, yR2, yR1, ybs, yK, yP, yn, u 0 (by decide), u 1 (by decide),
        u 2 (by decide), u 3 (by decide), u 4 (by decide), u 5 (by decide), u 6 (by decide),
        u 7 (by decide), u 8 (by decide), u 9 (by decide)]
      refine ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs.keep fun e he o ho => hall _, cache_frame hk hch, hri, hbb, hix,
        h78', hlb, hCh, hK, ?_⟩
      have hq' : (x 8 - ybs m x) / 2 = 0 := hq
      simp only [ybs, yP] at hq'
      rw [hq', revG_zero]; exact hG
  · simp only [S4.bud, bRd, bF9, bI0_same hall, sN4_same hall]; omega
set_option maxHeartbeats 400000 in
theorem B9057.leaf_6f28_1 : LeafGoal B9057.plan B9057.plan.cuts[357]! (B9057.plan.leaves addr% B9057 + 0x6f28)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨h78, h8l, hb6, h67, -⟩ := s4_step_bounds hP hlv hip.2.2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hbb, hix, h78', hlb, hCh, hK, hG⟩ := hP
  have hc0 := hc _ List.mem_cons_self
  have s344 := lvSlot hsl (off := 344) (v := w (x 8 - ybs m x)) (by simp [S4.slots, s4RT])
  have s384 := lvSlot hsl (off := 384) (v := ip m (ybs m x)) (by simp [S4.slots, s4RT])
  have s224 := lvSlot hsl (off := 224) (v := pmk m 12) (by simp [ip3S, i1B, Lv.slots, lvBase])
  have s368 := lvSlot hsl (off := 368) (v := w (32 * x 8)) (by simp [S4.slots, s4RT])
  have s376 := lvSlot hsl (off := 376) (v := w (8 * x 8)) (by simp [S4.slots, s4RT])
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval] at hc0
  rw [show S4.rj.env m mh = envF cfg m mh from rfl, s344, show (1#64) = BitVec.ofNat 64 1 from rfl,
    s4_srl1 (show x 8 - ybs m x < 2 ^ 64 by omega)] at hc0
  have hq : (x 8 - ybs m x) / 2 ≠ 0 := w_bne0 hc0
  refine ⟨by simp, by simp only [S4.bud, bRd]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hcom' := (lvStepF hpre hcom hm' hso ⟨rfl, rfl, rfl, rfl⟩).1
  have hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := fun j _ => hall _
  have g10 : m'.reg (Fin.ofNat 32 10) = ip m (ybs m x) := by
    rw [Rotate.reg_at hm' 10]; exact s384
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (x 8 - 1 - 0) + w 12 := by
    rw [Rotate.reg_at hm' 12]
    show (Sym.init 0 224 8).eval (envF cfg m mh) + ((Sym.init 0 368 8).eval (envF cfg m mh) -
      (Sym.init 0 376 8).eval (envF cfg m mh)) = _
    rw [s224, s368, s376, ip_e12 (by omega) (by omega), Nat.sub_zero]
  have g14 : m'.reg (Fin.ofNat 32 14) = w ((x 8 - ybs m x) / 2 - 0) := by
    rw [Rotate.reg_at hm' 14]
    show (Sym.init 0 344 8).eval (envF cfg m mh) >>> ((BitVec.ofNat 64 1).toNat % 64) = _
    rw [s344, s4_srl1 (by omega), Nat.sub_zero]
  have g15 : m'.reg (Fin.ofNat 32 15) = w 0 := by rw [Rotate.reg_at hm' 15]; rfl
  exit_intro
  all_goals dsimp only
  · exact he
  · have u : ∀ i, i < 12 → set12 x 0 i = x i := fun i hi => set12_ne hi
    have hsl' := slots_frame hk (by simp [S4.slots, s4RS, s4RT, ip3S, i1B, Lv.slots, lvBase, ipPull,
      IpH9.slots]) hsl
    have eS : S4.slots m (set12 x 0) S4.r3 = S4.slots m x S4.rj := by
      simp only [S4.slots, s4RS, s4RT, IpH9.slots, ye, yK, yla, yll, ybs, yP, u 0 (by decide), u 1 (by decide),
        u 2 (by decide), u 3 (by decide), u 4 (by decide), u 6 (by decide),
        u 7 (by decide), u 8 (by decide), u 9 (by decide)]
    refine s4F_of (set12 x 0) (vars13_tail _) hpre he hcom' ?_ ?_ ?_ ?_ ?_
    · rw [u 0 (by decide), u 1 (by decide)]; exact hlv
    · rw [u 0 (by decide), u 1 (by decide), u 2 (by decide), u 3 (by decide)]; exact hip
    · rw [eS, u 0 (by decide), u 1 (by decide), u 3 (by decide)]; exact hsl'
    · simp only [S4.P, YStep, yR2, yR1, ybs, yK, yP, yn, u 0 (by decide), u 1 (by decide),
        u 2 (by decide), u 3 (by decide), u 4 (by decide), u 5 (by decide), u 6 (by decide),
        u 7 (by decide), u 8 (by decide), u 9 (by decide), set12_12]
      refine ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs.keep fun e he o ho => hall _, cache_frame hk hch, hri, hbb, hix,
        h78', hlb, hCh, hK, ?_, ?_⟩
      · exact (by omega : 0 < (x 8 - ybs m x) / 2)
      · rw [revG_zero]; exact hG
    · simp only [S4.regs, RegsAre, ybs, yP, u 0 (by decide), u 1 (by decide), u 2 (by decide),
        u 3 (by decide), u 4 (by decide), u 6 (by decide), u 8 (by decide), u 9 (by decide), set12_12]
      exact ⟨g10, g12, g14, g15, trivial⟩
  · simp only [S4.bud, bRd, bF9, bI0_same hall, sN4_same hall]
    unfold rN4; rw [g14]
    have hv : sN4 344 m mh = x 8 - ybs m x := s4sN hsl (by simp [S4.slots, s4RT]) (by omega)
    rw [hv]; simp only [w, BitVec.toNat_ofNat]; omega

end ZesuExec.Fn.SortBlock.C9057
