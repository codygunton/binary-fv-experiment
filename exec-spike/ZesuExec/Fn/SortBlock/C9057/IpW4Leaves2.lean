import ZesuExec.Fn.SortBlock.C9057.IpW4Leaves1

/-!
# `sort.block.block__anon_9057`: the final merge's choice (S33 wave 2, W4)

The six leaves of `f0` (`B9057+0x7390`, nothing merged yet; `C10553.fin_start`):

* `lastA > 512`, `buffer2` nonempty: `mergeInternal` starts (`B9057+0x752c`, or `B9057+0x75e4` when no
  `B` element is left; slots 368/384 (and 376) stored);
* `lastA > 512`, `buffer2` empty: the `mergeInPlace` call, infeasible by arithmetic (`lastA` lies in
  `buffer2` when it exceeds the cache: `b2s + ll ≤ b2e`);
* `lastA ≤ 512`: `mergeExternal`'s loop (`B9057+0x73cc`), or its end (`B9057+0x496c`) when `lastA` or
  `B` is empty.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy MergeOf)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe neg cpyG)
open ZesuExec.Fn.SortBlock.C9057.S4 ZesuExec.Fn.SortBlock.C9057.W4

set_option maxRecDepth 8000

namespace W4

/-- The witness with `x 10 = x 11 = 0` (nothing merged). -/
def zx (x : Vars) : Vars := vars13 (fun i => if i = 10 then 0 else if i = 11 then 0 else x i)

theorem zx_tail (x : Vars) : ∀ j, 13 ≤ j → zx x j = 0 := vars13_tail _

theorem w_shl {a k : Nat} (hk : k < 64) (h : 2 ^ k * a < 2 ^ 64) :
    w a <<< ((BitVec.ofNat 64 k).toNat % 64) = w (2 ^ k * a) := by
  rw [show (BitVec.ofNat 64 k).toNat % 64 = k by simp only [BitVec.toNat_ofNat]; omega]
  apply BitVec.eq_of_toNat_eq
  have ha : a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left a (Nat.two_pow_pos k)) h
  simp only [BitVec.toNat_shiftLeft, w, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt h, Nat.mul_comm]

/-- The level's floor on two machines whose slots both list slot 112. -/
theorem bI0_keep2 {m mh m' : Machine} {g D s : Nat} {L L' : List (Nat × Word)}
    (hs : SlotsAre mh (frame cfg m) (ip3S m g D s ++ L)) (hs' : SlotsAre m' (frame cfg m) (ip3S m g D s ++ L')) :
    bI0 m m' = bI0 m mh := by
  have e : sN4 112 m m' = sN4 112 m mh := by
    unfold sN4
    rw [MergeInPlace.u64_frame (hs'.get (off := 112) (v := w (lS m D g)) (by simp [ip3S, i1B])),
      MergeInPlace.u64_frame (hs.get (off := 112) (v := w (lS m D g)) (by simp [ip3S, i1B]))]
  simp only [sN4] at e
  simp only [bI0, slS, e]

end W4

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7390_0 : LeafGoal B9057.plan B9057.plan.cuts[361]! (B9057.plan.leaves addr% B9057 + 0x7390)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r13, r15, r18, r26, r27, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  have hc2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc0 hc2
  rw [show (S4.f0.env m mh).vars 26 = mh.reg (Fin.ofNat 32 26) from rfl, r26,
    show (513#64 : Word) = w 513 from rfl, C10553.w_ult (by omega) (by omega)] at hc0
  rw [show (S4.f0.env m mh).vars 13 = mh.reg (Fin.ofNat 32 13) from rfl,
    show (S4.f0.env m mh).vars 15 = mh.reg (Fin.ofNat 32 15) from rfl, r13, r15] at hc2
  have h5 : 512 < yll m x := by simp at hc0; omega
  have hY : yla m x + yll m x ≠ ye m x := fun h => by rw [h] at hc2; simp at hc2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hix, rfl, rfl⟩ := hP
  have hfs := C10553.fin_start hri hix
  refine ⟨by simp, by simp only [S4.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hik⟩ := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hk0 := lvSlotsKeep hm' (by decide) (by rfl) hsl
  have f376 := lvU64Val hm' (by decide) (off := 376) rfl (by decide) ((Sym.eval_var _ _).trans r26)
  have f368 := lvU64Val hm' (by decide) (off := 368) rfl (by decide)
    (v := w (32 * yla m x)) (by
      show (mh.reg (Fin.ofNat 32 18)) <<< ((BitVec.ofNat 64 5).toNat % 64) = _
      rw [r18]; exact W4.w_shl (k := 5) (by decide) (by omega))
  have f384 := lvU64Val hm' (by decide) (off := 384) rfl (by decide)
    (v := w (8 * yla m x)) (by
      show (mh.reg (Fin.ofNat 32 18)) <<< ((BitVec.ofNat 64 3).toNat % 64) = _
      rw [r18]; exact W4.w_shl (k := 3) (by decide) (by omega))
  have hsl' : SlotsAre m' (frame cfg m) (ip3S m (x 0) (x 1) (x 3) ++ S4.slots m x .i0) := by
    have e : ip3S m (x 0) (x 1) (x 3) ++ S4.slots m x .i0 =
        (ip3S m (x 0) (x 1) (x 3) ++ S4.slots m x .f0) ++ [(384, w (8 * yla m x)), (368, w (32 * yla m x)),
          (376, w (yll m x))] := by
      simp [S4.slots, s4MI]
    rw [e]; exact SlotsAre.append hk0 ⟨f384, f368, f376, trivial⟩
  have hch' := cacheKeep9 hm' (by decide) (by decide) hch
  have e27 : (Sym.var 27).eval (envF cfg m mh) = ip m 0 := by
    rw [vF (by decide) r27]; simp [ip]
  have g19 : m'.reg (Fin.ofNat 32 19) = ip m (0 + yla m x) :=
    (Rotate.reg_at hm' 19).trans (addIp e27 (w24s (vF (by decide) r18) (by omega)))
  have g27 : m'.reg (Fin.ofNat 32 27) = ip m (0 + (yla m x + yll m x)) :=
    (Rotate.reg_at hm' 27).trans (addIp e27 (w24s (vF (by decide) r15) (by omega)))
  have g24 : m'.reg (Fin.ofNat 32 24) = w (ye m x - (yla m x + yll m x)) :=
    (Rotate.reg_at hm' 24).trans (subS (vF (by decide) r13) (vF (by decide) r15) hle (by omega))
  rw [Nat.zero_add] at g19 g27
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s4F_of (ph := .i0) (W4.zx x) (W4.zx_tail x) hpre he hcom' hlv hip hsl' ?_ ?_
    · refine ⟨G1, Gp, _, G, _, G, hctx, hs.keep hik, hch', hri, hix,
        ⟨h5, hfs.1, hfs.2.2 h5⟩, ?_, ?_⟩
      · show 0 < yll m x; omega
      · show 0 < (yYf m x G).length; rw [s4_len_rowsAt]; exact Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne hle hY)
    · exact ⟨Rotate.reg_at hm' 9, (Rotate.reg_at hm' 15).trans r15, g19, (Rotate.reg_at hm' 23).trans r18, g24,
        Rotate.reg_at hm' 25, Rotate.reg_at hm' 26, g27, trivial⟩
  · have h208 : sN4 208 m mh = ye m x := s4sN hsl (by simp [S4.slots]) (by omega)
    have h208' : sN4 208 m m' = ye m x := s4sN hsl' (by simp [S4.slots]) (by omega)
    simp only [S4.bud, bF9, W4.bI0_keep2 hsl hsl', h208, h208']
    unfold rN4
    rw [(Rotate.reg_at hm' 23).trans r18, Rotate.reg_at hm' 26, r18]
    simp only [w, BitVec.toNat_ofNat]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7390_1 : LeafGoal B9057.plan B9057.plan.cuts[361]! (B9057.plan.leaves addr% B9057 + 0x7390)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r13, r15, r18, r26, r27, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  have hc2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc0 hc2
  rw [show (S4.f0.env m mh).vars 26 = mh.reg (Fin.ofNat 32 26) from rfl, r26,
    show (513#64 : Word) = w 513 from rfl, C10553.w_ult (by omega) (by omega)] at hc0
  rw [show (S4.f0.env m mh).vars 13 = mh.reg (Fin.ofNat 32 13) from rfl,
    show (S4.f0.env m mh).vars 15 = mh.reg (Fin.ofNat 32 15) from rfl, r13, r15] at hc2
  have h5 : 512 < yll m x := by simp at hc0; omega
  have hY : ye m x = yla m x + yll m x := by
    have := congrArg BitVec.toNat (beq_iff_eq.mp hc2); simp only [w, BitVec.toNat_ofNat] at this; omega
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hix, rfl, rfl⟩ := hP
  have hfs := C10553.fin_start hri hix
  refine ⟨by simp, by simp only [S4.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hik⟩ := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hk0 := lvSlotsKeep hm' (by decide) (by rfl) hsl
  have f368 := lvU64Val hm' (by decide) (off := 368) rfl (by decide)
    (v := w (32 * yla m x)) (by
      show (mh.reg (Fin.ofNat 32 18)) <<< ((BitVec.ofNat 64 5).toNat % 64) = _
      rw [r18]; exact W4.w_shl (k := 5) (by decide) (by omega))
  have f384 := lvU64Val hm' (by decide) (off := 384) rfl (by decide)
    (v := w (8 * yla m x)) (by
      show (mh.reg (Fin.ofNat 32 18)) <<< ((BitVec.ofNat 64 3).toNat % 64) = _
      rw [r18]; exact W4.w_shl (k := 3) (by decide) (by omega))
  have hsl' : SlotsAre m' (frame cfg m) (ip3S m (x 0) (x 1) (x 3) ++ S4.slots m x .i5) := by
    have e : ip3S m (x 0) (x 1) (x 3) ++ S4.slots m x .i5 =
        (ip3S m (x 0) (x 1) (x 3) ++ S4.slots m x .f0) ++ [(384, w (8 * yla m x)), (368, w (32 * yla m x))] := by
      simp [S4.slots, s4MI]
    rw [e]; exact SlotsAre.append hk0 ⟨f384, f368, trivial⟩
  have hch' := cacheKeep9 hm' (by decide) (by decide) hch
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s4F_of (ph := .i5) (W4.zx x) (W4.zx_tail x) hpre he hcom' hlv hip hsl' ?_ ?_
    · refine ⟨G1, Gp, _, G, _, G, hctx, hs.keep hik, hch', hri, hix,
        ⟨h5, hfs.1, hfs.2.2 h5⟩, .inr ?_⟩
      show 0 = (yYf m x G).length
      rw [s4_len_rowsAt]; show 0 = ye m x - _; rw [hY, Nat.sub_self]
    · exact ⟨(Rotate.reg_at hm' 15).trans r15, (Rotate.reg_at hm' 23).trans r18,
        Rotate.reg_at hm' 25, Rotate.reg_at hm' 26, trivial⟩
  · have h208 : sN4 208 m mh = ye m x := s4sN hsl (by simp [S4.slots]) (by omega)
    have h208' : sN4 208 m m' = ye m x := s4sN hsl' (by simp [S4.slots]) (by omega)
    simp only [S4.bud, bF9, W4.bI0_keep2 hsl hsl', h208, h208']
    unfold rN4
    have g25 : m'.reg (Fin.ofNat 32 25) = w 0 := Rotate.reg_at hm' 25
    rw [(Rotate.reg_at hm' 15).trans r15, (Rotate.reg_at hm' 23).trans r18, g25, r18]
    simp only [w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show yla m x + yll m x < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show yla m x < 2 ^ 64 by omega), Nat.zero_mod]
    omega

set_option maxHeartbeats 400000 in
/-- The `mergeInPlace` call: infeasible by arithmetic (`lastA > 512` lies in `buffer2`). -/
theorem B9057.leaf_7390_2 : LeafGoal B9057.plan B9057.plan.cuts[361]! (B9057.plan.leaves addr% B9057 + 0x7390)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨-, -, -, r26, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc0 hc1
  rw [show (S4.f0.env m mh).vars 26 = mh.reg (Fin.ofNat 32 26) from rfl, r26,
    show (513#64 : Word) = w 513 from rfl, C10553.w_ult (by omega) (by omega)] at hc0
  rw [show S4.f0.env m mh = envF cfg m mh from rfl,
    lvSlot hsl (off := 88) (v := w (b2e m (x 0) (x 1) (x 3))) (by simp [ip3S]),
    lvSlot hsl (off := 96) (v := w (b2s m (x 0) (x 1) (x 3))) (by simp [ip3S])] at hc1
  have h5 : 512 < yll m x := by simp at hc0; omega
  obtain ⟨hb, hba⟩ := hb2 h5
  have heq := congrArg BitVec.toNat (beq_iff_eq.mp hc1)
  have q1 : yb2s m x = b2s m (x 0) (x 1) (x 3) := rfl
  have q2 : (yP m x).b2e = b2e m (x 0) (x 1) (x 3) := rfl
  have q3 : (yP m x).a ≤ yla m x := hal
  simp only [w, BitVec.toNat_ofNat] at heq
  exfalso
  omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7390_3 : LeafGoal B9057.plan B9057.plan.cuts[361]! (B9057.plan.leaves addr% B9057 + 0x7390)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r13, r15, r18, r26, r27, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hc2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc0 hc1 hc2
  rw [show (S4.f0.env m mh).vars 26 = mh.reg (Fin.ofNat 32 26) from rfl, r26,
    show (513#64 : Word) = w 513 from rfl, C10553.w_ult (by omega) (by omega)] at hc0
  rw [show (S4.f0.env m mh).vars 13 = mh.reg (Fin.ofNat 32 13) from rfl,
    show (S4.f0.env m mh).vars 15 = mh.reg (Fin.ofNat 32 15) from rfl, r13, r15] at hc1
  rw [show (S4.f0.env m mh).vars 15 = mh.reg (Fin.ofNat 32 15) from rfl,
    show (S4.f0.env m mh).vars 18 = mh.reg (Fin.ofNat 32 18) from rfl, r15, r18] at hc2
  have h5 : yll m x ≤ 512 := by simp at hc0; omega
  have hY : yla m x + yll m x ≠ ye m x := fun h => by rw [h] at hc1; simp at hc1
  have hX : yla m x + yll m x ≠ yla m x := fun h => by rw [h] at hc2; simp at hc2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hix, rfl, rfl⟩ := hP
  have hfs := C10553.fin_start hri hix
  refine ⟨by simp, by simp only [S4.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hcom' := (lvStepF hpre hcom hm' hso ⟨rfl, rfl, rfl, rfl⟩).1
  have hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := fun j _ => hall _
  have hsl' := slots_frame hk (by simp [S4.slots, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  have g18 : m'.reg (Fin.ofNat 32 18) = w (yla m x) := (Rotate.reg_at hm' 18).trans r18
  have g15 : m'.reg (Fin.ofNat 32 15) = w (yla m x + yll m x) := (Rotate.reg_at hm' 15).trans r15
  have g19 : m'.reg (Fin.ofNat 32 19) = w 0 := Rotate.reg_at hm' 19
  have g22 : m'.reg (Fin.ofNat 32 22) = neg (ye m x) := by
    rw [Rotate.reg_at hm' 22]
    show 0 - mh.reg (Fin.ofNat 32 13) = _
    rw [r13]; exact C10553.neg_eq (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine s4F_of (ph := .e0) (W4.zx x) (W4.zx_tail x) hpre he hcom' hlv hip hsl' ?_ ?_
    · refine ⟨G1, Gp, _, G, _, G, hctx, hs.keep fun _ _ _ _ => hall _, cache_frame hk hch, hri, hix,
        ⟨h5, hfs.1, hfs.2.1 h5⟩, ?_, ?_⟩
      · show 0 < yll m x; omega
      · show 0 < (yYf m x G).length; rw [s4_len_rowsAt]; exact Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne hle hY)
    · exact ⟨g15, g18, g19, g22, (Rotate.reg_at hm' 26).trans r26, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · have h208 : sN4 208 m mh = ye m x := s4sN hsl (by simp [S4.slots]) (by omega)
    have h208' : sN4 208 m m' = ye m x := s4sN hsl' (by simp [S4.slots]) (by omega)
    simp only [S4.bud, bF9, bI0_same hall, h208, h208']
    unfold rN4
    rw [g18, r18]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7390_4 : LeafGoal B9057.plan B9057.plan.cuts[361]! (B9057.plan.leaves addr% B9057 + 0x7390)[4]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r13, r15, r18, r26, r27, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  have hc2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc0 hc2
  rw [show (S4.f0.env m mh).vars 26 = mh.reg (Fin.ofNat 32 26) from rfl, r26,
    show (513#64 : Word) = w 513 from rfl, C10553.w_ult (by omega) (by omega)] at hc0
  rw [show (S4.f0.env m mh).vars 15 = mh.reg (Fin.ofNat 32 15) from rfl,
    show (S4.f0.env m mh).vars 18 = mh.reg (Fin.ofNat 32 18) from rfl, r15, r18] at hc2
  have h5 : yll m x ≤ 512 := by simp at hc0; omega
  have hX : yll m x = 0 := by
    have := congrArg BitVec.toNat (beq_iff_eq.mp hc2); simp only [w, BitVec.toNat_ofNat] at this; omega
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hix, rfl, rfl⟩ := hP
  have hfs := C10553.fin_start hri hix
  refine ⟨by simp, by simp only [S4.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hcom' := (lvStepF hpre hcom hm' hso ⟨rfl, rfl, rfl, rfl⟩).1
  have hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := fun j _ => hall _
  have hsl' := slots_frame hk (by simp [S4.slots, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  exit_intro
  all_goals dsimp only
  · exact he
  · refine w4F_of (ph := .cp) (W4.zx x) (W4.zx_tail x) hpre he hcom' hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, _, G, _, G, hctx, hs.keep fun _ _ _ _ => hall _, cache_frame hk hch, hri, hix,
        ⟨h5, hfs.1, hfs.2.1 h5⟩, .inl hX.symm⟩
    · exact ⟨(Rotate.reg_at hm' 18).trans r18, Rotate.reg_at hm' 19, (Rotate.reg_at hm' 26).trans r26,
        (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · have h208 : sN4 208 m mh = ye m x := s4sN hsl (by simp [S4.slots]) (by omega)
    have h208' : sN4 208 m m' = ye m x := s4sN hsl' (by simp [S4.slots]) (by omega)
    simp only [W4.Ph.bud, S4.bud, bF9, bI0_same hall, h208, h208']
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7390_5 : LeafGoal B9057.plan B9057.plan.cuts[361]! (B9057.plan.leaves addr% B9057 + 0x7390)[5]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r13, r15, r18, r26, r27, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc0 hc1
  rw [show (S4.f0.env m mh).vars 26 = mh.reg (Fin.ofNat 32 26) from rfl, r26,
    show (513#64 : Word) = w 513 from rfl, C10553.w_ult (by omega) (by omega)] at hc0
  rw [show (S4.f0.env m mh).vars 13 = mh.reg (Fin.ofNat 32 13) from rfl,
    show (S4.f0.env m mh).vars 15 = mh.reg (Fin.ofNat 32 15) from rfl, r13, r15] at hc1
  have h5 : yll m x ≤ 512 := by simp at hc0; omega
  have hY : ye m x = yla m x + yll m x := by
    have := congrArg BitVec.toNat (beq_iff_eq.mp hc1); simp only [w, BitVec.toNat_ofNat] at this; omega
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hix, rfl, rfl⟩ := hP
  have hfs := C10553.fin_start hri hix
  refine ⟨by simp, by simp only [S4.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hcom' := (lvStepF hpre hcom hm' hso ⟨rfl, rfl, rfl, rfl⟩).1
  have hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := fun j _ => hall _
  have hsl' := slots_frame hk (by simp [S4.slots, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  exit_intro
  all_goals dsimp only
  · exact he
  · refine w4F_of (ph := .cp) (W4.zx x) (W4.zx_tail x) hpre he hcom' hlv hip hsl' ?_ ?_
    · refine ⟨G1, Gp, _, G, _, G, hctx, hs.keep fun _ _ _ _ => hall _, cache_frame hk hch, hri, hix,
        ⟨h5, hfs.1, hfs.2.1 h5⟩, .inr ?_⟩
      show 0 = (yYf m x G).length
      rw [s4_len_rowsAt]; show 0 = ye m x - _; rw [hY, Nat.sub_self]
    · exact ⟨(Rotate.reg_at hm' 18).trans r18, Rotate.reg_at hm' 19, (Rotate.reg_at hm' 26).trans r26,
        (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · have h208 : sN4 208 m mh = ye m x := s4sN hsl (by simp [S4.slots]) (by omega)
    have h208' : sN4 208 m m' = ye m x := s4sN hsl' (by simp [S4.slots]) (by omega)
    simp only [W4.Ph.bud, S4.bud, bF9, bI0_same hall, h208, h208']
    omega

end ZesuExec.Fn.SortBlock.C9057
