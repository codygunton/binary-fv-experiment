import ZesuExec.Fn.SortBlock.C9057.IpW2A
import ZesuExec.Fn.SortBlock.C9057.IpS4Forms
import ZesuExec.Fn.SortBlock.IpRollLem

/-!
# `sort.block.block__anon_9057`: the loop head into the roll's `blockSwap` (S33 wave 2, W2)

`B9057+0x55f8` with `lastB` empty and `blockB` full (`block_size − 1 <u blockB.length`, slot 200 =
`L / buffer_size = block_size − 1`): the head's stores, `&items[blockA.start]` in `ra` and slot 384,
then `blockSwap(blockA.start, blockB.start, block_size)` starts at `B9057+0x7180` (segment 4's `bw`,
`t = 0`, `bswapG_zero`).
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

/-- The first 12 variables of `x`, `x 12 = 0` (segment 4's element counter), the rest `0`. -/
def w12 (x : Vars) : Vars := fun j => if j < 12 then x j else 0

theorem w12_tail (x : Vars) : ∀ j, 13 ≤ j → w12 x j = 0 := fun j hj => by
  simp only [w12]; rw [if_neg (by omega)]

theorem sN4_eq (o : Nat) (m mh : Machine) : S4.sN4 o m mh = sN2 o m mh := rfl
theorem rN4_eq (r : Nat) (mh : Machine) : S4.rN4 r mh = rN2 r mh := rfl

/-- `block_size − 1` is slot 200 (`L / buffer_size`). -/
theorem K_pred {m : Machine} {x : Vars} : yK m x = lS m (x 1) (x 0) / iB m (x 1) (x 0) (x 3) + 1 := rfl

theorem sNv {m mh : Machine} {o v : Nat} (h : FrameU64 mh (frame cfg m) o (w v)) (hv : v < 2 ^ 64) :
    sN2 o m mh = v := by
  unfold sN2; rw [MergeInPlace.u64_frame h]; simp only [w, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hv

end W2

set_option maxHeartbeats 400000 in
theorem B9057.leaf_55f8_2 : LeafGoal B9057.plan B9057.plan.cuts[332]! (B9057.plan.leaves addr% B9057 + 0x55f8)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Ch, G, hctx, hs, hC, hR, hB, h8e, hix⟩ := hP
  obtain ⟨hel, hl28, h6e, h78, -, hlabs, hbs6, h54, hala⟩ := s2roll_nums hpre hlv hip hctx hR hB h8e
  have h4 : x 4 ≤ ybs m x := by simp only [ybs, RPar.bs]; omega
  obtain ⟨l1, l2, l3⟩ := W2.ylb_nums h54 h4
  have b8 : x 8 ≤ ye m x := h8e
  obtain ⟨hK, hamA, hmAe, hna, -⟩ := s2_pair hctx
  have hix' : x 9 < yn m x := hix
  obtain ⟨-, -, -, -, -, -, hbs⟩ := hR.1
  have hbs' : ybs m x + (yn m x - x 9) * yK m x = x 6 := hbs
  have hbK : ybs m x + yK m x ≤ x 6 := by
    have := Nat.mul_le_mul_right (yK m x) (show 1 ≤ yn m x - x 9 by omega); simp at this; omega
  have hr' := hr
  simp only [S2.regs, RegsAre] at hr'
  obtain ⟨r1, r12, r13, r15, r20, r23, r24, r26, r27, -⟩ := hr'
  have v : ∀ i, (S2.envIx ixHead m mh).vars i = mh.reg (Fin.ofNat 32 i) := fun _ => rfl
  have s264 : (Sym.init 0 264 8).eval (S2.envIx ixHead m mh) = w (x 7) :=
    W2.slotRd hsl (by simp [S2.slots, s2Loop])
  have s272 : (Sym.init 0 272 8).eval (S2.envIx ixHead m mh) = w (x 8) :=
    W2.slotRd hsl (by simp [S2.slots, s2Loop])
  have s200 : (Sym.init 0 200 8).eval (S2.envIx ixHead m mh) = w (yK m x - 1) := by
    have := W2.slotRd (rest := [(mh.reg 27 + ixHead mh, 24)]) hsl (off := 200)
      (v := w (lS m (x 1) (x 0) / iB m (x 1) (x 0) (x 3))) (by simp [s2Base, ip3S])
    exact this.trans (by rw [W2.K_pred, Nat.add_sub_cancel])
  have c0 := hc _ List.mem_cons_self
  have c1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have c2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [S2.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, beq_iff_eq,
    v, r26, r20, s264, s272, s200] at c0 c1 c2
  rw [w_sub' l1 (by omega), l3] at c0
  have e5 : x 5 = 0 := by have := W2.winj (b := 0) c0 (by omega) (by decide); omega
  have n78 : x 7 ≠ x 8 := fun h => by rw [h] at c1; simp at c1
  have l78 : x 7 < x 8 := by omega
  rw [w_sub' (by omega) (by omega), w_ult (by omega) (by omega)] at c2
  have hKb : yK m x ≤ x 8 - x 7 := by have := of_decide_eq_true c2; omega
  have hS := lvSlS hsl (by simp [s2Base, ip3S, i1B]) hlv hl28
  refine ⟨by simp, by simp only [S2.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.env] at hm' he hso
  simp only [ExitOk] at he
  have hm2 : Match (W2.fE m mh [(mh.reg 27 + ixHead mh, 24)]) _ m' := hm'
  have hst := W2.ixRun hpre hcom hm' hso (by decide) (by decide) rfl rfl
  have hoff : ixHead mh = w (24 * x 9) := by
    simp only [ixHead]; rw [show (13 : Fin 32) = Fin.ofNat 32 13 from rfl, r13]
    simp only [w, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have r27' : mh.reg 27 = ptr m := r27
  have hbs24 : (Sym.bin .add (.bin .sub (.ptr 1 0) (ix24 13)) (ix24 1)).eval (S2.envIx ixHead m mh) =
      ip m (ybs m x) := by
    simp only [ix24, Sym.eval_bin, Sym.eval_ptr, Sym.eval_var, Sym.eval_lit, BinOp.eval, S2.envIx, entryEnv,
      Env.base, List.getD_cons_succ, List.getD_cons_zero]
    rw [ix24_eval, ix24_eval, show w (24 * (mh.reg (Fin.ofNat 32 13)).toNat) = ixHead mh from rfl,
      show (BitVec.ofInt 64 0 : Word) = 0 from rfl, show (mh.reg (Fin.ofNat 32 1)) = mh.reg 1 from rfl,
      show (1 : Fin 32) = Fin.ofNat 32 1 from rfl, r1, C10553.w_toNat (by omega)]
    show _ = ptr m + w (24 * ybs m x); rw [← r27']; bv_omega
  have g1 : m'.reg (Fin.ofNat 32 1) = ip m (ybs m x) := by rd hm' 1; exact hbs24
  have g10 : m'.reg (Fin.ofNat 32 10) = ip m (x 7) := by
    rd hm' 10; exact W2.slotRd hsl (by simp [S2.slots, s2Loop])
  have g11 : m'.reg (Fin.ofNat 32 11) = w 0 := by rd hm' 11; rfl
  have g12 : m'.reg (Fin.ofNat 32 12) = w (yK m x - 0) := by
    rd hm' 12; rw [Sym.eval_var, v, r23, Nat.sub_zero]
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := by
    rd hm' 27
    simp only [Sym.eval_bin, Sym.eval_ptr, Sym.eval_var, Sym.eval_lit, BinOp.eval, S2.envIx, entryEnv,
      Env.base, List.getD_cons_succ, List.getD_cons_zero]
    rw [ix24_eval, show w (24 * (mh.reg (Fin.ofNat 32 13)).toNat) = ixHead mh from rfl,
      show (BitVec.ofInt 64 0 : Word) = 0 from rfl]
    rw [← r27']; bv_omega
  have hk := W2.slotsKeep hm2 (by decide) (by rfl) hsl
  have f296 : FrameU64 m' (frame cfg m) 296 (w (x 9)) :=
    W2.u64Val hm2 (by decide) (by rfl) (by decide) (by rw [Sym.eval_var]; exact r13)
  have f304 : FrameU64 m' (frame cfg m) 304 (w (yla m x + yll m x)) :=
    W2.u64Val hm2 (by decide) (by rfl) (by decide) (by rw [Sym.eval_var]; exact r15)
  have f320 : FrameU64 m' (frame cfg m) 320 (w (ybs m x)) :=
    W2.u64Val hm2 (by decide) (by rfl) (by decide) (by rw [Sym.eval_var]; exact r1)
  have f352 : FrameU64 m' (frame cfg m) 352 (w (x 6)) :=
    W2.u64Val hm2 (by decide) (by rfl) (by decide) (by rw [Sym.eval_var]; exact r24)
  have f384 : FrameU64 m' (frame cfg m) 384 (ip m (ybs m x)) :=
    W2.u64Val hm2 (by decide) (by rfl) (by decide) hbs24
  have hB0 : SlotsAre m' (frame cfg m) (ip3S m (x 0) (x 1) (x 3) ++ IpH9.slots m (x 0) (x 1) (x 2) .b0 ++
      [(184, w (ye m x)), (208, w (ye m x))]) := hk.left
  have hL := hk.right
  have hsl' : SlotsAre m' (frame cfg m) (ip3S m (x 0) (x 1) (x 3) ++ S4.S4.slots m (W2.w12 x) .bw) :=
    SlotsAre.append hB0.left.left (SlotsAre.append (SlotsAre.append hB0.left.right ⟨hB0.right.2.1, trivial⟩)
      ⟨hL.1, hL.2.1, hB0.right.1, hL.2.2.1, hL.2.2.2.1, f296, f304, f320, hL.2.2.2.2.1, f352, f384, trivial⟩)
  have hC' := W2.cacheKeep hpre hcom hm2 (by decide) (by rfl) hC
  exit_intro
  all_goals dsimp only
  · exact he
  · exact S4.s4F_of (ph := .bw) (W2.w12 x) (W2.w12_tail x) hpre he hst.1 hlv hip hsl'
      ⟨G1, Gp, Ch, G, Ch, G, hctx, hs.keep hst.2, hC', hR, hB, hix, l78, .inl e5, rfl, hKb, hK,
        (bswapG_zero G _ _).symm⟩
      ⟨g1, g10, g11, g12, g27, trivial⟩
  · have hS' := lvSlS hsl' (by simp [ip3S, i1B]) hlv hl28
    simp only [S2.bud, S4.S4.bud, bF2, S4.bF9, bI0, psi2, S4.psi4, W2.sN4_eq, W2.rN4_eq]
    rw [hS, hS', s2sN hsl (o := 184) (v := ye m x) (by simp [s2Base]) (by omega),
      W2.sNv hB0.right.2.1 (by omega),
      s2sN hsl (o := 328) (v := yla m x) (by simp [S2.slots]) (by omega),
      W2.sNv hL.2.2.2.2.1 (by omega),
      W2.sNv f320 (by omega),
      W2.sNv (SlotsAre.get hB0 (off := 312) (v := w (yK m x)) (by simp [ip3S])) (by omega),
      s2sN hsl (o := 264) (v := x 7) (by simp [S2.slots, s2Loop]) (by omega),
      s2sN hsl (o := 272) (v := x 8) (by simp [S2.slots, s2Loop]) (by omega),
      s2rN r1 (by omega), s2rN r26 (by omega), s2rN r20 (by omega), s2rN g12 (by omega), l3]
    simp only [bne_iff_ne, ne_eq, n78, not_false_eq_true, if_true, decide_true]
    omega

end ZesuExec.Fn.SortBlock.C9057
