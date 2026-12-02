import ZesuExec.Fn.SortBlock.C9057.IpS2Leaves1
import ZesuExec.Fn.SortBlock.C9057.Ip2Lib

/-!
# `sort.block.block__anon_9057`: segment 2's leaves, into the rolling loop (S33)

`B9057+0x52e0` → `B9057+0x5490` (`firstA` in the cache, `ra = lastA.end` reloaded), `B9057+0x5490` →
`B9057+0x5538` (the loop's set-up: `lastB = 0`, `blockB = [A.end, A.end + K)`, `B.end − K` in slot 8),
`B9057+0x5570` → `B9057+0x55f8` (after a drop: `lastA`, `lastB` from slots 320/376/336).
`block_size ≤ ⌊√L⌋ ≤ L ≤ B.length` (`s2K_le`), so `blockB` starts full.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe pnn pfl pn0)
open ZesuExec.Fn.SortBlock.C9057.S2

set_option maxRecDepth 8000

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

/-- `block_size ≤ s` (as `C10553/IpPairOk.lean`'s `ipBlk_facts`). -/
theorem s2blk_le {L s : Nat} (hs : IsSqrt L s) (hL : 512 ≤ L) : ipBlk L s ≤ s ∧ s ≤ L := by
  have h22 := sqrt_ge hs hL
  have hB : 0 < ipBuf L s := Nat.succ_pos _
  have hsB : s * s ≤ L := hs.1
  have h1 := Nat.div_add_mod L s
  have h2 := Nat.mod_lt L (show 0 < s by omega)
  have : L / ipBuf L s < s := by
    rw [Nat.div_lt_iff_lt_mul hB]; unfold ipBuf
    rw [Nat.mul_add, Nat.mul_one]; omega
  refine ⟨by unfold ipBlk; omega, ?_⟩
  have : s ≤ s * s := Nat.le_mul_of_pos_left s (by omega)
  omega

/-- `block_size ≤ B.length`. -/
theorem s2K_le {m : Machine} {x : Vars} (hlv : LvOk m (x 0) (x 1)) (hip : IpOk9 m (x 0) (x 1) (x 3) (x 2)) :
    yK m x + ymA m x ≤ ye m x := by
  obtain ⟨h1, h2⟩ := s2blk_le hip.2.1 hip.1
  have hpe := (C10553.pair_succ (m := m) (g := x 0) (j := x 2) hlv.1).2.2.1
  have : ye m x = pb m (x 1) (x 0) (x 2) + lS m (x 1) (x 0) +
      (if pnn m (x 1) (x 0) (x 2) < x 1 then 0 else 1) := hpe
  have hK : yK m x = ipBlk (lS m (x 1) (x 0)) (x 3) := rfl
  have hm : ymA m x = pb m (x 1) (x 0) (x 2) := rfl
  split at this <;> omega
/-! ## `B9057+0x52e0` → `B9057+0x5490` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_52e0_0 : LeafGoal B9057.plan B9057.plan.cuts[327]! (B9057.plan.leaves addr% B9057 + 0x52e0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  have hl28 := lvLen hpre
  have hr' := hr
  simp only [S2.regs, RegsAre] at hr'
  obtain ⟨r19, -⟩ := hr'
  have hS := lvSlS hsl (by simp [s2Base, ip3S, i1B]) hlv hl28
  refine ⟨by simp, by simp only [cs2, S2.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.env] at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g1 : m'.reg (Fin.ofNat 32 1) = w (ya m x + yf m x) := by
    rd hm' 1; exact lvSlot hsl (by simp [S2.slots])
  have g19 : m'.reg (Fin.ofNat 32 19) = w (ybl m x) := by rd hm' 19; rw [Sym.eval_var, v 19 (by decide), r19]
  have hsl' : SlotsAre m' (frame cfg m) (s2Base m x ++ S2.slots m x .ce8) :=
    SlotsAre.append (lvSlotsKeep hm' (by simp) (by rfl) hsl.left)
      (lvSlotsKeep hm' (by simp) (by rfl) (hsl.right.left (L' := [(336, w (ya m x + yf m x))])))
  have hS' := lvSlS hsl' (by simp [s2Base, ip3S, i1B]) hlv hl28
  have e184 := s2sN hsl (o := 184) (v := ye m x) (by simp [s2Base]) (by
    obtain ⟨-, -, hel, -⟩ := C10553.pair_bounds hlv hip.2.2; have : ye m x ≤ len m := hel; omega)
  have e184' : sN2 184 m m' = sN2 184 m mh := by
    unfold sN2; rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (v := w (ye m x)) (by simp [s2Base])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (v := w (ye m x)) (by simp [s2Base]))]
  have e328' : sN2 328 m m' = sN2 328 m mh := by
    unfold sN2; rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (v := w (ya m x)) (by simp [S2.slots, s2Pre])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (v := w (ya m x)) (by simp [S2.slots, s2Pre]))]
  exit_intro
  all_goals dsimp only
  · exact he
  · obtain ⟨hP1, hP2⟩ := hP
    obtain ⟨G1, Gp, Ch, G, hctx, hs, hC, hR, hB, h8e, hT⟩ := hP1
    exact s2F_of (ph := .ce8) (s2vars x) (s2vars_tail x) hpre he hst.1 hlv hip hsl'
      ⟨⟨G1, Gp, Ch, G, hctx, hs.keep hst.2, cacheKeep9 hm' (by simp) (by rfl) hC, hR, hB, h8e, hT⟩, hP2⟩
      ⟨g1, g19, trivial⟩
  · simp only [cs2, S2.bud, bF2, bI0]
    rw [hS, hS', e184', e328']
    omega

/-! ## `B9057+0x5570` → `B9057+0x55f8` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5570_0 : LeafGoal B9057.plan B9057.plan.cuts[331]! (B9057.plan.leaves addr% B9057 + 0x5570)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Ch, G, hctx, hs, hC, hR, hB, h8e, hix0, h54⟩ := hP
  obtain ⟨hel, hl28, h6e, h78, -, hlabs, hbs6, -, hala⟩ := s2roll_nums hpre hlv hip hctx hR hB h8e
  obtain ⟨hK0, hixn, -, -, -, -, hbs⟩ := hR.1
  have hbs' : ybs m x + (yn m x - x 9) * yK m x = x 6 := hbs
  have hixn' : x 9 ≤ yn m x := hixn
  have hll : yll m x = yK m x := by simp only [yll, RPar.ll]; rw [if_neg (by omega)]
  have hbsd : ybs m x = yla m x + yK m x + x 4 := by simp only [ybs, RPar.bs]; rw [← hll]
  have hK0' : 0 < yK m x := hK0
  have hS := lvSlS hsl (by simp [s2Base, ip3S, i1B]) hlv hl28
  have s320 := lvSlot hsl (off := 320) (v := w (ybs m x - yK m x)) (by simp [S2.slots])
  have s376 := lvSlot hsl (off := 376) (v := w (x 4)) (by simp [S2.slots])
  have s336 := lvSlot hsl (off := 336) (v := w (ybs m x)) (by simp [S2.slots])
  have s352 := lvSlot hsl (off := 352) (v := w (x 6)) (by simp [S2.slots])
  have s296 := lvSlot hsl (off := 296) (v := w (x 9 - 1)) (by simp [S2.slots])
  have s312 := lvSlot hsl (off := 312) (v := w (yK m x)) (by simp [s2Base, ip3S])
  have s248 := lvSlot hsl (off := 248) (v := ptr m) (by simp [s2Base, ip3S, i1B, Lv.slots, lvBase])
  have s256 := lvSlot hsl (off := 256) (v := pmk m 24) (by simp [s2Base, ip3S, i1B, Lv.slots, lvBase])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, S2.env, s352, s336] at hc0
  have hne : x 6 ≠ ybs m x := by
    intro h; rw [h] at hc0; exact absurd hc0 (by simp)
  have hixl : x 9 < yn m x := by
    rcases Nat.lt_or_ge (x 9) (yn m x) with h | h
    · exact h
    · exfalso; apply hne; rw [← hbs', show yn m x - x 9 = 0 by omega, Nat.zero_mul, Nat.add_zero]
  refine ⟨by simp, by simp only [cs2, S2.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.env] at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have wla : w (ybs m x - yK m x) - w (x 4) = w (yla m x) := by
    rw [w_sub' (by omega) (by omega)]; congr 1; omega
  have g1 : m'.reg (Fin.ofNat 32 1) = w (ybs m x) := by rd hm' 1; exact s336
  have g12 : m'.reg (Fin.ofNat 32 12) = pmk m 24 := by rd hm' 12; exact s256
  have g13 : m'.reg (Fin.ofNat 32 13) = w (x 9) := by
    rd hm' 13; simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s296]
    rw [show (BitVec.ofNat 64 1 : Word) = w 1 from rfl, C10553.w_add]; congr 1; omega
  have g15 : m'.reg (Fin.ofNat 32 15) = w (yla m x + yll m x) := by
    rd hm' 15; simp only [Sym.eval_bin, BinOp.eval, s320, s376, s312, wla, C10553.w_add, hll]
  have g20 : m'.reg (Fin.ofNat 32 20) = w (ylb0 m x) := by
    rd hm' 20; simp only [Sym.eval_bin, BinOp.eval, s320, s376, s312, wla, C10553.w_add, ylb0]
    rw [if_neg (by omega)]; congr 1; omega
  have g23 : m'.reg (Fin.ofNat 32 23) = w (yK m x) := by rd hm' 23; exact s312
  have g24 : m'.reg (Fin.ofNat 32 24) = w (x 6) := by rd hm' 24; exact s352
  have g26 : m'.reg (Fin.ofNat 32 26) = w (ylb1 m x) := by
    rd hm' 26; rw [s336, ylb1, if_neg (by omega)]
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := by rd hm' 27; exact s248
  have f328 : FrameU64 m' (frame cfg m) 328 (w (yla m x)) := by
    refine lvU64Val hm' (by simp) (by rfl) (by decide) ?_
    simp only [Sym.eval_bin, BinOp.eval, s320, s376, wla]
  have hsl' : SlotsAre m' (frame cfg m) (s2Base m x ++ S2.slots m x .e50) :=
    SlotsAre.append (lvSlotsKeep hm' (by simp) (by rfl) hsl.left)
      (SlotsAre.append (lvSlotsKeep hm' (by simp) (by rfl) (hsl.right.left (L' := [_, _, _, _, _])))
        ⟨f328, trivial⟩)
  have hS' := lvSlS hsl' (by simp [s2Base, ip3S, i1B]) hlv hl28
  have k184 : sN2 184 m m' = sN2 184 m mh := by
    unfold sN2; rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (v := w (ye m x)) (by simp [s2Base])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (v := w (ye m x)) (by simp [s2Base]))]
  have k264 : sN2 264 m m' = sN2 264 m mh := by
    unfold sN2; rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (v := w (x 7)) (by simp [S2.slots, s2Loop])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (v := w (x 7)) (by simp [S2.slots, s2Loop]))]
  have k272 : sN2 272 m m' = sN2 272 m mh := by
    unfold sN2; rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (v := w (x 8)) (by simp [S2.slots, s2Loop])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (v := w (x 8)) (by simp [S2.slots, s2Loop]))]
  have e328' := s2sN hsl' (o := 328) (v := yla m x) (by simp [S2.slots]) (by omega)
  have e320 := s2sN hsl (o := 320) (v := ybs m x - yK m x) (by simp [S2.slots]) (by omega)
  have e376 := s2sN hsl (o := 376) (v := x 4) (by simp [S2.slots]) (by omega)
  have e336 := s2sN hsl (o := 336) (v := ybs m x) (by simp [S2.slots]) (by omega)
  have q1' := s2rN g1 (by omega)
  have q20' := s2rN g20 (by simp only [ylb0]; split <;> omega)
  have q26' := s2rN g26 (by simp only [ylb1]; split <;> omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s2F_of (ph := .e50) (s2vars x) (s2vars_tail x) hpre he hst.1 hlv hip hsl'
      ⟨G1, Gp, Ch, G, hctx, hs.keep hst.2, cacheKeep9 hm' (by simp) (by rfl) hC, hR, hB, h8e, hixl⟩
      ⟨g1, g12, g13, g15, g20, g23, g24, g26, g27, trivial⟩
  · simp only [cs2, S2.bud, bF2, bI0]
    rw [hS, hS', k184, k264, k272, e328', e320, e376, e336, q1', q20', q26']
    simp only [ylb0, ylb1, if_neg (show ¬(x 9 = 0 ∧ x 4 = 0) by omega)]
    rw [show ybs m x - yK m x - x 4 = yla m x by omega, show ybs m x - (ybs m x - x 5) = x 4 by omega]
    omega


end ZesuExec.Fn.SortBlock.C9057
