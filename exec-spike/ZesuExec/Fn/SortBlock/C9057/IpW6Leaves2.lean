import ZesuExec.Fn.SortBlock.C9057.IpW6Lib
import ZesuExec.Fn.SortBlock.IpRollLem

/-!
# `sort.block.block__anon_9057`: the drop's `blockSwap(blockA.start, minA, K)` loop, one more element (S33 wave 2, W6)

`B9057+0x578c` → `B9057+0x578c`: element `a0` of `blockA.start` exchanged with element `a0` of
`minA` (`W6.pstep`, regions 1 and 2 swapped; with itself when `minA = blockA.start`), `a0 + 1`,
`a2 − 1`, `a1 + 24`, `ra` reloaded from slot 384, the frame kept. Alt 0 (`d0`, `a0 = 0`) goes on in
alt 1 (`d1`), alt 2 (`d2`) in alt 3 (`d3`); alts 1 and 3 stay. The budget drops by `2^11` (`a2`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS)
open ZesuExec.Fn.SortBlock.C9057.S2

set_option maxRecDepth 8000

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

set_option maxHeartbeats 400000 in
theorem B9057.leaf_578c_0 : LeafGoal B9057.plan B9057.plan.cuts[339]! (B9057.plan.leaves addr% B9057 + 0x578c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s2F_A8 hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hC, hD, hS, hM, hGe, hK, hCh, h0, hne⟩ := hP
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := s2d_nums hlv hip hctx hD hM hK
  rw [h0, Nat.add_zero] at n3 n4
  have hsep := n5 hne
  have hr' := hr
  simp only [S2.regs, RegsAre] at hr'
  obtain ⟨r1, r10, r11, r12, r21, -⟩ := hr'
  have e11 : mh.reg 11 - w 11 = ip m (x 11) := by
    rw [show (11 : Fin 32) = Fin.ofNat 32 11 from rfl, r11, h0, Nat.add_zero]
    exact BitVec.add_sub_cancel _ _
  have hE : envD0 m mh = W6.envE m mh [ybs m x, x 11, x 9] := by
    simp only [envD0, W6.envE, List.map_cons, List.map_nil, e11]
    rw [show (1 : Fin 32) = Fin.ofNat 32 1 from rfl, r1, show (21 : Fin 32) = Fin.ofNat 32 21 from rfl, r21]
  have hK2 := W6.yK2 hip
  have hl28 := lvLen hpre
  have hKe := s2K_le hlv hip
  have hel := (C10553.pair_bounds hlv hip.2.2).2.2.1
  have hel' : ye m x ≤ len m := hel
  refine ⟨by simp, by simp only [S2.bud, bE2]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [cs2, S2.env] at hm' he hso
  simp only [ExitOk] at he
  rw [hE] at hm' hso
  have hlt : ∀ e ∈ [ybs m x, x 11, x 9], e < len m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl | rfl) <;> omega
  obtain ⟨hcm, hw, hch, hhi⟩ := W6.pstep (σ := W6.sw12)
    hpre hcom hm' rfl hso (by simp only [List.length_cons, List.length_nil]; decide)
    (by simp only [List.length_cons, List.length_nil]; decide) (lo := 0) (by omega) (by decide) rfl rfl hlt hs
  have hfk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) :=
    fun j hj => hhi j (Nat.zero_le _) hj
  have hs' : SliceIs cfg.E (len m) (ptr m) m' (swapE G (ybs m x) (x 11)) := by
    refine W6.slice_of (σ := W6.sw12) hpre hlt hs hw hch (by rw [cfg_fs]; omega) (fun k hk o ho => ?_) (fun e he o ho => ?_)
    · rcases k with _ | _ | _ | k
      · simp [swapE, W6.sw12]
      · simp [swapE, W6.sw12, hne]
      · simp [swapE, W6.sw12, show x 9 ≠ ybs m x by omega, show x 9 ≠ x 11 by omega]
      · simp only [List.length_cons, List.length_nil] at hk; omega
    · have e0 := he 0 (by simp); have e1 := he 1 (by simp)
      simp only [List.getD_cons_zero, List.getD_cons_succ] at e0 e1
      simp only [swapE]; rw [if_neg (Ne.symm e0), if_neg (Ne.symm e1)]
  have hsl' : SlotsAre m' (frame cfg m) (s2Base m x ++ S2.slots m x .d1) := W6.slots_keepF hfk (by rfl) hsl
  have hC' := W6.cache_keepF hpre (fun j _ hj => hfk j hj) hC
  have g1 : m'.reg (Fin.ofNat 32 1) = ip m (ybs m x) := by
    rd hm' 1; rw [Sym.eval_ptr, W6.envE_base (k := 0) (by simp)]; simp
  have g10 : m'.reg (Fin.ofNat 32 10) = w 1 := by rd hm' 10; rfl
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (x 11 + 1) + w 11 := by
    rd hm' 11; rw [Sym.eval_ptr, W6.envE_base (k := 1) (by simp), ← s2ip_add]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [BitVec.add_assoc, BitVec.add_assoc, show (w (24 * 1) + w 11 : Word) = BitVec.ofInt 64 35 by decide]
    exact (BitVec.add_assoc _ _ _).symm
  have g12 : m'.reg (Fin.ofNat 32 12) = w (yK m x - 1) := by
    rd hm' 12; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval]
    show mh.reg (Fin.ofNat 32 12) + _ = _
    rw [r12, h0, Nat.sub_zero]; exact W6.wdec (by omega) (by omega)
  have g21 : m'.reg (Fin.ofNat 32 21) = ip m (x 9) := by
    rd hm' 21; rw [Sym.eval_ptr, W6.envE_base (k := 2) (by simp)]; simp
  have hS1 : slS m m' = slS m mh := W6.slS_keepF hfk
  have k184 : sN2 184 m m' = sN2 184 m mh := W6.sN2_keepF hfk
  have k264 : sN2 264 m m' = sN2 264 m mh := W6.sN2_keepF hfk
  have k272 : sN2 272 m m' = sN2 272 m mh := W6.sN2_keepF hfk
  have k312 : sN2 312 m m' = sN2 312 m mh := W6.sN2_keepF hfk
  have k328 : sN2 328 m m' = sN2 328 m mh := W6.sN2_keepF hfk
  have k336 : sN2 336 m m' = sN2 336 m mh := W6.sN2_keepF hfk
  have k344 : sN2 344 m m' = sN2 344 m mh := W6.sN2_keepF hfk
  have q12 := s2rN r12 (by omega)
  have q12' := s2rN g12 (by omega)
  refine ExitGoal.at_cut (by rfl)
    ⟨S2.cs2d1, (Plan.getElem!_mem _ (i := 392) (by decide) : S2.cs2d1 ∈ _), ?_, ?_, ?_⟩
  · exact he
  · exact s2F_of (ph := .d1) (s2vars (W6.set12 x 1)) (s2vars_tail _) hpre he hcm hlv hip hsl'
      ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', hC', hD, hS, hM,
        by show swapE G (ybs m x) (x 11) = bswapG Gr (ybs m x) (x 11) 1
           rw [hGe, h0, ← bswapG_succ Gr (show 0 < yK m x by omega) (.inl hsep)]; rfl,
        show 1 < yK m x by omega, hCh, show 0 < 1 by omega, hne⟩
      ⟨g1, g10, g11, g12, g21, trivial⟩ h8
  · show S2.bud m m' .d1 ≤ S2.bud m mh .d0 - (91 - 0)
    simp only [S2.bud, bF2, bI0, bE2]
    rw [hS1, k184, k264, k272, k312, k328, k336, k344, q12, q12', h0]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_578c_a1_0 :
    LeafGoal B9057.plan B9057.plan.cuts[392]! (B9057.plan.leavesAlt addr% B9057 + 0x578c 1)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s2F_A8 hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hC, hD, hS, hM, hGe, hK, hCh, hk0, hne⟩ := hP
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := s2d_nums hlv hip hctx hD hM hK
  have hsep := n5 hne
  have hl28 := lvLen hpre
  have hr' := hr
  simp only [S2.regs, RegsAre] at hr'
  obtain ⟨r1, r10, r11, r12, r21, -⟩ := hr'
  have e11 : mh.reg 11 - w 11 = ip m (x 11 + x 12) := by
    rw [show (11 : Fin 32) = Fin.ofNat 32 11 from rfl, r11]
    exact BitVec.add_sub_cancel _ _
  have eC : dCur mh = ip m (ybs m x + x 12) := by
    unfold dCur
    rw [show (1 : Fin 32) = Fin.ofNat 32 1 from rfl, r1, show (10 : Fin 32) = Fin.ofNat 32 10 from rfl, r10]
    simp only [w, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact s2ip_add _ _
  have hE : envD1 m mh = W6.envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x] := by
    simp only [envD1, W6.envE, List.map_cons, List.map_nil, e11, eC]
    rw [show (1 : Fin 32) = Fin.ofNat 32 1 from rfl, r1, show (21 : Fin 32) = Fin.ofNat 32 21 from rfl, r21]
  have hKe := s2K_le hlv hip
  have hel := (C10553.pair_bounds hlv hip.2.2).2.2.1
  have hel' : ye m x ≤ len m := hel
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc0
  change (mh.reg (Fin.ofNat 32 12) + BitVec.ofNat 64 18446744073709551615 != BitVec.ofNat 64 0) = true at hc0
  rw [r12, W6.wdec (by omega) (by omega)] at hc0
  have hk1 : x 12 + 1 < yK m x := by
    rcases Nat.lt_or_ge (x 12 + 1) (yK m x) with h | h
    · exact h
    · rw [show yK m x - x 12 - 1 = 0 by omega] at hc0; exact absurd hc0 (by decide)
  refine ⟨by simp, by simp only [cs2, S2.bud, bE2]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.cs2d1, cs2, S2.env] at hm' he hso
  simp only [ExitOk] at he
  rw [hE] at hm' hso
  have hlt : ∀ e ∈ [ybs m x + x 12, x 11 + x 12, x 9, ybs m x], e < len m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl | rfl | rfl) <;> omega
  obtain ⟨hcm, hw, hch, hhi⟩ := W6.pstep (σ := W6.sw12)
    hpre hcom hm' rfl hso (by simp only [List.length_cons, List.length_nil]; decide)
    (by simp only [List.length_cons, List.length_nil]; decide) (lo := 0) (by omega) (by decide) rfl rfl hlt hs
  have hfk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) :=
    fun j hj => hhi j (Nat.zero_le _) hj
  have hs' : SliceIs cfg.E (len m) (ptr m) m' (swapE G (ybs m x + x 12) (x 11 + x 12)) := by
    refine W6.slice_of (σ := W6.sw12) hpre hlt hs hw hch (by rw [cfg_fs]; omega) (fun k hk o ho => ?_) (fun e he o ho => ?_)
    · rcases k with _ | _ | _ | _ | k
      · show swapE G (ybs m x + x 12) (x 11 + x 12) (ybs m x + x 12) o = G (x 11 + x 12) o
        unfold swapE; ifs_omega
      · show swapE G (ybs m x + x 12) (x 11 + x 12) (x 11 + x 12) o = G (ybs m x + x 12) o
        unfold swapE; ifs_omega
      · show swapE G (ybs m x + x 12) (x 11 + x 12) (x 9) o = G (x 9) o
        unfold swapE; ifs_omega
      · show swapE G (ybs m x + x 12) (x 11 + x 12) (ybs m x) o = G (ybs m x) o
        unfold swapE; ifs_omega
      · simp only [List.length_cons, List.length_nil] at hk; omega
    · have e0 := he 0 (by simp); have e1 := he 1 (by simp)
      simp only [List.getD_cons_zero, List.getD_cons_succ] at e0 e1
      simp only [swapE]; rw [if_neg (Ne.symm e0), if_neg (Ne.symm e1)]
  have hsl' : SlotsAre m' (frame cfg m) (s2Base m x ++ S2.slots m x .d1) := W6.slots_keepF hfk (by rfl) hsl
  have hC' := W6.cache_keepF hpre (fun j _ hj => hfk j hj) hC
  have g1 : m'.reg (Fin.ofNat 32 1) = ip m (ybs m x) := by
    rd hm' 1; rw [Sym.eval_ptr, W6.envE_base (k := 3) (by simp)]; simp
  have g10 : m'.reg (Fin.ofNat 32 10) = w (x 12 + 1) := by
    rd hm' 10; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval]
    show mh.reg (Fin.ofNat 32 10) + _ = _
    rw [r10, show (BitVec.ofNat 64 1 : Word) = w 1 from rfl, C10553.w_add]
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (x 11 + (x 12 + 1)) + w 11 := by
    rd hm' 11; rw [Sym.eval_ptr, W6.envE_base (k := 1) (by simp), ← Nat.add_assoc, ← s2ip_add]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [BitVec.add_assoc, BitVec.add_assoc, show (w (24 * 1) + w 11 : Word) = BitVec.ofInt 64 35 by decide]
    exact (BitVec.add_assoc _ _ _).symm
  have g12 : m'.reg (Fin.ofNat 32 12) = w (yK m x - (x 12 + 1)) := by
    rd hm' 12; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval]
    show mh.reg (Fin.ofNat 32 12) + _ = _
    rw [r12, W6.wdec (by omega) (by omega), Nat.sub_sub]
  have g21 : m'.reg (Fin.ofNat 32 21) = ip m (x 9) := by
    rd hm' 21; rw [Sym.eval_ptr, W6.envE_base (k := 2) (by simp)]; simp
  have hS1 : slS m m' = slS m mh := W6.slS_keepF hfk
  have k184 : sN2 184 m m' = sN2 184 m mh := W6.sN2_keepF hfk
  have k264 : sN2 264 m m' = sN2 264 m mh := W6.sN2_keepF hfk
  have k272 : sN2 272 m m' = sN2 272 m mh := W6.sN2_keepF hfk
  have k312 : sN2 312 m m' = sN2 312 m mh := W6.sN2_keepF hfk
  have k328 : sN2 328 m m' = sN2 328 m mh := W6.sN2_keepF hfk
  have k336 : sN2 336 m m' = sN2 336 m mh := W6.sN2_keepF hfk
  have k344 : sN2 344 m m' = sN2 344 m mh := W6.sN2_keepF hfk
  have q12 := s2rN r12 (by omega)
  have q12' := s2rN g12 (by omega)
  refine ExitGoal.at_cut (by rfl)
    ⟨S2.cs2d1, (Plan.getElem!_mem _ (i := 392) (by decide) : S2.cs2d1 ∈ _), ?_, ?_, ?_⟩
  · exact he
  · exact s2F_of (ph := .d1) (s2vars (W6.set12 x (x 12 + 1))) (s2vars_tail _) hpre he hcm hlv hip hsl'
      ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', hC', hD, hS, hM,
        by show swapE G (ybs m x + x 12) (x 11 + x 12) = bswapG Gr (ybs m x) (x 11) (x 12 + 1)
           rw [hGe, ← bswapG_succ Gr hK (.inl hsep)],
        show x 12 + 1 < yK m x from hk1, hCh, show 0 < x 12 + 1 by omega, hne⟩
      ⟨g1, g10, g11, g12, g21, trivial⟩ h8
  · show S2.bud m m' .d1 ≤ S2.bud m mh .d1 - (91 - 0)
    simp only [S2.bud, bF2, bI0, bE2]
    rw [hS1, k184, k264, k272, k312, k328, k336, k344, q12, q12']
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_578c_a2_0 :
    LeafGoal B9057.plan B9057.plan.cuts[393]! (B9057.plan.leavesAlt addr% B9057 + 0x578c 2)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s2F_A8 hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hC, hD, hS, hM, hGe, hK, hCh, h0, hbq⟩ := hP
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := s2d_nums hlv hip hctx hD hM hK
  rw [h0, Nat.add_zero] at n3 n4
  have hr' := hr
  simp only [S2.regs, RegsAre] at hr'
  obtain ⟨r1, r10, r11, r12, r21, -⟩ := hr'
  have hE : envD2 m mh = W6.envE m mh [ybs m x, x 9] := by
    simp only [envD2, W6.envE, List.map_cons, List.map_nil]
    rw [show (1 : Fin 32) = Fin.ofNat 32 1 from rfl, r1, show (21 : Fin 32) = Fin.ofNat 32 21 from rfl, r21]
  have hK2 := W6.yK2 hip
  have hl28 := lvLen hpre
  have hKe := s2K_le hlv hip
  have hel := (C10553.pair_bounds hlv hip.2.2).2.2.1
  have hel' : ye m x ≤ len m := hel
  refine ⟨by simp, by simp only [cs2, S2.bud, bE2]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.cs2d2, cs2, S2.env] at hm' he hso
  simp only [ExitOk] at he
  rw [hE] at hm' hso
  have hlt : ∀ e ∈ [ybs m x, x 9], e < len m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl) <;> omega
  obtain ⟨hcm, hw, hch, hhi⟩ := W6.pstep (σ := fun r => r)
    hpre hcom hm' rfl hso (by simp only [List.length_cons, List.length_nil]; decide)
    (by simp only [List.length_cons, List.length_nil]; decide) (lo := 0) (by omega) (by decide) rfl rfl hlt hs
  have hfk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) :=
    fun j hj => hhi j (Nat.zero_le _) hj
  have hs' : SliceIs cfg.E (len m) (ptr m) m' G := by
    refine W6.slice_of (σ := fun r => r) hpre hlt hs hw hch (by rw [cfg_fs]; omega) (fun k hk o ho => ?_)
      (fun e _ o _ => rfl)
    rw [Nat.add_sub_cancel, W6.getD_lt hk]
  have hsl' : SlotsAre m' (frame cfg m) (s2Base m x ++ S2.slots m x .d3) := W6.slots_keepF hfk (by rfl) hsl
  have hC' := W6.cache_keepF hpre (fun j _ hj => hfk j hj) hC
  have g1 : m'.reg (Fin.ofNat 32 1) = ip m (ybs m x) := by
    rd hm' 1; rw [Sym.eval_ptr, W6.envE_base (k := 0) (by simp)]; simp
  have g10 : m'.reg (Fin.ofNat 32 10) = w 1 := by rd hm' 10; rfl
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (x 11 + 1) + w 11 := by
    rd hm' 11; rw [Sym.eval_ptr, W6.envE_base (k := 0) (by simp), hbq, ← s2ip_add]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [BitVec.add_assoc, BitVec.add_assoc, show (w (24 * 1) + w 11 : Word) = BitVec.ofInt 64 35 by decide]
    exact (BitVec.add_assoc _ _ _).symm
  have g12 : m'.reg (Fin.ofNat 32 12) = w (yK m x - 1) := by
    rd hm' 12; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval]
    show mh.reg (Fin.ofNat 32 12) + _ = _
    rw [r12, h0, Nat.sub_zero]; exact W6.wdec (by omega) (by omega)
  have g21 : m'.reg (Fin.ofNat 32 21) = ip m (x 9) := by
    rd hm' 21; rw [Sym.eval_ptr, W6.envE_base (k := 1) (by simp)]; simp
  have hS1 : slS m m' = slS m mh := W6.slS_keepF hfk
  have k184 : sN2 184 m m' = sN2 184 m mh := W6.sN2_keepF hfk
  have k264 : sN2 264 m m' = sN2 264 m mh := W6.sN2_keepF hfk
  have k272 : sN2 272 m m' = sN2 272 m mh := W6.sN2_keepF hfk
  have k312 : sN2 312 m m' = sN2 312 m mh := W6.sN2_keepF hfk
  have k328 : sN2 328 m m' = sN2 328 m mh := W6.sN2_keepF hfk
  have k336 : sN2 336 m m' = sN2 336 m mh := W6.sN2_keepF hfk
  have k344 : sN2 344 m m' = sN2 344 m mh := W6.sN2_keepF hfk
  have q12 := s2rN r12 (by omega)
  have q12' := s2rN g12 (by omega)
  refine ExitGoal.at_cut (by rfl)
    ⟨S2.cs2d3, (Plan.getElem!_mem _ (i := 394) (by decide) : S2.cs2d3 ∈ _), ?_, ?_, ?_⟩
  · exact he
  · exact s2F_of (ph := .d3) (s2vars (W6.set12 x 1)) (s2vars_tail _) hpre he hcm hlv hip hsl'
      ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', hC', hD, hS, hM,
        by show G = bswapG Gr (ybs m x) (x 11) 1
           rw [hGe, hbq, bswapG_self, bswapG_self],
        show 1 < yK m x by omega, hCh, show 0 < 1 by omega, hbq⟩
      ⟨g1, g10, g11, g12, g21, trivial⟩ h8
  · show S2.bud m m' .d3 ≤ S2.bud m mh .d2 - (91 - 0)
    simp only [S2.bud, bF2, bI0, bE2]
    rw [hS1, k184, k264, k272, k312, k328, k336, k344, q12, q12', h0]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_578c_a3_0 :
    LeafGoal B9057.plan B9057.plan.cuts[394]! (B9057.plan.leavesAlt addr% B9057 + 0x578c 3)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s2F_A8 hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hC, hD, hS, hM, hGe, hK, hCh, hk0, hbq⟩ := hP
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := s2d_nums hlv hip hctx hD hM hK
  have hl28 := lvLen hpre
  have hr' := hr
  simp only [S2.regs, RegsAre] at hr'
  obtain ⟨r1, r10, r11, r12, r21, -⟩ := hr'
  have eC : dCur mh = ip m (ybs m x + x 12) := by
    unfold dCur
    rw [show (1 : Fin 32) = Fin.ofNat 32 1 from rfl, r1, show (10 : Fin 32) = Fin.ofNat 32 10 from rfl, r10]
    simp only [w, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact s2ip_add _ _
  have hE : envD3 m mh = W6.envE m mh [ybs m x + x 12, x 9, ybs m x] := by
    simp only [envD3, W6.envE, List.map_cons, List.map_nil, eC]
    rw [show (1 : Fin 32) = Fin.ofNat 32 1 from rfl, r1, show (21 : Fin 32) = Fin.ofNat 32 21 from rfl, r21]
  have hKe := s2K_le hlv hip
  have hel := (C10553.pair_bounds hlv hip.2.2).2.2.1
  have hel' : ye m x ≤ len m := hel
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc0
  change (mh.reg (Fin.ofNat 32 12) + BitVec.ofNat 64 18446744073709551615 != BitVec.ofNat 64 0) = true at hc0
  rw [r12, W6.wdec (by omega) (by omega)] at hc0
  have hk1 : x 12 + 1 < yK m x := by
    rcases Nat.lt_or_ge (x 12 + 1) (yK m x) with h | h
    · exact h
    · rw [show yK m x - x 12 - 1 = 0 by omega] at hc0; exact absurd hc0 (by decide)
  refine ⟨by simp, by simp only [cs2, S2.bud, bE2]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.cs2d3, cs2, S2.env] at hm' he hso
  simp only [ExitOk] at he
  rw [hE] at hm' hso
  have hlt : ∀ e ∈ [ybs m x + x 12, x 9, ybs m x], e < len m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl | rfl) <;> omega
  obtain ⟨hcm, hw, hch, hhi⟩ := W6.pstep (σ := fun r => r)
    hpre hcom hm' rfl hso (by simp only [List.length_cons, List.length_nil]; decide)
    (by simp only [List.length_cons, List.length_nil]; decide) (lo := 0) (by omega) (by decide) rfl rfl hlt hs
  have hfk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) :=
    fun j hj => hhi j (Nat.zero_le _) hj
  have hs' : SliceIs cfg.E (len m) (ptr m) m' G := by
    refine W6.slice_of (σ := fun r => r) hpre hlt hs hw hch (by rw [cfg_fs]; omega) (fun k hk o ho => ?_)
      (fun e _ o _ => rfl)
    rw [Nat.add_sub_cancel, W6.getD_lt hk]
  have hsl' : SlotsAre m' (frame cfg m) (s2Base m x ++ S2.slots m x .d3) := W6.slots_keepF hfk (by rfl) hsl
  have hC' := W6.cache_keepF hpre (fun j _ hj => hfk j hj) hC
  have g1 : m'.reg (Fin.ofNat 32 1) = ip m (ybs m x) := by
    rd hm' 1; rw [Sym.eval_ptr, W6.envE_base (k := 2) (by simp)]; simp
  have g10 : m'.reg (Fin.ofNat 32 10) = w (x 12 + 1) := by
    rd hm' 10; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval]
    show mh.reg (Fin.ofNat 32 10) + _ = _
    rw [r10, show (BitVec.ofNat 64 1 : Word) = w 1 from rfl, C10553.w_add]
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (x 11 + (x 12 + 1)) + w 11 := by
    rd hm' 11; rw [Sym.eval_ptr, W6.envE_base (k := 0) (by simp), hbq, ← Nat.add_assoc, ← s2ip_add]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [BitVec.add_assoc, BitVec.add_assoc, show (w (24 * 1) + w 11 : Word) = BitVec.ofInt 64 35 by decide]
    exact (BitVec.add_assoc _ _ _).symm
  have g12 : m'.reg (Fin.ofNat 32 12) = w (yK m x - (x 12 + 1)) := by
    rd hm' 12; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval]
    show mh.reg (Fin.ofNat 32 12) + _ = _
    rw [r12, W6.wdec (by omega) (by omega), Nat.sub_sub]
  have g21 : m'.reg (Fin.ofNat 32 21) = ip m (x 9) := by
    rd hm' 21; rw [Sym.eval_ptr, W6.envE_base (k := 1) (by simp)]; simp
  have hS1 : slS m m' = slS m mh := W6.slS_keepF hfk
  have k184 : sN2 184 m m' = sN2 184 m mh := W6.sN2_keepF hfk
  have k264 : sN2 264 m m' = sN2 264 m mh := W6.sN2_keepF hfk
  have k272 : sN2 272 m m' = sN2 272 m mh := W6.sN2_keepF hfk
  have k312 : sN2 312 m m' = sN2 312 m mh := W6.sN2_keepF hfk
  have k328 : sN2 328 m m' = sN2 328 m mh := W6.sN2_keepF hfk
  have k336 : sN2 336 m m' = sN2 336 m mh := W6.sN2_keepF hfk
  have k344 : sN2 344 m m' = sN2 344 m mh := W6.sN2_keepF hfk
  have q12 := s2rN r12 (by omega)
  have q12' := s2rN g12 (by omega)
  refine ExitGoal.at_cut (by rfl)
    ⟨S2.cs2d3, (Plan.getElem!_mem _ (i := 394) (by decide) : S2.cs2d3 ∈ _), ?_, ?_, ?_⟩
  · exact he
  · exact s2F_of (ph := .d3) (s2vars (W6.set12 x (x 12 + 1))) (s2vars_tail _) hpre he hcm hlv hip hsl'
      ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', hC', hD, hS, hM,
        by show G = bswapG Gr (ybs m x) (x 11) (x 12 + 1)
           rw [hGe, hbq, bswapG_self, bswapG_self],
        show x 12 + 1 < yK m x from hk1, hCh, show 0 < x 12 + 1 by omega, hbq⟩
      ⟨g1, g10, g11, g12, g21, trivial⟩ h8
  · show S2.bud m m' .d3 ≤ S2.bud m mh .d3 - (91 - 0)
    simp only [S2.bud, bF2, bI0, bE2]
    rw [hS1, k184, k264, k272, k312, k328, k336, k344, q12, q12']
    omega

end ZesuExec.Fn.SortBlock.C9057
