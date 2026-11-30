import ZesuExec.Fn.SortBlock.C9057.IpS2Leaves2
import ZesuExec.Image.Names

/-!
# `sort.block.block__anon_9057`: the drop's `blockSwap(blockA.start, minA, K)` loop, infeasible exits (S33 wave 2, W6)

`B9057+0x578c` (`S2.SD0`–`SD3`, alts 0–3). The loop leaves with `a2 = K − a0 = 1`: never from
`a0 = 0` (`d0`, `d2`), since `block_size ≥ 2` (`W6.yK2`), so leaves 1–7 of alts 0 and 2 are
infeasible by arithmetic. From `a0 ≥ 1` (`d1`, `d3`): the exit to `B9057+0x5c7c` needs
`lastA.end − lastA.start ≥ 513` and `lastA.end = lastA.start` (arithmetic); the call of
`mergeInPlace` needs `lastA`'s length `> 512` and `buffer2` empty, but `ll ≤ K` and `512 < K`
gives `buffer2` nonempty (`PairOk`; arithmetic on buffer2's slots 88/96).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (SlotsAre)
open ZesuExec.Fn.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS)
open ZesuExec.Fn.SortBlock.C9057.S2

set_option maxRecDepth 8000

namespace W6

theorem blk2 {L s : Nat} (hs : IsSqrt L s) (hL : 512 ≤ L) : 2 ≤ ipBlk L s := by
  have h22 := sqrt_ge hs hL
  have hB : ipBuf L s ≤ L := by
    unfold ipBuf
    have : L / s ≤ L / 2 := Nat.div_le_div_left (by omega) (by omega)
    omega
  unfold ipBlk
  have : 1 ≤ L / ipBuf L s := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).2 (by simpa using hB)
  omega

/-- `block_size ≥ 2`. -/
theorem yK2 {m : Machine} {x : Vars} (hip : IpOk9 m (x 0) (x 1) (x 3) (x 2)) : 2 ≤ yK m x := by
  have hK : yK m x = ipBlk (lS m (x 1) (x 0)) (x 3) := rfl
  rw [hK]
  have h1 := hip.1
  have h2 := hip.2.1
  exact blk2 h2 h1

theorem yll_le {m : Machine} {x : Vars} (hK : 0 < yK m x) : yll m x ≤ yK m x := by
  simp only [yll, RPar.ll]
  split
  · exact Nat.le_of_lt (Nat.mod_lt _ hK)
  · exact Nat.le_refl _

theorem wm1 {k : Nat} (h2 : 2 ≤ k) (hl : k < 2 ^ 64) :
    (w k + BitVec.ofNat 64 18446744073709551615 == BitVec.ofNat 64 0) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_add] at this
  simp only [w, BitVec.toNat_ofNat] at this
  omega

/-- The loop's exit needs `a2 = 1`. -/
theorem dExit {mh : Machine} {env : Env} {k : Nat} (h2 : 2 ≤ k) (hl : k < 2 ^ 64)
    (r12 : mh.reg (Fin.ofNat 32 12) = w k) (hv : env.vars 12 = mh.reg (Fin.ofNat 32 12))
    (hc : SBool.eval env (SBool.eq (Sym.bin BinOp.add (Sym.var 12) (Sym.lit 18446744073709551615))
      (Sym.lit 0)) = true) : False := by
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, hv, r12] at hc
  rw [wm1 h2 hl] at hc
  exact Bool.false_ne_true hc

/-- `a0 = 0` (`d0`): `a2 = K ≥ 2`, the loop does not exit. -/
theorem d0Exit {m mh : Machine} (hA : (s2F .d0).A m mh)
    (hc : SBool.eval (S2.env m mh .d0) (SBool.eq (Sym.bin BinOp.add (Sym.var 12) (Sym.lit 18446744073709551615))
      (Sym.lit 0)) = true) : False := by
  obtain ⟨x, hpre, -, -, hlv, hip, -, hP, hr⟩ := s2F_A hA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h0, -⟩ := hP
  simp only [S2.regs, RegsAre] at hr
  obtain ⟨-, -, -, r12, -⟩ := hr
  have := lvLen hpre
  have := s2K_le hlv hip
  have := (C10553.pair_bounds hlv hip.2.2).2.2.1
  rw [h0, Nat.sub_zero] at r12
  exact dExit (yK2 hip) (by simp only [ye] at *; omega) r12 rfl hc

/-- `a0 = 0` (`d2`). -/
theorem d2Exit {m mh : Machine} (hA : (s2F .d2).A m mh)
    (hc : SBool.eval (S2.env m mh .d2) (SBool.eq (Sym.bin BinOp.add (Sym.var 12) (Sym.lit 18446744073709551615))
      (Sym.lit 0)) = true) : False := by
  obtain ⟨x, hpre, -, -, hlv, hip, -, hP, hr⟩ := s2F_A hA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h0, -⟩ := hP
  simp only [S2.regs, RegsAre] at hr
  obtain ⟨-, -, -, r12, -⟩ := hr
  have := lvLen hpre
  have := s2K_le hlv hip
  have := (C10553.pair_bounds hlv hip.2.2).2.2.1
  rw [h0, Nat.sub_zero] at r12
  exact dExit (yK2 hip) (by simp only [ye] at *; omega) r12 rfl hc

/-- `lastA.end − lastA.start ≥ 513` with `lastA.end = lastA.start`: no. -/
theorem geEq {env : Env} {A B : Sym}
    (c1 : (!BitVec.ult (Sym.eval env (Sym.bin BinOp.sub A B)) (Sym.eval env (Sym.lit 513))) = true)
    (c4 : (Sym.eval env A == Sym.eval env B) = true) : False := by
  rw [beq_iff_eq] at c4
  simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, c4, BitVec.sub_self] at c1
  exact absurd c1 (by decide)

/-- `mergeInPlace`'s call needs `lastA`'s length `> 512` (slots 304/328) and `buffer2` empty
(slots 88/96); `ll ≤ K` and `512 < K → buffer2` nonempty. -/
theorem mipCore {m mh : Machine} {env : Env} {x : Vars} {G1 Gp : Nat → Nat → Byte}
    (hb : ∀ j, env.byte0 0 j = (mh.mem (frame cfg m + w j)).getD 0)
    (hctx : S2Ctx m x G1 Gp) (hl : yla m x + yll m x < 2 ^ 32) (hbe : (s2P m x).b2e < 2 ^ 32)
    (hsl : SlotsAre mh (frame cfg m) (s2Base m x ++ S2.slots m x .d1))
    (c1 : (!BitVec.ult (Sym.eval env (Sym.bin BinOp.sub (Sym.init 0 304 8) (Sym.init 0 328 8)))
      (Sym.eval env (Sym.lit 513))) = true)
    (c2 : (Sym.eval env (Sym.init 0 88 8) == Sym.eval env (Sym.init 0 96 8)) = true) : False := by
  have e304 : (Sym.init 0 304 8).eval env = w (yla m x + yll m x) :=
    C10553.init_frame hb (hsl.get (by simp [S2.slots, s2Head]))
  have e328 : (Sym.init 0 328 8).eval env = w (yla m x) :=
    C10553.init_frame hb (hsl.get (by simp [S2.slots, s2Head]))
  have e88 : (Sym.init 0 88 8).eval env = w (s2P m x).b2e :=
    C10553.init_frame hb (hsl.get (by simp [s2Base, ip3S]))
  have e96 : (Sym.init 0 96 8).eval env = w (s2P m x).b2s :=
    C10553.init_frame hb (hsl.get (by simp [s2Base, ip3S]))
  have hK := (s2_pair hctx).1
  have hb2 := (s2_pair hctx).2.2.2.2.1
  obtain ⟨-, -, hP⟩ := hctx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h512⟩ := hP
  have hll := yll_le (m := m) (x := x) hK
  simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, e304, e328] at c1
  rw [e88, e96, beq_iff_eq] at c2
  have t1 : (w (yla m x + yll m x) - w (yla m x)).toNat = yll m x := by
    rw [BitVec.toNat_sub]; simp only [w, BitVec.toNat_ofNat]; omega
  have g1 : 513 ≤ yll m x := by
    simp only [BitVec.ult, t1, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    simp only [BitVec.toNat_ofNat] at c1
    omega
  have q1 : (s2P m x).b2e = b2e m (x 0) (x 1) (x 3) := rfl
  have q2 : (s2P m x).b2s = b2s m (x 0) (x 1) (x 3) := rfl
  have q3 : (s2P m x).K = yK m x := rfl
  have q4 : yb2s m x = b2s m (x 0) (x 1) (x 3) := rfl
  have g2 : (s2P m x).b2e = (s2P m x).b2s := by
    have := congrArg BitVec.toNat c2; simp only [w, BitVec.toNat_ofNat] at this; omega
  have := h512 (by omega)
  omega

theorem d1Mip {m mh : Machine} (hA : (s2F .d1).A m mh)
    (c1 : (!BitVec.ult (Sym.eval (S2.env m mh .d1) (Sym.bin BinOp.sub (Sym.init 0 304 8) (Sym.init 0 328 8)))
      (Sym.eval (S2.env m mh .d1) (Sym.lit 513))) = true)
    (c2 : (Sym.eval (S2.env m mh .d1) (Sym.init 0 88 8) == Sym.eval (S2.env m mh .d1) (Sym.init 0 96 8)) = true) :
    False := by
  obtain ⟨x, hpre, -, -, hlv, hip, hsl, hP, -⟩ := s2F_A hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, -, -, hD, -, hM, -, hK, -⟩ := hP
  obtain ⟨n1, n2, n3, n4, -⟩ := s2d_nums hlv hip hctx hD hM hK
  have := lvLen hpre
  have := (s2_pair hctx).2.2.2.2.2.1
  have hbs : ybs m x = yla m x + yll m x + x 4 := rfl
  exact mipCore (fun _ => rfl) hctx (by omega) (by omega) hsl c1 c2

theorem d3Mip {m mh : Machine} (hA : (s2F .d3).A m mh)
    (c1 : (!BitVec.ult (Sym.eval (S2.env m mh .d3) (Sym.bin BinOp.sub (Sym.init 0 304 8) (Sym.init 0 328 8)))
      (Sym.eval (S2.env m mh .d3) (Sym.lit 513))) = true)
    (c2 : (Sym.eval (S2.env m mh .d3) (Sym.init 0 88 8) == Sym.eval (S2.env m mh .d3) (Sym.init 0 96 8)) = true) :
    False := by
  obtain ⟨x, hpre, -, -, hlv, hip, hsl, hP, -⟩ := s2F_A hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, -, -, hD, -, hM, -, hK, -⟩ := hP
  obtain ⟨n1, n2, n3, n4, -⟩ := s2d_nums hlv hip hctx hD hM hK
  have := lvLen hpre
  have := (s2_pair hctx).2.2.2.2.2.1
  have hbs : ybs m x = yla m x + yll m x + x 4 := rfl
  exact mipCore (fun _ => rfl) hctx (by omega) (by omega) hsl c1 c2

end W6

/-! ## Alt 0 (`d0`) and alt 2 (`d2`): exits 1–7 need `K = 1` -/

theorem B9057.leaf_578c_1 : LeafGoal B9057.plan B9057.plan.cuts[339]! (B9057.plan.leaves addr% B9057 + 0x578c)[1]! := by
  leaf_intro
  intro m mh hA hc
  exact (W6.d0Exit hA (hc _ List.mem_cons_self)).elim

theorem B9057.leaf_578c_2 : LeafGoal B9057.plan B9057.plan.cuts[339]! (B9057.plan.leaves addr% B9057 + 0x578c)[2]! := by
  leaf_intro
  intro m mh hA hc
  exact (W6.d0Exit hA (hc _ List.mem_cons_self)).elim

theorem B9057.leaf_578c_3 : LeafGoal B9057.plan B9057.plan.cuts[339]! (B9057.plan.leaves addr% B9057 + 0x578c)[3]! := by
  leaf_intro
  intro m mh hA hc
  exact (W6.d0Exit hA (hc _ List.mem_cons_self)).elim

theorem B9057.leaf_578c_4 : LeafGoal B9057.plan B9057.plan.cuts[339]! (B9057.plan.leaves addr% B9057 + 0x578c)[4]! := by
  leaf_intro
  intro m mh hA hc
  exact (W6.d0Exit hA (hc _ List.mem_cons_self)).elim

theorem B9057.leaf_578c_5 : LeafGoal B9057.plan B9057.plan.cuts[339]! (B9057.plan.leaves addr% B9057 + 0x578c)[5]! := by
  leaf_intro
  intro m mh hA hc
  exact (W6.d0Exit hA (hc _ List.mem_cons_self)).elim

theorem B9057.leaf_578c_6 : LeafGoal B9057.plan B9057.plan.cuts[339]! (B9057.plan.leaves addr% B9057 + 0x578c)[6]! := by
  leaf_intro
  intro m mh hA hc
  exact (W6.d0Exit hA (hc _ List.mem_cons_self)).elim

theorem B9057.leaf_578c_7 : LeafGoal B9057.plan B9057.plan.cuts[339]! (B9057.plan.leaves addr% B9057 + 0x578c)[7]! := by
  leaf_intro
  intro m mh hA hc
  exact (W6.d0Exit hA (hc _ List.mem_cons_self)).elim

theorem B9057.leaf_578c_a2_1 :
    LeafGoal B9057.plan B9057.plan.cuts[393]! (B9057.plan.leavesAlt addr% B9057 + 0x578c 2)[1]! := by
  leaf_intro
  intro m mh hA hc
  exact (W6.d2Exit hA (hc _ List.mem_cons_self)).elim

theorem B9057.leaf_578c_a2_2 :
    LeafGoal B9057.plan B9057.plan.cuts[393]! (B9057.plan.leavesAlt addr% B9057 + 0x578c 2)[2]! := by
  leaf_intro
  intro m mh hA hc
  exact (W6.d2Exit hA (hc _ List.mem_cons_self)).elim

theorem B9057.leaf_578c_a2_3 :
    LeafGoal B9057.plan B9057.plan.cuts[393]! (B9057.plan.leavesAlt addr% B9057 + 0x578c 2)[3]! := by
  leaf_intro
  intro m mh hA hc
  exact (W6.d2Exit hA (hc _ List.mem_cons_self)).elim

theorem B9057.leaf_578c_a2_4 :
    LeafGoal B9057.plan B9057.plan.cuts[393]! (B9057.plan.leavesAlt addr% B9057 + 0x578c 2)[4]! := by
  leaf_intro
  intro m mh hA hc
  exact (W6.d2Exit hA (hc _ List.mem_cons_self)).elim

theorem B9057.leaf_578c_a2_5 :
    LeafGoal B9057.plan B9057.plan.cuts[393]! (B9057.plan.leavesAlt addr% B9057 + 0x578c 2)[5]! := by
  leaf_intro
  intro m mh hA hc
  exact (W6.d2Exit hA (hc _ List.mem_cons_self)).elim

theorem B9057.leaf_578c_a2_6 :
    LeafGoal B9057.plan B9057.plan.cuts[393]! (B9057.plan.leavesAlt addr% B9057 + 0x578c 2)[6]! := by
  leaf_intro
  intro m mh hA hc
  exact (W6.d2Exit hA (hc _ List.mem_cons_self)).elim

theorem B9057.leaf_578c_a2_7 :
    LeafGoal B9057.plan B9057.plan.cuts[393]! (B9057.plan.leavesAlt addr% B9057 + 0x578c 2)[7]! := by
  leaf_intro
  intro m mh hA hc
  exact (W6.d2Exit hA (hc _ List.mem_cons_self)).elim

/-! ## Alts 1 and 3 (`a0 ≥ 1`): the exit to `B9057+0x5c7c` and the call of `mergeInPlace` -/

theorem B9057.leaf_578c_a1_2 :
    LeafGoal B9057.plan B9057.plan.cuts[392]! (B9057.plan.leavesAlt addr% B9057 + 0x578c 1)[2]! := by
  leaf_intro
  intro m mh hA hc
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
  obtain ⟨-, c1, -, -, c4⟩ := hc
  exact (W6.geEq c1 c4).elim

theorem B9057.leaf_578c_a1_4 :
    LeafGoal B9057.plan B9057.plan.cuts[392]! (B9057.plan.leavesAlt addr% B9057 + 0x578c 1)[4]! := by
  leaf_intro
  intro m mh hA hc
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
  obtain ⟨-, c1, c2⟩ := hc
  exact (W6.d1Mip hA c1 c2).elim

theorem B9057.leaf_578c_a3_2 :
    LeafGoal B9057.plan B9057.plan.cuts[394]! (B9057.plan.leavesAlt addr% B9057 + 0x578c 3)[2]! := by
  leaf_intro
  intro m mh hA hc
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
  obtain ⟨-, c1, -, -, c4⟩ := hc
  exact (W6.geEq c1 c4).elim

theorem B9057.leaf_578c_a3_4 :
    LeafGoal B9057.plan B9057.plan.cuts[394]! (B9057.plan.leavesAlt addr% B9057 + 0x578c 3)[4]! := by
  leaf_intro
  intro m mh hA hc
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
  obtain ⟨-, c1, c2⟩ := hc
  exact (W6.d3Mip hA c1 c2).elim

end ZesuExec.Fn.SortBlock.C9057
