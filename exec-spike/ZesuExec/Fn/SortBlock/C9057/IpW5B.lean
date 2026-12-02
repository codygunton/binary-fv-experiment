import ZesuExec.Fn.SortBlock.C9057.IpW5A

/-!
# `sort.block.block__anon_9057`: a redistribution step done (S33 wave 2, W5; plan 378)

`B9057+0x798c` (`rn`): `rd_step` moves the state one step on (`bS' = bS + (idx - be) + 1`,
`cnt' = cnt - 1`, the items `rdRot bS cnt idx Gi`); `cnt' = 0` → `pull[0]` done (`rd_done`), else
the next step's head `B9057+0x79e0`.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs revAt rev)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR sS sR w_ult w_add)

set_option maxRecDepth 8000

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

namespace W5

/-- A redistribution step done, in this copy's terms. -/
theorem rdS9_step {m : Machine} {g D s a b c : Nat} {Gs Gi : Nat → Nat → Byte}
    (hrs : RdS9 m g D s Gs Gi a b) (hb0 : 0 < b) (hbl : Below9 Gi a (a + b) c)
    (hnb : NotBelow9 m g D Gi a c) (habc : a + b ≤ c) (hcE : c ≤ iE9 m D g) :
    RdS9 m g D s Gs (rdRot a b c Gi) (a + (c - (a + b)) + 1) (b - 1) :=
  ⟨hrs.1, rd_step hrs.2.1 hb0 habc hcE hbl hnb, by have := hrs.2.2; omega⟩


/-- The next `bS`: `bS + 1 - be + idx`. -/
theorem w_nextS {a b c : Nat} (hab : a + b ≤ c) :
    w a + BitVec.ofNat 64 1 - w (a + b) + w c = w (a + (c - (a + b)) + 1) := by
  rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]
  have key : w (a + (c - (a + b)) + 1) + w (a + b) = w (a + 1) + w c := by
    rw [w_add, w_add]; congr 1; omega
  generalize w (a + (c - (a + b)) + 1) = r at key ⊢
  generalize w (a + b) = y at key ⊢
  generalize w (a + 1) = x at key ⊢
  generalize w c = z at key ⊢
  bv_omega

/-- The next `cnt`: `-(bS + 1 - be)`. -/
theorem w_nextC {a b : Nat} (hb : 1 ≤ b) :
    BitVec.ofNat 64 0 - (w a + BitVec.ofNat 64 1 - w (a + b)) = w (b - 1) := by
  rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]
  have key : w (a + 1) + w (b - 1) = w (a + b) := by rw [w_add]; congr 1; omega
  generalize w (a + b) = y at key ⊢
  generalize w (a + 1) = x at key ⊢
  generalize w (b - 1) = r at key ⊢
  bv_omega

/-- `2·cnt - 2`. -/
theorem w_next2 {b : Nat} (hb : 1 ≤ b) :
    w (2 * b) + BitVec.ofNat 64 18446744073709551614 = w (2 * (b - 1)) := by
  have key : w (2 * (b - 1)) + w 2 = w (2 * b) := by rw [w_add]; congr 1; omega
  generalize w (2 * b) = x at key ⊢
  generalize w (2 * (b - 1)) = r at key ⊢
  rw [show w 2 = BitVec.ofNat 64 2 from rfl] at key
  bv_omega

end W5

set_option maxHeartbeats 400000 in
theorem B9057.leaf_798c_0 : LeafGoal B9057.plan B9057.plan.cuts[378]! (B9057.plan.leaves addr% B9057 + 0x798c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, hs⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have hbF := hrd.2.2
  have s376 : (Sym.init 0 376 8).eval (envF cfg m mh) = w a := lvSlot hsl (by simp [S5.slots])
  have s328 : (Sym.init 0 328 8).eval (envF cfg m mh) = w (a + b) := lvSlot hsl (by simp [S5.slots])
  have s248 : (Sym.init 0 248 8).eval (envF cfg m mh) = ptr m := lvSlot hsl (by simp [s5B, i1B, Lv.slots, lvBase])
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s376, s328, beq_iff_eq] at c1
  have hb1 : b = 1 := by
    have := congrArg BitVec.toNat c1
    simp only [w, BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega
  have hst' := W5.rdS9_step hrd hb0 hbl hnb hbc hcE
  rw [show b - 1 = 0 by omega] at hst'
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hsl' : SlotsAre m' (frame cfg m) (s5B m g D s ++ S5.slots m 0 b c .pd) :=
    SlotsAre.same hall (slots_sub (fun p hp => by
      simp only [S5.slots, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      rcases hp with h | h <;> simp [h]) hsl)
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := by rd hm' 27; exact s248
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, 0, b, c, d, hpre, he, hst.1, hlv, hok, hsl',
      ⟨Nat.zero_le _, rdRot a b c Gi, rd_done (Nat.mod_lt _ hlv.1) hrd.1 hst'.2.1,
        hs.keep fun _ _ _ _ => hall _⟩, g27, trivial⟩
  · simp only [bS5, bRo5]
    simp only [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28,
      sl9_of hsl' (off := 312) (v := 1 - 0) (by simp [S5.slots]) (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_798c_1 : LeafGoal B9057.plan B9057.plan.cuts[378]! (B9057.plan.leaves addr% B9057 + 0x798c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hrd, hb0, hbl, hnb, hbc, hcE⟩, hs⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have hbF := hrd.2.2
  have hE' := sE_toNat hlv hl28 hrd.1
  have hr' := hr
  simp only [S5.regs, RegsAre] at hr'
  have v := envF_vars cfg m mh
  obtain ⟨r23, -⟩ := hr'
  have s376 : (Sym.init 0 376 8).eval (envF cfg m mh) = w a := lvSlot hsl (by simp [S5.slots])
  have s328 : (Sym.init 0 328 8).eval (envF cfg m mh) = w (a + b) := lvSlot hsl (by simp [S5.slots])
  have s384 : (Sym.init 0 384 8).eval (envF cfg m mh) = w (2 * b) := lvSlot hsl (by simp [S5.slots])
  have s320 : (Sym.init 0 320 8).eval (envF cfg m mh) = pl0 m := lvSlot hsl (by simp [S5.slots])
  have s248 : (Sym.init 0 248 8).eval (envF cfg m mh) = ptr m := lvSlot hsl (by simp [s5B, i1B, Lv.slots, lvBase])
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s376, s328, bne_iff_ne, ne_eq] at c1
  have hb1 : b ≠ 1 := fun h1 => c1 (by rw [h1, show (BitVec.ofNat 64 1) = w 1 from rfl, w_add])
  have hst' := W5.rdS9_step hrd hb0 hbl hnb hbc hcE
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hsl' : SlotsAre m' (frame cfg m) (s5B m g D s ++ S5.slots m (a + (c - (a + b)) + 1) (b - 1) c .rl) :=
    SlotsAre.same hall (slots_sub (fun p hp => by
      simp only [S5.slots, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      rcases hp with h | h | h <;> simp [h]) hsl)
  have g12 : m'.reg (Fin.ofNat 32 12) = pl0 m := by rd hm' 12; exact s320
  have g13 : m'.reg (Fin.ofNat 32 13) = w (a + (c - (a + b)) + 1) := by
    rd hm' 13
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 23 (by decide), r23, s376, s328]
    exact W5.w_nextS hbc
  have g19 : m'.reg (Fin.ofNat 32 19) = w (2 * (b - 1)) := by
    rd hm' 19
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s384]
    exact W5.w_next2 (by omega)
  have g23 : m'.reg (Fin.ofNat 32 23) = w (a + (c - (a + b)) + 1 + (b - 1)) := by
    rw [(ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23]; congr 1; omega
  have g26 : m'.reg (Fin.ofNat 32 26) = w (b - 1) := by
    rd hm' 26
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s376, s328]
    exact W5.w_nextC (by omega)
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := by rd hm' 27; exact s248
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, a + (c - (a + b)) + 1, b - 1, c, d, hpre, he, hst.1, hlv, hok, hsl',
      ⟨Gs, rdRot a b c Gi, hst', hs.keep fun _ _ _ _ => hall _, by omega⟩,
      g12, g13, g19, g23, g26, g27, trivial⟩
  · simp only [bS5, bRo5]
    simp only [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28, sE_of hsl', sE_of hsl, hE',
      sl9_of hsl (off := 384) (v := 2 * b) (by simp [S5.slots]) (by omega),
      rg9_of g23 (by omega), rg9_of r23 (by omega), rg9_of g19 (by omega)]
    omega

end ZesuExec.Fn.SortBlock.C9057
