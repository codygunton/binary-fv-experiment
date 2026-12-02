import ZesuExec.Fn.SortBlock.C9057.IpCuts
import ZesuExec.Fn.SortBlock.C9057.QwLeaves6

/-!
# `sort.block.block__anon_9057`: segment 2's leaves, the rolling loop's head (S33)

`B9057+0x5538` → `B9057+0x55f8`: `blockB` stored (264, 272, `&items[blockB.start]` in 24), the items
and cache kept.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe pnn pfl)
open ZesuExec.Fn.SortBlock.C9057.S2

set_option maxRecDepth 8000

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

section
variable {m mh m' : Machine}

theorem s2sN {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) {o v : Nat} (hin : (o, w v) ∈ L)
    (hv : v < 2 ^ 64) : sN2 o m mh = v := by
  unfold sN2; rw [MergeInPlace.u64_frame (SlotsAre.get hs hin)]; simp only [w, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hv

theorem s2rN {r v : Nat} (h : mh.reg (Fin.ofNat 32 r) = w v) (hv : v < 2 ^ 64) : rN2 r mh = v := by
  unfold rN2; rw [h]; simp only [w, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hv

/-- The numbers of a rolling state below `2^28`. -/
theorem s2roll_nums {x : Vars} {G1 Gp Ch G : Nat → Nat → Byte} (hpre : Pre cfg m) (hlv : LvOk m (x 0) (x 1))
    (hip : IpOk9 m (x 0) (x 1) (x 3) (x 2)) (hctx : S2Ctx m x G1 Gp)
    (hR : RollInv cfg.E cfg.key Gp G1 (s2P m x) Ch G (x 4) (x 5) (x 6) (x 9))
    (hB : BlkB (s2P m x) (x 6) (x 7) (x 8)) (h8 : x 8 ≤ (s2P m x).e) :
    ye m x ≤ len m ∧ len m < 2 ^ 28 ∧ x 6 ≤ ye m x ∧ x 7 ≤ x 8 ∧ x 8 ≤ ye m x ∧ yla m x ≤ ybs m x ∧
      ybs m x ≤ x 6 ∧ x 5 ≤ x 4 ∧ ya m x ≤ yla m x := by
  have hl28 := lvLen hpre
  obtain ⟨-, -, hel, -⟩ := C10553.pair_bounds hlv hip.2.2
  have hel' : ye m x ≤ len m := hel
  obtain ⟨hK, hix, hlb, hlbK, hmA, hbe, hbs⟩ := hR.1
  obtain ⟨-, hamA, hmAe, hna, -⟩ := s2_pair (m := m) hctx
  have hbs' : ybs m x + (yn m x - x 9) * yK m x = x 6 := hbs
  have hbe' : x 6 ≤ ye m x := hbe
  refine ⟨hel', hl28, hbe, ?_, h8, ?_, ?_, hlb, ?_⟩
  · rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact Nat.le_min.mpr ⟨by omega, hbe'⟩
    · omega
  · simp only [ybs, yla, RPar.bs]; omega
  · have := Nat.zero_le ((yn m x - x 9) * yK m x); omega
  · simp only [ya, yla, RPar.la]; omega

end

/-! ## `B9057+0x5538` → `B9057+0x55f8` -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5538_0 : LeafGoal B9057.plan B9057.plan.cuts[330]! (B9057.plan.leaves addr% B9057 + 0x5538)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Ch, G, hctx, hs, hC, hR, hB, h8e, hix⟩ := hP
  obtain ⟨hel, hl28, h6e, h78, -, hlabs, hbs6, h54, hala⟩ := s2roll_nums hpre hlv hip hctx hR hB h8e
  have hr' := hr
  simp only [S2.regs, RegsAre] at hr'
  obtain ⟨r1, r11, r12, r13, r15, r19, r20, r23, r24, r26, r27, -⟩ := hr'
  have hS := lvSlS hsl (by simp [s2Base, ip3S, i1B]) hlv hl28
  refine ⟨by simp, by simp only [cs2, S2.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.env] at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g1 : m'.reg (Fin.ofNat 32 1) = w (ybs m x) := by rd hm' 1; rw [Sym.eval_var, v 1 (by decide), r1]
  have g12 : m'.reg (Fin.ofNat 32 12) = pmk m 24 := by rd hm' 12; rw [Sym.eval_var, v 12 (by decide), r12]
  have g13 : m'.reg (Fin.ofNat 32 13) = w (x 9) := by rd hm' 13; rw [Sym.eval_var, v 13 (by decide), r13]
  have g15 : m'.reg (Fin.ofNat 32 15) = w (yla m x + yll m x) := by
    rd hm' 15; rw [Sym.eval_var, v 15 (by decide), r15]
  have g20 : m'.reg (Fin.ofNat 32 20) = w (ylb0 m x) := by rd hm' 20; rw [Sym.eval_var, v 20 (by decide), r20]
  have g23 : m'.reg (Fin.ofNat 32 23) = w (yK m x) := by rd hm' 23; rw [Sym.eval_var, v 23 (by decide), r23]
  have g24 : m'.reg (Fin.ofNat 32 24) = w (x 6) := by rd hm' 24; rw [Sym.eval_var, v 24 (by decide), r24]
  have g26 : m'.reg (Fin.ofNat 32 26) = w (ylb1 m x) := by rd hm' 26; rw [Sym.eval_var, v 26 (by decide), r26]
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := by rd hm' 27; rw [Sym.eval_var, v 27 (by decide), r27]
  have hR8 := hsl.right.1
  have hR328 := hsl.right.2.1
  have b8 : x 8 ≤ ye m x := h8e
  have b7 : x 7 ≤ ye m x := Nat.le_trans h78 b8
  have f24 : FrameU64 m' (frame cfg m) 24 (ip m (x 7)) := by
    refine lvU64Val hm' (by simp) (by rfl) (by decide) ?_
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 11 (by decide), v 27 (by decide),
      r11, r27]
    rw [ix24_eval]; simp only [w, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  have f264 : FrameU64 m' (frame cfg m) 264 (w (x 7)) := by
    refine lvU64Val hm' (by simp) (by rfl) (by decide) ?_
    rw [Sym.eval_var, v 11 (by decide), r11]
  have f272 : FrameU64 m' (frame cfg m) 272 (w (x 8)) := by
    refine lvU64Val hm' (by simp) (by rfl) (by decide) ?_
    rw [Sym.eval_var, v 19 (by decide), r19]
  have hsl' : SlotsAre m' (frame cfg m) (s2Base m x ++ S2.slots m x .e50) :=
    SlotsAre.append (lvSlotsKeep hm' (by simp) (by rfl) hsl.left)
      ⟨lvU64Keep hm' (by simp) (by rfl) hR8, f24, f264, f272, lvU64Keep hm' (by simp) (by rfl) hR328, trivial⟩
  have hC' := cacheKeep9 hm' (by simp) (by rfl) hC
  have hS' := lvSlS hsl' (by simp [s2Base, ip3S, i1B]) hlv hl28
  have e184 := s2sN hsl (o := 184) (v := ye m x) (by simp [s2Base]) (by omega)
  have e184' := s2sN hsl' (o := 184) (v := ye m x) (by simp [s2Base]) (by omega)
  have e328 := s2sN hsl (o := 328) (v := yla m x) (by simp [S2.slots]) (by omega)
  have e328' := s2sN hsl' (o := 328) (v := yla m x) (by simp [S2.slots]) (by omega)
  have e264' := s2sN hsl' (o := 264) (v := x 7) (by simp [S2.slots, s2Loop]) (by omega)
  have e272' := s2sN hsl' (o := 272) (v := x 8) (by simp [S2.slots, s2Loop]) (by omega)
  have q1 := s2rN r1 (by omega)
  have q11 := s2rN r11 (by omega)
  have q19 := s2rN r19 (by omega)
  have q20 := s2rN r20 (by simp only [ylb0]; split <;> omega)
  have q26 := s2rN r26 (by simp only [ylb1]; split <;> omega)
  have q1' := s2rN g1 (by omega)
  have q20' := s2rN g20 (by simp only [ylb0]; split <;> omega)
  have q26' := s2rN g26 (by simp only [ylb1]; split <;> omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s2F_of (ph := .e50) (s2vars x) (s2vars_tail x) hpre he hst.1 hlv hip hsl'
      ⟨G1, Gp, Ch, G, hctx, hs.keep hst.2, hC', hR, hB, h8e, hix⟩
      ⟨g1, g12, g13, g15, g20, g23, g24, g26, g27, trivial⟩
  · simp only [cs2, S2.bud, bF2, bI0]
    rw [hS, hS', e184, e184', e328, e328', e264', e272', q1, q11, q19, q20, q26, q1', q20', q26']
    omega

end ZesuExec.Fn.SortBlock.C9057
