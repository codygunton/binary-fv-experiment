import ZesuExec.Fn.SortBlock.C9057.IpW1Lib
import ZesuExec.Fn.SortBlock.C9057.IpS1Leaves5

/-!
# `sort.block.block__anon_9057`: the tagging loop's last swap into segment 2 (S33 wave 2, W1)

`B9057+0x5118` (`STg`): the last tag swapped (`t + 1 = n`) → `B9057+0x52b4` (`S2.b0c`), `s3 =
min(K, B.length)` by either arm of the `min`.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe pnn pfl)
open ZesuExec.Fn.SortBlock.C9057.S2
open W1

set_option maxRecDepth 8000

namespace W1

/-- The pair's variables `g, D, j, s` as segment 2's `x 0 … x 3`. -/
def pv (g D j s : Nat) : Vars := fun i =>
  if i = 0 then g else if i = 1 then D else if i = 2 then j else if i = 3 then s else 0

theorem pv_tail (g D j s : Nat) : ∀ i, 16 ≤ i → pv g D j s i = 0 := fun i hi => by
  simp only [pv]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

end W1

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5118_1 : LeafGoal B9057.plan B9057.plan.cuts[325]! (B9057.plan.leaves addr% B9057 + 0x5118)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, t, hpre, hpc, hcom, hlv, ⟨hip, ht⟩, hsl, ⟨G1, Gc, hG1, hp, hs, hlt1, hlt⟩, hr⟩ :=
    ip9BF_iff.mp hA
  have hctx : S2Ctx m (pv g D j s) G1 Gc := ⟨hG1, hp, s1_pairOk hpre hlv hip hG1 hp⟩
  obtain ⟨hK0, hamA, hmAe, hna, -, -, -⟩ := s2_pair hctx
  have hl28 := lvLen hpre
  obtain ⟨-, -, hel, -⟩ := C10553.pair_bounds hlv hip.2.2
  simp only [Ip9B.regs, RegsAre] at hr
  obtain ⟨r10, r11, r12, r20, r27, -⟩ := hr
  have hK0' : 0 < iK9 m g D s := hK0
  have hamA' : ia m D g s j ≤ pb m D g j := hamA
  have hmAe' : pb m D g j < pe m D g j := hmAe
  have hel' : pe m D g j ≤ len m := hel
  have hna' : (pb m D g j - ia m D g s j) / iK9 m g D s ≤ ia m D g s j := hna
  have hfK : if9 m g D j s < iK9 m g D s := Nat.mod_lt _ hK0'
  have hf9 : if9 m g D j s = (pb m D g j - ia m D g s j) % iK9 m g D s := rfl
  have hKe' : iK9 m g D s + pb m D g j ≤ pe m D g j := s2K_le (x := pv g D j s) hlv hip
  have h1' := Nat.div_add_mod (pb m D g j - ia m D g s j) (iK9 m g D s)
  have htK : (t + 1) * iK9 m g D s ≤ (pb m D g j - ia m D g s j) / iK9 m g D s * iK9 m g D s :=
    Nat.mul_le_mul_right _ ht
  rw [Nat.add_mul, Nat.one_mul] at htK
  rw [Nat.mul_comm] at h1'
  have s312 : (Sym.init 2 312 8).eval (envTg m mh) = w (iK9 m g D s) :=
    tgSlot hsl (by simp [Ip9B.slots, ip9BS, ip3S])
  have s352 : (Sym.init 2 352 8).eval (envTg m mh) = w (pb m D g j) := tgSlot hsl (by simp [Ip9B.slots])
  have s184 : (Sym.init 2 184 8).eval (envTg m mh) = w (pe m D g j) := tgSlot hsl (by simp [Ip9B.slots])
  have s248 : (Sym.init 2 248 8).eval (envTg m mh) = ptr m :=
    tgSlot hsl (by simp [Ip9B.slots, ip9BS, ip3S, i1B, Lv.slots, lvBase])
  have hc0 := hc _ List.mem_cons_self
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, BinOp.eval, tgVars, r12, s312, s352, s184,
    C10553.w_add] at hc0 hc1
  rw [C10553.w_ult (by unfold if9; omega) (by omega)] at hc0
  rw [w_sub' (by omega) (by omega), C10553.w_ult (by omega) (by omega)] at hc1
  simp at hc0 hc1
  have htn : t + 1 = (pb m D g j - ia m D g s j) / iK9 m g D s := by
    rcases Nat.lt_or_ge (t + 1) ((pb m D g j - ia m D g s j) / iK9 m g D s) with h | h
    · have := Nat.mul_le_mul_right (iK9 m g D s) (show t + 2 ≤ _ from h)
      rw [Nat.add_mul] at this; unfold if9 at hc0; omega
    · omega
  have hb0 : (envTg m mh).base 0 = ip m (ia m D g s j + if9 m g D j s + t * iK9 m g D s) := by
    simp only [envTg, entryEnv, Env.base, List.getD_cons_zero]
    rw [r27, r12, ip]; simp only [w, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by unfold if9; omega)]
  have hb1 : (envTg m mh).base 1 = ip m t := by
    simp only [envTg, entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
    rw [r11]; exact BitVec.add_sub_cancel _ _
  have hS := lvSlS hsl (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
  refine ⟨by simp, by dsimp only; unfold bQ9; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := tgStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl hb0 hb1
    (by unfold if9; omega) (by omega) (by unfold if9; omega) hs
  rw [s1_swG_swapE, tagG_succ Gc hK0' (by unfold if9; omega), htn] at hs'
  have hsl1 := slots_frame hfk s1RotFrame hsl
  have hsl' : SlotsAre m' (frame cfg m) (s2Base m (pv g D j s) ++ S2.slots m (pv g D j s) .b0c) := by
    have hB : SlotsAre m' (frame cfg m) (ip3S m g D s ++ IpH9.slots m g D j .b0 ++
        [(208, w (pe m D g j)), (384, w (24 * ia m D g s j))]) := hsl1.left
    refine SlotsAre.append (SlotsAre.append hB.left
      ⟨SlotsAre.get hsl1 (off := 184) (v := w (pe m D g j)) (by simp [Ip9B.slots]),
        SlotsAre.get hsl1 (off := 208) (v := w (pe m D g j)) (by simp [Ip9B.slots, ip9BS]), trivial⟩)
      ⟨SlotsAre.get hsl1 (off := 328) (v := w (ia m D g s j)) (by simp [Ip9B.slots]),
        SlotsAre.get hsl1 (off := 352) (v := w (pb m D g j)) (by simp [Ip9B.slots]),
        SlotsAre.get hsl1 (off := 376) (v := w (pb m D g j - ia m D g s j)) (by simp [Ip9B.slots]),
        SlotsAre.get hsl1 (off := 336) (v := w (ia m D g s j + if9 m g D j s)) (by simp [Ip9B.slots]),
        SlotsAre.get hsl1 (off := 384) (v := w (24 * ia m D g s j)) (by simp [Ip9B.slots, ip9BS]), trivial⟩
  have g10 := (ZesuExec.Fn.Rotate.reg_at hm' 10).trans r10
  have g20 := (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20
  have g19 : m'.reg (Fin.ofNat 32 19) = w (min (iK9 m g D s) (pe m D g j - pb m D g j)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 19]
    first
      | (simp only [SState.reg, Nat.reduceEqDiff, if_false, List.getD_cons_succ, List.getD_cons_zero,
          s312]; congr 1; omega)
      | (simp only [SState.reg, Nat.reduceEqDiff, if_false, List.getD_cons_succ, List.getD_cons_zero,
          Sym.eval_bin, BinOp.eval, s184, s352]; rw [w_sub' (by omega) (by omega)]; congr 1; omega)
  have hS' := lvSlS hsl1 (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s2F_of (ph := .b0c) (pv g D j s) (pv_tail g D j s) hpre he hcom' hlv hip hsl'
      ⟨G1, Gc, _, hctx, hs', ⟨hlt1, hlt⟩, rfl⟩ ⟨g10, g19, g20, trivial⟩
  · unfold bQ9 bI0
    simp only [S2.bud, bF2, bI0]
    rw [hS, hS', s2sN hsl1 (o := 184) (v := pe m D g j) (by simp [Ip9B.slots]) (by omega),
      s2sN hsl1 (o := 328) (v := ia m D g s j) (by simp [Ip9B.slots]) (by omega),
      s2rN g10 (by unfold if9; omega)]
    have e208 : iS 208 m mh = pe m D g j := by
      unfold iS; rw [MergeInPlace.u64_frame (SlotsAre.get hsl (v := w (pe m D g j))
        (by simp [Ip9B.slots, ip9BS])), C10553.w_toNat (by omega)]
    have e384 : iS 384 m mh = 24 * ia m D g s j := by
      unfold iS; rw [MergeInPlace.u64_frame (SlotsAre.get hsl (v := w (24 * ia m D g s j))
        (by simp [Ip9B.slots, ip9BS])), C10553.w_toNat (by omega)]
    rw [e208, e384]
    unfold if9 at *
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5118_2 : LeafGoal B9057.plan B9057.plan.cuts[325]! (B9057.plan.leaves addr% B9057 + 0x5118)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, t, hpre, hpc, hcom, hlv, ⟨hip, ht⟩, hsl, ⟨G1, Gc, hG1, hp, hs, hlt1, hlt⟩, hr⟩ :=
    ip9BF_iff.mp hA
  have hctx : S2Ctx m (pv g D j s) G1 Gc := ⟨hG1, hp, s1_pairOk hpre hlv hip hG1 hp⟩
  obtain ⟨hK0, hamA, hmAe, hna, -, -, -⟩ := s2_pair hctx
  have hl28 := lvLen hpre
  obtain ⟨-, -, hel, -⟩ := C10553.pair_bounds hlv hip.2.2
  simp only [Ip9B.regs, RegsAre] at hr
  obtain ⟨r10, r11, r12, r20, r27, -⟩ := hr
  have hK0' : 0 < iK9 m g D s := hK0
  have hamA' : ia m D g s j ≤ pb m D g j := hamA
  have hmAe' : pb m D g j < pe m D g j := hmAe
  have hel' : pe m D g j ≤ len m := hel
  have hna' : (pb m D g j - ia m D g s j) / iK9 m g D s ≤ ia m D g s j := hna
  have hfK : if9 m g D j s < iK9 m g D s := Nat.mod_lt _ hK0'
  have hf9 : if9 m g D j s = (pb m D g j - ia m D g s j) % iK9 m g D s := rfl
  have hKe' : iK9 m g D s + pb m D g j ≤ pe m D g j := s2K_le (x := pv g D j s) hlv hip
  have h1' := Nat.div_add_mod (pb m D g j - ia m D g s j) (iK9 m g D s)
  have htK : (t + 1) * iK9 m g D s ≤ (pb m D g j - ia m D g s j) / iK9 m g D s * iK9 m g D s :=
    Nat.mul_le_mul_right _ ht
  rw [Nat.add_mul, Nat.one_mul] at htK
  rw [Nat.mul_comm] at h1'
  have s312 : (Sym.init 2 312 8).eval (envTg m mh) = w (iK9 m g D s) :=
    tgSlot hsl (by simp [Ip9B.slots, ip9BS, ip3S])
  have s352 : (Sym.init 2 352 8).eval (envTg m mh) = w (pb m D g j) := tgSlot hsl (by simp [Ip9B.slots])
  have s184 : (Sym.init 2 184 8).eval (envTg m mh) = w (pe m D g j) := tgSlot hsl (by simp [Ip9B.slots])
  have s248 : (Sym.init 2 248 8).eval (envTg m mh) = ptr m :=
    tgSlot hsl (by simp [Ip9B.slots, ip9BS, ip3S, i1B, Lv.slots, lvBase])
  have hc0 := hc _ List.mem_cons_self
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, BinOp.eval, tgVars, r12, s312, s352, s184,
    C10553.w_add] at hc0 hc1
  rw [C10553.w_ult (by unfold if9; omega) (by omega)] at hc0
  rw [w_sub' (by omega) (by omega), C10553.w_ult (by omega) (by omega)] at hc1
  simp at hc0 hc1
  have htn : t + 1 = (pb m D g j - ia m D g s j) / iK9 m g D s := by
    rcases Nat.lt_or_ge (t + 1) ((pb m D g j - ia m D g s j) / iK9 m g D s) with h | h
    · have := Nat.mul_le_mul_right (iK9 m g D s) (show t + 2 ≤ _ from h)
      rw [Nat.add_mul] at this; unfold if9 at hc0; omega
    · omega
  have hb0 : (envTg m mh).base 0 = ip m (ia m D g s j + if9 m g D j s + t * iK9 m g D s) := by
    simp only [envTg, entryEnv, Env.base, List.getD_cons_zero]
    rw [r27, r12, ip]; simp only [w, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by unfold if9; omega)]
  have hb1 : (envTg m mh).base 1 = ip m t := by
    simp only [envTg, entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
    rw [r11]; exact BitVec.add_sub_cancel _ _
  have hS := lvSlS hsl (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
  refine ⟨by simp, by dsimp only; unfold bQ9; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := tgStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl hb0 hb1
    (by unfold if9; omega) (by omega) (by unfold if9; omega) hs
  rw [s1_swG_swapE, tagG_succ Gc hK0' (by unfold if9; omega), htn] at hs'
  have hsl1 := slots_frame hfk s1RotFrame hsl
  have hsl' : SlotsAre m' (frame cfg m) (s2Base m (pv g D j s) ++ S2.slots m (pv g D j s) .b0c) := by
    have hB : SlotsAre m' (frame cfg m) (ip3S m g D s ++ IpH9.slots m g D j .b0 ++
        [(208, w (pe m D g j)), (384, w (24 * ia m D g s j))]) := hsl1.left
    refine SlotsAre.append (SlotsAre.append hB.left
      ⟨SlotsAre.get hsl1 (off := 184) (v := w (pe m D g j)) (by simp [Ip9B.slots]),
        SlotsAre.get hsl1 (off := 208) (v := w (pe m D g j)) (by simp [Ip9B.slots, ip9BS]), trivial⟩)
      ⟨SlotsAre.get hsl1 (off := 328) (v := w (ia m D g s j)) (by simp [Ip9B.slots]),
        SlotsAre.get hsl1 (off := 352) (v := w (pb m D g j)) (by simp [Ip9B.slots]),
        SlotsAre.get hsl1 (off := 376) (v := w (pb m D g j - ia m D g s j)) (by simp [Ip9B.slots]),
        SlotsAre.get hsl1 (off := 336) (v := w (ia m D g s j + if9 m g D j s)) (by simp [Ip9B.slots]),
        SlotsAre.get hsl1 (off := 384) (v := w (24 * ia m D g s j)) (by simp [Ip9B.slots, ip9BS]), trivial⟩
  have g10 := (ZesuExec.Fn.Rotate.reg_at hm' 10).trans r10
  have g20 := (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20
  have g19 : m'.reg (Fin.ofNat 32 19) = w (min (iK9 m g D s) (pe m D g j - pb m D g j)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 19]
    first
      | (simp only [SState.reg, Nat.reduceEqDiff, if_false, List.getD_cons_succ, List.getD_cons_zero,
          s312]; congr 1; omega)
      | (simp only [SState.reg, Nat.reduceEqDiff, if_false, List.getD_cons_succ, List.getD_cons_zero,
          Sym.eval_bin, BinOp.eval, s184, s352]; rw [w_sub' (by omega) (by omega)]; congr 1; omega)
  have hS' := lvSlS hsl1 (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s2F_of (ph := .b0c) (pv g D j s) (pv_tail g D j s) hpre he hcom' hlv hip hsl'
      ⟨G1, Gc, _, hctx, hs', ⟨hlt1, hlt⟩, rfl⟩ ⟨g10, g19, g20, trivial⟩
  · unfold bQ9 bI0
    simp only [S2.bud, bF2, bI0]
    rw [hS, hS', s2sN hsl1 (o := 184) (v := pe m D g j) (by simp [Ip9B.slots]) (by omega),
      s2sN hsl1 (o := 328) (v := ia m D g s j) (by simp [Ip9B.slots]) (by omega),
      s2rN g10 (by unfold if9; omega)]
    have e208 : iS 208 m mh = pe m D g j := by
      unfold iS; rw [MergeInPlace.u64_frame (SlotsAre.get hsl (v := w (pe m D g j))
        (by simp [Ip9B.slots, ip9BS])), C10553.w_toNat (by omega)]
    have e384 : iS 384 m mh = 24 * ia m D g s j := by
      unfold iS; rw [MergeInPlace.u64_frame (SlotsAre.get hsl (v := w (24 * ia m D g s j))
        (by simp [Ip9B.slots, ip9BS])), C10553.w_toNat (by omega)]
    rw [e208, e384]
    unfold if9 at *
    omega

end ZesuExec.Fn.SortBlock.C9057
