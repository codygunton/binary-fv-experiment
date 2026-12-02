import ZesuExec.Fn.SortBlock.C9057.IpCuts
import ZesuExec.Fn.SortBlock.C9057.Ip1Leaves10

/-!
# `sort.block.block__anon_9057`: the pair's body after `pull[1]`'s check (S33 segment 1; plan 316, 319)

`B9057+0x4ab4` → `B9057+0x4ae8` (`pull[1]` is empty: `A.start ≠ pull[1].range.start = 0`, or pair 0
with `pull[1].from = pull[1].to = 0`; `a0` then reloaded from `pull[1].from = 0 = pa`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR w_ult w_add pa pb pe pn0 pnn pfl)

set_option maxRecDepth 8000


/-- A register of a `RegsAre` list. -/
theorem s1RegGet {m : Machine} {l : List (Nat × Word)} (h : RegsAre m l) {r : Nat} {v : Word} (hm : (r, v) ∈ l) :
    m.reg (Fin.ofNat 32 r) = v := Regs.get (regsAre_iff.mp h) hm
set_option maxHeartbeats 400000 in
theorem B9057.leaf_4ab4_0 : LeafGoal B9057.plan B9057.plan.cuts[316]! (B9057.plan.leaves addr% B9057 + 0x4ab4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, hpre, hpc, hcom, hlv, hip, hsl, hit, hr⟩ := ih9F_iff.mp hA
  have hl28 := lvLen hpre
  have hS := lvSlS hsl (by simp [ip3S, i1B, IpH9.slots]) hlv hl28
  refine ⟨by simp, by dsimp only; unfold bPb; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hk := qRegsRun hm' (by rfl) hr
  have hS' := lvSlS hsl' (by simp [ip3S, i1B, IpH9.slots]) hlv hl28
  obtain ⟨G1, Gc, h1, h2, h3⟩ := hit
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ih9F_iff.mpr ⟨g, D, j, s, hpre, he, hcom', hlv, hip, hsl',
      ⟨G1, Gc, h1, h2, h3.keep fun _ _ _ _ => hall _⟩, hk⟩
  · have r10 : mh.reg (Fin.ofNat 32 10) = w (pa m D g j) := s1RegGet hr (by simp [IpH9.regs])
    have g10 : m'.reg (Fin.ofNat 32 10) = w (pa m D g j) := s1RegGet hk (by simp [IpH9.regs])
    unfold bPb bI0
    rw [hS, hS', g10, r10]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_4ab4_1 : LeafGoal B9057.plan B9057.plan.cuts[316]! (B9057.plan.leaves addr% B9057 + 0x4ab4)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, hpre, hpc, hcom, hlv, hip, hsl, hit, hr⟩ := ih9F_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨hab, hbe, hel, -⟩ := C10553.pair_bounds hlv hip.2.2
  have hS := lvSlS hsl (by simp [ip3S, i1B, IpH9.slots]) hlv hl28
  have r10 : mh.reg (Fin.ofNat 32 10) = w (pa m D g j) := s1RegGet hr (by simp [IpH9.regs])
  have s12744 := lvSlot hsl (off := 12744) (v := w 0) (by simp [ip3S, ipPull, IpH9.slots])
  have s12720 := lvSlot hsl (off := 12720) (v := w 0) (by simp [ip3S, ipPull, IpH9.slots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, envF_vars cfg m mh 10 (by decide), r10, s12744] at hc0
  have hj0 : j = 0 := by
    refine Decidable.byContradiction fun h0 => ?_
    have := q_pa_pos hlv hip.2.2 h0
    have h := congrArg BitVec.toNat (beq_iff_eq.mp hc0)
    rw [C10553.w_toNat (by omega), C10553.w_toNat (by omega)] at h
    omega
  subst hj0
  refine ⟨by simp, by dsimp only; unfold bPb; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hS' := lvSlS hsl' (by simp [ip3S, i1B, IpH9.slots]) hlv hl28
  simp only [IpH9.regs, RegsAre] at hr
  obtain ⟨r1, r9, -, r19, r22, r27, -⟩ := hr
  have g10 : m'.reg (Fin.ofNat 32 10) = w (pa m D g 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 10, q_pa0]; exact s12720
  obtain ⟨G1, Gc, h1, h2, h3⟩ := hit
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ih9F_iff.mpr ⟨g, D, 0, s, hpre, he, hcom', hlv, hip, hsl',
      ⟨G1, Gc, h1, h2, h3.keep fun _ _ _ _ => hall _⟩,
      (ZesuExec.Fn.Rotate.reg_at hm' 1).trans r1, (ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, g10,
      (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19, (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, trivial⟩
  · unfold bPb bI0
    rw [hS, hS', g10, r10]
    omega

end ZesuExec.Fn.SortBlock.C9057
