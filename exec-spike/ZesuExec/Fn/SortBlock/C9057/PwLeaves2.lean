import ZesuExec.Fn.SortBlock.C9057.PwLeaves1
import ZesuExec.Fn.SortBlock.C10553.PwLeaves5

/-!
# `sort.block.block__anon_9057`: `A` in the cache → the merge (programme plan S28)

`B9057+0x3350` (`cp`, after the `memcpy` of `A` into the cache): leaves 0, 1 (`A` or `B` empty)
are infeasible (both runs have at least 4 elements); leaf 2 starts `mergeExternal` at
`B9057+0x3370` with nothing merged (`MS 0 0`: `inv_init`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (inv_init)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe pn0 pnn pfl neg)

set_option maxRecDepth 4000

/-- `MS 0 0`: nothing merged, both runs sorted. -/
theorem pwMS_start {m mh : Machine} {g D j : Nat} (hj2 : (2 * j + 2) * g ≤ D)
    (h : PIc m mh D g j) : MS m mh D g j 0 0 := by
  obtain ⟨Gc, hinv, hs, hc⟩ := h
  obtain ⟨hA, hB⟩ := pinv_pair hinv hj2
  refine ⟨Gc, Gc, hinv, hs, hc, fun _ _ _ => rfl, ?_, Nat.zero_le _, Nat.zero_le _⟩
  simpa [rowsAt] using inv_init hA hB

/-- The `cp` phase's facts. -/
theorem pwCp_regs {m mh : Machine} {g D j ai bi t : Nat} (hr : RegsAre mh (Pw.regs m g D j ai bi t .cp)) :
    mh.reg (Fin.ofNat 32 21) = w (pb m D g j) ∧ mh.reg (Fin.ofNat 32 23) = w (pa m D g j) ∧
    mh.reg (Fin.ofNat 32 25) = w (pb m D g j - pa m D g j) := by
  simp only [Pw.regs, RegsAre] at hr; exact ⟨hr.1, hr.2.1, hr.2.2.1⟩

theorem B9057.leaf_3350_0 : LeafGoal B9057.plan B9057.plan.cuts[231]! (B9057.plan.leaves addr% B9057 + 0x3350)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨-, hj⟩, hr⟩ := pwF_iff.mp hA
  exfalso
  have hl28 := lvLen hpre
  obtain ⟨hab, hbe, hel, -⟩ := C10553.pair_bounds hlv hj
  obtain ⟨r21, r23, -⟩ := pwCp_regs hr
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, envF_vars cfg m mh 21 (by decide), envF_vars cfg m mh 23 (by decide),
    r21, r23] at hc0
  have := congrArg BitVec.toNat (of_decide_eq_true hc0)
  rw [C10553.w_toNat (by omega), C10553.w_toNat (by omega)] at this; omega

theorem B9057.leaf_3350_1 : LeafGoal B9057.plan B9057.plan.cuts[231]! (B9057.plan.leaves addr% B9057 + 0x3350)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨-, hj⟩, hr⟩ := pwF_iff.mp hA
  exfalso
  have hl28 := lvLen hpre
  obtain ⟨hab, hbe, hel, -⟩ := C10553.pair_bounds hlv hj
  obtain ⟨r21, r23, -⟩ := pwCp_regs hr
  have s384 : (Sym.init 0 384 8).eval (envF cfg m mh) = w (pe m D g j) := lvSlot hsl (by simp [Pw.slots, pwS1])
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_var, envF_vars cfg m mh 21 (by decide), r21, s384] at hc1
  have := congrArg BitVec.toNat (of_decide_eq_true hc1)
  rw [C10553.w_toNat (by omega), C10553.w_toNat (by omega)] at this; omega

theorem B9057.leaf_3350_2 : LeafGoal B9057.plan B9057.plan.cuts[231]! (B9057.plan.leaves addr% B9057 + 0x3350)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨hit, hj⟩, hr⟩ := pwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨hab, hbe, hel, hj2⟩ := C10553.pair_bounds hlv hj
  obtain ⟨r21, r23, r25⟩ := pwCp_regs hr
  have s384 : (Sym.init 0 384 8).eval (envF cfg m mh) = w (pe m D g j) := lvSlot hsl (by simp [Pw.slots, pwS1])
  have hpe : iS 384 m mh = pe m D g j := by
    unfold iS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl (off := 384) (v := w (pe m D g j)) (by simp [Pw.slots, pwS1]))]
    exact C10553.w_toNat (by omega)
  have hS := pwSlS (L := [(368, _), (376, _), (384, _)]) (by simpa [Pw.slots, pwS1] using hsl) hlv hl28
  refine ⟨by simp, by dsimp only; unfold bIn bPw; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hms : MS m m' D g j 0 0 := by
    obtain ⟨Gc, Gm, hinv, hs, hc', hout, hI, h1, h2⟩ := pwMS_start hj2 hit
    exact ⟨Gc, Gm, hinv, hs.keep fun _ _ _ _ => hall _, hc'.keep fun _ _ _ _ => hall _, hout, hI, h1, h2⟩
  have g23 : m'.reg (Fin.ofNat 32 23) = w (pa m D g j) := (Rotate.reg_at hm' 23).trans r23
  exit_intro
  all_goals dsimp only
  · exact he
  · refine pwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, he, hcom', hlv, h512, by simpa [Pw.slots] using hsl',
      ⟨hms, hj, by omega, by omega⟩, ?_⟩
    simp only [Pw.regs, RegsAre, Nat.add_zero]
    refine ⟨?_, (Rotate.reg_at hm' 21).trans r21, g23, (Rotate.reg_at hm' 25).trans r25, ?_, trivial⟩
    · rw [Rotate.reg_at hm' 18]
      show (Sym.bin .sub (.lit 0) (.init 0 384 8)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s384]
      exact C10553.neg_eq (by omega)
    · rw [Rotate.reg_at hm' 27]; rfl
  · have hpe' : iS 384 m m' = pe m D g j := by
      unfold iS
      rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 384) (v := w (pe m D g j)) (by simp [Pw.slots, pwS1]))]
      exact C10553.w_toNat (by omega)
    unfold bIn bPw wM iR
    rw [hS, hpe, hpe', show slS m m' = lS m D g from
        pwSlS (L := [(368, _), (376, _), (384, _)]) (by simpa [Pw.slots, pwS1] using hsl') hlv hl28]
    simp only [hpe]
    rw [g23, r23, C10553.w_toNat (by omega)]
    omega

end ZesuExec.Fn.SortBlock.C9057
