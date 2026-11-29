import ZesuExec.Fn.SortBlock.C10553.Ip4Lib

/-!
# `sort.block.block__anon_10553`: the in-place level's pull-out leaves (S28, P2)
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs RegsAre)

set_option maxRecDepth 8000

/-! ## Helpers -/

section
variable {m mh m' : Machine} {g D s : Nat}

/-- Every phase's slots contain the level's. -/
private theorem i1B_sub {q : I1} : ∀ p ∈ i1B m g D, p ∈ q.slots m g D s := by
  intro p hp
  cases q <;> simp only [I1.slots, i1M, i1I, i1S, i1D, i1P, i1L, List.mem_append] <;> simp [hp]

/-- `bI1` read off slot 280. -/
private theorem bI1_of {q : I1} (hs : SlotsAre mh (frame cfg m) (q.slots m g D s)) (hlv : LvOk m g D)
    (hl : len m < 2 ^ 26) :
    bI1 m mh = 2 ^ 56 * (31 - Nat.log2 (lS m D g)) + 2 ^ 20 + 2 ^ 53 + 2 ^ 29 * len m + 2 ^ 21 := by
  unfold bI1 bI0
  rw [slS_eq hs (i1B_sub _ (by simp [i1B])) hlv hl]

/-- The items across a step that keeps them. -/
private theorem it_keep {Gt : (Nat → Nat → Byte) → Nat → Nat → Byte} {Q : (Nat → Nat → Byte) → Prop}
    (h : I1It m mh g D Gt Q)
    (hk : ∀ e < len m, ∀ o < cfg.E, m'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o))) :
    I1It m m' g D Gt Q := by
  obtain ⟨G1, h1, h2, h3⟩ := h
  exact ⟨G1, h1, h2.keep hk, h3⟩

end

theorem B10553.leaf_8007a5f4_0 : LeafGoal B10553.plan B10553.plan.cuts[324]! (B10553.plan.leaves 0x8007a5f4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, kb, hpre, hpc, hcom, hlv, hL, hsl, hP, hb, hr⟩ := i1F_iff.mp hA
  have hl26 := len_lt hpre
  have hB := bI1_of hsl hlv hl26
  refine ⟨by simp, by dsimp only; simp only [bPh]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (I1.slots m g D s .sd2) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hB' := bI1_of hsl' hlv hl26
  have g15 : m'.reg (Fin.ofNat 32 15) = w D := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 15]; show (Sym.init 0 272 8).eval _ = _
    exact slot_init hsl (by simp [I1.slots, i1D, i1B, lvSlots])
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i1F_iff.mpr ⟨g, D, s, a, b, kb, hpre, he, hst.1, hlv, hL, hsl', it_keep hP hst.2,
      regs_run_keep hm' (by rfl) hb, ?_⟩
    have hr' := regs_run_keep hm' (l := [(11, w (b2s m D g s)), (23, w (b2e m D g s)), (25, pm m)])
      (by rfl) (by simpa [I1.regs] using hr)
    simp only [I1.regs, RegsAre] at hr' ⊢
    exact ⟨hr'.1, g15, hr'.2.1, hr'.2.2.1, trivial⟩
  · simp only [bPh]; rw [hB, hB']; omega

end ZesuExec.Fn.SortBlock.C10553
