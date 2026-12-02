import ZesuExec.Fn.SortBlock.C9057.Ip1Leaves2
import ZesuExec.Fn.SortBlock.C9057.IpP2Forms

/-!
# `sort.block.block__anon_9057`: the search's end and the pull-out head (S28, P1/P2; plan 298–303)

`B9057+0x27bc` into `B9057+0x3578` (`pull[0]`, `buffer1`, `buffer2`; `s > 512` or not), then
`B9057+0x3578` → `B9057+0x3590` → `B9057+0x35d4`, as `C10553/Ip1LeavesA.lean` (`e30_2`, `e30_3`) and
`Ip1LeavesB.lean` with this copy's frame.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR w_ult w_add)

set_option maxRecDepth 8000

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

theorem slots_sub {mh : Machine} {f : Word} :
    ∀ {L L' : List (Nat × Word)}, (∀ p ∈ L, p ∈ L') → SlotsAre mh f L' → SlotsAre mh f L
  | [], _, _, _ => trivial
  | (_, _) :: _, _, h, hs =>
    ⟨hs.get (h _ List.mem_cons_self), slots_sub (fun p hp => h p (List.mem_cons_of_mem _ hp)) hs⟩

/-- `bI1` read off slot 112 of a list holding it. -/
theorem bI1_112 {m mh : Machine} {g D : Nat} {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L)
    (hm : (112, w (lS m D g)) ∈ L) (hlv : LvOk m g D) (hl : len m < 2 ^ 28) :
    bI1 m mh = 2 ^ 56 * (31 - Nat.log2 (lS m D g)) + 2 ^ 20 + 2 ^ 53 + 2 ^ 27 * len m + 2 ^ 21 := by
  unfold bI1 bI0; rw [lvSlS hs hm hlv hl]

/-- `pull[0].range.end = decimal_step(2g)`: `2L + !(2·lR < D)`. -/
theorem lv2_val {m : Machine} {g D : Nat} (hlv : LvOk m g D) (hl : len m < 2 ^ 28) :
    w (lS m D g) + w (lS m D g) + ((if (w (lR m D g) + w (lR m D g) -
      ((w 1 + 18446744073709551615#64) &&& w D)).ult (w D) then (1 : Word) else 0) ^^^ 1#64) =
      w (lS m D (2 * g)) := by
  have hD : D < 2 ^ 28 := by have := hlv.2.1; omega
  have hRD : lR m D g < D := numAt_lt hlv.1 g
  have hb := C10553.lS_bounds hlv
  rw [show w 1 + 18446744073709551615#64 = 0#64 by decide, BitVec.zero_and, BitVec.sub_zero, w_add, w_add,
    C10553.w_sltu (by omega) (by omega), C10553.w_flip, w_add]
  congr 1
  have hg := (decAt_grp (S := len m / D) (g := g) (Nat.mod_lt (len m) hlv.1)).1
  simp only [lS, lR, C10553.sS, C10553.sR] at hg ⊢
  rw [hg, show numAt (len m % D) D g + numAt (len m % D) D g = 2 * numAt (len m % D) D g by omega]
  by_cases h : 2 * numAt (len m % D) D g < D <;> simp only [h, if_true, if_false] <;> omega

/-! ## The search's end (`B9057+0x27bc` → `B9057+0x3578`) -/

theorem B9057.leaf_27bc_2 : LeafGoal B9057.plan B9057.plan.cuts[298]! (B9057.plan.leaves addr% B9057 + 0x27bc)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i2F_iff.mp hA
  obtain ⟨hL5, hsq⟩ := hL
  have hz := i2_sizes hpre hlv hL5 hsq
  have hl28 := hz.2.2.2.2.2.2.2.1
  have hB := bI1_fc hsl hlv hl28
  have hr' := hr
  simp only [I2.regs, RegsAre] at hr'
  obtain ⟨g18, g19, g21, g22, g23, g24, g25, g26, -⟩ := hr'
  have v := envF_vars cfg m mh
  have sl : ∀ {off : Nat} {x : Word}, (off, x) ∈ I1.slots m g D s .fc →
      (Sym.init 0 off 8).eval (envF cfg m mh) = x := fun h => lvSlot hsl h
  have s96 : (Sym.init 0 96 8).eval (envF cfg m mh) = w 0 := sl (by simp [I1.slots])
  have s344 : (Sym.init 0 344 8).eval (envF cfg m mh) = w (iB m D g s) := sl (by simp [I1.slots])
  have s360 : (Sym.init 0 360 8).eval (envF cfg m mh) = w (2 * iB m D g s) := sl (by simp [I1.slots])
  have s128 : (Sym.init 0 128 8).eval (envF cfg m mh) = w (lR m D g) := sl (by simp [I1.slots, i1B, Lv.slots])
  have s120 : (Sym.init 0 120 8).eval (envF cfg m mh) = w D := sl (by simp [I1.slots, i1B, Lv.slots, lvBase])
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, v 22 (by decide), g22, s360] at hc1
  rw [w_beq (by split at hz <;> omega) (by omega)] at hc1
  have hF2 : iF m D g s = 2 * iB m D g s := by simpa using hc1
  have hs512 : ¬ s ≤ 512 := by intro h; rw [if_pos h] at hz; omega
  refine ⟨by simp, by dsimp only; unfold bSr; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hk := lvSlotsKeep hm' (by decide) (by rfl)
    (slots_sub (L := i1B m g D) (fun p hp => by simp [I1.slots, hp]) hsl)
  have hz0 : ∀ {off : Nat}, (off, w 0) ∈ I1.slots m g D s .fc →
      lvKeepB (runIp6e014_leaves[2]!).S.mem off = true → FrameU64 m' (frame cfg m) off (w 0) :=
    fun h hk => lvU64Keep hm' (by decide) hk (hsl.get h)
  have hsl' : SlotsAre m' (frame cfg m) (P2.slots m g D s 0 .sd) := by
    simp only [P2.slots, i3D, ipPull]
    refine SlotsAre.append (SlotsAre.append hk ⟨?_, ?_, trivial⟩)
      ⟨?_, ?_, ?_, ?_, ?_, hz0 (by simp [I1.slots, pull0]; exact .inr ⟨5, by decide, rfl⟩) rfl,
        hz0 (by simp [I1.slots, pull0]; exact .inr ⟨6, by decide, rfl⟩) rfl,
        hz0 (by simp [I1.slots, pull0]; exact .inr ⟨7, by decide, rfl⟩) rfl,
        hz0 (by simp [I1.slots, pull0]; exact .inr ⟨8, by decide, rfl⟩) rfl,
        hz0 (by simp [I1.slots, pull0]; exact .inr ⟨9, by decide, rfl⟩) rfl, trivial⟩
    · exact lvU64Val hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, BinOp.eval, s96, s344, w_add, Nat.zero_add])
    · exact lvU64Val hm' (by decide) rfl (by decide) s96
    · exact lvU64Val hm' (by decide) rfl (by decide) (by simp only [Sym.eval_var, v 21 (by decide), g21])
    · exact lvU64Val hm' (by decide) rfl (by decide) s96
    · exact lvU64Val hm' (by decide) rfl (by decide) (by simp only [Sym.eval_var, v 22 (by decide), g22])
    · exact lvU64Val hm' (by decide) rfl (by decide) s96
    · exact lvU64Val hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 25 (by decide), g25,
          v 24 (by decide), g24, v 23 (by decide), g23, v 26 (by decide), g26, s128, s120]
        exact lv2_val hlv hl28)
  have hB' := bI1_112 hsl' (by simp [P2.slots, i3D, i1B]) hlv hl28
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_iff.mpr ⟨g, D, s, 0, hpre, he, hst.1, hlv, ⟨hL5, hsq⟩, hsl', lvItems_keep hst.2 hP, ?_, ?_, trivial⟩
    · rd hm' 11
      simp only [Sym.eval_bin, BinOp.eval, s96, s344, w_add, Nat.zero_add, b2s, if_neg hs512]
    · rd hm' 12
      simp only [Sym.eval_bin, BinOp.eval, s96, s360, w_add, Nat.add_zero, b2e, if_neg hs512]
      rw [hF2]
  · unfold bSr bPh; dsimp only
    rw [hB', hB]
    omega

theorem B9057.leaf_27bc_3 : LeafGoal B9057.plan B9057.plan.cuts[298]! (B9057.plan.leaves addr% B9057 + 0x27bc)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i2F_iff.mp hA
  obtain ⟨hL5, hsq⟩ := hL
  have hz := i2_sizes hpre hlv hL5 hsq
  have hl28 := hz.2.2.2.2.2.2.2.1
  have hB := bI1_fc hsl hlv hl28
  have hr' := hr
  simp only [I2.regs, RegsAre] at hr'
  obtain ⟨g18, g19, g21, g22, g23, g24, g25, g26, -⟩ := hr'
  have v := envF_vars cfg m mh
  have sl : ∀ {off : Nat} {x : Word}, (off, x) ∈ I1.slots m g D s .fc →
      (Sym.init 0 off 8).eval (envF cfg m mh) = x := fun h => lvSlot hsl h
  have s96 : (Sym.init 0 96 8).eval (envF cfg m mh) = w 0 := sl (by simp [I1.slots])
  have s128 : (Sym.init 0 128 8).eval (envF cfg m mh) = w (lR m D g) := sl (by simp [I1.slots, i1B, Lv.slots])
  have s120 : (Sym.init 0 120 8).eval (envF cfg m mh) = w D := sl (by simp [I1.slots, i1B, Lv.slots, lvBase])
  have c3 := hc (.ltu (.var 18) (.lit 513)) (by decide)
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, v 18 (by decide), g18] at c3
  rw [show (BitVec.ofNat 64 513 : Word) = w 513 from rfl, w_ult (by omega) (by omega)] at c3
  have hs512 : s ≤ 512 := by simp at c3; omega
  rw [if_pos hs512] at hz
  refine ⟨by simp, by dsimp only; unfold bSr; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hk := lvSlotsKeep hm' (by decide) (by rfl)
    (slots_sub (L := i1B m g D) (fun p hp => by simp [I1.slots, hp]) hsl)
  have hz0 : ∀ {off : Nat}, (off, w 0) ∈ I1.slots m g D s .fc →
      lvKeepB (runIp6e014_leaves[3]!).S.mem off = true → FrameU64 m' (frame cfg m) off (w 0) :=
    fun h hk => lvU64Keep hm' (by decide) hk (hsl.get h)
  have hsl' : SlotsAre m' (frame cfg m) (P2.slots m g D s 0 .sd) := by
    simp only [P2.slots, i3D, ipPull]
    refine SlotsAre.append (SlotsAre.append hk ⟨?_, ?_, trivial⟩)
      ⟨?_, ?_, ?_, ?_, ?_, hz0 (by simp [I1.slots, pull0]; exact .inr ⟨5, by decide, rfl⟩) rfl,
        hz0 (by simp [I1.slots, pull0]; exact .inr ⟨6, by decide, rfl⟩) rfl,
        hz0 (by simp [I1.slots, pull0]; exact .inr ⟨7, by decide, rfl⟩) rfl,
        hz0 (by simp [I1.slots, pull0]; exact .inr ⟨8, by decide, rfl⟩) rfl,
        hz0 (by simp [I1.slots, pull0]; exact .inr ⟨9, by decide, rfl⟩) rfl, trivial⟩
    · exact lvU64Val hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, s96, v 22 (by decide), g22, w_add, Nat.add_zero]
        rw [hz.2.2.2.1])
    · exact lvU64Val hm' (by decide) rfl (by decide) s96
    · exact lvU64Val hm' (by decide) rfl (by decide) (by simp only [Sym.eval_var, v 21 (by decide), g21])
    · exact lvU64Val hm' (by decide) rfl (by decide) s96
    · exact lvU64Val hm' (by decide) rfl (by decide) (by simp only [Sym.eval_var, v 22 (by decide), g22])
    · exact lvU64Val hm' (by decide) rfl (by decide) s96
    · exact lvU64Val hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 25 (by decide), g25,
          v 24 (by decide), g24, v 23 (by decide), g23, v 26 (by decide), g26, s128, s120]
        exact lv2_val hlv hl28)
  have hB' := bI1_112 hsl' (by simp [P2.slots, i3D, i1B]) hlv hl28
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_iff.mpr ⟨g, D, s, 0, hpre, he, hst.1, hlv, ⟨hL5, hsq⟩, hsl', lvItems_keep hst.2 hP, ?_, ?_, trivial⟩
    · rd hm' 11; simp only [b2s, if_pos hs512]; rfl
    · rd hm' 12; simp only [b2e, if_pos hs512]; rfl
  · unfold bSr bPh; dsimp only
    rw [hB', hB]
    omega

/-! ## `buffer2` into the frame, the pull loop's head (`B9057+0x3578` → `B9057+0x3590` → `B9057+0x35d4`) -/

theorem B9057.leaf_3578_0 : LeafGoal B9057.plan B9057.plan.cuts[300]! (B9057.plan.leaves addr% B9057 + 0x3578)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i3F_iff.mp hA
  have hl28 := lvLen hpre
  have hB := bI1_112 hsl (by simp [P2.slots, i3D, i1B]) hlv hl28
  refine ⟨by simp, by dsimp only; unfold bPh; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hsl' := SlotsAre.same hall hsl
  exit_intro
  all_goals dsimp only
  · exact he
  · obtain ⟨k11, k12, -⟩ := ip_regs_keep hm' (by rfl) hr
    exact i3F_iff.mpr ⟨g, D, s, a, hpre, he, hst.1, hlv, hL, hsl', lvItems_same hall hP,
      k11, k12, by rd hm' 24; exact lvSlot hsl (by simp [P2.slots, i3D, i1B, Lv.slots, lvBase]),
      by rd hm' 27; exact lvSlot hsl (by simp [P2.slots, i3D, i1B, Lv.slots, lvBase]), trivial⟩
  · unfold bPh; rw [bI1_112 hsl' (by simp [P2.slots, i3D, i1B]) hlv hl28, hB]; omega

theorem B9057.leaf_3590_0 : LeafGoal B9057.plan B9057.plan.cuts[301]! (B9057.plan.leaves addr% B9057 + 0x3590)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i3F_iff.mp hA
  have hl28 := lvLen hpre
  have hB := bI1_112 hsl (by simp [P2.slots, i3D, i1B]) hlv hl28
  have hr' := hr
  simp only [P2.regs, RegsAre] at hr'
  obtain ⟨g11, g12, g24, g27, -⟩ := hr'
  have v := envF_vars cfg m mh
  refine ⟨by simp, by dsimp only; unfold bPh; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (P2.slots m g D s 0 .ph) := by
    simp only [P2.slots, i3P]
    refine SlotsAre.append (lvSlotsKeep hm' (by decide) (by rfl) hsl) ⟨?_, ?_, trivial⟩
    · exact lvU64Val hm' (by decide) rfl (by decide) (by simp only [Sym.eval_var, v 12 (by decide), g12])
    · exact lvU64Val hm' (by decide) rfl (by decide) (by simp only [Sym.eval_var, v 11 (by decide), g11])
  have hB' := bI1_112 hsl' (by simp [P2.slots, i3P, i3D, i1B]) hlv hl28
  have g11' : m'.reg (Fin.ofNat 32 11) = w (1 - 0) := by rd hm' 11; rfl
  have g12' : m'.reg (Fin.ofNat 32 12) = frame cfg m + w (12680 + 40 * 0) := by
    rd hm' 12; simp [Sym.eval, envF, entryEnv, Env.base]
  exit_intro
  all_goals dsimp only
  · exact he
  · obtain ⟨k24, k27, -⟩ := ip_regs_keep hm' (l := [(24, pmk m 24), (27, ptr m)]) (by rfl) ⟨g24, g27, trivial⟩
    exact i3F_iff.mpr ⟨g, D, s, 0, hpre, he, hst.1, hlv, ⟨hL.1, hL.2, by omega⟩, hsl',
      lvItems_keep hst.2 hP, g11', g12', k24, k27, trivial⟩
  · have h11 : rN1 m' 11 = 1 := by unfold rN1; rw [g11']; rfl
    unfold bPh bPf; rw [hB', hB, h11]; omega

/-! ## After `pull[0]`: `pull[1]` (`B9057+0x35b4` → `B9057+0x35d4`) -/

theorem B9057.leaf_35b4_0 : LeafGoal B9057.plan B9057.plan.cuts[302]! (B9057.plan.leaves addr% B9057 + 0x35b4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i3F_iff.mp hA
  obtain ⟨hL5, hsq, ha⟩ := hL
  have hl28 := lvLen hpre
  have hB := bI1_112 hsl (by simp [P2.slots, i3P, i3D, i1B]) hlv hl28
  have s80 : (Sym.init 0 80 8).eval (envF cfg m mh) = w (1 - a) := lvSlot hsl (by simp [P2.slots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s80] at hc0
  have ha0 : a = 0 := by
    rcases (show a = 0 ∨ a = 1 by omega) with h | h
    · exact h
    · subst h; exact absurd hc0 (by decide)
  subst ha0
  have u80 : MergeInPlace.u64 mh (frame cfg m) 80 = 1 := by
    rw [MergeInPlace.u64_frame (v := w (1 - 0)) (hsl.get (by simp [P2.slots]))]; rfl
  refine ⟨by simp, by dsimp only; unfold bPn; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hsl' : SlotsAre m' (frame cfg m) (P2.slots m g D s 1 .ph) :=
    SlotsAre.same hall (slots_sub (L := i3P m g D s) (fun p hp => List.mem_append_left _ hp) hsl)
  have g11' : m'.reg (Fin.ofNat 32 11) = w (1 - 1) := by rd hm' 11; rfl
  have g12' : m'.reg (Fin.ofNat 32 12) = frame cfg m + w (12680 + 40 * 1) := by
    rd hm' 12; simp [Sym.eval, envF, entryEnv, Env.base]
  exit_intro
  all_goals dsimp only
  · exact he
  · obtain ⟨k24, k27, -⟩ := ip_regs_keep hm' (by rfl) hr
    exact i3F_iff.mpr ⟨g, D, s, 1, hpre, he, hst.1, hlv, ⟨hL5, hsq, Nat.le_refl 1⟩, hsl', lvItems_same hall hP,
      g11', g12', k24, k27, trivial⟩
  · have h11 : rN1 m' 11 = 0 := by unfold rN1; rw [g11']; rfl
    unfold bPn bPf
    rw [bI1_112 hsl' (by simp [P2.slots, i3P, i3D, i1B]) hlv hl28, hB, h11, u80]; omega

/-! ## The pull loop's head (`B9057+0x35d4`, `SPl`): `pull[p]`'s fields -/

/-- `pull[p]`'s words as the run from `SPl` reads them: `from`, `to`, `count`. -/
theorem pl_vals {pc : Nat} {m mh : Machine} (hA : (i3F pc .ph).A m mh) :
    ∃ F, 2 ≤ F ∧ F < 2 ^ 28 ∧
      ((Sym.init 0 0 8).eval (envPl m mh) = w (F - 1) ∧ (Sym.init 0 8 8).eval (envPl m mh) = w 0 ∧
        (Sym.init 0 16 8).eval (envPl m mh) = w F ∨
       (Sym.init 0 0 8).eval (envPl m mh) = w 0 ∧ (Sym.init 0 8 8).eval (envPl m mh) = w 0 ∧
        (Sym.init 0 16 8).eval (envPl m mh) = w 0) := by
  obtain ⟨g, D, s, a, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i3F_iff.mp hA
  obtain ⟨hL5, hsq, ha⟩ := hL
  have hz := i2_sizes hpre hlv hL5 hsq
  have h12 : mh.reg 12 = frame cfg m + w (12680 + 40 * a) := hr.2.1
  have hb : ∀ x, (envPl m mh).byte0 0 x = (mh.mem (frame cfg m + w (12680 + 40 * a) + w x)).getD 0 := by
    intro x; simp [envPl, entryEnv, Env.byte0, Env.base, h12]
  have fv : ∀ {off : Nat} {v : Word}, (12680 + 40 * a + off, v) ∈ P2.slots m g D s a .ph →
      (Sym.init 0 off 8).eval (envPl m mh) = v := fun hm =>
    C10553.init_frame hb fun t ht => by rw [add_w_add, ← Nat.add_assoc]; exact hsl.get hm t ht
  refine ⟨iF m D g s, by omega, by omega, ?_⟩
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · exact .inl ⟨fv (by simp [P2.slots, i3P, i3D, ipPull]), fv (by simp [P2.slots, i3P, i3D, ipPull]),
      fv (by simp [P2.slots, i3P, i3D, ipPull])⟩
  · exact .inr ⟨fv (by simp [P2.slots, i3P, i3D, ipPull]), fv (by simp [P2.slots, i3P, i3D, ipPull]),
      fv (by simp [P2.slots, i3P, i3D, ipPull])⟩

theorem B9057.leaf_35d4_1 : LeafGoal B9057.plan B9057.plan.cuts[303]! (B9057.plan.leaves addr% B9057 + 0x35d4)[1]! := by
  -- infeasible (arithmetic): `from < to = 0`
  leaf_intro
  intro m mh hA hc
  obtain ⟨F, hF2, hF, hv⟩ := pl_vals hA
  have c1 := hc (.ltu (.init 0 0 8) (.init 0 8 8)) (by decide)
  simp only [SBool.eval] at c1
  rcases hv with ⟨h0, h8, -⟩ | ⟨h0, h8, -⟩ <;> rw [h0, h8, w_ult (by omega) (by omega)] at c1 <;> simp at c1

theorem B9057.leaf_35d4_2 : LeafGoal B9057.plan B9057.plan.cuts[303]! (B9057.plan.leaves addr% B9057 + 0x35d4)[2]! := by
  -- infeasible (arithmetic): `from < to = 0`
  leaf_intro
  intro m mh hA hc
  obtain ⟨F, hF2, hF, hv⟩ := pl_vals hA
  have c1 := hc (.ltu (.init 0 0 8) (.init 0 8 8)) (by decide)
  simp only [SBool.eval] at c1
  rcases hv with ⟨h0, h8, -⟩ | ⟨h0, h8, -⟩ <;> rw [h0, h8, w_ult (by omega) (by omega)] at c1 <;> simp at c1

theorem B9057.leaf_35d4_3 : LeafGoal B9057.plan B9057.plan.cuts[303]! (B9057.plan.leaves addr% B9057 + 0x35d4)[3]! := by
  -- infeasible (arithmetic): `to < from` only for `pull[0]`, whose `count = find ≥ 2`
  leaf_intro
  intro m mh hA hc
  obtain ⟨F, hF2, hF, hv⟩ := pl_vals hA
  have c0 := hc (.ltu (.init 0 8 8) (.init 0 0 8)) (by decide)
  have c1 := hc (.ltu (.init 0 16 8) (.lit 2)) (by decide)
  simp only [SBool.eval, Sym.eval_lit] at c0 c1
  rcases hv with ⟨h0, h8, h16⟩ | ⟨h0, h8, -⟩
  · rw [h16, show (BitVec.ofNat 64 2 : Word) = w 2 from rfl, w_ult (by omega) (by omega)] at c1; simp at c1; omega
  · rw [h0, h8, w_ult (by omega) (by omega)] at c0; simp at c0

/-! ## `pull[1]` is empty (`B9057+0x35d4` → `B9057+0x35b4`) -/

section
variable {m mh m' : Machine} {ss : SState}

/-- A slot of the frame below `pull` (region 1 of `SPl`) left alone by the run's writes. -/
def plKeepB (ws : List Write) (off : Nat) : Bool :=
  (match C10553.slotR 1 off ws with | .keep => true | _ => false) && decide (off + 8 ≤ 12680)

theorem plU64Keep (hm : Match (envPl m mh) ss m') (hr : 1 < ss.regions.length)
    {off : Nat} {v : Word} (hk : plKeepB ss.mem off = true) (h : FrameU64 mh (frame cfg m) off v) :
    FrameU64 m' (frame cfg m) off v := by
  simp only [plKeepB, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨hk, hfs⟩ := hk
  have hsl : C10553.slotR 1 off ss.mem = .keep := by split at hk <;> simp_all
  intro t ht
  have hb : (envPl m mh).base 1 = frame cfg m := by simp [envPl, entryEnv, Env.base]
  rw [← hb, hm.mem 1 (off + t) hr (by simp [envPl, entryEnv, Env.size]; omega), C10553.slotR_keep hsl ht]
  simp only [Env.byte0, envPl, entryEnv, List.getD_cons_succ, List.getD_cons_zero]
  rw [h t ht]; rfl

theorem plSlotsKeep (hm : Match (envPl m mh) ss m') (hr : 1 < ss.regions.length) :
    ∀ {L : List (Nat × Word)}, (L.all fun p => plKeepB ss.mem p.1) = true →
      SlotsAre mh (frame cfg m) L → SlotsAre m' (frame cfg m) L
  | [], _, _ => trivial
  | (o, v) :: L, hk, ⟨h1, h2⟩ => by
    simp only [List.all_cons, Bool.and_eq_true] at hk
    exact ⟨plU64Keep hm hr hk.1 h1, plSlotsKeep hm hr hk.2 h2⟩

end

theorem B9057.leaf_35d4_0 : LeafGoal B9057.plan B9057.plan.cuts[303]! (B9057.plan.leaves addr% B9057 + 0x35d4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i3F_iff.mp hA
  obtain ⟨hL5, hsq, ha⟩ := hL
  have hz := i2_sizes hpre hlv hL5 hsq
  have hl28 := hz.2.2.2.2.2.2.2.1
  have hB := bI1_112 hsl (by simp [P2.slots, i3P, i3D, i1B]) hlv hl28
  have h11 : mh.reg (Fin.ofNat 32 11) = w (1 - a) := hr.1
  have h12 : mh.reg 12 = frame cfg m + w (12680 + 40 * a) := hr.2.1
  have hb : ∀ x, (envPl m mh).byte0 0 x = (mh.mem (frame cfg m + w (12680 + 40 * a) + w x)).getD 0 := by
    intro x; simp [envPl, entryEnv, Env.byte0, Env.base, h12]
  have fv : ∀ {off : Nat} {v : Word}, (12680 + 40 * a + off, v) ∈ P2.slots m g D s a .ph →
      (Sym.init 0 off 8).eval (envPl m mh) = v := fun hm =>
    C10553.init_frame hb fun t ht => by rw [add_w_add, ← Nat.add_assoc]; exact hsl.get hm t ht
  have c0 := hc (.geu (.init 0 8 8) (.init 0 0 8)) (by decide)
  have ha1 : a = 1 := by
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · exfalso
      simp only [SBool.eval] at c0
      rw [fv (off := 8) (v := w 0) (by simp [P2.slots, i3P, i3D, ipPull]),
        fv (off := 0) (v := w (iF m D g s - 1)) (by simp [P2.slots, i3P, i3D, ipPull]),
        w_ult (by omega) (by omega)] at c0
      simp at c0; omega
    · rfl
  subst ha1
  have h11' : rN1 mh 11 = 0 := by unfold rN1; rw [h11]; rfl
  refine ⟨by simp, by dsimp only; unfold bPf; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hfs : cfg.fs = 13104 := rfl
  have hb0 : (envPl m mh).base 0 = frame cfg m + w 12720 := by simp [envPl, entryEnv, Env.base, h12]
  have hb1 : (envPl m mh).base 1 = frame cfg m := by simp [envPl, entryEnv, Env.base]
  -- the bytes of `pull[1]` (region 0, not written)
  have hp1 : ∀ k < 40, m'.mem (frame cfg m + w (12720 + k)) = mh.mem (frame cfg m + w (12720 + k)) := by
    intro k hk
    have := hm'.mem 0 k (by decide) (by simp [envPl, entryEnv, Env.size]; omega)
    rw [hb0, add_w_add] at this
    rw [this]
    simp only [memByte, List.find?, Write.covers]
    simp only [Env.byte0, envPl, entryEnv, List.getD_cons_zero, h12, add_w_add]
    have hs := el_frame hpre hcom (j := 12720 + k) (by rw [hfs]; omega)
    obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp hs
    simp [hb']
  -- every address outside the two regions is kept
  have hout : ∀ x, (¬ ∃ j < 12680, x = frame cfg m + w j) → (¬ ∃ k < 40, x = frame cfg m + w (12720 + k)) →
      m'.mem x = mh.mem x := by
    intro x h1 h0
    refine hso x fun hW => ?_
    obtain ⟨r, R, j, hR, -, hj, hx⟩ := hW
    rcases (show r = 0 ∨ r = 1 ∨ 2 ≤ r by omega) with rfl | rfl | hr2
    · exact h0 ⟨j, by simpa [envPl, entryEnv, Env.size] using hj, by rw [hx, hb0, add_w_add]⟩
    · exact h1 ⟨j, by simpa [envPl, entryEnv, Env.size] using hj, by rw [hx, hb1]⟩
    · simp only [SPl, entryState] at hR
      rw [List.getElem?_eq_none (by simp; omega)] at hR; cases hR
  have fa : ∀ {j}, j < 13104 → (frame cfg m + w j).toNat = (frame cfg m).toNat + j :=
    fun hj => frame_addr hpre (by rw [hfs]; exact hj)
  have hframe_ne : ∀ {j k}, j < 13104 → k < 13104 → j ≠ k → frame cfg m + w j ≠ frame cfg m + w k :=
    fun hj hk hne he => hne (by have := congrArg BitVec.toNat he; rw [fa hj, fa hk] at this; omega)
  -- `pull[0]` (outside both regions)
  have hp0 : ∀ k < 40, m'.mem (frame cfg m + w (12680 + k)) = mh.mem (frame cfg m + w (12680 + k)) := by
    intro k hk
    refine hout _ (fun ⟨j, hj, he⟩ => hframe_ne (by omega) (by omega) (by omega) he)
      (fun ⟨k', hk', he⟩ => hframe_ne (by omega) (by omega) (by omega) he)
  have hpull : ∀ j, 12680 ≤ j → j < 12760 → m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
    intro j h1 h2
    by_cases h3 : j < 12720
    · have := hp0 (j - 12680) (by omega); rwa [show 12680 + (j - 12680) = j by omega] at this
    · have := hp1 (j - 12720) (by omega); rwa [show 12720 + (j - 12720) = j by omega] at this
  have hsl0 : SlotsAre mh (frame cfg m) (((i1B m g D ++ [(64, w (iB m D g s)), (72, w 0)]) ++
      ipPull m g D s) ++ [(88, w (b2e m g D s)), (96, w (b2s m g D s))]) := hsl
  have hv80 : FrameU64 m' (frame cfg m) 80 (w (1 - 1)) := by
    intro t ht
    rw [← hb1, hm'.mem 1 (80 + t) (by decide) (by simp [envPl, entryEnv, Env.size]; omega),
      C10553.slotR_val (v := .var 11) rfl ht]
    simp only [Sym.eval_var, envPl, entryEnv_vars, h11]
  have hpl : SlotsAre m' (frame cfg m) (ipPull m g D s) := by
    have hq : SlotsAre mh (frame cfg m) (ipPull m g D s) := hsl0.left.right
    have kp : ∀ {off : Nat} {v : Word}, 12680 ≤ off → off + 8 ≤ 12760 →
        FrameU64 mh (frame cfg m) off v → FrameU64 m' (frame cfg m) off v :=
      fun h1 h2 h t ht => by rw [hpull _ (by omega) (by omega)]; exact h t ht
    unfold ipPull at hq ⊢
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, -⟩ := hq
    exact ⟨kp (by omega) (by omega) q0, kp (by omega) (by omega) q1, kp (by omega) (by omega) q2,
      kp (by omega) (by omega) q3, kp (by omega) (by omega) q4, kp (by omega) (by omega) q5,
      kp (by omega) (by omega) q6, kp (by omega) (by omega) q7, kp (by omega) (by omega) q8,
      kp (by omega) (by omega) q9, trivial⟩
  have hsl' : SlotsAre m' (frame cfg m) (P2.slots m g D s 1 .pn) :=
    SlotsAre.append (SlotsAre.append (SlotsAre.append
      (plSlotsKeep hm' (by decide) (by rfl) hsl0.left.left) hpl)
      (plSlotsKeep hm' (by decide) (by rfl) hsl0.right)) ⟨hv80, trivial⟩
  -- `Common`: the run writes the frame below `pull` only (slots 80, 184, 192), off the saved slots
  have hsp2 : m'.reg 2 = mh.reg 2 := by
    rw [← hm'.regs 2]; show Sym.eval _ (Sym.ptr 1 0) = _
    simp [Sym.eval, hb1, hcom.2.1]
  have hsp8 : m'.reg 8 = mh.reg 8 := by
    rw [← hm'.regs 8]; show Sym.eval _ (Sym.ptr 1 13104) = _
    rw [hcom.2.2.1]; simp only [Sym.eval, hb1]; unfold frame; exact ofInt_cancel _ _
  have hcom' : Common cfg m m' := by
    refine common_frame hpre hcom (fun x hx => ?_) (fun j hj => ?_) hsp2 hsp8
    · by_cases h1 : ∃ j < 12680, x = frame cfg m + w j
      · obtain ⟨j, hj, rfl⟩ := h1
        exact .inl ⟨j, by rw [hfs]; omega, rfl, cp_not_saved (by omega)⟩
      · by_cases h0 : ∃ k < 40, x = frame cfg m + w (12720 + k)
        · obtain ⟨k, hk, rfl⟩ := h0
          exact absurd (hp1 k hk) hx
        · exact absurd (hout x h1 h0) hx
    · by_cases h1 : j < 12680
      · have := hm'.mem 1 j (by decide) (by simp [envPl, entryEnv, Env.size]; omega)
        rw [hb1] at this; rw [this]; rfl
      · by_cases h2 : j < 12760
        · rw [hpull j (by omega) h2]; exact el_frame hpre hcom hj
        · rw [hout _ (fun ⟨j', hj', he⟩ => hframe_ne (by rw [hfs] at hj; omega) (by omega) (by omega) he)
            (fun ⟨k', hk', he⟩ => hframe_ne (by rw [hfs] at hj; omega) (by omega) (by omega) he)]
          exact el_frame hpre hcom hj
  have hitems : ∀ e < len m, ∀ o < cfg.E,
      m'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)) := fun e he o ho =>
    hout _ (fun ⟨j, hj, hq⟩ => items_not_frame hpre he ho (by rw [hfs]; omega) hq)
      (fun ⟨k, hk, hq⟩ => items_not_frame hpre he ho (by rw [hfs]; omega) hq)
  exit_intro
  all_goals dsimp only
  · exact he
  · have r24 : mh.reg (Fin.ofNat 32 24) = pmk m 24 := hr.2.2.1
    have r27 : mh.reg (Fin.ofNat 32 27) = ptr m := hr.2.2.2.1
    exact i3F_iff.mpr ⟨g, D, s, 1, hpre, he, hcom', hlv, ⟨hL5, hsq, Nat.le_refl 1⟩, hsl',
      lvItems_keep hitems hP, by rd hm' 24; simp only [Sym.eval_var, envPl, entryEnv_vars, r24],
      by rd hm' 27; simp only [Sym.eval_var, envPl, entryEnv_vars, r27], trivial⟩
  · have u80 : MergeInPlace.u64 m' (frame cfg m) 80 = 0 := by rw [MergeInPlace.u64_frame hv80]; rfl
    unfold bPf bPn
    rw [bI1_112 hsl' (by simp [P2.slots, i3P, i3D, i1B]) hlv hl28, hB, h11', u80]; omega
end ZesuExec.Fn.SortBlock.C9057
