import ZesuExec.Fn.SortBlock.C9057.IpW5B
import ZesuExec.Fn.SortBlock.C9057.Ip1Leaves5

/-!
# `sort.block.block__anon_9057`: the `pull` loop's head (S33 wave 2, W5; plan 377)

`B9057+0x7950` in `SPl` (`a2 = &pull[p]`): `pull[0] = {F-1, 0, F, 0, E}` (`F ≥ 2`) starts the
redistribution (`B9057+0x79e0`, `rdAt_start`); `pull[1]` is all zero, so `to ≥ from ≥ to` and the
loop ends (`B9057+0x7930`). The other three exits are infeasible by arithmetic: `from < to = 0`
(two of them), and `count = 0` with `to < from` (only `pull[0]`, whose `count = F ≥ 2`).
`W5.plStep`: a run from `SPl` writing the frame below `pull` only keeps `Common`, the items and
the `pull` array.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR sS sR w_ult w_add)

set_option maxRecDepth 8000

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

namespace W5

/-- `x << 1` as `2·x`. -/
theorem w_sll1 (x : Nat) : w x <<< ((BitVec.ofNat 64 1).toNat % 64) = w (2 * x) := by
  rw [show (BitVec.ofNat 64 1).toNat % 64 = 1 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, w, BitVec.toNat_ofNat]
  omega

section
variable {m mh m' : Machine} {ss : SState} {a : Nat}

/-- A run from `SPl` whose writes all go to the frame below `pull` (region 1): `Common`, the
items and the `pull` array kept. -/
theorem plStep (hpre : Pre cfg m) (hcom : Common cfg m mh) (ha : a ≤ 1)
    (h12 : mh.reg 12 = frame cfg m + w (12680 + 40 * a))
    (hm : Match (envPl m mh) ss m') (hr : ss.regions.length = 2) (hw : ∀ x ∈ ss.mem, x.r = 1)
    (hso : SameOutside (InWritable (envPl m mh) SPl) mh m')
    (h2 : ss.reg 2 = .ptr 1 0) (h8 : ss.reg 8 = .ptr 1 13104) :
    Common cfg m m' ∧
      (∀ e < len m, ∀ o < cfg.E, m'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o))) ∧
      (∀ j, 12680 ≤ j → j < 12760 → m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) := by
  have hfs : cfg.fs = 13104 := rfl
  have hb0 : (envPl m mh).base 0 = frame cfg m + w (12680 + 40 * a) := by
    simp [envPl, entryEnv, Env.base, h12]
  have hb1 : (envPl m mh).base 1 = frame cfg m := by simp [envPl, entryEnv, Env.base]
  -- `pull[p]` (region 0, not written)
  have hpa : ∀ k < 40, m'.mem (frame cfg m + w (12680 + 40 * a + k)) =
      mh.mem (frame cfg m + w (12680 + 40 * a + k)) := by
    intro k hk
    have := hm.mem 0 k (by omega) (by simp [envPl, entryEnv, Env.size]; omega)
    rw [hb0, add_w_add] at this
    rw [this]
    have hn : ss.mem.find? (·.covers 0 k) = none := List.find?_eq_none.mpr fun x hx => by
      simp [Write.covers, hw x hx]
    simp only [memByte, hn]
    simp only [Env.byte0, envPl, entryEnv, List.getD_cons_zero, h12, add_w_add]
    have hs := el_frame hpre hcom (j := 12680 + 40 * a + k) (by rw [hfs]; omega)
    obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp hs
    simp [hb']
  have hout : ∀ x, (¬ ∃ j < 12680, x = frame cfg m + w j) →
      (¬ ∃ k < 40, x = frame cfg m + w (12680 + 40 * a + k)) → m'.mem x = mh.mem x := by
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
  have hpull : ∀ j, 12680 ≤ j → j < 12760 → m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
    intro j h1 h2
    by_cases h3 : 12680 + 40 * a ≤ j ∧ j < 12680 + 40 * a + 40
    · have := hpa (j - (12680 + 40 * a)) (by omega)
      rwa [show 12680 + 40 * a + (j - (12680 + 40 * a)) = j by omega] at this
    · exact hout _ (fun ⟨j', hj', he⟩ => hframe_ne (by omega) (by omega) (by omega) he)
        (fun ⟨k', hk', he⟩ => hframe_ne (by omega) (by omega) (by omega) he)
  have hsp2 : m'.reg 2 = mh.reg 2 := by
    rw [← hm.regs 2]; show Sym.eval _ (ss.reg 2) = _
    rw [h2]; simp [Sym.eval, hb1, hcom.2.1]
  have hsp8 : m'.reg 8 = mh.reg 8 := by
    rw [← hm.regs 8]; show Sym.eval _ (ss.reg 8) = _
    rw [h8, hcom.2.2.1]; simp only [Sym.eval, hb1]; unfold frame; exact ofInt_cancel _ _
  have hcom' : Common cfg m m' := by
    refine common_frame hpre hcom (fun x hx => ?_) (fun j hj => ?_) hsp2 hsp8
    · by_cases h1 : ∃ j < 12680, x = frame cfg m + w j
      · obtain ⟨j, hj, rfl⟩ := h1
        exact .inl ⟨j, by rw [hfs]; omega, rfl, cp_not_saved (by omega)⟩
      · by_cases h0 : ∃ k < 40, x = frame cfg m + w (12680 + 40 * a + k)
        · obtain ⟨k, hk, rfl⟩ := h0
          exact absurd (hpa k hk) hx
        · exact absurd (hout x h1 h0) hx
    · by_cases h1 : j < 12680
      · have := hm.mem 1 j (by omega) (by simp [envPl, entryEnv, Env.size]; omega)
        rw [hb1] at this; rw [this]; rfl
      · by_cases h2' : j < 12760
        · rw [hpull j (by omega) h2']; exact el_frame hpre hcom hj
        · rw [hout _ (fun ⟨j', hj', he⟩ => hframe_ne (by rw [hfs] at hj; omega) (by omega) (by omega) he)
            (fun ⟨k', hk', he⟩ => hframe_ne (by rw [hfs] at hj; omega) (by omega) (by omega) he)]
          exact el_frame hpre hcom hj
  exact ⟨hcom', fun e he o ho =>
    hout _ (fun ⟨j, hj, hq⟩ => items_not_frame hpre he ho (by rw [hfs]; omega) hq)
      (fun ⟨k, hk, hq⟩ => items_not_frame hpre he ho (by rw [hfs]; omega) hq), hpull⟩

/-- The `pull` array kept by a run that keeps its bytes. -/
theorem pull_keep {g D s : Nat}
    (hpull : ∀ j, 12680 ≤ j → j < 12760 → m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j))
    (hq : SlotsAre mh (frame cfg m) (ipPull m g D s)) : SlotsAre m' (frame cfg m) (ipPull m g D s) := by
  have kp : ∀ {off : Nat} {v : Word}, 12680 ≤ off → off + 8 ≤ 12760 →
      FrameU64 mh (frame cfg m) off v → FrameU64 m' (frame cfg m) off v :=
    fun h1 h2 h t ht => by rw [hpull _ (by omega) (by omega)]; exact h t ht
  unfold ipPull at hq ⊢
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, -⟩ := hq
  exact ⟨kp (by omega) (by omega) q0, kp (by omega) (by omega) q1, kp (by omega) (by omega) q2,
    kp (by omega) (by omega) q3, kp (by omega) (by omega) q4, kp (by omega) (by omega) q5,
    kp (by omega) (by omega) q6, kp (by omega) (by omega) q7, kp (by omega) (by omega) q8,
    kp (by omega) (by omega) q9, trivial⟩

end

/-- `pull[p]`'s words as the run from `SPl` reads them: `from`, `to`, `count`. -/
theorem pl9_vals {pc : Nat} {m mh : Machine} (hA : (s5F pc .pl).A m mh) :
    ∃ F, 2 ≤ F ∧ F < 2 ^ 28 ∧
      ((Sym.init 0 0 8).eval (envPl m mh) = w (F - 1) ∧ (Sym.init 0 8 8).eval (envPl m mh) = w 0 ∧
        (Sym.init 0 16 8).eval (envPl m mh) = w F ∨
       (Sym.init 0 0 8).eval (envPl m mh) = w 0 ∧ (Sym.init 0 8 8).eval (envPl m mh) = w 0 ∧
        (Sym.init 0 16 8).eval (envPl m mh) = w 0) := by
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  have ha : a ≤ 1 := by rcases hP with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hz := i2_sizes hpre hlv hok.1 hok.2
  have h12 : mh.reg 12 = frame cfg m + w (12680 + 40 * a) := hr.2.1
  have hb : ∀ x, (envPl m mh).byte0 0 x = (mh.mem (frame cfg m + w (12680 + 40 * a) + w x)).getD 0 := by
    intro x; simp [envPl, entryEnv, Env.byte0, Env.base, h12]
  have fv : ∀ {off : Nat} {v : Word}, (12680 + 40 * a + off, v) ∈ s5B m g D s ++ S5.slots m a b c .pl →
      (Sym.init 0 off 8).eval (envPl m mh) = v := fun hm =>
    C10553.init_frame hb fun t ht => by rw [add_w_add, ← Nat.add_assoc]; exact hsl.get hm t ht
  refine ⟨iF m D g s, by omega, by omega, ?_⟩
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · exact .inl ⟨fv (by simp [S5.slots, s5B, ipPull]), fv (by simp [S5.slots, s5B, ipPull]),
      fv (by simp [S5.slots, s5B, ipPull])⟩
  · exact .inr ⟨fv (by simp [S5.slots, s5B, ipPull]), fv (by simp [S5.slots, s5B, ipPull]),
      fv (by simp [S5.slots, s5B, ipPull])⟩

end W5

theorem B9057.leaf_7950_1 : LeafGoal B9057.plan B9057.plan.cuts[377]! (B9057.plan.leaves addr% B9057 + 0x7950)[1]! := by
  -- infeasible (arithmetic): `from < to = 0`
  leaf_intro
  intro m mh hA hc
  obtain ⟨F, hF2, hF, hv⟩ := W5.pl9_vals hA
  have c1 := hc (.ltu (.init 0 0 8) (.init 0 8 8)) (by decide)
  simp only [SBool.eval] at c1
  rcases hv with ⟨h0, h8, -⟩ | ⟨h0, h8, -⟩ <;> rw [h0, h8, w_ult (by omega) (by omega)] at c1 <;> simp at c1

theorem B9057.leaf_7950_2 : LeafGoal B9057.plan B9057.plan.cuts[377]! (B9057.plan.leaves addr% B9057 + 0x7950)[2]! := by
  -- infeasible (arithmetic): `from < to = 0`
  leaf_intro
  intro m mh hA hc
  obtain ⟨F, hF2, hF, hv⟩ := W5.pl9_vals hA
  have c1 := hc (.ltu (.init 0 0 8) (.init 0 8 8)) (by decide)
  simp only [SBool.eval] at c1
  rcases hv with ⟨h0, h8, -⟩ | ⟨h0, h8, -⟩ <;> rw [h0, h8, w_ult (by omega) (by omega)] at c1 <;> simp at c1

theorem B9057.leaf_7950_3 : LeafGoal B9057.plan B9057.plan.cuts[377]! (B9057.plan.leaves addr% B9057 + 0x7950)[3]! := by
  -- infeasible (arithmetic): `to < from` only for `pull[0]`, whose `count = F ≥ 2`
  leaf_intro
  intro m mh hA hc
  obtain ⟨F, hF2, hF, hv⟩ := W5.pl9_vals hA
  have c0 := hc (.ltu (.init 0 8 8) (.init 0 0 8)) (by decide)
  have c1 := hc (.eq (.init 0 16 8) (.lit 0)) (by decide)
  simp only [SBool.eval, Sym.eval_lit, beq_iff_eq] at c0 c1
  rcases hv with ⟨h0, h8, h16⟩ | ⟨h0, h8, -⟩
  · rw [h16] at c1
    have := congrArg BitVec.toNat c1; simp only [w, BitVec.toNat_ofNat] at this; omega
  · rw [h0, h8, w_ult (by omega) (by omega)] at c0; simp at c0

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7950_0 : LeafGoal B9057.plan B9057.plan.cuts[377]! (B9057.plan.leaves addr% B9057 + 0x7950)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  have ha : a ≤ 1 := by rcases hP with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hz := i2_sizes hpre hlv hok.1 hok.2
  have hl28 := lvLen hpre
  have h11 : mh.reg (Fin.ofNat 32 11) = w (1 - a) := hr.1
  have h12 : mh.reg 12 = frame cfg m + w (12680 + 40 * a) := hr.2.1
  have r27 : mh.reg (Fin.ofNat 32 27) = ptr m := hr.2.2.1
  have hb : ∀ x, (envPl m mh).byte0 0 x = (mh.mem (frame cfg m + w (12680 + 40 * a) + w x)).getD 0 := by
    intro x; simp [envPl, entryEnv, Env.byte0, Env.base, h12]
  have fv : ∀ {off : Nat} {v : Word}, (12680 + 40 * a + off, v) ∈ s5B m g D s ++ S5.slots m a b c .pl →
      (Sym.init 0 off 8).eval (envPl m mh) = v := fun hm =>
    C10553.init_frame hb fun t ht => by rw [add_w_add, ← Nat.add_assoc]; exact hsl.get hm t ht
  have c0 := hc (.geu (.init 0 8 8) (.init 0 0 8)) (by decide)
  have ha1 : a = 1 := by
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · exfalso
      simp only [SBool.eval] at c0
      rw [fv (off := 8) (v := w 0) (by simp [S5.slots, s5B, ipPull]),
        fv (off := 0) (v := w (iF m D g s - 1)) (by simp [S5.slots, s5B, ipPull]),
        w_ult (by omega) (by omega)] at c0
      simp at c0; omega
    · rfl
  subst ha1
  obtain ⟨G, hG, hit⟩ : ∃ G, Done9 m g D G ∧ ItIs9 m mh G := by
    rcases hP with ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · exact h
  have q11 : rg9 mh 11 = 0 := rg9_of h11 (by omega)
  refine ⟨by simp, by dsimp only; simp only [bS5]; rw [q11]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hitems, hpull⟩ := W5.plStep hpre hcom (a := 1) (by omega) h12 hm' rfl (by decide) hso rfl rfl
  have hsl0 : SlotsAre mh (frame cfg m) (i1B m g D ++ ipPull m g D s) := by
    simpa only [S5.slots, s5B, List.append_nil] using hsl
  have hsl' : SlotsAre m' (frame cfg m) (s5B m g D s ++ S5.slots m 1 b c .pd) :=
    show SlotsAre m' (frame cfg m) ((i1B m g D ++ ipPull m g D s) ++ [(312, w (1 - 1))]) from
    SlotsAre.append (SlotsAre.append (plSlotsKeep hm' (by decide) (by rfl) hsl0.left)
      (W5.pull_keep hpull hsl0.right))
      ⟨plU64Val hm' (by decide) rfl (by decide) (by simp only [Sym.eval_var, envPl, entryEnv_vars, h11]),
        trivial⟩
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := by
    rd hm' 27; simp only [Sym.eval_var, envPl, entryEnv_vars, r27]
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, 1, b, c, d, hpre, he, hcom', hlv, hok, hsl',
      ⟨Nat.le_refl _, G, hG, hit.keep hitems⟩, g27, trivial⟩
  · simp only [bS5]
    rw [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28, q11,
      sl9_of hsl' (off := 312) (v := 1 - 1) (by simp [S5.slots]) (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7950_4 : LeafGoal B9057.plan B9057.plan.cuts[377]! (B9057.plan.leaves addr% B9057 + 0x7950)[4]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  have ha : a ≤ 1 := by rcases hP with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hz := i2_sizes hpre hlv hok.1 hok.2
  have hl28 := lvLen hpre
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have h11 : mh.reg (Fin.ofNat 32 11) = w (1 - a) := hr.1
  have h12 : mh.reg 12 = frame cfg m + w (12680 + 40 * a) := hr.2.1
  have r27 : mh.reg (Fin.ofNat 32 27) = ptr m := hr.2.2.1
  have hb : ∀ x, (envPl m mh).byte0 0 x = (mh.mem (frame cfg m + w (12680 + 40 * a) + w x)).getD 0 := by
    intro x; simp [envPl, entryEnv, Env.byte0, Env.base, h12]
  have fv : ∀ {off : Nat} {v : Word}, (12680 + 40 * a + off, v) ∈ s5B m g D s ++ S5.slots m a b c .pl →
      (Sym.init 0 off 8).eval (envPl m mh) = v := fun hm =>
    C10553.init_frame hb fun t ht => by rw [add_w_add, ← Nat.add_assoc]; exact hsl.get hm t ht
  have c0 := hc (.ltu (.init 0 8 8) (.init 0 0 8)) (by decide)
  have ha0 : a = 0 := by
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · rfl
    · exfalso
      simp only [SBool.eval] at c0
      rw [fv (off := 8) (v := w 0) (by simp [S5.slots, s5B, ipPull]),
        fv (off := 0) (v := w 0) (by simp [S5.slots, s5B, ipPull])] at c0
      exact absurd c0 (by decide)
  subst ha0
  obtain ⟨Gs, hB, hit⟩ : ∃ Gs, RdB9 m g D s Gs ∧ ItIs9 m mh Gs := by
    rcases hP with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · omega
  have hE' := sE_toNat hlv hl28 hB
  have hFE : iF m D g s ≤ iE9 m D g := hB.2.2.2.2.1
  have f16 := fv (off := 16) (v := w (iF m D g s)) (by simp [S5.slots, s5B, ipPull])
  have f24 := fv (off := 24) (v := w 0) (by simp [S5.slots, s5B, ipPull])
  have q11 : rg9 mh 11 = 1 := rg9_of h11 (by omega)
  have hRd := bRd5_of hsl
  refine ⟨by simp, by dsimp only; simp only [bS5]; rw [q11]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hitems, hpull⟩ := W5.plStep hpre hcom (a := 0) (by omega) h12 hm' rfl (by decide) hso rfl rfl
  have hb0 : (envPl m mh).base 0 = frame cfg m + w (12680 + 40 * 0) := by
    simp [envPl, entryEnv, Env.base, h12]
  have hsl0 : SlotsAre mh (frame cfg m) (i1B m g D ++ ipPull m g D s) := by
    simpa only [S5.slots, s5B, List.append_nil] using hsl
  have hsl' : SlotsAre m' (frame cfg m) (s5B m g D s ++ S5.slots m 0 (iF m D g s) c .rl) :=
    show SlotsAre m' (frame cfg m) ((i1B m g D ++ ipPull m g D s) ++ [(312, w 1), (320, pl0 m)]) from
    SlotsAre.append (SlotsAre.append (plSlotsKeep hm' (by decide) (by rfl) hsl0.left)
      (W5.pull_keep hpull hsl0.right))
      ⟨plU64Val hm' (by decide) rfl (by decide) (by simp only [Sym.eval_var, envPl, entryEnv_vars, h11]),
        plU64Val hm' (by decide) rfl (by decide) (by simp [Sym.eval, hb0]), trivial⟩
  have g12 : m'.reg (Fin.ofNat 32 12) = pl0 m := by rd hm' 12; simp [Sym.eval, hb0]
  have g13 : m'.reg (Fin.ofNat 32 13) = w 0 := by rd hm' 13; exact f24
  have g19 : m'.reg (Fin.ofNat 32 19) = w (2 * iF m D g s) := by
    rd hm' 19; simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, f16, W5.w_sll1]
  have g23 : m'.reg (Fin.ofNat 32 23) = w (0 + iF m D g s) := by
    rd hm' 23; simp only [Sym.eval_bin, BinOp.eval, f16, f24, w_add]
  have g26 : m'.reg (Fin.ofNat 32 26) = w (iF m D g s) := by rd hm' 26; exact f16
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := by
    rd hm' 27; simp only [Sym.eval_var, envPl, entryEnv_vars, r27]
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, 0, iF m D g s, c, d, hpre, he, hcom', hlv, hok, hsl',
      ⟨Gs, Gs, ⟨hB, rdAt_start hB, Nat.le_refl _⟩, hit.keep hitems, by omega⟩,
      g12, g13, g19, g23, g26, g27, trivial⟩
  · simp only [bS5]
    rw [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28, q11, hRd, sE_of hsl', hE',
      rg9_of g19 (by omega), rg9_of g23 (by omega)]
    simp only [w, BitVec.toNat_ofNat] at hE' ⊢
    omega

end ZesuExec.Fn.SortBlock.C9057
