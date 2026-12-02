import ZesuExec.Fn.SortBlock.C10553.Ip4LeavesA2

/-!
# `sort.block.block__anon_10553`: the `pull` loop's leaves (S28)

`B10553+0x5784` (after the insertion sort) → the `pull` loop's head `B10553+0x57bc` with `pull_index =
0`; the head (`SPull`): `pull[0]` (`from > to`, `count = F`) starts the redistribution
(`rdAt_start`, `B10553+0x5838`), `pull[1]` (all zero) goes to `B10553+0x579c`; the three other leaves
are infeasible (the `pull` array as the distinct-keys path leaves it); `B10553+0x579c` → the next
`pull` entry or the level's end; `B10553+0x5808` (a redistribution step done) → the next step or,
the buffer used up, `B10553+0x579c` (`rd_done`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Inv)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

section
variable {m mh m' : Machine} {lS : SState}

/-- The items across a run from `SPull`. -/
theorem items_keepPull (h : Pre cfg m)
    (hout : ∀ x, ¬ (∃ j < 53672, x = frame cfg m + w j) → m'.mem x = mh.mem x)
    {G : Nat → Nat → Byte} (hs : ItIs m mh G) : ItIs m m' G :=
  hs.keep fun e he o ho => hout _ fun ⟨j, hj, hx⟩ =>
    frame_keep_items.items_not_frame' h (in_items h he ho) (j := j) (by simp only [cfg_fs]; omega) hx

/-- `sp`, `s0` after a run from `SPull`. -/
theorem pull_sp (hc : Common cfg m mh) (hm : Match (envPull m mh) lS m') (h2 : lS.reg 2 = .ptr 0 0)
    (h8 : lS.reg 8 = .ptr 0 54800) : m'.reg 2 = mh.reg 2 ∧ m'.reg 8 = mh.reg 8 := by
  constructor
  · rw [show m'.reg 2 = m'.reg (Fin.ofNat 32 2) from rfl, ZesuExec.Fn.Rotate.reg_at hm 2, h2]
    simp [Sym.eval, envPull, entryEnv, Env.base, hc.2.1]
  · rw [show m'.reg 8 = m'.reg (Fin.ofNat 32 8) from rfl, ZesuExec.Fn.Rotate.reg_at hm 8, h8]
    simp only [Sym.eval_ptr, envPull, entryEnv, Env.base, List.getD_cons_zero]
    rw [show mh.reg 8 = m.reg 2 from hc.2.2.1]; unfold frame
    exact ofInt_cancel _ 54800

end

/-! ## `B10553+0x5784` → the `pull` loop -/

theorem B10553.leaf_5784_0 : LeafGoal B10553.plan B10553.plan.cuts[257]! (B10553.plan.leaves addr% B10553 + 0x5784)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, hrd, hsI⟩ := hP
  have hBR := bBR_of hsl hpre hlv hip
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s 0 b .pl) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hBR' := bBR_of hsl' hpre hlv hip
  have g10 : m'.reg (Fin.ofNat 32 10) = frame cfg m + w (53672 + 40 * 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 10]; show (Sym.ptr 0 53672).eval _ = _
    simp [Sym.eval, envF, entryEnv, Env.base]
  have g12 : m'.reg (Fin.ofNat 32 12) = w (1 - 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 12]; rfl
  have g25 : m'.reg (Fin.ofNat 32 25) = pm m := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 25]; show (Sym.init 0 416 8).eval _ = _
    exact slot_init hsl (by simp [Ip4.slots, ip4Base, lvSlots])
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, 0, b, c, d, k, hpre, he, hst.1, hlv, hip, hsl',
      .inl ⟨rfl, Gs, hrd, hsI.keep hst.2⟩, ?_, ?_⟩
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨r9, r18, r27, -⟩ := hb'
      exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
        (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, trivial⟩
    · simp only [Ip4.regs, RegsAre]; exact ⟨g10, g12, g25, trivial⟩
  · simp only [bI4]
    rw [hBR'.1, hBR'.2, hBR.1, hBR.2, rg_of g12 (by decide)]
    omega

/-! ## `B10553+0x579c`: the next `pull` entry or the level's end -/

theorem B10553.leaf_579c_0 : LeafGoal B10553.plan B10553.plan.cuts[258]! (B10553.plan.leaves addr% B10553 + 0x579c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨ha, G, hdn, hsI⟩ := hP
  have s392 : (Sym.init 0 392 8).eval (envF cfg m mh) = w (1 - a) := slot_init hsl (by simp [Ip4.slots])
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s392, bne_iff_ne, ne_eq] at c1
  have ha0 : a = 0 := by
    rcases (show a = 0 ∨ a = 1 by omega) with h | h
    · exact h
    · subst h; exact absurd (by decide) c1
  subst ha0
  have hBR := bBR_of hsl hpre hlv hip
  have q392 : sl m mh 392 = 1 := sl_of hsl (by simp [Ip4.slots]) (by decide)
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hsl'' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s 1 b .pl) :=
    slots_sub hsl' (by intro p hp; simp only [Ip4.slots] at hp ⊢; exact List.mem_append_left _ hp)
  have hBR' := bBR_of hsl'' hpre hlv hip
  have g10 : m'.reg (Fin.ofNat 32 10) = frame cfg m + w (53672 + 40 * 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 10]; show (Sym.ptr 0 53712).eval _ = _
    simp [Sym.eval, envF, entryEnv, Env.base]
  have g12 : m'.reg (Fin.ofNat 32 12) = w (1 - 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 12]; rfl
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, 1, b, c, d, k, hpre, he, hst.1, hlv, hip, hsl'',
      .inr ⟨rfl, G, hdn, hsI.keep hst.2⟩, ?_, ?_⟩
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨r9, r18, r27, -⟩ := hb'
      exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
        (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, trivial⟩
    · have r25 : mh.reg (Fin.ofNat 32 25) = pm m := regsAre_get hr (by simp [Ip4.regs])
      simp only [Ip4.regs, RegsAre]; exact ⟨g10, g12, (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, trivial⟩
  · simp only [bI4]
    rw [hBR'.1, hBR.1, rg_of g12 (by decide), q392]
    omega

theorem B10553.leaf_579c_1 : LeafGoal B10553.plan B10553.plan.cuts[258]! (B10553.plan.leaves addr% B10553 + 0x579c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨ha, G, hdn, hsI⟩ := hP
  have s392 : (Sym.init 0 392 8).eval (envF cfg m mh) = w (1 - a) := slot_init hsl (by simp [Ip4.slots])
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s392, beq_iff_eq] at c1
  have ha1 : a = 1 := by
    rcases (show a = 0 ∨ a = 1 by omega) with h | h
    · subst h; exact absurd c1 (by decide)
    · exact h
  subst ha1
  have hl26 := len_lt hpre
  have hBR := bBR_of hsl hpre hlv hip
  have q392 : sl m mh 392 = 0 := sl_of hsl (by simp [Ip4.slots]) (by decide)
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have g14 : m'.reg (Fin.ofNat 32 14) = w (lR m D g) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 14]; show (Sym.init 0 264 8).eval _ = _
    exact slot_init hsl (by simp [Ip4.slots, ip4Base])
  have g15 : m'.reg (Fin.ofNat 32 15) = w (lS m D g) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 15]; show (Sym.init 0 280 8).eval _ = _
    exact slot_init hsl (by simp [Ip4.slots, ip4Base])
  have g20 : m'.reg (Fin.ofNat 32 20) = w D := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 20]; show (Sym.init 0 272 8).eval _ = _
    exact slot_init hsl (by simp [Ip4.slots, ip4Base, lvSlots])
  have r25 : mh.reg (Fin.ofNat 32 25) = pm m := regsAre_get hr (by simp [Ip4.regs])
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  exit_intro
  all_goals dsimp only
  · exact he
  · refine lvF_iff.mpr ⟨g, D, hpre, he, hst.1, hlv,
      slots_sub hsl' (by intro p hp; simp [Ip4.slots, ip4Base, hp]), ⟨G, hdn, hsI.keep hst.2⟩, ?_⟩
    simp only [lvRegs, RegsAre]
    exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, g14, g15, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      g20, (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, trivial⟩
  · show bLe m m' ≤ _
    simp only [bI4]
    unfold bLe
    rw [show m'.reg 15 = m'.reg (Fin.ofNat 32 15) from rfl, g15, lv_reg15 hlv hl26, hBR.1, q392]
    omega

/-! ## The `pull` loop's head `B10553+0x57bc` -/

section
variable {m mh : Machine} {g D s : Nat}

/-- The fields of `pull[p]` read through `a0`. -/
theorem pull_fields {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L)
    (hL : ∀ q ∈ ip4Pull m g D s, q ∈ L) {p : Nat} (hp : p ≤ 1)
    (h10 : mh.reg 10 = frame cfg m + w (53672 + 40 * p)) :
    (Sym.init 1 0 8).eval (envPull m mh) = w (if p = 0 then iF4 m D g s - 1 else 0) ∧
    (Sym.init 1 8 8).eval (envPull m mh) = w 0 ∧
    (Sym.init 1 16 8).eval (envPull m mh) = w (if p = 0 then iF4 m D g s else 0) ∧
    (Sym.init 1 24 8).eval (envPull m mh) = w 0 ∧
    (Sym.init 1 32 8).eval (envPull m mh) = w (if p = 0 then iE m D g else 0) := by
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
  · simp only [if_true]
    exact ⟨pull_init hs h10 (hL _ (by simp [ip4Pull])), pull_init hs h10 (hL _ (by simp [ip4Pull])),
      pull_init hs h10 (hL _ (by simp [ip4Pull])), pull_init hs h10 (hL _ (by simp [ip4Pull])),
      pull_init hs h10 (hL _ (by simp [ip4Pull]))⟩
  · simp only [show (1 : Nat) ≠ 0 by decide, if_false]
    exact ⟨pull_init hs h10 (hL _ (by simp [ip4Pull])), pull_init hs h10 (hL _ (by simp [ip4Pull])),
      pull_init hs h10 (hL _ (by simp [ip4Pull])), pull_init hs h10 (hL _ (by simp [ip4Pull])),
      pull_init hs h10 (hL _ (by simp [ip4Pull]))⟩

end

/-- The facts at the `pull` loop's head. -/
theorem pl_facts {m mh : Machine} (hA : (ip4F addr% B10553 + 0x57bc .pl).A m mh) :
    ∃ g D s a b c d k, Pre cfg m ∧ mh.pc.toNat = addr% B10553 + 0x57bc ∧ Common cfg m mh ∧ LvOk m g D ∧
      Ip4Ok m g D s ∧ SlotsAre mh (frame cfg m) (ip4Base m g D s) ∧
      ((a = 0 ∧ ∃ Gs, RdB m D g s Gs ∧ ItIs m mh Gs) ∨ (a = 1 ∧ ∃ G, Done m D g G ∧ ItIs m mh G)) ∧
      RegsAre mh (pwBase m) ∧ mh.reg 10 = frame cfg m + w (53672 + 40 * a) ∧
      mh.reg (Fin.ofNat 32 12) = w (1 - a) ∧ mh.reg (Fin.ofNat 32 25) = pm m ∧
      RegsAre mh (Ip4.regs m g D s a b c d k .pl) := by
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ip4F_iff.mp hA
  exact ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb,
    regsAre_get hr (by simp [Ip4.regs]), regsAre_get hr (by simp [Ip4.regs]),
    regsAre_get hr (by simp [Ip4.regs]), hr⟩

theorem B10553.leaf_57bc_1 : LeafGoal B10553.plan B10553.plan.cuts[259]! (B10553.plan.leaves addr% B10553 + 0x57bc)[1]! := by
  -- infeasible (distinct keys)
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, h10, h12, h25, hr⟩ := pl_facts hA
  have ha : a ≤ 1 := by rcases hP with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hz := ip_sizes hpre hlv hip
  obtain ⟨f0, f8, -, -, -⟩ := pull_fields hsl (fun q hq => List.mem_append_right _ hq) ha h10
  have c1 := hc _ List.mem_cons_self
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exfalso
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · simp only [SBool.eval, f0, f8, ↓reduceIte] at c1
    rw [w_ult (by decide) (by omega)] at c1; simp at c1; omega
  · simp only [SBool.eval, f0, f8, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at c2
    exact absurd c2 (by decide)

theorem B10553.leaf_57bc_2 : LeafGoal B10553.plan B10553.plan.cuts[259]! (B10553.plan.leaves addr% B10553 + 0x57bc)[2]! := by
  -- infeasible (distinct keys)
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, h10, h12, h25, hr⟩ := pl_facts hA
  have ha : a ≤ 1 := by rcases hP with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hz := ip_sizes hpre hlv hip
  obtain ⟨f0, f8, -, -, -⟩ := pull_fields hsl (fun q hq => List.mem_append_right _ hq) ha h10
  have c1 := hc _ List.mem_cons_self
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exfalso
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · simp only [SBool.eval, f0, f8, ↓reduceIte] at c1
    rw [w_ult (by decide) (by omega)] at c1; simp at c1; omega
  · simp only [SBool.eval, f0, f8, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at c2
    exact absurd c2 (by decide)

theorem B10553.leaf_57bc_3 : LeafGoal B10553.plan B10553.plan.cuts[259]! (B10553.plan.leaves addr% B10553 + 0x57bc)[3]! := by
  -- infeasible (distinct keys)
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, h10, h12, h25, hr⟩ := pl_facts hA
  have ha : a ≤ 1 := by rcases hP with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hz := ip_sizes hpre hlv hip
  obtain ⟨f0, f8, f16, -, -⟩ := pull_fields hsl (fun q hq => List.mem_append_right _ hq) ha h10
  have c1 := hc _ List.mem_cons_self
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exfalso
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · simp only [SBool.eval, Sym.eval_lit, f16, ↓reduceIte, beq_iff_eq] at c2
    have := congrArg BitVec.toNat c2; simp only [w, BitVec.toNat_ofNat] at this; omega
  · simp only [SBool.eval, f0, f8, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at c1
    exact absurd c1 (by decide)

theorem B10553.leaf_57bc_0 : LeafGoal B10553.plan B10553.plan.cuts[259]! (B10553.plan.leaves addr% B10553 + 0x57bc)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, h10, h12, h25, hr⟩ := pl_facts hA
  have ha : a ≤ 1 := by rcases hP with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hz := ip_sizes hpre hlv hip
  obtain ⟨f0, f8, -, -, -⟩ := pull_fields hsl (fun q hq => List.mem_append_right _ hq) ha h10
  have c1 := hc _ List.mem_cons_self
  have ha1 : a = 1 := by
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · simp only [SBool.eval, f0, f8, ↓reduceIte] at c1
      rw [w_ult (by decide) (by omega)] at c1; simp at c1; omega
    · rfl
  subst ha1
  obtain ⟨G, hdn, hsI⟩ : ∃ G, Done m D g G ∧ ItIs m mh G := by
    rcases hP with ⟨h0, -⟩ | ⟨-, h⟩
    · omega
    · exact h
  have hBR := bBR_of (ph := .pl) (a := 1) (b := b) hsl hpre hlv hip
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hsp := pull_sp hcom hm' rfl rfl
  obtain ⟨hc', hout⟩ := stepPull hpre hcom hm' rfl hso hsp.1 hsp.2
  have hsl' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s 1 b .pd) := by
    simp only [Ip4.slots]
    refine SlotsAre.append (slotsAre_keepPull hpre hm' rfl hout (by rfl) hsl) ⟨?_, trivial⟩
    exact pullU64_val hm' rfl (sv := .var 12) rfl (by decide) (by
      show mh.reg (Fin.ofNat 32 12) = _; exact h12)
  have hBR' := bBR_of hsl' hpre hlv hip
  have q392 : sl m m' 392 = 0 := sl_of hsl' (by simp [Ip4.slots]) (by decide)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, 1, b, c, d, k, hpre, he, hc', hlv, hip, hsl',
      ⟨Nat.le_refl _, G, hdn, items_keepPull hpre hout hsI⟩, ?_, ?_⟩
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨r9, r18, r27, -⟩ := hb'
      exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
        (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, trivial⟩
    · simp only [Ip4.regs, RegsAre]; exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 25).trans h25, trivial⟩
  · simp only [bI4]
    rw [hBR'.1, hBR.1, q392, rg_of h12 (by decide)]
    omega

theorem B10553.leaf_57bc_4 : LeafGoal B10553.plan B10553.plan.cuts[259]! (B10553.plan.leaves addr% B10553 + 0x57bc)[4]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, h10, h12, h25, hr⟩ := pl_facts hA
  have ha : a ≤ 1 := by rcases hP with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  obtain ⟨f0, f8, f16, f24, f32⟩ := pull_fields hsl (fun q hq => List.mem_append_right _ hq) ha h10
  have c1 := hc _ List.mem_cons_self
  have ha0 : a = 0 := by
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · rfl
    · simp only [SBool.eval, f0, f8, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at c1
      exact absurd c1 (by decide)
  subst ha0
  simp only [↓reduceIte] at f0 f16 f32
  obtain ⟨Gs, hrd, hsI⟩ : ∃ Gs, RdB m D g s Gs ∧ ItIs m mh Gs := by
    rcases hP with ⟨-, h⟩ | ⟨h01, -⟩
    · exact h
    · omega
  have hBR := bBR_of (ph := .pl) (a := 0) (b := b) hsl hpre hlv hip
  refine ⟨by simp, by dsimp only; simp only [bI4]; rw [rg_of h12 (by decide)]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hsp := pull_sp hcom hm' rfl rfl
  obtain ⟨hc', hout⟩ := stepPull hpre hcom hm' rfl hso hsp.1 hsp.2
  have hsl' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s 0 (iF4 m D g s) .rl) := by
    simp only [Ip4.slots]
    refine SlotsAre.append (slotsAre_keepPull hpre hm' rfl hout (by rfl) hsl) ⟨?_, ?_, ?_, trivial⟩
    · exact pullU64_val hm' rfl (sv := .var 12) rfl (by decide) (by
        show mh.reg (Fin.ofNat 32 12) = _; exact h12)
    · exact pullU64_val hm' rfl (sv := .init 1 32 8) rfl (by decide) f32
    · exact pullU64_val hm' rfl (sv := .bin .sll (.init 1 16 8) (.lit 1)) rfl (by decide) (by
        simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, f16, shl1])
  have hBR' := bBR_of hsl' hpre hlv hip
  have g21 : m'.reg (Fin.ofNat 32 21) = w (iF4 m D g s) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 21]; exact f16
  have g23 : m'.reg (Fin.ofNat 32 23) = w 0 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 23]; exact f24
  have g24 : m'.reg (Fin.ofNat 32 24) = w (0 + iF4 m D g s) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 24]
    show (Sym.bin .add (.init 1 24 8) (.init 1 16 8)).eval _ = _
    simp only [Sym.eval_bin, BinOp.eval, f24, f16, w_add]
  have q408 : sl m m' 408 = 2 * iF4 m D g s := sl_of hsl' (by simp [Ip4.slots]) (by omega)
  have q400 : sl m m' 400 = iE m D g := sl_of hsl' (by simp [Ip4.slots]) (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, 0, iF4 m D g s, c, d, k, hpre, he, hc', hlv, hip, hsl',
      ⟨Gs, Gs, ⟨hrd, rdAt_start hrd, Nat.le_refl _⟩, items_keepPull hpre hout hsI, by omega⟩, ?_, ?_⟩
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨r9, r18, r27, -⟩ := hb'
      exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
        (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, trivial⟩
    · simp only [Ip4.regs, RegsAre]; exact ⟨g21, g23, g24, trivial⟩
  · simp only [bI4]
    rw [hBR'.1, hBR.1, hBR.2, q408, q400, rg_of h12 (by decide), rg_of g24 (by omega)]
    have : iF4 m D g s ≤ iE m D g := hrd.2.2.2.2.1
    omega

/-! ## `B10553+0x5808`: a redistribution step done -/

theorem w_sub_add_w {a b c : Nat} (hab : a + b ≤ c) (hb : 1 ≤ b) (hc : c < 2 ^ 62) :
    w (a + 1) - w (a + b) + w c = w (a + (c - (a + b)) + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [w, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem bv_zero_sub_sub (x z : Word) : 0 - (x - (x + z)) = z := by
  bv_omega

theorem w_zero_sub {a b : Nat} (hb : 1 ≤ b) :
    0 - (w (a + 1) - w (a + b)) = w (b - 1) := by
  rw [show a + b = a + 1 + (b - 1) by omega, ← w_add (a + 1) (b - 1)]; exact bv_zero_sub_sub _ _

theorem w_sub2 {b : Nat} (hb : 1 ≤ b) : w (2 * b) + BitVec.ofNat 64 18446744073709551614 = w (2 * (b - 1)) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rw [show 2 * (b' + 1) = 2 * b' + 2 by omega, ← w_add, BitVec.add_assoc,
    show w 2 + BitVec.ofNat 64 18446744073709551614 = 0 by decide]
  simp

theorem B10553.leaf_5808_0 : LeafGoal B10553.plan B10553.plan.cuts[260]! (B10553.plan.leaves addr% B10553 + 0x5808)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, Gi, ⟨hrd, hat, hF⟩, hsI, hb0, hbc, hcE⟩ := hP
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r22 : mh.reg (Fin.ofNat 32 22) = w (a + b) := regsAre_get hr (by simp [Ip4.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w a := regsAre_get hr (by simp [Ip4.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w c := regsAre_get hr (by simp [Ip4.regs])
  have r25 : mh.reg (Fin.ofNat 32 25) = pm m := regsAre_get hr (by simp [Ip4.regs])
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 23 (by decide),
    v 22 (by decide), r23, r22, beq_iff_eq] at c1
  have hb1 : a + 1 = a + b := w_add_eq (y := 1) (by rw [c1]) (by omega) (by decide) (by omega)
  have hBR := bBR_of hsl hpre hlv hip
  have q408 : sl m mh 408 = 2 * b := sl_of hsl (by simp [Ip4.slots]) (by omega)
  have q400 : sl m mh 400 = iE m D g := sl_of hsl (by simp [Ip4.slots]) (by omega)
  have q24 : rg mh 24 = c := rg_of r24 (by omega)
  refine ⟨by simp, by dsimp only; simp only [bI4, bRt]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl'' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s 0 b .pd) :=
    slotsAre_keep hm' (by decide) (by rfl) (slots_sub hsl (by
      intro p hp; simp only [Ip4.slots, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      rcases hp with h | h <;> simp [h]))
  have hBR' := bBR_of hsl'' hpre hlv hip
  have q392 : sl m m' 392 = 1 := sl_of hsl'' (by simp [Ip4.slots]) (by decide)
  have hb1' : b - 1 = 0 := by omega
  rw [hb1'] at hat
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, 0, b, c, d, k, hpre, he, hst.1, hlv, hip, hsl'',
      ⟨Nat.zero_le _, Gi, rd_done (lv_sR hlv) hrd hat, hsI.keep hst.2⟩, ?_, ?_⟩
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨r9, r18, r27, -⟩ := hb'
      exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
        (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, trivial⟩
    · simp only [Ip4.regs, RegsAre]; exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, trivial⟩
  · simp only [bI4, bRt]
    rw [hBR'.1, hBR.1, q392, q408, q400, q24]
    omega

theorem B10553.leaf_5808_1 : LeafGoal B10553.plan B10553.plan.cuts[260]! (B10553.plan.leaves addr% B10553 + 0x5808)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, Gi, ⟨hrd, hat, hF⟩, hsI, hb0, hbc, hcE⟩ := hP
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r22 : mh.reg (Fin.ofNat 32 22) = w (a + b) := regsAre_get hr (by simp [Ip4.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w a := regsAre_get hr (by simp [Ip4.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w c := regsAre_get hr (by simp [Ip4.regs])
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 23 (by decide),
    v 22 (by decide), r23, r22, bne_iff_ne, ne_eq] at c1
  have hb1 : b ≠ 1 := fun h1 => c1 (by rw [h1, w_add])
  have hBR := bBR_of hsl hpre hlv hip
  have q408 : sl m mh 408 = 2 * b := sl_of hsl (by simp [Ip4.slots]) (by omega)
  have q400 : sl m mh 400 = iE m D g := sl_of hsl (by simp [Ip4.slots]) (by omega)
  have q24 : rg mh 24 = c := rg_of r24 (by omega)
  have s408 : (Sym.init 0 408 8).eval (envF cfg m mh) = w (2 * b) := slot_init hsl (by simp [Ip4.slots])
  refine ⟨by simp, by dsimp only; simp only [bI4, bRt]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hk : SlotsAre m' (frame cfg m) (ip4Base m g D s ++ [(392, w 1), (400, w (iE m D g))]) :=
    slotsAre_keep hm' (by decide) (by rfl) (slots_sub hsl (by
      intro p hp; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      simp only [Ip4.slots, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rcases hp with h | h | h <;> simp [h]))
  have h408 : FrameU64 m' (frame cfg m) 408 (w (2 * (b - 1))) :=
    frameU64_val hm' (by decide) (sv := .bin .add (.init 0 408 8) (.lit 18446744073709551614)) rfl
      (by decide) (by simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s408]; exact w_sub2 (by omega))
  have hsl' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s (a + (c - (a + b)) + 1) (b - 1) .rl) :=
    slots_sub (SlotsAre.append hk (L' := [(408, w (2 * (b - 1)))]) ⟨h408, trivial⟩) (by
      intro p hp
      simp only [Ip4.slots, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      rcases hp with h | h | h | h <;> simp [h])
  have hBR' := bBR_of hsl' hpre hlv hip
  have q408' : sl m m' 408 = 2 * (b - 1) := sl_of hsl' (by simp [Ip4.slots]) (by omega)
  have q400' : sl m m' 400 = iE m D g := sl_of hsl' (by simp [Ip4.slots]) (by omega)
  have g21 : m'.reg (Fin.ofNat 32 21) = w (b - 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 21]
    show (Sym.bin .sub (.lit 0) (.bin .sub (.bin .add (.var 23) (.lit 1)) (.var 22))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 23 (by decide), v 22 (by decide),
      r23, r22]
    rw [show (BitVec.ofNat 64 1) = w 1 from rfl, w_add]; exact w_zero_sub (by omega)
  have g23 : m'.reg (Fin.ofNat 32 23) = w (a + (c - (a + b)) + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 23]
    show (Sym.bin .add (.bin .sub (.bin .add (.var 23) (.lit 1)) (.var 22)) (.var 24)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 23 (by decide), v 22 (by decide),
      v 24 (by decide), r23, r22, r24]
    rw [show (BitVec.ofNat 64 1) = w 1 from rfl, w_add]; exact w_sub_add_w hbc (by omega) (by omega)
  have g24 : m'.reg (Fin.ofNat 32 24) = w (a + (c - (a + b)) + 1 + (b - 1)) := by
    rw [(ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24]; congr 1; omega
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, a + (c - (a + b)) + 1, b - 1, c, d, k, hpre, he, hst.1, hlv, hip, hsl',
      ⟨Gs, Gi, ⟨hrd, hat, hF⟩, hsI.keep hst.2, by omega⟩, ?_, ?_⟩
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨r9, r18, r27, -⟩ := hb'
      exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
        (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, trivial⟩
    · simp only [Ip4.regs, RegsAre]; exact ⟨g21, g23, g24, trivial⟩
  · simp only [bI4, bRt]
    rw [hBR'.1, hBR.1, q408, q400, q24, q408', q400', rg_of g24 (by omega)]
    have : a + (c - (a + b)) + 1 + (b - 1) = c := by omega
    rw [this]; omega

end ZesuExec.Fn.SortBlock.C10553

