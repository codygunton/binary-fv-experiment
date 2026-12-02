import ZesuExec.Fn.SortBlock.C9057.IpW5C

/-!
# `sort.block.block__anon_9057`: a redistribution step's head (S33 wave 2, W5; plan 379)

`B9057+0x79e0` in `SRl`: stores `bS` (376) and `24·bS` (368), copies `items[bS]` to frame offset
12944 (`ValIs9`); `E = be` → the rotation `B9057+0x7b50` with `idx = be`, else the skip loop
`B9057+0x7a50` with `c = be`, `skip = max ((E - be) / (2·cnt)) 1`.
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

/-- The step head's five stores (newest first). -/
def rlW : List Write :=
  [⟨0, 12960, 8, .init 1 16 8⟩, ⟨0, 12952, 8, .init 1 8 8⟩, ⟨0, 12944, 8, .init 1 0 8⟩,
    ⟨0, 368, 8, ix24 13⟩, ⟨0, 376, 8, .var 13⟩]

theorem memByte_rlW {env : Env} {j : Nat} (hj : j < 24) : memByte env rlW 0 (12944 + j) = env.byte0 1 j := by
  unfold memByte rlW
  by_cases h1 : 16 ≤ j
  · simp [List.find?, Write.covers, show 12960 ≤ 12944 + j by omega, show 12944 + j < 12968 by omega]
    rw [byteOf_init8' (by omega), show 16 + (12944 + j - 12960) = j by omega]
  by_cases h2 : 8 ≤ j
  · simp [List.find?, Write.covers, show ¬ 12960 ≤ 12944 + j by omega, show 12952 ≤ 12944 + j by omega,
      show 12944 + j < 12960 by omega]
    rw [byteOf_init8' (by omega), show 8 + (12944 + j - 12952) = j by omega]
  · simp [List.find?, Write.covers, show ¬ 12960 ≤ 12944 + j by omega, show ¬ 12952 ≤ 12944 + j by omega,
      show 12944 + j < 12952 by omega]
    rw [byteOf_init8' (by omega)]; congr 1; omega

theorem memByte_rlW_out {env : Env} {j : Nat} (hj : j < 12944 ∨ 12968 ≤ j) (hj' : j < 368 ∨ 384 ≤ j) :
    memByte env rlW 0 j = env.byte0 0 j := by
  unfold memByte rlW
  have e : ∀ x ∈ rlW, x.covers 0 j = false := by
    intro x hx
    simp only [rlW, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp only [Write.covers] <;> simp <;> omega
  rw [List.find?_eq_none.mpr fun x hx => by rw [e x hx]; decide]

theorem cp_not_saved3 {j : Nat} (hj : j < 12968) : j ∉ savedOffs cfg := by
  simp only [savedOffs, cfg, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, not_exists, not_and]
  intro s hs t ht
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

section
variable {m mh m' : Machine} {ss : SState}

theorem rlU64Val (hm : Match (envRl m mh) ss m') (hr : 0 < ss.regions.length)
    {off : Nat} {sv : Sym} {v : Word} (hsl : C10553.slotR 0 off ss.mem = .val sv)
    (hfs : off + 8 ≤ 13104) (hv : sv.eval (envRl m mh) = v) : FrameU64 m' (frame cfg m) off v := by
  intro t ht
  have hb : (envRl m mh).base 0 = frame cfg m := by simp [envRl, entryEnv, Env.base]
  rw [← hb, hm.mem 0 (off + t) hr (by simp [envRl, entryEnv, Env.size, cfg_fs]; omega),
    C10553.slotR_val hsl ht, hv]

theorem rlU64Keep (hm : Match (envRl m mh) ss m') (hr : 0 < ss.regions.length)
    {off : Nat} {v : Word} (hk : lvKeepB ss.mem off = true) (h : FrameU64 mh (frame cfg m) off v) :
    FrameU64 m' (frame cfg m) off v := by
  simp only [lvKeepB, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨hk, hfs⟩ := hk
  have hsl : C10553.slotR 0 off ss.mem = .keep := by split at hk <;> simp_all
  intro t ht
  have hb : (envRl m mh).base 0 = frame cfg m := by simp [envRl, entryEnv, Env.base]
  have hb0 : ∀ x, (envRl m mh).byte0 0 x = (mh.mem (frame cfg m + w x)).getD 0 := fun _ => rfl
  rw [← hb, hm.mem 0 (off + t) hr (by simp [envRl, entryEnv, Env.size, cfg_fs]; omega),
    C10553.slotR_keep hsl ht, hb0, h t ht]
  rfl

theorem rlSlotsKeep (hm : Match (envRl m mh) ss m') (hr : 0 < ss.regions.length) :
    ∀ {L : List (Nat × Word)}, (L.all fun p => lvKeepB ss.mem p.1) = true →
      SlotsAre mh (frame cfg m) L → SlotsAre m' (frame cfg m) L
  | [], _, _ => trivial
  | (o, v) :: L, hk, ⟨h1, h2⟩ => by
    simp only [List.all_cons, Bool.and_eq_true] at hk
    exact ⟨rlU64Keep hm hr hk.1 h1, rlSlotsKeep hm hr hk.2 h2⟩

/-- A run from `SRl` with the head's five stores: the frame copy, the frame elsewhere and the
memory outside the frame. -/
theorem rlStep (h : Pre cfg m) (hc : Common cfg m mh) (hm : Match (envRl m mh) ss m')
    (hso : SameOutside (InWritable (envRl m mh) SRl) mh m') (hreg : ss.regions.length = 2) (hw : ss.mem = rlW) :
    (∀ o < 24, m'.mem (frame cfg m + w (12944 + o)) =
      some ((mh.mem (mh.reg (Fin.ofNat 32 27) + w (24 * (mh.reg (Fin.ofNat 32 13)).toNat) + w o)).getD 0)) ∧
    (∀ j < cfg.fs, (j < 12944 ∨ 12968 ≤ j) → (j < 368 ∨ 384 ≤ j) →
      m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) ∧
    (∀ j < cfg.fs, (m'.mem (frame cfg m + w j)).isSome) ∧
    ∀ x, (¬ ∃ j < cfg.fs, x = frame cfg m + w j) → m'.mem x = mh.mem x := by
  have hb0 : (envRl m mh).base 0 = frame cfg m := by simp [envRl, entryEnv, Env.base]
  have hr : 0 < ss.regions.length := by omega
  refine ⟨fun o ho => ?_, fun j hj hout hout' => ?_, fun j hj => ?_, fun x hx => ?_⟩
  · have := hm.mem 0 (12944 + o) hr (by simp [envRl, entryEnv, Env.size, cfg_fs]; omega)
    rw [hw, memByte_rlW ho, hb0] at this
    rw [this]
    simp [envRl, entryEnv, Env.byte0, Env.base]
  · have := hm.mem 0 j hr (by simpa [envRl, entryEnv, Env.size] using hj)
    rw [hw, memByte_rlW_out hout hout', hb0] at this
    rw [this]
    simp only [Env.byte0, envRl, entryEnv, List.getD_cons_zero]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (el_frame h hc hj)
    simp [hb]
  · have := hm.mem 0 j hr (by simpa [envRl, entryEnv, Env.size] using hj)
    rw [hb0] at this; rw [this]; rfl
  · by_cases hW : InWritable (envRl m mh) SRl x
    · obtain ⟨r, R, j, hR, hRw, hj, rfl⟩ := hW
      rcases (show r = 0 ∨ r = 1 ∨ 2 ≤ r by omega) with rfl | rfl | hr
      · exact absurd ⟨j, by simpa [envRl, entryEnv, Env.size] using hj, by rw [hb0]⟩ hx
      · simp [SRl, entryState, elemR] at hR; subst hR; simp at hRw
      · simp only [SRl, entryState] at hR
        rw [List.getElem?_eq_none (by simp; omega)] at hR; cases hR
    · exact hso x hW

end

/-- `skip = q + (q < 1)`. -/
theorem w_skip9 {q : Nat} (hq : q < 2 ^ 63) :
    w q + (if (w q).ult (BitVec.ofNat 64 1) then (1 : Word) else 0) = w (max q 1) := by
  rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_ult (by omega) (by decide)]
  rcases Nat.eq_zero_or_pos q with rfl | h
  · rfl
  · rw [if_neg (by simp; omega), show max q 1 = q by omega]; simp

/-- The skip loop runs at most `2·u` rounds. -/
theorem skip_rounds9 {x u : Nat} (hu : 1 ≤ u) : x / max (x / u) 1 ≤ 2 * u := by
  rcases Nat.lt_or_ge x u with h | h
  · have : x / u = 0 := Nat.div_eq_of_lt h
    rw [this, show max 0 1 = 1 from rfl, Nat.div_one]; omega
  · have hs : 1 ≤ x / u := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    rw [show max (x / u) 1 = x / u by omega]
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have h1 := Nat.lt_mul_div_succ x (show 0 < u by omega)
    have : u * (x / u + 1) ≤ (2 * u + 1) * (x / u) := by
      have : u * (x / u + 1) ≤ u * (2 * (x / u)) := Nat.mul_le_mul_left _ (by omega)
      calc u * (x / u + 1) ≤ u * (2 * (x / u)) := this
        _ = 2 * u * (x / u) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
        _ ≤ (2 * u + 1) * (x / u) := Nat.mul_le_mul_right _ (by omega)
    exact Nat.lt_of_lt_of_le h1 this

/-- `findFirstForward`'s `skip`: `(E - be) / (2·cnt)`, at least 1. -/
theorem skip_eval {E x u : Nat} (hx : x ≤ E) (hE : E < 2 ^ 62) (hu : 1 ≤ u) (hu' : u < 2 ^ 62) :
    (if w u = 0 then -1 else (w E - w x) / w u) +
      (if (if w u = 0 then -1 else (w E - w x) / w u).ult (BitVec.ofNat 64 1) then (1 : Word) else 0) =
      w (max ((E - x) / u) 1) := by
  rw [if_neg (w_ne0 (by omega) (by omega)), w_sub' hx (by omega), wdivN (by omega) (by omega)]
  exact w_skip9 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))

end W5

set_option maxHeartbeats 400000 in
theorem B9057.leaf_79e0_0 : LeafGoal B9057.plan B9057.plan.cuts[379]! (B9057.plan.leaves addr% B9057 + 0x79e0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, hrs, hs, hb0⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrs.1
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have hbF := hrs.2.2
  have hle : a + b ≤ iE9 m D g := hrs.2.1.2.2
  have hE' := sE_toNat hlv hl28 hrs.1
  have hiE : iE9 m D g = lS m D (2 * g) := iE9_eq
  have hr' := hr
  simp only [S5.regs, RegsAre] at hr'
  obtain ⟨r12, r13, r19, r23, r26, r27, -⟩ := hr'
  have v : ∀ i, (envRl m mh).vars i = mh.reg (Fin.ofNat 32 i) := fun _ => rfl
  have s12712 : (Sym.init 0 12712 8).eval (envRl m mh) = w (lS m D (2 * g)) :=
    C10553.init_frame (fun _ => by simp [envRl, entryEnv, Env.byte0, Env.base])
      (hsl.get (by simp [S5.slots, s5B, ipPull]))
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, v, s12712, r23, beq_iff_eq] at c1
  have hEbe : a + b = iE9 m D g := by
    have := congrArg BitVec.toNat c1; simp only [w, BitVec.toNat_ofNat] at this; omega
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcp, hfr, hpres, hout⟩ := W5.rlStep hpre hcom hm' hso rfl rfl
  have hb0f : (envRl m mh).base 0 = frame cfg m := by simp [envRl, entryEnv, Env.base]
  have hsp2 : m'.reg 2 = mh.reg 2 := by
    rw [← hm'.regs 2]; show Sym.eval _ (Sym.ptr 0 0) = _
    simp [Sym.eval, hb0f, hcom.2.1]
  have hsp8 : m'.reg 8 = mh.reg 8 := by
    rw [← hm'.regs 8]; show Sym.eval _ (Sym.ptr 0 13104) = _
    rw [hcom.2.2.1]; simp only [Sym.eval, hb0f]; unfold frame; exact ofInt_cancel _ _
  have hitems : ∀ e < len m, ∀ o < cfg.E,
      m'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)) :=
    fun e he o ho => hout _ fun ⟨j, hj, hq⟩ => items_not_frame hpre he ho hj hq
  have hcom' : Common cfg m m' := by
    refine common_frame hpre hcom (fun x hx => ?_) hpres hsp2 hsp8
    by_cases hxf : ∃ j < cfg.fs, x = frame cfg m + w j
    · obtain ⟨j, hj, rfl⟩ := hxf
      by_cases hjc : (12944 ≤ j ∧ j < 12968) ∨ (368 ≤ j ∧ j < 384)
      · exact .inl ⟨j, hj, rfl, W5.cp_not_saved3 (by omega)⟩
      · exact absurd (hfr j hj (by omega) (by omega)) hx
    · exact absurd (hout x hxf) hx
  have hsl' : SlotsAre m' (frame cfg m) (s5B m g D s ++ S5.slots m a b (a + b) .ro) :=
    show SlotsAre m' (frame cfg m) ((s5B m g D s ++ [(312, w 1), (320, pl0 m)]) ++
      [(376, w a), (368, w (24 * a))]) from
    SlotsAre.append (W5.rlSlotsKeep hm' (by decide) (by rfl) hsl)
      ⟨W5.rlU64Val hm' (by decide) rfl (by decide) (by simp only [Sym.eval_var, v, r13]),
       W5.rlU64Val hm' (by decide) rfl (by decide) (by
         simp only [ix24, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, r13]
         rw [ix24_eval, w24n (by omega)]), trivial⟩
  have g19 : m'.reg (Fin.ofNat 32 19) = w (2 * b) := by rd hm' 19; simp only [Sym.eval_var, v, r19]
  have g20 : m'.reg (Fin.ofNat 32 20) = w (a + b) := by rd hm' 20; simp only [Sym.eval_var, v, r23]
  have g23 : m'.reg (Fin.ofNat 32 23) = w (a + b) := by rd hm' 23; simp only [Sym.eval_var, v, r23]
  have g26 : m'.reg (Fin.ofNat 32 26) = w b := by rd hm' 26; simp only [Sym.eval_var, v, r26]
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, a, b, a + b, d, hpre, he, hcom', hlv, hok, hsl',
      ⟨Gs, Gi, ⟨hrs, hb0, fun e h1 h2 => absurd h2 (by omega), fun e h1 h2 => absurd h2 (by omega),
        Nat.le_refl _, hle⟩, hs.keep hitems⟩, g19, g20, g23, g26, trivial⟩
  · simp only [bS5, bRo5]
    rw [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28, sE_of hsl', sE_of hsl, hE',
      sl9_of hsl' (off := 376) (v := a) (by simp [S5.slots]) (by omega),
      rg9_of g19 (by omega), rg9_of g20 (by omega), rg9_of g23 (by omega), rg9_of g26 (by omega),
      rg9_of r19 (by omega), rg9_of r23 (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_79e0_1 : LeafGoal B9057.plan B9057.plan.cuts[379]! (B9057.plan.leaves addr% B9057 + 0x79e0)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, hrs, hs, hb0⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrs.1
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have hbF := hrs.2.2
  have hle : a + b ≤ iE9 m D g := hrs.2.1.2.2
  have hE' := sE_toNat hlv hl28 hrs.1
  have hiE : iE9 m D g = lS m D (2 * g) := iE9_eq
  have hr' := hr
  simp only [S5.regs, RegsAre] at hr'
  obtain ⟨r12, r13, r19, r23, r26, r27, -⟩ := hr'
  have v : ∀ i, (envRl m mh).vars i = mh.reg (Fin.ofNat 32 i) := fun _ => rfl
  have s12712 : (Sym.init 0 12712 8).eval (envRl m mh) = w (lS m D (2 * g)) :=
    C10553.init_frame (fun _ => by simp [envRl, entryEnv, Env.byte0, Env.base])
      (hsl.get (by simp [S5.slots, s5B, ipPull]))
  have s256 : (Sym.init 0 256 8).eval (envRl m mh) = pmk m 24 :=
    C10553.init_frame (fun _ => by simp [envRl, entryEnv, Env.byte0, Env.base])
      (hsl.get (by simp [S5.slots, s5B, i1B, Lv.slots, lvBase]))
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, v, s12712, r23, bne_iff_ne, ne_eq] at c1
  have hlt : a + b < iE9 m D g := by
    rcases Nat.lt_or_ge (a + b) (iE9 m D g) with h | h
    · exact h
    · exact absurd (by rw [← hiE, show iE9 m D g = a + b by omega]) c1
  have hsk := W5.skip_rounds9 (x := iE9 m D g - (a + b)) (u := 2 * b) (by omega)
  have hdl := Nat.div_le_self (iE9 m D g - (a + b)) (2 * b)
  have e9 : (if w (2 * b) = 0 then -1 else (w (lS m D (2 * g)) - w (a + b)) / w (2 * b)) +
      (if (if w (2 * b) = 0 then -1 else (w (lS m D (2 * g)) - w (a + b)) / w (2 * b)).ult
        (BitVec.ofNat 64 1) then (1 : Word) else 0) =
      w (max ((iE9 m D g - (a + b)) / (2 * b)) 1) := by
    rw [hiE]; exact W5.skip_eval (by omega) (by omega) (by omega) (by omega)
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcp, hfr, hpres, hout⟩ := W5.rlStep hpre hcom hm' hso rfl rfl
  have hb0f : (envRl m mh).base 0 = frame cfg m := by simp [envRl, entryEnv, Env.base]
  have hsp2 : m'.reg 2 = mh.reg 2 := by
    rw [← hm'.regs 2]; show Sym.eval _ (Sym.ptr 0 0) = _
    simp [Sym.eval, hb0f, hcom.2.1]
  have hsp8 : m'.reg 8 = mh.reg 8 := by
    rw [← hm'.regs 8]; show Sym.eval _ (Sym.ptr 0 13104) = _
    rw [hcom.2.2.1]; simp only [Sym.eval, hb0f]; unfold frame; exact ofInt_cancel _ _
  have hitems : ∀ e < len m, ∀ o < cfg.E,
      m'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)) :=
    fun e he o ho => hout _ fun ⟨j, hj, hq⟩ => items_not_frame hpre he ho hj hq
  have hcom' : Common cfg m m' := by
    refine common_frame hpre hcom (fun x hx => ?_) hpres hsp2 hsp8
    by_cases hxf : ∃ j < cfg.fs, x = frame cfg m + w j
    · obtain ⟨j, hj, rfl⟩ := hxf
      by_cases hjc : (12944 ≤ j ∧ j < 12968) ∨ (368 ≤ j ∧ j < 384)
      · exact .inl ⟨j, hj, rfl, W5.cp_not_saved3 (by omega)⟩
      · exact absurd (hfr j hj (by omega) (by omega)) hx
    · exact absurd (hout x hxf) hx
  have hsl' : SlotsAre m' (frame cfg m) (s5B m g D s ++ S5.slots m a b (a + b) .fs) :=
    show SlotsAre m' (frame cfg m) ((s5B m g D s ++ [(312, w 1), (320, pl0 m)]) ++
      [(376, w a), (368, w (24 * a))]) from
    SlotsAre.append (W5.rlSlotsKeep hm' (by decide) (by rfl) hsl)
      ⟨W5.rlU64Val hm' (by decide) rfl (by decide) (by simp only [Sym.eval_var, v, r13]),
       W5.rlU64Val hm' (by decide) rfl (by decide) (by
         simp only [ix24, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, r13]
         rw [ix24_eval, w24n (by omega)]), trivial⟩
  have hbase : mh.reg (Fin.ofNat 32 27) + w (24 * (mh.reg (Fin.ofNat 32 13)).toNat) = ptr m + w (24 * a) := by
    rw [r27, r13]; simp only [w, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have hv' : ValIs9 m m' Gi a := by
    intro e he o ho
    obtain rfl : e = 0 := by omega
    simp only [cfgE] at ho
    rw [add_w_add, show 12944 + (cfg.E * 0 + o) = 12944 + o by simp [cfgE], hcp o ho, hbase, add_w_add]
    have := hs a (by omega) o (by simp only [cfgE]; omega)
    simp only [cfgE] at this
    rw [this]; rfl
  have g9 : m'.reg (Fin.ofNat 32 9) = w (max ((iE9 m D g - (a + b)) / (2 * b)) 1) := by
    rd hm' 9
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, s12712, r23, r19]
    exact e9
  have g18 : m'.reg (Fin.ofNat 32 18) = pmk m 24 := by rd hm' 18; exact s256
  have g19 : m'.reg (Fin.ofNat 32 19) = w (2 * b) := by rd hm' 19; simp only [Sym.eval_var, v, r19]
  have g20 : m'.reg (Fin.ofNat 32 20) = w (a + b) := by rd hm' 20; simp only [Sym.eval_var, v, r23]
  have g22 : m'.reg (Fin.ofNat 32 22) = w (a + b) := by rd hm' 22; simp only [Sym.eval_var, v, r23]
  have g24 : m'.reg (Fin.ofNat 32 24) = w (iE9 m D g) := by rd hm' 24; rw [s12712, hiE]
  have g26 : m'.reg (Fin.ofNat 32 26) = w b := by rd hm' 26; simp only [Sym.eval_var, v, r26]
  have g27 : m'.reg (Fin.ofNat 32 27) =
      w (iE9 m D g - max ((iE9 m D g - (a + b)) / (2 * b)) 1) := by
    rd hm' 27
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, s12712, r23, r19]
    rw [e9, ← hiE, w_sub' (by omega) (by omega)]
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, a, b, a + b, max ((iE9 m D g - (a + b)) / (2 * b)) 1, hpre, he, hcom',
      hlv, hok, hsl',
      ⟨Gs, Gi, hrs, hs.keep hitems, hb0, hv', fun e h1 h2 => absurd h2 (by omega), Nat.le_refl _,
        by omega, by omega⟩, g19, g20, g24, g26, g9, g18, g22, g27, trivial⟩
  · simp only [bS5, bSr5]
    rw [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28, sE_of hsl', sE_of hsl, hE',
      rg9_of g9 (by omega), rg9_of g19 (by omega), rg9_of g20 (by omega), rg9_of g22 (by omega),
      rg9_of r19 (by omega), rg9_of r23 (by omega)]
    omega

end ZesuExec.Fn.SortBlock.C9057
