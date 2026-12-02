import ZesuExec.Fn.SortBlock.C10553.Ip4LeavesB

/-!
# `sort.block.block__anon_10553`: a redistribution step's search (S28)

`B10553+0x5838`: `items[buffer.start]` copied to the frame value (`memcpy`, `cpy_val`) → `B10553+0x5858`:
`findFirstForward`'s skip (`skip = max((E - be) / unique, 1)`, at most `2·unique` rounds,
`skip_rounds`) or, `[be, E)` empty, the rotation.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Inv)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

/-- The skip loop runs at most `2·u` rounds. -/
theorem skip_rounds {x u : Nat} (hu : 1 ≤ u) : x / max (x / u) 1 ≤ 2 * u := by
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

theorem w_udiv {x u : Nat} (hx : x < 2 ^ 64) (hu : u < 2 ^ 64) : w x / w u = w (x / u) := by
  apply BitVec.eq_of_toNat_eq
  simp only [w, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hu]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)).symm

/-- `skip = q + (q < 1)`. -/
theorem w_skip {q : Nat} (hq : q < 2 ^ 63) :
    w q + (if (w q).ult (BitVec.ofNat 64 1) then (1 : Word) else 0) = w (max q 1) := by
  rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_ult (by omega) (by decide)]
  rcases Nat.eq_zero_or_pos q with rfl | h
  · rfl
  · rw [if_neg (by simp; omega), show max q 1 = q by omega]; simp

/-! ## `B10553+0x5838`: `items[buffer.start]` to the frame -/

theorem B10553.leaf_5838_0 : LeafGoal B10553.plan B10553.plan.cuts[261]! (B10553.plan.leaves addr% B10553 + 0x5838)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, Gi, ⟨hrd, hat, hF⟩, hsI, hb0⟩ := hP
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hle : a + b ≤ iE m D g := hat.2.2
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r21 : mh.reg (Fin.ofNat 32 21) = w b := regsAre_get hr (by simp [Ip4.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w a := regsAre_get hr (by simp [Ip4.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w (a + b) := regsAre_get hr (by simp [Ip4.regs])
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hBR := bBR_of hsl hpre hlv hip
  have q408 : sl m mh 408 = 2 * b := sl_of hsl (by simp [Ip4.slots]) (by omega)
  have q400 : sl m mh 400 = iE m D g := sl_of hsl (by simp [Ip4.slots]) (by omega)
  have q24 : rg mh 24 = a + b := rg_of r24 (by omega)
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : ItIs m m' Gi := hsI.keep hst.2
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x5858 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have e11 : (Sym.bin .add (.var 9) (.bin .mul (.var 23) (.var 27))).eval (envF cfg m mh) = ip m a := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 23 (by decide), v 27 (by decide),
      r9, r23, r27, ptr_mul, ip]; simp
  have g10 : m'.reg 10 = vbase m := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.ptr 0 54272).eval _ = _
    simp [Sym.eval, envF, entryEnv, Env.base, vbase]
  have g11 : m'.reg 11 = ip m a := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]; exact e11
  have g12 : m'.reg 12 = w 104 := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]; rfl
  have g19 : m'.reg (Fin.ofNat 32 19) = ip m a := by rw [ZesuExec.Fn.Rotate.reg_at hm' 19]; exact e11
  have g22 : m'.reg (Fin.ofNat 32 22) = w (a + b) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 22]; show (Sym.var 24).eval _ = _; rw [Sym.eval_var, v 24 (by decide), r24]
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyV_pre hpre hst.1 hs' (by omega) g10 g11 g12
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hV'', hsk, hrk⟩ := cpy_val hpre hst.1 hpost hs' (by omega) g10 g11 g12
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x5858 := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' : SlotsAre m'' (frame cfg m) (Ip4.slots m g D s a b .rv) := hsk (by simp [Ip4.slots, ip4Base, ip4Pull, lvSlots]) hsl'
  all_goals have hBR'' := bBR_of hS'' hpre hlv hip
  · exact hpc''
  · refine ip4F_iff.mpr ⟨g, D, s, a, b, c, d, k, hpre, hpc'', hcom'', hlv, hip, hS'',
      ⟨Gs, Gi, ⟨hrd, hat, hF⟩, hI'', hb0, hV''⟩, ?_, ?_⟩
    · simp only [pwBase, RegsAre]
      exact ⟨(hrk _).trans ((ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9),
        (hrk _).trans ((ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18),
        (hrk _).trans ((ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27), trivial⟩
    · simp only [Ip4.regs, RegsAre]
      exact ⟨(hrk _).trans g19, (hrk _).trans ((ZesuExec.Fn.Rotate.reg_at hm' 21).trans r21),
        (hrk _).trans g22, (hrk _).trans ((ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23), trivial⟩
  · simp only [bI4, bSr4, Callee.memcpy]
    rw [hBR''.1, hBR.1, sl_of hS'' (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hS'' (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64), q408, q400, q24,
      rg_of ((hrk _).trans g22) (by omega)]
    omega

/-! ## `B10553+0x5858`: the skip, or `[be, E)` empty -/

theorem B10553.leaf_5858_0 : LeafGoal B10553.plan B10553.plan.cuts[262]! (B10553.plan.leaves addr% B10553 + 0x5858)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, Gi, ⟨hrd, hat, hF⟩, hsI, hb0, hV⟩ := hP
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hle : a + b ≤ iE m D g := hat.2.2
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r22 : mh.reg (Fin.ofNat 32 22) = w (a + b) := regsAre_get hr (by simp [Ip4.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w a := regsAre_get hr (by simp [Ip4.regs])
  have s400 : (Sym.init 0 400 8).eval (envF cfg m mh) = w (iE m D g) := slot_init hsl (by simp [Ip4.slots])
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, s400, v 22 (by decide), r22, beq_iff_eq] at c1
  have hEab : iE m D g = a + b := by
    have := congrArg BitVec.toNat c1; simp only [w, BitVec.toNat_ofNat] at this; omega
  have hBR := bBR_of hsl hpre hlv hip
  have q408 : sl m mh 408 = 2 * b := sl_of hsl (by simp [Ip4.slots]) (by omega)
  have q400 : sl m mh 400 = iE m D g := sl_of hsl (by simp [Ip4.slots]) (by omega)
  have q22 : rg mh 22 = a + b := rg_of r22 (by omega)
  refine ⟨by simp, by dsimp only; simp only [bI4, bSr4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .ro) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hBR' := bBR_of hsl' hpre hlv hip
  have g24 : m'.reg (Fin.ofNat 32 24) = w (iE m D g) := by rw [ZesuExec.Fn.Rotate.reg_at hm' 24]; exact s400
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, a, b, iE m D g, d, k, hpre, he, hst.1, hlv, hip, hsl',
      ⟨Gs, Gi, ⟨⟨hrd, hat, hF⟩, hb0, fun e h1 h2 => by omega, fun e h1 h2 => by omega, hle, Nat.le_refl _⟩,
        hsI.keep hst.2⟩, ?_, ?_⟩
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨r9, r18, r27, -⟩ := hb'
      exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
        (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, trivial⟩
    · have := hr
      simp only [Ip4.regs, RegsAre] at this ⊢
      obtain ⟨q19, q21, q22, q23, -⟩ := this
      exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 19).trans q19, (ZesuExec.Fn.Rotate.reg_at hm' 21).trans q21,
        (ZesuExec.Fn.Rotate.reg_at hm' 22).trans q22, (ZesuExec.Fn.Rotate.reg_at hm' 23).trans q23, g24, trivial⟩
  · simp only [bI4, bSr4, bRt, h2, h3]
    rw [hBR'.1, hBR.1, sl_of hsl' (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hsl' (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64), q408, q400, q22,
      rg_of g24 (by omega), rg_of ((ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22) (by omega),
      rg_of ((ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23) (by omega)]
    have : 2 * b / 2 / 2 + (iE m D g - (a + b)) / 2 + (iE m D g - a) / 2 ≤ b := by omega
    omega

theorem B10553.leaf_5858_1 : LeafGoal B10553.plan B10553.plan.cuts[262]! (B10553.plan.leaves addr% B10553 + 0x5858)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, Gi, ⟨hrd, hat, hF⟩, hsI, hb0, hV⟩ := hP
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hle : a + b ≤ iE m D g := hat.2.2
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r22 : mh.reg (Fin.ofNat 32 22) = w (a + b) := regsAre_get hr (by simp [Ip4.regs])
  have s400 : (Sym.init 0 400 8).eval (envF cfg m mh) = w (iE m D g) := slot_init hsl (by simp [Ip4.slots])
  have s408 : (Sym.init 0 408 8).eval (envF cfg m mh) = w (2 * b) := slot_init hsl (by simp [Ip4.slots])
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, s400, v 22 (by decide), r22, bne_iff_ne, ne_eq] at c1
  have hEab : a + b < iE m D g := by
    rcases Nat.lt_or_ge (a + b) (iE m D g) with h | h
    · exact h
    · exact absurd (by rw [show iE m D g = a + b by omega]) c1
  -- the skip
  obtain ⟨q, hq⟩ : ∃ q, q = (iE m D g - (a + b)) / (2 * b) := ⟨_, rfl⟩
  have hqle : q ≤ iE m D g - (a + b) := by rw [hq]; exact Nat.div_le_self _ _
  have eq : (Sym.bin .divu (.bin .sub (.init 0 400 8) (.var 22)) (.init 0 408 8)).eval (envF cfg m mh) = w q := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, s400, s408, v 22 (by decide), r22]
    have hne : w (2 * b) ≠ 0 := fun h => by
      have := congrArg BitVec.toNat h; simp only [w, BitVec.toNat_ofNat] at this; simp at this; omega
    rw [if_neg hne]
    rw [w_sub (by omega) (by omega), w_udiv (by omega) (by omega), hq]
  have esk : (Sym.bin .add (.bin .divu (.bin .sub (.init 0 400 8) (.var 22)) (.init 0 408 8))
      (.bin .sltu (.bin .divu (.bin .sub (.init 0 400 8) (.var 22)) (.init 0 408 8)) (.lit 1))).eval (envF cfg m mh) =
      w (max q 1) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval] at eq ⊢
    rw [eq]; exact w_skip (by omega)
  have hBR := bBR_of hsl hpre hlv hip
  have q408 : sl m mh 408 = 2 * b := sl_of hsl (by simp [Ip4.slots]) (by omega)
  have q400 : sl m mh 400 = iE m D g := sl_of hsl (by simp [Ip4.slots]) (by omega)
  have q22 : rg mh 22 = a + b := rg_of r22 (by omega)
  refine ⟨by simp, by dsimp only; simp only [bI4, bSr4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .fs) := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hBR' := bBR_of hsl' hpre hlv hip
  have g20 : m'.reg (Fin.ofNat 32 20) = w (iE m D g - max q 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 20]
    show (Sym.bin .sub (.init 0 400 8) _).eval _ = _
    rw [Sym.eval_bin, esk, s400]; exact w_sub (by omega) (by omega)
  have g24 : m'.reg (Fin.ofNat 32 24) = w (a + b) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 24]; show (Sym.var 22).eval _ = _; rw [Sym.eval_var, v 22 (by decide), r22]
  have g25 : m'.reg (Fin.ofNat 32 25) = w (max q 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 25]; exact esk
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, a, b, a + b, max q 1, k, hpre, he, hst.1, hlv, hip, hsl',
      ⟨Gs, Gi, ⟨hrd, hat, hF⟩, hsI.keep hst.2, hb0, val_keepF hm' (by decide) (by rfl) hcom hpre hV,
        fun e h1 h2 => by omega, Nat.le_refl _, by omega, by omega⟩, ?_, ?_⟩
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨r9, r18, r27, -⟩ := hb'
      exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
        (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, trivial⟩
    · have := hr
      simp only [Ip4.regs, RegsAre] at this ⊢
      obtain ⟨q19, q21, q22, q23, -⟩ := this
      exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 19).trans q19, g20, (ZesuExec.Fn.Rotate.reg_at hm' 21).trans q21,
        (ZesuExec.Fn.Rotate.reg_at hm' 22).trans q22, (ZesuExec.Fn.Rotate.reg_at hm' 23).trans q23, g24, g25, trivial⟩
  · simp only [bI4, bSr4]
    rw [hBR'.1, hBR.1, sl_of hsl' (by simp [Ip4.slots]) (by omega : 2 * b < 2 ^ 64),
      sl_of hsl' (by simp [Ip4.slots]) (by omega : iE m D g < 2 ^ 64), q408, q400, q22,
      rg_of g24 (by omega), rg_of g25 (by omega), rg_of ((ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22) (by omega)]
    have hsr := skip_rounds (x := iE m D g - (a + b)) (u := 2 * b) (by omega)
    rw [← hq] at hsr
    omega

end ZesuExec.Fn.SortBlock.C10553
