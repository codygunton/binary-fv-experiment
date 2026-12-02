import ZesuExec.Fn.SortBlock.C10553.IpMergeLib

/-!
# `sort.block.block__anon_10553`: the pair loop's final merge, leaves (S28, P3; plan 456–471)
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy Inv MergeOf Sorted)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

/-! ## Helpers -/

section
variable {m mh : Machine}

/-- A frame slot's `u64` read off the slots. -/
theorem u64_of {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) {o v : Nat} (hm : (o, w v) ∈ L)
    (hv : v < 2 ^ 64) : MergeInPlace.u64 mh (frame cfg m) o = v := by
  rw [MergeInPlace.u64_frame (SlotsAre.get hs hm), w_toNat hv]

theorem rN_of {r v : Nat} (h : mh.reg (Fin.ofNat 32 r) = w v) (hv : v < 2 ^ 64) : rN r mh = v := by
  unfold rN; rw [h, w_toNat hv]

private theorem sN_of {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) {o v : Nat} (hm : (o, w v) ∈ L)
    (hv : v < 2 ^ 64) : sN o m mh = v := u64_of hs hm hv

/-- The next item's address. -/
private theorem ip_succ (m : Machine) (k : Nat) : ip m k + w 104 = ip m (k + 1) := by
  simp only [ip]; rw [BitVec.add_assoc, w_add, Nat.mul_succ]

theorem ip_add (m : Machine) (a b : Nat) : ip m a + w b * w 104 = ip m (a + b) := by
  simp only [ip]; rw [BitVec.add_assoc, w_mul, w_add, Nat.mul_add, Nat.mul_comm b]

theorem w104_add (a b : Nat) : w (104 * a + 104) + w b * w 104 = w (104 * (a + b) + 104) := by
  rw [w_mul, w_add]; congr 1; rw [Nat.mul_add]; omega

theorem ptr_add2 (m : Machine) (a b : Nat) : ptr m + w 0 + (w (104 * (a + 1)) + w b * w 104) = ip m (a + b + 1) := by
  simp only [ip]; rw [w_mul, w_add, BitVec.add_assoc, w_add, Nat.zero_add]; congr 2; rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega

theorem ptr_add3 (m : Machine) (a b : Nat) : ptr m + w (104 * a) + w b * w 104 = ip m (a + b) := ip_add m a b

/-- The pair's floor read off slots 192 and 280. -/
theorem bF_of {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) {g D j : Nat}
    (h192 : (192, w (pe m D g j)) ∈ L) (h280 : (280, w (lS m D g)) ∈ L) (hlv : LvOk m g D)
    (hj : 2 * j * g < D) (hl : len m < 2 ^ 26) :
    bF (sN 192 m mh) m mh = 2 ^ 56 * (31 - Nat.log2 (lS m D g)) + 2 ^ 20 + 2 ^ 53 +
      2 ^ 29 * (len m - pe m D g j) + 2 ^ 20 + 64 := by
  have hpe := (pair_bounds hlv hj).2.2.1
  simp only [bF, bI0, sN]
  rw [slS_eq hs h280 hlv hl, u64_of hs h192 (by omega)]

end

/-- `w a = w b` as numbers below `2^64`. -/
theorem w_inj {a b : Nat} (h : w a = w b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [w_toNat ha, w_toNat hb] at this

/-- A byte loop's offset register read off its base. -/
private theorem wdE {mh : Machine} {r r' v : Nat} {p : Word} (h : mh.reg (Fin.ofNat 32 r) = p + w v)
    (h' : mh.reg (Fin.ofNat 32 r') = p) (hv : v < 2 ^ 64) : wd r r' mh = v := by
  simp only [wd, h, h']
  rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp only [w, BitVec.toNat_ofNat]; omega

private theorem ptr_add4 (m : Machine) (a b : Nat) :
    ptr m + w 0 + (w (104 * a + 104) + w b * w 104) = ip m (a + b + 1) := by
  rw [show 104 * a + 104 = 104 * (a + 1) by omega, ptr_add2]

private theorem xchB_commE {a b : Nat} (k : Nat) (G : Nat → Nat → Byte) (h : a ≠ b) :
    xchB a b k G = xchB b a k G := by
  funext e o; simp only [xchB]
  by_cases h1 : e = a
  · subst h1; simp [h]
  · simp [h1]

/-- The cache across a step that keeps every frame byte. -/
private theorem cache_frE {m mh m' : Machine} {Ch : Nat → Nat → Byte}
    (hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j))
    (h : CacheIs m mh Ch) : CacheIs m m' Ch :=
  h.keep fun e he o ho => by
    unfold cbase; rw [add_w_add]; exact hk _ (by simp only [cfg_fs, cfgE] at *; omega)

private theorem row_swapE (E a b z : Nat) (G : Nat → Nat → Byte) :
    row E (swapE G a b) z = if z = a then row E G b else if z = b then row E G a else row E G z := by
  unfold row
  by_cases h1 : z = a
  · subst h1; simp [swapE]
  · by_cases h2 : z = b
    · subst h2; simp [swapE, h1]
    · simp [swapE, h1, h2]

/-! ## `B10553+0x5214`: the final merge's start (`lastA ≤ 512`, cache) -/

theorem B10553.leaf_5214_0 : LeafGoal B10553.plan B10553.plan.cuts[456]! (B10553.plan.leaves addr% B10553 + 0x5214)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r23, r24, r25, r26, r27, r30, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_var, envF_vars cfg m mh 24 (by decide),
    envF_vars cfg m mh 30 (by decide), r24, r30, beq_iff_eq] at hc0
  have he0 := w_inj hc0 (by omega) (by omega)
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  have hB' := bF_of hsl' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  exit_intro
  all_goals dsimp only
  · exact he
  · have hkr : ∀ r ∈ [9, 18, 19, 23, 25, 26, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
      intro r hr''
      rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
      simp at hr''
      rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have g24 : m'.reg (Fin.ofNat 32 24) = w 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 24]; rfl
    refine i3F_of (vars16 (fun j => if j = 10 then 0 else if j = 11 then 0 else x j)) (vars16_tail _)
      hpre he hst.1 hlv hip ?_ ?_ ?_
    · have hs2 : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++
          I3.slots m x .c254) :=
        SlotsAre.append (SlotsAre.left hsl') ⟨SlotsAre.get hsl' (by simp [I3.slots]),
          SlotsAre.get hsl' (by simp [I3.slots]), SlotsAre.get hsl' (by simp [I3.slots]), trivial⟩
      exact hs2
    · have h0 := xfin_keep (fin_start0 hP) hst.2 (cache_keep hm' (by decide) (by rfl) hcom hpre (Nat.le_refl _))
      obtain ⟨G1, Gp, Chr, Gr, Ch, G, hc', hG, hC, hI, hn, h5, hM, hX⟩ := h0
      have hY : (0 : Nat) = (xYf m x Gr).length := by
        have : xe m x = pe m (x 1) (x 0) (x 2) := rfl
        simp only [length_rowsAt]; omega
      exact ⟨G1, Gp, Chr, Gr, Ch, G, hc', hG, hC, hI, hn, h5, hM, hX, Or.inr hY⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 19 (by simp)).trans r19,
        (hkr 23 (by simp)).trans r23, g24, (hkr 25 (by simp)).trans r25, (hkr 26 (by simp)).trans r26,
        (hkr 27 (by simp)).trans r27, trivial⟩
  · simp only [I3.bud]; rw [hB, hB']; omega

theorem B10553.leaf_5214_1 : LeafGoal B10553.plan B10553.plan.cuts[456]! (B10553.plan.leaves addr% B10553 + 0x5214)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r23, r24, r25, r26, r27, r30, -⟩ := hr'
  have hc0 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval, Sym.eval_var, envF_vars cfg m mh 19 (by decide),
    envF_vars cfg m mh 30 (by decide), r19, r30, beq_iff_eq] at hc0
  have he0 := w_inj hc0 (by omega) (by omega)
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  have hB' := bF_of hsl' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  exit_intro
  all_goals dsimp only
  · exact he
  · have hkr : ∀ r ∈ [9, 18, 19, 23, 25, 26, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
      intro r hr''
      rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
      simp at hr''
      rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have g24 : m'.reg (Fin.ofNat 32 24) = w 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 24]; rfl
    refine i3F_of (vars16 (fun j => if j = 10 then 0 else if j = 11 then 0 else x j)) (vars16_tail _)
      hpre he hst.1 hlv hip ?_ ?_ ?_
    · have hs2 : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++
          I3.slots m x .c254) :=
        SlotsAre.append (SlotsAre.left hsl') ⟨SlotsAre.get hsl' (by simp [I3.slots]),
          SlotsAre.get hsl' (by simp [I3.slots]), SlotsAre.get hsl' (by simp [I3.slots]), trivial⟩
      exact hs2
    · have h0 := xfin_keep (fin_start0 hP) hst.2 (cache_keep hm' (by decide) (by rfl) hcom hpre (Nat.le_refl _))
      obtain ⟨G1, Gp, Chr, Gr, Ch, G, hc', hG, hC, hI, hn, h5, hM, hX⟩ := h0
      have hl0 : (0 : Nat) = xll m x := by omega
      exact ⟨G1, Gp, Chr, Gr, Ch, G, hc', hG, hC, hI, hn, h5, hM, hX, Or.inl hl0⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 19 (by simp)).trans r19,
        (hkr 23 (by simp)).trans r23, g24, (hkr 25 (by simp)).trans r25, (hkr 26 (by simp)).trans r26,
        (hkr 27 (by simp)).trans r27, trivial⟩
  · simp only [I3.bud]; rw [hB, hB']; omega

theorem B10553.leaf_5214_2 : LeafGoal B10553.plan B10553.plan.cuts[456]! (B10553.plan.leaves addr% B10553 + 0x5214)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r23, r24, r25, r26, r27, r30, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_var, envF_vars cfg m mh 24 (by decide),
    envF_vars cfg m mh 30 (by decide), r24, r30, bne_iff_ne, ne_eq] at hc0
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval, Sym.eval_var, envF_vars cfg m mh 19 (by decide),
    envF_vars cfg m mh 30 (by decide), r19, r30, bne_iff_ne, ne_eq] at hc1
  have he0 : xla m x + xll m x ≠ xe m x := fun h => hc0 (by rw [h])
  have he1 : xll m x ≠ 0 := fun h => hc1 (by rw [h, Nat.add_zero])
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  have hB' := bF_of hsl' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  have s48 : (Sym.init 0 48 8).eval (envF cfg m mh) = w (xe m x) := slot_init hsl (by simp [I3.slots])
  have e11 : (Sym.bin .sub (.lit 0) (.init 0 48 8)).eval (envF cfg m mh) = neg (xe m x) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s48]; exact neg_eq (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · have hkr : ∀ r ∈ [9, 18, 19, 27, 30], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
      intro r hr''
      rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
      simp at hr''
      rcases hr'' with rfl | rfl | rfl | rfl | rfl <;> rfl
    have g24 : m'.reg (Fin.ofNat 32 24) = w 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 24]; rfl
    have g11 : m'.reg (Fin.ofNat 32 11) = neg (xe m x) := by rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; exact e11
    have s392 : FrameU64 m' (frame cfg m) 392 (w (xll m x)) :=
      frameU64_val hm' (by decide) (sv := .var 26) rfl (by decide) (by rw [Sym.eval_var, v 26 (by decide), r26])
    have s408 : FrameU64 m' (frame cfg m) 408 (neg (xe m x)) :=
      frameU64_val hm' (by decide) (sv := .bin .sub (.lit 0) (.init 0 48 8)) rfl (by decide) e11
    refine i3F_of (vars16 (fun j => if j = 10 then 0 else if j = 11 then 0 else x j)) (vars16_tail _)
      hpre he hst.1 hlv hip ?_ ?_ ?_
    · have hs2 : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++
          I3.slots m x .c120) :=
        SlotsAre.append (SlotsAre.left hsl') ⟨SlotsAre.get hsl' (by simp [I3.slots]),
          SlotsAre.get hsl' (by simp [I3.slots]), SlotsAre.get hsl' (by simp [I3.slots]), s392, s408, trivial⟩
      exact hs2
    · have h0 := xfin_keep (fin_start0 hP) hst.2 (cache_keep hm' (by decide) (by rfl) hcom hpre (Nat.le_refl _))
      obtain ⟨G1, Gp, Chr, Gr, Ch, G, hc', hG, hC, hI, hn, h5, hM, hX⟩ := h0
      have hY : 0 < (xYf m x Gr).length := by
        have : xe m x = pe m (x 1) (x 0) (x 2) := rfl
        simp only [length_rowsAt]; omega
      have hl0 : 0 < xll m x := by omega
      exact ⟨G1, Gp, Chr, Gr, Ch, G, hc', hG, hC, hI, hn, h5, hM, hX, hl0, hY⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, g11, (hkr 18 (by simp)).trans r18, (hkr 19 (by simp)).trans r19,
        g24, (hkr 27 (by simp)).trans r27, (hkr 30 (by simp)).trans r30, trivial⟩
  · have q19 : m'.reg (Fin.ofNat 32 19) = w (xla m x) := by
      rw [ZesuExec.Fn.Rotate.reg_at hm' 19]; exact r19
    have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
    simp only [I3.bud]
    rw [hB, hB', sN_of hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      sN_of hsl' (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      rN_of r19 (by omega), rN_of q19 (by omega)]
    omega

/-! ## `B10553+0x5250` → `B10553+0x5280`: the next element's addresses -/

theorem B10553.leaf_5250_0 : LeafGoal B10553.plan B10553.plan.cuts[457]! (B10553.plan.leaves addr% B10553 + 0x5250)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r11, r18, r19, r24, r27, r30, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, hM, hX, h10, h11⟩ := hP
  have hYl : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  have hB' := bF_of hsl' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  have hkr : ∀ r ∈ [9, 18, 19, 24, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl <;> rfl
  have g10 : m'.reg (Fin.ofNat 32 10) = neg 0 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 10]; show (Sym.lit 0).eval _ = _; rw [Sym.eval_lit]; decide
  exit_intro
  all_goals dsimp only
  · exact he
  · have g20 : m'.reg (Fin.ofNat 32 20) = cp m (x 10) := by
      rw [ZesuExec.Fn.Rotate.reg_at hm' 20]
      show (Sym.bin .add (.ptr 0 424) (.bin .mul (.var 24) (.var 27))).eval (envF cfg m mh) = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 24 (by decide), v 27 (by decide), r24, r27,
        cbase_eq, ptr_mul]
    have g21 : m'.reg (Fin.ofNat 32 21) = ip m (xla m x + x 10 + x 11 + 0) := by
      rw [ZesuExec.Fn.Rotate.reg_at hm' 21]
      show (Sym.bin .add (.var 9) (.bin .mul (.var 19) (.var 27))).eval (envF cfg m mh) = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 19 (by decide), v 27 (by decide),
        r9, r19, r27, ptr_mul, BitVec.add_assoc, w_add, Nat.zero_add, Nat.add_zero]
    have g22 : m'.reg (Fin.ofNat 32 22) = ip m (xla m x + xll m x + x 11 + 0) := by
      rw [ZesuExec.Fn.Rotate.reg_at hm' 22]
      show (Sym.bin .add (.var 9) (.bin .mul (.var 30) (.var 27))).eval (envF cfg m mh) = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 30 (by decide), v 27 (by decide),
        r9, r30, r27, ptr_mul, BitVec.add_assoc, w_add, Nat.zero_add, Nat.add_zero]
    have g23 : m'.reg (Fin.ofNat 32 23) = w (xla m x + xll m x + x 11) := by
      rw [ZesuExec.Fn.Rotate.reg_at hm' 23]; show (Sym.var 30).eval (envF cfg m mh) = _; rw [Sym.eval_var, v 30 (by decide), r30]
    have g25 : m'.reg (Fin.ofNat 32 25) = w (xla m x + xll m x + x 11) - w (xe m x) := by
      rw [ZesuExec.Fn.Rotate.reg_at hm' 25]
      show (Sym.bin .add (.var 11) (.var 30)).eval (envF cfg m mh) = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 11 (by decide), v 30 (by decide), r11, r30]
      exact neg_add_w (e := xe m x) (by omega)
    refine i3F_of (vars16 (fun j => if j = 12 then 0 else x j)) (vars16_tail _)
      hpre he hst.1 hlv hip hsl' ?_ ?_
    · have h0 : XFin m mh x (fun Gp Chr Gr Ch G => (xll m x) ≤ 512 ∧
          MergeAt cfg.E cfg.key (xP m x) Gr G (xla m x) (xll m x) (xL m x Gp) (xYf m x Gr) (x 10) (x 11 + 0) ∧
          MergeX cfg.E (xP m x) Gr G Ch (xll m x) (xL m x Gp) ∧ x 10 < (xll m x) ∧
          x 11 + 0 < (xYf m x Gr).length) :=
        ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, hM, hX, h10, h11⟩
      exact xfin_keep h0 hst.2 (cache_keep hm' (by decide) (by rfl) hcom hpre (Nat.le_refl _))
    · simp only [I3.regs, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, g10, (hkr 18 (by simp)).trans r18, (hkr 19 (by simp)).trans r19,
        g20, g21, g22, g23, (hkr 24 (by simp)).trans r24, g25, (hkr 27 (by simp)).trans r27, trivial⟩
  · have q19 : m'.reg (Fin.ofNat 32 19) = w (xla m x + x 10 + x 11) := (hkr 19 (by simp)).trans r19
    simp only [I3.bud, tN]
    rw [g10, neg_toNat (by omega), hB, hB', sN_of hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      sN_of hsl' (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      rN_of r19 (by omega), rN_of q19 (by omega)]
    omega

/-! ## `B10553+0x5280` → the comparator → `B10553+0x5294` -/

theorem B10553.leaf_5280_0 : LeafGoal B10553.plan B10553.plan.cuts[458]! (B10553.plan.leaves addr% B10553 + 0x5280)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r18, r19, r20, r21, r22, r23, r24, r25, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, hM, hX, h10, h11⟩ := hP
  have hYl : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  have hs192 := sN_of hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
  have ht10 : tN 10 mh = x 12 := by unfold tN; rw [r10, neg_toNat (by omega)]
  have hb0 : I3.bud m mh .c150 = 2 ^ 56 * (31 - Nat.log2 (lS m (x 1) (x 0))) + 2 ^ 20 + 2 ^ 53 +
      2 ^ 29 * (len m - pe m (x 1) (x 0) (x 2)) + 2 ^ 20 + 64 +
      2 ^ 11 * (pe m (x 1) (x 0) (x 2) - (xla m x + x 10 + x 11 + x 12)) + 900 := by
    simp only [I3.bud]; rw [hB, hs192, rN_of r19 (by omega), ht10]
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hkr : ∀ r ∈ [9, 18, 19, 20, 21, 22, 23, 24, 25, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hkC := cache_keep hm' (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hG' := hG.keep hst.2
  have hC' := hC.keep hkC
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x5294 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have hBi : xla m x + xll m x + x 11 + x 12 < len m := by omega
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (xla m x + xll m x + x 11 + x 12)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 22).eval (envF cfg m mh) = _
    rw [Sym.eval_var, v 22 (by decide), r22, cfgE]
  have g11 : m'.reg 11 = cbase m + w (cfg.E * x 10) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 20).eval (envF cfg m mh) = _
    rw [Sym.eval_var, v 20 (by decide), r20, cfgE]
  have g26 : m'.reg (Fin.ofNat 32 26) = neg (x 12) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 26]; show (Sym.var 10).eval (envF cfg m mh) = _
    rw [Sym.eval_var, v 10 (by decide), r10]
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack hpre
  have hfit := pre_hfit hpre
  have hdj := hpre.2.2.2.2.2.2.1
  unfold Disjoint at hdj; simp only at hdj
  have t0 : (ptr m + w (cfg.E * (xla m x + xll m x + x 11 + x 12)) + w 80).toNat =
      (ptr m).toNat + 104 * (xla m x + xll m x + x 11 + x 12) + 80 := by
    rw [add_w_add, field_toNat hpre hBi (by decide), cfgE]; omega
  have t1 : (cbase m + w (cfg.E * x 10) + w 80).toNat = (frame cfg m).toNat + 424 + 104 * x 10 + 80 := by
    rw [cbase_add, add_w_add, frame_addr hpre (by simp only [cfg_fs, cfgE]; omega), cfgE]; omega
  have hR' : RegsAre m' (I3.regs m x .c164) := by
    simp only [I3.regs, RegsAre]
    exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 19 (by simp)).trans r19,
      (hkr 20 (by simp)).trans r20, (hkr 21 (by simp)).trans r21, (hkr 22 (by simp)).trans r22,
      (hkr 23 (by simp)).trans r23, (hkr 24 (by simp)).trans r24, (hkr 25 (by simp)).trans r25, g26,
      (hkr 27 (by simp)).trans r27, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · refine call_pre_gen hpre hst.1 g10 g11 t0 t1 (field_ok hpre hG' hBi)
      (by rw [cbase_add, cfgE]; exact field_ok_frame hpre hst.1 (by simp only [cfg_fs]; omega)) ?_ ?_ ?_
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
    all_goals simp only [cfg_fs, cfg_stack, cfgE] at *; omega
  all_goals rename_i m'' hpost
  all_goals have hq := call_post_gen hpre hst.1 hpost
  · rw [hq.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hR'' := regsW_call hq.2.2.2.2 rfl hR'
    have hkI : ∀ e < len m, ∀ o < cfg.E,
        m''.mem (ptr m + w (cfg.E * e + o)) = m'.mem (ptr m + w (cfg.E * e + o)) := fun e he o ho =>
      hq.2.1 _ (fun hx => items_not_stack hpre (in_items hpre he ho)
        (by unfold InRange at hx ⊢; simp only [cfg_stack]; omega))
    have hkC2 : ∀ e < 512, ∀ o < cfg.E,
        m''.mem (cbase m + w (cfg.E * e + o)) = m'.mem (cbase m + w (cfg.E * e + o)) := fun e he o ho => by
      rw [cbase_add]
      exact hq.2.1 _ (frame_off_call hpre (by simp only [cfg_fs, cfgE] at *; omega))
    refine i3F_of (vars16 x) (vars16_tail _) hpre
      (by rw [hq.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
      hq.1 hlv hip (slotsW_call hpre hst.1 hpost hsl' rfl) ?_ hR''
    refine ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG'.keep hkI, hC'.keep hkC2, hI, hn, h5, hM, hX, h10, h11, ?_⟩
    rw [hq.2.2.1, g10, g11, key_at hG' hBi, key_at hC' (by omega)]; rfl
  · have hS'' := slotsW_call hpre hst.1 hpost hsl' rfl
    have hR'' := regsW_call hq.2.2.2.2 rfl hR'
    have p19 : m''.reg (Fin.ofNat 32 19) = w (xla m x + x 10 + x 11) := regsAre_get hR'' (by simp [I3.regs])
    have p26 : m''.reg (Fin.ofNat 32 26) = neg (x 12) := regsAre_get hR'' (by simp [I3.regs])
    have hB' := bF_of hS'' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
    rw [hb0]
    simp only [I3.bud, ltC, BaLessThan.bound, tN]
    rw [hB', sN_of hS'' (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      rN_of p19 (by omega), p26, neg_toNat (by omega)]
    omega

/-! ## `B10553+0x5294`: the comparison's outcomes (one element moved) -/

theorem B10553.leaf_5294_0 : LeafGoal B10553.plan B10553.plan.cuts[459]! (B10553.plan.leaves addr% B10553 + 0x5294)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, hM, hX, h10, h11, h10r⟩ := hP
  have hc0 := hc _ List.mem_cons_self
  have hlt := res_eq h10r (by simpa [I3.env, SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc0)
  have hYl : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  have hs192 := sN_of hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
  have ht26 : tN 26 mh = x 12 := by unfold tN; rw [r26, neg_toNat (by omega)]
  have hb0 : I3.bud m mh .c164 = 2 ^ 56 * (31 - Nat.log2 (lS m (x 1) (x 0))) + 2 ^ 20 + 2 ^ 53 +
      2 ^ 29 * (len m - pe m (x 1) (x 0) (x 2)) + 2 ^ 20 + 64 +
      2 ^ 11 * (pe m (x 1) (x 0) (x 2) - (xla m x + x 10 + x 11 + x 12)) + 400 := by
    simp only [I3.bud]; rw [hB, hs192, rN_of r19 (by omega), ht26]
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hkr : ∀ r ∈ [9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hkC := cache_keep hm' (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hG' := hG.keep hst.2
  have hC' := hC.keep hkC
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x52d4 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have hE0 : xla m x + x 10 + (x 11 + x 12) < len m := by omega
  have hE1 : xla m x + xll m x + (x 11 + x 12) < len m := by omega
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (xla m x + x 10 + (x 11 + x 12))) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 21).eval (envF cfg m mh) = _
    rw [Sym.eval_var, v 21 (by decide), r21, cfgE]; simp only [ip, Nat.add_assoc]
  have g11 : m'.reg 11 = frame cfg m + w (424 + cfg.E * x 10) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 20).eval (envF cfg m mh) = _
    rw [Sym.eval_var, v 20 (by decide), r20]; show cbase m + w (104 * x 10) = _; rw [cbase_add, cfgE]
  have g12 : m'.reg 12 = w 104 := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]; rfl
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack hpre
  have hfit := pre_hfit hpre
  have hram := pre_ram hpre
  have hdj := hpre.2.2.2.2.2.2.1
  unfold Disjoint at hdj; simp only at hdj
  have hai' : 424 + cfg.E * x 10 + 104 ≤ cfg.fs := by simp only [cfgE, cfg_fs]; omega
  have t1 : (m'.reg 11).toNat = (frame cfg m).toNat + 424 + 104 * x 10 := by
    rw [g11, frame_addr hpre (by omega), cfgE]; omega
  have t0 : (m'.reg 10).toNat = (ptr m).toNat + 104 * (xla m x + x 10 + (x 11 + x 12)) := by
    rw [g10]; have := field_toNat hpre hE0 (j := 0) (by decide); simpa [cfgE] using this
  have hne : m'.reg 10 ≠ m'.reg 11 := fun heq => by
    have := congrArg BitVec.toNat heq; rw [t0, t1] at this
    simp only [cfg_fs, cfg_stack, cfgE] at *; omega
  have hdI := dst_item hpre hE0 g10 g12
  exit_intro
  all_goals dsimp only
  · exact he
  · refine cpy_pre (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
      hst.1.2.2.2.2.2.2 fun _ => ⟨?_, ?_, ?_, ?_⟩
    · rw [t1, g12]; simp only [w, BitVec.toNat_ofNat]
      simp only [cfg_fs, cfg_stack, cfgE] at *; unfold Layout.ramLo Layout.ramHi at *; omega
    · intro i hi; rw [g12] at hi; simp only [w, BitVec.toNat_ofNat] at hi; rw [g11, add_w_add,
        frame_eq_low hpre (by omega)]
      exact hst.1.2.2.2.2.1 _ (by simp only [cfg_fs, cfg_stack, cfgE] at *; omega)
    · have := Nat.mul_le_mul_left 104 hE0
      rw [t0, g12]; simp only [cfgE] at hram; simp only [w, BitVec.toNat_ofNat]; omega
    · intro i hi; rw [g12] at hi; simp only [w, BitVec.toNat_ofNat] at hi; rw [g10, add_w_add]
      have := Nat.mul_le_mul_left 104 hE0
      exact slice_some hG' (by simp only [cfgE]; omega)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals have hk : ∀ r, m''.reg r = m'.reg r := memcpy_reg hpost
  · rw [memcpy_eq hpost]; dsimp only
    rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hS : SliceIs cfg.E (len m) (ptr m) m''
        (fun e o => if e = xla m x + x 10 + (x 11 + x 12) then Ch (x 10) o else G e o) := by
      refine cpy_elem hpre hpost hG' hE0 g10 g12 hne
        (by rw [t1]; simp only [cfg_fs] at *; unfold Layout.ramHi at hhi; omega) fun o ho => ⟨?_, ?_⟩
      · rw [g11, add_w_add]
        exact stack_not_scratch hpre (frame_in_stack hpre (by omega))
      · rw [g11, add_w_add, show 424 + cfg.E * x 10 + o = 424 + (cfg.E * x 10 + o) by omega, ← cbase_add]
        exact hC' (x 10) (by omega) o (by rw [cfgE]; exact ho)
    have hkC2 : ∀ e < 512, ∀ o < cfg.E,
        m''.mem (cbase m + w (cfg.E * e + o)) = m'.mem (cbase m + w (cfg.E * e + o)) := fun e he o ho => by
      rw [cbase_add]
      have hst' := frame_in_stack hpre (show 424 + (cfg.E * e + o) < cfg.fs by simp only [cfg_fs, cfgE] at *; omega)
      exact cpy_keep hpre hpost (.inr hst') fun hx => items_not_stack hpre (hdI _ hx) hst'
    have hlt' : ltBy cfg.key (row cfg.E G (xla m x + xll m x + (x 11 + x 12))) (row cfg.E Ch (x 10)) = false := by
      rw [← Nat.add_assoc]; exact hlt
    have hstep := mergeAtX_takeX (Gm' := fun e o => if e = xla m x + x 10 + (x 11 + x 12) then
        Ch (x 10) o else G e o) hM hX h10 h11 (by omega) hlt' (fun z => by
      by_cases hz : z = xla m x + x 10 + (x 11 + x 12) <;> simp [row, hz])
    have hR'' : RegsAre m'' (I3.regs m x .c1a4) := by
      simp only [I3.regs, RegsAre]
      exact ⟨(hk _).trans ((hkr 9 (by simp)).trans r9), (hk _).trans ((hkr 18 (by simp)).trans r18),
        (hk _).trans ((hkr 19 (by simp)).trans r19), (hk _).trans ((hkr 23 (by simp)).trans r23),
        (hk _).trans ((hkr 24 (by simp)).trans r24), (hk _).trans ((hkr 26 (by simp)).trans r26),
        (hk _).trans ((hkr 27 (by simp)).trans r27), trivial⟩
    refine i3F_of (vars16 x) (vars16_tail _) hpre ?_ ?_ hlv hip
      (slots_cpy (lo := cfg.fs) hpre hpost (fun x hx => .inl (hdI x hx)) hsl' rfl (Nat.le_refl _))
      ⟨G1, Gp, Chr, Gr, Ch, _, hcx, hS, hC'.keep hkC2, hI, hn, h5, hstep.1, hstep.2, h11⟩ hR''
    · rw [memcpy_eq hpost]; dsimp only
      rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
    · exact common_cpy hpre hst.1 hpost fun x hx => .inl (hdI x hx)
  · have hS'' := slots_cpy (lo := cfg.fs) hpre hpost (fun x hx => .inl (hdI x hx)) hsl' rfl (Nat.le_refl _)
    have p19 : m''.reg (Fin.ofNat 32 19) = w (xla m x + x 10 + x 11) :=
      (hk _).trans ((hkr 19 (by simp)).trans r19)
    have p26 : m''.reg (Fin.ofNat 32 26) = neg (x 12) := (hk _).trans ((hkr 26 (by simp)).trans r26)
    have hB' := bF_of hS'' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
    rw [hb0]
    simp only [I3.bud, Callee.memcpy, tN]
    rw [hB', sN_of hS'' (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      rN_of p19 (by omega), p26, neg_toNat (by omega)]
    omega

theorem B10553.leaf_5294_1 : LeafGoal B10553.plan B10553.plan.cuts[459]! (B10553.plan.leaves addr% B10553 + 0x5294)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, hM, hX, h10, h11, h10r⟩ := hP
  have hc0 := hc _ List.mem_cons_self
  have hlt := res_ne h10r (by simpa [I3.env, SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc0)
  have hYl : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  have hs192 := sN_of hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
  have ht26 : tN 26 mh = x 12 := by unfold tN; rw [r26, neg_toNat (by omega)]
  have hb0 : I3.bud m mh .c164 = 2 ^ 56 * (31 - Nat.log2 (lS m (x 1) (x 0))) + 2 ^ 20 + 2 ^ 53 +
      2 ^ 29 * (len m - pe m (x 1) (x 0) (x 2)) + 2 ^ 20 + 64 +
      2 ^ 11 * (pe m (x 1) (x 0) (x 2) - (xla m x + x 10 + x 11 + x 12)) + 400 := by
    simp only [I3.bud]; rw [hB, hs192, rN_of r19 (by omega), ht26]
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hkr : ∀ r ∈ [9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hkC := cache_keep hm' (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hG' := hG.keep hst.2
  have hC' := hC.keep hkC
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x52b0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have hE0 : xla m x + x 10 + (x 11 + x 12) < len m := by omega
  have hE1 : xla m x + xll m x + (x 11 + x 12) < len m := by omega
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (xla m x + x 10 + (x 11 + x 12))) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 21).eval (envF cfg m mh) = _
    rw [Sym.eval_var, v 21 (by decide), r21, cfgE]; simp only [ip, Nat.add_assoc]
  have g11 : m'.reg 11 = ptr m + w (cfg.E * (xla m x + xll m x + (x 11 + x 12))) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 22).eval (envF cfg m mh) = _
    rw [Sym.eval_var, v 22 (by decide), r22, cfgE]; simp only [ip, Nat.add_assoc]
  have g12 : m'.reg 12 = w 104 := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]; rfl
  have hfit := pre_hfit hpre
  have hram := pre_ram hpre
  have t1 : (m'.reg 11).toNat = (ptr m).toNat + 104 * (xla m x + xll m x + (x 11 + x 12)) := by
    rw [g11]; have := field_toNat hpre hE1 (j := 0) (by decide); simpa [cfgE] using this
  have t0 : (m'.reg 10).toNat = (ptr m).toNat + 104 * (xla m x + x 10 + (x 11 + x 12)) := by
    rw [g10]; have := field_toNat hpre hE0 (j := 0) (by decide); simpa [cfgE] using this
  have hne : m'.reg 10 ≠ m'.reg 11 := fun heq => by
    have := congrArg BitVec.toNat heq; rw [t0, t1] at this; omega
  have h104 : 104 * (xla m x + xll m x + (x 11 + x 12)) + 104 ≤ 104 * len m := by
    have := Nat.mul_le_mul_left 104 hE1; omega
  have hdI := dst_item hpre hE0 g10 g12
  exit_intro
  all_goals dsimp only
  · exact he
  · refine cpy_pre (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
      hst.1.2.2.2.2.2.2 fun _ => ⟨?_, ?_, ?_, ?_⟩
    · rw [t1, g12]; simp only [cfgE] at hram; simp only [w, BitVec.toNat_ofNat]; omega
    · intro i hi; rw [g12] at hi; simp only [w, BitVec.toNat_ofNat] at hi; rw [g11, add_w_add]
      exact slice_some hG' (by simp only [cfgE]; omega)
    · have := Nat.mul_le_mul_left 104 hE0
      rw [t0, g12]; simp only [cfgE] at hram; simp only [w, BitVec.toNat_ofNat]; omega
    · intro i hi; rw [g12] at hi; simp only [w, BitVec.toNat_ofNat] at hi; rw [g10, add_w_add]
      have := Nat.mul_le_mul_left 104 hE0
      exact slice_some hG' (by simp only [cfgE]; omega)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals have hk : ∀ r, m''.reg r = m'.reg r := memcpy_reg hpost
  · rw [memcpy_eq hpost]; dsimp only
    rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hS : SliceIs cfg.E (len m) (ptr m) m''
        (fun e o => if e = xla m x + x 10 + (x 11 + x 12) then G (xla m x + xll m x + (x 11 + x 12)) o
          else G e o) := by
      refine cpy_elem hpre hpost hG' hE0 g10 g12 hne (by rw [t1]; simp only [cfgE] at hfit; omega)
        fun o ho => ⟨?_, ?_⟩
      · rw [g11, add_w_add]
        exact items_not_scratch hpre (in_items hpre hE1 (by rw [cfgE]; exact ho))
      · rw [g11, add_w_add]; exact hG' _ hE1 o (by rw [cfgE]; exact ho)
    have hkC2 : ∀ e < 512, ∀ o < cfg.E,
        m''.mem (cbase m + w (cfg.E * e + o)) = m'.mem (cbase m + w (cfg.E * e + o)) := fun e he o ho => by
      rw [cbase_add]
      have hst' := frame_in_stack hpre (show 424 + (cfg.E * e + o) < cfg.fs by simp only [cfg_fs, cfgE] at *; omega)
      exact cpy_keep hpre hpost (.inr hst') fun hx => items_not_stack hpre (hdI _ hx) hst'
    have hlt' : ltBy cfg.key (row cfg.E G (xla m x + xll m x + (x 11 + x 12))) (row cfg.E Ch (x 10)) = true := by
      rw [← Nat.add_assoc]; exact hlt
    have hstep := mergeAtX_takeY (Gm' := fun e o => if e = xla m x + x 10 + (x 11 + x 12) then
        G (xla m x + xll m x + (x 11 + x 12)) o else G e o) hM hX h10 h11 (by omega) hlt' (fun z => by
      by_cases hz : z = xla m x + x 10 + (x 11 + x 12) <;> simp [row, hz])
    have hR'' : RegsAre m'' (I3.regs m x .c180) := by
      simp only [I3.regs, RegsAre]
      exact ⟨(hk _).trans ((hkr 9 (by simp)).trans r9), (hk _).trans ((hkr 18 (by simp)).trans r18),
        (hk _).trans ((hkr 19 (by simp)).trans r19), (hk _).trans ((hkr 20 (by simp)).trans r20),
        (hk _).trans ((hkr 21 (by simp)).trans r21), (hk _).trans ((hkr 22 (by simp)).trans r22),
        (hk _).trans ((hkr 23 (by simp)).trans r23), (hk _).trans ((hkr 24 (by simp)).trans r24),
        (hk _).trans ((hkr 25 (by simp)).trans r25), (hk _).trans ((hkr 26 (by simp)).trans r26),
        (hk _).trans ((hkr 27 (by simp)).trans r27), trivial⟩
    refine i3F_of (vars16 x) (vars16_tail _) hpre ?_ ?_ hlv hip
      (slots_cpy (lo := cfg.fs) hpre hpost (fun x hx => .inl (hdI x hx)) hsl' rfl (Nat.le_refl _))
      ⟨G1, Gp, Chr, Gr, Ch, _, hcx, hS, hC'.keep hkC2, hI, hn, h5, hstep.1, hstep.2, h10⟩ hR''
    · rw [memcpy_eq hpost]; dsimp only
      rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
    · exact common_cpy hpre hst.1 hpost fun x hx => .inl (hdI x hx)
  · have hS'' := slots_cpy (lo := cfg.fs) hpre hpost (fun x hx => .inl (hdI x hx)) hsl' rfl (Nat.le_refl _)
    have p19 : m''.reg (Fin.ofNat 32 19) = w (xla m x + x 10 + x 11) :=
      (hk _).trans ((hkr 19 (by simp)).trans r19)
    have p26 : m''.reg (Fin.ofNat 32 26) = neg (x 12) := (hk _).trans ((hkr 26 (by simp)).trans r26)
    have hB' := bF_of hS'' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
    rw [hb0]
    simp only [I3.bud, memmoveC, Memmove.bound, tN]
    rw [hB', sN_of hS'' (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      rN_of p19 (by omega), p26, neg_toNat (by omega)]
    omega

/-! ## `B10553+0x52b0` (after a `B` element): the next comparison or the merge's end -/

theorem B10553.leaf_52b0_0 : LeafGoal B10553.plan B10553.plan.cuts[460]! (B10553.plan.leaves addr% B10553 + 0x52b0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, hM, hX, h10⟩ := hP
  have hYl : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  have hbi := hM.2.2.1
  have hc0 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_var, Sym.eval_bin, Sym.eval_lit, BinOp.eval,
    envF_vars cfg m mh 25 (by decide), envF_vars cfg m mh 26 (by decide), r25, r26, bne_iff_ne, ne_eq] at hc0
  rw [end_iff (by omega) (by omega) (by omega)] at hc0
  have hlt : x 11 + (x 12 + 1) < (xYf m x Gr).length := by omega
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  have hs192 := sN_of hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
  have ht26 : tN 26 mh = x 12 := by unfold tN; rw [r26, neg_toNat (by omega)]
  have hb0 : I3.bud m mh .c180 = 2 ^ 56 * (31 - Nat.log2 (lS m (x 1) (x 0))) + 2 ^ 20 + 2 ^ 53 +
      2 ^ 29 * (len m - pe m (x 1) (x 0) (x 2)) + 2 ^ 20 + 64 +
      2 ^ 11 * (pe m (x 1) (x 0) (x 2) - (xla m x + x 10 + x 11 + x 12 + 1)) + 1500 := by
    simp only [I3.bud]; rw [hB, hs192, rN_of r19 (by omega), ht26]
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hkr : ∀ r ∈ [9, 18, 19, 20, 23, 24, 25, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have g10 : m'.reg (Fin.ofNat 32 10) = neg (x 12 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .add (.var 26) (.lit 18446744073709551615)).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 26 (by decide), r26]
    exact neg_succ (by omega)
  have g21 : m'.reg (Fin.ofNat 32 21) = ip m (xla m x + x 10 + x 11 + (x 12 + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 21]
    show (Sym.bin .add (.var 21) (.lit 104)).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 21 (by decide), r21]
    exact ip_succ _ _
  have g22 : m'.reg (Fin.ofNat 32 22) = ip m (xla m x + xll m x + x 11 + (x 12 + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 22]
    show (Sym.bin .add (.var 22) (.lit 104)).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 22 (by decide), r22]
    exact ip_succ _ _
  have hB' := bF_of hsl' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 12 then x 12 + 1 else x j)) (vars16_tail _)
      hpre he hst.1 hlv hip hsl' ?_ ?_
    · rw [show x 11 + x 12 + 1 = x 11 + (x 12 + 1) by omega] at hM
      exact xfin_keep (x := x) (F := fun Gp Chr Gr Ch G => (xll m x) ≤ 512 ∧
          MergeAt cfg.E cfg.key (xP m x) Gr G (xla m x) (xll m x) (xL m x Gp) (xYf m x Gr) (x 10)
            (x 11 + (x 12 + 1)) ∧
          MergeX cfg.E (xP m x) Gr G Ch (xll m x) (xL m x Gp) ∧ x 10 < (xll m x) ∧
          x 11 + (x 12 + 1) < (xYf m x Gr).length)
        ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, hM, hX, h10, hlt⟩ hst.2
        (cache_keep hm' (by decide) (by rfl) hcom hpre (Nat.le_refl _))
    · simp only [I3.regs, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, g10, (hkr 18 (by simp)).trans r18, (hkr 19 (by simp)).trans r19,
        (hkr 20 (by simp)).trans r20, g21, g22, (hkr 23 (by simp)).trans r23, (hkr 24 (by simp)).trans r24,
        (hkr 25 (by simp)).trans r25, (hkr 27 (by simp)).trans r27, trivial⟩
  · rw [hb0]
    simp only [I3.bud, tN]
    rw [hB', sN_of hsl' (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      rN_of ((hkr 19 (by simp)).trans r19) (by omega), g10, neg_toNat (by omega)]
    omega

theorem B10553.leaf_52b0_1 : LeafGoal B10553.plan B10553.plan.cuts[460]! (B10553.plan.leaves addr% B10553 + 0x52b0)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, hM, hX, h10⟩ := hP
  have hYl : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  have hbi := hM.2.2.1
  have hc0 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_var, Sym.eval_bin, Sym.eval_lit, BinOp.eval,
    envF_vars cfg m mh 25 (by decide), envF_vars cfg m mh 26 (by decide), r25, r26, beq_iff_eq] at hc0
  rw [end_iff (by omega) (by omega) (by omega)] at hc0
  have hYe : x 11 + x 12 + 1 = (xYf m x Gr).length := by omega
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hkr : ∀ r ∈ [9, 18, 24, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl <;> rfl
  have g19 : m'.reg (Fin.ofNat 32 19) = w (xla m x + x 10 + (x 11 + x 12 + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 19]
    show (Sym.bin .add (.bin .sub (.var 19) (.var 26)) (.lit 1)).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 19 (by decide), v 26 (by decide),
      r19, r26]
    rw [w_sub_neg (by omega), w_add_one]; congr 1; omega
  have g23 : m'.reg (Fin.ofNat 32 23) = w (xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 23]; exact slot_init hsl (by simp [ipSlots, lvSlots])
  have g25 : m'.reg (Fin.ofNat 32 25) = pm m := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 25]; exact slot_init hsl (by simp [ipSlots, lvSlots])
  have g26 : m'.reg (Fin.ofNat 32 26) = w (xll m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 26]; exact slot_init hsl (by simp [I3.slots])
  have hB' := bF_of hsl' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 11 then x 11 + x 12 + 1 else x j)) (vars16_tail _)
      hpre he hst.1 hlv hip ?_ ?_ ?_
    · have hs2 : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++
          I3.slots m x .c254) :=
        SlotsAre.append (SlotsAre.left hsl') ⟨SlotsAre.get hsl' (by simp [I3.slots]),
          SlotsAre.get hsl' (by simp [I3.slots]), SlotsAre.get hsl' (by simp [I3.slots]), trivial⟩
      exact hs2
    · exact xfin_keep (x := x) (F := fun Gp Chr Gr Ch G => (xll m x) ≤ 512 ∧
          MergeAt cfg.E cfg.key (xP m x) Gr G (xla m x) (xll m x) (xL m x Gp) (xYf m x Gr) (x 10)
            (x 11 + x 12 + 1) ∧
          MergeX cfg.E (xP m x) Gr G Ch (xll m x) (xL m x Gp) ∧
          (x 10 = xll m x ∨ x 11 + x 12 + 1 = (xYf m x Gr).length))
        ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, hM, hX, Or.inr hYe⟩ hst.2
        (cache_keep hm' (by decide) (by rfl) hcom hpre (Nat.le_refl _))
    · simp only [I3.regs, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, g19, g23,
        (hkr 24 (by simp)).trans r24, g25, g26, (hkr 27 (by simp)).trans r27, trivial⟩
  · simp only [I3.bud]; rw [hB']; omega

/-! ## `B10553+0x52d4` (after an `A` element): the next element or the merge's end -/

theorem B10553.leaf_52d4_0 : LeafGoal B10553.plan B10553.plan.cuts[461]! (B10553.plan.leaves addr% B10553 + 0x52d4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r23, r24, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, hM, hX, h11⟩ := hP
  have hYl : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  have hai := hM.2.1
  have s392 : (Sym.init 0 392 8).eval (envF cfg m mh) = w (xll m x) := slot_init hsl (by simp [I3.slots])
  have s408 : (Sym.init 0 408 8).eval (envF cfg m mh) = neg (xe m x) := slot_init hsl (by simp [I3.slots])
  have hc0 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_var, Sym.eval_bin, Sym.eval_lit, BinOp.eval,
    envF_vars cfg m mh 24 (by decide), r24, s392, bne_iff_ne, ne_eq, w_add_one] at hc0
  have hlt : x 10 + 1 < xll m x := by
    have : x 10 + 1 ≠ xll m x := fun h => hc0 (by rw [h])
    omega
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  have hs192 := sN_of hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
  have ht26 : tN 26 mh = x 12 := by unfold tN; rw [r26, neg_toNat (by omega)]
  have hb0 : I3.bud m mh .c1a4 = 2 ^ 56 * (31 - Nat.log2 (lS m (x 1) (x 0))) + 2 ^ 20 + 2 ^ 53 +
      2 ^ 29 * (len m - pe m (x 1) (x 0) (x 2)) + 2 ^ 20 + 64 +
      2 ^ 11 * (pe m (x 1) (x 0) (x 2) - (xla m x + x 10 + x 11 + x 12 + 1)) + 1500 := by
    simp only [I3.bud]; rw [hB, hs192, rN_of r19 (by omega), ht26]
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hkr : ∀ r ∈ [9, 18, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl <;> rfl
  have g11 : m'.reg (Fin.ofNat 32 11) = neg (xe m x) := by rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; exact s408
  have g19 : m'.reg (Fin.ofNat 32 19) = w (xla m x + (x 10 + 1) + (x 11 + x 12)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 19]
    show (Sym.bin .add (.bin .sub (.var 19) (.var 26)) (.lit 1)).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 19 (by decide), v 26 (by decide),
      r19, r26]
    rw [w_sub_neg (by omega), w_add_one]; congr 1; omega
  have g24 : m'.reg (Fin.ofNat 32 24) = w (x 10 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 24]
    show (Sym.bin .add (.var 24) (.lit 1)).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 24 (by decide), r24, w_add_one]
  have g30 : m'.reg (Fin.ofNat 32 30) = w (xla m x + xll m x + (x 11 + x 12)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 30]
    show (Sym.bin .sub (.var 23) (.var 26)).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 23 (by decide), v 26 (by decide), r23, r26]
    rw [w_sub_neg (by omega)]; congr 1; omega
  have hB' := bF_of hsl' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 10 then x 10 + 1 else if j = 11 then x 11 + x 12 else x j))
      (vars16_tail _) hpre he hst.1 hlv hip ?_ ?_ ?_
    · have hs2 : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++
          I3.slots m x .c120) := hsl'
      exact hs2
    · exact xfin_keep (x := x) (F := fun Gp Chr Gr Ch G => (xll m x) ≤ 512 ∧
          MergeAt cfg.E cfg.key (xP m x) Gr G (xla m x) (xll m x) (xL m x Gp) (xYf m x Gr) (x 10 + 1)
            (x 11 + x 12) ∧
          MergeX cfg.E (xP m x) Gr G Ch (xll m x) (xL m x Gp) ∧ x 10 + 1 < xll m x ∧
          x 11 + x 12 < (xYf m x Gr).length)
        ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, hM, hX, hlt, h11⟩ hst.2
        (cache_keep hm' (by decide) (by rfl) hcom hpre (Nat.le_refl _))
    · simp only [I3.regs, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, g11, (hkr 18 (by simp)).trans r18, g19, g24,
        (hkr 27 (by simp)).trans r27, g30, trivial⟩
  · rw [hb0]
    simp only [I3.bud]
    rw [hB', sN_of hsl' (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      rN_of g19 (by omega)]
    omega

theorem B10553.leaf_52d4_1 : LeafGoal B10553.plan B10553.plan.cuts[461]! (B10553.plan.leaves addr% B10553 + 0x52d4)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r23, r24, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, hM, hX, h11⟩ := hP
  have hYl : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  have hai := hM.2.1
  have s392 : (Sym.init 0 392 8).eval (envF cfg m mh) = w (xll m x) := slot_init hsl (by simp [I3.slots])
  have hc0 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_var, Sym.eval_bin, Sym.eval_lit, BinOp.eval,
    envF_vars cfg m mh 24 (by decide), r24, s392, beq_iff_eq, w_add_one] at hc0
  have heq : x 10 + 1 = xll m x := w_inj hc0 (by omega) (by omega)
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hkr : ∀ r ∈ [9, 18, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl <;> rfl
  have g19 : m'.reg (Fin.ofNat 32 19) = w (xla m x + (x 10 + 1) + (x 11 + x 12)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 19]
    show (Sym.bin .add (.bin .sub (.var 19) (.var 26)) (.lit 1)).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 19 (by decide), v 26 (by decide),
      r19, r26]
    rw [w_sub_neg (by omega), w_add_one]; congr 1; omega
  have g23 : m'.reg (Fin.ofNat 32 23) = w (xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 23]; exact slot_init hsl (by simp [ipSlots, lvSlots])
  have g24 : m'.reg (Fin.ofNat 32 24) = w (x 10 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 24, heq]; exact s392
  have g25 : m'.reg (Fin.ofNat 32 25) = pm m := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 25]; exact slot_init hsl (by simp [ipSlots, lvSlots])
  have g26 : m'.reg (Fin.ofNat 32 26) = w (xll m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 26]; exact s392
  have hB' := bF_of hsl' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 10 then x 10 + 1 else if j = 11 then x 11 + x 12 else x j))
      (vars16_tail _) hpre he hst.1 hlv hip ?_ ?_ ?_
    · have hs2 : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++
          I3.slots m x .c254) :=
        SlotsAre.append (SlotsAre.left hsl') ⟨SlotsAre.get hsl' (by simp [I3.slots]),
          SlotsAre.get hsl' (by simp [I3.slots]), SlotsAre.get hsl' (by simp [I3.slots]), trivial⟩
      exact hs2
    · exact xfin_keep (x := x) (F := fun Gp Chr Gr Ch G => (xll m x) ≤ 512 ∧
          MergeAt cfg.E cfg.key (xP m x) Gr G (xla m x) (xll m x) (xL m x Gp) (xYf m x Gr) (x 10 + 1)
            (x 11 + x 12) ∧
          MergeX cfg.E (xP m x) Gr G Ch (xll m x) (xL m x Gp) ∧
          (x 10 + 1 = xll m x ∨ x 11 + x 12 = (xYf m x Gr).length))
        ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, hM, hX, Or.inl heq⟩ hst.2
        (cache_keep hm' (by decide) (by rfl) hcom hpre (Nat.le_refl _))
    · simp only [I3.regs, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, g19, g23, g24, g25, g26,
        (hkr 27 (by simp)).trans r27, trivial⟩
  · simp only [I3.bud]; rw [hB']; omega

/-! ## `B10553+0x5384`: the cache's rest copied back, the pair done (→ `B10553+0x53b0`) -/

theorem B10553.leaf_5384_0 : LeafGoal B10553.plan B10553.plan.cuts[462]! (B10553.plan.leaves addr% B10553 + 0x5384)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r23, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, hM, hX, hend⟩ := hP
  have hYl : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  have hai := hM.2.1
  have hbi := hM.2.2.1
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hG' := hG.keep hst.2
  have hC' := hC.keep (cache_keep hm' (by decide) (by rfl) hcom hpre (Nat.le_refl 512))
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hkr : ∀ r ∈ [9, 18, 23, 25, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl <;> rfl
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x53b0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (xla m x + x 10 + x 11)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .add (.var 9) (.bin .mul (.var 19) (.var 27))).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 19 (by decide), v 27 (by decide),
      r9, r19, r27, ptr_mul, BitVec.add_assoc, w_add, Nat.zero_add, cfgE]
  have g11 : m'.reg 11 = frame cfg m + w (424 + cfg.E * x 10) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.bin .add (.ptr 0 424) (.bin .mul (.var 24) (.var 27))).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 24 (by decide), v 27 (by decide), r24, r27,
      cbase_eq, ptr_mul, cbase_add, cfgE]
  have g12 : m'.reg 12 = w (104 * (xll m x - x 10)) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .mul (.bin .sub (.var 26) (.var 24)) (.var 27)).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 26 (by decide), v 24 (by decide), v 27 (by decide),
      r26, r24, r27]
    rw [w_sub (by omega) (by omega), w_mul, Nat.mul_comm]
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack hpre
  have hfit := pre_hfit hpre
  have hram := pre_ram hpre
  have hdj := hpre.2.2.2.2.2.2.1
  unfold Disjoint at hdj; simp only at hdj
  have hnL : xla m x + x 10 + x 11 + (xll m x - x 10) ≤ len m := by omega
  have t1 : (m'.reg 11).toNat = (frame cfg m).toNat + 424 + 104 * x 10 := by
    rw [g11, frame_addr hpre (by simp only [cfgE, cfg_fs]; omega), cfgE]; omega
  have t0 : (m'.reg 10).toNat = (ptr m).toNat + 104 * (xla m x + x 10 + x 11) := by
    rw [g10, cfgE]; exact toNat_add_ofNat (by simp only [cfgE] at hfit; omega)
  have h12' : (m'.reg 12).toNat = 104 * (xll m x - x 10) := by
    rw [g12]; simp only [w, BitVec.toNat_ofNat]; omega
  have hne : m'.reg 10 ≠ m'.reg 11 := fun heq => by
    have := congrArg BitVec.toNat heq; rw [t0, t1] at this
    simp only [cfg_fs, cfg_stack, cfgE] at *; omega
  have hdI := dst_range hpre hnL g10 g12
  exit_intro
  all_goals dsimp only
  · exact he
  · refine cpy_pre (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
      hst.1.2.2.2.2.2.2 fun _ => ⟨?_, ?_, ?_, ?_⟩
    · rw [t1, h12']
      simp only [cfg_fs, cfg_stack, cfgE] at *; unfold Layout.ramLo Layout.ramHi at *; omega
    · intro i hi; rw [h12'] at hi; rw [g11, add_w_add, frame_eq_low hpre (by simp only [cfgE, cfg_fs] at *; omega)]
      exact hst.1.2.2.2.2.1 _ (by simp only [cfg_fs, cfg_stack, cfgE] at *; omega)
    · have := Nat.mul_le_mul_left 104 hnL
      rw [t0, h12']; simp only [cfgE] at hram; omega
    · intro i hi; rw [h12'] at hi; rw [g10, add_w_add]
      have := Nat.mul_le_mul_left 104 hnL
      exact slice_some hG' (by simp only [cfgE]; omega)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals have hk : ∀ r, m''.reg r = m'.reg r := memcpy_reg hpost
  all_goals have hsl'' := slots_cpy (lo := cfg.fs) hpre hpost (fun x hx => .inl (hdI x hx)) hsl' rfl (Nat.le_refl _)
  · rw [memcpy_eq hpost]; dsimp only
    rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hS := cpy_range (S := fun e o => Ch (x 10 + e) o) hpre hpost hG' hnL g10 g12 hne
      (by rw [t1]; simp only [cfg_fs] at *; unfold Layout.ramHi at hhi; omega) fun e he o ho => ⟨?_, ?_⟩
    rotate_left
    · rw [g11, add_w_add]
      exact stack_not_scratch hpre (frame_in_stack hpre (by
        have : 104 * (e + 1) ≤ 104 * (xll m x - x 10) := Nat.mul_le_mul_left _ he
        simp only [cfgE, cfg_fs] at *; omega))
    · rw [g11, add_w_add, show 424 + cfg.E * x 10 + (104 * e + o) = 424 + (cfg.E * (x 10 + e) + o) by
        rw [cfgE, Nat.mul_add]; omega, ← cbase_add, hC' (x 10 + e) (by omega) o (by rw [cfgE]; exact ho)]
    have q1 : xla m x = (rp m (x 1) (x 0) (x 3) (x 2)).la (x 4) (x 6) (x 9) := rfl
    have q2 : xll m x = (rp m (x 1) (x 0) (x 3) (x 2)).ll (x 9) := rfl
    have q4 : (xP m x).b2e = (rp m (x 1) (x 0) (x 3) (x 2)).b2e := rfl
    have q5 : (xP m x).b2s = (rp m (x 1) (x 0) (x 3) (x 2)).b2s := rfl
    have q6 : xa m x = (rp m (x 1) (x 0) (x 3) (x 2)).a := rfl
    have q7 : xe m x = (rp m (x 1) (x 0) (x 3) (x 2)).e := rfl
    obtain ⟨d, hd⟩ : ∃ d, xla m x + x 10 + x 11 = d := ⟨_, rfl⟩
    obtain ⟨n, hnn⟩ : ∃ n, xll m x - x 10 = n := ⟨_, rfl⟩
    rw [hd, hnn] at hS
    have hout : ∀ z, ¬(d ≤ z ∧ z < d + n) →
        row cfg.E (fun e o => if d ≤ e ∧ e < d + n then Ch (x 10 + (e - d)) o else G e o) z = row cfg.E G z :=
      fun z hz => by unfold row; exact List.map_congr_left fun o _ => by simp only [hz, if_false]
    have hMO : MergeOf cfg.key (xL m x Gp) (xYf m x Gr)
        (rowsAt cfg.E (fun e o => if d ≤ e ∧ e < d + n then Ch (x 10 + (e - d)) o else G e o)
          (xla m x) (xll m x + (xYf m x Gr).length)) := by
      rcases hend with h | h
      · have hM' := hM
        rw [h] at hM'
        rw [rowsAt_of_row (G' := G) fun z _ _ => hout z (by omega)]
        exact mergeAt_doneX hM'
      · have hM' := hM
        rw [h] at hM'
        refine mergeAt_doneY hM' (fun z h1 h2 => hout z (by omega)) ?_
        rw [← hX.1, rowsAt_drop, Nat.zero_add, ← h, hd]
        simp only [rowsAt]
        refine List.map_congr_left fun t ht => ?_
        simp only [List.mem_range] at ht
        unfold row
        refine List.map_congr_left fun o _ => ?_
        simp only [show d ≤ d + t ∧ d + t < d + n by omega, and_self, if_true]
        congr 1; omega
    have hP' := fin_pair hpre hlv hip hcx hI hn (G := fun e o => if d ≤ e ∧ e < d + n then Ch (x 10 + (e - d)) o else G e o)
      (by rw [show xe m x - xla m x = xll m x + (xYf m x Gr).length by omega]; exact hMO)
      (fun z hz => by
        rw [hout z (by omega)]
        exact hM.2.2.2.2.2 z ⟨by omega, hz.2⟩)
      (by
        rw [rowsAt_of_row (G' := G) fun z h1 h2 => hout z (by omega),
          rowsAt_of_row (G' := Gr) fun z h1 h2 => hX.2 z h1 (by omega)]
        exact ((hI.2.2.1.1 h5).2.2)) hS
    refine i3F_of (vars16 x) (vars16_tail _) hpre ?_ ?_ hlv hip hsl'' hP' ?_
    · rw [memcpy_eq hpost]; dsimp only
      rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
    · exact common_cpy hpre hst.1 hpost fun x hx => .inl (hdI x hx)
    · simp only [I3.regs, RegsAre]
      exact ⟨(hk _).trans ((hkr 9 (by simp)).trans r9), (hk _).trans ((hkr 18 (by simp)).trans r18),
        (hk _).trans ((hkr 23 (by simp)).trans r23), (hk _).trans ((hkr 25 (by simp)).trans r25),
        (hk _).trans ((hkr 27 (by simp)).trans r27), trivial⟩
  · have hB' := bF_of hsl'' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
    simp only [I3.bud, Callee.memcpy]; rw [hB', hB]; omega

/-! ## `B10553+0x5420` → `B10553+0x5490` (`mergeInternal`: the next element's addresses) -/

theorem B10553.leaf_5420_0 : LeafGoal B10553.plan B10553.plan.cuts[464]! (B10553.plan.leaves addr% B10553 + 0x5420)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r12, r13, r14, r15, r16, r18, r19, r22, r24, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, hM, hMI, h10, h11⟩ := hP
  have hYl : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  have hs192 := sN_of hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
  have hb0 : I3.bud m mh .c2f0 = 2 ^ 56 * (31 - Nat.log2 (lS m (x 1) (x 0))) + 2 ^ 20 + 2 ^ 53 +
      2 ^ 29 * (len m - pe m (x 1) (x 0) (x 2)) + 2 ^ 20 + 64 +
      2 ^ 11 * (pe m (x 1) (x 0) (x 2) - (xla m x + (x 10 + x 11))) + 2000 := by
    simp only [I3.bud]; rw [hB, hs192, rN_of r19 (by omega), rN_of r22 (by omega)]
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hslk := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hkr : ∀ r ∈ [9, 12, 18, 19, 22, 24, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have s224 : (Sym.init 0 224 8).eval (envF cfg m mh) = w (104 * (xb2s m x + 1)) :=
    slot_init hsl (by simp [ipSlots])
  have s368 : (Sym.init 0 368 8).eval (envF cfg m mh) = ip m (xb2s m x) :=
    slot_init hsl (by simp [ipSlots])
  have g21 : m'.reg (Fin.ofNat 32 21) = w 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 21]; rfl
  have g23 : m'.reg (Fin.ofNat 32 23) = w (104 * (xla m x + xll m x + x 11) + 104) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 23]
    show (Sym.bin .add (.var 14) (.bin .mul (.var 24) (.var 27))).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 14 (by decide), v 24 (by decide), v 27 (by decide),
      r14, r24, r27, w104_add]
  have g25 : m'.reg (Fin.ofNat 32 25) = ip m (xla m x + x 10 + x 11 + 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 25]
    show (Sym.bin .add (.var 13) (.bin .mul (.var 22) (.var 27))).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 13 (by decide), v 22 (by decide), v 27 (by decide),
      r13, r22, r27, ip_add, Nat.add_zero, Nat.add_assoc]
  have g26 : m'.reg (Fin.ofNat 32 26) = ip m (xla m x + xll m x + x 11 + 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 26]
    show (Sym.bin .add (.var 12) (.bin .mul (.var 24) (.var 27))).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 12 (by decide), v 24 (by decide), v 27 (by decide),
      r12, r24, r27, ip_add, Nat.add_zero]
  have f344 : FrameU64 m' (frame cfg m) 344 (ip m (xb2s m x + x 10 + 1)) :=
    frameU64_val hm' (by decide) (sv := .bin .add (.var 9) (.bin .add (.init 0 224 8) (.bin .mul (.var 16) (.var 27))))
      rfl (by decide) (by
        simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 16 (by decide),
          v 27 (by decide), r9, r16, r27, s224, ptr_add2])
  have f352 : FrameU64 m' (frame cfg m) 352 (ip m (xb2s m x + x 10)) :=
    frameU64_val hm' (by decide) (sv := .var 15) rfl (by decide) (by rw [Sym.eval_var, v 15 (by decide), r15])
  have f376 : FrameU64 m' (frame cfg m) 376 (w (x 10)) :=
    frameU64_val hm' (by decide) (sv := .var 16) rfl (by decide) (by rw [Sym.eval_var, v 16 (by decide), r16])
  have f408 : FrameU64 m' (frame cfg m) 408 (ip m (xb2s m x + x 10)) :=
    frameU64_val hm' (by decide) (sv := .bin .add (.init 0 368 8) (.bin .mul (.var 16) (.var 27))) rfl (by decide)
      (by simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 16 (by decide), v 27 (by decide), r16, r27, s368,
        ip_add])
  have hB' := bF_of hslk (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 12 then 0 else x j)) (vars16_tail _)
      hpre he hst.1 hlv hip ?_ ?_ ?_
    · have hs2 : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++
          I3.slots m x .c360) :=
        SlotsAre.append (SlotsAre.left hslk) ⟨SlotsAre.get hslk (by simp [I3.slots]),
          SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]),
          SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]),
          SlotsAre.get hslk (by simp [I3.slots]), f344, f352, f376, SlotsAre.get hslk (by simp [I3.slots]),
          SlotsAre.get hslk (by simp [I3.slots]), f408, trivial⟩
      exact hs2
    · exact xfin_keep (x := x) (F := fun Gp Chr Gr Ch G => 512 < xll m x ∧
          MergeAt cfg.E cfg.key (xP m x) Gr G (xla m x) (xll m x) (xL m x Gp) (xYf m x Gr) (x 10) (x 11 + 0) ∧
          MergeI cfg.E (xP m x) Gr G (xla m x) (xll m x) (xL m x Gp) (x 10) (x 11 + 0) ∧ x 10 < xll m x ∧
          x 11 + 0 < (xYf m x Gr).length)
        ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, hM, hMI, h10, h11⟩ hst.2
        (cache_keep hm' (by decide) (by rfl) hcom hpre (Nat.le_refl _))
    · simp only [I3.regs, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 12 (by simp)).trans r12, (hkr 18 (by simp)).trans r18,
        (hkr 19 (by simp)).trans r19, g21, (hkr 22 (by simp)).trans r22, g23, (hkr 24 (by simp)).trans r24, g25, g26,
        (hkr 27 (by simp)).trans r27, trivial⟩
  · rw [hb0]
    simp only [I3.bud]
    rw [hB', sN_of hslk (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      rN_of ((hkr 19 (by simp)).trans r19) (by omega), rN_of ((hkr 22 (by simp)).trans r22) (by omega)]
    omega

/-! ## `B10553+0x5490` → the comparator → `B10553+0x54b0` -/

theorem B10553.leaf_5490_0 : LeafGoal B10553.plan B10553.plan.cuts[465]! (B10553.plan.leaves addr% B10553 + 0x5490)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r12, r18, r19, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, hM, hMI, h10, h11⟩ := hP
  have hYl : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  have hbb := hfb.2.2.2.2 h5
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  have hs192 := sN_of hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
  have hb0 : I3.bud m mh .c360 = 2 ^ 56 * (31 - Nat.log2 (lS m (x 1) (x 0))) + 2 ^ 20 + 2 ^ 53 +
      2 ^ 29 * (len m - pe m (x 1) (x 0) (x 2)) + 2 ^ 20 + 64 +
      2 ^ 11 * (pe m (x 1) (x 0) (x 2) - (xla m x + (x 10 + x 11 + x 12))) + 1900 := by
    simp only [I3.bud]; rw [hB, hs192, rN_of r19 (by omega), rN_of r22 (by omega)]
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hkr : ∀ r ∈ [9, 12, 18, 19, 21, 22, 23, 24, 25, 26, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hkC := cache_keep hm' (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hG' := hG.keep hst.2
  have hC' := hC.keep hkC
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x54b0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have hE1 : xla m x + xll m x + x 11 + x 12 < len m := by omega
  have hE0 : xb2s m x + x 10 < len m := by omega
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (xla m x + xll m x + x 11 + x 12)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .add (.var 12) (.bin .mul (.var 24) (.var 27))).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 12 (by decide), v 24 (by decide), v 27 (by decide),
      r12, r24, r27, ip_add, cfgE]
    simp only [ip, Nat.add_assoc]
  have g11 : m'.reg 11 = ptr m + w (cfg.E * (xb2s m x + x 10)) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.init 0 408 8).eval (envF cfg m mh) = _
    rw [slot_init hsl (off := 408) (v := ip m (xb2s m x + x 10)) (by simp [I3.slots]), cfgE]
  have g20 : m'.reg (Fin.ofNat 32 20) = ip m (xla m x + xll m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 20]; show (Sym.var 12).eval (envF cfg m mh) = _
    rw [Sym.eval_var, v 12 (by decide), r12]
  have hR' : RegsAre m' (I3.regs m x .c380) := by
    simp only [I3.regs, RegsAre]
    exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 19 (by simp)).trans r19, g20,
      (hkr 21 (by simp)).trans r21, (hkr 22 (by simp)).trans r22, (hkr 23 (by simp)).trans r23,
      (hkr 24 (by simp)).trans r24, (hkr 25 (by simp)).trans r25, (hkr 26 (by simp)).trans r26,
      (hkr 27 (by simp)).trans r27, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hG' hE1 hE0 (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq := call_post hpre hst.1 hG' hE1 hE0 g10 g11 hpost
  · rw [hq.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hq' := call_post_gen hpre hst.1 hpost
    have hR'' := regsW_call hq.2.2.2.2 rfl hR'
    have hkC2 : ∀ e < 512, ∀ o < cfg.E,
        m''.mem (cbase m + w (cfg.E * e + o)) = m'.mem (cbase m + w (cfg.E * e + o)) := fun e he o ho => by
      rw [cbase_add]
      exact hq'.2.1 _ (frame_off_call hpre (by simp only [cfg_fs, cfgE] at *; omega))
    refine i3F_of (vars16 x) (vars16_tail _) hpre
      (by rw [hq.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
      hq.1 hlv hip (slotsW_call hpre hst.1 hpost hsl' rfl) ?_ hR''
    exact ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hq.2.1, hC'.keep hkC2, hI, hn, h5, hM, hMI, h10, h11, hq.2.2.1⟩
  · have hS'' := slotsW_call hpre hst.1 hpost hsl' rfl
    have hR'' := regsW_call hq.2.2.2.2 rfl hR'
    have p19 : m''.reg (Fin.ofNat 32 19) = w (xla m x) := regsAre_get hR'' (by simp [I3.regs])
    have p22 : m''.reg (Fin.ofNat 32 22) = w (x 10 + x 11 + x 12) := regsAre_get hR'' (by simp [I3.regs])
    have hB' := bF_of hS'' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
    rw [hb0]
    simp only [I3.bud, ltC, BaLessThan.bound]
    rw [hB', sN_of hS'' (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      rN_of p19 (by omega), rN_of p22 (by omega)]
    omega

/-! ## `B10553+0x53b0` → `B10553+0x3edc` -/

theorem B10553.leaf_53b0_0 : LeafGoal B10553.plan B10553.plan.cuts[463]! (B10553.plan.leaves addr% B10553 + 0x53b0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  refine ⟨by simp, by dsimp only; simp only [I3.bud, bF]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ihF_iff.mpr ⟨x 0, x 1, x 2, x 3, hpre, he, hst.1, hlv, hip, hsl', ?_, ?_, trivial⟩
    · obtain ⟨G1, Gc, h1, h2, h3⟩ := hP; exact ⟨G1, Gc, h1, h2, h3.keep hst.2⟩
    · have := regs_run_keep hm' (by rfl) hr
      simp only [I3.regs, RegsAre] at this
      obtain ⟨r9, r18, r23, r25, r27, -⟩ := this
      simp only [ipBase, pwBase, RegsAre, List.cons_append, List.nil_append]
      exact ⟨r9, r18, r27, r23, r25, trivial⟩
  · simp only [bIr, I3.bud, bF, bI0, sN]
    have hl26 := len_lt hpre
    have hpe := (pair_bounds hlv hip.2.2).2.2.1
    have e1 := slS_eq hsl (by simp [ipSlots, lvSlots]) hlv hl26
    have e2 := slS_eq hsl' (by simp [ipSlots, lvSlots]) hlv hl26
    rw [u64_of hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      u64_of hsl' (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      e1, e2]
    omega

/-! ## `B10553+0x54b0`: `mergeInternal`'s comparison outcomes -/

theorem B10553.leaf_54b0_0 : LeafGoal B10553.plan B10553.plan.cuts[466]! (B10553.plan.leaves addr% B10553 + 0x54b0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, hM, hMI, h10, h11, h10r⟩ := hP
  have hc0 := hc _ List.mem_cons_self
  have hlt := res_eq h10r (by simpa [I3.env, SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc0)
  have hYl : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  have hs192 := sN_of hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
  have hb0 : I3.bud m mh .c380 = 2 ^ 56 * (31 - Nat.log2 (lS m (x 1) (x 0))) + 2 ^ 20 + 2 ^ 53 +
      2 ^ 29 * (len m - pe m (x 1) (x 0) (x 2)) + 2 ^ 20 + 64 +
      2 ^ 11 * (pe m (x 1) (x 0) (x 2) - (xla m x + (x 10 + x 11 + x 12))) + 1400 := by
    simp only [I3.bud]; rw [hB, hs192, rN_of r19 (by omega), rN_of r22 (by omega)]
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkr : ∀ r ∈ [9, 18, 19, 20, 22, 24, 25, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have g7 : m'.reg (Fin.ofNat 32 7) = w (pe m (x 1) (x 0) (x 2)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 7]; exact slot_init hsl (by simp [I3.slots])
  have g15 : m'.reg (Fin.ofNat 32 15) = ip m (xb2s m x + x 10) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 15]; exact slot_init hsl (by simp [I3.slots])
  have g10 : m'.reg (Fin.ofNat 32 10) = ip m (xb2s m x + x 10) + w 0 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 10]; show (Sym.init 0 352 8).eval (envF cfg m mh) = _
    rw [slot_init hsl (off := 352) (v := ip m (xb2s m x + x 10)) (by simp [I3.slots])]
    exact (BitVec.add_zero _).symm
  have g22 : m'.reg (Fin.ofNat 32 22) = w (x 10 + (x 11 + x 12)) := by
    rw [hkr 22 (by simp), r22, Nat.add_assoc]
  have g25 : m'.reg (Fin.ofNat 32 25) = ip m (xla m x + x 10 + (x 11 + x 12)) + w 0 := by
    rw [hkr 25 (by simp), r25, Nat.add_assoc (xla m x + x 10) (x 11) (x 12)]
    exact (BitVec.add_zero _).symm
  have g13 : m'.reg (Fin.ofNat 32 13) = ip m (xb2s m x + x 10 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 13]; exact slot_init hsl (by simp [I3.slots])
  have g28 : m'.reg (Fin.ofNat 32 28) = w (pnn m (x 1) (x 0) (x 2)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 28]; exact slot_init hsl (by simp [I3.slots])
  have g29 : m'.reg (Fin.ofNat 32 29) = pfl m (x 1) (x 0) (x 2) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 29]; exact slot_init hsl (by simp [I3.slots])
  have g30 : m'.reg (Fin.ofNat 32 30) = w (xla m x + xll m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 30]; exact slot_init hsl (by simp [I3.slots])
  have hB' := bF_of hsl' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 11 then x 11 + x 12 else if j = 13 then 0 else x j))
      (vars16_tail _) hpre he hst.1 hlv hip ?_ ?_ ?_
    · have hs2 : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++
          I3.slots m x .c430) :=
        SlotsAre.append (SlotsAre.left hsl') ⟨SlotsAre.get hsl' (by simp [I3.slots]),
          SlotsAre.get hsl' (by simp [I3.slots]), SlotsAre.get hsl' (by simp [I3.slots]),
          SlotsAre.get hsl' (by simp [I3.slots]), SlotsAre.get hsl' (by simp [I3.slots]),
          SlotsAre.get hsl' (by simp [I3.slots]), SlotsAre.get hsl' (by simp [I3.slots]),
          SlotsAre.get hsl' (by simp [I3.slots]), SlotsAre.get hsl' (by simp [I3.slots]), trivial⟩
      exact hs2
    · refine xfin_keep ?_ hst.2 (cache_keep hm' (by decide) (by rfl) hcom hpre (Nat.le_refl _))
      have hlt' : lt3 G (xla m x + xll m x + (x 11 + x 12)) (xb2s m x + x 10) = false := by
        rw [← Nat.add_assoc]; exact hlt
      exact ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, G, hM, hMI, h10, h11, hlt',
        (xchB_zero _ _ _).symm, show 0 < 104 by decide⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨g7, (hkr 9 (by simp)).trans r9, g10, g13, g15, (hkr 18 (by simp)).trans r18,
        (hkr 19 (by simp)).trans r19, (hkr 20 (by simp)).trans r20, g22,
        (hkr 24 (by simp)).trans r24, g25,
        (hkr 27 (by simp)).trans r27, g28, g29, g30, trivial⟩
  · rw [hb0]; simp only [I3.bud]
    rw [hB', sN_of hsl' (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      rN_of ((hkr 19 (by simp)).trans r19) (by omega), rN_of ((hkr 22 (by simp)).trans r22) (by omega),
      wdE g10 g15 (by omega)]
    omega

theorem B10553.leaf_54b0_1 : LeafGoal B10553.plan B10553.plan.cuts[466]! (B10553.plan.leaves addr% B10553 + 0x54b0)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, hM, hMI, h10, h11, h10r⟩ := hP
  have hc0 := hc _ List.mem_cons_self
  have hlt := res_ne h10r (by simpa [I3.env, SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc0)
  have hYl : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  have hs192 := sN_of hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega)
  have hb0 : I3.bud m mh .c380 = 2 ^ 56 * (31 - Nat.log2 (lS m (x 1) (x 0))) + 2 ^ 20 + 2 ^ 53 +
      2 ^ 29 * (len m - pe m (x 1) (x 0) (x 2)) + 2 ^ 20 + 64 +
      2 ^ 11 * (pe m (x 1) (x 0) (x 2) - (xla m x + (x 10 + x 11 + x 12))) + 1400 := by
    simp only [I3.bud]; rw [hB, hs192, rN_of r19 (by omega), rN_of r22 (by omega)]
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hkr : ∀ r ∈ [9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have g10 : m'.reg (Fin.ofNat 32 10) = ip m (xla m x + xll m x + x 11 + x 12 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .add (.var 9) (.bin .add (.var 23) (.bin .mul (.var 21) (.var 27)))).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 23 (by decide), v 21 (by decide),
      v 27 (by decide), r9, r23, r21, r27]
    exact ptr_add4 _ _ _
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (xla m x + x 10 + x 11 + x 12) + w 0 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; show mh.reg (Fin.ofNat 32 25) = _
    rw [r25]; exact (BitVec.add_zero _).symm
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (xla m x + xll m x + x 11 + x 12) + w 0 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 12]; show mh.reg (Fin.ofNat 32 26) = _
    rw [r26]; exact (BitVec.add_zero _).symm
  have hB' := bF_of hsl' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 13 then 0 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · refine xfin_keep ?_ hst.2 (cache_keep hm' (by decide) (by rfl) hcom hpre (Nat.le_refl _))
      exact ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, G, hM, hMI, h10, h11, hlt,
        (xchB_zero _ _ _).symm, show 0 < 104 by decide⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, g10, g11, g12, (hkr 18 (by simp)).trans r18,
        (hkr 19 (by simp)).trans r19, (hkr 20 (by simp)).trans r20, (hkr 21 (by simp)).trans r21,
        (hkr 22 (by simp)).trans r22, (hkr 23 (by simp)).trans r23, (hkr 24 (by simp)).trans r24,
        (hkr 25 (by simp)).trans r25, (hkr 26 (by simp)).trans r26, (hkr 27 (by simp)).trans r27, trivial⟩
  · rw [hb0]; simp only [I3.bud]
    rw [hB', sN_of hsl' (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      rN_of ((hkr 19 (by simp)).trans r19) (by omega), rN_of ((hkr 22 (by simp)).trans r22) (by omega),
      wdE g12 ((hkr 26 (by simp)).trans r26) (by omega)]
    omega

/-! ## `B10553+0x54cc`: `mergeInternal` takes `B`'s element (byte loop) -/

theorem B10553.leaf_54cc_0 : LeafGoal B10553.plan B10553.plan.cuts[467]! (B10553.plan.leaves addr% B10553 + 0x54cc)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, Gm, hMA, hMI, h10, hYl, hlt, rfl, h13⟩ := hP
  have hYl' : x 11 + x 12 < xe m x - (xla m x + xll m x) := by
    have := hYl; rw [length_rowsAt] at this; exact this
  have c1 : mh.reg (Fin.ofNat 32 12) + 1 ≠ mh.reg (Fin.ofNat 32 10) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv, Env.base, bkAddr] using this
  have h13' : x 13 < 104 := h13
  have hx13 : x 13 + 1 ≠ 104 := fun h => c1 (by
    rw [r12, r10, show (1 : Word) = w 1 from rfl, BitVec.add_assoc, w_add, h, ip, ip, add_w_add]
    congr 2)
  have w12 : wd 12 26 mh = x 13 := wdE r12 r26 (by omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud]
    rw [w12]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 12 none 11 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hab : xla m x + xll m x + x 11 + x 12 ≠ xla m x + x 10 + x 11 + x 12 := by omega
  rw [xchB_commE _ _ (Ne.symm hab)] at hG
  have hst := stepBK (a := xla m x + xll m x + x 11 + x 12) (b := xla m x + x 10 + x 11 + x 12) hpre hcom
    (by omega) (by omega) hab h13 hG (by simp only [bkAddr]; rw [r12, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r11, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have kk : ∀ r ∈ [9, 10, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have k11 : m'.reg (Fin.ofNat 32 11) = mh.reg (Fin.ofNat 32 11) + 1 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 11]
    show (Sym.ptr 1 1).eval (envBK cfg 12 none 11 none m mh) = _
    rfl
  have k12 : m'.reg (Fin.ofNat 32 12) = mh.reg (Fin.ofNat 32 12) + 1 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 12]
    show (Sym.ptr 0 1).eval (envBK cfg 12 none 11 none m mh) = _
    rfl
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (xla m x + xll m x + x 11 + x 12) + w (x 13 + 1) := by
    rw [k12, r12, show (1 : Word) = w 1 from rfl, BitVec.add_assoc, w_add]
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (xla m x + x 10 + x 11 + x 12) + w (x 13 + 1) := by
    rw [k11, r11, show (1 : Word) = w 1 from rfl, BitVec.add_assoc, w_add]
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  have hB' := bF_of hsl' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 13 then x 13 + 1 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hcx, xchB_commE (x 13 + 1) _ hab ▸ hst.2.1, cache_frE hk hC, hI, hn,
        h5, Gm, hMA, hMI, h10, hYl, hlt, rfl, show x 13 + 1 < 104 by omega⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(kk 9 (by simp)).trans r9, (kk 10 (by simp)).trans r10, g11, g12, (kk 18 (by simp)).trans r18,
        (kk 19 (by simp)).trans r19, (kk 20 (by simp)).trans r20, (kk 21 (by simp)).trans r21,
        (kk 22 (by simp)).trans r22, (kk 23 (by simp)).trans r23, (kk 24 (by simp)).trans r24,
        (kk 25 (by simp)).trans r25, (kk 26 (by simp)).trans r26, (kk 27 (by simp)).trans r27, trivial⟩
  · simp only [I3.bud]
    rw [hB', hB, sN_of hsl' (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      sN_of hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      rN_of ((kk 19 (by simp)).trans r19) (by omega), rN_of ((kk 22 (by simp)).trans r22) (by omega),
      rN_of r19 (by omega), rN_of r22 (by omega), w12, wdE g12 ((kk 26 (by simp)).trans r26) (by omega)]
    omega

theorem B10553.leaf_54cc_1 : LeafGoal B10553.plan B10553.plan.cuts[467]! (B10553.plan.leaves addr% B10553 + 0x54cc)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, Gm, hMA, hMI, h10, hYl, hlt, rfl, h13⟩ := hP
  have hYn : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  have hbl : (xP m x).b2e ≤ xla m x := Nat.le_trans hfb.2.2.2.1 hfb.2.1
  have hbb := hfb.2.2.2.2 h5
  have h13' : x 13 < 104 := h13
  have v : ∀ i < 32, (envBK cfg 12 none 11 none m mh).vars i = mh.reg (Fin.ofNat 32 i) :=
    ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _
  have c1 : mh.reg (Fin.ofNat 32 12) + 1 = mh.reg (Fin.ofNat 32 10) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv, Env.base, bkAddr] using this
  have hx13 : x 13 = 103 := by
    rw [r12, r10, ip, ip] at c1
    have hA : 104 * (xla m x + xll m x + x 11 + x 12 + 1) < 2 ^ 62 := by omega
    bv_omega
  have i400 : (Sym.init 2 400 8).eval (envBK cfg 12 none 11 none m mh) = w (xe m x - (xla m x + xll m x)) :=
    init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [I3.slots]))
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 24 (by decide), r24,
    i400] at c2
  rw [w_add_one, w_ult (by omega) (by omega)] at c2
  have hlt2 : x 11 + x 12 + 1 < xe m x - (xla m x + xll m x) := by simpa using c2
  have w12 : wd 12 26 mh = x 13 := wdE r12 r26 (by omega)
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; rw [w12]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 12 none 11 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hab : xla m x + xll m x + x 11 + x 12 ≠ xla m x + x 10 + x 11 + x 12 := by omega
  rw [xchB_commE _ _ (Ne.symm hab)] at hG
  have hst := stepBK (a := xla m x + xll m x + x 11 + x 12) (b := xla m x + x 10 + x 11 + x 12) hpre hcom
    (by omega) (by omega) hab h13 hG (by simp only [bkAddr]; rw [r12, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r11, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have hS : SliceIs cfg.E (len m) (ptr m) m'
      (swapE Gm (xla m x + xll m x + x 11 + x 12) (xla m x + x 10 + x 11 + x 12)) := by
    have := hst.2.1
    rw [hx13] at this
    exact this.congr fun e _ o ho => xchB_full _ _ _ e o ho
  have hstep := mergeAtI_takeY (Gm' := swapE Gm (xla m x + xll m x + x 11 + x 12) (xla m x + x 10 + x 11 + x 12))
    hMA hMI h10 hYl hbl hbb (by rw [← Nat.add_assoc]; exact hlt) (fun z => by rw [row_swapE]; ifs_omega)
  have kk : ∀ r ∈ [9, 18, 19, 23, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl <;> exact ZesuExec.Fn.Rotate.reg_at hm _
  have k12 : m'.reg (Fin.ofNat 32 12) = mh.reg (Fin.ofNat 32 20) := ZesuExec.Fn.Rotate.reg_at hm 12
  have k21 : m'.reg (Fin.ofNat 32 21) = mh.reg (Fin.ofNat 32 21) + 1 := ZesuExec.Fn.Rotate.reg_at hm 21
  have k22 : m'.reg (Fin.ofNat 32 22) = mh.reg (Fin.ofNat 32 22) + 1 := ZesuExec.Fn.Rotate.reg_at hm 22
  have k24 : m'.reg (Fin.ofNat 32 24) = mh.reg (Fin.ofNat 32 24) + 1 := ZesuExec.Fn.Rotate.reg_at hm 24
  have k25 : m'.reg (Fin.ofNat 32 25) = mh.reg (Fin.ofNat 32 25) + BitVec.ofNat 64 104 :=
    ZesuExec.Fn.Rotate.reg_at hm 25
  have k26 : m'.reg (Fin.ofNat 32 26) = mh.reg (Fin.ofNat 32 26) + BitVec.ofNat 64 104 :=
    ZesuExec.Fn.Rotate.reg_at hm 26
  have g21 : m'.reg (Fin.ofNat 32 21) = w (x 12 + 1) := by
    rw [k21, r21, show (1 : Word) = w 1 from rfl, w_add]
  have g22 : m'.reg (Fin.ofNat 32 22) = w (x 10 + x 11 + x 12 + 1) := by
    rw [k22, r22, show (1 : Word) = w 1 from rfl, w_add]
  have g24 : m'.reg (Fin.ofNat 32 24) = w (x 11 + x 12 + 1) := by
    rw [k24, r24, show (1 : Word) = w 1 from rfl, w_add]
  have g25 : m'.reg (Fin.ofNat 32 25) = ip m (xla m x + x 10 + x 11 + x 12 + 1) := by
    rw [k25, r25]; exact ip_succ _ _
  have g26 : m'.reg (Fin.ofNat 32 26) = ip m (xla m x + xll m x + x 11 + x 12 + 1) := by
    rw [k26, r26]; exact ip_succ _ _
  have hB' := bF_of hsl' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 12 then x 12 + 1 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hcx, hS, cache_frE hk hC, hI, hn, h5, hstep.1, hstep.2, h10,
        show x 11 + (x 12 + 1) < (xYf m x Gr).length by rw [hYn]; omega⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(kk 9 (by simp)).trans r9, k12.trans r20, (kk 18 (by simp)).trans r18, (kk 19 (by simp)).trans r19,
        g21, g22, (kk 23 (by simp)).trans r23, g24, g25, g26, (kk 27 (by simp)).trans r27, trivial⟩
  · simp only [I3.bud]
    rw [hB', hB, sN_of hsl' (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      sN_of hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      rN_of ((kk 19 (by simp)).trans r19) (by omega), rN_of g22 (by omega),
      rN_of r19 (by omega), rN_of r22 (by omega), w12]
    omega

theorem B10553.leaf_54cc_2 : LeafGoal B10553.plan B10553.plan.cuts[467]! (B10553.plan.leaves addr% B10553 + 0x54cc)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, Gm, hMA, hMI, h10, hYl, hlt, rfl, h13⟩ := hP
  have hYn : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  have hbl : (xP m x).b2e ≤ xla m x := Nat.le_trans hfb.2.2.2.1 hfb.2.1
  have hbb := hfb.2.2.2.2 h5
  have h13' : x 13 < 104 := h13
  have v : ∀ i < 32, (envBK cfg 12 none 11 none m mh).vars i = mh.reg (Fin.ofNat 32 i) :=
    ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _
  have c1 : mh.reg (Fin.ofNat 32 12) + 1 = mh.reg (Fin.ofNat 32 10) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv, Env.base, bkAddr] using this
  have hx13 : x 13 = 103 := by
    rw [r12, r10, ip, ip] at c1
    have hA : 104 * (xla m x + xll m x + x 11 + x 12 + 1) < 2 ^ 62 := by omega
    bv_omega
  have i400 : (Sym.init 2 400 8).eval (envBK cfg 12 none 11 none m mh) = w (xe m x - (xla m x + xll m x)) :=
    init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [I3.slots]))
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 24 (by decide), r24,
    i400] at c2
  rw [w_add_one, w_ult (by omega) (by omega)] at c2
  have hlt2 : ¬ x 11 + x 12 + 1 < xe m x - (xla m x + xll m x) := by simpa using c2
  have hend : x 11 + x 12 + 1 = (xYf m x Gr).length := by omega
  have w12 : wd 12 26 mh = x 13 := wdE r12 r26 (by omega)
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; rw [w12]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 12 none 11 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hab : xla m x + xll m x + x 11 + x 12 ≠ xla m x + x 10 + x 11 + x 12 := by omega
  rw [xchB_commE _ _ (Ne.symm hab)] at hG
  have hst := stepBK (a := xla m x + xll m x + x 11 + x 12) (b := xla m x + x 10 + x 11 + x 12) hpre hcom
    (by omega) (by omega) hab h13 hG (by simp only [bkAddr]; rw [r12, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r11, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have hS : SliceIs cfg.E (len m) (ptr m) m'
      (swapE Gm (xla m x + xll m x + x 11 + x 12) (xla m x + x 10 + x 11 + x 12)) := by
    have := hst.2.1
    rw [hx13] at this
    exact this.congr fun e _ o ho => xchB_full _ _ _ e o ho
  have hstep := mergeAtI_takeY (Gm' := swapE Gm (xla m x + xll m x + x 11 + x 12) (xla m x + x 10 + x 11 + x 12))
    hMA hMI h10 hYl hbl hbb (by rw [← Nat.add_assoc]; exact hlt) (fun z => by rw [row_swapE]; ifs_omega)
  have kk : ∀ r ∈ [9, 18, 19, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl <;> exact ZesuExec.Fn.Rotate.reg_at hm _
  have k22 : m'.reg (Fin.ofNat 32 22) = mh.reg (Fin.ofNat 32 22) + 1 := ZesuExec.Fn.Rotate.reg_at hm 22
  have g22 : m'.reg (Fin.ofNat 32 22) = w (x 10 + (x 11 + x 12 + 1)) := by
    rw [k22, r22, show (1 : Word) = w 1 from rfl, w_add,
      show x 10 + x 11 + x 12 + 1 = x 10 + (x 11 + x 12 + 1) by omega]
  have g7 : m'.reg (Fin.ofNat 32 7) = w (pe m (x 1) (x 0) (x 2)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 7]; exact init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [I3.slots]))
  have g16 : m'.reg (Fin.ofNat 32 16) = w (x 10) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 16]; exact init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [I3.slots]))
  have g23 : m'.reg (Fin.ofNat 32 23) = w (xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 23]
    exact init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [ipSlots, lvSlots]))
  have g25 : m'.reg (Fin.ofNat 32 25) = pm m := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 25]
    exact init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [ipSlots, lvSlots]))
  have g28 : m'.reg (Fin.ofNat 32 28) = w (pnn m (x 1) (x 0) (x 2)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 28]; exact init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [I3.slots]))
  have g29 : m'.reg (Fin.ofNat 32 29) = pfl m (x 1) (x 0) (x 2) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 29]; exact init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [I3.slots]))
  have g30 : m'.reg (Fin.ofNat 32 30) = w (xla m x + xll m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 30]; exact init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [I3.slots]))
  have hB' := bF_of hsl' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 11 then x 11 + x 12 + 1 else x j)) (vars16_tail _) hpre he hst.1
      hlv hip ?_ ?_ ?_
    · have hs2 : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++
          I3.slots m x .c500) :=
        SlotsAre.append (SlotsAre.left hsl') ⟨SlotsAre.get hsl' (by simp [I3.slots]),
          SlotsAre.get hsl' (by simp [I3.slots]), SlotsAre.get hsl' (by simp [I3.slots]), trivial⟩
      exact hs2
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hcx, hS, cache_frE hk hC, hI, hn, h5, hstep.1, hstep.2, Or.inr hend⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨g7, (kk 9 (by simp)).trans r9, g16, (kk 18 (by simp)).trans r18, (kk 19 (by simp)).trans r19,
        g22, g23, g25, (kk 27 (by simp)).trans r27, g28, g29, g30, trivial⟩
  · simp only [I3.bud]
    rw [hB', hB, sN_of hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      rN_of g30 (by omega), rN_of ((kk 19 (by simp)).trans r19) (by omega), rN_of g16 (by omega),
      rN_of r19 (by omega), rN_of r22 (by omega), w12]
    omega

/-! ## `B10553+0x5560`: `mergeInternal` takes `lastA`'s element from `buffer2` (byte loop) -/

theorem B10553.leaf_5560_0 : LeafGoal B10553.plan B10553.plan.cuts[468]! (B10553.plan.leaves addr% B10553 + 0x5560)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r7, r9, r10, r13, r15, r18, r19, r20, r22, r24, r25, r27, r28, r29, r30, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, Gm, hMA, hMI, h10, hYl, hlt, rfl, h13⟩ := hP
  have hYl' : x 11 < xe m x - (xla m x + xll m x) := by
    have := hYl; rw [length_rowsAt] at this; exact this
  have hbb := hfb.2.2.2.2 h5
  have c1 : mh.reg (Fin.ofNat 32 10) + 1 ≠ mh.reg (Fin.ofNat 32 13) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv, Env.base, bkAddr] using this
  have h13' : x 13 < 104 := h13
  have hx13 : x 13 + 1 ≠ 104 := fun h => c1 (by
    rw [r10, r13, show (1 : Word) = w 1 from rfl, BitVec.add_assoc, w_add, h, ip, ip, add_w_add]
    congr 2)
  have w10 : wd 10 15 mh = x 13 := wdE r10 r15 (by omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud]
    rw [w10]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 10 none 25 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hab : xb2s m x + x 10 ≠ xla m x + x 10 + x 11 := by omega
  rw [xchB_commE _ _ (Ne.symm hab)] at hG
  have hst := stepBK (a := xb2s m x + x 10) (b := xla m x + x 10 + x 11) hpre hcom
    (by omega) (by omega) hab h13 hG (by simp only [bkAddr]; rw [r10, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r25, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have kk : ∀ r ∈ [7, 9, 13, 15, 18, 19, 20, 22, 24, 27, 28, 29, 30],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have k10 : m'.reg (Fin.ofNat 32 10) = mh.reg (Fin.ofNat 32 10) + 1 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 10]
    show (Sym.ptr 0 1).eval (envBK cfg 10 none 25 none m mh) = _
    rfl
  have k25 : m'.reg (Fin.ofNat 32 25) = mh.reg (Fin.ofNat 32 25) + 1 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 25]
    show (Sym.ptr 1 1).eval (envBK cfg 10 none 25 none m mh) = _
    rfl
  have g10 : m'.reg (Fin.ofNat 32 10) = ip m (xb2s m x + x 10) + w (x 13 + 1) := by
    rw [k10, r10, show (1 : Word) = w 1 from rfl, BitVec.add_assoc, w_add]
  have g25 : m'.reg (Fin.ofNat 32 25) = ip m (xla m x + x 10 + x 11) + w (x 13 + 1) := by
    rw [k25, r25, show (1 : Word) = w 1 from rfl, BitVec.add_assoc, w_add]
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  have hB' := bF_of hsl' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 13 then x 13 + 1 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hcx, xchB_commE (x 13 + 1) _ hab ▸ hst.2.1, cache_frE hk hC, hI, hn,
        h5, Gm, hMA, hMI, h10, hYl, hlt, rfl, show x 13 + 1 < 104 by omega⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(kk 7 (by simp)).trans r7, (kk 9 (by simp)).trans r9, g10, (kk 13 (by simp)).trans r13,
        (kk 15 (by simp)).trans r15, (kk 18 (by simp)).trans r18, (kk 19 (by simp)).trans r19,
        (kk 20 (by simp)).trans r20, (kk 22 (by simp)).trans r22, (kk 24 (by simp)).trans r24, g25,
        (kk 27 (by simp)).trans r27, (kk 28 (by simp)).trans r28, (kk 29 (by simp)).trans r29,
        (kk 30 (by simp)).trans r30, trivial⟩
  · simp only [I3.bud]
    rw [hB', hB, sN_of hsl' (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      sN_of hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      rN_of ((kk 19 (by simp)).trans r19) (by omega), rN_of ((kk 22 (by simp)).trans r22) (by omega),
      rN_of r19 (by omega), rN_of r22 (by omega), w10, wdE g10 ((kk 15 (by simp)).trans r15) (by omega)]
    omega

theorem B10553.leaf_5560_1 : LeafGoal B10553.plan B10553.plan.cuts[468]! (B10553.plan.leaves addr% B10553 + 0x5560)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r7, r9, r10, r13, r15, r18, r19, r20, r22, r24, r25, r27, r28, r29, r30, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, Gm, hMA, hMI, h10, hYl, hlt, rfl, h13⟩ := hP
  have hYn : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  have hbl : (xP m x).b2e ≤ xla m x := Nat.le_trans hfb.2.2.2.1 hfb.2.1
  have hbb := hfb.2.2.2.2 h5
  have h13' : x 13 < 104 := h13
  have c1 : mh.reg (Fin.ofNat 32 10) + 1 = mh.reg (Fin.ofNat 32 13) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv, Env.base, bkAddr] using this
  have hx13 : x 13 = 103 := by
    rw [r10, r13, ip, ip] at c1
    have hA : 104 * (xb2s m x + x 10 + 1) < 2 ^ 62 := by omega
    bv_omega
  have i376 : (Sym.init 2 376 8).eval (envBK cfg 10 none 25 none m mh) = w (x 10) :=
    init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [I3.slots]))
  have i392 : (Sym.init 2 392 8).eval (envBK cfg 10 none 25 none m mh) = w (xll m x) :=
    init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [I3.slots]))
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, i376, i392] at c2
  rw [w_add_one, w_ult (by omega) (by omega)] at c2
  have hlt2 : x 10 + 1 < xll m x := by simpa using c2
  have w10 : wd 10 15 mh = x 13 := wdE r10 r15 (by omega)
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; rw [w10]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 10 none 25 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hab : xb2s m x + x 10 ≠ xla m x + x 10 + x 11 := by omega
  rw [xchB_commE _ _ (Ne.symm hab)] at hG
  have hst := stepBK (a := xb2s m x + x 10) (b := xla m x + x 10 + x 11) hpre hcom
    (by omega) (by omega) hab h13 hG (by simp only [bkAddr]; rw [r10, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r25, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have hS : SliceIs cfg.E (len m) (ptr m) m' (swapE Gm (xb2s m x + x 10) (xla m x + x 10 + x 11)) := by
    have := hst.2.1
    rw [hx13] at this
    exact this.congr fun e _ o ho => xchB_full _ _ _ e o ho
  have hstep := mergeAtI_takeX (Gm' := swapE Gm (xb2s m x + x 10) (xla m x + x 10 + x 11))
    hMA hMI h10 hYl hbl hbb hlt (fun z => by rw [row_swapE]; ifs_omega)
  have kk : ∀ r ∈ [9, 18, 19, 24, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl <;> exact ZesuExec.Fn.Rotate.reg_at hm _
  have k12 : m'.reg (Fin.ofNat 32 12) = mh.reg (Fin.ofNat 32 20) := ZesuExec.Fn.Rotate.reg_at hm 12
  have k15 : m'.reg (Fin.ofNat 32 15) = mh.reg (Fin.ofNat 32 15) + BitVec.ofNat 64 104 :=
    ZesuExec.Fn.Rotate.reg_at hm 15
  have k22 : m'.reg (Fin.ofNat 32 22) = mh.reg (Fin.ofNat 32 22) + 1 := ZesuExec.Fn.Rotate.reg_at hm 22
  have g13 : m'.reg (Fin.ofNat 32 13) = ip m (xla m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 13]; exact init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [I3.slots]))
  have g14 : m'.reg (Fin.ofNat 32 14) = w (104 * (xla m x + xll m x) + 104) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 14]; exact init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [I3.slots]))
  have g15 : m'.reg (Fin.ofNat 32 15) = ip m (xb2s m x + x 10 + 1) := by
    rw [k15, r15]; exact ip_succ _ _
  have g16 : m'.reg (Fin.ofNat 32 16) = w (x 10 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 16]
    show (Sym.bin .add (.init 2 376 8) (.lit 1)).eval (envBK cfg 10 none 25 none m mh) = _
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, i376]; exact w_add_one _
  have g22 : m'.reg (Fin.ofNat 32 22) = w (x 10 + 1 + x 11) := by
    rw [k22, r22, show (1 : Word) = w 1 from rfl, w_add, show x 10 + x 11 + 1 = x 10 + 1 + x 11 by omega]
  have hB' := bF_of hsl' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 10 then x 10 + 1 else x j)) (vars16_tail _) hpre he hst.1
      hlv hip ?_ ?_ ?_
    · have hs2 : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++
          I3.slots m x .c2f0) :=
        SlotsAre.append (SlotsAre.left hsl') ⟨SlotsAre.get hsl' (by simp [I3.slots]),
          SlotsAre.get hsl' (by simp [I3.slots]), SlotsAre.get hsl' (by simp [I3.slots]),
          SlotsAre.get hsl' (by simp [I3.slots]), SlotsAre.get hsl' (by simp [I3.slots]),
          SlotsAre.get hsl' (by simp [I3.slots]), SlotsAre.get hsl' (by simp [I3.slots]),
          SlotsAre.get hsl' (by simp [I3.slots]), trivial⟩
      exact hs2
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hcx, hS, cache_frE hk hC, hI, hn, h5, hstep.1, hstep.2, hlt2, hYl⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(kk 9 (by simp)).trans r9, k12.trans r20, g13, g14, g15, g16, (kk 18 (by simp)).trans r18,
        (kk 19 (by simp)).trans r19, g22, (kk 24 (by simp)).trans r24, (kk 27 (by simp)).trans r27, trivial⟩
  · simp only [I3.bud]
    rw [hB', hB, sN_of hsl' (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      sN_of hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      rN_of ((kk 19 (by simp)).trans r19) (by omega), rN_of g22 (by omega),
      rN_of r19 (by omega), rN_of r22 (by omega), w10]
    omega

theorem B10553.leaf_5560_2 : LeafGoal B10553.plan B10553.plan.cuts[468]! (B10553.plan.leaves addr% B10553 + 0x5560)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r7, r9, r10, r13, r15, r18, r19, r20, r22, r24, r25, r27, r28, r29, r30, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, Gm, hMA, hMI, h10, hYl, hlt, rfl, h13⟩ := hP
  have hYn : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  have hbl : (xP m x).b2e ≤ xla m x := Nat.le_trans hfb.2.2.2.1 hfb.2.1
  have hbb := hfb.2.2.2.2 h5
  have h13' : x 13 < 104 := h13
  have c1 : mh.reg (Fin.ofNat 32 10) + 1 = mh.reg (Fin.ofNat 32 13) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv, Env.base, bkAddr] using this
  have hx13 : x 13 = 103 := by
    rw [r10, r13, ip, ip] at c1
    have hA : 104 * (xb2s m x + x 10 + 1) < 2 ^ 62 := by omega
    bv_omega
  have i376 : (Sym.init 2 376 8).eval (envBK cfg 10 none 25 none m mh) = w (x 10) :=
    init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [I3.slots]))
  have i392 : (Sym.init 2 392 8).eval (envBK cfg 10 none 25 none m mh) = w (xll m x) :=
    init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [I3.slots]))
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, i376, i392] at c2
  rw [w_add_one, w_ult (by omega) (by omega)] at c2
  have hlt2 : ¬ x 10 + 1 < xll m x := by simpa using c2
  have hend : x 10 + 1 = xll m x := by omega
  have w10 : wd 10 15 mh = x 13 := wdE r10 r15 (by omega)
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; rw [w10]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 10 none 25 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hab : xb2s m x + x 10 ≠ xla m x + x 10 + x 11 := by omega
  rw [xchB_commE _ _ (Ne.symm hab)] at hG
  have hst := stepBK (a := xb2s m x + x 10) (b := xla m x + x 10 + x 11) hpre hcom
    (by omega) (by omega) hab h13 hG (by simp only [bkAddr]; rw [r10, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r25, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have hS : SliceIs cfg.E (len m) (ptr m) m' (swapE Gm (xb2s m x + x 10) (xla m x + x 10 + x 11)) := by
    have := hst.2.1
    rw [hx13] at this
    exact this.congr fun e _ o ho => xchB_full _ _ _ e o ho
  have hstep := mergeAtI_takeX (Gm' := swapE Gm (xb2s m x + x 10) (xla m x + x 10 + x 11))
    hMA hMI h10 hYl hbl hbb hlt (fun z => by rw [row_swapE]; ifs_omega)
  have kk : ∀ r ∈ [7, 9, 18, 19, 27, 28, 29, 30], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ZesuExec.Fn.Rotate.reg_at hm _
  have k22 : m'.reg (Fin.ofNat 32 22) = mh.reg (Fin.ofNat 32 22) + 1 := ZesuExec.Fn.Rotate.reg_at hm 22
  have g16 : m'.reg (Fin.ofNat 32 16) = w (x 10 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 16]
    show (Sym.bin .add (.init 2 376 8) (.lit 1)).eval (envBK cfg 10 none 25 none m mh) = _
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, i376]; exact w_add_one _
  have g22 : m'.reg (Fin.ofNat 32 22) = w (x 10 + 1 + x 11) := by
    rw [k22, r22, show (1 : Word) = w 1 from rfl, w_add, show x 10 + x 11 + 1 = x 10 + 1 + x 11 by omega]
  have g23 : m'.reg (Fin.ofNat 32 23) = w (xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 23]
    exact init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [ipSlots, lvSlots]))
  have g25 : m'.reg (Fin.ofNat 32 25) = pm m := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 25]
    exact init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [ipSlots, lvSlots]))
  have hB' := bF_of hsl' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 10 then x 10 + 1 else x j)) (vars16_tail _) hpre he hst.1
      hlv hip ?_ ?_ ?_
    · have hs2 : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++
          I3.slots m x .c500) :=
        SlotsAre.append (SlotsAre.left hsl') ⟨SlotsAre.get hsl' (by simp [I3.slots]),
          SlotsAre.get hsl' (by simp [I3.slots]), SlotsAre.get hsl' (by simp [I3.slots]), trivial⟩
      exact hs2
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hcx, hS, cache_frE hk hC, hI, hn, h5, hstep.1, hstep.2, Or.inl hend⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(kk 7 (by simp)).trans r7, (kk 9 (by simp)).trans r9, g16, (kk 18 (by simp)).trans r18,
        (kk 19 (by simp)).trans r19, g22, g23, g25, (kk 27 (by simp)).trans r27, (kk 28 (by simp)).trans r28,
        (kk 29 (by simp)).trans r29, (kk 30 (by simp)).trans r30, trivial⟩
  · simp only [I3.bud]
    rw [hB', hB, sN_of hsl (o := 192) (v := pe m (x 1) (x 0) (x 2)) (by simp [I3.slots]) (by omega),
      rN_of ((kk 30 (by simp)).trans r30) (by omega), rN_of ((kk 19 (by simp)).trans r19) (by omega),
      rN_of g16 (by omega), rN_of r19 (by omega), rN_of r22 (by omega), w10]
    omega

/-! ## `B10553+0x5630`: `mergeInternal` done (`lastA` used up: the pair done; else the rest swapped back) -/

theorem B10553.leaf_5630_0 : LeafGoal B10553.plan B10553.plan.cuts[469]! (B10553.plan.leaves addr% B10553 + 0x5630)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r7, r9, r16, r18, r19, r22, r23, r25, r27, r28, r29, r30, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, hM, hMI, hend⟩ := hP
  have hai := hM.2.1
  have hbi := hM.2.2.1
  have hYl : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  have hc0 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_var, Sym.eval_bin, BinOp.eval,
    envF_vars cfg m mh 30 (by decide), envF_vars cfg m mh 16 (by decide), envF_vars cfg m mh 19 (by decide),
    r30, r16, r19, bne_iff_ne, ne_eq] at hc0
  have hne : x 10 ≠ xll m x := fun h => hc0 (by rw [w_add]; congr 1; omega)
  have h11 : x 11 = (xYf m x Gr).length := hend.resolve_left hne
  have hlt : x 10 < xll m x := by omega
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  have hb0 : I3.bud m mh .c500 = 2 ^ 56 * (31 - Nat.log2 (lS m (x 1) (x 0))) + 2 ^ 20 + 2 ^ 53 +
      2 ^ 29 * (len m - pe m (x 1) (x 0) (x 2)) + 2 ^ 20 + 64 +
      2 ^ 11 * (xla m x + xll m x - xla m x - x 10) + 1100 := by
    simp only [I3.bud]; rw [hB, rN_of r30 (by omega), rN_of r19 (by omega), rN_of r16 (by omega)]
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hkr : ∀ r ∈ [7, 9, 18, 23, 25, 27, 28, 29], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have g10 : m'.reg (Fin.ofNat 32 10) = w 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 10]; rfl
  have g11 : m'.reg (Fin.ofNat 32 11) = w (xll m x - x 10) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.bin .sub (.var 30) (.bin .add (.var 16) (.var 19))).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 30 (by decide), v 16 (by decide), v 19 (by decide),
      r30, r16, r19]
    rw [w_add, w_sub (by omega) (by omega)]; congr 1; omega
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (xla m x + x 10 + x 11 + 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .add (.bin .add (.var 9) (.bin .mul (.var 19) (.var 27))) (.bin .mul (.var 22) (.var 27))).eval
      (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 19 (by decide), v 22 (by decide),
      v 27 (by decide), r9, r19, r22, r27]
    rw [show ptr m + w 0 = ip m 0 from rfl, ip_add, ip_add,
      show 0 + xla m x + (x 10 + x 11) = xla m x + x 10 + x 11 + 0 by omega]
  have g13 : m'.reg (Fin.ofNat 32 13) = ip m (xb2s m x + x 10) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 13]
    show (Sym.bin .add (.init 0 368 8) (.bin .mul (.var 16) (.var 27))).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 16 (by decide), v 27 (by decide), r16, r27]
    rw [slot_init hsl (off := 368) (v := ip m (xb2s m x)) (by simp [ipSlots]), ip_add]
  have g14 : m'.reg (Fin.ofNat 32 14) = w (104 * (xla m x + x 10 + x 11) + 104) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 14]
    show (Sym.bin .add (.bin .add (.bin .mul (.var 22) (.var 27)) (.bin .mul (.var 19) (.var 27))) (.lit 104)).eval
      (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 19 (by decide), v 22 (by decide),
      v 27 (by decide), r19, r22, r27, w_mul]
    rw [w_add, show BitVec.ofNat 64 104 = w 104 from rfl, w_add]; congr 1; rw [Nat.mul_add, Nat.mul_add]; omega
  have hB' := bF_of hsl' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 12 then 0 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · refine xfin_keep ?_ hst.2 (cache_keep hm' (by decide) (by rfl) hcom hpre (Nat.le_refl _))
      exact ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, G, hM, hMI, h11, show 0 < xll m x - x 10 by omega,
        (bswapG_zero _ _ _).symm⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(hkr 7 (by simp)).trans r7, (hkr 9 (by simp)).trans r9, g10, g11, g12, g13, g14,
        (hkr 18 (by simp)).trans r18, (hkr 23 (by simp)).trans r23, (hkr 25 (by simp)).trans r25,
        (hkr 27 (by simp)).trans r27, (hkr 28 (by simp)).trans r28, (hkr 29 (by simp)).trans r29, trivial⟩
  · rw [hb0]; simp only [I3.bud]
    rw [hB', rN_of g11 (by omega), rN_of g10 (by omega)]
    omega

theorem B10553.leaf_5630_1 : LeafGoal B10553.plan B10553.plan.cuts[469]! (B10553.plan.leaves addr% B10553 + 0x5630)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r7, r9, r16, r18, r19, r22, r23, r25, r27, r28, r29, r30, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, hM, hMI, hend⟩ := hP
  have hai := hM.2.1
  have hYl : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  have hc0 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_var, Sym.eval_bin, BinOp.eval,
    envF_vars cfg m mh 30 (by decide), envF_vars cfg m mh 16 (by decide), envF_vars cfg m mh 19 (by decide),
    r30, r16, r19, beq_iff_eq, w_add] at hc0
  have heq : x 10 = xll m x := by have := w_inj hc0 (by omega) (by omega); omega
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  have hb0 : I3.bud m mh .c500 = 2 ^ 56 * (31 - Nat.log2 (lS m (x 1) (x 0))) + 2 ^ 20 + 2 ^ 53 +
      2 ^ 29 * (len m - pe m (x 1) (x 0) (x 2)) + 2 ^ 20 + 64 +
      2 ^ 11 * (xla m x + xll m x - xla m x - x 10) + 1100 := by
    simp only [I3.bud]; rw [hB, rN_of r30 (by omega), rN_of r19 (by omega), rN_of r16 (by omega)]
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkr : ∀ r ∈ [7, 9, 18, 23, 25, 27, 28, 29], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ihF_iff.mpr ⟨x 0, x 1, x 2, x 3, hpre, he, hst.1, hlv, hip,
      SlotsAre.append (SlotsAre.left hsl') trivial, ?_, ?_, ?_⟩
    · have hM' := hM
      rw [heq] at hM'
      have hMI' := hMI
      rw [heq] at hMI'
      exact fin_pair_merged hpre hlv hip hcx hI hn
        (MergedP.of_eq (mergedP_doneX (Ch := Ch) hM' (fun h => absurd h (Nat.not_le.mpr h5)) (fun _ => hMI'))
          (by show xla m x + xll m x + (xYf m x Gr).length = xe m x; omega))
        (hG.keep hst.2)
    · simp only [ipBase, pwBase, RegsAre, List.cons_append, List.nil_append]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27,
        (hkr 23 (by simp)).trans r23, (hkr 25 (by simp)).trans r25, trivial⟩
    · simp only [IpH.regs, RegsAre]
      exact ⟨(hkr 7 (by simp)).trans r7, (hkr 28 (by simp)).trans r28, (hkr 29 (by simp)).trans r29, trivial⟩
  · rw [hb0]; simp only [bIh, bI0]
    rw [slS_eq hsl' (by simp [ipSlots, lvSlots]) hlv hl26,
      show m'.reg 7 = w (pe m (x 1) (x 0) (x 2)) from (hkr 7 (by simp)).trans r7, w_toNat (by omega)]
    omega

/-! ## `B10553+0x5670` → `B10553+0x5684`: the next element of the swap-back -/

theorem B10553.leaf_5670_0 : LeafGoal B10553.plan B10553.plan.cuts[470]! (B10553.plan.leaves addr% B10553 + 0x5670)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r7, r9, r10, r11, r12, r13, r14, r18, r23, r25, r27, r28, r29, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, Gm, hM, hMI, h11, h12, hGe⟩ := hP
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hkr : ∀ r ∈ [7, 9, 10, 11, 12, 13, 14, 18, 23, 25, 27, 28, 29],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have g15 : m'.reg (Fin.ofNat 32 15) = ip m (xla m x + x 10 + x 11 + x 12 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 15]
    show (Sym.bin .add (.var 9) (.bin .add (.var 14) (.bin .mul (.var 10) (.var 27)))).eval (envF cfg m mh) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 14 (by decide), v 10 (by decide),
      v 27 (by decide), r9, r14, r10, r27]
    exact ptr_add4 _ _ _
  have g16 : m'.reg (Fin.ofNat 32 16) = ip m (xb2s m x + x 10 + x 12) + w 0 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 16]; show mh.reg (Fin.ofNat 32 13) = _
    rw [r13]; exact (BitVec.add_zero _).symm
  have g17 : m'.reg (Fin.ofNat 32 17) = ip m (xla m x + x 10 + x 11 + x 12) + w 0 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 17]; show mh.reg (Fin.ofNat 32 12) = _
    rw [r12]; exact (BitVec.add_zero _).symm
  have hB' := bF_of hsl' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 13 then 0 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · refine xfin_keep ?_ hst.2 (cache_keep hm' (by decide) (by rfl) hcom hpre (Nat.le_refl _))
      subst hGe
      exact ⟨G1, Gp, Chr, Gr, Ch, _, hcx, hG, hC, hI, hn, h5, Gm, hM, hMI, h11, h12,
        (xchB_zero _ _ _).symm, show 0 < 104 by decide⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(hkr 7 (by simp)).trans r7, (hkr 9 (by simp)).trans r9, (hkr 10 (by simp)).trans r10,
        (hkr 11 (by simp)).trans r11, (hkr 12 (by simp)).trans r12, (hkr 13 (by simp)).trans r13,
        (hkr 14 (by simp)).trans r14, g15, g16, g17, (hkr 18 (by simp)).trans r18, (hkr 23 (by simp)).trans r23,
        (hkr 25 (by simp)).trans r25, (hkr 27 (by simp)).trans r27, (hkr 28 (by simp)).trans r28,
        (hkr 29 (by simp)).trans r29, trivial⟩
  · simp only [I3.bud]
    rw [hB', hB, rN_of ((hkr 11 (by simp)).trans r11) (by omega), rN_of ((hkr 10 (by simp)).trans r10) (by omega),
      rN_of r11 (by omega), rN_of r10 (by omega), wdE g16 ((hkr 13 (by simp)).trans r13) (by omega)]
    omega

/-! ## `B10553+0x5684`: the swap-back's byte loop (`lastA`'s rest from `buffer2`) -/

theorem B10553.leaf_5684_0 : LeafGoal B10553.plan B10553.plan.cuts[471]! (B10553.plan.leaves addr% B10553 + 0x5684)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r7, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r23, r25, r27, r28, r29, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, Gm, hMA, hMI, h11, h12, rfl, h13⟩ := hP
  have hYl : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  have hai := hMA.2.1
  have hbb := hfb.2.2.2.2 h5
  have h13' : x 13 < 104 := h13
  have w16 : wd 16 13 mh = x 13 := wdE r16 r13 (by omega)
  have c1 : mh.reg (Fin.ofNat 32 17) + 1 ≠ mh.reg (Fin.ofNat 32 15) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv, Env.base, bkAddr] using this
  have hx13 : x 13 + 1 ≠ 104 := fun h => c1 (by
    rw [r17, r15, show (1 : Word) = w 1 from rfl, BitVec.add_assoc, w_add, h, ip, ip, add_w_add]
    congr 2)
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; rw [w16]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 17 none 16 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hst := stepBK (a := xla m x + x 10 + x 11 + x 12) (b := xb2s m x + x 10 + x 12) hpre hcom
    (by omega) (by omega) (by omega) h13 hG (by simp only [bkAddr]; rw [r17, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r16, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have kk : ∀ r ∈ [7, 9, 10, 11, 12, 13, 14, 15, 18, 23, 25, 27, 28, 29],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have k16 : m'.reg (Fin.ofNat 32 16) = mh.reg (Fin.ofNat 32 16) + 1 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 16]
    show (Sym.ptr 1 1).eval (envBK cfg 17 none 16 none m mh) = _
    rfl
  have k17 : m'.reg (Fin.ofNat 32 17) = mh.reg (Fin.ofNat 32 17) + 1 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 17]
    show (Sym.ptr 0 1).eval (envBK cfg 17 none 16 none m mh) = _
    rfl
  have g16 : m'.reg (Fin.ofNat 32 16) = ip m (xb2s m x + x 10 + x 12) + w (x 13 + 1) := by
    rw [k16, r16, show (1 : Word) = w 1 from rfl, BitVec.add_assoc, w_add]
  have g17 : m'.reg (Fin.ofNat 32 17) = ip m (xla m x + x 10 + x 11 + x 12) + w (x 13 + 1) := by
    rw [k17, r17, show (1 : Word) = w 1 from rfl, BitVec.add_assoc, w_add]
  have hB' := bF_of hsl' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 13 then x 13 + 1 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hcx, hst.2.1, cache_frE hk hC, hI, hn, h5, Gm, hMA, hMI, h11, h12, rfl,
        show x 13 + 1 < 104 by omega⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(kk 7 (by simp)).trans r7, (kk 9 (by simp)).trans r9, (kk 10 (by simp)).trans r10,
        (kk 11 (by simp)).trans r11, (kk 12 (by simp)).trans r12, (kk 13 (by simp)).trans r13,
        (kk 14 (by simp)).trans r14, (kk 15 (by simp)).trans r15, g16, g17, (kk 18 (by simp)).trans r18,
        (kk 23 (by simp)).trans r23, (kk 25 (by simp)).trans r25, (kk 27 (by simp)).trans r27,
        (kk 28 (by simp)).trans r28, (kk 29 (by simp)).trans r29, trivial⟩
  · simp only [I3.bud]
    rw [hB', hB, rN_of ((kk 11 (by simp)).trans r11) (by omega), rN_of ((kk 10 (by simp)).trans r10) (by omega),
      rN_of r11 (by omega), rN_of r10 (by omega), w16, wdE g16 ((kk 13 (by simp)).trans r13) (by omega)]
    omega

theorem B10553.leaf_5684_1 : LeafGoal B10553.plan B10553.plan.cuts[471]! (B10553.plan.leaves addr% B10553 + 0x5684)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r7, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r23, r25, r27, r28, r29, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, Gm, hMA, hMI, h11, h12, rfl, h13⟩ := hP
  have hYl : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  have hai := hMA.2.1
  have hbb := hfb.2.2.2.2 h5
  have h13' : x 13 < 104 := h13
  have w16 : wd 16 13 mh = x 13 := wdE r16 r13 (by omega)
  have c1 : mh.reg (Fin.ofNat 32 17) + 1 = mh.reg (Fin.ofNat 32 15) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv, Env.base, bkAddr] using this
  have c2 : mh.reg (Fin.ofNat 32 10) + 1 ≠ mh.reg (Fin.ofNat 32 11) := by
    have := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv] using this
  have hx13 : x 13 = 103 := by
    rw [r17, r15, ip, ip] at c1
    have hA : 104 * (xla m x + x 10 + x 11 + x 12 + 1) < 2 ^ 62 := by omega
    bv_omega
  have hx12 : x 12 + 1 < xll m x - x 10 := by
    have : x 12 + 1 ≠ xll m x - x 10 := fun h => c2 (by
      rw [r10, r11, show (1 : Word) = w 1 from rfl, w_add, h])
    omega
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; rw [w16]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 17 none 16 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hst := stepBK (a := xla m x + x 10 + x 11 + x 12) (b := xb2s m x + x 10 + x 12) hpre hcom
    (by omega) (by omega) (by omega) h13 hG (by simp only [bkAddr]; rw [r17, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r16, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have hG' : SliceIs cfg.E (len m) (ptr m) m'
      (bswapG Gm (xla m x + x 10 + x 11) (xb2s m x + x 10) (x 12 + 1)) := by
    rw [← bswapG_succ Gm (n := xll m x - x 10) (by omega) (.inr (.inl (by omega)))]
    have := hst.2.1
    rw [hx13] at this
    exact this.congr fun e _ o ho => xchB_full _ _ _ e o ho
  have kk : ∀ r ∈ [7, 9, 11, 14, 18, 23, 25, 27, 28, 29],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have k10 : m'.reg (Fin.ofNat 32 10) = mh.reg (Fin.ofNat 32 10) + 1 := ZesuExec.Fn.Rotate.reg_at hm 10
  have k12 : m'.reg (Fin.ofNat 32 12) = mh.reg (Fin.ofNat 32 12) + BitVec.ofNat 64 104 :=
    ZesuExec.Fn.Rotate.reg_at hm 12
  have k13 : m'.reg (Fin.ofNat 32 13) = mh.reg (Fin.ofNat 32 13) + BitVec.ofNat 64 104 :=
    ZesuExec.Fn.Rotate.reg_at hm 13
  have g10 : m'.reg (Fin.ofNat 32 10) = w (x 12 + 1) := by
    rw [k10, r10, show (1 : Word) = w 1 from rfl, w_add]
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (xla m x + x 10 + x 11 + (x 12 + 1)) := by
    rw [k12, r12]; exact ip_succ _ _
  have g13 : m'.reg (Fin.ofNat 32 13) = ip m (xb2s m x + x 10 + (x 12 + 1)) := by
    rw [k13, r13]; exact ip_succ _ _
  have hB' := bF_of hsl' (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 12 then x 12 + 1 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hcx, hG', cache_frE hk hC, hI, hn, h5, Gm, hMA, hMI, h11, hx12, rfl⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(kk 7 (by simp)).trans r7, (kk 9 (by simp)).trans r9, g10, (kk 11 (by simp)).trans r11, g12, g13,
        (kk 14 (by simp)).trans r14, (kk 18 (by simp)).trans r18, (kk 23 (by simp)).trans r23,
        (kk 25 (by simp)).trans r25, (kk 27 (by simp)).trans r27, (kk 28 (by simp)).trans r28,
        (kk 29 (by simp)).trans r29, trivial⟩
  · simp only [I3.bud]
    rw [hB', hB, rN_of ((kk 11 (by simp)).trans r11) (by omega), rN_of g10 (by omega),
      rN_of r11 (by omega), rN_of r10 (by omega), w16]
    omega

theorem B10553.leaf_5684_2 : LeafGoal B10553.plan B10553.plan.cuts[471]! (B10553.plan.leaves addr% B10553 + 0x5684)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hl26 := len_lt hpre
  have hfb := fin_bounds hlv hip hP
  have hxe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r7, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r23, r25, r27, r28, r29, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hcx, hG, hC, hI, hn, h5, Gm, hMA, hMI, h11, h12, rfl, h13⟩ := hP
  have hYl : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  have hai := hMA.2.1
  have hbb := hfb.2.2.2.2 h5
  have hbl : (xP m x).b2e ≤ xla m x := Nat.le_trans hfb.2.2.2.1 hfb.2.1
  have h13' : x 13 < 104 := h13
  have w16 : wd 16 13 mh = x 13 := wdE r16 r13 (by omega)
  have c1 : mh.reg (Fin.ofNat 32 17) + 1 = mh.reg (Fin.ofNat 32 15) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv, Env.base, bkAddr] using this
  have c2 : mh.reg (Fin.ofNat 32 10) + 1 = mh.reg (Fin.ofNat 32 11) := by
    have := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv] using this
  have hx13 : x 13 = 103 := by
    rw [r17, r15, ip, ip] at c1
    have hA : 104 * (xla m x + x 10 + x 11 + x 12 + 1) < 2 ^ 62 := by omega
    bv_omega
  have hk2 : x 12 + 1 = xll m x - x 10 := by
    rw [r10, r11, show (1 : Word) = w 1 from rfl, w_add] at c2
    exact w_inj c2 (by omega) (by omega)
  have hB := bF_of hsl (by simp [I3.slots]) (by simp [ipSlots, lvSlots]) hlv hip.2.2 hl26
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; rw [w16]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 17 none 16 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hst := stepBK (a := xla m x + x 10 + x 11 + x 12) (b := xb2s m x + x 10 + x 12) hpre hcom
    (by omega) (by omega) (by omega) h13 hG (by simp only [bkAddr]; rw [r17, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r16, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have hG' : SliceIs cfg.E (len m) (ptr m) m'
      (bswapG Gm (xla m x + x 10 + x 11) (xb2s m x + x 10) (x 12 + 1)) := by
    rw [← bswapG_succ Gm (n := xll m x - x 10) (by omega) (.inr (.inl (by omega)))]
    have := hst.2.1
    rw [hx13] at this
    exact this.congr fun e _ o ho => xchB_full _ _ _ e o ho
  have hS : SliceIs cfg.E (len m) (ptr m) m'
      (bswapG Gm (xla m x + x 10 + (xYf m x Gr).length) (xb2s m x + x 10) (xll m x - x 10)) := by
    rw [← h11, ← hk2]; exact hG'
  have kk : ∀ r ∈ [7, 9, 18, 23, 25, 27, 28, 29],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ihF_iff.mpr ⟨x 0, x 1, x 2, x 3, hpre, he, hst.1, hlv, hip,
      SlotsAre.append (SlotsAre.left hsl') trivial, ?_, ?_, ?_⟩
    · rw [h11] at hMA hMI
      exact fin_pair_merged hpre hlv hip hcx hI hn
        (MergedP.of_eq (mergedP_doneY_swap hMA hMI h5 hbl hbb)
          (by show xla m x + xll m x + (xYf m x Gr).length = xe m x; omega)) hS
    · simp only [ipBase, pwBase, RegsAre, List.cons_append, List.nil_append]
      exact ⟨(kk 9 (by simp)).trans r9, (kk 18 (by simp)).trans r18, (kk 27 (by simp)).trans r27,
        (kk 23 (by simp)).trans r23, (kk 25 (by simp)).trans r25, trivial⟩
    · simp only [IpH.regs, RegsAre]
      exact ⟨(kk 7 (by simp)).trans r7, (kk 28 (by simp)).trans r28, (kk 29 (by simp)).trans r29, trivial⟩
  · simp only [bIh, bI0, I3.bud]
    rw [hB, slS_eq hsl' (by simp [ipSlots, lvSlots]) hlv hl26,
      show m'.reg 7 = w (pe m (x 1) (x 0) (x 2)) from (kk 7 (by simp)).trans r7, w_toNat (by omega), w16]
    omega

end ZesuExec.Fn.SortBlock.C10553
