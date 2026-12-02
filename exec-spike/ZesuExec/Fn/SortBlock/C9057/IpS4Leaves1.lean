import ZesuExec.Fn.SortBlock.C9057.IpCuts
import ZesuExec.Fn.SortBlock.C9057.QwCpy
import ZesuExec.Fn.SortBlock.C9057.QwLib
import ZesuExec.Fn.SortBlock.IpRollLem

/-!
# `sort.block.block__anon_9057`: segment 4's leaves, the uneven rotation's loops (S33)

`ixStep` (`swStep` of `QwCpy.lean` for `SIx`): one iteration exchanges the two items of its
`SIx` state; with `revG_succ` (`IpRollLem.lean`) that is one more exchange of the reversal.
Slots are read back as numbers with `s4sN`.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe neg)
open ZesuExec.Fn.SortBlock.C9057.S4

set_option maxRecDepth 8000

section
variable {m mh : Machine}

/-- A run from `SIx r0 s0 r1 s1` (as `swStep` of `QwCpy.lean` from `SSw`) that exchanges its two elements (`swapB`, checked on the write
list) and writes nothing of the frame, the two elements items `x ≠ y`: `Common`, the items
exchanged (`swG`), every frame byte kept. -/
theorem ixStep {m' : Machine} {r0 r1 : Nat} {s0 s1 : Sym} {b0 b1 : Word} {lS : SState} (h : Pre cfg m) (hc : Common cfg m mh)
    (hm : Match (envIx b0 b1 m mh) lS m')
    (hso : SameOutside (InWritable (envIx b0 b1 m mh) (SIx r0 s0 r1 s1)) mh m')
    (hlen : lS.regions.length = 3) (hsw : swB lS.mem = true)
    (hnf : (lS.mem.all fun x => x.r != 2) = true)
    (h2 : lS.reg 2 = .ptr 2 0) (h8 : lS.reg 8 = .ptr 2 cfg.fs)
    {x y : Nat} (hx : b0 = ip m x) (hy : b1 = ip m y)
    (hxl : x < len m) (hyl : y < len m) (hxy : x ≠ y)
    {G : Nat → Nat → Byte} (hI : SliceIs cfg.E (len m) (ptr m) mh G) :
    Common cfg m m' ∧ SliceIs cfg.E (len m) (ptr m) m' (swG G x y) ∧
      (∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) := by
  have hb0 : (envIx b0 b1 m mh).base 0 = ip m x := by simp [envIx, entryEnv, Env.base, hx]
  have hb1 : (envIx b0 b1 m mh).base 1 = ip m y := by simp [envIx, entryEnv, Env.base, hy]
  have hb2 : (envIx b0 b1 m mh).base 2 = frame cfg m := by simp [envIx, entryEnv, Env.base]
  have hm0 : ∀ r j, (envIx b0 b1 m mh).byte0 r j =
      (mh.mem ((envIx b0 b1 m mh).base r + w j)).getD 0 := fun _ _ => rfl
  simp only [swB, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    beq_iff_eq] at hsw
  have hnf' : ∀ x ∈ lS.mem, x.r ≠ 2 := by
    simp only [List.all_eq_true, bne_iff_ne, ne_eq] at hnf; exact hnf
  have hw0 : ∀ j < 24, m'.mem (ip m x + w j) = some ((mh.mem (ip m y + w j)).getD 0) := by
    intro j hj
    have := MergeInPlace.mem_of_src hm (by omega) (by simp [envIx, entryEnv, Env.size]; omega) (hsw j hj).1
    rw [hb0, hm0, hb1] at this; exact this
  have hw1 : ∀ j < 24, m'.mem (ip m y + w j) = some ((mh.mem (ip m x + w j)).getD 0) := by
    intro j hj
    have := MergeInPlace.mem_of_src hm (by omega) (by simp [envIx, entryEnv, Env.size]; omega) (hsw j hj).2
    rw [hb1, hm0, hb0] at this; exact this
  have hfk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
    intro j hj
    have := hm.mem 2 j (by omega) (by simp [envIx, entryEnv, Env.size]; omega)
    rw [hb2, memByte_none hnf', hm0, hb2] at this
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (el_frame h hc hj)
    rw [this, hb]; rfl
  have hxN := itemN0 h hxl
  have hyN := itemN0 h hyl
  have hfit := pre_hfit h
  simp only [cfgE] at hxN hyN hfit
  have hch : ∀ a, m'.mem a ≠ mh.mem a → InRange (ip m x) 24 a ∨ InRange (ip m y) 24 a := by
    intro a ha
    by_cases hW : InWritable (envIx b0 b1 m mh) (SIx r0 s0 r1 s1) a
    · obtain ⟨k, R, j, hR, -, hj, rfl⟩ := MergeInPlace.inW_entry hW
      rcases k with _ | _ | _ | k
      · have hj' : j < 24 := by simpa using hj
        refine .inl ?_
        show InRange _ 24 (b0 + w j); rw [hx]
        have := toNat_add_ofNat (b := ip m x) (j := j) (by simp only [ip]; omega)
        unfold InRange; rw [this]; omega
      · have hj' : j < 24 := by simpa using hj
        refine .inr ?_
        show InRange _ 24 (b1 + w j); rw [hy]
        have := toNat_add_ofNat (b := ip m y) (j := j) (by simp only [ip]; omega)
        unfold InRange; rw [this]; omega
      · exact absurd (hfk j (by simpa using hj)) (by simpa using ha)
      · simp at hR
    · exact absurd (hso a hW) ha
  have hsp : m'.reg 2 = mh.reg 2 ∧ m'.reg 8 = mh.reg 8 := by
    obtain ⟨-, hs2, hs8, -⟩ := hc
    constructor
    · rw [← hm.regs 2]; show Sym.eval _ (lS.reg 2) = _; rw [h2]; simp [Sym.eval, hb2, hs2]
    · rw [← hm.regs 8]; show Sym.eval _ (lS.reg 8) = _
      rw [h8, hs8]; simp only [Sym.eval, hb2]; unfold frame; exact ofInt_cancel _ _
  refine ⟨common_frame h hc (fun a ha => .inr ?_) (fun j hj => by rw [hfk j hj]; exact el_frame h hc hj)
    hsp.1 hsp.2, fun e he o ho => ?_, hfk⟩
  · rcases hch a ha with hr | hr
    · exact elem_in h hxl hr
    · exact elem_in h hyl hr
  · simp only [cfgE] at ho
    unfold swG
    by_cases ex : e = x
    · subst ex
      have hv := hI y hyl o (by simp only [cfgE]; omega)
      rw [if_pos rfl, show ptr m + w (cfg.E * e + o) = ip m e + w o by rw [ip, add_w_add]; rfl, hw0 o ho,
        ip, add_w_add, show ptr m + w (24 * y + o) = ptr m + BitVec.ofNat 64 (cfg.E * y + o) from rfl, hv]; rfl
    by_cases ey : e = y
    · subst ey
      have hv := hI x hxl o (by simp only [cfgE]; omega)
      rw [if_neg ex, if_pos rfl, show ptr m + w (cfg.E * e + o) = ip m e + w o by rw [ip, add_w_add]; rfl,
        hw1 o ho, ip, add_w_add, show ptr m + w (24 * x + o) = ptr m + BitVec.ofNat 64 (cfg.E * x + o) from rfl, hv]; rfl
    rw [if_neg ex, if_neg ey]
    refine (Classical.byContradiction fun hne => ?_ : m'.mem _ = mh.mem _).trans (hI e he o (by simp only [cfgE]; omega))
    rcases hch _ hne with hr | hr
    · exact ex (ip_range h hxl he ho hr)
    · exact ey (ip_range h hyl he ho hr)


/-- A slot holding a number. -/
theorem s4sN {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) {o v : Nat}
    (hm : (o, w v) ∈ L) (hv : v < 2 ^ 64) : sN4 o m mh = v := by
  unfold sN4; rw [MergeInPlace.u64_frame (SlotsAre.get hs hm)]
  simp only [w, BitVec.toNat_ofNat]; omega

theorem s4_wpred {b : Nat} (hb : 1 ≤ b) : w b + BitVec.ofNat 64 18446744073709551615 = w (b - 1) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rw [← C10553.w_add, BitVec.add_assoc, show w 1 + BitVec.ofNat 64 18446744073709551615 = 0 by decide]
  simp

theorem swG_eq (G : Nat → Nat → Byte) (x y : Nat) : swG G x y = swapE G x y := rfl

end

/-- The witness after one more pair of a loop: variable 12 incremented. -/
def up12 (x : Vars) : Vars := vars13 (fun i => if i = 12 then x 12 + 1 else x i)

theorem up12_ne {x : Vars} {i : Nat} (hi : i < 13) (h : i ≠ 12) : up12 x i = x i := by
  simp only [up12, vars13, if_pos hi, if_neg h]

theorem up12_12 (x : Vars) : up12 x 12 = x 12 + 1 := by simp [up12, vars13]

/-- Every derived quantity of the rolling state is the same at `up12 x`. -/
theorem up12_yP (m : Machine) (x : Vars) : yP m (up12 x) = yP m x := by
  simp only [yP, up12_ne (show 0 < 13 by decide) (by decide), up12_ne (show 1 < 13 by decide) (by decide),
    up12_ne (show 2 < 13 by decide) (by decide), up12_ne (show 3 < 13 by decide) (by decide)]

/-! ## `B9057+0x6bd4`, the first reversal -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_6bd4_0 : LeafGoal B9057.plan B9057.plan.cuts[355]! (B9057.plan.leaves addr% B9057 + 0x6bd4)[0]! := by
  leaf_intro
  intro m mh hA hc
  have hm0 := (s4r1_cut hA).2.1
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨h78, h8l, hb6, h67, -⟩ := s4_step_bounds hP hlv hip.2.2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hbb, hix, h78', hlb, hCh, hK, ht, hG⟩ := hP
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r10, r11, r12, r13, r14, -⟩ := hr'
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval] at hc0
  rw [show (S4.r1.env m mh).vars 13 = mh.reg (Fin.ofNat 32 13) from rfl, r13,
    s4_wpred (by omega)] at hc0
  have hq : (x 7 - ybs m x) / 2 - x 12 - 1 ≠ 0 := by
    intro h; rw [h] at hc0; exact absurd hc0 (by decide)
  refine ⟨by simp, by simp only [S4.bud, bRd]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := ixStep (b0 := mh.reg 11 + mh.reg 14 * w 24)
    (b1 := mh.reg 10 - (mh.reg 14 + 1) * w 24) (r0 := 11) (r1 := 10)
    (s0 := .bin .sub (.ptr 0 0) (ix24 14)) (s1 := .bin .sub (.ptr 1 0) (ix24n 14)) hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := ybs m x + x 12) (y := x 7 - 1 - x 12) (by
      rw [show (11 : Fin 32) = Fin.ofNat 32 11 from rfl, show (14 : Fin 32) = Fin.ofNat 32 14 from rfl,
        r11, r14, ip_addw])
    (by
      rw [show (10 : Fin 32) = Fin.ofNat 32 10 from rfl, show (14 : Fin 32) = Fin.ofNat 32 14 from rfl,
        r10, r14, show w (x 12) + 1 = w (x 12 + 1) by simp [w, BitVec.ofNat_add_ofNat],
        ip_subw (by omega), show x 7 - (x 12 + 1) = x 7 - 1 - x 12 by omega])
    (by omega) (by omega) (by omega) hs
  rw [swG_eq, hG, show x 7 - 1 - x 12 = ybs m x + (x 7 - ybs m x) - 1 - x 12 by omega,
    revG_succ _ (by omega)] at hs'
  have hsl' := slots_frame hfk (by simp [S4.slots, s4RS, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  have g10 := (Rotate.reg_at hm' 10).trans ((Rotate.reg_at hm0 10).symm.trans r10)
  have g11 := (Rotate.reg_at hm' 11).trans ((Rotate.reg_at hm0 11).symm.trans r11)
  have g12 := (Rotate.reg_at hm' 12).trans ((Rotate.reg_at hm0 12).symm.trans r12)
  have g13 : m'.reg (Fin.ofNat 32 13) = w ((x 7 - ybs m x) / 2 - (x 12 + 1)) := by
    rw [Rotate.reg_at hm' 13]; show mh.reg (Fin.ofNat 32 13) + BitVec.ofNat 64 18446744073709551615 = _
    rw [r13, s4_wpred (by omega), show (x 7 - ybs m x) / 2 - x 12 - 1 = (x 7 - ybs m x) / 2 - (x 12 + 1) by omega]
  have g14 : m'.reg (Fin.ofNat 32 14) = w (x 12 + 1) := by
    rw [Rotate.reg_at hm' 14]; show mh.reg (Fin.ofNat 32 14) + BitVec.ofNat 64 1 = _
    rw [r14]; simp [w, BitVec.ofNat_add_ofNat]
  exit_intro
  all_goals dsimp only
  · exact he
  · have u : ∀ i, i < 12 → up12 x i = x i := fun i hi => up12_ne (by omega) (by omega)
    have eS : S4.slots m (up12 x) S4.r1 = S4.slots m x S4.r1 := by
      simp only [S4.slots, s4RS, IpH9.slots, ye, yK, yla, yll, ybs, yP, u 0 (by decide), u 1 (by decide),
        u 2 (by decide), u 3 (by decide), u 4 (by decide), u 5 (by decide), u 6 (by decide),
        u 7 (by decide), u 8 (by decide), u 9 (by decide)]
    refine s4F_of (up12 x) (vars13_tail _) hpre he hcom' ?_ ?_ ?_ ?_ ?_
    · rw [u 0 (by decide), u 1 (by decide)]; exact hlv
    · rw [u 0 (by decide), u 1 (by decide), u 2 (by decide), u 3 (by decide)]; exact hip
    · rw [eS, u 0 (by decide), u 1 (by decide), u 3 (by decide)]; exact hsl'
    · simp only [S4.P, YStep, ybs, yK, yP, yn, u 0 (by decide), u 1 (by decide),
        u 2 (by decide), u 3 (by decide), u 4 (by decide), u 5 (by decide), u 6 (by decide),
        u 7 (by decide), u 8 (by decide), u 9 (by decide), up12_12]
      refine ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs', cache_frame hfk hch, hri, hbb, hix, h78', hlb, hCh, hK, ?_, rfl⟩
      exact (by omega : x 12 + 1 < (x 7 - ybs m x) / 2)
    · simp only [S4.regs, RegsAre, ybs, yP, u 0 (by decide), u 1 (by decide),
        u 2 (by decide), u 3 (by decide), u 4 (by decide), u 6 (by decide),
        u 7 (by decide), u 9 (by decide), up12_12]
      exact ⟨g10, g11, g12, g13, g14, trivial⟩
  · have hv := fun (o v : Nat) (hm : (o, w v) ∈ ip3S m (x 0) (x 1) (x 3) ++ S4.slots m x S4.r1)
      (hv : v < 2 ^ 64) => (s4sN hsl hm hv).trans (s4sN hsl' hm hv).symm
    have hel : ye m x ≤ len m := (C10553.pair_bounds hlv hip.2.2).2.2.1
    have hla : yla m x ≤ ybs m x := by simp only [ybs, yla, RPar.bs]; omega
    unfold S4.bud bRd bF9 bI0
    rw [lvSlS hsl (by simp [ip3S, i1B]) hlv hl28, lvSlS hsl' (by simp [ip3S, i1B]) hlv hl28,
      hv 208 (ye m x) (by simp [S4.slots]) (by omega),
      hv 328 (yla m x) (by simp [S4.slots, s4RS]) (by omega),
      hv 320 (ybs m x) (by simp [S4.slots, s4RS]) (by omega),
      hv 360 (x 8 - x 7) (by simp [S4.slots]) (by omega),
      hv 272 (x 8) (by simp [S4.slots, s4RS]) (by omega)]
    unfold rN4
    rw [g13, r13]
    simp only [w, BitVec.toNat_ofNat]
    omega

end ZesuExec.Fn.SortBlock.C9057
