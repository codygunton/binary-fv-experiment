import ZesuExec.Fn.SortBlock.C9057.IpS5LeavesB

/-!
# `sort.block.block__anon_9057`: segment 5's binary-search steps (S33; plan 383, 385)

As `C10553/Ip4LeavesC3.lean`: after `lt(items[curr + size/2], value)` the branch-free
`curr += lt ? size - size/2 : 0`, `size = size/2` (`binC9`, `res_mask9`); `size/2 ≠ 0` → the next
step (`B9057+0x7a94` or `B9057+0x7af8`), `size/2 = 0` → the rotation (`B9057+0x7b50`). The search's
model (`bin_step9`): the rows of `[be, E)` are sorted (`rdAt_rest`), so `lt` holds below a row
where it holds and fails above a row where it fails.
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

/-! ## The search's model -/

section
variable {m : Machine} {g D s a b : Nat} {Gs Gi : Nat → Nat → Byte}

/-- A row below the value: every row of `[be, x]` is. -/
theorem below_ext9 (hat : RdAt cfg (sS m D) (sR m D) D g (iF m D g s) Gs Gi a b) {c x : Nat}
    (hb : Below9 Gi a (a + b) c) (hcx : c ≤ x + 1) (hx : a + b ≤ x) (hxE : x < iE9 m D g)
    (hlt : ltR Gi x a = true) : Below9 Gi a (a + b) (x + 1) := by
  intro e h1 h2
  have hE : iE9 m D g = lv (sS m D) (sR m D) D (2 * g) 1 := rfl
  rcases Nat.lt_or_ge e c with h | h
  · exact hb e h1 h
  · exact lt_mono (rdAt_rest hat) h1 (show e ≤ x by omega) (by omega) hlt

/-- A row not below the value: no row from it on is. -/
theorem notbelow_of9 (hat : RdAt cfg (sS m D) (sR m D) D g (iF m D g s) Gs Gi a b) {x : Nat}
    (hx : a + b ≤ x) (hlt : ltR Gi x a = false) : NotBelow9 m g D Gi a x := by
  intro e h1 h2
  have hE : iE9 m D g = lv (sS m D) (sR m D) D (2 * g) 1 := rfl
  exact nlt_mono (rdAt_rest hat) hx h1 (by omega) hlt

theorem notbelow_mono9 {idx idx' : Nat} (h : NotBelow9 m g D Gi a idx) (hi : idx ≤ idx') :
    NotBelow9 m g D Gi a idx' := fun e h1 h2 => h e (by omega) h2

theorem below_mono9 {be idx idx' : Nat} (h : Below9 Gi a be idx) (hi : idx' ≤ idx) :
    Below9 Gi a be idx' := fun e h1 h2 => h e h1 (by omega)

/-- The next `curr`. -/
def binC9 (G : Nat → Nat → Byte) (a c d : Nat) : Nat := if ltR G (c + d / 2) a then c + (d / 2 + d % 2) else c

/-- One step of `binaryFirst` keeps the search's invariant. -/
theorem bin_step9 (hat : RdAt cfg (sS m D) (sR m D) D g (iF m D g s) Gs Gi a b) {c d : Nat}
    (hbl : Below9 Gi a (a + b) c) (hnb : NotBelow9 m g D Gi a (c + d)) (habc : a + b ≤ c) (hd1 : 1 ≤ d)
    (hcd : c + d ≤ iE9 m D g) :
    Below9 Gi a (a + b) (binC9 Gi a c d) ∧ NotBelow9 m g D Gi a (binC9 Gi a c d + d / 2) ∧
      a + b ≤ binC9 Gi a c d ∧ binC9 Gi a c d + d / 2 ≤ iE9 m D g := by
  unfold binC9
  cases hl : ltR Gi (c + d / 2) a
  · simp only [Bool.false_eq_true, if_false]
    exact ⟨hbl, notbelow_of9 hat (by omega) hl, habc, by omega⟩
  · simp only [if_true]
    refine ⟨below_mono9 (below_ext9 hat (x := c + d / 2) hbl (by omega) (by omega) (by omega) hl) (by omega),
      notbelow_mono9 hnb (by omega), by omega, by omega⟩

end

theorem res_mask9 (b : Bool) (x : Word) :
    (AeLessThan.res b <<< ((BitVec.ofNat 64 63).toNat % 64)).sshiftRight ((BitVec.ofNat 64 63).toNat % 64) &&& x =
      if b then x else 0 := by
  cases b
  · simp [AeLessThan.res]
  · simp only [AeLessThan.res, if_true]
    rw [show ((1 : Word) <<< ((BitVec.ofNat 64 63).toNat % 64)).sshiftRight ((BitVec.ofNat 64 63).toNat % 64) =
      BitVec.allOnes 64 by decide, BitVec.allOnes_and]

theorem w_and1' {d : Nat} (hd : d < 2 ^ 64) : w d &&& BitVec.ofNat 64 1 = w (d % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  simp only [w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd, show (1 : Nat) % 2 ^ 64 = 1 from rfl,
    Nat.and_one_is_mod]
  omega

/-- The branch-free update of `curr`. -/
theorem binC9_word (G : Nat → Nat → Byte) {a c d : Nat} (h : c + d < 2 ^ 63) :
    ((AeLessThan.res (ltR G (c + d / 2) a) <<< ((BitVec.ofNat 64 63).toNat % 64)).sshiftRight
        ((BitVec.ofNat 64 63).toNat % 64) &&& (w (d / 2) + (w d &&& BitVec.ofNat 64 1))) + w c =
      w (binC9 G a c d) := by
  rw [w_and1' (by omega), res_mask9, binC9]
  split
  · rw [w_add, w_add]; congr 1; omega
  · simp

theorem w_eq_zero9 {x : Nat} (hx : x < 2 ^ 64) : w x = 0#64 ↔ x = 0 := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp only [w, BitVec.toNat_ofNat] at this
    simpa [Nat.mod_eq_of_lt hx] using this
  · rintro rfl; rfl

/-- The first pair's end below `2^28`, as the slot's word. -/
theorem sE_toNat {m : Machine} {g D s : Nat} {Gs : Nat → Nat → Byte} (hlv : LvOk m g D) (hl : len m < 2 ^ 28)
    (h : RdB9 m g D s Gs) : (w (lS m D (2 * g))).toNat = iE9 m D g := by
  have := s5_Elen hlv h
  rw [iE9_eq] at this ⊢; simp only [w, BitVec.toNat_ofNat]; omega

/-! ## `B9057+0x7ac4`, `B9057+0x7b28` -/

/-- The facts of a step's run (registers `s1 = size/2`, `s7 = binC9`). -/
theorem bnr_regs {m mh m' : Machine} {ss : SState} {g D s a b c d : Nat} {Gi : Nat → Nat → Byte}
    (hm' : Match (envF cfg m mh) ss m') (hcd : c + d < 2 ^ 28)
    (hr : RegsAre mh (S5.regs m g D s a b c d .bnr))
    (h10 : mh.reg 10 = AeLessThan.res (ltR Gi (c + d / 2) a))
    (h9 : ss.reg 9 = .var 22)
    (h23 : ss.reg 23 = .bin .add (.bin .and (.bin .sra (.bin .sll (.var 10) (.lit 63)) (.lit 63))
      (.bin .add (.var 22) (.bin .and (.var 9) (.lit 1)))) (.var 23)) :
    m'.reg (Fin.ofNat 32 9) = w (d / 2) ∧ m'.reg (Fin.ofNat 32 23) = w (binC9 Gi a c d) := by
  have hr' := hr
  simp only [S5.regs, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r19, r20, r24, r26, r9, r18, r22, r23, -⟩ := hr'
  have v := envF_vars cfg m mh
  refine ⟨?_, ?_⟩
  · rw [ZesuExec.Fn.Rotate.reg_at hm' 9, h9, Sym.eval_var, v 22 (by decide), r22]
  · rw [ZesuExec.Fn.Rotate.reg_at hm' 23, h23]
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 22 (by decide),
      v 9 (by decide), v 23 (by decide), r22, r9, r23]
    rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10]
    exact binC9_word Gi (by omega)

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7ac4_0 : LeafGoal B9057.plan B9057.plan.cuts[383]! (B9057.plan.leaves addr% B9057 + 0x7ac4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hrd, hit, hb0, hv, hbel, hbc, hd1, hcd⟩, hnb, h10⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hr' := hr
  simp only [S5.regs, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r19, r20, r24, r26, r9, r18, r22, r23, -⟩ := hr'
  have v := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, v 22 (by decide), r22, bne_iff_ne, ne_eq] at c1
  have hd2 : 1 ≤ d / 2 := by
    rcases Nat.eq_zero_or_pos (d / 2) with h | h
    · exact absurd (by rw [h]) c1
    · exact h
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hit' : ItIs9 m m' Gi := hit.keep fun _ _ _ _ => hall _
  have hv' : ValIs9 m m' Gi a := hv.keep fun _ _ _ _ => hall _
  have hsl' := SlotsAre.same hall hsl
  obtain ⟨g9, g23⟩ := bnr_regs hm' (by omega) hr h10 rfl rfl
  obtain ⟨k19, k20, k24, k26, k18, -⟩ := ip_regs_keep hm'
    (l := [(19, w (2 * b)), (20, w (a + b)), (24, w (iE9 m D g)), (26, w b), (18, ptr m)]) (by rfl)
    ⟨r19, r20, r24, r26, r18, trivial⟩
  obtain ⟨b1, b2, b3, b4⟩ := bin_step9 hrd.2.1 hbel hnb hbc hd1 hcd
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, a, b, binC9 Gi a c d, d / 2, hpre, he, hst.1, hlv, hok, hsl',
      ⟨Gs, Gi, ⟨hrd, hit', hb0, hv', b1, b3, hd2, b4⟩, b2⟩, k19, k20, k24, k26, g9, k18, g23, trivial⟩
  · simp only [bS5]
    rw [bSr5_of hsl' hlv hl28 k19 k20 (by omega) (by omega), bSr5_of hsl hlv hl28 r19 r20 (by omega) (by omega),
      rg9_of g9 (by omega), rg9_of r9 (by omega)]
    have := log2_half (show 2 ≤ d by omega)
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7ac4_1 : LeafGoal B9057.plan B9057.plan.cuts[383]! (B9057.plan.leaves addr% B9057 + 0x7ac4)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hrd, hit, hb0, hv, hbel, hbc, hd1, hcd⟩, hnb, h10⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have hbF := hrd.2.2
  have hr' := hr
  simp only [S5.regs, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r19, r20, r24, r26, r9, r18, r22, r23, -⟩ := hr'
  have v := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, v 22 (by decide), r22, beq_iff_eq] at c1
  have hd2 : d / 2 = 0 := (w_eq_zero9 (by omega)).mp c1
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hit' : ItIs9 m m' Gi := hit.keep fun _ _ _ _ => hall _
  have hsl' := SlotsAre.same hall hsl
  obtain ⟨-, g23⟩ := bnr_regs hm' (by omega) hr h10 rfl rfl
  obtain ⟨k19, k20, k26, -⟩ := ip_regs_keep hm'
    (l := [(19, w (2 * b)), (20, w (a + b)), (26, w b)]) (by rfl) ⟨r19, r20, r26, trivial⟩
  obtain ⟨b1, b2, b3, b4⟩ := bin_step9 hrd.2.1 hbel hnb hbc hd1 hcd
  rw [hd2, Nat.add_zero] at b2 b4
  have hsl'' : SlotsAre m' (frame cfg m) (s5B m g D s ++ S5.slots m a b (binC9 Gi a c d) .ro) := hsl'
  have hE' := sE_toNat hlv hl28 hrd.1
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, a, b, binC9 Gi a c d, d, hpre, he, hst.1, hlv, hok, hsl'',
      ⟨Gs, Gi, ⟨hrd, hb0, b1, b2, b3, b4⟩, hit'⟩, k19, k20, g23, k26, trivial⟩
  · simp only [bS5, bRo5]
    rw [bSr5_of hsl hlv hl28 r19 r20 (by omega) (by omega), bE5_s5 hsl'' hlv hl28, sE_of hsl'', hE',
      rg9_of k19 (by omega), rg9_of k20 (by omega), rg9_of g23 (by omega), rg9_of k26 (by omega),
      rg9_of r9 (by omega), sl9_of hsl'' (off := 376) (v := a) (by simp [S5.slots]) (by omega)]
    have h1 : d = 1 := by omega
    subst h1
    rw [show Nat.log2 1 = 0 by decide]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7b28_0 : LeafGoal B9057.plan B9057.plan.cuts[385]! (B9057.plan.leaves addr% B9057 + 0x7b28)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hrd, hit, hb0, hv, hbel, hbc, hd1, hcd⟩, hnb, h10⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hr' := hr
  simp only [S5.regs, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r19, r20, r24, r26, r9, r18, r22, r23, -⟩ := hr'
  have v := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, v 22 (by decide), r22, bne_iff_ne, ne_eq] at c1
  have hd2 : 1 ≤ d / 2 := by
    rcases Nat.eq_zero_or_pos (d / 2) with h | h
    · exact absurd (by rw [h]) c1
    · exact h
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hit' : ItIs9 m m' Gi := hit.keep fun _ _ _ _ => hall _
  have hv' : ValIs9 m m' Gi a := hv.keep fun _ _ _ _ => hall _
  have hsl' := SlotsAre.same hall hsl
  obtain ⟨g9, g23⟩ := bnr_regs hm' (by omega) hr h10 rfl rfl
  obtain ⟨k19, k20, k24, k26, k18, -⟩ := ip_regs_keep hm'
    (l := [(19, w (2 * b)), (20, w (a + b)), (24, w (iE9 m D g)), (26, w b), (18, ptr m)]) (by rfl)
    ⟨r19, r20, r24, r26, r18, trivial⟩
  obtain ⟨b1, b2, b3, b4⟩ := bin_step9 hrd.2.1 hbel hnb hbc hd1 hcd
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, a, b, binC9 Gi a c d, d / 2, hpre, he, hst.1, hlv, hok, hsl',
      ⟨Gs, Gi, ⟨hrd, hit', hb0, hv', b1, b3, hd2, b4⟩, b2⟩, k19, k20, k24, k26, g9, k18, g23, trivial⟩
  · simp only [bS5]
    rw [bSr5_of hsl' hlv hl28 k19 k20 (by omega) (by omega), bSr5_of hsl hlv hl28 r19 r20 (by omega) (by omega),
      rg9_of g9 (by omega), rg9_of r9 (by omega)]
    have := log2_half (show 2 ≤ d by omega)
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7b28_1 : LeafGoal B9057.plan B9057.plan.cuts[385]! (B9057.plan.leaves addr% B9057 + 0x7b28)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨Gs, Gi, ⟨hrd, hit, hb0, hv, hbel, hbc, hd1, hcd⟩, hnb, h10⟩ := hP
  have hl28 := lvLen hpre
  have hEn := s5_Elen hlv hrd.1
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have hbF := hrd.2.2
  have hr' := hr
  simp only [S5.regs, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r19, r20, r24, r26, r9, r18, r22, r23, -⟩ := hr'
  have v := envF_vars cfg m mh
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, v 22 (by decide), r22, beq_iff_eq] at c1
  have hd2 : d / 2 = 0 := (w_eq_zero9 (by omega)).mp c1
  refine ⟨by simp, by dsimp only; simp only [bS5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hit' : ItIs9 m m' Gi := hit.keep fun _ _ _ _ => hall _
  have hsl' := SlotsAre.same hall hsl
  obtain ⟨-, g23⟩ := bnr_regs hm' (by omega) hr h10 rfl rfl
  obtain ⟨k19, k20, k26, -⟩ := ip_regs_keep hm'
    (l := [(19, w (2 * b)), (20, w (a + b)), (26, w b)]) (by rfl) ⟨r19, r20, r26, trivial⟩
  obtain ⟨b1, b2, b3, b4⟩ := bin_step9 hrd.2.1 hbel hnb hbc hd1 hcd
  rw [hd2, Nat.add_zero] at b2 b4
  have hsl'' : SlotsAre m' (frame cfg m) (s5B m g D s ++ S5.slots m a b (binC9 Gi a c d) .ro) := hsl'
  have hE' := sE_toNat hlv hl28 hrd.1
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, a, b, binC9 Gi a c d, d, hpre, he, hst.1, hlv, hok, hsl'',
      ⟨Gs, Gi, ⟨hrd, hb0, b1, b2, b3, b4⟩, hit'⟩, k19, k20, g23, k26, trivial⟩
  · simp only [bS5, bRo5]
    rw [bSr5_of hsl hlv hl28 r19 r20 (by omega) (by omega), bE5_s5 hsl'' hlv hl28, sE_of hsl'', hE',
      rg9_of k19 (by omega), rg9_of k20 (by omega), rg9_of g23 (by omega), rg9_of k26 (by omega),
      rg9_of r9 (by omega), sl9_of hsl'' (off := 376) (v := a) (by simp [S5.slots]) (by omega)]
    have h1 : d = 1 := by omega
    subst h1
    rw [show Nat.log2 1 = 0 by decide]
    omega

end ZesuExec.Fn.SortBlock.C9057
