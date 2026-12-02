import ZesuExec.Fn.SortBlock.C9057.QwCpy
import ZesuExec.Fn.SortBlock.C9057.QwLib

/-!
# `sort.block.block__anon_9057`: the 2-way cache branch's rotation and merge step (programme plan S28)

* `B9057+0x2d18` (`head`) → the comparator `lt(items[B.end-1], items[A.start])` → `B9057+0x2dc4`;
* `B9057+0x2dc4` (`r1`): false → the comparator `lt(items[B.start], items[A.end-1])` → `B9057+0x3314`;
  true → the inlined rotation (`rvA` `B9057+0x2e3c`, `rvB` `B9057+0x2ffc`, `rvC` `B9057+0x31a8`, each a
  `mem.reverse` loop swapping two elements per iteration, `swStep`), then `B9057+0x2cc4`; the exits
  that skip a reversal need a run of fewer than 2 elements and are infeasible (`pw_bounds`);
* `B9057+0x33c0` (`ih`) → the comparator `lt(items[b+bi+t], cache[ai])` → `B9057+0x33d4`;
* `B9057+0x33d4` (`ir`): one element copied (`elToItems`) from `B` (→ `ih`, or `fin` with `B` used
  up) or from the cache (→ `oh`, or `fin` with `A` used up).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Inv inv_first inv_last)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs revAt rev)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe pn0 pnn pfl neg)

set_option maxRecDepth 4000

/-- `x >> 1`. -/
theorem pwSrl1 {x : Nat} (hx : x < 2 ^ 64) : w x >>> ((BitVec.ofNat 64 1).toNat % 64) = w (x / 2) := by
  rw [show (BitVec.ofNat 64 1).toNat % 64 = 1 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, w, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem pwEq0 {x : Nat} (hx : x < 2 ^ 64) : (w x == 0#64) = true ↔ x = 0 := by
  simp only [beq_iff_eq]; constructor
  · intro h; have := congrArg BitVec.toNat h; simp only [w, BitVec.toNat_ofNat] at this; omega
  · rintro rfl; rfl

theorem pwNe0 {x : Nat} (hx : x < 2 ^ 64) : (w x != 0#64) = true ↔ x ≠ 0 := by
  rw [bne_iff_ne, ne_eq, ne_eq, ← beq_iff_eq, pwEq0 hx]

theorem B9057.leaf_2dc4_1 : LeafGoal B9057.plan B9057.plan.cuts[226]! (B9057.plan.leaves addr% B9057 + 0x2dc4)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨-, hj⟩, hr⟩ := pwF_iff.mp hA
  exfalso
  have hl28 := lvLen hpre
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨-, -, -, r21, r23, -⟩ := hr
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh 21 (by decide),
    envF_vars cfg m mh 23 (by decide), r21, r23, wsub (show pa m D g j ≤ pb m D g j by omega) (by omega),
    pwSrl1 (show pb m D g j - pa m D g j < 2 ^ 64 by omega), pwEq0 (show (pb m D g j - pa m D g j) / 2 < 2 ^ 64 by omega)] at hc1
  omega

theorem B9057.leaf_2dc4_2 : LeafGoal B9057.plan B9057.plan.cuts[226]! (B9057.plan.leaves addr% B9057 + 0x2dc4)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨-, hj⟩, hr⟩ := pwF_iff.mp hA
  exfalso
  have hl28 := lvLen hpre
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨-, -, -, r21, r23, -⟩ := hr
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh 21 (by decide),
    envF_vars cfg m mh 23 (by decide), r21, r23, wsub (show pa m D g j ≤ pb m D g j by omega) (by omega),
    pwSrl1 (show pb m D g j - pa m D g j < 2 ^ 64 by omega), pwEq0 (show (pb m D g j - pa m D g j) / 2 < 2 ^ 64 by omega)] at hc1
  omega

theorem B9057.leaf_2dc4_3 : LeafGoal B9057.plan B9057.plan.cuts[226]! (B9057.plan.leaves addr% B9057 + 0x2dc4)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨-, hj⟩, hr⟩ := pwF_iff.mp hA
  exfalso
  have hl28 := lvLen hpre
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨-, -, -, r21, r23, -⟩ := hr
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh 21 (by decide),
    envF_vars cfg m mh 23 (by decide), r21, r23, wsub (show pa m D g j ≤ pb m D g j by omega) (by omega),
    pwSrl1 (show pb m D g j - pa m D g j < 2 ^ 64 by omega), pwEq0 (show (pb m D g j - pa m D g j) / 2 < 2 ^ 64 by omega)] at hc1
  omega

/-! ## The reversal loops (`SSw`) -/

section
variable {m mh : Machine} {rX oX rY oY : Nat}

theorem swVars (i : Nat) : (envSw rX oX rY oY m mh).vars i = mh.reg (Fin.ofNat 32 i) := rfl

theorem swSlot {L : List (Nat × Word)} (hsl : SlotsAre mh (frame cfg m) L) {off : Nat} {v : Word}
    (hin : (off, v) ∈ L) : (Sym.init 2 off 8).eval (envSw rX oX rY oY m mh) = v :=
  C10553.init_frame (fun _ => rfl) (SlotsAre.get hsl hin)

theorem swBase0 : (envSw rX oX rY oY m mh).base 0 = mh.reg (Fin.ofNat 32 rX) - w oX := by
  simp [envSw, entryEnv, Env.base]

theorem swBase1 : (envSw rX oX rY oY m mh).base 1 = mh.reg (Fin.ofNat 32 rY) - w oY := by
  simp [envSw, entryEnv, Env.base]

end


/-- `rvA`'s end: `B` has at least 4 elements, so `(e - a - (b - a)) / 2 ≠ 0`. -/
theorem pwRvA_hB {m mh : Machine} (hA : (pwF addr% B9057 + 0x2e3c .rvA).A m mh)
    (hc1 : (((((Sym.init 2 384 8).eval (envSw 12 12 10 11 m mh) - mh.reg (Fin.ofNat 32 23)) -
      (Sym.init 2 344 8).eval (envSw 12 12 10 11 m mh)) >>> ((BitVec.ofNat 64 1).toNat % 64)) == 0#64) = true) :
    False := by
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨-, hj, -⟩, hr⟩ := pwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨-, -, -, -, r23, -⟩ := hr
  rw [swSlot hsl (off := 384) (v := w (pe m D g j)) (by simp [Pw.slots, pwS1]),
    swSlot hsl (off := 344) (v := w (pb m D g j - pa m D g j)) (by simp [Pw.slots, pwS1]), r23,
    wsub (show pa m D g j ≤ pe m D g j by omega) (by omega),
    wsub (show pb m D g j - pa m D g j ≤ pe m D g j - pa m D g j by omega) (by omega),
    pwSrl1 (by omega), pwEq0 (by omega)] at hc1
  omega

theorem B9057.leaf_2e3c_1 : LeafGoal B9057.plan B9057.plan.cuts[227]! (B9057.plan.leaves addr% B9057 + 0x2e3c)[1]! := by
  leaf_intro
  intro m mh hA hc
  exfalso
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, swVars] at hc1
  exact pwRvA_hB hA hc1

theorem B9057.leaf_2e3c_2 : LeafGoal B9057.plan B9057.plan.cuts[227]! (B9057.plan.leaves addr% B9057 + 0x2e3c)[2]! := by
  leaf_intro
  intro m mh hA hc
  exfalso
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, swVars] at hc1
  exact pwRvA_hB hA hc1

theorem B9057.leaf_2ffc_1 : LeafGoal B9057.plan B9057.plan.cuts[228]! (B9057.plan.leaves addr% B9057 + 0x2ffc)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨-, hj, -⟩, hr⟩ := pwF_iff.mp hA
  exfalso
  have hl28 := lvLen hpre
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨-, r10, -⟩ := hr
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, swVars, r10] at hc1
  rw [pwSrl1 (by omega), pwEq0 (by omega)] at hc1
  omega

/-- A pointer plus a signed offset. -/
theorem pAddInt {p : Word} {x y : Nat} {k : Int} (h : (x : Int) + k = y) :
    p + w x + BitVec.ofInt 64 k = p + w y := by
  rw [BitVec.add_assoc]; congr 1
  simp only [w]; rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add, h]

/-- The distance of two pointers into the items, plus the same offset. -/
theorem pDiff (p : Word) {x y c : Nat} (h : y ≤ x) : (p + w x + w c) - (p + w y + w c) = w (x - y) := by
  rw [add_w_add, add_w_add, show x + c = y + c + (x - y) by omega, ← add_w_add, BitVec.add_comm (p + _),
    BitVec.add_sub_cancel]

theorem pSubC (p : Word) (c : Nat) : p + w c - w c = p := BitVec.add_sub_cancel _ _

theorem pEqIff {p : Word} {X Y : Nat} (hX : X < 2 ^ 64) (hY : Y < 2 ^ 64) : p + w X = p + w Y ↔ X = Y := by
  constructor
  · intro h
    have h1 := congrArg (· - p) h
    simp only [BitVec.add_comm p, BitVec.add_sub_cancel] at h1
    have h2 := congrArg BitVec.toNat h1
    simp only [w, BitVec.toNat_ofNat] at h2; omega
  · rintro rfl; rfl

theorem pNe {p : Word} {X Y : Nat} (hX : X < 2 ^ 64) (hY : Y < 2 ^ 64) :
    (p + w X != p + w Y) = true ↔ X ≠ Y := by
  rw [bne_iff_ne, ne_eq, ne_eq, pEqIff hX hY]

theorem pBeq {p : Word} {X Y : Nat} (hX : X < 2 ^ 64) (hY : Y < 2 ^ 64) :
    (p + w X == p + w Y) = true ↔ X = Y := by
  rw [beq_iff_eq, pEqIff hX hY]

/-- Swaps left of a reversal loop: the end pointer minus the current one, by 24. -/
theorem ipDiff24 (m : Machine) {X Y c : Nat} (h : Y ≤ X) (hX : 24 * X < 2 ^ 64) :
    ((ip m X + w c) - (ip m Y + w c)).toNat / 24 = X - Y := by
  rw [ip, ip, pDiff _ (by omega : 24 * Y ≤ 24 * X)]; simp only [w, BitVec.toNat_ofNat]; omega

/-- The pair's end, read off slot 384. -/
theorem pwIS384 {m mh : Machine} {g D j : Nat} {L : List (Nat × Word)} (hsl : SlotsAre mh (frame cfg m) L)
    (hin : (384, w (pe m D g j)) ∈ L) (hl : len m < 2 ^ 28) (hel : pe m D g j ≤ len m) :
    iS 384 m mh = pe m D g j := by
  unfold iS
  rw [MergeInPlace.u64_frame (SlotsAre.get hsl hin)]
  exact C10553.w_toNat (by omega)

theorem pmk_add {m : Machine} {k n : Nat} (hk : k ≤ 2 ^ 64) (h : k ≤ n) : pmk m k + w n = ptr m + w (n - k) := by
  rw [pmk, add_w_add]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [w, BitVec.toNat_ofNat]; omega

theorem pw_congr {p : Word} {X Y : Nat} (h : X = Y) : p + w X = p + w Y := by rw [h]

/-! ## `B9057+0x2dc4`, `lt(B.last, A.first)` true: the rotation starts (`rvA`, `t = 0`) -/

theorem B9057.leaf_2dc4_4 : LeafGoal B9057.plan B9057.plan.cuts[226]! (B9057.plan.leaves addr% B9057 + 0x2dc4)[4]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨⟨Gc, hinv, hs, h10⟩, hj⟩, hr⟩ := pwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨r9, r18, r19, r21, r23, r27, -⟩ := hr
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s224 : (Sym.init 0 224 8).eval (envF cfg m mh) = pmk m 12 :=
    lvSlot hsl (by simp [Pw.slots, pwS1, pwS0, lvBase])
  have s240 : (Sym.init 0 240 8).eval (envF cfg m mh) = ptr m + w 11 :=
    lvSlot hsl (by simp [Pw.slots, pwS1, pwS0, lvBase])
  have s360 : (Sym.init 0 360 8).eval (envF cfg m mh) = w (24 * pa m D g j) := lvSlot hsl (by simp [Pw.slots])
  have hS := pwSlS (L := [(368, _), (376, _), (384, _), (360, _)]) (by simpa [Pw.slots, pwS1] using hsl) hlv hl28
  have hpe := pwIS384 hsl (by simp [Pw.slots, pwS1]) hl28 p3
  have eba : (Sym.bin .sub (.var 21) (.var 23)).eval (envF cfg m mh) = w (pb m D g j - pa m D g j) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 21 (by decide), v 23 (by decide), r21, r23]
    exact wsub (by omega) (by omega)
  refine ⟨by simp, by dsimp only; unfold bIn bPw; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hik⟩ := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hk := lvSlotsKeep hm' (by decide) (by rfl) hsl
  have f344 := lvU64Val hm' (by decide) (off := 344) rfl (by decide) eba
  have f352 := lvU64Val hm' (by decide) (off := 352) rfl (by decide)
    ((Sym.eval_var _ _).trans ((v 18 (by decide)).trans r18))
  have hsl' : SlotsAre m' (frame cfg m) (Pw.slots m g D j .rvA) := by
    simp only [Pw.slots]
    exact SlotsAre.append (SlotsAre.left (L := pwS1 m g D j) hk)
      ⟨f344, f352, SlotsAre.get hk (by simp [Pw.slots]), trivial⟩
  have g10 : m'.reg (Fin.ofNat 32 10) = ip m (pa m D g j + 0) + w 11 := by
    rw [Rotate.reg_at hm' 10]
    show (Sym.bin .add (.init 0 240 8) (.init 0 360 8)).eval _ = _
    simp only [Sym.eval_bin, BinOp.eval, s240, s360, ip, add_w_add]
    exact pw_congr (by omega)
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (pb m D g j - 1 - 0) + w 12 := by
    rw [Rotate.reg_at hm' 12]
    show (Sym.bin .add (.init 0 224 8) (.bin .sub (.bin .sll (.var 21) (.lit 5)) (.bin .sll (.var 21) (.lit 3)))).eval _ = _
    rw [w24v s224 r21 (by decide) (by omega), pmk_add (by decide) (by omega), ip, add_w_add]
    exact pw_congr (by omega)
  have g13 : m'.reg (Fin.ofNat 32 13) = ip m (pa m D g j + (pb m D g j - pa m D g j) / 2) + w 11 := by
    rw [Rotate.reg_at hm' 13]
    show (Sym.bin .add (.bin .add (.init 0 240 8) (.init 0 360 8)) (.bin .sub
      (.bin .sll (.bin .srl (.bin .sub (.var 21) (.var 23)) (.lit 1)) (.lit 5))
      (.bin .sll (.bin .srl (.bin .sub (.var 21) (.var 23)) (.lit 1)) (.lit 3)))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_lit, Sym.eval_var, BinOp.eval, v 21 (by decide), v 23 (by decide), r21, r23,
      s240, s360]
    rw [wsub (by omega) (by omega), pwSrl1 (by omega), w24 _ (by omega), add_w_add, add_w_add, ip, add_w_add]
    exact pw_congr (by omega)
  have g21 := (Rotate.reg_at hm' 21).trans r21
  have g23 := (Rotate.reg_at hm' 23).trans r23
  exit_intro
  all_goals dsimp only
  · exact he
  · refine pwF_iff.mpr ⟨g, D, j, ai, bi, 0, hpre, he, hcom', hlv, h512, hsl',
      ⟨⟨Gc, hinv, by rw [Rotate.revAt_zero]; exact hs.keep hik, hlt⟩, hj, by omega⟩, ?_⟩
    simp only [Pw.regs, RegsAre]
    exact ⟨g10, g12, g13, g21, g23, trivial⟩
  · have hS' := pwSlS (L := [(368, _), (376, _), (384, _), (344, _), (352, _), (360, _)])
      (by simpa [Pw.slots, pwS1] using hsl') hlv hl28
    have hpe' := pwIS384 hsl' (by simp [Pw.slots, pwS1]) hl28 p3
    have hw := ipDiff24 m (c := 11) (show pa m D g j + 0 ≤ pa m D g j + (pb m D g j - pa m D g j) / 2 by omega)
      (by omega)
    unfold bIn bPw wR; dsimp only
    rw [hS, hS', hpe, hpe', pwR (m := m) g23 (by omega), pwR (m := m) r23 (by omega), g13, g10, hw]
    omega


theorem B9057.leaf_2e3c_0 : LeafGoal B9057.plan B9057.plan.cuts[227]! (B9057.plan.leaves addr% B9057 + 0x2e3c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨⟨Gc, hinv, hs, hlt⟩, hj, ht⟩, hr⟩ := pwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨r10, r12, r13, r21, r23, -⟩ := hr
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_ptr, swVars, swBase1, r10, r13] at hc0
  rw [pSubC, ip, pAddInt (y := 24 * (pa m D g j + t) + 35) (by omega), ip, add_w_add,
    pNe (by omega) (by omega)] at hc0
  have hS := pwSlS (L := [(368, _), (376, _), (384, _), (344, _), (352, _), (360, _)])
    (by simpa [Pw.slots, pwS1] using hsl) hlv hl28
  have hpe := pwIS384 hsl (by simp [Pw.slots, pwS1]) hl28 p3
  have hw := ipDiff24 m (c := 11) (show pa m D g j + t ≤ pa m D g j + (pb m D g j - pa m D g j) / 2 by omega)
    (by omega)
  refine ⟨by simp, by dsimp only; unfold bIn bPw; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := pb m D g j - 1 - t) (y := pa m D g j + t) (by rw [r12]; exact pSubC _ _)
    (by rw [r10]; exact pSubC _ _) (by omega) (by omega) (by omega) hs
  rw [swG_revAt Gc (by omega) (.inr ⟨by omega, by omega⟩)] at hs'
  have hsl' := slots_frame hfk (by simp [Pw.slots, pwS1, pwS0, lvBase]) hsl
  have g10 : m'.reg (Fin.ofNat 32 10) = ip m (pa m D g j + (t + 1)) + w 11 := by
    rw [Rotate.reg_at hm' 10]; show (Sym.ptr 1 35).eval _ = _
    rw [Sym.eval_ptr, swBase1, r10, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (pb m D g j - 1 - (t + 1)) + w 12 := by
    rw [Rotate.reg_at hm' 12]; show (Sym.ptr 0 (-12)).eval _ = _
    rw [Sym.eval_ptr, swBase0, r12, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have g13 := (Rotate.reg_at hm' 13).trans r13
  have g23 := (Rotate.reg_at hm' 23).trans r23
  exit_intro
  all_goals dsimp only
  · exact he
  · refine pwF_iff.mpr ⟨g, D, j, ai, bi, t + 1, hpre, he, hcom', hlv, h512, hsl',
      ⟨⟨Gc, hinv, hs', hlt⟩, hj, by omega⟩, ?_⟩
    simp only [Pw.regs, RegsAre]
    exact ⟨g10, g12, g13, (Rotate.reg_at hm' 21).trans r21, g23, trivial⟩
  · have hS' := pwSlS (L := [(368, _), (376, _), (384, _), (344, _), (352, _), (360, _)])
      (by simpa [Pw.slots, pwS1] using hsl') hlv hl28
    have hpe' := pwIS384 hsl' (by simp [Pw.slots, pwS1]) hl28 p3
    have hw' := ipDiff24 m (c := 11) (show pa m D g j + (t + 1) ≤ pa m D g j + (pb m D g j - pa m D g j) / 2 by omega)
      (by omega)
    unfold bIn bPw wR; dsimp only
    rw [hS, hS', hpe, hpe', pwR (m := m) g23 (by omega), pwR (m := m) r23 (by omega), g13, g10, r13, r10, hw, hw']
    omega

theorem B9057.leaf_2ffc_0 : LeafGoal B9057.plan B9057.plan.cuts[228]! (B9057.plan.leaves addr% B9057 + 0x2ffc)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨⟨Gc, hinv, hs, hlt⟩, hj, ht⟩, hr⟩ := pwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨r1, r10, r11, r12, r13, -⟩ := hr
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_ptr, swVars, swBase1, r12, r13] at hc0
  rw [pSubC, ip, pAddInt (y := 24 * (pb m D g j + t) + 35) (by omega), ip, add_w_add,
    pNe (by omega) (by omega)] at hc0
  have hS := pwSlS (L := [(352, _), (360, _), (368, _), (376, _)]) (by simpa [Pw.slots] using hsl) hlv hl28
  have hw := ipDiff24 m (c := 11) (show pb m D g j + t ≤ pb m D g j + (pe m D g j - pb m D g j) / 2 by omega)
    (by omega)
  refine ⟨by simp, by dsimp only; unfold bIn bPw; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := pe m D g j - 1 - t) (y := pb m D g j + t) (by rw [r11]; exact pSubC _ _)
    (by rw [r12]; exact pSubC _ _) (by omega) (by omega) (by omega) hs
  rw [swG_revAt _ (by omega) (.inr ⟨by omega, by omega⟩)] at hs'
  have hsl' := slots_frame hfk (by simp [Pw.slots, pwS0, lvBase]) hsl
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (pb m D g j + (t + 1)) + w 11 := by
    rw [Rotate.reg_at hm' 12]; show (Sym.ptr 1 35).eval _ = _
    rw [Sym.eval_ptr, swBase1, r12, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (pe m D g j - 1 - (t + 1)) + w 12 := by
    rw [Rotate.reg_at hm' 11]; show (Sym.ptr 0 (-12)).eval _ = _
    rw [Sym.eval_ptr, swBase0, r11, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have g1 := (Rotate.reg_at hm' 1).trans r1
  have g10 := (Rotate.reg_at hm' 10).trans r10
  have g13 := (Rotate.reg_at hm' 13).trans r13
  exit_intro
  all_goals dsimp only
  · exact he
  · refine pwF_iff.mpr ⟨g, D, j, ai, bi, t + 1, hpre, he, hcom', hlv, h512, hsl',
      ⟨⟨Gc, hinv, hs', hlt⟩, hj, by omega⟩, ?_⟩
    simp only [Pw.regs, RegsAre]
    exact ⟨g1, g10, g11, g12, g13, trivial⟩
  · have hS' := pwSlS (L := [(352, _), (360, _), (368, _), (376, _)]) (by simpa [Pw.slots] using hsl') hlv hl28
    have hw' := ipDiff24 m (c := 11) (show pb m D g j + (t + 1) ≤ pb m D g j + (pe m D g j - pb m D g j) / 2 by omega)
      (by omega)
    unfold bIn bPw wR iR; dsimp only
    have g10' : m'.reg 10 = w (pe m D g j - pa m D g j) := g10
    have r10' : mh.reg 10 = w (pe m D g j - pa m D g j) := r10
    rw [hS, hS', g1, r1, g13, g12, g10', r10', r13, r12, hw, hw', C10553.w_toNat (by omega), C10553.w_toNat (by omega)]
    omega

theorem B9057.leaf_31a8_0 : LeafGoal B9057.plan B9057.plan.cuts[229]! (B9057.plan.leaves addr% B9057 + 0x31a8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨⟨Gc, hinv, hs, hlt⟩, hj, ht⟩, hr⟩ := pwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨r1, r10, r11, r25, r27, -⟩ := hr
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_ptr, swVars, swBase1, r10, r11] at hc0
  rw [pSubC, ip, pAddInt (y := 24 * (pa m D g j + t) + 35) (by omega), ip, add_w_add,
    pNe (by omega) (by omega)] at hc0
  have hS := pwSlS (L := [(368, _), (376, _)]) (by simpa [Pw.slots] using hsl) hlv hl28
  have hw := ipDiff24 m (c := 11) (show pa m D g j + t ≤ pa m D g j + (pe m D g j - pa m D g j) / 2 by omega)
    (by omega)
  refine ⟨by simp, by dsimp only; unfold bIn bPw; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := pe m D g j - 1 - t) (y := pa m D g j + t) (by rw [r25]; exact pSubC _ _)
    (by rw [r10]; exact pSubC _ _) (by omega) (by omega) (by omega) hs
  rw [swG_revAt _ (by omega) (.inr ⟨by omega, by omega⟩)] at hs'
  have hsl' := slots_frame hfk (by simp [Pw.slots, pwS0, lvBase]) hsl
  have g10 : m'.reg (Fin.ofNat 32 10) = ip m (pa m D g j + (t + 1)) + w 11 := by
    rw [Rotate.reg_at hm' 10]; show (Sym.ptr 1 35).eval _ = _
    rw [Sym.eval_ptr, swBase1, r10, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have g25 : m'.reg (Fin.ofNat 32 25) = ip m (pe m D g j - 1 - (t + 1)) + w 12 := by
    rw [Rotate.reg_at hm' 25]; show (Sym.ptr 0 (-12)).eval _ = _
    rw [Sym.eval_ptr, swBase0, r25, pSubC, ip, ip, add_w_add]; exact pAddInt (by omega)
  have g1 := (Rotate.reg_at hm' 1).trans r1
  have g11 := (Rotate.reg_at hm' 11).trans r11
  exit_intro
  all_goals dsimp only
  · exact he
  · refine pwF_iff.mpr ⟨g, D, j, ai, bi, t + 1, hpre, he, hcom', hlv, h512, hsl',
      ⟨⟨Gc, hinv, hs', hlt⟩, hj, by omega⟩, ?_⟩
    simp only [Pw.regs, RegsAre]
    exact ⟨g1, g10, g11, g25, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · have hS' := pwSlS (L := [(368, _), (376, _)]) (by simpa [Pw.slots] using hsl') hlv hl28
    have hw' := ipDiff24 m (c := 11) (show pa m D g j + (t + 1) ≤ pa m D g j + (pe m D g j - pa m D g j) / 2 by omega)
      (by omega)
    unfold bIn bPw wR iR; dsimp only
    rw [hS, hS', g1, r1, g11, g10, r11, r10, hw, hw', C10553.w_toNat (by omega)]
    omega

/-! ## The reversals' ends -/

theorem slotsSub {mh : Machine} {f : Word} {L : List (Nat × Word)} (h : SlotsAre mh f L) :
    ∀ {L' : List (Nat × Word)}, (∀ p ∈ L', p ∈ L) → SlotsAre mh f L'
  | [], _ => trivial
  | (_, _) :: _, hs => ⟨SlotsAre.get h (hs _ List.mem_cons_self),
      slotsSub h fun p hp => hs p (List.mem_cons_of_mem _ hp)⟩

/-- The three reversals of the inlined `mem.rotate` are 10553's rotation `rotG`. -/
theorem pwRot3 (G : Nat → Nat → Byte) {a b e : Nat} (hab : a ≤ b) (hbe : b ≤ e) :
    rev a (e - a) (rev b (e - b) (rev a (b - a) G)) = C10553.rotG G a b e := by
  funext x o
  by_cases hx : a ≤ x ∧ x < e
  · have hm : (x - a + (b - a)) % (e - a) =
        if x - a + (b - a) < e - a then x - a + (b - a) else x - a + (b - a) - (e - a) := by
      split
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [rev, C10553.rotG, if_pos hx, hm]
    repeat' split
    all_goals first | omega | exact congrArg (fun y => G y o) (by omega)
  · simp only [rev, C10553.rotG, if_neg hx]
    repeat' split
    all_goals first | omega | rfl

theorem B9057.leaf_2e3c_3 : LeafGoal B9057.plan B9057.plan.cuts[227]! (B9057.plan.leaves addr% B9057 + 0x2e3c)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨⟨Gc, hinv, hs, hlt⟩, hj, ht⟩, hr⟩ := pwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨r10, r12, r13, r21, r23, -⟩ := hr
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_ptr, swVars, swBase1, r10, r13] at hc0
  rw [pSubC, ip, pAddInt (y := 24 * (pa m D g j + t) + 35) (by omega), ip, add_w_add,
    pBeq (by omega) (by omega)] at hc0
  have s384 : (Sym.init 2 384 8).eval (envSw 12 12 10 11 m mh) = w (pe m D g j) :=
    swSlot hsl (by simp [Pw.slots, pwS1])
  have s344 : (Sym.init 2 344 8).eval (envSw 12 12 10 11 m mh) = w (pb m D g j - pa m D g j) :=
    swSlot hsl (by simp [Pw.slots, pwS1])
  have s352 : (Sym.init 2 352 8).eval (envSw 12 12 10 11 m mh) = w (24 * pe m D g j) :=
    swSlot hsl (by simp [Pw.slots, pwS1])
  have s224 : (Sym.init 2 224 8).eval (envSw 12 12 10 11 m mh) = pmk m 12 :=
    swSlot hsl (by simp [Pw.slots, pwS1, pwS0, lvBase])
  have s240 : (Sym.init 2 240 8).eval (envSw 12 12 10 11 m mh) = ptr m + w 11 :=
    swSlot hsl (by simp [Pw.slots, pwS1, pwS0, lvBase])
  have hS := pwSlS (L := [(368, _), (376, _), (384, _), (344, _), (352, _), (360, _)])
    (by simpa [Pw.slots, pwS1] using hsl) hlv hl28
  have hpe := pwIS384 hsl (by simp [Pw.slots, pwS1]) hl28 p3
  have hw := ipDiff24 m (c := 11) (show pa m D g j + t ≤ pa m D g j + (pb m D g j - pa m D g j) / 2 by omega)
    (by omega)
  refine ⟨by simp, by dsimp only; unfold bIn bPw; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := pb m D g j - 1 - t) (y := pa m D g j + t) (by rw [r12]; exact pSubC _ _)
    (by rw [r10]; exact pSubC _ _) (by omega) (by omega) (by omega) hs
  rw [swG_revAt Gc (by omega) (.inr ⟨by omega, by omega⟩),
    show t + 1 = (pb m D g j - pa m D g j) / 2 by omega, Rotate.revAt_full] at hs'
  have h0 := slots_frame hfk (by simp [Pw.slots, pwS1, pwS0, lvBase]) hsl
  have hsl' : SlotsAre m' (frame cfg m) (Pw.slots m g D j .rvB) := by
    simp only [Pw.slots]
    exact SlotsAre.append (SlotsAre.left (L := pwS0 m g D)
      (L' := [(368, _), (376, _), (384, _), (344, _), (352, _), (360, _)]) (by simpa [Pw.slots, pwS1] using h0))
      ⟨SlotsAre.get h0 (by simp [Pw.slots]), SlotsAre.get h0 (by simp [Pw.slots]),
        SlotsAre.get h0 (by simp [Pw.slots, pwS1]), SlotsAre.get h0 (by simp [Pw.slots, pwS1]), trivial⟩
  have g1 : m'.reg (Fin.ofNat 32 1) = w (pe m D g j) := (Rotate.reg_at hm' 1).trans s384
  have g10 : m'.reg (Fin.ofNat 32 10) = w (pe m D g j - pa m D g j) := by
    rw [Rotate.reg_at hm' 10]; show (Sym.bin .sub (.init 2 384 8) (.var 23)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, swVars, s384, r23]; exact wsub (by omega) (by omega)
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (pe m D g j - 1 - 0) + w 12 := by
    rw [Rotate.reg_at hm' 11]; show (Sym.bin .add (.init 2 224 8) (.init 2 352 8)).eval _ = _
    simp only [Sym.eval_bin, BinOp.eval, s224, s352]
    rw [pmk_add (by decide) (by omega), ip, add_w_add]; exact pw_congr (by omega)
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (pb m D g j + 0) + w 11 := by
    rw [Rotate.reg_at hm' 12]
    show (Sym.bin .add (.init 2 240 8) (.bin .sub (.bin .sll (.var 21) (.lit 5)) (.bin .sll (.var 21) (.lit 3)))).eval _ = _
    rw [w24_add s240 (by rw [Sym.eval_var, swVars]; exact r21) (by omega), add_w_add, ip, add_w_add]
    exact pw_congr (by omega)
  have g13 : m'.reg (Fin.ofNat 32 13) = ip m (pb m D g j + (pe m D g j - pb m D g j) / 2) + w 11 := by
    rw [Rotate.reg_at hm' 13]
    show (Sym.bin .add (.bin .add (.init 2 240 8) (.bin .sub (.bin .sll (.var 21) (.lit 5))
      (.bin .sll (.var 21) (.lit 3)))) (.bin .sub
      (.bin .sll (.bin .srl (.bin .sub (.bin .sub (.init 2 384 8) (.var 23)) (.init 2 344 8)) (.lit 1)) (.lit 5))
      (.bin .sll (.bin .srl (.bin .sub (.bin .sub (.init 2 384 8) (.var 23)) (.init 2 344 8)) (.lit 1))
        (.lit 3)))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_lit, Sym.eval_var, BinOp.eval, swVars, r21, r23, s240, s384, s344]
    rw [wsub (show pa m D g j ≤ pe m D g j by omega) (by omega),
      wsub (show pb m D g j - pa m D g j ≤ pe m D g j - pa m D g j by omega) (by omega), pwSrl1 (by omega),
      w24 _ (by omega), w24 _ (by omega), add_w_add, add_w_add, ip, add_w_add]
    exact pw_congr (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine pwF_iff.mpr ⟨g, D, j, ai, bi, 0, hpre, he, hcom', hlv, h512, hsl',
      ⟨⟨Gc, hinv, by dsimp only; rw [Rotate.revAt_zero]; exact hs', hlt⟩, hj, by omega⟩, ?_⟩
    simp only [Pw.regs, RegsAre]
    exact ⟨g1, g10, g11, g12, g13, trivial⟩
  · have hS' := pwSlS (L := [(352, _), (360, _), (368, _), (376, _)]) (by simpa [Pw.slots] using hsl') hlv hl28
    have hw' := ipDiff24 m (c := 11) (show pb m D g j + 0 ≤ pb m D g j + (pe m D g j - pb m D g j) / 2 by omega)
      (by omega)
    have g10' : m'.reg 10 = w (pe m D g j - pa m D g j) := g10
    unfold bIn bPw wR iR; dsimp only
    rw [hS, hS', hpe, g1, g10', g13, g12, r13, r10, hw, hw', r23,
      C10553.w_toNat (x := pe m D g j) (by omega), C10553.w_toNat (x := pe m D g j - pa m D g j) (by omega),
      C10553.w_toNat (x := pa m D g j) (by omega)]
    omega

theorem B9057.leaf_2ffc_2 : LeafGoal B9057.plan B9057.plan.cuts[228]! (B9057.plan.leaves addr% B9057 + 0x2ffc)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨⟨Gc, hinv, hs, hlt⟩, hj, ht⟩, hr⟩ := pwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨r1, r10, r11, r12, r13, -⟩ := hr
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_ptr, swVars, swBase1, r12, r13] at hc0
  rw [pSubC, ip, pAddInt (y := 24 * (pb m D g j + t) + 35) (by omega), ip, add_w_add,
    pBeq (by omega) (by omega)] at hc0
  have s352 : (Sym.init 2 352 8).eval (envSw 11 12 12 11 m mh) = w (24 * pe m D g j) :=
    swSlot hsl (by simp [Pw.slots])
  have s360 : (Sym.init 2 360 8).eval (envSw 11 12 12 11 m mh) = w (24 * pa m D g j) :=
    swSlot hsl (by simp [Pw.slots])
  have s224 : (Sym.init 2 224 8).eval (envSw 11 12 12 11 m mh) = pmk m 12 :=
    swSlot hsl (by simp [Pw.slots, pwS0, lvBase])
  have s240 : (Sym.init 2 240 8).eval (envSw 11 12 12 11 m mh) = ptr m + w 11 :=
    swSlot hsl (by simp [Pw.slots, pwS0, lvBase])
  have s248 : (Sym.init 2 248 8).eval (envSw 11 12 12 11 m mh) = ptr m :=
    swSlot hsl (by simp [Pw.slots, pwS0, lvBase])
  have hS := pwSlS (L := [(352, _), (360, _), (368, _), (376, _)]) (by simpa [Pw.slots] using hsl) hlv hl28
  have hw := ipDiff24 m (c := 11) (show pb m D g j + t ≤ pb m D g j + (pe m D g j - pb m D g j) / 2 by omega)
    (by omega)
  refine ⟨by simp, by dsimp only; unfold bIn bPw; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := pe m D g j - 1 - t) (y := pb m D g j + t) (by rw [r11]; exact pSubC _ _)
    (by rw [r12]; exact pSubC _ _) (by omega) (by omega) (by omega) hs
  rw [swG_revAt _ (by omega) (.inr ⟨by omega, by omega⟩),
    show t + 1 = (pe m D g j - pb m D g j) / 2 by omega, Rotate.revAt_full] at hs'
  have h0 := slots_frame hfk (by simp [Pw.slots, pwS0, lvBase]) hsl
  have hsl' : SlotsAre m' (frame cfg m) (Pw.slots m g D j .rvC) := by
    simp only [Pw.slots]
    exact SlotsAre.append (SlotsAre.left (L := pwS0 m g D) (L' := [(352, _), (360, _), (368, _), (376, _)])
      (by simpa [Pw.slots] using h0))
      ⟨SlotsAre.get h0 (by simp [Pw.slots]), SlotsAre.get h0 (by simp [Pw.slots]), trivial⟩
  have g1 := (Rotate.reg_at hm' 1).trans r1
  have g10 : m'.reg (Fin.ofNat 32 10) = ip m (pa m D g j + 0) + w 11 := by
    rw [Rotate.reg_at hm' 10]; show (Sym.bin .add (.init 2 240 8) (.init 2 360 8)).eval _ = _
    simp only [Sym.eval_bin, BinOp.eval, s240, s360, ip, add_w_add]
    exact pw_congr (by omega)
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (pa m D g j + (pe m D g j - pa m D g j) / 2) + w 11 := by
    rw [Rotate.reg_at hm' 11]
    show (Sym.bin .add (.bin .add (.init 2 240 8) (.init 2 360 8)) (.bin .sub
      (.bin .sll (.bin .srl (.var 10) (.lit 1)) (.lit 5))
      (.bin .sll (.bin .srl (.var 10) (.lit 1)) (.lit 3)))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_lit, Sym.eval_var, BinOp.eval, swVars, r10, s240, s360]
    rw [pwSrl1 (by omega), w24 _ (by omega), add_w_add, add_w_add, ip, add_w_add]
    exact pw_congr (by omega)
  have g25 : m'.reg (Fin.ofNat 32 25) = ip m (pe m D g j - 1 - 0) + w 12 := by
    rw [Rotate.reg_at hm' 25]; show (Sym.bin .add (.init 2 224 8) (.init 2 352 8)).eval _ = _
    simp only [Sym.eval_bin, BinOp.eval, s224, s352]
    rw [pmk_add (by decide) (by omega), ip, add_w_add]; exact pw_congr (by omega)
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := (Rotate.reg_at hm' 27).trans s248
  exit_intro
  all_goals dsimp only
  · exact he
  · refine pwF_iff.mpr ⟨g, D, j, ai, bi, 0, hpre, he, hcom', hlv, h512, hsl',
      ⟨⟨Gc, hinv, by dsimp only; rw [Rotate.revAt_zero]; exact hs', hlt⟩, hj, by omega⟩, ?_⟩
    simp only [Pw.regs, RegsAre]
    exact ⟨g1, g10, g11, g25, g27, trivial⟩
  · have hS' := pwSlS (L := [(368, _), (376, _)]) (by simpa [Pw.slots] using hsl') hlv hl28
    have hw' := ipDiff24 m (c := 11) (show pa m D g j + 0 ≤ pa m D g j + (pe m D g j - pa m D g j) / 2 by omega)
      (by omega)
    have r10' : mh.reg 10 = w (pe m D g j - pa m D g j) := r10
    unfold bIn bPw wR iR; dsimp only
    rw [hS, hS', g1, r1, g11, g10, r13, r12, r10', hw, hw', C10553.w_toNat (by omega), C10553.w_toNat (by omega)]
    omega

theorem B9057.leaf_31a8_1 : LeafGoal B9057.plan B9057.plan.cuts[229]! (B9057.plan.leaves addr% B9057 + 0x31a8)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨⟨Gc, hinv, hs, hlt⟩, hj, ht⟩, hr⟩ := pwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  have hj2 := (C10553.pair_bounds hlv hj).2.2.2
  have hR : len m % D < D := Nat.mod_lt _ hlv.1
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨r1, r10, r11, r25, r27, -⟩ := hr
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_ptr, swVars, swBase1, r10, r11] at hc0
  rw [pSubC, ip, pAddInt (y := 24 * (pa m D g j + t) + 35) (by omega), ip, add_w_add,
    pBeq (by omega) (by omega)] at hc0
  have hS := pwSlS (L := [(368, _), (376, _)]) (by simpa [Pw.slots] using hsl) hlv hl28
  refine ⟨by simp, by dsimp only; unfold bIn bPw; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := swStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    (x := pe m D g j - 1 - t) (y := pa m D g j + t) (by rw [r25]; exact pSubC _ _)
    (by rw [r10]; exact pSubC _ _) (by omega) (by omega) (by omega) hs
  rw [swG_revAt _ (by omega) (.inr ⟨by omega, by omega⟩),
    show t + 1 = (pe m D g j - pa m D g j) / 2 by omega, Rotate.revAt_full, pwRot3 Gc (by omega) (by omega)] at hs'
  have hsl' := slots_frame hfk (by simp [Pw.slots, pwS0, lvBase]) hsl
  have g1 := (Rotate.reg_at hm' 1).trans r1
  exit_intro
  all_goals dsimp only
  · exact he
  · refine pwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, he, hcom', hlv, h512, hsl',
      ⟨⟨_, ?_, hs'⟩, hj⟩, ?_⟩
    · obtain ⟨hA', hB'⟩ := pinv_pair hinv hj2
      refine pinv_step hR hinv hj2 (fun x o hx => ?_) ?_
      · have hx' : x < pa m D g j ∨ pe m D g j ≤ x := hx
        have : ¬ (pa m D g j ≤ x ∧ x < pe m D g j) := by omega
        simp only [C10553.rotG, this, if_false]
      · rw [lvRows_two Gc hR]
        have e2 : lvRows cfg.E (C10553.rotG Gc (pa m D g j) (pb m D g j) (pe m D g j)) (len m / D) (len m % D) D
            (2 * g) j = rowsAt cfg.E (C10553.rotG Gc (pa m D g j) (pb m D g j) (pe m D g j)) (pa m D g j)
            (pe m D g j - pa m D g j) := by
          simp only [lvRows, lv_two, C10553.pa, C10553.pe, show 2 * (j + 1) = 2 * j + 2 by omega]
        rw [e2, C10553.rowsAt_rotG Gc (by omega) (by omega)]
        have eA : lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j) =
            rowsAt cfg.E Gc (pa m D g j) (pb m D g j - pa m D g j) := rfl
        have eB : lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j + 1) =
            rowsAt cfg.E Gc (pb m D g j) (pe m D g j - pb m D g j) := by
          simp only [lvRows, C10553.pb, C10553.pe, show 2 * j + 1 + 1 = 2 * j + 2 by omega]
        rw [eA] at hA' ⊢
        rw [eB] at hB' ⊢
        refine pair_rot hA' hB' ?_
        obtain ⟨a, ha⟩ : ∃ a, pb m D g j - pa m D g j = a + 1 := ⟨pb m D g j - pa m D g j - 1, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b, pe m D g j - pb m D g j = b + 1 := ⟨pe m D g j - pb m D g j - 1, by omega⟩
        rw [ha, C10553.rowsAt_cons] at hA' ⊢
        rw [hb, C10553.rowsAt_snoc] at hB' ⊢
        rw [show pb m D g j + b = pe m D g j - 1 by omega] at hB' ⊢
        exact pair_rot_all hA' hB' hlt
    · simp only [Pw.regs, RegsAre]
      exact ⟨g1, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · have hS' := pwSlS (L := [(368, _), (376, _)]) (by simpa [Pw.slots] using hsl') hlv hl28
    unfold bIn bPw wR iR; dsimp only
    rw [hS, hS', g1, r1, C10553.w_toNat (by omega)]
    omega

/-! ## The comparator calls -/

theorem ip_ne {m : Machine} {x y : Nat} (hx : 24 * x < 2 ^ 64) (hy : 24 * y < 2 ^ 64) (h : x ≠ y) :
    ip m x ≠ ip m y := fun e => h (by have := (pEqIff hx hy).mp e; omega)

/-- The cache's first `n` elements extended to a `CacheIs` (every cache byte is present). -/
theorem pwCacheExt {m mh : Machine} (h : Pre cfg m) (hc : Common cfg m mh) {n : Nat} {F : Nat → Nat → Byte}
    (hF : SliceIs cfg.E n (cbase m) mh F) :
    ∃ Ch, CacheIs m mh Ch ∧ ∀ e < n, row cfg.E Ch e = row cfg.E F e := by
  refine ⟨fun e o => (mh.mem (cbase m + w (cfg.E * e + o))).getD 0, fun e he o ho => ?_, fun e he => ?_⟩
  · have hp : (mh.mem (cbase m + w (cfg.E * e + o))).isSome := by
      rw [cbase, add_w_add, frame_eq_low h (by simp only [cfg_fs, cfgE] at *; omega)]
      exact hc.2.2.2.2.1 _ (by simp only [cfg_fs, cfg_stack, cfgE] at *; omega)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hp
    simp only [hb, Option.getD_some]
  · unfold row
    apply List.map_congr_left
    intro o ho
    simp only [List.mem_range] at ho
    show (mh.mem (cbase m + w (cfg.E * e + o))).getD 0 = F e o
    rw [show cbase m + w (cfg.E * e + o) = cbase m + BitVec.ofNat 64 (cfg.E * e + o) from rfl, hF e he o ho]
    rfl

theorem B9057.leaf_2dc4_0 : LeafGoal B9057.plan B9057.plan.cuts[226]! (B9057.plan.leaves addr% B9057 + 0x2dc4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨⟨Gc, hinv, hs, h10⟩, hj⟩, hr⟩ := pwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  have hr' := hr
  simp only [Pw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r21, r23, r27, -⟩ := hr'
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hS := pwSlS (L := [(368, _), (376, _), (384, _), (360, _)]) (by simpa [Pw.slots, pwS1] using hsl) hlv hl28
  have hpe := pwIS384 hsl (by simp [Pw.slots, pwS1]) hl28 p3
  refine ⟨by simp, by dsimp only; unfold bIn bPw; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep fun _ _ _ _ => hall _
  have hk := qRegsRun hm' (by rfl) hr
  have g1 : m'.reg 1 = w addr% B9057 + 0x3314 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = ip m (pb m D g j) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, Rotate.reg_at hm' 10]
    exact w24v ((envF_vars cfg m mh 27 (by decide)).trans r27) r21 (by decide) (by omega)
  have g11 : m'.reg 11 = ip m (pb m D g j - 1) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, Rotate.reg_at hm' 11]
    refine (w24v (b := .var 9) ((envF_vars cfg m mh 9 (by decide)).trans r9) r21 (by decide) (by omega)).trans ?_
    rw [pmk_add (by decide) (by omega)]
    exact pw_congr (by omega)
  have E1 : EAt m m' (m'.reg 10) Gc (pb m D g j) := .inl ⟨hs', by omega, g10⟩
  have E0 : EAt m m' (m'.reg 11) Gc (pb m D g j - 1) := .inl ⟨hs', by omega, g11⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callE_pre hpre hcom' E1 E0 (by rw [g10, g11]; exact ip_ne (by omega) (by omega) (by omega))
      (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', h10'', hpc'', hcs, hfk, hik⟩ := callE_post hpre hcom' E1 E0 hpost
  all_goals have hsl'' := slots_frame hfk (by simp [Pw.slots, pwS1, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsSaved hcs (by simp [Pw.regs]) hk
  · rw [hpc'', g1]; decide
  · refine pwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, by rw [hpc'', g1]; decide, hcom'', hlv, h512,
      SlotsAre.left (L := pwS1 m g D j) (L' := [(360, _)]) (by simpa [Pw.slots] using hsl''),
      ⟨⟨Gc, hinv, hs'.keep hik, hlt, h10''⟩, hj⟩, ?_⟩
    simp only [Pw.regs, RegsAre] at hk'' ⊢
    obtain ⟨-, -, q19, q21, q23, q27, -⟩ := hk''
    exact ⟨q19, q21, q23, q27, trivial⟩
  · have hk3 := hk''
    simp only [Pw.regs, RegsAre] at hk3
    obtain ⟨-, -, -, -, q23, -⟩ := hk3
    have hS'' := pwSlS (L := [(368, _), (376, _), (384, _), (360, _)]) (by simpa [Pw.slots, pwS1] using hsl'') hlv hl28
    have hpe'' := pwIS384 hsl'' (by simp [Pw.slots, pwS1]) hl28 p3
    unfold bIn bPw iR; dsimp only
    rw [hS, hS'', hpe, hpe'', q23, r23, C10553.w_toNat (by omega)]
    simp only [ltC, AeLessThan.bound]
    omega

theorem B9057.leaf_33c0_0 : LeafGoal B9057.plan B9057.plan.cuts[233]! (B9057.plan.leaves addr% B9057 + 0x33c0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl,
    ⟨⟨Gc, Gm, hinv, hs, hcc, hout, hI, h1, h2⟩, hj, hai, hbi⟩, hr⟩ := pwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨r9, r10, r18, r19, r20, r21, r23, r25, r26, r27, -⟩ := hr
  have hS := pwSlS (L := [(368, _), (376, _), (384, _)]) (by simpa [Pw.slots, pwS1] using hsl) hlv hl28
  have hpe := pwIS384 hsl (by simp [Pw.slots, pwS1]) hl28 p3
  refine ⟨by simp, by dsimp only; unfold bIn bPw; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gm := hs.keep fun _ _ _ _ => hall _
  have hcc' := hcc.keep fun _ _ _ _ => hall _
  obtain ⟨Ch, hC, hCh⟩ := pwCacheExt hpre hcom' hcc'
  have hk : RegsAre m' (Pw.regs m g D j ai bi t .ir) := by
    simp only [Pw.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 9).trans r9, (Rotate.reg_at hm' 18).trans r18, (Rotate.reg_at hm' 19).trans r19,
      (Rotate.reg_at hm' 20).trans r20, (Rotate.reg_at hm' 21).trans r21, (Rotate.reg_at hm' 23).trans r23,
      (Rotate.reg_at hm' 24).trans r10, (Rotate.reg_at hm' 25).trans r25, (Rotate.reg_at hm' 26).trans r26,
      (Rotate.reg_at hm' 27).trans r27, trivial⟩
  have g1 : m'.reg 1 = w addr% B9057 + 0x33d4 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = ip m (pb m D g j + bi + t) := (Rotate.reg_at hm' 10).trans r20
  have g11 : m'.reg 11 = cpk m ai := (Rotate.reg_at hm' 11).trans r19
  have E1 : EAt m m' (m'.reg 10) Gm (pb m D g j + bi + t) := .inl ⟨hs', by omega, g10⟩
  have E0 : EAt m m' (m'.reg 11) Ch ai := .inr ⟨hC, by omega, g11⟩
  have hrow1 : row cfg.E Gm (pb m D g j + bi + t) = row cfg.E Gc (pb m D g j + (bi + t)) := by
    unfold row; apply List.map_congr_left; intro o _
    rw [← Nat.add_assoc]; exact hout _ _ (.inr (by omega))
  have hrow0 : row cfg.E Ch ai = row cfg.E Gc (pa m D g j + ai) := (hCh ai (by omega)).trans rfl
  exit_intro
  all_goals dsimp only
  · exact he
  · refine callE_pre hpre hcom' E1 E0 ?_ (by unfold RetAligned; rw [g1]; decide)
    rw [g10, g11]; intro e
    have a := (E1.range hpre 0 (by decide)).2
    have b := (E0.range hpre 0 (by decide)).2
    rw [g10, e] at a; rw [g11] at b
    have hd := items_stack hpre
    have hst := (pre_stack hpre).2.2.1
    rw [cfg_stack] at hd
    simp only [cfgE] at *
    rcases a with ⟨a1, a2, a3⟩ | ⟨a, a'⟩ <;> rcases b with ⟨b1, b2, b3⟩ | ⟨b, b'⟩ <;> rcases hd with hd | hd <;> omega
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', h10'', hpc'', hcs, hfk, hik⟩ := callE_post hpre hcom' E1 E0 hpost
  all_goals have hsl'' := slots_frame hfk (by simp [Pw.slots, pwS1, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsSaved hcs (by simp [Pw.regs]) hk
  · rw [hpc'', g1]; decide
  · rw [hrow1, hrow0] at h10''
    refine pwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, by rw [hpc'', g1]; decide, hcom'', hlv, h512, hsl'',
      ⟨⟨Gc, Gm, hinv, hs'.keep hik, hcc'.keep fun e he o ho => ?_, hout, hI, h1, h2, h10''⟩, hj, hai, hbi⟩, hk''⟩
    rw [cbase, add_w_add]; exact hfk _ (by simp only [cfg_fs, cfgE] at *; omega)
  · have hk3 := hk''
    simp only [Pw.regs, RegsAre] at hk3
    obtain ⟨-, -, -, -, -, q23, q24, -⟩ := hk3
    have hS'' := pwSlS (L := [(368, _), (376, _), (384, _)]) (by simpa [Pw.slots, pwS1] using hsl'') hlv hl28
    have hpe'' := pwIS384 hsl'' (by simp [Pw.slots, pwS1]) hl28 p3
    unfold bIn bPw wM iR; dsimp only
    rw [hS, hS'', hpe, hpe'', q23, r23, q24, r10, C10553.neg_toNat (by omega), C10553.w_toNat (by omega)]
    simp only [ltC, AeLessThan.bound]
    omega

/-! ## `B9057+0x33d4`: one element copied -/

section
variable {r0 r1 rd : Nat} {m mh : Machine}

theorem elVars (i : Nat) : (envEl r0 r1 rd m mh).vars i = mh.reg (Fin.ofNat 32 i) := rfl
theorem elBase0 : (envEl r0 r1 rd m mh).base 0 = mh.reg (Fin.ofNat 32 r0) := by simp [envEl, entryEnv, Env.base]
theorem elBase2 : (envEl r0 r1 rd m mh).base 2 = mh.reg (Fin.ofNat 32 rd) := by simp [envEl, entryEnv, Env.base]
theorem elBase1 : (envEl r0 r1 rd m mh).base 1 = mh.reg (Fin.ofNat 32 r1) := by simp [envEl, entryEnv, Env.base]

end

theorem wNeIff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : (w x != w y) = true ↔ x ≠ y := by
  have := pNe (p := 0) hx hy; simpa using this

theorem wBeqIff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : (w x == w y) = true ↔ x = y := by
  have := pBeq (p := 0) hx hy; simpa using this

theorem pwRowsSet {E : Nat} (G : Nat → Nat → Byte) (a n : Nat) (S : Nat → Byte) :
    rowsAt E (fun e o => if e = a + n then S o else G e o) a (n + 1) =
      rowsAt E G a n ++ [(List.range E).map S] := by
  rw [C10553.rowsAt_snoc]
  congr 1
  · exact rowsAt_congr fun t ht o => by simp only [show a + t ≠ a + n by omega, if_false]
  · simp [row]

theorem cpyG_one (Gd Gs : Nat → Nat → Byte) (d s : Nat) :
    C10553.cpyG Gd Gs d s 1 = fun x o => if x = d then Gs s o else Gd x o := by
  funext x o
  simp only [C10553.cpyG]
  by_cases h : x = d
  · subst h; simp
  · rw [if_neg (by omega), if_neg h]

section
variable {m m' : Machine} {g D j ai bi : Nat} {Gc Gm : Nat → Nat → Byte}

/-- A `B` element (`lt(B[bi], A[ai])`) appended to the merged part: `MS ai (bi + 1)` (`inv_first`). -/
theorem pwMS_B (hinv : PInv cfg (G0 cfg m) (len m / D) (len m % D) D g j Gc)
    (hcc : SliceIs cfg.E (pb m D g j - pa m D g j) (cbase m) m' (fun i o => Gc (pa m D g j + i) o))
    (hout : ∀ e o, (e < pa m D g j ∨ pa m D g j + ai + bi ≤ e) → Gm e o = Gc e o)
    (hI : Inv cfg.key (lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j))
      (lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j + 1)) (rowsAt cfg.E Gm (pa m D g j) (ai + bi))
      ((lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j)).drop ai)
      ((lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j + 1)).drop bi))
    (hai : ai < pb m D g j - pa m D g j) (hbi : bi < pe m D g j - pb m D g j)
    (hlt : ltR Gc (pb m D g j + bi) (pa m D g j + ai) = true)
    (hS : SliceIs cfg.E (len m) (ptr m) m' (C10553.cpyG Gm Gm (pa m D g j + ai + bi) (pb m D g j + bi) 1)) :
    MS m m' D g j ai (bi + 1) := by
  rw [cpyG_one] at hS
  refine ⟨Gc, _, hinv, hS, hcc, fun e o he => ?_, ?_, by omega, by omega⟩
  · rw [if_neg (by omega)]; exact hout e o (by omega)
  · have eA : lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j) =
        rowsAt cfg.E Gc (pa m D g j) (pb m D g j - pa m D g j) := rfl
    have eB : lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j + 1) =
        rowsAt cfg.E Gc (pb m D g j) (pe m D g j - pb m D g j) := by
      simp only [lvRows, C10553.pb, C10553.pe, show 2 * j + 1 + 1 = 2 * j + 2 by omega]
    rw [show ai + (bi + 1) = (ai + bi) + 1 by omega,
      show pa m D g j + ai + bi = pa m D g j + (ai + bi) by omega, pwRowsSet]
    rw [eA, eB] at hI ⊢
    rw [C10553.drop_rowsAt_cons _ hai] at hI ⊢
    rw [C10553.drop_rowsAt_cons _ hbi] at hI
    have hrow : (List.range cfg.E).map (Gm (pb m D g j + bi)) = row cfg.E Gc (pb m D g j + bi) := by
      unfold row; exact List.map_congr_left fun o _ => hout _ o (.inr (by omega))
    rw [hrow]
    exact inv_first (B₁ := [row cfg.E Gc (pb m D g j + bi)]) hI (by simpa using hlt)

/-- An `A` element (from the cache, `B[bi]` not below it) appended: `MS (ai + 1) bi` (`inv_last`). -/
theorem pwMS_A (hinv : PInv cfg (G0 cfg m) (len m / D) (len m % D) D g j Gc)
    (hcc : SliceIs cfg.E (pb m D g j - pa m D g j) (cbase m) m' (fun i o => Gc (pa m D g j + i) o))
    (hout : ∀ e o, (e < pa m D g j ∨ pa m D g j + ai + bi ≤ e) → Gm e o = Gc e o)
    (hI : Inv cfg.key (lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j))
      (lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j + 1)) (rowsAt cfg.E Gm (pa m D g j) (ai + bi))
      ((lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j)).drop ai)
      ((lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j + 1)).drop bi))
    (hai : ai < pb m D g j - pa m D g j) (hbi : bi < pe m D g j - pb m D g j)
    (hge : ltR Gc (pb m D g j + bi) (pa m D g j + ai) = false)
    (hS : SliceIs cfg.E (len m) (ptr m) m'
      (C10553.cpyG Gm (fun i o => Gc (pa m D g j + i) o) (pa m D g j + ai + bi) ai 1)) :
    MS m m' D g j (ai + 1) bi := by
  rw [cpyG_one] at hS
  refine ⟨Gc, _, hinv, hS, hcc, fun e o he => ?_, ?_, by omega, by omega⟩
  · rw [if_neg (by omega)]; exact hout e o (by omega)
  · have eA : lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j) =
        rowsAt cfg.E Gc (pa m D g j) (pb m D g j - pa m D g j) := rfl
    have eB : lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j + 1) =
        rowsAt cfg.E Gc (pb m D g j) (pe m D g j - pb m D g j) := by
      simp only [lvRows, C10553.pb, C10553.pe, show 2 * j + 1 + 1 = 2 * j + 2 by omega]
    rw [show ai + 1 + bi = (ai + bi) + 1 by omega,
      show pa m D g j + ai + bi = pa m D g j + (ai + bi) by omega, pwRowsSet]
    rw [eA, eB] at hI ⊢
    rw [C10553.drop_rowsAt_cons _ hai] at hI
    rw [C10553.drop_rowsAt_cons _ hbi] at hI ⊢
    exact inv_last (A₁ := []) (A₂ := (rowsAt cfg.E Gc (pa m D g j) (pb m D g j - pa m D g j)).drop (ai + 1))
      hI (by simp) hge

end

theorem B9057.leaf_33d4_0 : LeafGoal B9057.plan B9057.plan.cuts[234]! (B9057.plan.leaves addr% B9057 + 0x33d4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl,
    ⟨⟨Gc, Gm, hinv, hs, hcc, hout, hI, h1, h2, h10⟩, hj, hai, hbi⟩, hr⟩ := pwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨r9, r18, r19, r20, r21, r23, r24, r25, r26, r27, -⟩ := hr
  have hge := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envEl, entryEnv] using hc _ List.mem_cons_self)
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, elVars, r27, r25,
    C10553.w_add_one, wNeIff (show ai + 1 < 2 ^ 64 by omega) (show pb m D g j - pa m D g j < 2 ^ 64 by omega)] at hc1
  have hS := pwSlS (L := [(368, _), (376, _), (384, _)]) (by simpa [Pw.slots, pwS1] using hsl) hlv hl28
  have hpe := pwIS384 hsl (by simp [Pw.slots, pwS1]) hl28 p3
  refine ⟨by simp, by dsimp only; unfold bIn bPw; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨Ch, hC, -⟩ := pwCacheExt hpre hcom hcc
  obtain ⟨hcom', hS', -, hfk⟩ := elToItems hpre hcom hm' hso rfl rfl (s := 1) (rs := 19) (.inr ⟨rfl, rfl⟩) rfl rfl
    (k := pa m D g j + ai + (bi + t)) (e := ai) (by omega) (by rw [r9]; exact pw_congr (by omega))
    (Gs := fun i o => Gc (pa m D g j + i) o)
    (fun o ho => by
      have := hcc ai (by omega) o (by simp only [cfgE]; omega)
      simp only [cfgE] at this
      rw [r19, cpk, add_w_add]; exact this) hC hs
  have hsl' := slots_frame hfk (by simp [Pw.slots, pwS1, pwS0, lvBase]) hsl
  have hcc' : SliceIs cfg.E (pb m D g j - pa m D g j) (cbase m) m' (fun i o => Gc (pa m D g j + i) o) :=
    hcc.keep fun e he o ho => by rw [cbase, add_w_add]; exact hfk _ (by simp only [cfg_fs, cfgE] at *; omega)
  have hms := pwMS_A hinv hcc' hout hI hai hbi hge hS'
  have g23 : m'.reg (Fin.ofNat 32 23) = w (pa m D g j + (ai + 1) + (bi + t)) := by
    rw [Rotate.reg_at hm' 23]
    show (Sym.bin .add (.bin .sub (.var 23) (.var 24)) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, elVars, r23, r24,
      C10553.w_sub_neg (show t < 2 ^ 64 by omega), C10553.w_add_one]
    exact congrArg w (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine pwF_iff.mpr ⟨g, D, j, ai + 1, bi + t, 0, hpre, he, hcom', hlv, h512, hsl',
      ⟨hms, hj, by omega, by omega⟩, ?_⟩
    simp only [Pw.regs, RegsAre]
    refine ⟨(Rotate.reg_at hm' 18).trans r18, ?_, g23, (Rotate.reg_at hm' 25).trans r25, ?_, trivial⟩
    · rw [Rotate.reg_at hm' 21]
      show (Sym.bin .sub (.var 21) (.var 24)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, elVars, r21, r24,
        C10553.w_sub_neg (show t < 2 ^ 64 by omega)]
      exact congrArg w (by omega)
    · rw [Rotate.reg_at hm' 27]
      show (Sym.bin .add (.var 27) (.lit 1)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, elVars, r27, C10553.w_add_one]
  · have hS' := pwSlS (L := [(368, _), (376, _), (384, _)]) (by simpa [Pw.slots, pwS1] using hsl') hlv hl28
    have hpe' := pwIS384 hsl' (by simp [Pw.slots, pwS1]) hl28 p3
    have g24 : m'.reg (Fin.ofNat 32 24) = neg t := (Rotate.reg_at hm' 24).trans r24
    unfold bIn bPw wM iR; dsimp only
    rw [hS, hS', hpe, hpe', g23, r23, r24, C10553.neg_toNat (by omega), C10553.w_toNat (by omega),
      C10553.w_toNat (by omega)]
    omega

theorem B9057.leaf_33d4_1 : LeafGoal B9057.plan B9057.plan.cuts[234]! (B9057.plan.leaves addr% B9057 + 0x33d4)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl,
    ⟨⟨Gc, Gm, hinv, hs, hcc, hout, hI, h1, h2, h10⟩, hj, hai, hbi⟩, hr⟩ := pwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨r9, r18, r19, r20, r21, r23, r24, r25, r26, r27, -⟩ := hr
  have hge := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envEl, entryEnv] using hc _ List.mem_cons_self)
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, elVars, r27, r25,
    C10553.w_add_one, wBeqIff (show ai + 1 < 2 ^ 64 by omega) (show pb m D g j - pa m D g j < 2 ^ 64 by omega)] at hc1
  have hS := pwSlS (L := [(368, _), (376, _), (384, _)]) (by simpa [Pw.slots, pwS1] using hsl) hlv hl28
  have hpe := pwIS384 hsl (by simp [Pw.slots, pwS1]) hl28 p3
  refine ⟨by simp, by dsimp only; unfold bIn bPw; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨Ch, hC, -⟩ := pwCacheExt hpre hcom hcc
  obtain ⟨hcom', hS', -, hfk⟩ := elToItems hpre hcom hm' hso rfl rfl (s := 1) (rs := 19) (.inr ⟨rfl, rfl⟩) rfl rfl
    (k := pa m D g j + ai + (bi + t)) (e := ai) (by omega) (by rw [r9]; exact pw_congr (by omega))
    (Gs := fun i o => Gc (pa m D g j + i) o)
    (fun o ho => by
      have := hcc ai (by omega) o (by simp only [cfgE]; omega)
      simp only [cfgE] at this
      rw [r19, cpk, add_w_add]; exact this) hC hs
  have hsl' := slots_frame hfk (by simp [Pw.slots, pwS1, pwS0, lvBase]) hsl
  have hcc' : SliceIs cfg.E (pb m D g j - pa m D g j) (cbase m) m' (fun i o => Gc (pa m D g j + i) o) :=
    hcc.keep fun e he o ho => by rw [cbase, add_w_add]; exact hfk _ (by simp only [cfg_fs, cfgE] at *; omega)
  have hms := pwMS_A hinv hcc' hout hI hai hbi hge hS'
  have g23 : m'.reg (Fin.ofNat 32 23) = w (pa m D g j + (ai + 1) + (bi + t)) := by
    rw [Rotate.reg_at hm' 23]
    show (Sym.bin .add (.bin .sub (.var 23) (.var 24)) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, elVars, r23, r24,
      C10553.w_sub_neg (show t < 2 ^ 64 by omega), C10553.w_add_one]
    exact congrArg w (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine pwF_iff.mpr ⟨g, D, j, ai + 1, bi + t, 0, hpre, he, hcom', hlv, h512, hsl',
      ⟨hms, hj, .inl hc1⟩, ?_⟩
    simp only [Pw.regs, RegsAre]
    refine ⟨g23, (Rotate.reg_at hm' 25).trans r25, ?_, trivial⟩
    rw [Rotate.reg_at hm' 27]
    show (Sym.var 25).eval _ = _
    rw [Sym.eval_var, elVars, r25, hc1]
  · have hS' := pwSlS (L := [(368, _), (376, _), (384, _)]) (by simpa [Pw.slots, pwS1] using hsl') hlv hl28
    have hpe' := pwIS384 hsl' (by simp [Pw.slots, pwS1]) hl28 p3
    unfold bIn bPw wM iR; dsimp only
    rw [hS, hS', hpe, hpe', r23, r24, C10553.neg_toNat (by omega), C10553.w_toNat (by omega)]
    omega

theorem B9057.leaf_33d4_2 : LeafGoal B9057.plan B9057.plan.cuts[234]! (B9057.plan.leaves addr% B9057 + 0x33d4)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl,
    ⟨⟨Gc, Gm, hinv, hs, hcc, hout, hI, h1, h2, h10⟩, hj, hai, hbi⟩, hr⟩ := pwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨r9, r18, r19, r20, r21, r23, r24, r25, r26, r27, -⟩ := hr
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envEl, entryEnv] using hc _ List.mem_cons_self)
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, elVars, r26, r24,
    bne_iff_ne, ne_eq] at hc1
  have hlt' : bi + t + 1 < pe m D g j - pb m D g j := by
    have := mt (C10553.end_iff (b := pb m D g j + bi) (e := pe m D g j) (t := t) (by omega) (by omega)
      (by omega)).2 hc1
    omega
  have hS := pwSlS (L := [(368, _), (376, _), (384, _)]) (by simpa [Pw.slots, pwS1] using hsl) hlv hl28
  have hpe := pwIS384 hsl (by simp [Pw.slots, pwS1]) hl28 p3
  refine ⟨by simp, by dsimp only; unfold bIn bPw; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨Ch, hC, -⟩ := pwCacheExt hpre hcom hcc
  obtain ⟨hcom', hS', -, hfk⟩ := elToItems hpre hcom hm' hso rfl rfl (s := 0) (rs := 20) (.inl ⟨rfl, rfl⟩) rfl rfl
    (k := pa m D g j + ai + (bi + t)) (e := pb m D g j + (bi + t)) (by omega)
    (by rw [r9]; exact pw_congr (by omega)) (Gs := Gm)
    (fun o ho => by
      have := hs (pb m D g j + (bi + t)) (by omega) o (by simp only [cfgE]; omega)
      simp only [cfgE] at this
      rw [r20, ip, add_w_add, show pb m D g j + bi + t = pb m D g j + (bi + t) by omega]; exact this) hC hs
  have hsl' := slots_frame hfk (by simp [Pw.slots, pwS1, pwS0, lvBase]) hsl
  have hcc' : SliceIs cfg.E (pb m D g j - pa m D g j) (cbase m) m' (fun i o => Gc (pa m D g j + i) o) :=
    hcc.keep fun e he o ho => by rw [cbase, add_w_add]; exact hfk _ (by simp only [cfg_fs, cfgE] at *; omega)
  have hms := pwMS_B hinv hcc' hout hI hai hbi hlt hS'
  have g10 : m'.reg (Fin.ofNat 32 10) = neg (t + 1) := by
    rw [Rotate.reg_at hm' 10]
    show (Sym.bin .add (.var 24) (.lit 18446744073709551615)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, elVars, r24]
    exact C10553.neg_succ (by omega)
  have g23 := (Rotate.reg_at hm' 23).trans r23
  exit_intro
  all_goals dsimp only
  · exact he
  · refine pwF_iff.mpr ⟨g, D, j, ai, bi, t + 1, hpre, he, hcom', hlv, h512, hsl',
      ⟨hms, hj, hai, by omega⟩, ?_⟩
    simp only [Pw.regs, RegsAre]
    refine ⟨?_, g10, (Rotate.reg_at hm' 18).trans r18, ?_, ?_, (Rotate.reg_at hm' 21).trans r21, g23,
      (Rotate.reg_at hm' 25).trans r25, (Rotate.reg_at hm' 26).trans r26, (Rotate.reg_at hm' 27).trans r27, trivial⟩
    · rw [Rotate.reg_at hm' 9]; show (Sym.ptr 2 24).eval _ = _
      rw [Sym.eval_ptr, elBase2, r9, show BitVec.ofInt 64 24 = w (24 * 1) from rfl, ip_add]
      exact congrArg (ip m) (by omega)
    · rw [Rotate.reg_at hm' 19]; show (Sym.ptr 1 0).eval _ = _
      rw [Sym.eval_ptr, elBase1, r19]; exact BitVec.add_zero _
    · rw [Rotate.reg_at hm' 20]; show (Sym.ptr 0 24).eval _ = _
      rw [Sym.eval_ptr, elBase0, r20, show BitVec.ofInt 64 24 = w (24 * 1) from rfl, ip_add]
      exact congrArg (ip m) (by omega)
  · have hS' := pwSlS (L := [(368, _), (376, _), (384, _)]) (by simpa [Pw.slots, pwS1] using hsl') hlv hl28
    have hpe' := pwIS384 hsl' (by simp [Pw.slots, pwS1]) hl28 p3
    unfold bIn bPw wM iR; dsimp only
    rw [hS, hS', hpe, hpe', g23, r23, g10, r24, C10553.neg_toNat (by omega), C10553.neg_toNat (by omega),
      C10553.w_toNat (by omega)]
    omega

theorem B9057.leaf_33d4_3 : LeafGoal B9057.plan B9057.plan.cuts[234]! (B9057.plan.leaves addr% B9057 + 0x33d4)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl,
    ⟨⟨Gc, Gm, hinv, hs, hcc, hout, hI, h1, h2, h10⟩, hj, hai, hbi⟩, hr⟩ := pwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨r9, r18, r19, r20, r21, r23, r24, r25, r26, r27, -⟩ := hr
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envEl, entryEnv] using hc _ List.mem_cons_self)
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, elVars, r26, r24,
    beq_iff_eq] at hc1
  have hend : pe m D g j - (pb m D g j + bi) = t + 1 :=
    (C10553.end_iff (b := pb m D g j + bi) (e := pe m D g j) (t := t) (by omega) (by omega) (by omega)).1 hc1
  have hS := pwSlS (L := [(368, _), (376, _), (384, _)]) (by simpa [Pw.slots, pwS1] using hsl) hlv hl28
  have hpe := pwIS384 hsl (by simp [Pw.slots, pwS1]) hl28 p3
  refine ⟨by simp, by dsimp only; unfold bIn bPw; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨Ch, hC, -⟩ := pwCacheExt hpre hcom hcc
  obtain ⟨hcom', hS', -, hfk⟩ := elToItems hpre hcom hm' hso rfl rfl (s := 0) (rs := 20) (.inl ⟨rfl, rfl⟩) rfl rfl
    (k := pa m D g j + ai + (bi + t)) (e := pb m D g j + (bi + t)) (by omega)
    (by rw [r9]; exact pw_congr (by omega)) (Gs := Gm)
    (fun o ho => by
      have := hs (pb m D g j + (bi + t)) (by omega) o (by simp only [cfgE]; omega)
      simp only [cfgE] at this
      rw [r20, ip, add_w_add, show pb m D g j + bi + t = pb m D g j + (bi + t) by omega]; exact this) hC hs
  have hsl' := slots_frame hfk (by simp [Pw.slots, pwS1, pwS0, lvBase]) hsl
  have hcc' : SliceIs cfg.E (pb m D g j - pa m D g j) (cbase m) m' (fun i o => Gc (pa m D g j + i) o) :=
    hcc.keep fun e he o ho => by rw [cbase, add_w_add]; exact hfk _ (by simp only [cfg_fs, cfgE] at *; omega)
  have hms := pwMS_B hinv hcc' hout hI hai hbi hlt hS'
  have g23 : m'.reg (Fin.ofNat 32 23) = w (pa m D g j + ai + (bi + t + 1)) := by
    rw [Rotate.reg_at hm' 23]
    show (Sym.bin .add (.bin .sub (.var 23) (.var 24)) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, elVars, r23, r24,
      C10553.w_sub_neg (show t < 2 ^ 64 by omega), C10553.w_add_one]
    exact congrArg w (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine pwF_iff.mpr ⟨g, D, j, ai, bi + t + 1, 0, hpre, he, hcom', hlv, h512, hsl',
      ⟨hms, hj, .inr (by omega)⟩, ?_⟩
    simp only [Pw.regs, RegsAre]
    exact ⟨g23, (Rotate.reg_at hm' 25).trans r25, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · have hS' := pwSlS (L := [(368, _), (376, _), (384, _)]) (by simpa [Pw.slots, pwS1] using hsl') hlv hl28
    have hpe' := pwIS384 hsl' (by simp [Pw.slots, pwS1]) hl28 p3
    unfold bIn bPw wM iR; dsimp only
    rw [hS, hS', hpe, hpe', r23, r24, C10553.neg_toNat (by omega), C10553.w_toNat (by omega)]
    omega

/-! ## `B9057+0x2d18`: the pair's head → `lt(items[B.end-1], items[A.start])` -/

/-- The head's symbolic words (10553's `eN1` … `eS6` with this copy's registers and slots):
`numerator + numerator_step`, its no-carry flag, `B.start` (`hS10`), `numerator` after `A` plus
`numerator_step` (`hS5`), its flag (`hS7`), `B.end` (`hS6`). -/
def hN1 : Sym := .bin .add (.var 10) (.init 0 128 8)
def hC1 : Sym := .bin .sltu hN1 (.var 22)
def hS10 : Sym := .bin .add (.bin .add (.var 1) (.init 0 112 8)) (.bin .xor hC1 (.lit 1))
def hS5 : Sym := .bin .sub (.bin .add hN1 (.init 0 128 8)) (.bin .and (.bin .add hC1 (.lit 18446744073709551615)) (.var 22))
def hS7 : Sym := .bin .sltu hS5 (.var 22)
def hS6 : Sym := .bin .add (.bin .add hS10 (.init 0 112 8)) (.bin .xor hS7 (.lit 1))

theorem pwHeadWords {m mh : Machine} {g D j : Nat} (hlv : LvOk m g D) (hl : len m < 2 ^ 28) (hj : 2 * j * g < D)
    (v1 : (Sym.var 1).eval (envF cfg m mh) = w (pa m D g j))
    (v10 : (Sym.var 10).eval (envF cfg m mh) = w (pn0 m D g j))
    (v22 : (Sym.var 22).eval (envF cfg m mh) = w D)
    (s112 : (Sym.init 0 112 8).eval (envF cfg m mh) = w (lS m D g))
    (s128 : (Sym.init 0 128 8).eval (envF cfg m mh) = w (lR m D g)) :
    hS10.eval (envF cfg m mh) = w (pb m D g j) ∧ hS5.eval (envF cfg m mh) = w (pnn m D g j) ∧
    hS7.eval (envF cfg m mh) = pfl m D g j ∧ hS6.eval (envF cfg m mh) = w (pe m D g j) := by
  have hD := hlv.1
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; omega
  have hn0 : pn0 m D g j < D := numAt_lt hD _
  have hlR : lR m D g < D := numAt_lt hD _
  have hb := C10553.lS_bounds hlv
  obtain ⟨hab, hbe, hel, -⟩ := C10553.pair_bounds hlv hj
  obtain ⟨e1, -, e3, -⟩ := C10553.pair_succ (m := m) (g := g) (j := j) hD
  have hnn : pnn m D g j < 2 * D := by
    have := numAt_lt (R := C10553.sR m D) hD ((2 * j + 1) * g); simp only [pnn]; omega
  have c1 : hC1.eval (envF cfg m mh) = w (if pn0 m D g j + lR m D g < D then 1 else 0) := by
    simp only [hC1, hN1, Sym.eval_bin, BinOp.eval, v10, s128, v22, C10553.w_add]
    exact C10553.w_sltu (by omega) (by omega)
  have s10 : hS10.eval (envF cfg m mh) = w (pb m D g j) := by
    simp only [hS10, Sym.eval_bin, Sym.eval_lit, BinOp.eval, c1, v1, s112, C10553.w_flip, C10553.w_add, e1]
  have s5 : hS5.eval (envF cfg m mh) = w (pnn m D g j) := by
    simp only [hS5, hN1, Sym.eval_bin, Sym.eval_lit, BinOp.eval, c1, v10, s128, v22, C10553.w_add]
    rw [C10553.w_subcarry _ (by omega) (by omega) (fun h => by omega)]
    have := (C10553.pair_succ (m := m) (g := g) (j := j) hD).2.1
    simp only [pnn, this]
    by_cases h : pn0 m D g j + lR m D g < D <;> simp only [h, if_true, if_false] <;> congr 1 <;> omega
  have s7 : hS7.eval (envF cfg m mh) = pfl m D g j := by
    simp only [hS7, Sym.eval_bin, BinOp.eval, s5, v22,
      C10553.w_ult (show pnn m D g j < 2 ^ 64 by omega) (show D < 2 ^ 64 by omega), pfl]
    by_cases h : pnn m D g j < D <;> simp [h]
  have s6 : hS6.eval (envF cfg m mh) = w (pe m D g j) := by
    simp only [hS6, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s10, s7, s112, pfl]
    rw [show (if pnn m D g j < D then (1 : Word) else 0) = w (if pnn m D g j < D then 1 else 0) by
      by_cases h : pnn m D g j < D <;> simp [h], C10553.w_flip, C10553.w_add, C10553.w_add, e3]
  exact ⟨s10, s5, s7, s6⟩

theorem B9057.leaf_2d18_0 : LeafGoal B9057.plan B9057.plan.cuts[225]! (B9057.plan.leaves addr% B9057 + 0x2d18)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨⟨Gc, hinv, hs⟩, hj⟩, hr⟩ := pwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  have hr' := hr
  simp only [Pw.regs, RegsAre] at hr'
  obtain ⟨r1, r9, r10, r22, r27, -⟩ := hr'
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s112 : (Sym.init 0 112 8).eval (envF cfg m mh) = w (lS m D g) := lvSlot hsl (by simp [Pw.slots, pwS0])
  have s128 : (Sym.init 0 128 8).eval (envF cfg m mh) = w (lR m D g) := lvSlot hsl (by simp [Pw.slots, pwS0])
  obtain ⟨w10, w5, w7, w6⟩ := pwHeadWords hlv hl28 hj ((v 1 (by decide)).trans r1) ((v 10 (by decide)).trans r10)
    ((v 22 (by decide)).trans r22) s112 s128
  have hS := pwSlS (L := []) (by simpa [Pw.slots] using hsl) hlv hl28
  have e24 : (Sym.bin .sub (.bin .sll hS6 (.lit 5)) (.bin .sll hS6 (.lit 3))).eval (envF cfg m mh) =
      w (24 * pe m D g j) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, w6]; exact w24 _ (by omega)
  have e360 : (Sym.bin .sub (.bin .sll (.var 1) (.lit 5)) (.bin .sll (.var 1) (.lit 3))).eval (envF cfg m mh) =
      w (24 * pa m D g j) := by
    simp only [Sym.eval_bin, Sym.eval_lit, Sym.eval_var, BinOp.eval, v 1 (by decide), r1]; exact w24 _ (by omega)
  refine ⟨by simp, by dsimp only; unfold bPw; rw [pwR (m := m) r1 (by omega), hS]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hik⟩ := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hk0 := lvSlotsKeep hm' (by decide) (by rfl) hsl
  have f376 := lvU64Val hm' (by decide) (off := 376) rfl (by decide) w5
  have f368 := lvU64Val hm' (by decide) (off := 368) rfl (by decide) w7
  have f384 := lvU64Val hm' (by decide) (off := 384) rfl (by decide) w6
  have f360 := lvU64Val hm' (by decide) (off := 360) rfl (by decide) e360
  have hsl' : SlotsAre m' (frame cfg m) (Pw.slots m g D j .r1) := by
    simp only [Pw.slots, pwS1]
    exact SlotsAre.append (SlotsAre.append (by simpa [Pw.slots] using hk0) ⟨f368, f376, f384, trivial⟩) ⟨f360, trivial⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hik
  have g1 : m'.reg 1 = w addr% B9057 + 0x2dc4 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = ip m (pe m D g j - 1) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, Rotate.reg_at hm' 10]
    show (Sym.bin .add (.var 9) (.bin .sub (.bin .sll hS6 (.lit 5)) (.bin .sll hS6 (.lit 3)))).eval _ = _
    rw [Sym.eval_bin, e24, Sym.eval_var, v 9 (by decide), r9]
    show pmk m 24 + w (24 * pe m D g j) = _
    rw [pmk_add (by decide) (by omega)]; exact pw_congr (by omega)
  have g11 : m'.reg 11 = ip m (pa m D g j) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, Rotate.reg_at hm' 11]
    exact w24v (b := .var 27) ((v 27 (by decide)).trans r27) r1 (by decide) (by omega)
  have hR : RegsAre m' (Pw.regs m g D j 0 0 0 .r1) := by
    simp only [Pw.regs, RegsAre]
    refine ⟨(Rotate.reg_at hm' 9).trans r9, ?_, ?_, ?_, (Rotate.reg_at hm' 23).trans ((v 1 (by decide)).trans r1),
      (Rotate.reg_at hm' 27).trans r27, trivial⟩
    · rw [Rotate.reg_at hm' 18]; exact e24
    · rw [Rotate.reg_at hm' 19]
      exact w24v (b := .var 27) ((v 27 (by decide)).trans r27) r1 (by decide) (by omega)
    · rw [Rotate.reg_at hm' 21]; exact w10
  have E1 : EAt m m' (m'.reg 10) Gc (pe m D g j - 1) := .inl ⟨hs', by omega, g10⟩
  have E0 : EAt m m' (m'.reg 11) Gc (pa m D g j) := .inl ⟨hs', by omega, g11⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callE_pre hpre hcom' E1 E0 (by rw [g10, g11]; exact ip_ne (by omega) (by omega) (by omega))
      (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', h10'', hpc'', hcs, hfk, hik'⟩ := callE_post hpre hcom' E1 E0 hpost
  all_goals have hsl'' := slots_frame hfk (by simp [Pw.slots, pwS1, pwS0, lvBase]) hsl'
  all_goals have hR'' := qRegsSaved hcs (by simp [Pw.regs]) hR
  · rw [hpc'', g1]; decide
  · exact pwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, by rw [hpc'', g1]; decide, hcom'', hlv, h512, hsl'',
      ⟨⟨Gc, hinv, hs'.keep hik', h10''⟩, hj⟩, hR''⟩
  · have hk3 := hR''
    simp only [Pw.regs, RegsAre] at hk3
    obtain ⟨-, -, -, -, q23, -⟩ := hk3
    have hS'' := pwSlS (L := [(368, _), (376, _), (384, _), (360, _)]) (by simpa [Pw.slots, pwS1] using hsl'') hlv hl28
    have hpe'' := pwIS384 hsl'' (by simp [Pw.slots, pwS1]) hl28 p3
    unfold bIn bPw iR; dsimp only
    rw [hS, hS'', hpe'', q23, r1, C10553.w_toNat (by omega)]
    simp only [ltC, AeLessThan.bound]
    omega

end ZesuExec.Fn.SortBlock.C9057
