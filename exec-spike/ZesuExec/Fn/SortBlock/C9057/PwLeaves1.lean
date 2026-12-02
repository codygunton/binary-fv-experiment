import ZesuExec.Fn.SortBlock.C9057.LvHead
import ZesuExec.Fn.SortBlock.C10553.PwLeaves2

/-!
# `sort.block.block__anon_9057`: the 2-way cache branch's pair ends (programme plan S28)

* `B9057+0x2cb8` (after the `memcpy` of the cache's rest) → `B9057+0x2cc4`: `ra = B.end` from slot 384;
* `B9057+0x2cc4` (the pair merged): the next pair's head `B9057+0x2d18` (`B.end < len`: `pair_next`,
  `numerator` after the pair `pwN2`), or the level's end `B9057+0x19cc` (`pair_last`, `pinv_end`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe pn0 pnn pfl)

set_option maxRecDepth 4000

section
variable {m mh : Machine} {g D j : Nat}

/-- `numerator` after the pair: `s5 - ((s7 - 1) & D)` from slots 376, 368, 120. -/
theorem pwN2 (hlv : LvOk m g D) (hl : len m < 2 ^ 28)
    (s376 : (Sym.init 0 376 8).eval (envF cfg m mh) = w (pnn m D g j))
    (s368 : (Sym.init 0 368 8).eval (envF cfg m mh) = pfl m D g j)
    (s120 : (Sym.init 0 120 8).eval (envF cfg m mh) = w D) :
    (Sym.bin .sub (.init 0 376 8) (.bin .and (.bin .add (.init 0 368 8) (.lit 18446744073709551615))
      (.init 0 120 8))).eval (envF cfg m mh) = w (pn0 m D g (j + 1)) := by
  have hD := hlv.1
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; omega
  have hnn : pnn m D g j < 2 * D := by
    have := numAt_lt (R := C10553.sR m D) hD ((2 * j + 1) * g)
    have := numAt_lt (R := C10553.sR m D) hD g
    simp only [pnn, lR] at *; omega
  simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s376, s368, s120, pfl]
  rw [show (if pnn m D g j < D then (1 : Word) else 0) = w (if pnn m D g j < D then 1 else 0) by
    by_cases h : pnn m D g j < D <;> simp [h], C10553.w_add,
    C10553.w_subcarry _ (by omega) (by omega) (fun h => by omega), C10553.pn0_succ,
    (C10553.pair_succ (m := m) (g := g) (j := j) hD).2.2.2]
  by_cases h : pnn m D g j < D <;> simp only [h, if_true, if_false] <;> congr 1 <;> omega

theorem pwI_same {m' : Machine} {j : Nat} (hall : ∀ a, m'.mem a = mh.mem a) (h : PI m mh D g j) :
    PI m m' D g j := by
  obtain ⟨Gc, hi, hs⟩ := h; exact ⟨Gc, hi, hs.keep fun _ _ _ _ => hall _⟩

/-- A register's value as a number. -/
theorem pwR {r v : Nat} (h : mh.reg (Fin.ofNat 32 r) = w v) (hv : v < 2 ^ 64) :
    iR r m mh = v := by
  unfold iR; rw [h]; simp only [w, BitVec.toNat_ofNat]; omega

/-- `decimal_step` read off slot 112 of `pwS0`. -/
theorem pwSlS {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) (pwS0 m g D ++ L))
    (hlv : LvOk m g D) (hl : len m < 2 ^ 28) : slS m mh = lS m D g :=
  lvSlS hs (by simp [pwS0]) hlv hl

end

/-! ## `B9057+0x2cb8` → `B9057+0x2cc4` -/

theorem B9057.leaf_2cb8_0 : LeafGoal B9057.plan B9057.plan.cuts[223]! (B9057.plan.leaves addr% B9057 + 0x2cb8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨hit, hj⟩, hr⟩ := pwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨hab, hbe, hel, -⟩ := C10553.pair_bounds hlv hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨r27, -⟩ := hr
  have hsl1 : SlotsAre mh (frame cfg m) ((pwS0 m g D ++ [(368, pfl m D g j), (376, w (pnn m D g j))]) ++
      [(384, w (pe m D g j))]) := by simpa [Pw.slots, pwS1] using hsl
  have s384 : (Sym.init 0 384 8).eval (envF cfg m mh) = w (pe m D g j) := lvSlot hsl (by simp [Pw.slots, pwS1])
  have hS := pwSlS (L := [(368, _), (376, _), (384, _)]) (by simpa [Pw.slots, pwS1] using hsl) hlv hl28
  have hpe : iS 384 m mh = pe m D g j := by
    unfold iS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl (off := 384) (v := w (pe m D g j)) (by simp [Pw.slots, pwS1]))]
    simp only [w, BitVec.toNat_ofNat]; omega
  refine ⟨by simp, by dsimp only; unfold bIn bPw; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall (SlotsAre.left hsl1)
  have g1 : m'.reg (Fin.ofNat 32 1) = w (pe m D g j) := (Rotate.reg_at hm' 1).trans s384
  exit_intro
  all_goals dsimp only
  · exact he
  · refine pwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, he, hcom', hlv, h512, by simpa [Pw.slots] using hsl',
      ⟨pwI_same hall hit, hj⟩, ?_⟩
    simp only [Pw.regs, RegsAre]
    exact ⟨g1, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · unfold bIn bPw
    rw [pwR (m := m) g1 (by omega), hpe, hS,
      show slS m m' = lS m D g from pwSlS (L := [(368, _), (376, _)]) hsl' hlv hl28]
    omega

/-! ## `B9057+0x2cc4`: the pair merged -/

theorem B9057.leaf_2cc4_0 : LeafGoal B9057.plan B9057.plan.cuts[224]! (B9057.plan.leaves addr% B9057 + 0x2cc4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨hit, hj⟩, hr⟩ := pwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨hab, hbe, hel, -⟩ := C10553.pair_bounds hlv hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨r1, r27, -⟩ := hr
  have s104 : (Sym.init 0 104 8).eval (envF cfg m mh) = w (len m) := lvSlot hsl (by simp [Pw.slots, pwS0, lvBase])
  have s120 : (Sym.init 0 120 8).eval (envF cfg m mh) = w D := lvSlot hsl (by simp [Pw.slots, pwS0, lvBase])
  have s256 : (Sym.init 0 256 8).eval (envF cfg m mh) = pmk m 24 := lvSlot hsl (by simp [Pw.slots, pwS0, lvBase])
  have s368 : (Sym.init 0 368 8).eval (envF cfg m mh) = pfl m D g j := lvSlot hsl (by simp [Pw.slots])
  have s376 : (Sym.init 0 376 8).eval (envF cfg m mh) = w (pnn m D g j) := lvSlot hsl (by simp [Pw.slots])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, envF_vars cfg m mh 1 (by decide), r1, s104] at hc0
  have hlt : pe m D g j < len m := by
    rw [C10553.w_ult (by omega) (by omega)] at hc0; simpa using hc0
  have hj' := C10553.pair_next hlv hlt
  have hS := pwSlS (L := [(368, _), (376, _)]) (by simpa [Pw.slots] using hsl) hlv hl28
  refine ⟨by simp, by dsimp only; unfold bPw; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have g1 : m'.reg (Fin.ofNat 32 1) = w (pe m D g j) := (Rotate.reg_at hm' 1).trans r1
  exit_intro
  all_goals dsimp only
  · exact he
  · refine pwF_iff.mpr ⟨g, D, j + 1, 0, 0, 0, hpre, he, hcom', hlv, h512,
      SlotsAre.left (by simpa [Pw.slots] using hsl'), ⟨pwI_same hall hit, hj'⟩, ?_⟩
    simp only [Pw.regs, RegsAre, C10553.pa_succ]
    exact ⟨g1, (Rotate.reg_at hm' 9).trans s256, (Rotate.reg_at hm' 10).trans (pwN2 hlv hl28 s376 s368 s120),
      (Rotate.reg_at hm' 22).trans s120, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · unfold bPw
    rw [pwR (m := m) g1 (by omega), pwR (m := m) r1 (by omega), hS,
      show slS m m' = lS m D g from pwSlS (L := [(368, _), (376, _)]) (by simpa [Pw.slots] using hsl') hlv hl28]
    omega

theorem B9057.leaf_2cc4_1 : LeafGoal B9057.plan B9057.plan.cuts[224]! (B9057.plan.leaves addr% B9057 + 0x2cc4)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨⟨Gc, hinv, hs⟩, hj⟩, hr⟩ := pwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨hab, hbe, hel, -⟩ := C10553.pair_bounds hlv hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨r1, r27, -⟩ := hr
  have s104 : (Sym.init 0 104 8).eval (envF cfg m mh) = w (len m) := lvSlot hsl (by simp [Pw.slots, pwS0, lvBase])
  have s120 : (Sym.init 0 120 8).eval (envF cfg m mh) = w D := lvSlot hsl (by simp [Pw.slots, pwS0, lvBase])
  have s256 : (Sym.init 0 256 8).eval (envF cfg m mh) = pmk m 24 := lvSlot hsl (by simp [Pw.slots, pwS0, lvBase])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, envF_vars cfg m mh 1 (by decide), r1, s104] at hc0
  have hge : len m ≤ pe m D g j := by
    rw [C10553.w_ult (by omega) (by omega)] at hc0; simpa using hc0
  have hD2 := C10553.pair_last hlv hge
  have hS := pwSlS (L := [(368, _), (376, _)]) (by simpa [Pw.slots] using hsl) hlv hl28
  refine ⟨by simp, by dsimp only; unfold bPw; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hsl0 : SlotsAre m' (frame cfg m) (pwS0 m g D) := SlotsAre.left (by simpa [Pw.slots] using hsl')
  exit_intro
  all_goals dsimp only
  · exact he
  · refine lvF_iff.mpr ⟨g, D, hpre, he, hcom', hlv, by simpa [Lv.slots, pwS0] using hsl0,
      ⟨Gc, pinv_end hlv.2.2.2.2.1 hinv hD2, hs.keep fun _ _ _ _ => hall _⟩, ?_⟩
    simp only [Lv.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 9).trans s256, (Rotate.reg_at hm' 18).trans s104,
      (Rotate.reg_at hm' 22).trans s120, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · unfold bPw bLe
    rw [hS, show slS m m' = lS m D g from lvSlS hsl0 (by simp [pwS0]) hlv hl28]
    omega

end ZesuExec.Fn.SortBlock.C9057
