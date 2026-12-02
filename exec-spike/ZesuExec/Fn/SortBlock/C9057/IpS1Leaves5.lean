import ZesuExec.Fn.SortBlock.C9057.IpS1Pair
import ZesuExec.Fn.SortBlock.C9057.IpS1TgCuts
import ZesuExec.Fn.SortBlock.IpRollLem

/-!
# `sort.block.block__anon_9057`: the tagging loop (S33 segment 1; plan 324, 325)

`B9057+0x50a0` with `lt(items[A.end], items[A.end-1])` true and `firstA.end < A.end` → the tagging
loop `B9057+0x5118` (`tg`, `t = 0`, `tagG_zero`); one iteration exchanges the tag `items[t]` with
`items[A.start + f + t·K]` (`tgStep`, `tagG_succ`) and continues while `index + K < A.end`.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (Sorted ltBy)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs revAt rev)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR w_ult w_add pa pb pe pn0 pnn pfl)

set_option maxRecDepth 8000

theorem s1_wumod {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (w a).umod (w b) = w (a % b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.umod_eq, BitVec.toNat_umod, w, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)]

theorem s1_swG_swapE (G : Nat → Nat → Byte) (x y : Nat) : swG G x y = swapE G y x := by
  funext e o
  unfold swG swapE
  by_cases h1 : e = x <;> by_cases h2 : e = y <;> simp_all

theorem tgSlot {m mh : Machine} {L : List (Nat × Word)} (hsl : SlotsAre mh (frame cfg m) L) {off : Nat} {v : Word}
    (hin : (off, v) ∈ L) : (Sym.init 2 off 8).eval (envTg m mh) = v :=
  C10553.init_frame (fun _ => rfl) (SlotsAre.get hsl hin)

theorem tgVars {m mh : Machine} (i : Nat) : (envTg m mh).vars i = mh.reg (Fin.ofNat 32 i) := rfl

/-! ## `B9057+0x50a0` → the tagging loop -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_50a0_3 : LeafGoal B9057.plan B9057.plan.cuts[324]! (B9057.plan.leaves addr% B9057 + 0x50a0)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, t, hpre, hpc, hcom, hlv, hip, hsl, ⟨G1, Gc, hG1, hp, hs, hlt1, h10⟩, hr⟩ := ip9BF_iff.mp hA
  obtain ⟨h1, h2, h3, h4, hl28, -, hK0, hK, hia0⟩ := ip9_bounds hpre hlv hip
  have hr' := hr
  simp only [Ip9B.regs, RegsAre] at hr'
  obtain ⟨r9, r19, r20, r22, r27, -⟩ := hr'
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s312 := lvSlot hsl (off := 312) (v := w (iK9 m g D s)) (by simp [Ip9B.slots, ip9BS, ip3S])
  have s16 := lvSlot hsl (off := 16) (v := ip m 0 + w 11) (by simp [Ip9B.slots, ip9BS, ip3S])
  have hK0' : 0 < iK9 m g D s := hK0
  have hKs : iK9 m g D s ≤ s := hK
  have hK' : iK9 m g D s ≤ s := hK
  have hfK : if9 m g D j s < iK9 m g D s := Nat.mod_lt _ hK0'
  have hfA : if9 m g D j s ≤ pb m D g j - ia m D g s j := Nat.mod_le _ _
  have ef : (Sym.bin .remu (.bin .sub (.var 22) (.var 19)) (.init 0 312 8)).eval (envF cfg m mh) =
      w (if9 m g D j s) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), v 19 (by decide), r22, r19, s312]
    rw [wsub (by omega) (by omega)]
    exact s1_wumod (by omega) (by omega)
  have e336 : (Sym.bin .add (.bin .remu (.bin .sub (.var 22) (.var 19)) (.init 0 312 8)) (.var 19)).eval
      (envF cfg m mh) = w (ia m D g s j + if9 m g D j s) := by
    rw [Sym.eval_bin, ef, Sym.eval_var, v 19 (by decide), r19]
    simp only [BinOp.eval]; rw [w_add, Nat.add_comm]
  have e376 : (Sym.bin .sub (.var 22) (.var 19)).eval (envF cfg m mh) = w (pb m D g j - ia m D g s j) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), v 19 (by decide), r22, r19]
    exact wsub (by omega) (by omega)
  have hS := lvSlS hsl (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
  obtain ⟨h208, hwp, h384⟩ := s1WP (L := [(352, _)]) (by simpa [Ip9B.slots] using hsl) hl28 h4 (by omega)
  have hn : 0 < (pb m D g j - ia m D g s j) / iK9 m g D s := Nat.div_pos (by omega) hK0'
  refine ⟨by simp, by dsimp only; unfold bQ9; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hik⟩ := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hk0 := lvSlotsKeep hm' (by decide) (by rfl) hsl
  have f184 := lvU64Val hm' (by decide) (off := 184) rfl (by decide)
    ((Sym.eval_var _ _).trans ((v 9 (by decide)).trans r9))
  have f376 := lvU64Val hm' (by decide) (off := 376) rfl (by decide) e376
  have f328 := lvU64Val hm' (by decide) (off := 328) rfl (by decide)
    ((Sym.eval_var _ _).trans ((v 19 (by decide)).trans r19))
  have f336 := lvU64Val hm' (by decide) (off := 336) rfl (by decide) e336
  have hsl' : SlotsAre m' (frame cfg m) (Ip9B.slots m g D j s .tg) := by
    simp only [Ip9B.slots]
    exact SlotsAre.append (SlotsAre.left (L' := [(352, w (pb m D g j))]) hk0)
      ⟨SlotsAre.get hk0 (by simp [Ip9B.slots]), f184, f376, f328, f336, trivial⟩
  have g10 : m'.reg (Fin.ofNat 32 10) = w (if9 m g D j s) := by rw [Rotate.reg_at hm' 10]; exact ef
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m 0 + w 11 := by rw [Rotate.reg_at hm' 11]; exact s16
  have g12 : m'.reg (Fin.ofNat 32 12) = w (ia m D g s j + if9 m g D j s + 0 * iK9 m g D s) := by
    rw [Rotate.reg_at hm' 12, Nat.zero_mul, Nat.add_zero]; exact e336
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip9BF_iff.mpr ⟨g, D, j, s, 0, hpre, he, hcom', hlv, ⟨hip, hn⟩, hsl',
      ⟨G1, Gc, hG1, hp, by show SliceIs _ _ _ _ (tagG Gc _ _ 0); rw [tagG_zero]; exact hs.keep hik, hlt1, hlt⟩, ?_⟩
    simp only [Ip9B.regs, RegsAre]
    exact ⟨g10, g11, g12, (Rotate.reg_at hm' 20).trans r20, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · have hS' := lvSlS hsl' (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
    obtain ⟨h208', hwp', h384'⟩ := s1WP (L := [(352, _), (184, _), (376, _), (328, _), (336, _)])
      (by simpa [Ip9B.slots] using hsl') hl28 h4 (by omega)
    have h352 := s1IS hsl' (off := 352) (x := pb m D g j) (by simp [Ip9B.slots]) (by omega)
    have h12 : iR 12 m m' = ia m D g s j + if9 m g D j s := by
      unfold iR; rw [g12]; simp only [w, BitVec.toNat_ofNat]; omega
    unfold bQ9 bI0; dsimp only
    rw [hS, hS', h208, h208', hwp, h384, h384', h352, h12]
    omega

/-! ## The tagging loop -/

set_option maxHeartbeats 400000 in
theorem B9057.leaf_5118_0 : LeafGoal B9057.plan B9057.plan.cuts[325]! (B9057.plan.leaves addr% B9057 + 0x5118)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, s, t, hpre, hpc, hcom, hlv, ⟨hip, ht⟩, hsl, ⟨G1, Gc, hG1, hp, hs, hlt1, hlt⟩, hr⟩ :=
    ip9BF_iff.mp hA
  obtain ⟨h1, h2, h3, h4, hl28, -, hK0, hK, hia0⟩ := ip9_bounds hpre hlv hip
  simp only [Ip9B.regs, RegsAre] at hr
  obtain ⟨r10, r11, r12, r20, r27, -⟩ := hr
  have hK0' : 0 < iK9 m g D s := hK0
  have hKs : iK9 m g D s ≤ s := hK
  have hna : (pb m D g j - ia m D g s j) / iK9 m g D s ≤ ia m D g s j :=
    (s1_pairOk hpre hlv hip hG1 hp).2.2.2.2.2.2.2.2.1
  have hfK : if9 m g D j s < iK9 m g D s := Nat.mod_lt _ hK0'
  have htk : t ≤ t * iK9 m g D s := Nat.le_mul_of_pos_right t hK0'
  have hf : if9 m g D j s + t * iK9 m g D s < pb m D g j - ia m D g s j := by
    have h1' := Nat.div_add_mod (pb m D g j - ia m D g s j) (iK9 m g D s)
    have : (t + 1) * iK9 m g D s ≤ (pb m D g j - ia m D g s j) / iK9 m g D s * iK9 m g D s :=
      Nat.mul_le_mul_right _ ht
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [Nat.mul_comm] at h1'
    unfold if9; omega
  have s312 : (Sym.init 2 312 8).eval (envTg m mh) = w (iK9 m g D s) :=
    tgSlot hsl (by simp [Ip9B.slots, ip9BS, ip3S])
  have s352 : (Sym.init 2 352 8).eval (envTg m mh) = w (pb m D g j) := tgSlot hsl (by simp [Ip9B.slots])
  have s248 : (Sym.init 2 248 8).eval (envTg m mh) = ptr m :=
    tgSlot hsl (by simp [Ip9B.slots, ip9BS, ip3S, i1B, Lv.slots, lvBase])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, BinOp.eval, tgVars, r12, s312, s352, w_add] at hc0
  rw [w_ult (by omega) (by omega)] at hc0
  simp only [decide_eq_true_eq] at hc0
  have hS := lvSlS hsl (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
  obtain ⟨h208, hwp, h384⟩ := s1WP (L := [(352, _), (184, _), (376, _), (328, _), (336, _)])
    (by simpa [Ip9B.slots] using hsl) hl28 h4 (by omega)
  have h352 := s1IS hsl (off := 352) (x := pb m D g j) (by simp [Ip9B.slots]) (by omega)
  have hb0 : (envTg m mh).base 0 = ip m (ia m D g s j + if9 m g D j s + t * iK9 m g D s) := by
    simp only [envTg, entryEnv, Env.base, List.getD_cons_zero]
    rw [r27, r12, ip]; simp only [w, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have hb1 : (envTg m mh).base 1 = ip m t := by
    simp only [envTg, entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
    rw [r11]; exact BitVec.add_sub_cancel _ _
  refine ⟨by simp, by dsimp only; unfold bQ9; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hs', hfk⟩ := tgStep hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl hb0 hb1
    (by omega) (by omega) (by omega) hs
  rw [s1_swG_swapE, tagG_succ Gc hK0' (by omega)] at hs'
  have hsl' := slots_frame hfk s1RotFrame hsl
  have g10 := (Rotate.reg_at hm' 10).trans r10
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (t + 1) + w 11 := by
    rw [Rotate.reg_at hm' 11]; show (Sym.ptr 1 35).eval _ = _
    rw [Sym.eval_ptr, hb1, ip, ip, add_w_add]; exact pAddInt (by omega)
  have g12 : m'.reg (Fin.ofNat 32 12) = w (ia m D g s j + if9 m g D j s + (t + 1) * iK9 m g D s) := by
    rw [Rotate.reg_at hm' 12]; show (Sym.bin .add (.var 12) (.init 2 312 8)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, tgVars, r12, s312, w_add]
    congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := (Rotate.reg_at hm' 27).trans s248
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip9BF_iff.mpr ⟨g, D, j, s, t + 1, hpre, he, hcom', hlv, ⟨hip, ?_⟩, hsl',
      ⟨G1, Gc, hG1, hp, hs', hlt1, hlt⟩, ?_⟩
    · have h1' := Nat.div_add_mod (pb m D g j - ia m D g s j) (iK9 m g D s)
      rw [Nat.mul_comm] at h1'
      refine Nat.lt_of_mul_lt_mul_right (a := iK9 m g D s) ?_
      unfold if9 at hc0; rw [Nat.add_mul, Nat.one_mul]; omega
    · simp only [Ip9B.regs, RegsAre]
      exact ⟨g10, g11, g12, (Rotate.reg_at hm' 20).trans r20, g27, trivial⟩
  · have hS' := lvSlS hsl' (by simp [Ip9B.slots, ip9BS, ip3S, i1B]) hlv hl28
    obtain ⟨h208', hwp', h384'⟩ := s1WP (L := [(352, _), (184, _), (376, _), (328, _), (336, _)])
      (by simpa [Ip9B.slots] using hsl') hl28 h4 (by omega)
    have h352' := s1IS hsl' (off := 352) (x := pb m D g j) (by simp [Ip9B.slots]) (by omega)
    have h12 : iR 12 m mh = ia m D g s j + if9 m g D j s + t * iK9 m g D s := by
      unfold iR; rw [r12]; simp only [w, BitVec.toNat_ofNat]; omega
    have h12' : iR 12 m m' = ia m D g s j + if9 m g D j s + (t + 1) * iK9 m g D s := by
      unfold iR; rw [g12]; simp only [w, BitVec.toNat_ofNat]; rw [Nat.add_mul, Nat.one_mul]; omega
    unfold bQ9 bI0; dsimp only
    rw [hS, hS', h208, h208', h384, h384', h352, h352', h12, h12', Nat.add_mul, Nat.one_mul]
    omega

end ZesuExec.Fn.SortBlock.C9057
