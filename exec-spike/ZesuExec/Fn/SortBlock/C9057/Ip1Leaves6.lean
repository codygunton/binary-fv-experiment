import ZesuExec.Fn.SortBlock.C9057.Ip1Leaves5

/-!
# `sort.block.block__anon_9057`: the pull loop's next count (S28, P2; plan 304)

`B9057+0x362c` → `B9057+0x36a0` (count `a` done, `a + 1 < find`: count `a + 1`), split so that each
declaration is checked on its own: the run's slots (`ee84_slots`) and registers (`ee84_regs`),
generic in the leaf's final state, then the leaf.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR w_ult w_add)

set_option maxRecDepth 8000

/-- The stores of a run from `B9057+0x362c` (newest first): `-count` less one, `pull[0].from`. -/
def pdW : List Write :=
  [⟨0, 208, 8, .bin .add (.init 0 208 8) (.lit 18446744073709551615)⟩,
    ⟨0, 12680, 8, .bin .add (.init 0 200 8) (.init 0 216 8)⟩]

section
variable {m mh m' : Machine} {g D s a : Nat} {ss : SState}

theorem ee84_pl (hm : Match (envF cfg m mh) ss m') (hr : ss.regions.length = 1) (hw : ss.mem = pdW)
    (hsl : SlotsAre mh (frame cfg m) (P3.slots m g D s a .pd)) (ha : a + 1 < iF m D g s) :
    SlotsAre m' (frame cfg m) (ipPull m g D s) := by
  have s216 := lvSlot hsl (off := 216) (v := w a) (by simp [P3.slots])
  have s200 := lvSlot hsl (off := 200) (v := w (iF m D g s - a - 1)) (by simp [P3.slots])
  have hr0 : 0 < ss.regions.length := by omega
  have hsl0 := pd_slots hsl
  have hq : SlotsAre mh (frame cfg m) (ipPull m g D s) := hsl0.left.left.left.right
  unfold ipPull at hq ⊢
  refine ⟨lvU64Val hm hr0 (by rw [hw]; try rfl) (by decide) ?_,
    lvSlotsKeep hm hr0 (by rw [hw]; try rfl) hq.2⟩
  simp only [Sym.eval_bin, BinOp.eval, s200, s216]
  rw [w_add, show iF m D g s - a - 1 + a = iF m D g s - 1 by omega]

theorem ee84_208 (hsl : SlotsAre mh (frame cfg m) (P3.slots m g D s a .pd)) (ha : 1 ≤ a) (ha2 : a < 2 ^ 16) :
    (Sym.bin .add (.init 0 208 8) (.lit 18446744073709551615)).eval (envF cfg m mh) =
      w (2 ^ 64 - (a + 1)) := by
  have s208 := lvSlot hsl (off := 208) (v := w (2 ^ 64 - a)) (by simp [P3.slots, i3L])
  simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s208]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add]
  simp only [w, BitVec.toNat_ofNat]
  omega


theorem ee84_tail (hm : Match (envF cfg m mh) ss m') (hr : ss.regions.length = 1) (hw : ss.mem = pdW)
    (hsl : SlotsAre mh (frame cfg m) (P3.slots m g D s a .pd)) (v208 : (Sym.bin .add (.init 0 208 8) (.lit 18446744073709551615)).eval (envF cfg m mh) =
      w (2 ^ 64 - (a + 1))) :
    SlotsAre m' (frame cfg m) [(80, w 1), (184, w (iF m D g s)), (192, frame cfg m + w 12680), (208, w (2 ^ 64 - (a + 1)))] := by
  have hr0 : 0 < ss.regions.length := by omega
  have hl4 := (pd_slots hsl).left.right
  exact ⟨lvU64Keep hm hr0 (by rw [hw]; try rfl) hl4.1, lvU64Keep hm hr0 (by rw [hw]; try rfl) hl4.2.1,
        lvU64Keep hm hr0 (by rw [hw]; try rfl) hl4.2.2.1,
        lvU64Val hm hr0 (by rw [hw]; try rfl) (by decide) v208, trivial⟩

theorem ee84_mid (hm : Match (envF cfg m mh) ss m') (hr : ss.regions.length = 1) (hw : ss.mem = pdW)
    (hsl : SlotsAre mh (frame cfg m) (P3.slots m g D s a .pd)) :
    SlotsAre m' (frame cfg m) [(88, w (b2e m g D s)), (96, w (b2s m g D s))] := by
  have hr0 : 0 < ss.regions.length := by omega
  exact lvSlotsKeep hm hr0 (by rw [hw]; try rfl) (pd_slots hsl).left.left.right

theorem ee84_asm {m' : Machine}
    (h1 : SlotsAre m' (frame cfg m) (i1B m g D ++ [(64, w (iB m D g s)), (72, w 0)]))
    (h2 : SlotsAre m' (frame cfg m) (ipPull m g D s))
    (h3 : SlotsAre m' (frame cfg m) [(88, w (b2e m g D s)), (96, w (b2s m g D s))])
    (h4 : SlotsAre m' (frame cfg m) [(80, w 1), (184, w (iF m D g s)), (192, frame cfg m + w 12680), (208, w (2 ^ 64 - (a + 1)))]) :
    SlotsAre m' (frame cfg m) (P3.slots m g D s (a + 1) .pe) :=
  SlotsAre.append (SlotsAre.append (SlotsAre.append h1 h2) h3) h4

/-- The slots after the run (`a + 1`), from the pieces above. -/
theorem ee84_slots (hm : Match (envF cfg m mh) ss m') (hr : ss.regions.length = 1) (hw : ss.mem = pdW)
    (hsl : SlotsAre mh (frame cfg m) (P3.slots m g D s a .pd)) (ha1 : 1 ≤ a) (ha : a + 1 < iF m D g s)
    (hF : iF m D g s < 2 ^ 16) :
    SlotsAre m' (frame cfg m) (P3.slots m g D s (a + 1) .pe) :=
  ee84_asm (lvSlotsKeep hm (by omega) (by rw [hw]; try rfl) (pd_slots hsl).left.left.left.left)
    (ee84_pl hm hr hw hsl ha) (ee84_mid hm hr hw hsl) (ee84_tail hm hr hw hsl (ee84_208 hsl (by omega) (by omega)))

theorem ee84_regs (hm : Match (envF cfg m mh) ss m')
    (hsl : SlotsAre mh (frame cfg m) (P3.slots m g D s a .pd)) (ha : a + 1 < iF m D g s)
    (r11 : ss.reg 11 = .init 0 200 8) (r12 : ss.reg 12 = .ptr 0 12680) (r13 : ss.reg 13 = .init 0 184 8)
    (r20 : ss.reg 20 = .bin .add (.init 0 216 8) (.lit 1))
    (r23 : ss.reg 23 = .bin .add (.init 0 200 8) (.init 0 216 8))
    (r24 : ss.reg 24 = .init 0 256 8) (r27 : ss.reg 27 = .init 0 248 8) :
    RegsAre m' (P3.regs m g D s (a + 1) .pe) := by
  have s216 := lvSlot hsl (off := 216) (v := w a) (by simp [P3.slots])
  have s200 := lvSlot hsl (off := 200) (v := w (iF m D g s - a - 1)) (by simp [P3.slots])
  have s184 := lvSlot hsl (off := 184) (v := w (iF m D g s)) (by simp [P3.slots, i3L])
  have s256 := lvSlot hsl (off := 256) (v := pmk m 24) (by simp [P3.slots, i3L, i3P, i3D, i1B, Lv.slots, lvBase])
  have s248 := lvSlot hsl (off := 248) (v := ptr m) (by simp [P3.slots, i3L, i3P, i3D, i1B, Lv.slots, lvBase])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rw [ZesuExec.Fn.Rotate.reg_at hm 11, r11, s200, Nat.sub_sub]
  · rw [ZesuExec.Fn.Rotate.reg_at hm 12, r12]; simp [Sym.eval, envF, entryEnv, Env.base]
  · rw [ZesuExec.Fn.Rotate.reg_at hm 13, r13, s184]
  · rw [ZesuExec.Fn.Rotate.reg_at hm 20, r20]
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s216]
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]
  · rw [ZesuExec.Fn.Rotate.reg_at hm 23, r23]
    simp only [Sym.eval_bin, BinOp.eval, s200, s216]
    rw [w_add, show iF m D g s - a - 1 + a = iF m D g s - 1 by omega]
  · rw [ZesuExec.Fn.Rotate.reg_at hm 24, r24, s256]
  · rw [ZesuExec.Fn.Rotate.reg_at hm 27, r27, s248]

end

set_option maxHeartbeats 400000 in
theorem B9057.leaf_362c_1 : LeafGoal B9057.plan B9057.plan.cuts[304]! (B9057.plan.leaves addr% B9057 + 0x362c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i4F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hF16 := iF_lt hlv hL5 hsq (lvLen hpre)
  have hl28 := lvLen hpre
  have hB := bI1_112 hsl (by simp [P3.slots, i3L, i3P, i3D, i1B]) hlv hl28
  have s216 := lvSlot hsl (off := 216) (v := w a) (by simp [P3.slots])
  have s184 := lvSlot hsl (off := 184) (v := w (iF m D g s)) (by simp [P3.slots, i3L])
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, s216, s184] at hc0
  rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add, w_bne (by omega) (by omega)] at hc0
  have haF' : a + 1 < iF m D g s := by simp at hc0; omega
  have u216 : MergeInPlace.u64 mh (frame cfg m) 216 = a := by
    rw [MergeInPlace.u64_frame (v := w a) (hsl.get (by simp [P3.slots]))]; simp only [w, BitVec.toNat_ofNat]; omega
  refine ⟨by simp, by dsimp only; unfold bPd; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := ee84_slots hm' rfl rfl hsl ha1 haF' hF16
  have hR' := ee84_regs hm' hsl haF' rfl rfl rfl rfl rfl rfl rfl
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i4F_iff.mpr ⟨g, D, s, a + 1, hpre, he, hst.1, hlv, ⟨hL5, hsq, by omega, haF'⟩, hsl',
      lvItems_keep hst.2 hP, hR'⟩
  · have q20 : rN1 m' 20 = a + 1 := rN1_w hR'.2.2.2.1 (by omega)
    unfold bPd bPl
    rw [bI1_112 hsl' (by simp [P3.slots, i3L, i3P, i3D, i1B]) hlv hl28, hB, q20, u184 hsl' (by omega),
      u184 hsl (by omega), u216]
    omega

end ZesuExec.Fn.SortBlock.C9057
