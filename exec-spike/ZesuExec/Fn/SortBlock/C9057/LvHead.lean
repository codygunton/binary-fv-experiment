import ZesuExec.Fn.SortBlock.C9057.LvLib

/-!
# `sort.block.block__anon_9057`: the level head's leaves into the cache branches (programme plan S28)

The level head `B9057+0x1a18` (`decimal_step` in `s8`):

* leaf 1: `decimal_step ≤ 127`, `4·decimal_step ≤ len` → the 4-way branch's quad head
  `B9057+0x1afc` (`j = 0`, `qinv_start`; `decimal_step`, `2·`, `4·decimal_step` into slots 112,
  296, 288);
* leaves 2, 3: `decimal_step ≤ 127` with `4·decimal_step > len`, or `128 ≤ decimal_step < 512` →
  the 2-way branch's pair head `B9057+0x2d18` (`j = 0`, `pinv_start`);
* leaf 0 (`decimal_step ≥ 512`, the in-place branch `B9057+0x24e4`) is the in-place branch's.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR)

set_option maxRecDepth 4000

theorem lv_shl2 (x : Nat) : (w x <<< ((BitVec.ofNat 64 2).toNat % 64)) = w (4 * x) := by
  rw [show (BitVec.ofNat 64 2).toNat % 64 = 2 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, w, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The facts every level-head leaf starts from. -/
theorem lvH_regs {m mh : Machine} {g D : Nat} (hr : RegsAre mh (Lv.regs m g D .head)) :
    mh.reg (Fin.ofNat 32 9) = pmk m 24 ∧ mh.reg (Fin.ofNat 32 18) = w (len m) ∧
    mh.reg (Fin.ofNat 32 22) = w D ∧ mh.reg (Fin.ofNat 32 24) = w (lS m D g) ∧
    mh.reg (Fin.ofNat 32 27) = ptr m := by
  simp only [Lv.regs, RegsAre] at hr
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1⟩

/-- After a run from the head that writes only slots of the frame: `pwS0`'s slots. -/
theorem lvH_pwS0 {m mh m' : Machine} {g D : Nat} {lS' : SState}
    (hm : Match (envF cfg m mh) lS' m') (hr : 0 < lS'.regions.length)
    (hsl : SlotsAre mh (frame cfg m) (Lv.slots m g D .head))
    (hk : ((lvBase m D ++ [(128, w (lR m D g))]).all fun p => lvKeepB lS'.mem p.1) = true)
    (h112 : FrameU64 m' (frame cfg m) 112 (w (lS m D g))) : SlotsAre m' (frame cfg m) (pwS0 m g D) := by
  have hk' := lvSlotsKeep hm hr hk hsl
  simp only [pwS0]
  exact SlotsAre.append (SlotsAre.left hk') ⟨h112, (SlotsAre.right hk').1, trivial⟩

theorem lvH_b24 {m mh : Machine} {g D : Nat} (hlv : LvOk m g D) (hl : len m < 2 ^ 28)
    (g24 : mh.reg (Fin.ofNat 32 24) = w (lS m D g)) : (mh.reg 24).toNat = lS m D g := by
  rw [show mh.reg 24 = mh.reg (Fin.ofNat 32 24) from rfl, g24, lvToNat hlv hl]

theorem B9057.leaf_1a18_1 : LeafGoal B9057.plan B9057.plan.cuts[188]! (B9057.plan.leaves addr% B9057 + 0x1a18)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, hpre, hpc, hcom, hlv, hsl, hit, hr⟩ := lvF_iff.mp hA
  simp only [Lv.done, Bool.false_eq_true, if_false] at hit
  have hl28 := lvLen hpre
  obtain ⟨g9, g18, g22, g24, g27⟩ := lvH_regs hr
  have hb := C10553.lS_bounds hlv
  have v24 : (Sym.var 24).eval (envF cfg m mh) = w (lS m D g) := by
    rw [Sym.eval_var, envF_vars cfg m mh _ (by decide)]; exact g24
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hc2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_lit, BinOp.eval, v24, Sym.eval_var,
    envF_vars cfg m mh _ (by decide : 18 < 32), g18, lv_shl2] at hc1 hc2
  have h128 : lS m D g < 128 := by
    simp only [BitVec.ult, w, BitVec.toNat_ofNat] at hc1; simp at hc1; omega
  have h4 : 4 * lS m D g ≤ len m := by
    simp only [BitVec.ult, w, BitVec.toNat_ofNat] at hc2; simp at hc2; omega
  refine ⟨by simp, by dsimp only; unfold bLv; rw [lvH_b24 hlv hl28 g24]; have := lvLog2 hlv hl28; omega,
    fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have f112 := lvU64Val hm' (by decide) (off := 112) rfl (by decide) v24
  have hq : SlotsAre m' (frame cfg m) (qB m g D) := by
    simp only [qB]
    refine SlotsAre.append (lvH_pwS0 hm' (by decide) hsl (by rfl) f112) ⟨?_, ?_, trivial⟩
    · refine lvU64Val hm' (by decide) (off := 288) (sv := .bin .sll (.var 24) (.lit 2)) rfl (by decide) ?_
      simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, v24, lv_shl2]
    · refine lvU64Val hm' (by decide) (off := 296) (sv := .bin .sll (.var 24) (.lit 1)) rfl (by decide) ?_
      simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, v24, C10553.shl1]
  have r25 : m'.reg (Fin.ofNat 32 25) = w (C10553.qv m D g 0 0) := by
    rw [Rotate.reg_at hm' 25]; show (Sym.lit 0).eval _ = _; simp [Sym.eval_lit, C10553.qv, lv, decAt, w]
  have r10 : m'.reg (Fin.ofNat 32 10) = w (C10553.qn m D g 0 0) := by
    rw [Rotate.reg_at hm' 10]; show (Sym.lit 0).eval _ = _; simp [Sym.eval_lit, C10553.qn, numAt, w]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine qwF_iff.mpr ⟨g, D, 0, 0, 0, 0, hpre, he, hst.1, hlv, ⟨⟨by omega, h4⟩, by
      have := hlv.1; omega⟩, hq, ?_, ?_⟩
    · obtain ⟨Gc, hi, hs⟩ := hit
      exact ⟨Gc, qinv_start hi, hs.keep fun e he o ho => hst.2 e he o ho⟩
    · simp only [Qw.regs, RegsAre]
      exact ⟨r10, (Rotate.reg_at hm' 22).trans g22, (Rotate.reg_at hm' 24).trans g24, r25, trivial⟩
  · unfold bLv bQh slS iR
    rw [MergeInPlace.u64_frame f112, lvToNat hlv hl28, r25,
      show mh.reg 24 = mh.reg (Fin.ofNat 32 24) from rfl, g24, lvToNat hlv hl28]
    have := lvLog2 hlv hl28
    simp only [C10553.qv, lv, decAt, Nat.zero_mul, Nat.zero_div, Nat.mul_zero, Nat.zero_add,
      show (w 0).toNat = 0 from rfl] at this ⊢
    omega

/-- The 2-way branch's pair head from the level head (`j = 0`). -/
theorem lvH_pw {m m' : Machine} {g D : Nat}
    (hpre : Pre cfg m) (hpc : m'.pc.toNat = addr% B9057 + 0x2d18) (hcom : Common cfg m m')
    (hlv : LvOk m g D) (h512 : lS m D g < 512) (hsl : SlotsAre m' (frame cfg m) (pwS0 m g D))
    (hit : LvItems m m' g D) (r1 : m'.reg (Fin.ofNat 32 1) = 0) (r10 : m'.reg (Fin.ofNat 32 10) = 0)
    (r9 : m'.reg (Fin.ofNat 32 9) = pmk m 24) (r22 : m'.reg (Fin.ofNat 32 22) = w D)
    (r27 : m'.reg (Fin.ofNat 32 27) = ptr m) : (pwF addr% B9057 + 0x2d18 .head).A m m' := by
  refine pwF_iff.mpr ⟨g, D, 0, 0, 0, 0, hpre, hpc, hcom, hlv, h512, hsl, ⟨?_, by have := hlv.1; omega⟩, ?_⟩
  · obtain ⟨Gc, hi, hs⟩ := hit
    exact ⟨Gc, pinv_start hi, hs⟩
  · simp only [Pw.regs, RegsAre, C10553.pa_zero, C10553.pn0_zero]
    exact ⟨r1, r9, r10, r22, r27, trivial⟩

theorem B9057.leaf_1a18_2 : LeafGoal B9057.plan B9057.plan.cuts[188]! (B9057.plan.leaves addr% B9057 + 0x1a18)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, hpre, hpc, hcom, hlv, hsl, hit, hr⟩ := lvF_iff.mp hA
  simp only [Lv.done, Bool.false_eq_true, if_false] at hit
  have hl28 := lvLen hpre
  obtain ⟨g9, g18, g22, g24, g27⟩ := lvH_regs hr
  have v24 : (Sym.var 24).eval (envF cfg m mh) = w (lS m D g) := by
    rw [Sym.eval_var, envF_vars cfg m mh _ (by decide)]; exact g24
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_lit, v24] at hc0
  have h512 : lS m D g < 512 := by
    have := C10553.lS_bounds hlv
    simp only [BitVec.ult, w, BitVec.toNat_ofNat] at hc0; simp at hc0; omega
  refine ⟨by simp, by dsimp only; unfold bLv; rw [lvH_b24 hlv hl28 g24]; have := lvLog2 hlv hl28; omega,
    fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have f112 := lvU64Val hm' (by decide) (off := 112) rfl (by decide) v24
  exit_intro
  all_goals dsimp only
  · exact he
  · exact lvH_pw hpre he hst.1 hlv h512 (lvH_pwS0 hm' (by decide) hsl (by rfl) f112)
      (lvItems_keep hst.2 hit) (by rw [Rotate.reg_at hm' 1]; rfl) (by rw [Rotate.reg_at hm' 10]; rfl)
      ((Rotate.reg_at hm' 9).trans g9) ((Rotate.reg_at hm' 22).trans g22) ((Rotate.reg_at hm' 27).trans g27)
  · unfold bLv bPw slS iR
    rw [MergeInPlace.u64_frame f112, lvToNat hlv hl28, Rotate.reg_at hm' 1,
      show mh.reg 24 = mh.reg (Fin.ofNat 32 24) from rfl, g24, lvToNat hlv hl28]
    have := lvLog2 hlv hl28
    omega

theorem B9057.leaf_1a18_3 : LeafGoal B9057.plan B9057.plan.cuts[188]! (B9057.plan.leaves addr% B9057 + 0x1a18)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, hpre, hpc, hcom, hlv, hsl, hit, hr⟩ := lvF_iff.mp hA
  simp only [Lv.done, Bool.false_eq_true, if_false] at hit
  have hl28 := lvLen hpre
  obtain ⟨g9, g18, g22, g24, g27⟩ := lvH_regs hr
  have v24 : (Sym.var 24).eval (envF cfg m mh) = w (lS m D g) := by
    rw [Sym.eval_var, envF_vars cfg m mh _ (by decide)]; exact g24
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_lit, v24] at hc0
  have h512 : lS m D g < 512 := by
    have := C10553.lS_bounds hlv
    simp only [BitVec.ult, w, BitVec.toNat_ofNat] at hc0; simp at hc0; omega
  refine ⟨by simp, by dsimp only; unfold bLv; rw [lvH_b24 hlv hl28 g24]; have := lvLog2 hlv hl28; omega,
    fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have f112 := lvU64Val hm' (by decide) (off := 112) rfl (by decide) v24
  exit_intro
  all_goals dsimp only
  · exact he
  · exact lvH_pw hpre he hst.1 hlv h512 (lvH_pwS0 hm' (by decide) hsl (by rfl) f112)
      (lvItems_keep hst.2 hit) (by rw [Rotate.reg_at hm' 1]; rfl) (by rw [Rotate.reg_at hm' 10]; rfl)
      ((Rotate.reg_at hm' 9).trans g9) ((Rotate.reg_at hm' 22).trans g22) ((Rotate.reg_at hm' 27).trans g27)
  · unfold bLv bPw slS iR
    rw [MergeInPlace.u64_frame f112, lvToNat hlv hl28, Rotate.reg_at hm' 1,
      show mh.reg 24 = mh.reg (Fin.ofNat 32 24) from rfl, g24, lvToNat hlv hl28]
    have := lvLog2 hlv hl28
    omega
end ZesuExec.Fn.SortBlock.C9057
