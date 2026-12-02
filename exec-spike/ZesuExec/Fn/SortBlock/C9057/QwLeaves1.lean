import ZesuExec.Fn.SortBlock.C9057.PwLeaves1
import ZesuExec.Fn.SortBlock.C10553.QwLeavesG

/-!
# `sort.block.block__anon_9057`: the 4-way cache branch's quad ends (programme plan S28)

The quad merged (`qd` `B9057+0x1ab8`: `e` in `s9`; `qdm` `B9057+0x24b0`: `e` in slot 312): the next
quad's head `B9057+0x1afc` (`e < len`: 10553's `qwG_quad_next`, the next `numerator`), or the
4-way exit `B9057+0x349c` (every quad merged: `qinv_end`, group size `4g`; the first `nextLevel`
half: `decimal_step`, `numerator_step` of `2g`, 10553's `qwG_r14_*`, `qwG_r15_*`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR qv qn qf qs7 qfl QwOk)

set_option maxRecDepth 8000

section
variable {m mh : Machine} {g D j : Nat}

/-- `numerator` of the next quad: `s5 - ((s7 - 1) & D)` (10553's `qwG_n_next` with `2^28`). -/
theorem qwN (hlv : LvOk m g D) (hl : len m < 2 ^ 28) :
    w (qs7 m D g j) - (qfl m D g j + BitVec.ofNat 64 18446744073709551615 &&& w D) =
      w (qn m D g (j + 1) 0) := by
  have hD := hlv.1
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; have := hlv.2.2.1; omega
  have h3 := numAt_lt (R := C10553.sR m D) hD ((4 * j + 3) * g)
  have h4 := numAt_lt (R := C10553.sR m D) hD g
  have s3 := (C10553.quad_succ (m := m) (g := g) (j := j) hD 3).2
  simp only [show (3 : Nat) + 1 = 4 from rfl] at s3
  rw [C10553.qwG_qn_next, s3]
  simp only [qfl, qs7, qn, lR] at *
  rw [C10553.w_ite01, C10553.w_add, C10553.w_subcarry _ (by omega) (by omega) (fun h => by omega)]
  by_cases h : numAt (C10553.sR m D) D ((4 * j + 3) * g) + numAt (C10553.sR m D) D g < D <;>
    simp only [h, if_true, if_false] <;> congr 1 <;> omega

theorem qwR14hi (hlv : LvOk m g D) (hl : len m < 2 ^ 28) (h : D ≤ 2 * lR m D g) :
    w (lR m D g) <<< ((BitVec.ofNat 64 1).toNat % 64) - w D = w (lR m D (2 * g)) := by
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; have := hlv.2.2.1; omega
  have hn := numAt_lt (R := C10553.sR m D) hlv.1 g
  show _ = w (numAt (C10553.sR m D) D (2 * g))
  rw [C10553.shl1, (decAt_grp (S := 0) (g := g) (C10553.lv_sR hlv)).2, if_neg (by simp only [lR] at h; omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [lR] at *
  simp only [BitVec.toNat_sub, w, BitVec.toNat_ofNat]
  omega

/-- The slots of the 4-way exit from a quad end's. -/
theorem qwX_slots {m' : Machine} {lS' : SState} {L : List (Nat × Word)}
    (hm : Match (envF cfg m mh) lS' m') (hr : 0 < lS'.regions.length)
    (hsl : SlotsAre mh (frame cfg m) (Qw.slots m g D j .qd ++ L))
    (hk : ((lvBase m D).all fun p => lvKeepB lS'.mem p.1) = true)
    (h128 : FrameU64 m' (frame cfg m) 128 (w (lR m D (2 * g)))) :
    SlotsAre m' (frame cfg m) (Lv.slots m (2 * g) D .qx) :=
  SlotsAre.append (lvSlotsKeep hm hr hk (SlotsAre.left (L := lvBase m D) (SlotsAre.left (L := pwS0 m g D)
    (SlotsAre.left (L := qB m g D) (SlotsAre.left (L := qG m g D j) (SlotsAre.left hsl)))))) ⟨h128, trivial⟩

/-- The head's slots from a quad end's. -/
theorem qwE_qB {L : List (Nat × Word)} (hsl : SlotsAre mh (frame cfg m) (Qw.slots m g D j .qd ++ L)) :
    SlotsAre mh (frame cfg m) (qB m g D) :=
  SlotsAre.left (L := qB m g D) (SlotsAre.left (L := qG m g D j) (SlotsAre.left hsl))

/-- The quad's end is inside the items. -/
theorem qwE_le (hlv : LvOk m g D) (hq : QwOk m g D) (hj : 4 * j * g < D) : qv m D g j 4 ≤ len m := by
  have hR := C10553.lv_sR hlv
  have hle := quad_le hlv.2.2.2.1 hlv.2.2.2.2.2.2 (C10553.q4_le hlv hq) hj
  have := decAt_mono (S := C10553.sS m D) hR (show (4 * j + 4) * g ≤ D from hle)
  rw [decAt_D hR] at this
  have hl : len m = D * C10553.sS m D + C10553.sR m D := (Nat.div_add_mod _ _).symm
  simp only [qv, lv]; omega
end
/-- The 4-way exit's form from a merged level (`2g`, items `MInv (4g)`). -/
theorem qwX_tgt {m m' : Machine} {g D j : Nat} {Gc : Nat → Nat → Byte} (hpre : Pre cfg m)
    (hpc : m'.pc.toNat = addr% B9057 + 0x349c) (hcom : Common cfg m m') (hlv : LvOk m g D) (hq : QwOk m g D)
    (hge : len m ≤ qv m D g j 4) (hsl : SlotsAre m' (frame cfg m) (Lv.slots m (2 * g) D .qx))
    (hinv : QInv cfg (G0 cfg m) (len m / D) (len m % D) D g (j + 1) Gc)
    (hs : SliceIs cfg.E (len m) (ptr m) m' Gc) (r10 : m'.reg (Fin.ofNat 32 10) = w (lS m D (2 * g)))
    (r18 : m'.reg (Fin.ofNat 32 18) = w (len m)) (r22 : m'.reg (Fin.ofNat 32 22) = w D) :
    (lvF addr% B9057 + 0x349c .qx).A m m' := by
  refine lvF_iff.mpr ⟨2 * g, D, hpre, hpc, hcom, C10553.qwG_lvOk hlv hq, hsl, ?_, ?_⟩
  · simp only [Lv.done, if_true]
    rw [show 2 * (2 * g) = 4 * g by omega]
    exact ⟨Gc, qinv_end hlv.2.2.2.2.1 hinv (C10553.qwG_quad_last hlv hge), hs⟩
  · simp only [Lv.regs, RegsAre]; exact ⟨r10, r18, r22, trivial⟩

/-- The next quad's head form. -/
theorem qwH_tgt {m m' : Machine} {g D j : Nat} {Gc : Nat → Nat → Byte} (hpre : Pre cfg m)
    (hpc : m'.pc.toNat = addr% B9057 + 0x1afc) (hcom : Common cfg m m') (hlv : LvOk m g D) (hq : QwOk m g D)
    (hlt : qv m D g j 4 < len m) (hsl : SlotsAre m' (frame cfg m) (qB m g D))
    (hinv : QInv cfg (G0 cfg m) (len m / D) (len m % D) D g (j + 1) Gc)
    (hs : SliceIs cfg.E (len m) (ptr m) m' Gc) (r10 : m'.reg (Fin.ofNat 32 10) = w (qn m D g (j + 1) 0))
    (r22 : m'.reg (Fin.ofNat 32 22) = w D) (r24 : m'.reg (Fin.ofNat 32 24) = w (lS m D g))
    (r25 : m'.reg (Fin.ofNat 32 25) = w (qv m D g j 4)) : (qwF addr% B9057 + 0x1afc .head).A m m' := by
  refine qwF_iff.mpr ⟨g, D, j + 1, 0, 0, 0, hpre, hpc, hcom, hlv, ⟨hq, C10553.qwG_quad_next hlv hlt⟩, hsl,
    ⟨Gc, hinv, hs⟩, ?_⟩
  simp only [Qw.regs, RegsAre]
  exact ⟨r10, r22, r24, by rw [C10553.qwG_qv_next]; exact r25, trivial⟩

/-- The common facts of a quad end (`qd`, `qdm`): the slots it reads. -/
theorem qwE_slots {m mh : Machine} {g D j : Nat} {L : List (Nat × Word)}
    (hsl : SlotsAre mh (frame cfg m) (qG m g D j ++ [(360, w (qs7 m D g j)), (368, qfl m D g j)] ++ L)) :
    (Sym.init 0 104 8).eval (envF cfg m mh) = w (len m) ∧
    (Sym.init 0 112 8).eval (envF cfg m mh) = w (lS m D g) ∧
    (Sym.init 0 120 8).eval (envF cfg m mh) = w D ∧
    (Sym.init 0 128 8).eval (envF cfg m mh) = w (lR m D g) ∧
    (Sym.init 0 296 8).eval (envF cfg m mh) = w (2 * lS m D g) ∧
    (Sym.init 0 360 8).eval (envF cfg m mh) = w (qs7 m D g j) ∧
    (Sym.init 0 368 8).eval (envF cfg m mh) = qfl m D g j := by
  refine ⟨lvSlot hsl ?_, lvSlot hsl ?_, lvSlot hsl ?_, lvSlot hsl ?_, lvSlot hsl ?_, lvSlot hsl ?_,
    lvSlot hsl ?_⟩ <;> simp [qG, qB, pwS0, lvBase]

/-- The next `numerator` from slots 360, 368, 120 (or register 23 for `s7`). -/
theorem qwN_sym {m mh : Machine} {g D j : Nat} (hlv : LvOk m g D) (hl : len m < 2 ^ 28) {s7 : Sym}
    (s360 : (Sym.init 0 360 8).eval (envF cfg m mh) = w (qs7 m D g j))
    (h7 : s7.eval (envF cfg m mh) = qfl m D g j)
    (s120 : (Sym.init 0 120 8).eval (envF cfg m mh) = w D) :
    (Sym.bin .sub (.init 0 360 8) (.bin .and (.bin .add s7 (.lit 18446744073709551615))
      (.init 0 120 8))).eval (envF cfg m mh) = w (qn m D g (j + 1) 0) := by
  simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s360, h7, s120]
  exact qwN hlv hl

/-- The two `nextLevel` halves of the 4-way exit (`2·numerator_step ≥ D` or not). -/
theorem qwX_words {m mh : Machine} {g D : Nat} (hlv : LvOk m g D) (hl : len m < 2 ^ 28)
    (s128 : (Sym.init 0 128 8).eval (envF cfg m mh) = w (lR m D g))
    (s120 : (Sym.init 0 120 8).eval (envF cfg m mh) = w D)
    (s296 : (Sym.init 0 296 8).eval (envF cfg m mh) = w (2 * lS m D g)) :
    (D ≤ 2 * lR m D g →
      (Sym.bin .add (.init 0 296 8) (.lit 1)).eval (envF cfg m mh) = w (lS m D (2 * g)) ∧
      (Sym.bin .sub (.bin .sll (.init 0 128 8) (.lit 1)) (.init 0 120 8)).eval (envF cfg m mh) =
        w (lR m D (2 * g))) ∧
    (2 * lR m D g < D →
      (Sym.init 0 296 8).eval (envF cfg m mh) = w (lS m D (2 * g)) ∧
      (Sym.bin .sll (.init 0 128 8) (.lit 1)).eval (envF cfg m mh) = w (lR m D (2 * g))) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s296]; exact C10553.qwG_r15_hi hlv h
  · simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s128, s120]; exact qwR14hi hlv hl h
  · rw [s296]; exact C10553.qwG_r15_lo hlv h
  · simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s128]; exact C10553.qwG_r14_lo hlv h

theorem qwX_cond {m mh : Machine} {g D : Nat} (hlv : LvOk m g D) (hl : len m < 2 ^ 28)
    (s128 : (Sym.init 0 128 8).eval (envF cfg m mh) = w (lR m D g))
    (s120 : (Sym.init 0 120 8).eval (envF cfg m mh) = w D) {b : Bool}
    (hc : ((Sym.bin .sll (.init 0 128 8) (.lit 1)).eval (envF cfg m mh)).ult
      ((Sym.init 0 120 8).eval (envF cfg m mh)) = b) : (b = true ↔ 2 * lR m D g < D) := by
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; have := hlv.2.2.1; omega
  have hn := numAt_lt (R := C10553.sR m D) hlv.1 g
  have e1 : (Sym.bin .sll (.init 0 128 8) (.lit 1)).eval (envF cfg m mh) = w (2 * lR m D g) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s128]; exact C10553.shl1 _
  have hn' : lR m D g < D := hn
  rw [e1, s120, C10553.w_ult (by omega) (by omega)] at hc
  subst hc; simp

end ZesuExec.Fn.SortBlock.C9057
