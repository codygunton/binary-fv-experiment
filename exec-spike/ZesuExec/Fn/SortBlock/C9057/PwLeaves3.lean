import ZesuExec.Fn.SortBlock.C9057.PwLeaves2
import ZesuExec.Fn.SortBlock.C9057.LvElemCuts

/-!
# `sort.block.block__anon_9057`: `mergeExternal`'s outer head (programme plan S28)

`B9057+0x3370` (`oh`) → `B9057+0x33c0` (`ih`, `t = 0`): the destination `&items[a+ai+bi]`, the cache
element `&cache[ai]`, `B`'s element `&items[b+bi]`, `B`'s count left `b + bi - e`.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (Sorted)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe pn0 pnn pfl neg)

set_option maxRecDepth 4000

/-- `24·n` as the compiler computes it: `(n << 5) - (n << 3)`. -/
theorem w24 (n : Nat) (hn : n < 2 ^ 58) :
    w n <<< ((BitVec.ofNat 64 5).toNat % 64) - w n <<< ((BitVec.ofNat 64 3).toNat % 64) = w (24 * n) := by
  rw [show (BitVec.ofNat 64 5).toNat % 64 = 5 from rfl, show (BitVec.ofNat 64 3).toNat % 64 = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, w, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- A register times 24 plus a base. -/
theorem w24_add {env : Env} {b : Sym} {r n : Nat} {vb : Word} (hb : b.eval env = vb)
    (hr : (Sym.var r).eval env = w n) (hn : n < 2 ^ 58) :
    (Sym.bin .add b (.bin .sub (.bin .sll (.var r) (.lit 5)) (.bin .sll (.var r) (.lit 3)))).eval env =
      vb + w (24 * n) := by
  simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, hb, hr]; rw [w24 n hn]

theorem B9057.leaf_3370_0 : LeafGoal B9057.plan B9057.plan.cuts[232]! (B9057.plan.leaves addr% B9057 + 0x3370)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨hms, hj, hai, hbi⟩, hr⟩ := pwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨r18, r21, r23, r25, r27, -⟩ := hr
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s248 : (Sym.init 0 248 8).eval (envF cfg m mh) = ptr m := lvSlot hsl (by simp [Pw.slots, pwS1, pwS0, lvBase])
  have c392 : (Sym.ptr 0 392).eval (envF cfg m mh) = cbase m := by
    rw [Sym.eval_ptr]; simp [envF, entryEnv, Env.base, cbase, w]
  have hpe : iS 384 m mh = pe m D g j := by
    unfold iS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl (off := 384) (v := w (pe m D g j)) (by simp [Pw.slots, pwS1]))]
    exact C10553.w_toNat (by omega)
  refine ⟨by simp, by dsimp only; unfold bIn bPw; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hms' : MS m m' D g j ai (bi + 0) := by
    obtain ⟨Gc, Gm, hinv, hs, hc', hout, hI, h1, h2⟩ := hms
    exact ⟨Gc, Gm, hinv, hs.keep fun _ _ _ _ => hall _, hc'.keep fun _ _ _ _ => hall _, hout, hI, h1, h2⟩
  have g23 : m'.reg (Fin.ofNat 32 23) = w (pa m D g j + ai + bi) := (Rotate.reg_at hm' 23).trans r23
  exit_intro
  all_goals dsimp only
  · exact he
  · refine pwF_iff.mpr ⟨g, D, j, ai, bi, 0, hpre, he, hcom', hlv, h512, hsl', ⟨hms', hj, hai, by omega⟩, ?_⟩
    simp only [Pw.regs, RegsAre, Nat.add_zero]
    refine ⟨?_, ?_, (Rotate.reg_at hm' 18).trans r18, ?_, ?_, (Rotate.reg_at hm' 21).trans r21, g23,
      (Rotate.reg_at hm' 25).trans r25, ?_, (Rotate.reg_at hm' 27).trans r27, trivial⟩
    · rw [Rotate.reg_at hm' 9]
      exact w24_add s248 (by rw [Sym.eval_var, v 23 (by decide), r23]) (by omega)
    · rw [Rotate.reg_at hm' 10]; rfl
    · rw [Rotate.reg_at hm' 19]
      exact w24_add c392 (by rw [Sym.eval_var, v 27 (by decide), r27]) (by omega)
    · rw [Rotate.reg_at hm' 20]
      exact w24_add s248 (by rw [Sym.eval_var, v 21 (by decide), r21]) (by omega)
    · rw [Rotate.reg_at hm' 26]
      show (Sym.bin .add (.var 18) (.var 21)).eval _ = _
      simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 18 (by decide), v 21 (by decide), r18, r21, neg]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, w, BitVec.toNat_ofNat]
      omega
  · have hpe' : iS 384 m m' = pe m D g j := by
      unfold iS
      rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 384) (v := w (pe m D g j)) (by simp [Pw.slots, pwS1]))]
      exact C10553.w_toNat (by omega)
    have hS := pwSlS (L := [(368, _), (376, _), (384, _)]) (by simpa [Pw.slots, pwS1] using hsl) hlv hl28
    have hS' := pwSlS (L := [(368, _), (376, _), (384, _)]) (by simpa [Pw.slots, pwS1] using hsl') hlv hl28
    unfold bIn bPw wM iR
    rw [hS, hS', hpe, hpe']
    simp only [g23, r23]
    rw [show m'.reg (Fin.ofNat 32 10) = 0 by rw [Rotate.reg_at hm' 10]; rfl, C10553.w_toNat (by omega)]
    simp
    omega

/-! ## `B9057+0x3314` (`lt(B.first, A.last)` false) → the pair already in order -/

/-- The pair sorted as it is (10553's `pair_sorted_keep`). -/
theorem pwSortedKeep {m : Machine} {g D j : Nat} {Gc : Nat → Nat → Byte} (hR : len m % D < D)
    (hinv : PInv cfg (G0 cfg m) (len m / D) (len m % D) D g j Gc) (hj2 : (2 * j + 2) * g ≤ D)
    (hab : pa m D g j < pb m D g j) (hbe : pb m D g j < pe m D g j)
    (h : ltR Gc (pb m D g j) (pb m D g j - 1) = false) :
    Sorted cfg.key (lvRows cfg.E Gc (len m / D) (len m % D) D (2 * g) j) := by
  obtain ⟨hA, hB⟩ := pinv_pair hinv hj2
  rw [lvRows_two Gc hR]
  have eA : lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j) =
      rowsAt cfg.E Gc (pa m D g j) (pb m D g j - pa m D g j) := rfl
  have eB : lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j + 1) =
      rowsAt cfg.E Gc (pb m D g j) (pe m D g j - pb m D g j) := by
    simp only [lvRows, C10553.pb, C10553.pe, show 2 * j + 1 + 1 = 2 * j + 2 by omega]
  rw [eA] at hA ⊢
  rw [eB] at hB ⊢
  obtain ⟨a, ha⟩ : ∃ a, pb m D g j - pa m D g j = a + 1 := ⟨pb m D g j - pa m D g j - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, pe m D g j - pb m D g j = b + 1 := ⟨pe m D g j - pb m D g j - 1, by omega⟩
  rw [ha, C10553.rowsAt_snoc] at hA ⊢
  rw [hb, C10553.rowsAt_cons] at hB ⊢
  have e : pa m D g j + a = pb m D g j - 1 := by omega
  rw [e] at hA ⊢
  exact pair_keep hA hB (pair_keep_all hA hB h)

theorem B9057.leaf_3314_0 : LeafGoal B9057.plan B9057.plan.cuts[230]! (B9057.plan.leaves addr% B9057 + 0x3314)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨⟨Gc, hinv, hs, hlt1, h10⟩, hj⟩, hr⟩ :=
    pwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  have hj2 := (C10553.pair_bounds hlv hj).2.2.2
  have hR : len m % D < D := Nat.mod_lt _ hlv.1
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨-, -, r23, r27, -⟩ := hr
  have s384 : (Sym.init 0 384 8).eval (envF cfg m mh) = w (pe m D g j) := lvSlot hsl (by simp [Pw.slots, pwS1])
  have hpe : iS 384 m mh = pe m D g j := by
    unfold iS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl (off := 384) (v := w (pe m D g j)) (by simp [Pw.slots, pwS1]))]
    exact C10553.w_toNat (by omega)
  have hS := pwSlS (L := [(368, _), (376, _), (384, _)]) (by simpa [Pw.slots, pwS1] using hsl) hlv hl28
  refine ⟨by simp, by dsimp only; unfold bIn bPw; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hsl1 : SlotsAre m' (frame cfg m) ((pwS0 m g D ++ [(368, pfl m D g j), (376, w (pnn m D g j))]) ++
      [(384, w (pe m D g j))]) := by simpa [Pw.slots, pwS1] using hsl'
  have g1 : m'.reg (Fin.ofNat 32 1) = w (pe m D g j) := (Rotate.reg_at hm' 1).trans s384
  exit_intro
  all_goals dsimp only
  · exact he
  · refine pwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, he, hcom', hlv, h512,
      by simpa [Pw.slots] using SlotsAre.left hsl1,
      ⟨⟨Gc, pinv_keep hR hinv hj2 (pwSortedKeep hR hinv hj2 (by omega) (by omega) hlt),
        hs.keep fun _ _ _ _ => hall _⟩, hj⟩, ?_⟩
    simp only [Pw.regs, RegsAre]
    exact ⟨g1, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · unfold bIn bPw iR
    rw [hS, hpe, show slS m m' = lS m D g from
      pwSlS (L := [(368, _), (376, _)]) (by simpa [Pw.slots] using SlotsAre.left hsl1) hlv hl28, g1,
      C10553.w_toNat (by omega)]
    omega

end ZesuExec.Fn.SortBlock.C9057
