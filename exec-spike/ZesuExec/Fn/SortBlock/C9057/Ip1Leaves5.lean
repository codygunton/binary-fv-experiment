import ZesuExec.Fn.SortBlock.C9057.Ip1Leaves4

/-!
# `sort.block.block__anon_9057`: into the pull loop (S28, P2; plan 303, 305)

`pull[0]`'s head into its first count (`B9057+0x35d4` → `B9057+0x36a0`, from `SPl`) and the frame copy
of `items[find - a - 1]` at 12808 (`B9057+0x36a0` → `B9057+0x36f0`, from `SEj`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR w_ult w_add)

set_option maxRecDepth 8000

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

/-- The saved registers' slots lie above the frame copies. -/
theorem cp_not_saved2 {j : Nat} (hj : j < 12900) : j ∉ savedOffs cfg := by
  simp only [savedOffs, cfg, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, not_exists, not_and]
  intro s hs t ht
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-! ## The frame copy at 12808 (`SEj`) -/

/-- The run's three stores (newest first). -/
def cpG : List Write :=
  [⟨0, 12824, 8, .init 1 16 8⟩, ⟨0, 12816, 8, .init 1 8 8⟩, ⟨0, 12808, 8, .init 1 0 8⟩]

theorem memByte_cpG {env : Env} {j : Nat} (hj : j < 24) : memByte env cpG 0 (12808 + j) = env.byte0 1 j := by
  unfold memByte cpG
  by_cases h1 : 16 ≤ j
  · simp [List.find?, Write.covers, show 12824 ≤ 12808 + j by omega, show 12808 + j < 12832 by omega]
    rw [byteOf_init8' (by omega), show 16 + (12808 + j - 12824) = j by omega]
  by_cases h2 : 8 ≤ j
  · simp [List.find?, Write.covers, show ¬ 12824 ≤ 12808 + j by omega, show 12816 ≤ 12808 + j by omega,
      show 12808 + j < 12824 by omega]
    rw [byteOf_init8' (by omega), show 8 + (12808 + j - 12816) = j by omega]
  · simp [List.find?, Write.covers, show ¬ 12824 ≤ 12808 + j by omega, show ¬ 12816 ≤ 12808 + j by omega,
      show 12808 + j < 12816 by omega]
    rw [byteOf_init8' (by omega)]; congr 1; omega

theorem memByte_cpG_out {env : Env} {j : Nat} (hj : j < 12808 ∨ 12832 ≤ j) :
    memByte env cpG 0 j = env.byte0 0 j := by
  unfold memByte cpG
  rcases hj with hj | hj
  · simp [List.find?, Write.covers, show ¬ 12824 ≤ j by omega, show ¬ 12816 ≤ j by omega,
      show ¬ 12808 ≤ j by omega]
  · simp [List.find?, Write.covers, show ¬ j < 12824 + 8 by omega, show ¬ j < 12816 + 8 by omega,
      show ¬ j < 12808 + 8 by omega]

section
variable {m mh m' : Machine} {lS : SState}

theorem ejStep (h : Pre cfg m) (hc : Common cfg m mh) (hm : Match (envEj m mh) lS m')
    (hso : SameOutside (InWritable (envEj m mh) SEj) mh m') (hreg : lS.regions.length = 2)
    (hw : lS.mem = cpG) :
    (∀ o < 24, m'.mem (frame cfg m + w (12808 + o)) =
      some ((mh.mem (mh.reg (Fin.ofNat 32 24) + w (24 * (mh.reg (Fin.ofNat 32 11)).toNat) + w o)).getD 0)) ∧
    (∀ j < cfg.fs, j < 12808 ∨ 12832 ≤ j → m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) ∧
    ∀ x, (¬ ∃ j < cfg.fs, x = frame cfg m + w j) → m'.mem x = mh.mem x := by
  have hb0 : (envEj m mh).base 0 = frame cfg m := by simp [envEj, entryEnv, Env.base]
  refine ⟨fun o ho => ?_, fun j hj hout => ?_, fun x hx => ?_⟩
  · have := hm.mem 0 (12808 + o) (by omega) (by simp [envEj, entryEnv, Env.size, cfg_fs]; omega)
    rw [hw, memByte_cpG ho, hb0] at this
    rw [this]
    simp [envEj, entryEnv, Env.byte0, Env.base]
  · have := hm.mem 0 j (by omega) (by simpa [envEj, entryEnv, Env.size] using hj)
    rw [hw, memByte_cpG_out hout, hb0] at this
    rw [this]
    simp only [Env.byte0, envEj, entryEnv, List.getD_cons_zero]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (el_frame h hc hj)
    simp [hb]
  · by_cases hW : InWritable (envEj m mh) SEj x
    · obtain ⟨r, R, j, hR, hRw, hj, rfl⟩ := hW
      rcases (show r = 0 ∨ r = 1 ∨ 2 ≤ r by omega) with rfl | rfl | hr
      · exact absurd ⟨j, by simpa [envEj, entryEnv, Env.size] using hj, by rw [hb0]⟩ hx
      · simp [SEj, entryState, elemR] at hR; subst hR; simp at hRw
      · simp only [SEj, entryState] at hR
        rw [List.getElem?_eq_none (by simp; omega)] at hR; cases hR
    · exact hso x hW

end

theorem B9057.leaf_36a0_2 : LeafGoal B9057.plan B9057.plan.cuts[305]! (B9057.plan.leaves addr% B9057 + 0x36a0)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i4F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hF16 := iF_lt hlv hL5 hsq (lvLen hpre)
  have hl28 := lvLen hpre
  have hLn := (C10553.lS_bounds hlv).2
  have hFL : iF m D g s ≤ lS m D g := ipFind_le hsq hL5
  have hB := bI1_112 hsl (by simp [P3.slots, i3L, i3P, i3D, i1B]) hlv hl28
  have hr' := hr
  simp only [P3.regs, RegsAre] at hr'
  obtain ⟨g11, g12, g13, g20, g23, g24, g27, -⟩ := hr'
  have v : ∀ i, (envEj m mh).vars i = mh.reg (Fin.ofNat 32 i) := fun _ => rfl
  have s12688 : (Sym.init 0 12688 8).eval (envEj m mh) = w 0 :=
    C10553.init_frame (fun _ => by simp [envEj, entryEnv, Env.byte0, Env.base])
      (hsl.get (by simp [P3.slots, i3L, i3P, i3D, ipPull]))
  have e1 : w (iF m D g s - 1) - w a + BitVec.ofNat 64 1 = w (iF m D g s - a) := by
    rw [w_sub' (by omega) (by omega), show BitVec.ofNat 64 1 = w 1 from rfl, w_add,
      show iF m D g s - 1 - a + 1 = iF m D g s - a by omega]
  have e0 : w (iF m D g s - a) - w 0 = w (iF m D g s - a) := by
    rw [w_sub' (by omega) (by omega), Nat.sub_zero]
  have s2 : w (iF m D g s) - w a = w (iF m D g s - a) := w_sub' (by omega) (by omega)
  have nz : w (iF m D g s - a) ≠ 0 := w_ne0 (by omega) (by omega)
  have dv : w (iF m D g s - a) / w (iF m D g s - a) = w 1 := by
    rw [wdivN (by omega) (by omega), Nat.div_self (by omega)]
  have lt1 : (if (w 1).ult (BitVec.ofNat 64 1) then (1 : Word) else 0) = 0 := rfl
  refine ⟨by simp, by dsimp only; unfold bPl; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨Gc, hi, hs⟩ := hP
  obtain ⟨hcp, hfr, hout⟩ := ejStep hpre hcom hm' hso rfl rfl
  have hb0 : (envEj m mh).base 0 = frame cfg m := by simp [envEj, entryEnv, Env.base]
  have hsp2 : m'.reg 2 = mh.reg 2 := by
    rw [← hm'.regs 2]; show Sym.eval _ (Sym.ptr 0 0) = _
    simp [Sym.eval, hb0, hcom.2.1]
  have hsp8 : m'.reg 8 = mh.reg 8 := by
    rw [← hm'.regs 8]; show Sym.eval _ (Sym.ptr 0 13104) = _
    rw [hcom.2.2.1]; simp only [Sym.eval, hb0]; unfold frame; exact ofInt_cancel _ _
  have hitems : ∀ e < len m, ∀ o < cfg.E,
      m'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)) :=
    fun e he o ho => hout _ fun ⟨j, hj, hq⟩ => items_not_frame hpre he ho hj hq
  have hcom' : Common cfg m m' := by
    refine common_frame hpre hcom (fun x hx => ?_) (fun j hj => ?_) hsp2 hsp8
    · by_cases hxf : ∃ j < cfg.fs, x = frame cfg m + w j
      · obtain ⟨j, hj, rfl⟩ := hxf
        by_cases hjc : 12808 ≤ j ∧ j < 12832
        · exact .inl ⟨j, hj, rfl, cp_not_saved2 (by omega)⟩
        · exact absurd (hfr j hj (by omega)) hx
      · exact absurd (hout x hxf) hx
    · by_cases hjc : 12808 ≤ j ∧ j < 12832
      · rw [show j = 12808 + (j - 12808) by omega, hcp _ (by omega)]; rfl
      · rw [hfr j hj (by omega)]; exact el_frame hpre hcom hj
  have hsl' : SlotsAre m' (frame cfg m) (P3.slots m g D s a .pl) :=
    slots_lo12760 (fun j hj => hfr j (by rw [cfg_fs]; omega) (by omega)) (by rfl) hsl
  have t11 : (mh.reg (Fin.ofNat 32 11)).toNat = iF m D g s - a := by
    rw [g11]; simp only [w, BitVec.toNat_ofNat]; omega
  have hbase : mh.reg (Fin.ofNat 32 24) + w (24 * (mh.reg (Fin.ofNat 32 11)).toNat) =
      ptr m + w (24 * (iF m D g s - a - 1)) := by
    rw [g24, t11, ip_pmk (by omega) (by omega), cfgE]
  have hv' : VCq m m' Gc (iF m D g s - a - 1) := by
    intro e he o ho
    obtain rfl : e = 0 := by omega
    simp only [cfgE] at ho
    rw [add_w_add, show 12808 + (cfg.E * 0 + o) = 12808 + o by simp [cfgE], hcp o ho, hbase, add_w_add]
    have := hs (iF m D g s - a - 1) (by omega) o (by simp only [cfgE]; omega)
    simp only [cfgE] at this
    rw [this]; rfl
  have g9' : m'.reg (Fin.ofNat 32 9) = w 1 := by
    rd hm' 9
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, g23, g20, g13, s12688, e1, e0, s2,
      nz, if_false, dv, lt1]
    exact BitVec.add_zero _
  have g18' : m'.reg (Fin.ofNat 32 18) = w (iF m D g s - a) := by
    rd hm' 18; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, g23, g20, e1]
  have g19' : m'.reg (Fin.ofNat 32 19) = w 1 := by
    rd hm' 19
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, g23, g20, g13, s12688, e1, e0, s2,
      nz, if_false, dv, lt1]
    rfl
  have g21' : m'.reg (Fin.ofNat 32 21) = w 0 := by rd hm' 21; exact s12688
  have g24' : m'.reg (Fin.ofNat 32 24) = pmk m 24 := by
    rd hm' 24
    simp only [ix24, Sym.eval_bin, Sym.eval_ptr, Sym.eval_var, Sym.eval_lit, BinOp.eval, v]
    rw [ix24_eval]
    simp only [envEj, entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
    rw [show BitVec.ofInt 64 0 = (0 : Word) from rfl,
      show ∀ x y : Word, x + y + 0 - y = x from fun x y => by
        show x + y + 0#64 - y = x; rw [BitVec.add_zero, BitVec.add_sub_cancel], g24]
  have k20 : m'.reg (Fin.ofNat 32 20) = w a := by rd hm' 20; simp only [Sym.eval_var, v, g20]
  have k23 : m'.reg (Fin.ofNat 32 23) = w (iF m D g s - 1) := by rd hm' 23; simp only [Sym.eval_var, v, g23]
  have k27 : m'.reg (Fin.ofNat 32 27) = ptr m := by rd hm' 27; simp only [Sym.eval_var, v, g27]
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i4F_iff.mpr ⟨g, D, s, a, hpre, he, hcom', hlv, ⟨hL5, hsq, ha1, haF⟩, hsl',
      ⟨Gc, hi, hs.keep hitems, hv'⟩, ⟨g9', g18', g19', k20, g21', k23, g24', k27, trivial⟩⟩
  · unfold bPl
    rw [bI1_112 hsl' (by simp [P3.slots, i3L, i3P, i3D, i1B]) hlv hl28, hB, rN1_w k20 (by omega),
      rN1_w g20 (by omega), u184 hsl' (by omega), u184 hsl (by omega)]
    omega

/-! ## `pull[0]`'s head into its first count (`B9057+0x35d4` → `B9057+0x36a0`, `SPl`) -/

theorem plU64Val {m mh m' : Machine} {ss : SState} (hm : Match (envPl m mh) ss m') (hr : 1 < ss.regions.length)
    {off : Nat} {sv : Sym} {v : Word} (hsl : C10553.slotR 1 off ss.mem = .val sv) (hfs : off + 8 ≤ 12680)
    (hv : sv.eval (envPl m mh) = v) : FrameU64 m' (frame cfg m) off v := by
  intro t ht
  have hb : (envPl m mh).base 1 = frame cfg m := by simp [envPl, entryEnv, Env.base]
  rw [← hb, hm.mem 1 (off + t) hr (by simp [envPl, entryEnv, Env.size]; omega), C10553.slotR_val hsl ht, hv]

set_option maxHeartbeats 400000 in
theorem B9057.leaf_35d4_4 : LeafGoal B9057.plan B9057.plan.cuts[303]! (B9057.plan.leaves addr% B9057 + 0x35d4)[4]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, hpre, hpc, hcom, hlv, hL, hsl, hP, hr⟩ := i3F_iff.mp hA
  obtain ⟨hL5, hsq, ha⟩ := hL
  have hz := i2_sizes hpre hlv hL5 hsq
  have hl28 := hz.2.2.2.2.2.2.2.1
  have hF16 := iF_lt hlv hL5 hsq hl28
  have hB := bI1_112 hsl (by simp [P2.slots, i3P, i3D, i1B]) hlv hl28
  have h11 : mh.reg (Fin.ofNat 32 11) = w (1 - a) := hr.1
  have h12 : mh.reg 12 = frame cfg m + w (12680 + 40 * a) := hr.2.1
  have r24 : mh.reg (Fin.ofNat 32 24) = pmk m 24 := hr.2.2.1
  have r27 : mh.reg (Fin.ofNat 32 27) = ptr m := hr.2.2.2.1
  have hb : ∀ x, (envPl m mh).byte0 0 x = (mh.mem (frame cfg m + w (12680 + 40 * a) + w x)).getD 0 := by
    intro x; simp [envPl, entryEnv, Env.byte0, Env.base, h12]
  have fv : ∀ {off : Nat} {v : Word}, (12680 + 40 * a + off, v) ∈ P2.slots m g D s a .ph →
      (Sym.init 0 off 8).eval (envPl m mh) = v := fun hm =>
    C10553.init_frame hb fun t ht => by rw [add_w_add, ← Nat.add_assoc]; exact hsl.get hm t ht
  have c0 := hc (.ltu (.init 0 8 8) (.init 0 0 8)) (by decide)
  have ha0 : a = 0 := by
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · rfl
    · exfalso
      simp only [SBool.eval] at c0
      rw [fv (off := 8) (v := w 0) (by simp [P2.slots, i3P, i3D, ipPull]),
        fv (off := 0) (v := w 0) (by simp [P2.slots, i3P, i3D, ipPull])] at c0
      exact absurd c0 (by decide)
  subst ha0
  have f0 := fv (off := 0) (v := w (iF m D g s - 1)) (by simp [P2.slots, i3P, i3D, ipPull])
  have f16 := fv (off := 16) (v := w (iF m D g s)) (by simp [P2.slots, i3P, i3D, ipPull])
  have h11' : rN1 mh 11 = 1 := by unfold rN1; rw [h11]; rfl
  refine ⟨by simp, by dsimp only; unfold bPf; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hfs : cfg.fs = 13104 := rfl
  have hb0 : (envPl m mh).base 0 = frame cfg m + w 12680 := by simp [envPl, entryEnv, Env.base, h12]
  have hb1 : (envPl m mh).base 1 = frame cfg m := by simp [envPl, entryEnv, Env.base]
  -- the bytes of `pull[0]` (region 0, not written)
  have hp0 : ∀ k < 40, m'.mem (frame cfg m + w (12680 + k)) = mh.mem (frame cfg m + w (12680 + k)) := by
    intro k hk
    have := hm'.mem 0 k (by decide) (by simp [envPl, entryEnv, Env.size]; omega)
    rw [hb0, add_w_add] at this
    rw [this]
    simp only [memByte, List.find?, Write.covers]
    simp only [Env.byte0, envPl, entryEnv, List.getD_cons_zero, h12, add_w_add]
    have hs := el_frame hpre hcom (j := 12680 + 40 * 0 + k) (by rw [hfs]; omega)
    obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp hs
    simp only [Nat.mul_zero, Nat.add_zero] at hb' ⊢
    simp [hb']
  have hout : ∀ x, (¬ ∃ j < 12680, x = frame cfg m + w j) → (¬ ∃ k < 40, x = frame cfg m + w (12680 + k)) →
      m'.mem x = mh.mem x := by
    intro x h1 h0
    refine hso x fun hW => ?_
    obtain ⟨r, R, j, hR, -, hj, hx⟩ := hW
    rcases (show r = 0 ∨ r = 1 ∨ 2 ≤ r by omega) with rfl | rfl | hr2
    · exact h0 ⟨j, by simpa [envPl, entryEnv, Env.size] using hj, by rw [hx, hb0, add_w_add]⟩
    · exact h1 ⟨j, by simpa [envPl, entryEnv, Env.size] using hj, by rw [hx, hb1]⟩
    · simp only [SPl, entryState] at hR
      rw [List.getElem?_eq_none (by simp; omega)] at hR; cases hR
  have fa : ∀ {j}, j < 13104 → (frame cfg m + w j).toNat = (frame cfg m).toNat + j :=
    fun hj => frame_addr hpre (by rw [hfs]; exact hj)
  have hframe_ne : ∀ {j k}, j < 13104 → k < 13104 → j ≠ k → frame cfg m + w j ≠ frame cfg m + w k :=
    fun hj hk hne he => hne (by have := congrArg BitVec.toNat he; rw [fa hj, fa hk] at this; omega)
  -- `pull[1]` (outside both regions)
  have hp1 : ∀ k < 40, m'.mem (frame cfg m + w (12720 + k)) = mh.mem (frame cfg m + w (12720 + k)) := by
    intro k hk
    refine hout _ (fun ⟨j, hj, he⟩ => hframe_ne (by omega) (by omega) (by omega) he)
      (fun ⟨k', hk', he⟩ => hframe_ne (by omega) (by omega) (by omega) he)
  have hpull : ∀ j, 12680 ≤ j → j < 12760 → m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
    intro j h1 h2
    by_cases h3 : j < 12720
    · have := hp0 (j - 12680) (by omega); rwa [show 12680 + (j - 12680) = j by omega] at this
    · have := hp1 (j - 12720) (by omega); rwa [show 12720 + (j - 12720) = j by omega] at this
  have hsl0 : SlotsAre mh (frame cfg m) (((i1B m g D ++ [(64, w (iB m D g s)), (72, w 0)]) ++
      ipPull m g D s) ++ [(88, w (b2e m g D s)), (96, w (b2s m g D s))]) := hsl
  have hpl : SlotsAre m' (frame cfg m) (ipPull m g D s) := by
    have hq : SlotsAre mh (frame cfg m) (ipPull m g D s) := hsl0.left.right
    have kp : ∀ {off : Nat} {v : Word}, 12680 ≤ off → off + 8 ≤ 12760 →
        FrameU64 mh (frame cfg m) off v → FrameU64 m' (frame cfg m) off v :=
      fun h1 h2 h t ht => by rw [hpull _ (by omega) (by omega)]; exact h t ht
    unfold ipPull at hq ⊢
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, -⟩ := hq
    exact ⟨kp (by omega) (by omega) q0, kp (by omega) (by omega) q1, kp (by omega) (by omega) q2,
      kp (by omega) (by omega) q3, kp (by omega) (by omega) q4, kp (by omega) (by omega) q5,
      kp (by omega) (by omega) q6, kp (by omega) (by omega) q7, kp (by omega) (by omega) q8,
      kp (by omega) (by omega) q9, trivial⟩
  have hsl' : SlotsAre m' (frame cfg m) (P3.slots m g D s 1 .pe) :=
    SlotsAre.append (SlotsAre.append (SlotsAre.append
      (plSlotsKeep hm' (by decide) (by rfl) hsl0.left.left) hpl)
      (plSlotsKeep hm' (by decide) (by rfl) hsl0.right))
      ⟨plU64Val hm' (by decide) rfl (by decide) (by simp only [Sym.eval_var, envPl, entryEnv_vars, h11]),
        plU64Val hm' (by decide) rfl (by decide) f16,
        plU64Val hm' (by decide) rfl (by decide) (by simp [Sym.eval, hb0]),
        plU64Val hm' (by decide) rfl (by decide) rfl, trivial⟩
  have hsp2 : m'.reg 2 = mh.reg 2 := by
    rw [← hm'.regs 2]; show Sym.eval _ (Sym.ptr 1 0) = _
    simp [Sym.eval, hb1, hcom.2.1]
  have hsp8 : m'.reg 8 = mh.reg 8 := by
    rw [← hm'.regs 8]; show Sym.eval _ (Sym.ptr 1 13104) = _
    rw [hcom.2.2.1]; simp only [Sym.eval, hb1]; unfold frame; exact ofInt_cancel _ _
  have hcom' : Common cfg m m' := by
    refine common_frame hpre hcom (fun x hx => ?_) (fun j hj => ?_) hsp2 hsp8
    · by_cases h1 : ∃ j < 12680, x = frame cfg m + w j
      · obtain ⟨j, hj, rfl⟩ := h1
        exact .inl ⟨j, by rw [hfs]; omega, rfl, cp_not_saved (by omega)⟩
      · by_cases h0 : ∃ k < 40, x = frame cfg m + w (12680 + k)
        · obtain ⟨k, hk, rfl⟩ := h0
          exact absurd (hp0 k hk) hx
        · exact absurd (hout x h1 h0) hx
    · by_cases h1 : j < 12680
      · have := hm'.mem 1 j (by decide) (by simp [envPl, entryEnv, Env.size]; omega)
        rw [hb1] at this; rw [this]; rfl
      · by_cases h2 : j < 12760
        · rw [hpull j (by omega) h2]; exact el_frame hpre hcom hj
        · rw [hout _ (fun ⟨j', hj', he⟩ => hframe_ne (by rw [hfs] at hj; omega) (by omega) (by omega) he)
            (fun ⟨k', hk', he⟩ => hframe_ne (by rw [hfs] at hj; omega) (by omega) (by omega) he)]
          exact el_frame hpre hcom hj
  have hitems : ∀ e < len m, ∀ o < cfg.E,
      m'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)) := fun e he o ho =>
    hout _ (fun ⟨j, hj, hq⟩ => items_not_frame hpre he ho (by rw [hfs]; omega) hq)
      (fun ⟨k, hk, hq⟩ => items_not_frame hpre he ho (by rw [hfs]; omega) hq)
  have hR' : RegsAre m' (P3.regs m g D s 1 .pe) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · rd hm' 11; exact f0
    · rd hm' 12; simp [Sym.eval, hb0]
    · rd hm' 13; exact f16
    · rd hm' 20; rfl
    · rd hm' 23; exact f0
    · rd hm' 24; simp only [Sym.eval_var, envPl, entryEnv_vars, r24]
    · rd hm' 27; simp only [Sym.eval_var, envPl, entryEnv_vars, r27]
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i4F_iff.mpr ⟨g, D, s, 1, hpre, he, hcom', hlv, ⟨hL5, hsq, Nat.le_refl 1, by omega⟩, hsl',
      lvItems_keep hitems hP, hR'⟩
  · have q20 : rN1 m' 20 = 1 := rN1_w hR'.2.2.2.1 (by omega)
    unfold bPf bPl
    rw [bI1_112 hsl' (by simp [P3.slots, i3L, i3P, i3D, i1B]) hlv hl28, hB, h11', q20, u184 hsl' (by omega)]
    omega

end ZesuExec.Fn.SortBlock.C9057
