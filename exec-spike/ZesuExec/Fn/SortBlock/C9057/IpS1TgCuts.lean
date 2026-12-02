import ZesuExec.Fn.SortBlock.C9057.IpS1Cuts
import ZesuExec.Fn.SortBlock.C9057.QwCpy

/-!
# `sort.block.block__anon_9057`: the tagging loop's start state (S33 segment 1)

`B9057+0x5118` (`IpS1Forms.lean`, phase `tg`) starts in `STg`: region 0 the element `items[index]`
(`s11 = items.ptr` its base less `24·a2`), region 1 the tag `items[indexA]` at `a1 − 11`, region 2
the frame. `tg_facts` is the cut fact (as `sw_facts` of `SSw`), `tgStep` the step of a run that
exchanges the two elements (as `swStep`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe)

section
variable {m mh : Machine}

/-- `STg`'s cut facts: the elements `items[x]` (region 0) and `items[y]` (region 1), `y < x`. -/
theorem tg_facts {x y : Nat} {G : Nat → Nat → Byte} (hpre : Pre cfg m) (hcom : Common cfg m mh)
    (hs : SliceIs cfg.E (len m) (ptr m) mh G) (hxy : y < x) (hx : x < len m)
    (r27 : mh.reg (Fin.ofNat 32 27) = ptr m) (r12 : mh.reg (Fin.ofNat 32 12) = w x)
    (r11 : mh.reg (Fin.ofNat 32 11) = ip m y + w 11) :
    Env.WF (envTg m mh) STg ∧ Match (envTg m mh) STg mh := by
  obtain ⟨L1, L2, L3, L4, L5⟩ := el_layout hpre
  have hl28 : len m < 2 ^ 28 := by have := hpre.2.2.2.1; simp only [cfgE] at this; omega
  have ex := el_ip hpre (m := m) (e := x) hx
  have ey := el_ip hpre (m := m) (e := y) (by omega)
  have c0 : mh.reg (Fin.ofNat 32 27) + w (24 * (mh.reg (Fin.ofNat 32 12)).toNat) = ip m x := by
    rw [r27, r12, ip]; simp only [w, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have c1 : mh.reg (Fin.ofNat 32 11) - w 11 = ip m y := by rw [r11]; exact BitVec.add_sub_cancel _ _
  have hfs := cfg.fs_le
  obtain ⟨-, h2, h8, -, hpres, -⟩ := hcom
  refine ⟨?_, ?_⟩
  · unfold envTg STg
    rw [c0, c1]
    refine entry_wf (m := mh) [((ip m x, 24), elemW), ((ip m y, 24), elemW), ((frame cfg m, cfg.fs), frameR cfg)]
      ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl)
      · refine ⟨by simp [elemW], by simp [elemW, Nat.mod_one], ?_⟩
        simp only [elemW, if_true, Machine.writable, Machine.inRange, Bool.and_eq_true, decide_eq_true_eq]
        rw [ex]; omega
      · refine ⟨by simp [elemW], by simp [elemW, Nat.mod_one], ?_⟩
        simp only [elemW, if_true, Machine.writable, Machine.inRange, Bool.and_eq_true, decide_eq_true_eq]
        rw [ey]; omega
      · exact frame_regionOk hpre
    · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, forall_eq_or_imp, forall_eq,
        List.not_mem_nil, List.Pairwise.nil, and_true, Disjoint, false_implies, implies_true, ex, ey, cfg_fs]
      omega
  · refine entry_match (fun i _ s hs' => ?_) (fun r' j hr' hj => ?_) (by simp)
    · by_cases e27 : i.val = 27
      · simp only [STg, e27, if_true, Option.some.injEq] at hs'; subst hs'
        have : i = Fin.ofNat 32 27 := by apply Fin.ext; simp [Fin.ofNat]; omega
        subst this
        have hX : tgX.eval (envTg m mh) = w (24 * (mh.reg (Fin.ofNat 32 12)).toNat) := by
          simp only [tgX, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval]
          rw [show (envTg m mh).vars 12 = mh.reg (Fin.ofNat 32 12) from rfl, r12, w24 _ (by omega)]
          simp only [w, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
        show (Sym.bin .sub (.ptr 0 0) tgX).eval (envTg m mh) = mh.reg (Fin.ofNat 32 27)
        rw [Sym.eval_bin, hX]
        simp only [Sym.eval_ptr, BinOp.eval, envTg, entryEnv, Env.base, List.getD_cons_zero]
        rw [show BitVec.ofInt 64 0 = (0 : Word) from rfl]
        generalize mh.reg (Fin.ofNat 32 27) = a
        generalize w (24 * (mh.reg (Fin.ofNat 32 12)).toNat) = b
        rw [show a + b + (0 : Word) = a + b from BitVec.add_zero _, BitVec.add_sub_cancel]
      by_cases e11 : i.val = 11
      · simp only [STg, e27, e11, if_true, if_false, Option.some.injEq, show (11 : Nat) ≠ 27 by decide] at hs'
        subst hs'
        have : i = Fin.ofNat 32 11 := by apply Fin.ext; simp [Fin.ofNat]; omega
        subst this; exact el_ptrO rfl
      by_cases e2 : i.val = 2
      · simp only [STg, e27, e11, e2, if_true, if_false, Option.some.injEq, show (2 : Nat) ≠ 27 by decide,
          show (2 : Nat) ≠ 11 by decide] at hs'
        subst hs'
        have : i = 2 := Fin.ext e2
        subst this; exact (el_ptr0 rfl).trans h2.symm
      by_cases e8 : i.val = 8
      · simp only [STg, e27, e11, e2, e8, if_true, if_false, Option.some.injEq, show (8 : Nat) ≠ 27 by decide,
          show (8 : Nat) ≠ 11 by decide, show (8 : Nat) ≠ 2 by decide] at hs'
        subst hs'
        have : i = 8 := Fin.ext e8
        subst this
        refine el_ptrO (o := cfg.fs) ?_
        rw [show mh.reg 8 = m.reg 2 from h8]; rfl
      · simp [STg, e27, e11, e2, e8] at hs'
    · simp [STg] at hr'
      rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl
      · have : j < 24 := by simpa [envTg, entryEnv, Env.size] using hj
        simp only [envTg, entryEnv, Env.base, List.getD_cons_zero]
        rw [c0]; exact el_item_ok hpre hs hx j this
      · have : j < 24 := by simpa [envTg, entryEnv, Env.size] using hj
        simp only [envTg, entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
        rw [c1]; exact el_item_ok hpre hs (by omega) j this
      · have hj2 : j < cfg.fs := by simpa [envTg, entryEnv, Env.size] using hj
        have hp := hpres (cfg.stack - cfg.fs + j) (by omega)
        rw [← frame_eq_low hpre hj2] at hp
        simpa [envTg, entryEnv, Env.base] using hp

/-- A run from `STg` that exchanges its two elements (`swB`) and writes nothing of the frame, the
elements items `x ≠ y`: `Common`, the items exchanged (`swG`), every frame byte kept (`swStep`). -/
theorem tgStep {m' : Machine} {lS : SState} (h : Pre cfg m) (hc : Common cfg m mh)
    (hm : Match (envTg m mh) lS m') (hso : SameOutside (InWritable (envTg m mh) STg) mh m')
    (hlen : lS.regions.length = 3) (hsw : swB lS.mem = true)
    (hnf : (lS.mem.all fun x => x.r != 2) = true)
    (h2 : lS.reg 2 = .ptr 2 0) (h8 : lS.reg 8 = .ptr 2 cfg.fs)
    {x y : Nat} (hx : (envTg m mh).base 0 = ip m x) (hy : (envTg m mh).base 1 = ip m y)
    (hxl : x < len m) (hyl : y < len m) (hxy : x ≠ y)
    {G : Nat → Nat → Byte} (hI : SliceIs cfg.E (len m) (ptr m) mh G) :
    Common cfg m m' ∧ SliceIs cfg.E (len m) (ptr m) m' (swG G x y) ∧
      (∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) := by
  have hb2 : (envTg m mh).base 2 = frame cfg m := by simp [envTg, entryEnv, Env.base]
  have hm0 : ∀ r j, (envTg m mh).byte0 r j = (mh.mem ((envTg m mh).base r + w j)).getD 0 := fun _ _ => rfl
  simp only [swB, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hsw
  have hnf' : ∀ x ∈ lS.mem, x.r ≠ 2 := by
    simp only [List.all_eq_true, bne_iff_ne, ne_eq] at hnf; exact hnf
  have hw0 : ∀ j < 24, m'.mem (ip m x + w j) = some ((mh.mem (ip m y + w j)).getD 0) := by
    intro j hj
    have := MergeInPlace.mem_of_src hm (by omega) (by simp [envTg, entryEnv, Env.size]; omega) (hsw j hj).1
    rw [hx, hm0, hy] at this; exact this
  have hw1 : ∀ j < 24, m'.mem (ip m y + w j) = some ((mh.mem (ip m x + w j)).getD 0) := by
    intro j hj
    have := MergeInPlace.mem_of_src hm (by omega) (by simp [envTg, entryEnv, Env.size]; omega) (hsw j hj).2
    rw [hy, hm0, hx] at this; exact this
  have hfk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
    intro j hj
    have := hm.mem 2 j (by omega) (by simp [envTg, entryEnv, Env.size]; omega)
    rw [hb2, memByte_none hnf', hm0, hb2] at this
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (el_frame h hc hj)
    rw [this, hb]; rfl
  have hxN := itemN0 h hxl
  have hyN := itemN0 h hyl
  have hfit := pre_hfit h
  simp only [cfgE] at hxN hyN hfit
  have hch : ∀ a, m'.mem a ≠ mh.mem a → InRange (ip m x) 24 a ∨ InRange (ip m y) 24 a := by
    intro a ha
    by_cases hW : InWritable (envTg m mh) STg a
    · obtain ⟨k, R, j, hR, -, hj, rfl⟩ := MergeInPlace.inW_entry hW
      rcases k with _ | _ | _ | k
      · have hj' : j < 24 := by simpa using hj
        refine .inl ?_
        show InRange _ 24 ((envTg m mh).base 0 + w j); rw [hx]
        have := toNat_add_ofNat (b := ip m x) (j := j) (by simp only [ip]; omega)
        unfold InRange; rw [this]; omega
      · have hj' : j < 24 := by simpa using hj
        refine .inr ?_
        show InRange _ 24 ((envTg m mh).base 1 + w j); rw [hy]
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

end

/-- `B9057+0x5118` in `STg`: region 0 `items[A.start + f + t·K]`, region 1 the tag `items[t]`. -/
theorem s1tg_cut {pc : Nat} {m mh : Machine} (hA : (ip9BF pc .tg).A m mh) :
    Env.WF (envTg m mh) STg ∧ Match (envTg m mh) STg mh ∧ RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨g, D, j, s, t, hpre, hpc, hcom, hlv, ⟨hip, ht⟩, -, ⟨G1, Gc, -, -, hs, -⟩, hr⟩ := ip9BF_iff.mp hA
  obtain ⟨h1, h2, h3, h4, hl28, hpa, hK0, hK, hia0⟩ := ip9_bounds hpre hlv hip
  have hK0' : 0 < iK9 m g D s := hK0
  have htk : t ≤ t * iK9 m g D s := Nat.le_mul_of_pos_right t hK0'
  simp only [Ip9B.regs, RegsAre] at hr
  obtain ⟨-, r11, r12, -, r27, -⟩ := hr
  have hf : if9 m g D j s + t * iK9 m g D s < pb m D g j - ia m D g s j := by
    have h1' := Nat.div_add_mod (pb m D g j - ia m D g s j) (iK9 m g D s)
    have : (t + 1) * iK9 m g D s ≤ (pb m D g j - ia m D g s j) / iK9 m g D s * iK9 m g D s :=
      Nat.mul_le_mul_right _ ht
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [Nat.mul_comm] at h1'
    unfold if9; omega
  have ⟨wf, mt⟩ := tg_facts (x := ia m D g s j + if9 m g D j s + t * iK9 m g D s) (y := t) hpre hcom hs
    (by omega) (by omega) r27 r12 r11
  exact ⟨wf, mt, hcom.1, hpc⟩

end ZesuExec.Fn.SortBlock.C9057
