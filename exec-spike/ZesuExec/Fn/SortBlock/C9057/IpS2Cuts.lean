import ZesuExec.Fn.SortBlock.C9057.IpS2Forms
import ZesuExec.Fn.SortBlock.C9057.LvElemCuts

/-!
# `sort.block.block__anon_9057`: segment 2's cut facts outside `SF` (S33)

`B9057+0x5340` starts in `SSw 21 11 11 11` (`sw_facts`: region 0 the A element `A.start + t` at
`s5 − 11`, region 1 the `buffer2` element `buffer2.start + t` at `a1 − 11`, `buffer2` below `A`).
`B9057+0x55f8` and `B9057+0x5664` start in `SIx`: region 1 the element `items[indexA]`
(`indexA < n ≤ A.start`), `s11 = items.ptr`.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe)

/-- `SIx`'s cut facts: the element `items[ix]` and the frame. -/
theorem s2ix_facts {X : Sym} {off : Machine → Word} {m mh : Machine} {G : Nat → Nat → Byte} {ix : Nat}
    (hp : Pre cfg m) (hc : Common cfg m mh) (hs : SliceIs cfg.E (len m) (ptr m) mh G)
    (he : ix < len m) (r27 : mh.reg 27 = ptr m) (hoff : off mh = w (24 * ix))
    (hX : X.eval (envIx off m mh) = off mh) :
    Env.WF (envIx off m mh) (SIx X) ∧ Match (envIx off m mh) (SIx X) mh := by
  have hl28 : len m < 2 ^ 28 := by have := hp.2.2.2.1; simp only [cfgE] at this; omega
  have hbase : mh.reg 27 + off mh = ptr m + w (24 * ix) := by rw [r27, hoff]
  have hia : ∀ j < 24, (ptr m + w (24 * ix + j)).toNat = (ptr m).toNat + (24 * ix + j) :=
    fun j hj => item_addr hp he (by simp only [cfgE]; omega)
  have hb0 := hia 0 (by decide)
  rw [Nat.add_zero] at hb0
  have hfs := cfg.fs_le
  obtain ⟨-, h2, h8, -, hpres, -⟩ := hc
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack hp
  have hram := pre_ram hp
  have hd := hp.2.2.2.2.2.2.1
  simp only [cfgE] at hram hd
  refine ⟨?_, ?_⟩
  · unfold envIx SIx
    rw [hbase]
    refine entry_wf (m := mh) [((frame cfg m, cfg.fs), frameR cfg), ((ptr m + w (24 * ix), 24), elemR)]
      ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl)
      · exact frame_regionOk hp
      · refine ⟨by simp [elemR], by simp [elemR, Nat.mod_one], ?_⟩
        simp only [elemR, Bool.false_eq_true, if_false, Machine.readable, Machine.inRange, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq]
        refine .inr ⟨by omega, ?_⟩
        have : 24 * ix + 24 ≤ 24 * len m := by omega
        omega
    · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_singleton, forall_eq,
        List.not_mem_nil, List.Pairwise.nil, and_true, Disjoint]
      refine ⟨?_, fun _ h => h.elim⟩
      unfold Disjoint at hd; simp only at hd
      have : 24 * ix + 24 ≤ 24 * len m := by omega
      omega
  · refine entry_match (fun i _ s hs' => ?_) (fun r' j hr' hj => ?_) (by simp)
    · by_cases e2 : i.val = 2
      · simp only [e2, if_true, Option.some.injEq] at hs'; subst hs'
        have : i = 2 := Fin.ext e2
        subst this; simp [Sym.eval, entryEnv, Env.base, h2]
      by_cases e8 : i.val = 8
      · simp only [e2, e8, if_true, if_false, Option.some.injEq, show (8 : Nat) ≠ 2 by decide] at hs'
        subst hs'
        have : i = 8 := Fin.ext e8
        subst this
        simp only [Sym.eval_ptr, entryEnv, Env.base, List.getD_cons_zero]
        rw [show mh.reg 8 = m.reg 2 from h8]; unfold frame; exact ofInt_cancel _ _
      by_cases e27 : i.val = 27
      · simp only [e2, e8, e27, if_true, if_false, Option.some.injEq, show (27 : Nat) ≠ 2 by decide,
          show (27 : Nat) ≠ 8 by decide] at hs'
        subst hs'
        have : i = 27 := Fin.ext e27
        subst this
        show (Sym.bin .sub (.ptr 1 0) X).eval (envIx off m mh) = mh.reg 27
        rw [Sym.eval_bin, hX]
        simp only [Sym.eval_ptr, BinOp.eval, envIx, entryEnv, Env.base, List.getD_cons_succ,
          List.getD_cons_zero]
        rw [show BitVec.ofInt 64 0 = (0 : Word) from rfl]
        show mh.reg 27 + off mh + 0#64 - off mh = mh.reg 27
        rw [BitVec.add_zero, BitVec.add_sub_cancel]
      · simp [e2, e8, e27] at hs'
    · simp at hr'
      rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl
      · have hj' : j < cfg.fs := by simpa [entryEnv, Env.size] using hj
        simp only [entryEnv, Env.base, List.getD_cons_zero]
        rw [frame_eq_low hp hj']; exact hpres _ (by omega)
      · have hj' : j < 24 := by simpa [entryEnv, Env.size] using hj
        simp only [entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero, hbase, add_w_add]
        exact slice_some hs (by simp only [cfgE]; omega)

section
variable {m mh : Machine}

/-- The pair's numbers from `PairOk`. -/
theorem s2_pair {x : Vars} {G1 Gp : Nat → Nat → Byte} (h : S2Ctx m x G1 Gp) :
    0 < yK m x ∧ ya m x ≤ ymA m x ∧ ymA m x < ye m x ∧ yn m x ≤ ya m x ∧
      yb2s m x ≤ (s2P m x).b2e ∧ (s2P m x).b2e ≤ ya m x ∧
      (yb2s m x < (s2P m x).b2e → yn m x ≤ yb2s m x ∧ yK m x ≤ (s2P m x).b2e - yb2s m x) := by
  obtain ⟨-, -, hP⟩ := h
  obtain ⟨-, -, -, -, -, h1, h2, h3, h4, h5, h6, h7, -⟩ := hP
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- `B9057+0x5340` in `SSw 21 11 11 11`. -/
theorem s2b98_cut (hA : (s2F .b98).A m mh) :
    Env.WF (envSw 21 11 11 11 m mh) (SSw 21 11 11 11) ∧ Match (envSw 21 11 11 11 m mh) (SSw 21 11 11 11) mh ∧
      RodataLoaded zesuImage mh ∧ mh.pc.toNat = S2.pc .b98 := by
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, -, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, G, hctx, hs, -, -, ht, hf, hb2⟩ := hP
  obtain ⟨hK, hamA, hmAe, -, -, hb2a, hb2K⟩ := s2_pair hctx
  obtain ⟨-, -, hel, -⟩ := C10553.pair_bounds hlv hip.2.2
  have hfA : yf m x ≤ ymA m x - ya m x := Nat.mod_le _ _
  have hel' : ye m x ≤ len m := hel
  have hfK : yf m x < yK m x := Nat.mod_lt _ hK
  have hK2 := (hb2K hb2).2
  simp only [S2.regs, RegsAre] at hr
  obtain ⟨-, -, r11, -, r21, -⟩ := hr
  have ⟨wf, mt⟩ := sw_facts (rX := 21) (rY := 11) hpre hcom hs (x := yb2s m x + x 10)
    (y := ya m x + x 10) (by omega) (by omega) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) r21 r11
  exact ⟨wf, mt, hcom.1, hpc⟩

/-- `B9057+0x55f8` in `SIx (24·a3)`. -/
theorem s2e50_cut (hA : (s2F .e50).A m mh) :
    Env.WF (envIx ixHead m mh) (SIx (ix24 13)) ∧ Match (envIx ixHead m mh) (SIx (ix24 13)) mh ∧
      RodataLoaded zesuImage mh ∧ mh.pc.toNat = S2.pc .e50 := by
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, -, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Ch, G, hctx, hs, -, -, -, hix⟩ := hP
  obtain ⟨-, hamA, hmAe, hna, -⟩ := s2_pair hctx
  obtain ⟨-, -, hel, -⟩ := C10553.pair_bounds hlv hip.2.2
  have hl28 : len m < 2 ^ 28 := by have := hpre.2.2.2.1; simp only [cfgE] at this; omega
  simp only [S2.regs, RegsAre] at hr
  obtain ⟨-, -, r13, -, -, -, -, -, r27, -⟩ := hr
  have he : x 9 < len m := by have hel' : ye m x ≤ len m := hel; omega
  have hoff : ixHead mh = w (24 * x 9) := by
    simp only [ixHead]; rw [show (13 : Fin 32) = Fin.ofNat 32 13 from rfl, r13]
    simp only [w, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have hX : (ix24 13).eval (envIx ixHead m mh) = ixHead mh := by
    simp only [ix24, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envIx, entryEnv_var]
    rw [ix24_eval]; rfl
  have ⟨wf, mt⟩ := s2ix_facts hpre hcom hs he r27 hoff hX
  exact ⟨wf, mt, hcom.1, hpc⟩

/-- `B9057+0x5664` in `SIx (s6 − s5)`. -/
theorem s2ebc_cut (hA : (s2F .ebc).A m mh) :
    Env.WF (envIx ixRet m mh) (SIx (.bin .sub (.var 22) (.var 21))) ∧
      Match (envIx ixRet m mh) (SIx (.bin .sub (.var 22) (.var 21))) mh ∧
      RodataLoaded zesuImage mh ∧ mh.pc.toNat = S2.pc .ebc := by
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, -, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Ch, G, hctx, hs, -, -, -, hix, -⟩ := hP
  obtain ⟨-, hamA, hmAe, hna, -⟩ := s2_pair hctx
  obtain ⟨-, -, hel, -⟩ := C10553.pair_bounds hlv hip.2.2
  have hl28 : len m < 2 ^ 28 := by have := hpre.2.2.2.1; simp only [cfgE] at this; omega
  simp only [S2.regs, s2RollR, RegsAre, List.cons_append, List.nil_append] at hr
  obtain ⟨-, -, r21, r22, -, -, -, -, -, -, r27, -⟩ := hr
  have he : x 9 < len m := by have hel' : ye m x ≤ len m := hel; omega
  have hoff : ixRet mh = w (24 * x 9) := by
    simp only [ixRet]
    rw [show (22 : Fin 32) = Fin.ofNat 32 22 from rfl, show (21 : Fin 32) = Fin.ofNat 32 21 from rfl, r21, r22]
    apply BitVec.eq_of_toNat_eq
    simp only [w, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hX : (Sym.bin .sub (.var 22) (.var 21)).eval (envIx ixRet m mh) = ixRet mh := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, envIx, entryEnv_var]; rfl
  have ⟨wf, mt⟩ := s2ix_facts hpre hcom hs he r27 hoff hX
  exact ⟨wf, mt, hcom.1, hpc⟩

end

end ZesuExec.Fn.SortBlock.C9057
