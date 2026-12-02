import ZesuExec.Fn.SortBlock.C9057.IpS2Forms
import ZesuExec.Fn.SortBlock.C9057.LvElemCuts

/-!
# `sort.block.block__anon_9057`: segment 2's cut facts outside `SF` (S33)

`B9057+0x5340` starts in `SSw 21 11 11 11` (`sw_facts`: region 0 the A element `A.start + t` at
`s5 − 11`, region 1 the `buffer2` element `buffer2.start + t` at `a1 − 11`, `buffer2` below `A`).
`B9057+0x55f8` and `B9057+0x5664` start in `SIx`: region 1 the element `items[indexA]`
(`indexA < n ≤ A.start`), `s11 = items.ptr`.
-/

namespace ZesuExec.Fn.SortBlock.C9057.S2
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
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
      RodataLoaded imageC mh ∧ mh.pc.toNat = S2.pc .b98 := by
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
      RodataLoaded imageC mh ∧ mh.pc.toNat = S2.pc .e50 := by
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, -, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Ch, G, hctx, hs, -, -, -, -, hix⟩ := hP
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
      RodataLoaded imageC mh ∧ mh.pc.toNat = S2.pc .ebc := by
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, -, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Ch, G, hctx, hs, -, -, -, -, hix, -⟩ := hP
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

/-! ## `B9057+0x578c`: the drop's `blockSwap` loop (`SD0` … `SD3`) -/

/-- Frame and distinct items `els` (24 bytes each, writable): well formed. -/
theorem s2els_wf {els : List Nat} {ov : Nat → Option Sym} {ks : List Write} (hp : Pre cfg m)
    (hlt : ∀ e ∈ els, e < len m) (hnd : els.Nodup) :
    Env.WF (entryEnv mh ((frame cfg m, cfg.fs) :: els.map (fun e => (ip m e, 24))))
      (entryState ov (frameR cfg :: els.map (fun _ => elemW)) ks) := by
  obtain ⟨L1, L2, L3, L4, L5⟩ := el_layout hp
  have hfs : cfg.fs = 13104 := cfg_fs
  have h := entry_wf (m := mh) (ov := ov) (ks := ks)
    (((frame cfg m, cfg.fs), frameR cfg) :: els.map (fun e => ((ip m e, 24), elemW))) ?_ ?_
  · simpa [List.map_map, Function.comp_def] using h
  · intro p hp'
    simp only [List.mem_cons, List.mem_map] at hp'
    rcases hp' with rfl | ⟨e, he, rfl⟩
    · exact frame_regionOk hp
    · have hel := hlt e he
      have ei := el_ip hp hel
      refine ⟨by simp [elemW], by simp [elemW, Nat.mod_one], ?_⟩
      simp only [elemW, if_true, Machine.writable, Machine.inRange, Bool.and_eq_true, decide_eq_true_eq]
      rw [ei]; constructor <;> omega
  · simp only [List.map_cons, List.map_map, Function.comp_def, List.pairwise_cons, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      have ei := el_ip hp (hlt e he)
      have := hlt e he
      unfold Disjoint; simp only; rw [ei, hfs]; omega
    · rw [List.pairwise_map]
      refine hnd.imp_of_mem fun {a b} ha hb hab => ?_
      have ea := el_ip hp (hlt a ha)
      have eb := el_ip hp (hlt b hb)
      have := hlt a ha; have := hlt b hb
      unfold Disjoint; simp only; rw [ea, eb]; omega

/-- Frame and items `els` with their bytes present: `Match`, given the registers and known words. -/
theorem s2els_match {els : List Nat} {ov : Nat → Option Sym} {ks : List Write} {G : Nat → Nat → Byte}
    (hp : Pre cfg m) (hc : Common cfg m mh) (hs : SliceIs cfg.E (len m) (ptr m) mh G)
    (hlt : ∀ e ∈ els, e < len m)
    (hov : ∀ i : Fin 32, i.val ≠ 0 → ∀ s, ov i.val = some s →
      s.eval (entryEnv mh ((frame cfg m, cfg.fs) :: els.map (fun e => (ip m e, 24)))) = mh.reg i)
    (hknown : ∀ k ∈ ks, ∀ t < k.n,
      (entryEnv mh ((frame cfg m, cfg.fs) :: els.map (fun e => (ip m e, 24)))).byte0 k.r (k.off + t) =
        byteOf (k.v.eval (entryEnv mh ((frame cfg m, cfg.fs) :: els.map (fun e => (ip m e, 24))))) t) :
    Match (entryEnv mh ((frame cfg m, cfg.fs) :: els.map (fun e => (ip m e, 24))))
      (entryState ov (frameR cfg :: els.map (fun _ => elemW)) ks) mh := by
  have hfs := cfg.fs_le
  obtain ⟨-, -, -, -, hpres, -⟩ := hc
  refine entry_match hov (fun r j hr hj => ?_) hknown
  rcases r with _ | k
  · have hj' : j < cfg.fs := by simpa [entryEnv, Env.size] using hj
    simp only [entryEnv, Env.base, List.getD_cons_zero]
    rw [frame_eq_low hp hj']; exact hpres _ (by omega)
  · have hk : k < els.length := by simpa using hr
    have hj' : j < 24 := by
      simpa [entryEnv, Env.size, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hk] using hj
    have he := hlt (els[k]) (List.getElem_mem hk)
    have hb : (entryEnv mh ((frame cfg m, cfg.fs) :: els.map (fun e => (ip m e, 24)))).base (k + 1) =
        ip m els[k] := by
      simp [entryEnv, Env.base, List.getD_eq_getElem?_getD, hk]
    rw [hb]
    show (mh.mem (ptr m + w (24 * els[k]) + w j)).isSome
    rw [add_w_add]; exact slice_some hs (by simp only [cfgE]; omega)


end

section
variable {m mh : Machine}

/-- The drop's facts at `B9057+0x578c`: the element indices apart and inside the items. -/
theorem s2d_nums {x : Vars} {G1 Gp Chr Gr : Nat → Nat → Byte} (hlv : LvOk m (x 0) (x 1))
    (hip : IpOk9 m (x 0) (x 1) (x 3) (x 2)) (hctx : S2Ctx m x G1 Gp)
    (hD : DropPre cfg.E cfg.key Gp G1 (s2P m x) Chr Gr (x 4) (x 5) (x 6) (x 9) (x 7) (x 8))
    (hM : MinTag cfg.E cfg.key (s2P m x) Gr (ybs m x) ((s2P m x).n - x 9) (x 11)) (hK : x 12 < yK m x) :
    x 9 < ya m x ∧ ya m x ≤ ybs m x ∧ x 11 + x 12 < len m ∧ ybs m x + x 12 < len m ∧
      (x 11 ≠ ybs m x → ybs m x + yK m x ≤ x 11) ∧ ybs m x ≤ x 11 := by
  obtain ⟨hR, -, hix, -⟩ := hD
  obtain ⟨hK0, -, -, -, hmA, hbe, hbs⟩ := hR.1
  obtain ⟨-, hamA, hmAe, hna, -⟩ := s2_pair hctx
  obtain ⟨-, -, hel, -⟩ := C10553.pair_bounds hlv hip.2.2
  have hel' : ye m x ≤ len m := hel
  have hbe' : x 6 ≤ ye m x := hbe
  have hbs' : ybs m x + (yn m x - x 9) * yK m x = x 6 := hbs
  have hix' : x 9 < yn m x := hix
  obtain ⟨i0, hi0, hmn, -⟩ := hM
  have hmn' : x 11 = ybs m x + i0 * yK m x := hmn
  have hi0' : i0 < yn m x - x 9 := hi0
  have hla : ya m x ≤ ybs m x := by simp only [ybs, ya, RPar.bs, RPar.la]; omega
  have hq : (i0 + 1) * yK m x ≤ (yn m x - x 9) * yK m x := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hq
  refine ⟨by omega, hla, by omega, ?_, fun hne => ?_, by omega⟩
  · have : yK m x ≤ (yn m x - x 9) * yK m x := by
      have := Nat.mul_le_mul_right (yK m x) (show 1 ≤ yn m x - x 9 by omega); simpa using this
    omega
  · rcases i0 with _ | i0
    · simp at hmn'; exact absurd hmn' hne
    · rw [hmn', Nat.add_mul, Nat.one_mul]; omega

theorem s2d_ix24 {k : Nat} (hk : k < 2 ^ 28) (h10 : mh.reg (Fin.ofNat 32 10) = w k) {env : Env}
    (hv : env.vars 10 = mh.reg (Fin.ofNat 32 10)) : (ix24 10).eval env = w (24 * k) := by
  simp only [ix24, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, hv, h10]
  rw [ix24_eval]; simp only [w, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]

/-- `B9057+0x578c`, `a0 = 0`, `minA ≠ blockA.start`, in `SD0`. -/
theorem s2d0_cut (hA : (s2F .d0).A m mh) :
    Env.WF (envD0 m mh) SD0 ∧ Match (envD0 m mh) SD0 mh ∧ RodataLoaded imageC mh ∧
      mh.pc.toNat = S2.pc .d0 := by
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, -, hD, -, hM, -, hK, -, h0, hne⟩ := hP
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := s2d_nums hlv hip hctx hD hM hK
  rw [h0, Nat.add_zero] at n3 n4
  have hsep := n5 hne
  simp only [S2.regs, RegsAre] at hr
  obtain ⟨r1, r10, r11, -, r21, -⟩ := hr
  have h384 : FrameU64 mh (frame cfg m) 384 (ip m (ybs m x)) := hsl.get (by simp [S2.slots])
  have hla : ya m x ≤ len m := Nat.le_of_lt (Nat.lt_of_le_of_lt n2 n4)
  have e11 : mh.reg 11 - w 11 = ip m (x 11) := by
    rw [show (11 : Fin 32) = Fin.ofNat 32 11 from rfl, r11, h0, Nat.add_zero]
    exact BitVec.add_sub_cancel _ _
  have hE : envD0 m mh = entryEnv mh ((frame cfg m, cfg.fs) ::
      [ybs m x, x 11, x 9].map (fun e => (ip m e, 24))) := by
    simp only [envD0, List.map_cons, List.map_nil, e11]
    rw [show (1 : Fin 32) = Fin.ofNat 32 1 from rfl, r1, show (21 : Fin 32) = Fin.ofNat 32 21 from rfl, r21]
  have hlt : ∀ e ∈ [ybs m x, x 11, x 9], e < len m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl | rfl)
    · exact n4
    · exact n3
    · exact Nat.lt_of_lt_of_le n1 hla
  have hnd : [ybs m x, x 11, x 9].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, List.nodup_nil,
      or_false, not_or, and_true]
    have i1 : x 9 < ybs m x := Nat.lt_of_lt_of_le n1 n2
    exact ⟨⟨fun h => hne h.symm, Nat.ne_of_gt i1⟩, Nat.ne_of_gt (Nat.lt_of_lt_of_le i1 n6), not_false⟩
  rw [hE]
  refine ⟨s2els_wf (ov := _) (ks := _) hpre hlt hnd, ?_, hcom.1, hpc⟩
  have h2 := hcom.2.1
  have h8 := hcom.2.2.1
  refine s2els_match hpre hcom hs hlt (fun i _ s hs' => ?_) (fun k hk t ht => ?_)
  · by_cases e2 : i.val = 2
    · simp only [e2, if_true, Option.some.injEq] at hs'; subst hs'
      have : i = 2 := Fin.ext e2
      subst this; exact (el_ptr0 rfl).trans h2.symm
    by_cases e8 : i.val = 8
    · simp only [e8, if_true, if_false, Option.some.injEq, show (8 : Nat) ≠ 2 by decide] at hs'
      subst hs'
      have : i = 8 := Fin.ext e8
      subst this
      refine el_ptrO (o := cfg.fs) ?_
      rw [show mh.reg 8 = m.reg 2 from h8]; rfl
    by_cases e1 : i.val = 1
    · simp only [e1, if_true, if_false, Option.some.injEq, show (1 : Nat) ≠ 2 by decide,
        show (1 : Nat) ≠ 8 by decide] at hs'
      subst hs'
      have : i = Fin.ofNat 32 1 := Fin.ext e1
      subst this; exact (el_ptr0 rfl).trans r1.symm
    by_cases e10 : i.val = 10
    · simp only [e10, if_true, if_false, Option.some.injEq, show (10 : Nat) ≠ 2 by decide,
        show (10 : Nat) ≠ 8 by decide, show (10 : Nat) ≠ 1 by decide] at hs'
      subst hs'
      have : i = Fin.ofNat 32 10 := Fin.ext e10
      subst this; rw [r10, h0]; rfl
    by_cases e11 : i.val = 11
    · simp only [e11, if_true, if_false, Option.some.injEq, show (11 : Nat) ≠ 2 by decide,
        show (11 : Nat) ≠ 8 by decide, show (11 : Nat) ≠ 1 by decide, show (11 : Nat) ≠ 10 by decide] at hs'
      subst hs'
      have : i = Fin.ofNat 32 11 := Fin.ext e11
      subst this
      refine el_ptrO (o := 11) ?_
      rw [r11, h0, Nat.add_zero]; exact (BitVec.add_sub_cancel _ _).symm
    by_cases e21 : i.val = 21
    · simp only [e21, if_true, if_false, Option.some.injEq, show (21 : Nat) ≠ 2 by decide,
        show (21 : Nat) ≠ 8 by decide, show (21 : Nat) ≠ 1 by decide, show (21 : Nat) ≠ 10 by decide,
        show (21 : Nat) ≠ 11 by decide] at hs'
      subst hs'
      have : i = Fin.ofNat 32 21 := Fin.ext e21
      subst this; exact (el_ptr0 rfl).trans r21.symm
    · simp [e2, e8, e1, e10, e11, e21] at hs'
  · simp only [List.mem_singleton] at hk; subst hk
    rw [el_ptr0 rfl]
    simp only [Env.byte0, entryEnv, List.getD_cons_zero, Env.base] at ht ⊢
    rw [h384 t ht]; rfl

theorem s2ip_add (a k : Nat) : ip m a + w (24 * k) = ip m (a + k) := by
  unfold ip; rw [add_w_add, Nat.mul_add]

/-- `ra = ip bs` as region 1's base less `24·a0` (`a0 = k`). -/
theorem s2d_ra {env : Env} {bs k : Nat} (hk : k < 2 ^ 28)
    (h10 : mh.reg (Fin.ofNat 32 10) = w k) (hv : env.vars 10 = mh.reg (Fin.ofNat 32 10))
    (hb : env.base 1 = ip m (bs + k)) :
    (Sym.bin .sub (.ptr 1 0) (ix24 10)).eval env = ip m bs := by
  rw [Sym.eval_bin, s2d_ix24 hk h10 hv, Sym.eval_ptr, hb, ← s2ip_add]
  simp only [BinOp.eval]
  rw [show BitVec.ofInt 64 0 = (0 : Word) from rfl]
  show ip m bs + w (24 * k) + 0#64 - w (24 * k) = ip m bs
  rw [BitVec.add_zero, BitVec.add_sub_cancel]

/-- `B9057+0x578c`, `a0 ≥ 1`, `minA ≠ blockA.start`, in `SD1`. -/
theorem s2d1_cut (hA : (s2F .d1).A m mh) :
    Env.WF (envD1 m mh) SD1 ∧ Match (envD1 m mh) SD1 mh ∧ RodataLoaded imageC mh ∧
      mh.pc.toNat = S2.pc .d1 := by
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, -, hD, -, hM, -, hK, -, h0, hne⟩ := hP
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := s2d_nums hlv hip hctx hD hM hK
  have hsep := n5 hne
  have hl28 := lvLen hpre
  simp only [S2.regs, RegsAre] at hr
  obtain ⟨r1, r10, r11, -, r21, -⟩ := hr
  have h384 : FrameU64 mh (frame cfg m) 384 (ip m (ybs m x)) := hsl.get (by simp [S2.slots])
  have e11 : mh.reg 11 - w 11 = ip m (x 11 + x 12) := by
    rw [show (11 : Fin 32) = Fin.ofNat 32 11 from rfl, r11]
    exact BitVec.add_sub_cancel _ _
  have eC : dCur mh = ip m (ybs m x + x 12) := by
    unfold dCur
    rw [show (1 : Fin 32) = Fin.ofNat 32 1 from rfl, r1, show (10 : Fin 32) = Fin.ofNat 32 10 from rfl, r10]
    simp only [w, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact s2ip_add _ _
  have hE : envD1 m mh = entryEnv mh ((frame cfg m, cfg.fs) ::
      [ybs m x + x 12, x 11 + x 12, x 9, ybs m x].map (fun e => (ip m e, 24))) := by
    simp only [envD1, List.map_cons, List.map_nil, e11, eC]
    rw [show (1 : Fin 32) = Fin.ofNat 32 1 from rfl, r1, show (21 : Fin 32) = Fin.ofNat 32 21 from rfl, r21]
  have i1 : x 9 < ybs m x := Nat.lt_of_lt_of_le n1 n2
  have hlt : ∀ e ∈ [ybs m x + x 12, x 11 + x 12, x 9, ybs m x], e < len m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl | rfl | rfl)
    · exact n4
    · exact n3
    · omega
    · omega
  have hnd : [ybs m x + x 12, x 11 + x 12, x 9, ybs m x].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, not_or,
      and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, not_false⟩ <;> omega
  rw [hE]
  refine ⟨s2els_wf (ov := _) (ks := _) hpre hlt hnd, ?_, hcom.1, hpc⟩
  have h2 := hcom.2.1
  have h8 := hcom.2.2.1
  refine s2els_match hpre hcom hs hlt (fun i _ s hs' => ?_) (fun k hk t ht => ?_)
  · by_cases e2 : i.val = 2
    · simp only [e2, if_true, Option.some.injEq] at hs'; subst hs'
      have : i = 2 := Fin.ext e2
      subst this; exact (el_ptr0 rfl).trans h2.symm
    by_cases e8 : i.val = 8
    · simp only [e8, if_true, if_false, Option.some.injEq, show (8 : Nat) ≠ 2 by decide] at hs'
      subst hs'
      have : i = 8 := Fin.ext e8
      subst this
      refine el_ptrO (o := cfg.fs) ?_
      rw [show mh.reg 8 = m.reg 2 from h8]; rfl
    by_cases e1 : i.val = 1
    · simp only [e1, if_true, if_false, Option.some.injEq, show (1 : Nat) ≠ 2 by decide,
        show (1 : Nat) ≠ 8 by decide] at hs'
      subst hs'
      have : i = Fin.ofNat 32 1 := Fin.ext e1
      subst this; rw [r1]
      exact s2d_ra (by omega) r10 rfl (by simp [entryEnv, Env.base])
    by_cases e11 : i.val = 11
    · simp only [e11, if_true, if_false, Option.some.injEq, show (11 : Nat) ≠ 2 by decide,
        show (11 : Nat) ≠ 8 by decide, show (11 : Nat) ≠ 1 by decide] at hs'
      subst hs'
      have : i = Fin.ofNat 32 11 := Fin.ext e11
      subst this
      refine el_ptrO (o := 11) ?_
      rw [r11]; exact (BitVec.add_sub_cancel _ _).symm
    by_cases e21 : i.val = 21
    · simp only [e21, if_true, if_false, Option.some.injEq, show (21 : Nat) ≠ 2 by decide,
        show (21 : Nat) ≠ 8 by decide, show (21 : Nat) ≠ 1 by decide, show (21 : Nat) ≠ 11 by decide] at hs'
      subst hs'
      have : i = Fin.ofNat 32 21 := Fin.ext e21
      subst this; exact (el_ptr0 rfl).trans r21.symm
    · simp [e2, e8, e1, e11, e21] at hs'
  · simp only [List.mem_singleton] at hk; subst hk
    rw [el_ptr0 rfl]
    simp only [Env.byte0, entryEnv, List.getD_cons_zero] at ht ⊢
    rw [h384 t ht]; rfl

/-- `B9057+0x578c`, `a0 = 0`, `minA = blockA.start`, in `SD2`. -/
theorem s2d2_cut (hA : (s2F .d2).A m mh) :
    Env.WF (envD2 m mh) SD2 ∧ Match (envD2 m mh) SD2 mh ∧ RodataLoaded imageC mh ∧
      mh.pc.toNat = S2.pc .d2 := by
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, -, hD, -, hM, -, hK, -, h0, heq⟩ := hP
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := s2d_nums hlv hip hctx hD hM hK
  rw [h0, Nat.add_zero] at n3 n4
  simp only [S2.regs, RegsAre] at hr
  obtain ⟨r1, r10, r11, -, r21, -⟩ := hr
  rw [h0, Nat.add_zero, heq] at r11
  have h384 : FrameU64 mh (frame cfg m) 384 (ip m (ybs m x)) := hsl.get (by simp [S2.slots])
  have hE : envD2 m mh = entryEnv mh ((frame cfg m, cfg.fs) ::
      [ybs m x, x 9].map (fun e => (ip m e, 24))) := by
    simp only [envD2, List.map_cons, List.map_nil]
    rw [show (1 : Fin 32) = Fin.ofNat 32 1 from rfl, r1, show (21 : Fin 32) = Fin.ofNat 32 21 from rfl, r21]
  have i1 : x 9 < ybs m x := Nat.lt_of_lt_of_le n1 n2
  have hlt : ∀ e ∈ [ybs m x, x 9], e < len m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl)
    · exact n4
    · omega
  have hnd : [ybs m x, x 9].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, and_true]
    refine ⟨Nat.ne_of_gt i1, not_false⟩
  rw [hE]
  refine ⟨s2els_wf (ov := _) (ks := _) hpre hlt hnd, ?_, hcom.1, hpc⟩
  have h2 := hcom.2.1
  have h8 := hcom.2.2.1
  refine s2els_match hpre hcom hs hlt (fun i _ s hs' => ?_) (fun k hk t ht => ?_)
  · by_cases e2 : i.val = 2
    · simp only [e2, if_true, Option.some.injEq] at hs'; subst hs'
      have : i = 2 := Fin.ext e2
      subst this; exact (el_ptr0 rfl).trans h2.symm
    by_cases e8 : i.val = 8
    · simp only [e8, if_true, if_false, Option.some.injEq, show (8 : Nat) ≠ 2 by decide] at hs'
      subst hs'
      have : i = 8 := Fin.ext e8
      subst this
      refine el_ptrO (o := cfg.fs) ?_
      rw [show mh.reg 8 = m.reg 2 from h8]; rfl
    by_cases e1 : i.val = 1
    · simp only [e1, if_true, if_false, Option.some.injEq, show (1 : Nat) ≠ 2 by decide,
        show (1 : Nat) ≠ 8 by decide] at hs'
      subst hs'
      have : i = Fin.ofNat 32 1 := Fin.ext e1
      subst this; exact (el_ptr0 rfl).trans r1.symm
    by_cases e10 : i.val = 10
    · simp only [e10, if_true, if_false, Option.some.injEq, show (10 : Nat) ≠ 2 by decide,
        show (10 : Nat) ≠ 8 by decide, show (10 : Nat) ≠ 1 by decide] at hs'
      subst hs'
      have : i = Fin.ofNat 32 10 := Fin.ext e10
      subst this; rw [r10, h0]; rfl
    by_cases e11 : i.val = 11
    · simp only [e11, if_true, if_false, Option.some.injEq, show (11 : Nat) ≠ 2 by decide,
        show (11 : Nat) ≠ 8 by decide, show (11 : Nat) ≠ 1 by decide, show (11 : Nat) ≠ 10 by decide] at hs'
      subst hs'
      have : i = Fin.ofNat 32 11 := Fin.ext e11
      subst this
      refine el_ptrO (o := 11) ?_
      rw [r11]; exact (BitVec.add_sub_cancel _ _).symm
    by_cases e21 : i.val = 21
    · simp only [e21, if_true, if_false, Option.some.injEq, show (21 : Nat) ≠ 2 by decide,
        show (21 : Nat) ≠ 8 by decide, show (21 : Nat) ≠ 1 by decide, show (21 : Nat) ≠ 10 by decide,
        show (21 : Nat) ≠ 11 by decide] at hs'
      subst hs'
      have : i = Fin.ofNat 32 21 := Fin.ext e21
      subst this; exact (el_ptr0 rfl).trans r21.symm
    · simp [e2, e8, e1, e10, e11, e21] at hs'
  · simp only [List.mem_singleton] at hk; subst hk
    rw [el_ptr0 rfl]
    simp only [Env.byte0, entryEnv, List.getD_cons_zero] at ht ⊢
    rw [h384 t ht]; rfl

/-- `B9057+0x578c`, `a0 ≥ 1`, `minA = blockA.start`, in `SD3`. -/
theorem s2d3_cut (hA : (s2F .d3).A m mh) :
    Env.WF (envD3 m mh) SD3 ∧ Match (envD3 m mh) SD3 mh ∧ RodataLoaded imageC mh ∧
      mh.pc.toNat = S2.pc .d3 := by
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s2F_A hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, -, hD, -, hM, -, hK, -, h0, heq⟩ := hP
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := s2d_nums hlv hip hctx hD hM hK
  have hl28 := lvLen hpre
  simp only [S2.regs, RegsAre] at hr
  obtain ⟨r1, r10, r11, -, r21, -⟩ := hr
  rw [heq] at r11
  have h384 : FrameU64 mh (frame cfg m) 384 (ip m (ybs m x)) := hsl.get (by simp [S2.slots])
  have eC : dCur mh = ip m (ybs m x + x 12) := by
    unfold dCur
    rw [show (1 : Fin 32) = Fin.ofNat 32 1 from rfl, r1, show (10 : Fin 32) = Fin.ofNat 32 10 from rfl, r10]
    simp only [w, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact s2ip_add _ _
  have hE : envD3 m mh = entryEnv mh ((frame cfg m, cfg.fs) ::
      [ybs m x + x 12, x 9, ybs m x].map (fun e => (ip m e, 24))) := by
    simp only [envD3, List.map_cons, List.map_nil, eC]
    rw [show (1 : Fin 32) = Fin.ofNat 32 1 from rfl, r1, show (21 : Fin 32) = Fin.ofNat 32 21 from rfl, r21]
  have i1 : x 9 < ybs m x := Nat.lt_of_lt_of_le n1 n2
  have hlt : ∀ e ∈ [ybs m x + x 12, x 9, ybs m x], e < len m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl | rfl)
    · exact n4
    · omega
    · omega
  have hnd : [ybs m x + x 12, x 9, ybs m x].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, not_or,
      and_true]
    refine ⟨⟨?_, ?_⟩, ?_, not_false⟩ <;> omega
  rw [hE]
  refine ⟨s2els_wf (ov := _) (ks := _) hpre hlt hnd, ?_, hcom.1, hpc⟩
  have h2 := hcom.2.1
  have h8 := hcom.2.2.1
  refine s2els_match hpre hcom hs hlt (fun i _ s hs' => ?_) (fun k hk t ht => ?_)
  · by_cases e2 : i.val = 2
    · simp only [e2, if_true, Option.some.injEq] at hs'; subst hs'
      have : i = 2 := Fin.ext e2
      subst this; exact (el_ptr0 rfl).trans h2.symm
    by_cases e8 : i.val = 8
    · simp only [e8, if_true, if_false, Option.some.injEq, show (8 : Nat) ≠ 2 by decide] at hs'
      subst hs'
      have : i = 8 := Fin.ext e8
      subst this
      refine el_ptrO (o := cfg.fs) ?_
      rw [show mh.reg 8 = m.reg 2 from h8]; rfl
    by_cases e1 : i.val = 1
    · simp only [e1, if_true, if_false, Option.some.injEq, show (1 : Nat) ≠ 2 by decide,
        show (1 : Nat) ≠ 8 by decide] at hs'
      subst hs'
      have : i = Fin.ofNat 32 1 := Fin.ext e1
      subst this; rw [r1]
      exact s2d_ra (by omega) r10 rfl (by simp [entryEnv, Env.base])
    by_cases e11 : i.val = 11
    · simp only [e11, if_true, if_false, Option.some.injEq, show (11 : Nat) ≠ 2 by decide,
        show (11 : Nat) ≠ 8 by decide, show (11 : Nat) ≠ 1 by decide] at hs'
      subst hs'
      have : i = Fin.ofNat 32 11 := Fin.ext e11
      subst this
      refine el_ptrO (o := 11) ?_
      rw [r11]; exact (BitVec.add_sub_cancel _ _).symm
    by_cases e21 : i.val = 21
    · simp only [e21, if_true, if_false, Option.some.injEq, show (21 : Nat) ≠ 2 by decide,
        show (21 : Nat) ≠ 8 by decide, show (21 : Nat) ≠ 1 by decide, show (21 : Nat) ≠ 11 by decide] at hs'
      subst hs'
      have : i = Fin.ofNat 32 21 := Fin.ext e21
      subst this; exact (el_ptr0 rfl).trans r21.symm
    · simp [e2, e8, e1, e11, e21] at hs'
  · simp only [List.mem_singleton] at hk; subst hk
    rw [el_ptr0 rfl]
    simp only [Env.byte0, entryEnv, List.getD_cons_zero] at ht ⊢
    rw [h384 t ht]; rfl
end

end ZesuExec.Fn.SortBlock.C9057.S2
