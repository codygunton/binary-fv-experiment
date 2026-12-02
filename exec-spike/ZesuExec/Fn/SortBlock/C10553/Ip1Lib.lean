import ZesuExec.Fn.SortBlock.C10553.Ip1Forms
import ZesuExec.Fn.Memset.Spec

/-!
# `sort.block.block__anon_10553`: P1/P2 library: callee, cut facts, strictness (S28)

* `memsetC`: `memset` (`memset+0x0`, `Fn/Memset`) over `imageC` as a callee (the `pull` array);
* the callee return pcs of P1/P2 (`ip1LtRets`, `ip1CpyRets`, `ip1SetRets`);
* `ip_strict`: with distinct keys, range 0 of the level (`[0, L)`) strictly increasing;
* cut facts for the start states of `Ip1Runs.lean`: `SF` (`i1_cut`), `SFt` (`i1t_cut`, phase `fe`),
  `SFk` (`i1k_cut`, phase `pp`), `SPl` (`i1p_cut`, phase `ph`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Sorted)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

/-! ## Callees -/

/-- `memset` (`Fn/Memset`) over `imageC`: called with its `Pre` and the callees' contracts
`Ctx`. -/
def memsetC : Callee Machine imageC where
  entry := Fn.Memset.entry
  bound := Fn.Memset.bound
  Pre _ _ m := Fn.Memset.Pre m ∧ Ctx
  Post _ _ := Fn.Memset.Post
  spec _ _ := fun m hpc hpre => hpre.2.ms m hpc hpre.1

/-- The comparator's returns in P1/P2 (reachable: `B10553+0x2e64`, `B10553+0x2ee4`, `B10553+0x3880`,
`B10553+0x38fc`). -/
def ip1LtRets : List Nat :=
  [addr% B10553 + 0x2e64, addr% B10553 + 0x2e9c, addr% B10553 + 0x2ee4, addr% B10553 + 0x3118, addr% B10553 + 0x314c, addr% B10553 + 0x3190,
   addr% B10553 + 0x3880, addr% B10553 + 0x38b4, addr% B10553 + 0x38fc, addr% B10553 + 0x3b54, addr% B10553 + 0x3bac, addr% B10553 + 0x3bf4]
/-- The `memcpy` returns (the `findLast/FirstForward/Backward` value copies; reachable:
`B10553+0x2e20`, `B10553+0x3830`). -/
def ip1CpyRets : List Nat := [addr% B10553 + 0x2e20, addr% B10553 + 0x30d0, addr% B10553 + 0x3830, addr% B10553 + 0x3af8]
/-- The `memset` return. -/
def ip1SetRets : List Nat := [addr% B10553 + 0x2ce8]

/-! ## Distinct keys: range 0 strictly increasing -/

theorem lv_one {S R D g : Nat} : lv S R D g 1 = decAt S R D g := by simp [lv]
theorem lv_zero' {S R D g : Nat} : lv S R D g 0 = 0 := by simp [lv, decAt_zero]

/-- `decimal_step ≤ len`. -/
theorem lS_le_len {m : Machine} {g D : Nat} (hl : LvOk m g D) : lS m D g ≤ len m := by
  obtain ⟨hD, h4, h8, -, hg, hgD, -⟩ := hl
  have hR : sR m D < D := Nat.mod_lt _ hD
  have hlen : D * sS m D + sR m D = len m := Nat.div_add_mod _ _
  rw [← hlen, ← decAt_D hR]; exact decAt_mono hR (by omega)

/-- `find ≤ len`. -/
theorem iF_le_len {m : Machine} {g D s : Nat} (hl : LvOk m g D) (hL : 512 ≤ lS m D g)
    (hs : IsSqrt (lS m D g) s) : iF m D g s ≤ len m :=
  Nat.le_trans (ipFind_le hs hL) (lS_le_len hl)

/-- With distinct keys, two elements `x < y < L` of range 0 at the level's start compare `true`. -/
theorem ip_strict {m : Machine} {g D x y : Nat} {G1 : Nat → Nat → Byte} (hp : Pre cfg m)
    (hl : LvOk m g D) (hi : MInv cfg (G0 cfg m) (sS m D) (sR m D) D g G1) (hxy : x < y)
    (hy : y < lS m D g) : ltR G1 x y = true := by
  have hd : KeysDistinct cfg m := hp.2.2.2.2.2.2.2.2.1 rfl
  obtain ⟨hD, h4, h8, -, hg, hgD, -⟩ := hl
  have hR : sR m D < D := Nat.mod_lt _ hD
  have hlen : D * sS m D + sR m D = len m := Nat.div_add_mod _ _
  have hs : Sorted cfg.key (rowsAt cfg.E G1 0 (lS m D g)) := by
    have := hi.2 0 (by omega)
    simpa [lvRows, lv, decAt_zero] using this
  have hLle : lS m D g ≤ len m := by
    rw [← hlen, ← decAt_D hR]; exact decAt_mono hR (by omega)
  -- the keys of `[0, len)` at the level's start are a permutation of the entry's
  have hall : ((rowsAt cfg.E G1 0 (len m)).map cfg.key).Nodup := by
    have hp0 := hi.1
    rw [hlen] at hp0
    refine nodup_keys_perm hp0 ?_
    have : elems cfg m (ptr m) (len m) = rowsAt cfg.E (G0 cfg m) 0 (len m) := by
      simp [elems, rowsAt, elem, row, G0, Fn.Rotate.bytesOf]
    rw [← this]; exact hd
  have hsub : ((rowsAt cfg.E G1 0 (lS m D g)).map cfg.key).Nodup := by
    rw [show len m = lS m D g + (len m - lS m D g) by omega, rowsAt_add, List.map_append] at hall
    exact (List.nodup_append.mp hall).1
  have := strict_rows hs hsub hxy hy
  simpa [ltR] using this

/-! ## Cut facts -/

section
variable {m mh : Machine}

theorem i1_regs {pc : Nat} {ph : I1} (hA : (i1F pc ph).A m mh) :
    ∃ g D s a b kb, Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧
      RegsAre mh (ph.regs m g D s a b kb) := by
  obtain ⟨g, D, s, a, b, kb, hp, hpc, hc, -, -, -, -, -, hr⟩ := i1F_iff.mp hA
  exact ⟨g, D, s, a, b, kb, hp, hpc, hc, hr⟩

/-- A cut in `SF`. -/
theorem i1_cut {pc : Nat} {ph : I1} (hA : (i1F pc ph).A m mh) :
    Env.WF (envF cfg m mh) (SF cfg) ∧ Match (envF cfg m mh) (SF cfg) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨_, _, _, _, _, _, hp, hpc, hc, -⟩ := i1_regs hA
  exact ⟨(cutF_facts hp hc).1, (cutF_facts hp hc).2, hc.1, hpc⟩

/-- `B10553+0x2f60` in `SFt` (`t0 = 0`). -/
theorem i1t_cut {pc : Nat} (hA : (i1F pc .fe).A m mh) :
    Env.WF (envF cfg m mh) SFt ∧ Match (envF cfg m mh) SFt mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨_, _, _, _, _, _, hp, hpc, hc, hr⟩ := i1_regs hA
  have h5 : mh.reg 5 = w 0 := hr.1
  have hfs := cfg.fs_le
  have hrod := hc.1
  obtain ⟨-, h2, h8, -, hpres, -⟩ := hc
  refine ⟨entry_wf (m := mh) [((frame cfg m, cfg.fs), frameR cfg)] (by
    simp only [List.mem_singleton]; rintro p rfl; exact frame_regionOk hp) (by simp), ?_, hrod, hpc⟩
  refine entry_match (fun i _ s hs => ?_) (fun r j hr hj => ?_) (by simp)
  · by_cases e2 : i.val = 2
    · simp only [e2, if_true, Option.some.injEq] at hs; subst hs
      have : i = 2 := Fin.ext e2
      subst this
      simp [Sym.eval, entryEnv, Env.base, h2]
    · by_cases e8 : i.val = 8
      · simp only [e8, if_true, if_false, show (8 : Nat) ≠ 2 by decide, Option.some.injEq] at hs
        subst hs
        have : i = 8 := Fin.ext e8
        subst this
        simp only [Sym.eval_ptr, entryEnv, Env.base, List.getD_cons_zero]
        rw [show mh.reg 8 = m.reg 2 from h8]; unfold frame; exact ofInt_cancel _ _
      · by_cases e5 : i.val = 5
        · simp only [e5, if_true, if_false, show (5 : Nat) ≠ 2 by decide,
            show (5 : Nat) ≠ 8 by decide, Option.some.injEq] at hs
          subst hs
          have : i = 5 := Fin.ext e5
          subst this
          rw [h5]; rfl
        · simp [e2, e8, e5] at hs
  · simp [SFt, entryState] at hr; subst hr
    have hj' : j < cfg.fs := by simpa [entryEnv, Env.size] using hj
    simp only [entryEnv, Env.base, List.getD_cons_zero]
    rw [frame_eq_low hp hj']; exact hpres _ (by omega)

/-- The SF-shaped register overrides (`sp`, `s0`) match. -/
theorem sf_ov {i : Fin 32} {s : Sym} (hc : Common cfg m mh)
    (hs : (if i.val = 2 then some (Sym.ptr 0 0) else if i.val = 8 then some (Sym.ptr 0 cfg.fs)
      else none) = some s) : s.eval (envF cfg m mh) = mh.reg i := by
  obtain ⟨-, h2, h8, -⟩ := hc
  by_cases e2 : i.val = 2
  · simp only [e2, if_true, Option.some.injEq] at hs; subst hs
    have : i = 2 := Fin.ext e2
    subst this
    simp [Sym.eval, envF, entryEnv, Env.base, h2]
  · by_cases e8 : i.val = 8
    · simp only [e8, if_true, if_false, show (8 : Nat) ≠ 2 by decide, Option.some.injEq] at hs
      subst hs
      have : i = 8 := Fin.ext e8
      subst this
      simp only [Sym.eval_ptr, envF, entryEnv, Env.base, List.getD_cons_zero]
      rw [show mh.reg 8 = m.reg 2 from h8]; unfold frame; exact ofInt_cancel _ _
    · simp [e2, e8] at hs

/-- `B10553+0x3754` in `SFk` (slot 368 = `&pull[0]`). -/
theorem i1k_cut {pc : Nat} (hA : (i1F pc .pp).A m mh) :
    Env.WF (envF cfg m mh) SFk ∧ Match (envF cfg m mh) SFk mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨g, D, s, a, b, kb, hp, hpc, hc, -, -, hs, -⟩ := i1F_iff.mp hA
  have h368 : FrameU64 mh (frame cfg m) 368 (fp m 53672) :=
    hs.get (by simp [I1.slots, i1L])
  have hfs := cfg.fs_le
  have hpres := hc.2.2.2.2.1
  refine ⟨entry_wf (m := mh) [((frame cfg m, cfg.fs), frameR cfg)] (by
    simp only [List.mem_singleton]; rintro p rfl; exact frame_regionOk hp) (by simp), ?_, hc.1, hpc⟩
  refine entry_match (fun i _ s hs' => sf_ov hc hs') (fun r j hr hj => ?_) ?_
  · simp [SFk, entryState] at hr; subst hr
    have hj' : j < cfg.fs := by simpa [entryEnv, Env.size] using hj
    simp only [entryEnv, Env.base, List.getD_cons_zero]
    rw [frame_eq_low hp hj']; exact hpres _ (by omega)
  · intro k hk t ht
    simp only [SFk, entryState, List.mem_singleton] at hk; subst hk
    simp only [Env.byte0, entryEnv, List.getD_cons_zero, Sym.eval_ptr, Env.base] at ht ⊢
    rw [h368 t ht]; rfl

/-- `B10553+0x3798` in `SPl`: `a2 = &pull[p]` (40 bytes) and the frame below `pull`. -/
theorem i1p_cut {pc : Nat} (hA : (i1F pc .ph).A m mh) :
    Env.WF (envPl m mh) SPl ∧ Match (envPl m mh) SPl mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨g, D, s, a, b, kb, hp, hpc, hc, -, hL, -, -, -, hr⟩ := i1F_iff.mp hA
  have h12 : mh.reg 12 = fp m (53672 + 40 * a) := hr.2.1
  have ha : a ≤ 1 := hL.2.2
  have hfs : cfg.fs = 54800 := rfl
  obtain ⟨hl, hf, hlo, hhi, hal⟩ := pre_stack hp
  have hfa : (fp m (53672 + 40 * a)).toNat = (frame cfg m).toNat + (53672 + 40 * a) :=
    frame_addr hp (by rw [hfs]; omega)
  have hrod := hc.1
  obtain ⟨-, h2, h8, -, hpres, -⟩ := hc
  refine ⟨entry_wf (m := mh) [((mh.reg 12, 40), pullR), ((frame cfg m, 53672), frameLoR)] ?_ ?_,
    ?_, hrod, hpc⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    · refine ⟨by simp [pullR], ?_, ?_⟩
      · show (mh.reg 12).toNat % 8 = 0
        rw [h12, hfa]; have := cfg.fs_align; rw [hfs] at this hf; omega
      · show Machine.writable (mh.reg 12).toNat 40 = true
        rw [h12, hfa]; simp [Machine.writable, Machine.inRange]
        unfold Layout.ramLo Layout.ramHi at *; rw [hfs] at hf; have := cfg.fs_le; omega
    · refine ⟨by simp [frameLoR], ?_, ?_⟩
      · show (frame cfg m).toNat % 16 = 0
        have := cfg.fs_align; rw [hfs] at this hf; omega
      · show Machine.writable (frame cfg m).toNat 53672 = true
        simp [Machine.writable, Machine.inRange]; unfold Layout.ramLo Layout.ramHi at *
        rw [hfs] at hf; have := cfg.fs_le; omega
  · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_singleton, forall_eq,
      List.not_mem_nil, List.Pairwise.nil, and_true, Disjoint, false_implies, implies_true]
    rw [h12, hfa]; omega
  · refine entry_match (fun i _ s hs => ?_) (fun r j hr' hj => ?_) (by simp)
    · by_cases e12 : i.val = 12
      · simp only [e12, if_true, Option.some.injEq] at hs; subst hs
        have : i = 12 := Fin.ext e12
        subst this
        simp [Sym.eval, envPl, entryEnv, Env.base]
      · by_cases e2 : i.val = 2
        · simp only [e12, e2, if_true, if_false, show (2 : Nat) ≠ 12 by decide, Option.some.injEq] at hs
          subst hs
          have : i = 2 := Fin.ext e2
          subst this
          simp [Sym.eval, envPl, entryEnv, Env.base, h2]
        · by_cases e8 : i.val = 8
          · simp only [e12, e2, e8, if_true, if_false, show (8 : Nat) ≠ 12 by decide,
              show (8 : Nat) ≠ 2 by decide, Option.some.injEq] at hs
            subst hs
            have : i = 8 := Fin.ext e8
            subst this
            simp only [Sym.eval_ptr, envPl, entryEnv, Env.base, List.getD_cons_zero,
              List.getD_cons_succ]
            rw [show mh.reg 8 = m.reg 2 from h8]; unfold frame; exact ofInt_cancel _ _
          · simp [e12, e2, e8] at hs
    · simp [SPl, entryState] at hr'
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · have hj' : j < 40 := by simpa [envPl, entryEnv, Env.size] using hj
        simp only [envPl, entryEnv, Env.base, List.getD_cons_zero]
        rw [h12, add_w_add, frame_eq_low hp (by rw [hfs]; omega)]
        exact hpres _ (by have := cfg.fs_le; rw [hfs] at *; omega)
      · have hj' : j < 53672 := by simpa [envPl, entryEnv, Env.size] using hj
        simp only [envPl, entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
        rw [frame_eq_low hp (by rw [hfs]; omega)]
        exact hpres _ (by have := cfg.fs_le; rw [hfs] at *; omega)

end

/-- The second reversal's byte loop (`B10553+0x39d8`, `SBK cfg 7 none 6 none`). -/
theorem i1w2_cut {pc : Nat} {m mh : Machine} (hA : (i1F pc .r2b).A m mh) :
    Env.WF (envBK cfg 7 none 6 none m mh) (SBK cfg 7 none 6 none) ∧
      Match (envBK cfg 7 none 6 none m mh) (SBK cfg 7 none 6 none) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨g, D, s, a, b, kb, hp, hpc, hc, hl, hL, -, ⟨G1, -, hs, -⟩, -, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, hab, hkb⟩ := hL
  have hF := iF_le_len hl hL5 hsq
  have h7 : mh.reg 7 = ip m (iF m D g s - 1 - b) + w kb := hr.2.2.1
  have h6 : mh.reg 6 = ip m (iF m D g s - a + b) + w kb := hr.2.1
  have hE : cfg.E = 104 := rfl
  have := cutBK_facts (c := cfg) (r0 := 7) (r1 := 6) (k0 := none) (k1 := none)
    (qx := 104 * (iF m D g s - 1 - b) + kb) (qy := 104 * (iF m D g s - a + b) + kb) hp hc
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [hE]; omega) (by rw [hE]; omega) (by omega) hs
    (by simp only [bkAddr]; rw [show (Fin.ofNat 32 7 : Fin 32) = 7 from rfl, h7, add_w_add])
    (by simp only [bkAddr]; rw [show (Fin.ofNat 32 6 : Fin 32) = 6 from rfl, h6, add_w_add])
  exact ⟨this.1, this.2, hc.1, hpc⟩

/-- The third reversal's byte loop (`B10553+0x3a2c`, `SBK cfg 17 none 16 none`). -/
theorem i1w3_cut {pc : Nat} {m mh : Machine} (hA : (i1F pc .r3b).A m mh) :
    Env.WF (envBK cfg 17 none 16 none m mh) (SBK cfg 17 none 16 none) ∧
      Match (envBK cfg 17 none 16 none m mh) (SBK cfg 17 none 16 none) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨g, D, s, a, b, kb, hp, hpc, hc, hl, hL, -, ⟨G1, -, hs, -⟩, -, hr⟩ := i1F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, hab, hkb⟩ := hL
  have hF := iF_le_len hl hL5 hsq
  have h17 : mh.reg 17 = ip m (iF m D g s - 1 - b) + w kb := hr.2.2.2.2.2.2.2.1
  have h16 : mh.reg 16 = ip m (iF m D g s - a + b) + w kb := hr.2.2.2.2.2.2.1
  have hE : cfg.E = 104 := rfl
  have := cutBK_facts (c := cfg) (r0 := 17) (r1 := 16) (k0 := none) (k1 := none)
    (qx := 104 * (iF m D g s - 1 - b) + kb) (qy := 104 * (iF m D g s - a + b) + kb) hp hc
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [hE]; omega) (by rw [hE]; omega) (by omega) hs
    (by simp only [bkAddr]; rw [show (Fin.ofNat 32 17 : Fin 32) = 17 from rfl, h17, add_w_add])
    (by simp only [bkAddr]; rw [show (Fin.ofNat 32 16 : Fin 32) = 16 from rfl, h16, add_w_add])
  exact ⟨this.1, this.2, hc.1, hpc⟩

/-- An unreachable cut (assertion `False`). -/
theorem i1x_cut {pc : Nat} {st : SState} {m mh : Machine} (hA : (i1X pc st).A m mh) :
    Env.WF ((i1X pc st).env m mh) st ∧ Match ((i1X pc st).env m mh) st mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := hA.elim

/-! ## The cuts of P1/P2 (address order) -/

/-- The 70 cuts of P1/P2 with their runs' leaves, in address order. -/
def ip1_cuts : List (Cut Machine × List Leaf) := [
  (c1b2c, runI1b2c_leaves), (c1b40, runI1b40_leaves), (c1bb8, runI1bb8_leaves),
  (c1c48, runI1c48_leaves), (c1c54, runI1c54_leaves), (c1c70, runI1c70_leaves),
  (c1cd8, runI1cd8_leaves), (c1cf0, runI1cf0_leaves), (c1d10, runI1d10_leaves),
  (c1d34, runI1d34_leaves), (c1d4c, runI1d4c_leaves), (c1d6c, runI1d6c_leaves),
  (c1d94, runI1d94_leaves), (c1db4, runI1db4_leaves), (c1dec, runI1dec_leaves),
  (c1e30, runI1e30_leaves), (c1f2c, runI1f2c_leaves), (c1f48, runI1f48_leaves),
  (c1f88, runI1f88_leaves), (c1fa0, runI1fa0_leaves), (c1fc0, runI1fc0_leaves),
  (c1fe8, runI1fe8_leaves), (c1ffc, runI1ffc_leaves), (c201c, runI201c_leaves),
  (c2040, runI2040_leaves), (c2060, runI2060_leaves), (c2120, runI2120_leaves),
  (c215c, runI215c_leaves), (c2250, runI2250_leaves), (c25f4, runI25f4_leaves),
  (c2600, runI2600_leaves),
  (c2624, runI2624_leaves), (c2658, runI2658_leaves), (c2668, runI2668_leaves),
  (c26cc, runI26cc_leaves), (c26e8, runI26e8_leaves), (c2700, runI2700_leaves),
  (c2734, runI2734_leaves), (c2750, runI2750_leaves), (c2764, runI2764_leaves),
  (c2784, runI2784_leaves), (c27ac, runI27ac_leaves), (c27cc, runI27cc_leaves),
  (c2828, runI2828_leaves), (c283c, runI283c_leaves), (c2868, runI2868_leaves),
  (c2894, runI2894_leaves), (c28a8, runI28a8_leaves), (c28d4, runI28d4_leaves),
  (c28e8, runI28e8_leaves), (c28fc, runI28fc_leaves), (c297c, runI297c_leaves),
  (c29a4, runI29a4_leaves), (c29c8, runI29c8_leaves), (c2a00, runI2a00_leaves),
  (c2a24, runI2a24_leaves), (c2a5c, runI2a5c_leaves), (c2a7c, runI2a7c_leaves),
  (c2aa4, runI2aa4_leaves), (c2ac4, runI2ac4_leaves), (c2ae4, runI2ae4_leaves),
  (c2b24, runI2b24_leaves), (c2b38, runI2b38_leaves), (c2b64, runI2b64_leaves),
  (c2ba4, runI2ba4_leaves), (c2bb8, runI2bb8_leaves), (c2be4, runI2be4_leaves),
  (c2c04, runI2c04_leaves), (c2c18, runI2c18_leaves),
  (c4be4, runI4be4_leaves)]

theorem ip1_cuts_length : ip1_cuts.length = 70 := rfl

end ZesuExec.Fn.SortBlock.C10553
