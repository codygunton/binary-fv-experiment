import ZesuExec.Fn.SortBlock.C10553.Ip4List
import ZesuExec.Fn.SortBlock.C10553.LvForms
import ZesuExec.Image.Names
import ZesuExec.Platform

/-!
# `sort.block.block__anon_10553`: the in-place level's last phase, cut list and cut lemmas (S28)

`ip4_cuts` (42 cuts, address order) with their runs' leaves; the callees' return addresses
(`ip4LtRets`: comparator `L5392+0x0`; `ip4CpyRets`: `memcpy` `memcpy+0x0`; no `memmove`,
`mem.rotate` or `memset`: the rotation is inlined). Cut lemmas, generic over the form family:
`ip4_cut` (state `SF`), `ip4_cutWd` (`SWd cfg 11 0 1`, the insertion sort's swap), `ip4_cutI1`/
`ip4_cutI2`/`ip4_cutI3` (`Rotate.SI`, the reversals' byte loops), `ip4_cutPull` (`SPull`),
`ip4_cutX` (the unreachable right case: assertion `False`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.Rotate (SliceIs RegsAre rev revAt)

set_option maxRecDepth 8000

/-! ## Facts of the forms -/

section
variable {m mh : Machine} {g D s : Nat}

/-- The first pair's end lies in the items. -/
theorem iE_le (hl : LvOk m g D) (hg : 2 * g ≤ D) : iE m D g ≤ len m := by
  rw [lv_len hl]; exact lv_one_le (lv_sR hl) hg

theorem iE_le_of_rd {Gs : Nat → Nat → Byte} (hl : LvOk m g D) (h : RdB m D g s Gs) :
    iE m D g ≤ len m := iE_le hl h.2.2.2.2.2

end

/-! ## Cut lemmas -/

theorem ip4_cut {pc : Nat} {ph : Ip4} {m mh : Machine} (hA : (ip4F pc ph).A m mh) :
    Env.WF (envF cfg m mh) (SF cfg) ∧ Match (envF cfg m mh) (SF cfg) mh ∧
      RodataLoaded zesuImage mh ∧ mh.pc.toNat = pc := by
  obtain ⟨_, _, _, _, _, _, _, _, hpre, hpc, hcom, -⟩ := ip4F_iff.mp hA
  exact ⟨(cutF_facts hpre hcom).1, (cutF_facts hpre hcom).2, hcom.1, hpc⟩

/-- An unreachable cut. -/
theorem ip4_cutX {pc : Nat} {S : SState} {env : Machine → Machine → Env} {m mh : Machine}
    (hA : (ip4CX pc S env).A m mh) : False := hA

/-- Two bytes `k` of elements `el < eh` of the items, as `Rotate.SI lo hi`'s two regions. -/
theorem cutSI_facts {lo hi el eh k : Nat} {m mh : Machine} {G : Nat → Nat → Byte}
    (h : Pre cfg m) (hlo32 : lo < 32) (hhi32 : hi < 32) (hel : el < eh) (heh : eh < len m)
    (hk : k < cfg.E) (hs : SliceIs cfg.E (len m) (ptr m) mh G)
    (hlo : mh.reg (Fin.ofNat 32 lo) = ptr m + w (cfg.E * el + k))
    (hhi : mh.reg (Fin.ofNat 32 hi) = ptr m + w (cfg.E * eh + k)) :
    Env.WF (Rotate.envI lo hi mh) (Rotate.SI lo hi) ∧ Match (Rotate.envI lo hi mh) (Rotate.SI lo hi) mh := by
  have hfit := pre_hfit h
  have hram := pre_ram h
  have a1 := Rotate.slice_addr hfit (show el < len m by omega) hk
  have a2 := Rotate.slice_addr hfit heh hk
  have l2 := Rotate.elem_lt heh hk
  have hlt : cfg.E * el + k + 1 ≤ cfg.E * eh + k := by
    have := Nat.mul_le_mul_left cfg.E (show el + 1 ≤ eh by omega)
    rw [Nat.mul_succ] at this; omega
  refine ⟨entry_wf (m := mh) [((mh.reg (Fin.ofNat 32 lo), 1), Rotate.byteR),
      ((mh.reg (Fin.ofNat 32 hi), 1), Rotate.byteR)] ?_ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    · refine ⟨by simp [Rotate.byteR], by simp [Rotate.byteR, Nat.mod_one], ?_⟩
      simp only [Rotate.byteR, if_true]
      rw [hlo]; simp only [Machine.writable, Machine.inRange, a1, Bool.and_eq_true, decide_eq_true_eq]
      unfold Layout.ramLo Layout.ramHi at *; omega
    · refine ⟨by simp [Rotate.byteR], by simp [Rotate.byteR, Nat.mod_one], ?_⟩
      simp only [Rotate.byteR, if_true]
      rw [hhi]; simp only [Machine.writable, Machine.inRange, a2, Bool.and_eq_true, decide_eq_true_eq]
      unfold Layout.ramLo Layout.ramHi at *; omega
  · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_singleton,
      forall_eq, List.not_mem_nil, List.Pairwise.nil, and_true, Disjoint]
    rw [hlo, hhi, a1, a2]
    refine ⟨.inl ?_, fun _ h => h.elim⟩
    omega
  · refine entry_match (fun r hr s hs => ?_) (fun r j hr hj => ?_) (by simp)
    · simp only [Rotate.ovI] at hs
      by_cases e1 : r.val = lo
      · rw [if_pos e1, Option.some.injEq] at hs; subst hs
        have : r = Fin.ofNat 32 lo := by apply Fin.ext; simp [Fin.ofNat]; omega
        subst this
        simp [Sym.eval, entryEnv, Env.base]
      · by_cases e2 : r.val = hi
        · rw [if_neg e1, if_pos e2, Option.some.injEq] at hs; subst hs
          have : r = Fin.ofNat 32 hi := by apply Fin.ext; simp [Fin.ofNat]; omega
          subst this
          simp [Sym.eval, entryEnv, Env.base]
        · rw [if_neg e1, if_neg e2] at hs; simp at hs
    · have hj0 : j = 0 := Rotate.size_one_entry hj (by simp)
      subst hj0
      have hr2 : r = 0 ∨ r = 1 := by simp [Rotate.SI, entryState] at hr; omega
      rcases hr2 with rfl | rfl
      · have := hs _ (show el < len m by omega) k hk
        simp only [entryEnv, Env.base, List.getD_cons_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
        rw [hlo]; simp [this]
      · have := hs _ heh k hk
        simp only [entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero, BitVec.ofNat_eq_ofNat,
          BitVec.add_zero]
        rw [hhi]; simp [this]

/-- The first reversal's byte loop (`B10553+0x59b4`: a6, a7). -/
theorem ip4_cutI1 {m mh : Machine} (hA : (ip4F addr% B10553 + 0x59b4 .r1i).A m mh) :
    Env.WF (Rotate.envI 16 17 mh) (Rotate.SI 16 17) ∧ Match (Rotate.envI 16 17 mh) (Rotate.SI 16 17) mh ∧
      RodataLoaded zesuImage mh ∧ mh.pc.toNat = addr% B10553 + 0x59b4 := by
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hl, -, -, hP, -, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, Gi, ⟨⟨hb, -⟩, -, -, -, hbc, hcE⟩, hsl, h2d, hk⟩ := hP
  have hE := iE_le_of_rd hl hb
  have h16 := RegsAre.get hr (r := 16) (v := ptr m + w (104 * (a + d) + k)) (by simp [Ip4.regs])
  have h17 := RegsAre.get hr (r := 17) (v := ptr m + w (104 * (a + b - 1 - d) + k)) (by simp [Ip4.regs])
  exact ⟨(cutSI_facts hpre (by decide) (by decide) (show a + d < a + b - 1 - d by omega)
      (by omega) hk hsl h16 h17).1,
    (cutSI_facts hpre (by decide) (by decide) (show a + d < a + b - 1 - d by omega)
      (by omega) hk hsl h16 h17).2, hcom.1, hpc⟩

/-- The second reversal's byte loop (`B10553+0x5a14`: a7, t0). -/
theorem ip4_cutI2 {m mh : Machine} (hA : (ip4F addr% B10553 + 0x5a14 .r2i).A m mh) :
    Env.WF (Rotate.envI 17 5 mh) (Rotate.SI 17 5) ∧ Match (Rotate.envI 17 5 mh) (Rotate.SI 17 5) mh ∧
      RodataLoaded zesuImage mh ∧ mh.pc.toNat = addr% B10553 + 0x5a14 := by
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hl, -, -, hP, -, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, Gi, ⟨⟨hb, -⟩, -, -, -, hbc, hcE⟩, hsl, h2d, hk⟩ := hP
  have hE := iE_le_of_rd hl hb
  have h17 := RegsAre.get hr (r := 17) (v := ptr m + w (104 * (a + b + d) + k)) (by simp [Ip4.regs])
  have h5 := RegsAre.get hr (r := 5) (v := ptr m + w (104 * (c - 1 - d) + k)) (by simp [Ip4.regs])
  exact ⟨(cutSI_facts hpre (by decide) (by decide) (show a + b + d < c - 1 - d by omega)
      (by omega) hk hsl h17 h5).1,
    (cutSI_facts hpre (by decide) (by decide) (show a + b + d < c - 1 - d by omega)
      (by omega) hk hsl h17 h5).2, hcom.1, hpc⟩

/-- The third reversal's byte loop (`B10553+0x5a64`: a5, a6). -/
theorem ip4_cutI3 {m mh : Machine} (hA : (ip4F addr% B10553 + 0x5a64 .r3i).A m mh) :
    Env.WF (Rotate.envI 15 16 mh) (Rotate.SI 15 16) ∧ Match (Rotate.envI 15 16 mh) (Rotate.SI 15 16) mh ∧
      RodataLoaded zesuImage mh ∧ mh.pc.toNat = addr% B10553 + 0x5a64 := by
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hl, -, -, hP, -, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨Gs, Gi, ⟨⟨hb, -⟩, -, -, -, hbc, hcE⟩, hsl, h2d, hk⟩ := hP
  have hE := iE_le_of_rd hl hb
  have h15 := RegsAre.get hr (r := 15) (v := ptr m + w (104 * (a + d) + k)) (by simp [Ip4.regs])
  have h16 := RegsAre.get hr (r := 16) (v := ptr m + w (104 * (c - 1 - d) + k)) (by simp [Ip4.regs])
  exact ⟨(cutSI_facts hpre (by decide) (by decide) (show a + d < c - 1 - d by omega)
      (by omega) hk hsl h15 h16).1,
    (cutSI_facts hpre (by decide) (by decide) (show a + d < c - 1 - d by omega)
      (by omega) hk hsl h15 h16).2, hcom.1, hpc⟩

/-- The insertion sort's swap (`B10553+0x575c`, `SWd cfg 11 0 1`: elements `bs+j-1`, `bs+j`). -/
theorem ip4_cutWd {m mh : Machine} (hA : (ip4F addr% B10553 + 0x575c .isw).A m mh) :
    Env.WF (envWd cfg 11 0 1 m mh) (SWd cfg 11 0 1) ∧ Match (envWd cfg 11 0 1 m mh) (SWd cfg 11 0 1) mh ∧
      RodataLoaded zesuImage mh ∧ mh.pc.toNat = addr% B10553 + 0x575c := by
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hl, hip, -, hP, -, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨G1, Gc, Gi, -, ⟨-, -, -, -, hji, hin⟩, hb1, -, hsl, hk⟩ := hP
  have hF := ipFind_le hip.2 hip.1
  have hL := (lS_bounds hl).2
  have h11 := RegsAre.get hr (r := 11) (v := ptr m + w (104 * (iBs m D g s + b - 1) + k))
    (by simp [Ip4.regs])
  have hbF := ipBuf_le_find (L := lS m D g) (s := s)
  have hd : iBs m D g s + b - (iBs m D g s + b - 1) = 1 := by omega
  have key := cutWd_facts (c := cfg) (r := 11) (off := 0) (a := iBs m D g s + b - 1)
    (b := iBs m D g s + b) (k := k) hpre hcom (by decide) (by decide) (by decide) (by omega)
    (by simp only [iN, iF4, iBs] at hin ⊢; omega) hk hsl (by rw [h11, show cfg.E = 104 from rfl]; simp)
  rw [hd] at key
  exact ⟨key.1, key.2, hcom.1, hpc⟩

/-- The `pull` loop's head (`B10553+0x57bc`, `SPull`). -/
theorem ip4_cutPull {m mh : Machine} (hA : (ip4F addr% B10553 + 0x57bc .pl).A m mh) :
    Env.WF (envPull m mh) SPull ∧ Match (envPull m mh) SPull mh ∧
      RodataLoaded zesuImage mh ∧ mh.pc.toNat = addr% B10553 + 0x57bc := by
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, -, -, -, hP, -, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  have ha : a ≤ 1 := by rcases hP with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have h10 := RegsAre.get hr (r := 10) (v := frame cfg m + w (53672 + 40 * a)) (by simp [Ip4.regs])
  have hfs := cfg.fs_le
  obtain ⟨hl, hf, hlo, hhi, hal⟩ := pre_stack hpre
  have hfs' : cfg.fs = 54800 := rfl
  have hst' : cfg.stack = 55008 := rfl
  have hLo : Layout.ramLo = plat% ramAddr := rfl
  have hHi : Layout.ramHi = 0xc0000000 := rfl
  obtain ⟨hrod, h2, h8, -, hpres, -⟩ := hcom
  have hfr : (frame cfg m + w (53672 + 40 * a)).toNat = (frame cfg m).toNat + (53672 + 40 * a) :=
    toNat_add_ofNat (by omega)
  have hw1 : Machine.writable (mh.reg 10).toNat 40 = true := by
    rw [show mh.reg 10 = _ from h10, hfr]
    simp [Machine.writable, Machine.inRange]; omega
  refine ⟨entry_wf (m := mh) [((frame cfg m, 53672), ⟨some 53672, 16, true⟩),
      ((mh.reg 10, 40), ⟨some 40, 8, false⟩)] ?_ ?_, ?_, ?_, hpc⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    · refine ⟨by simp, ?_, ?_⟩
      · show (frame cfg m).toNat % 16 = 0
        omega
      · show Machine.writable (frame cfg m).toNat 53672 = true
        simp [Machine.writable, Machine.inRange]; omega
    · refine ⟨by simp, ?_, ?_⟩
      · show (mh.reg 10).toNat % 8 = 0
        rw [show mh.reg 10 = _ from h10, hfr]; omega
      · show Machine.readable (mh.reg 10).toNat 40 = true
        simp only [Machine.readable, Bool.or_eq_true]; exact Or.inr hw1
  · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_singleton, forall_eq,
      List.not_mem_nil, List.Pairwise.nil, and_true, Disjoint, false_implies, implies_true]
    rw [show mh.reg 10 = _ from h10, hfr]; omega
  · refine entry_match (fun i _ s hs => ?_) (fun r j hr' hj => ?_) (by simp)
    · by_cases e2 : i.val = 2
      · simp only [e2, if_true, Option.some.injEq] at hs; subst hs
        have : i = 2 := Fin.ext e2
        subst this
        simp [Sym.eval, entryEnv, Env.base, h2]
      · by_cases e8 : i.val = 8
        · simp only [e8, if_true, if_false, Option.some.injEq, show (8 : Nat) ≠ 2 by decide] at hs
          subst hs
          have : i = 8 := Fin.ext e8
          subst this
          simp only [Sym.eval_ptr, entryEnv, Env.base, List.getD_cons_zero]
          rw [show mh.reg 8 = m.reg 2 from h8]; unfold frame; exact ofInt_cancel _ 54800
        · by_cases e10 : i.val = 10
          · simp only [e10, if_true, if_false, Option.some.injEq, show (10 : Nat) ≠ 2 by decide,
              show (10 : Nat) ≠ 8 by decide] at hs
            subst hs
            have : i = 10 := Fin.ext e10
            subst this
            simp [Sym.eval, entryEnv, Env.base]
          · simp [e2, e8, e10] at hs
    · have hr2 : r = 0 ∨ r = 1 := by simp [SPull, entryState] at hr'; omega
      rcases hr2 with rfl | rfl
      · have hj' : j < 53672 := by simpa [entryEnv, Env.size] using hj
        simp only [entryEnv, Env.base, List.getD_cons_zero]
        rw [frame_eq_low hpre (show j < cfg.fs by simp only [cfg]; omega)]
        exact hpres _ (by simp only [cfg] at *; omega)
      · have hj' : j < 40 := by simpa [entryEnv, Env.size] using hj
        simp only [entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
        rw [show mh.reg 10 = _ from h10, add_w_add,
          frame_eq_low hpre (show 53672 + 40 * a + j < cfg.fs by simp only [cfg]; omega)]
        exact hpres _ (by simp only [cfg] at *; omega)
  · exact hrod

end ZesuExec.Fn.SortBlock.C10553
