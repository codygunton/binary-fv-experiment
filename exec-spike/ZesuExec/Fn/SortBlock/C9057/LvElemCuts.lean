import ZesuExec.Fn.SortBlock.C9057.LvElemFacts
import ZesuExec.Fn.SortBlock.C9057.QwLeaves1

/-!
# `sort.block.block__anon_9057`: cut lemmas of the element-copy cuts (programme plan S28)

The comparator returns of the three `mergeInto` loops (`B9057+0x1d8c`, `B9057+0x2148`,
`B9057+0x23e4`) and of `mergeExternal` (`B9057+0x33d4`) start in `SEl`: `cutEl_facts` with the two
compared elements and the destination (items `&items[e]` or cache `&cache[k]`, `el_item_ok`,
`el_cache_ok`), pairwise distinct by the merge's indices.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR qv qn qf qs7 qfl QwOk pa pb pe)

section
variable {m mh : Machine}

/-- The items and the frame in RAM, apart. -/
theorem el_layout (h : Pre cfg m) :
    Layout.ramLo ≤ (ptr m).toNat ∧ (ptr m).toNat + 24 * len m ≤ Layout.ramHi ∧
    Layout.ramLo ≤ (frame cfg m).toNat ∧ (frame cfg m).toNat + 13104 ≤ Layout.ramHi ∧
    ((ptr m).toNat + 24 * len m ≤ (frame cfg m).toNat ∨ (frame cfg m).toNat + 13104 ≤ (ptr m).toNat) := by
  have hr := pre_ram h
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  have hd := h.2.2.2.2.2.2.1
  unfold Disjoint at hd
  simp only [cfgE, cfg_stack, cfg_fs] at *
  omega

theorem el_ip (h : Pre cfg m) {e : Nat} (he : e < len m) : (ip m e).toNat = (ptr m).toNat + 24 * e :=
  toNat_add_ofNat (by have := pre_hfit h; rw [cfgE] at this; omega)

theorem el_cp (h : Pre cfg m) {k : Nat} (hk : k < 512) :
    (cpk m k).toNat = (frame cfg m).toNat + 392 + 24 * k := by
  rw [cpk, cbase, add_w_add, frame_addr h (by rw [cfg_fs]; omega)]; omega

theorem el_item_ok {G : Nat → Nat → Byte} (h : Pre cfg m) (hs : SliceIs cfg.E (len m) (ptr m) mh G)
    {e : Nat} (he : e < len m) : ∀ j < 24, (mh.mem (ip m e + w j)).isSome := by
  intro j hj
  rw [ip, add_w_add]; exact slice_some hs (by rw [cfgE]; omega)

theorem el_cache_ok (h : Pre cfg m) (hc : Common cfg m mh) {k : Nat} (hk : k < 512) :
    ∀ j < 24, (mh.mem (cpk m k + w j)).isSome := by
  intro j hj
  rw [cpk, cbase, add_w_add, add_w_add]; exact el_frame h hc (by rw [cfg_fs]; omega)

/-- The quad's starts: monotone, inside the items, at most 512 elements. -/
theorem qw_bounds {g D j : Nat} (hlv : LvOk m g D) (hq : QwOk m g D) (hj : 4 * j * g < D) :
    qv m D g j 0 ≤ qv m D g j 1 ∧ qv m D g j 1 ≤ qv m D g j 2 ∧ qv m D g j 2 ≤ qv m D g j 3 ∧
    qv m D g j 3 ≤ qv m D g j 4 ∧ qv m D g j 4 ≤ len m ∧ qv m D g j 4 ≤ qv m D g j 0 + 512 := by
  have hD := hlv.1
  have h0 := (C10553.quad_succ (m := m) (g := g) (j := j) hD 0).1
  have h1 := (C10553.quad_succ (m := m) (g := g) (j := j) hD 1).1
  have h2 := (C10553.quad_succ (m := m) (g := g) (j := j) hD 2).1
  have h3 := (C10553.quad_succ (m := m) (g := g) (j := j) hD 3).1
  have hl := qwE_le hlv hq hj
  have hq1 := hq.1
  have f : ∀ k, qf m D g j k ≤ 1 := fun k => by unfold qf; split <;> omega
  have := f 0; have := f 1; have := f 2; have := f 3
  simp only [show (0 : Nat) + 1 = 1 from rfl, show (1 : Nat) + 1 = 2 from rfl,
    show (2 : Nat) + 1 = 3 from rfl, show (3 : Nat) + 1 = 4 from rfl] at h0 h1 h2 h3
  omega

/-- A pair's `A` is at most 512 elements. -/
theorem pw_bounds {g D j : Nat} (hlv : LvOk m g D) (h512 : lS m D g < 512) (hj : 2 * j * g < D) :
    pa m D g j + 4 ≤ pb m D g j ∧ pb m D g j + 4 ≤ pe m D g j ∧ pe m D g j ≤ len m ∧
    pb m D g j ≤ pa m D g j + 512 := by
  obtain ⟨hab, hbe, hel, -⟩ := C10553.pair_bounds hlv hj
  have e1 := (C10553.pair_succ (m := m) (g := g) (j := j) hlv.1).1
  refine ⟨hab, hbe, hel, ?_⟩
  rw [e1]; split <;> omega

end

theorem B9057.cut_1d8c : CutOK B9057.plan B9057.plan.cuts[199]! := by
  cut_intro
  intro m mh hA
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, -, hP, hr⟩ := qwF_iff.mp hA
  obtain ⟨Gc, Ch, ⟨⟨-, hs⟩, -⟩, -, hai, hbt, -⟩ := hP
  obtain ⟨q01, q12, q23, q34, q4l, q4a⟩ := qw_bounds hlv hq hj
  simp only [Qw.regs, RegsAre] at hr
  obtain ⟨-, -, r19, r20, r21, -⟩ := hr
  obtain ⟨L1, L2, L3, L4, L5⟩ := el_layout hpre
  have e19 := el_cp hpre (m := m) (k := ai + bi + t) (by omega)
  have e20 := el_ip hpre (m := m) (e := qv m D g j 1 + bi + t) (by omega)
  have e21 := el_ip hpre (m := m) (e := qv m D g j 0 + ai) (by omega)
  have ⟨wf, mt⟩ := cutEl_facts (r0 := 20) (r1 := 21) (rd := 19) hpre hcom (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl | rfl) <;>
      simp only [r19, r20, r21, e19, e20, e21] <;> omega)
    (by simp only [r19, r20, r21, List.pairwise_cons, List.mem_cons, forall_eq_or_imp, forall_eq,
        List.not_mem_nil, List.Pairwise.nil, and_true, Disjoint, false_implies, implies_true, e19, e20, e21]
        omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl | rfl)
        · rw [r20]; exact el_item_ok hpre hs (by omega)
        · rw [r21]; exact el_item_ok hpre hs (by omega)
        · rw [r19]; exact el_cache_ok hpre hcom (by omega))
  exact ⟨wf, mt, hcom.1, hpc⟩

theorem B9057.cut_2148 : CutOK B9057.plan B9057.plan.cuts[211]! := by
  cut_intro
  intro m mh hA
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, -, hP, hr⟩ := qwF_iff.mp hA
  obtain ⟨Gc, Ch, ⟨⟨-, hs⟩, -⟩, -, -, hai, hbt, -⟩ := hP
  obtain ⟨q01, q12, q23, q34, q4l, q4a⟩ := qw_bounds hlv hq hj
  simp only [Qw.regs, RegsAre] at hr
  obtain ⟨-, -, -, r20, r21, r22, -⟩ := hr
  obtain ⟨L1, L2, L3, L4, L5⟩ := el_layout hpre
  have e20 := el_cp hpre (m := m) (k := qv m D g j 2 - qv m D g j 0 + (ai + bi + t)) (by omega)
  have e21 := el_ip hpre (m := m) (e := qv m D g j 3 + bi + t) (by omega)
  have e22 := el_ip hpre (m := m) (e := qv m D g j 2 + ai) (by omega)
  have ⟨wf, mt⟩ := cutEl_facts (r0 := 21) (r1 := 22) (rd := 20) hpre hcom (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl | rfl) <;>
      simp only [r20, r21, r22, e20, e21, e22] <;> omega)
    (by simp only [r20, r21, r22, List.pairwise_cons, List.mem_cons, forall_eq_or_imp, forall_eq,
        List.not_mem_nil, List.Pairwise.nil, and_true, Disjoint, false_implies, implies_true, e20, e21, e22]
        omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl | rfl)
        · rw [r21]; exact el_item_ok hpre hs (by omega)
        · rw [r22]; exact el_item_ok hpre hs (by omega)
        · rw [r20]; exact el_cache_ok hpre hcom (by omega))
  exact ⟨wf, mt, hcom.1, hpc⟩

theorem B9057.cut_23e4 : CutOK B9057.plan B9057.plan.cuts[219]! := by
  cut_intro
  intro m mh hA
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, -, hP, hr⟩ := qwF_iff.mp hA
  obtain ⟨Gc, Ch, Gm, ⟨-, hs, -⟩, -, hai, hbt, -⟩ := hP
  obtain ⟨q01, q12, q23, q34, q4l, q4a⟩ := qw_bounds hlv hq hj
  simp only [Qw.regs, RegsAre] at hr
  obtain ⟨-, -, -, r20, r21, -, -, -, -, r26, -⟩ := hr
  obtain ⟨L1, L2, L3, L4, L5⟩ := el_layout hpre
  have e20 := el_cp hpre (m := m) (k := qv m D g j 2 - qv m D g j 0 + (bi + t)) (by omega)
  have e21 := el_cp hpre (m := m) (k := ai) (by omega)
  have e26 := el_ip hpre (m := m) (e := qv m D g j 0 + (ai + bi + t)) (by omega)
  have ⟨wf, mt⟩ := cutEl_facts (r0 := 20) (r1 := 21) (rd := 26) hpre hcom (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl | rfl) <;>
      simp only [r20, r21, r26, e20, e21, e26] <;> omega)
    (by simp only [r20, r21, r26, List.pairwise_cons, List.mem_cons, forall_eq_or_imp, forall_eq,
        List.not_mem_nil, List.Pairwise.nil, and_true, Disjoint, false_implies, implies_true, e20, e21, e26]
        omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl | rfl)
        · rw [r20]; exact el_cache_ok hpre hcom (by omega)
        · rw [r21]; exact el_cache_ok hpre hcom (by omega)
        · rw [r26]; exact el_item_ok hpre hs (by omega))
  exact ⟨wf, mt, hcom.1, hpc⟩

theorem B9057.cut_33d4 : CutOK B9057.plan B9057.plan.cuts[234]! := by
  cut_intro
  intro m mh hA
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, -, hP, hr⟩ := pwF_iff.mp hA
  obtain ⟨⟨Gc, Gm, -, hs, -⟩, hj, hai, hbt⟩ := hP
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨r9, -, r19, r20, -⟩ := hr
  obtain ⟨L1, L2, L3, L4, L5⟩ := el_layout hpre
  have e9 := el_ip hpre (m := m) (e := pa m D g j + ai + bi + t) (by omega)
  have e19 := el_cp hpre (m := m) (k := ai) (by omega)
  have e20 := el_ip hpre (m := m) (e := pb m D g j + bi + t) (by omega)
  have ⟨wf, mt⟩ := cutEl_facts (r0 := 20) (r1 := 19) (rd := 9) hpre hcom (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl | rfl) <;>
      simp only [r9, r19, r20, e9, e19, e20] <;> omega)
    (by simp only [r9, r19, r20, List.pairwise_cons, List.mem_cons, forall_eq_or_imp, forall_eq,
        List.not_mem_nil, List.Pairwise.nil, and_true, Disjoint, false_implies, implies_true, e9, e19, e20]
        omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl | rfl)
        · rw [r20]; exact el_item_ok hpre hs (by omega)
        · rw [r19]; exact el_cache_ok hpre hcom (by omega)
        · rw [r9]; exact el_item_ok hpre hs (by omega))
  exact ⟨wf, mt, hcom.1, hpc⟩

/-- The swap loops' two elements `x < y` of a pair: the `SSw` cut facts. -/
theorem sw_facts {m mh : Machine} {rX oX rY oY x y : Nat} {G : Nat → Nat → Byte} (hpre : Pre cfg m)
    (hcom : Common cfg m mh) (hs : SliceIs cfg.E (len m) (ptr m) mh G) (hxy : x < y) (hy : y < len m)
    (hX : rX < 32) (hY : rY < 32) (hXY : rX ≠ rY) (hX2 : rX ≠ 2) (hX8 : rX ≠ 8) (hY2 : rY ≠ 2) (hY8 : rY ≠ 8)
    (rx : mh.reg (Fin.ofNat 32 rX) = ip m y + w oX) (ry : mh.reg (Fin.ofNat 32 rY) = ip m x + w oY) :
    Env.WF (envSw rX oX rY oY m mh) (SSw rX oX rY oY) ∧
      Match (envSw rX oX rY oY m mh) (SSw rX oX rY oY) mh := by
  obtain ⟨L1, L2, L3, L4, L5⟩ := el_layout hpre
  have ex := el_ip hpre (m := m) (e := x) (by omega)
  have ey := el_ip hpre (m := m) (e := y) hy
  have cx : mh.reg (Fin.ofNat 32 rY) - w oY = ip m x := by rw [ry]; exact BitVec.add_sub_cancel _ _
  have cy : mh.reg (Fin.ofNat 32 rX) - w oX = ip m y := by rw [rx]; exact BitVec.add_sub_cancel _ _
  refine cutSw_facts hpre hcom hX hY hXY hX2 hX8 hY2 hY8 ?_ ?_ ?_
  · rw [cx, cy]; simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl) <;> simp only [ex, ey] <;> omega
  · rw [cx, cy]
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, forall_eq, List.not_mem_nil,
      List.Pairwise.nil, and_true, Disjoint, false_implies, implies_true, ex, ey, cfg_fs]
    omega
  · rw [cx, cy]; simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    · exact el_item_ok hpre hs hy
    · exact el_item_ok hpre hs (by omega)

theorem B9057.cut_2e3c : CutOK B9057.plan B9057.plan.cuts[227]! := by
  cut_intro
  intro m mh hA
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, -, hP, hr⟩ := pwF_iff.mp hA
  obtain ⟨⟨Gc, -, hs, -⟩, hj, ht⟩ := hP
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨r10, r12, -⟩ := hr
  have ⟨wf, mt⟩ := sw_facts (rX := 12) (rY := 10) hpre hcom hs (x := pa m D g j + t)
    (y := pb m D g j - 1 - t) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) r12 r10
  exact ⟨wf, mt, hcom.1, hpc⟩

theorem B9057.cut_2ffc : CutOK B9057.plan B9057.plan.cuts[228]! := by
  cut_intro
  intro m mh hA
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, -, hP, hr⟩ := pwF_iff.mp hA
  obtain ⟨⟨Gc, -, hs, -⟩, hj, ht⟩ := hP
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨-, -, r11, r12, -⟩ := hr
  have ⟨wf, mt⟩ := sw_facts (rX := 11) (rY := 12) hpre hcom hs (x := pb m D g j + t)
    (y := pe m D g j - 1 - t) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) r11 r12
  exact ⟨wf, mt, hcom.1, hpc⟩

theorem B9057.cut_31a8 : CutOK B9057.plan B9057.plan.cuts[229]! := by
  cut_intro
  intro m mh hA
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, -, hP, hr⟩ := pwF_iff.mp hA
  obtain ⟨⟨Gc, -, hs, -⟩, hj, ht⟩ := hP
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨-, r10, -, r25, -⟩ := hr
  have ⟨wf, mt⟩ := sw_facts (rX := 25) (rY := 10) hpre hcom hs (x := pa m D g j + t)
    (y := pe m D g j - 1 - t) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) r25 r10
  exact ⟨wf, mt, hcom.1, hpc⟩

end ZesuExec.Fn.SortBlock.C9057
