import ZesuExec.Fn.F6.Vc

/-! # F6 leaves of fields 9..11 (the required integers, their byte loops) and their items -/

namespace ZesuExec.Fn.F6
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

set_option linter.unusedSimpArgs false

variable {img : Image}

/-! ## The required integers (fields 9..11) and their byte loops -/

/-- The call of decodeItem for field 12 (from field 11 or its loop). -/
theorem to12 {m mh m1 : Machine} (n : Nums m) (e : Entry img m) (hc : Fr m mh) {c : Word}
    {x : Nat → Option Sym} {lS : SState} (hm1 : Match (envC m mh c) lS m1)
    (hfr : SameOutside (InWritable (envC m mh c) (SC x)) mh m1) (hk : keepOK lS = true)
    (hex : m1.pc.toNat = F2.entry) {o r v0 v1 v2 : Nat} (hor : o + r ≤ (m.reg 12).toNat)
    (hr : 0 < r) (g1 : lS.reg 1 = .lit ret12) (g10 : lS.reg 10 = .ptr 0 104)
    (g11 : (lS.reg 11).eval (envC m mh c) = m.reg 11 + BitVec.ofNat 64 o)
    (g12 : (lS.reg 12).eval (envC m mh c) = BitVec.ofNat 64 r)
    (g19 : lS.reg 19 = lS.reg 11) (g18 : lS.reg 18 = lS.reg 12)
    (g21 : (lS.reg 21).eval (envC m mh c) = BitVec.ofNat 64 v0)
    (g22 : (lS.reg 22).eval (envC m mh c) = BitVec.ofNat 64 v1)
    (g20 : (lS.reg 20).eval (envC m mh c) = BitVec.ofNat 64 v2)
    (hw : walk (inputOf m) = fieldWalk (schedule.drop 12) (sl m o r) [v0, v1, v2])
    {rem t : Nat} {c2 : F2.Contract img} {c3 : F3.Contract img} {rr : img.RoRange}
    {sub : image.Sub img} (hrem : 75 + 818 ≤ rem) :
    ExitGoal (F6.plan img) ⟨m, c2, c3, rr, sub⟩ m1 rem (.call t ret12) := by
  refine call_goal (k := kD) (x := ()) (c' := c12) rfl hex (mem_cut (by simp [vcPlan])) rfl
    (fun _ => by simp only [kD, c12, cutR, F2.bound]; omega)
    (call_d n e hc hm1 hfr hk (off := 104) (by decide) (by decide) hor g1 (by decide)
      (by decide) (by rw [g10]; simp [Sym.eval, (envC_facts m mh c).b0]) g11 g12
      fun m2 hs2 hpc2 hregs _ => ⟨hpc2, e, hpc2, _, _, _, _, _, ⟨hs2, ?_, ?_, ?_, ?_, ?_, hr, hw⟩⟩)
  · rw [hregs 19 (by decide)]; show (lS.reg 19).eval _ = _; rw [g19]; exact g11
  · rw [hregs 18 (by decide)]; show (lS.reg 18).eval _ = _; rw [g18]; exact g12
  · exact (hregs 21 (by decide)).trans g21
  · exact (hregs 22 (by decide)).trans g22
  · exact (hregs 20 (by decide)).trans g20

/-- The call of decodeItem for field 11 (from field 10 or its loop). -/
theorem to11 {m mh m1 : Machine} (n : Nums m) (e : Entry img m) (hc : Fr m mh) {c : Word}
    {x : Nat → Option Sym} {lS : SState} (hm1 : Match (envC m mh c) lS m1)
    (hfr : SameOutside (InWritable (envC m mh c) (SC x)) mh m1) (hk : keepOK lS = true)
    (hex : m1.pc.toNat = F2.entry) {o r v0 v1 : Nat} (hor : o + r ≤ (m.reg 12).toNat)
    (g1 : lS.reg 1 = .lit ret11) (g10 : lS.reg 10 = .ptr 0 280)
    (g11 : (lS.reg 11).eval (envC m mh c) = m.reg 11 + BitVec.ofNat 64 o)
    (g12 : (lS.reg 12).eval (envC m mh c) = BitVec.ofNat 64 r)
    (g19 : lS.reg 19 = lS.reg 11) (g18 : lS.reg 18 = lS.reg 12)
    (g21 : (lS.reg 21).eval (envC m mh c) = BitVec.ofNat 64 v0)
    (g22 : (lS.reg 22).eval (envC m mh c) = BitVec.ofNat 64 v1)
    (hw : walk (inputOf m) = fieldWalk (schedule.drop 11) (sl m o r) [v0, v1])
    {rem t : Nat} {c2 : F2.Contract img} {c3 : F3.Contract img} {rr : img.RoRange}
    {sub : image.Sub img} (hrem : 75 + 955 ≤ rem) :
    ExitGoal (F6.plan img) ⟨m, c2, c3, rr, sub⟩ m1 rem (.call t ret11) := by
  refine call_goal (k := kD) (x := ()) (c' := c11) rfl hex (mem_cut (by simp [vcPlan])) rfl
    (fun _ => by simp only [kD, c11, cutR, F2.bound]; omega)
    (call_d n e hc hm1 hfr hk (off := 280) (by decide) (by decide) hor g1 (by decide)
      (by decide) (by rw [g10]; simp [Sym.eval, (envC_facts m mh c).b0]) g11 g12
      fun m2 hs2 hpc2 hregs _ => ⟨hpc2, e, hpc2, _, _, _, _, hs2, ?_, ?_, ?_, ?_, hw⟩)
  · rw [hregs 19 (by decide)]; show (lS.reg 19).eval _ = _; rw [g19]; exact g11
  · rw [hregs 18 (by decide)]; show (lS.reg 18).eval _ = _; rw [g18]; exact g12
  · exact (hregs 21 (by decide)).trans g21
  · exact (hregs 22 (by decide)).trans g22

/-- The call of decodeItem for field 10 (from field 9 or its loop). -/
theorem to10 {m mh m1 : Machine} (n : Nums m) (e : Entry img m) (hc : Fr m mh) {c : Word}
    {x : Nat → Option Sym} {lS : SState} (hm1 : Match (envC m mh c) lS m1)
    (hfr : SameOutside (InWritable (envC m mh c) (SC x)) mh m1) (hk : keepOK lS = true)
    (hex : m1.pc.toNat = F2.entry) {o r v0 : Nat} (hor : o + r ≤ (m.reg 12).toNat)
    (g1 : lS.reg 1 = .lit ret10) (g10 : lS.reg 10 = .ptr 0 280)
    (g11 : (lS.reg 11).eval (envC m mh c) = m.reg 11 + BitVec.ofNat 64 o)
    (g12 : (lS.reg 12).eval (envC m mh c) = BitVec.ofNat 64 r)
    (g18 : lS.reg 18 = lS.reg 11) (g20 : lS.reg 20 = lS.reg 12)
    (g21 : (lS.reg 21).eval (envC m mh c) = BitVec.ofNat 64 v0)
    (hw : walk (inputOf m) = fieldWalk (schedule.drop 10) (sl m o r) [v0])
    {rem t : Nat} {c2 : F2.Contract img} {c3 : F3.Contract img} {rr : img.RoRange}
    {sub : image.Sub img} (hrem : 75 + 1091 ≤ rem) :
    ExitGoal (F6.plan img) ⟨m, c2, c3, rr, sub⟩ m1 rem (.call t ret10) := by
  refine call_goal (k := kD) (x := ()) (c' := c10) rfl hex (mem_cut (by simp [vcPlan])) rfl
    (fun _ => by simp only [kD, c10, cutR, F2.bound]; omega)
    (call_d n e hc hm1 hfr hk (off := 280) (by decide) (by decide) hor g1 (by decide)
      (by decide) (by rw [g10]; simp [Sym.eval, (envC_facts m mh c).b0]) g11 g12
      fun m2 hs2 hpc2 hregs _ => ⟨hpc2, e, hpc2, _, _, _, hs2, ?_, ?_, ?_, hw⟩)
  · rw [hregs 18 (by decide)]; show (lS.reg 18).eval _ = _; rw [g18]; exact g11
  · rw [hregs 20 (by decide)]; show (lS.reg 20).eval _ = _; rw [g20]; exact g12
  · exact (hregs 21 (by decide)).trans g21

/-- A back edge: the loop head again, one byte further. -/
theorem back_step {m mh0 mh : Machine} (n : Nums m) (e : Entry img m) {acc : Fin 32}
    (hacc : acc.val = 20 ∨ acc.val = 21 ∨ acc.val = 22) {lh o h p j : Nat}
    (hI : LInv m mh0 mh acc lh o h p j) {l : Leaf} (hB : BackOK acc.val lh l)
    (hcs : ∀ b ∈ l.conds, b.eval (envC m mh (BitVec.ofNat 64 (o + h + j))) = true) :
    j + 1 < p ∧ (∀ ob ∈ l.obligs, ob.holds (envC m mh (BitVec.ofNat 64 (o + h + j)))) ∧
    l.S.steps = 5 ∧ ∀ m', Match (envC m mh (BitVec.ofNat 64 (o + h + j))) l.S m' →
      ExitOk (envC m mh (BitVec.ofNat 64 (o + h + j))) l.exit m' →
      SameOutside (InWritable (envC m mh (BitVec.ofNat 64 (o + h + j))) (SC xL)) mh m' →
      m'.pc.toNat = lh ∧ LInv m mh0 m' acc lh o h p (j + 1) := by
  obtain ⟨hex0, hc0, hob, hst, hmem, hreg, h11, hac, hrs⟩ := hB
  have hc := hI.frm hacc
  have hfit := hI.fit; have hjp := hI.jp; have hp8 := hI.p8
  have hlen := n.inHi; unfold Layout.inputHi at hlen
  have hj1 : j + 1 < p := by
    rw [hc0] at hcs
    have := hcs _ (List.mem_singleton_self _)
    have v12 : (Sym.var 12).eval (envC m mh (BitVec.ofNat 64 (o + h + j))) =
        m.reg 11 + BitVec.ofNat 64 (o + h + p) := (var_eval 12).trans hI.last
    simp only [SBool.eval, cur_eval, v12, bne_iff_ne, ne_eq] at this
    rcases Nat.lt_or_ge (j + 1) p with h' | h'
    · exact h'
    · exact (this (by rw [show o + h + j + 1 = o + h + p by omega])).elim
  have hacc' := hI.acc_eval n
  refine ⟨hj1, ?_, hst, fun m' hm' hex hfr => ?_⟩
  · rw [hob]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Oblig.holds, Sym.eval,
      (envC_facts m mh _).v32, (envC_facts m mh _).s2]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hm'' : m'.mem = mh.mem :=
    F2.mem_eq_of_nowrite hm' hfr hmem (by rw [hreg]; rfl) (hc.init n e _)
  have g : ∀ i : Fin 32,
      m'.reg i = (l.S.reg i.val).eval (envC m mh (BitVec.ofNat 64 (o + h + j))) :=
    fun i => (hm'.regs i).symm
  have hpc' : m'.pc.toNat = lh := by rw [hex0] at hex; exact hex
  refine ⟨hpc', hpc', fun i h1 h2 h3 => ?_, hm''.trans hI.mem, hI.fr, hfit, hp8, by omega, ?_, ?_,
    ?_⟩
  · rw [g i, hrs i.val i.isLt h1 h2 (fun h' => h3 (Fin.ext h')),
      (Fr.match (c := BitVec.ofNat 64 (o + h + j)) n e hc (xL_ok hI.cur)).regs i]
    exact hI.regs i h1 h2 h3
  · rw [g acc, hac, hacc']
  · rw [g 11]; show (l.S.reg 11).eval _ = _
    rw [h11, cur_eval, show o + h + j + 1 = o + h + (j + 1) by omega]
  · rw [g 12]; show (l.S.reg 12).eval _ = _
    rw [hrs 12 (by decide) (by decide) (by decide) (by omega)]
    exact ((Fr.match n e hc (xL_ok hI.cur)).regs 12).trans hI.last

/-- A loop exit is taken at the last payload byte. -/
theorem exit_last {m mh0 mh : Machine} {acc : Fin 32} {lh o h p j : Nat}
    (hI : LInv m mh0 mh acc lh o h p j) (n : Nums m) {l : Leaf}
    (hhd : l.conds.head? = some (.eq curL (.var 12)))
    (hcs : ∀ b ∈ l.conds, b.eval (envC m mh (BitVec.ofNat 64 (o + h + j))) = true) : j + 1 = p := by
  have hfit := hI.fit; have hjp := hI.jp; have hp8 := hI.p8
  have hlen := n.inHi; unfold Layout.inputHi at hlen
  have hcs1 := hcs _ (List.mem_of_mem_head? hhd)
  have v12 : (Sym.var 12).eval (envC m mh (BitVec.ofNat 64 (o + h + j))) =
      m.reg 11 + BitVec.ofNat 64 (o + h + p) := (var_eval 12).trans hI.last
  simp only [SBool.eval, cur_eval, v12, beq_iff_eq] at hcs1
  have := add_small_inj (x := o + h + j + 1) (y := o + h + p) (by omega) (by omega) hcs1
  omega

theorem leaves11 : ∀ l ∈ run11_leaves, LeafGoal (F6.plan img) c11 l := by
  intro l hl
  refine lg rfl fun g mh hA hcs => ?_
  obtain ⟨m, _, _, _, _⟩ := g
  dsimp only [c11, cutR] at hA
  obtain ⟨e, hpc, o, r, v0, v1, hs, r19, r18, r21, r22, hw⟩ := hA
  have n := e.nums
  dsimp only [c11, cutR] at hcs ⊢
  have ef := envC_facts m mh c0
  have hr64 := hs.r64 n
  have hfit := hs.fit
  have hlen := n.inHi; unfold Layout.inputHi at hlen
  have v18 : (Sym.var 18).eval (envC m mh c0) = BitVec.ofNat 64 r := (var_eval 18).trans r18
  have v19 : (Sym.var 19).eval (envC m mh c0) = m.reg 11 + BitVec.ofNat 64 o :=
    (var_eval 19).trans r19
  have v21 : (Sym.var 21).eval (envC m mh c0) = BitVec.ofNat 64 v0 := (var_eval 21).trans r21
  have v22 : (Sym.var 22).eval (envC m mh c0) = BitVec.ofNat 64 v1 := (var_eval 22).trans r22
  simp only [run11_leaves, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases int_step hs hw with ⟨hwn, hst⟩ | ⟨b, h, p, hst, hfl, hpl, hcw, hp64, hbad, hok⟩
  · rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simpa using retT_aligned e mh c0, by decide, fun m' hm' hex hfr =>
        ret_goal (err_exit (v := .lit 3) n hs.fr hm' hfr hex (by decide) (by decide)
          (by decide) rfl hwn)⟩
    all_goals leaf_infeasible
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
  · leaf_infeasible
  · -- a list
    iconds
    have hb : b = true := by cases b <;> simp_all
    exact ⟨by simpa using retT_aligned e mh c0, by decide, fun m' hm' hex hfr =>
      ret_goal (err_exit (v := .lit 3) n hs.fr hm' hfr hex (by decide) (by decide) (by decide)
        rfl (hbad (.inl hb)))⟩
  · -- more than 8 payload bytes
    iconds
    exact ⟨by simpa using retT_aligned e mh c0, by decide, fun m' hm' hex hfr =>
      ret_goal (err_exit (v := .lit 3) n hs.fr hm' hfr hex (by decide) (by decide) (by decide)
        rfl (hbad (.inr hcs.2.2)))⟩
  · -- empty payload, more fields: decodeItem for field 12
    iconds
    obtain ⟨-, hb', -, hp0, h1⟩ := hcs
    subst hp0
    obtain ⟨hhp, -, hw'⟩ := hok hb' (by omega)
    rw [v18, hcw] at h1
    have hrc := cond_len' hr64 h1
    rw [Nat.mod_eq_of_lt (by omega)] at hrc
    rw [bigEndian_sl0] at hw'
    refine ⟨by simp, by decide, fun m1 hm1 hex hfr => ?_⟩
    refine to12 n e hs.fr hm1 hfr (by decide) hex (o := o + (h + 0)) (r := r - (h + 0))
      (by omega) (by omega) rfl rfl ?_ ?_ rfl rfl v21 v22 rfl hw' (by decide)
    · show (Sym.var 19).eval _ + (Sym.init 0 304 8).eval _ = _
      rw [v19, hcw, ofNat_add_ofNat]
    · show (Sym.var 18).eval _ - (Sym.init 0 304 8).eval _ = _
      rw [v18, hcw, adv_len' hr64 (by omega)]
  · -- empty payload, nothing left: success
    iconds
    obtain ⟨-, hb', -, hp0, h1⟩ := hcs
    subst hp0
    obtain ⟨hhp, -, hw'⟩ := hok hb' (by omega)
    rw [v18, hcw] at h1
    have hrc := cond_len hr64 h1
    rw [Nat.mod_eq_of_lt (by omega)] at hrc
    rw [bigEndian_sl0, show r - (h + 0) = 0 by omega, (sl_nil (by omega)).mpr rfl] at hw'
    simp only [schedule, List.drop, fw_nil, Kind.required, Bool.false_eq_true, if_false,
      List.cons_append, List.nil_append] at hw'
    refine ⟨by simpa using retT_aligned e mh c0, by decide, fun m' hm' hex hfr => ?_⟩
    exact ret_goal (succ_exit' n hs.fr hm' hfr hex (by decide) hw' v21 v22 rfl (opt_none rfl)
      (opt_none rfl) (opt_none rfl))
  · -- the byte loop
    iconds
    obtain ⟨-, hb', hp8, hp0⟩ := hcs
    have hp0' : p ≠ 0 := fun h0 => by subst h0; simp at hp0
    have hp8' : p ≤ 8 := by omega
    obtain ⟨hhp, hptr, hw'⟩ := hok hb' hp8'
    refine ⟨by simp, by decide, fun m' hm' hex hfr => ?_⟩
    obtain ⟨hc', -, -⟩ := Fr.of_leaf n e hs.fr hm' hfr (by decide)
    have g := reg_eval hm'
    have hI : LInv m m' m' 20 loop11 o h p 0 := by
      refine ⟨hex, fun _ _ _ _ => rfl, rfl, hc', by omega, hp8', by omega, ?_, ?_, ?_⟩
      · rw [g 20]; show (Sym.lit 0).eval _ = _; rw [bigEndian_sl0]; rfl
      · rw [g 11]; show (Sym.init 0 280 8).eval _ = _; rw [hptr (by omega)]; rfl
      · rw [g 12]; show (Sym.init 0 280 8).eval _ + (Sym.init 0 288 8).eval _ = _
        rw [hptr (by omega), hpl, ofNat_add_ofNat]
    refine at_goal rfl (c' := cL11) (mem_cut (by simp [vcPlan])) hex
      ⟨e, m', o, r, h, p, 0, v0, v1, hI, hfit, hhp, (g 18).trans v18, (g 19).trans v19,
        (g 10).trans hcw, (g 21).trans v21, (g 22).trans v22, hw'⟩ ?_
    show budL 907 m' ≤ 955 - 13
    rw [budL, hI.diff n]; omega

theorem leavesL11 : ∀ l ∈ runL11_leaves, LeafGoal (F6.plan img) cL11 l := by
  intro l hl
  refine lg rfl fun g mh hA hcs => ?_
  obtain ⟨m, _, _, _, _⟩ := g
  dsimp only [cL11, cutL] at hA
  obtain ⟨e, mh0, o, r, h, p, j, v0, v1, hI, hfit, hhp, m18, m19, m10, m21, m22, hw'⟩ := hA
  have n := e.nums
  dsimp only [cL11, cutL] at hcs ⊢
  have hbud : budL 907 mh = (p - j - 1) * 5 + 907 := by rw [budL, hI.diff n]
  rw [hbud]
  rw [hI.c] at hcs ⊢
  have hls : ∀ l ∈ runL11_leaves, BackOK 20 loop11 l ∨
      (l.exit ≠ .at loop11 ∧ l.conds.head? = some (.eq curL (.var 12))) := by decide
  rcases hls l hl with hB | ⟨hne, hhd⟩
  · obtain ⟨hj1, hob, hst, hK⟩ := back_step n e (by decide) hI hB hcs
    refine ⟨hob, by omega, fun m' hm' hex hfr => ?_⟩
    obtain ⟨hpc', hI'⟩ := hK m' hm' hex hfr
    rw [hB.1]
    refine at_goal rfl (c' := cL11) (mem_cut (by simp [vcPlan])) hpc'
      ⟨e, mh0, o, r, h, p, j + 1, v0, v1, hI', hfit, hhp, m18, m19, m10, m21, m22, hw'⟩ ?_
    show budL 907 m' ≤ _
    rw [budL, hI'.diff n, hst]; omega
  have hj := exit_last hI n hhd hcs
  have hr64 : r < 2 ^ 64 := by have := n.inHi; unfold Layout.inputHi at this; omega
  have hjp := hI.jp
  have w : ∀ i : Fin 32, i.val ≠ 11 → i.val ≠ 13 → i ≠ 20 →
      (Sym.var i.val).eval (envC m mh (BitVec.ofNat 64 (o + h + j))) = mh0.reg i :=
    fun i h1 h2 h3 => (var_eval i).trans (hI.regs i h1 h2 h3)
  have w18 : (Sym.var 18).eval (envC m mh (BitVec.ofNat 64 (o + h + j))) = BitVec.ofNat 64 r :=
    (w 18 (by decide) (by decide) (by decide)).trans m18
  have w19 : (Sym.var 19).eval (envC m mh (BitVec.ofNat 64 (o + h + j))) =
      m.reg 11 + BitVec.ofNat 64 o := (w 19 (by decide) (by decide) (by decide)).trans m19
  have w10 : (Sym.var 10).eval (envC m mh (BitVec.ofNat 64 (o + h + j))) =
      BitVec.ofNat 64 (h + p) := (w 10 (by decide) (by decide) (by decide)).trans m10
  have w21 : (Sym.var 21).eval (envC m mh (BitVec.ofNat 64 (o + h + j))) = BitVec.ofNat 64 v0 :=
    (w 21 (by decide) (by decide) (by decide)).trans m21
  have w22 : (Sym.var 22).eval (envC m mh (BitVec.ofNat 64 (o + h + j))) = BitVec.ofNat 64 v1 :=
    (w 22 (by decide) (by decide) (by decide)).trans m22
  have wacc := hI.acc_eval n
  rw [show j + 1 = p from hj] at wacc
  have hob : Oblig.holds (envC m mh (BitVec.ofNat 64 (o + h + j))) (.inBounds 2 0 (.var 32) 1 1) := by
    have hfit' := hI.fit; have hlen := n.inHi; unfold Layout.inputHi at hlen
    simp only [Oblig.holds, Sym.eval, (envC_facts m mh _).v32, (envC_facts m mh _).s2]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [runL11_leaves, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact absurd rfl hne
  · -- more fields: decodeItem for field 12
    conds
    obtain ⟨-, h1⟩ := hcs
    rw [w18, w10] at h1
    have hrc := cond_len' hr64 h1
    rw [Nat.mod_eq_of_lt (by omega)] at hrc
    refine ⟨by simpa using hob, by dsimp only; omega, fun m1 hm1 hex1 hfr1 => ?_⟩
    refine to12 n e (hI.frm (by decide)) hm1 hfr1 (by decide) hex1 (o := o + (h + p))
      (r := r - (h + p)) (by omega) (by omega) rfl rfl ?_ ?_ rfl rfl w21 w22 wacc hw'
      (by dsimp only; omega)
    · show (Sym.var 19).eval _ + (Sym.var 10).eval _ = _
      rw [w19, w10, ofNat_add_ofNat]
    · show (Sym.var 18).eval _ - (Sym.var 10).eval _ = _
      rw [w18, w10, adv_len' hr64 (by omega)]
  · -- nothing left: success
    conds
    obtain ⟨-, h1⟩ := hcs
    rw [w18, w10] at h1
    have hrc := cond_len hr64 h1
    rw [Nat.mod_eq_of_lt (by omega)] at hrc
    rw [show r - (h + p) = 0 by omega, (sl_nil (by omega)).mpr rfl] at hw'
    simp only [schedule, List.drop, fw_nil, Kind.required, Bool.false_eq_true, if_false,
      List.cons_append, List.nil_append] at hw'
    refine ⟨by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hob, retT_aligned e mh _⟩, by dsimp only; omega, fun m' hm' hex hfr => ?_⟩
    exact ret_goal (succ_exit' n (hI.frm (by decide)) hm' hfr hex (by decide) hw' w21 w22
      wacc (opt_none rfl) (opt_none rfl) (opt_none rfl))

theorem leaves10 : ∀ l ∈ run10_leaves, LeafGoal (F6.plan img) c10 l := by
  intro l hl
  refine lg rfl fun g mh hA hcs => ?_
  obtain ⟨m, _, _, _, _⟩ := g
  dsimp only [c10, cutR] at hA
  obtain ⟨e, hpc, o, r, v0, hs, r18, r20, r21, hw⟩ := hA
  have n := e.nums
  dsimp only [c10, cutR] at hcs ⊢
  have hr64 := hs.r64 n
  have hfit := hs.fit
  have hlen := n.inHi; unfold Layout.inputHi at hlen
  have v18 : (Sym.var 18).eval (envC m mh c0) = m.reg 11 + BitVec.ofNat 64 o :=
    (var_eval 18).trans r18
  have v20 : (Sym.var 20).eval (envC m mh c0) = BitVec.ofNat 64 r := (var_eval 20).trans r20
  have v21 : (Sym.var 21).eval (envC m mh c0) = BitVec.ofNat 64 v0 := (var_eval 21).trans r21
  simp only [run10_leaves, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases int_step hs hw with ⟨hwn, hst⟩ | ⟨b, h, p, hst, hfl, hpl, hcw, hp64, hbad, hok⟩
  · rcases hl with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simpa using retT_aligned e mh c0, by decide, fun m' hm' hex hfr =>
        ret_goal (err_exit (v := .lit 3) n hs.fr hm' hfr hex (by decide) (by decide)
          (by decide) rfl hwn)⟩
    all_goals leaf_infeasible
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · leaf_infeasible
  · -- a list
    iconds
    have hb : b = true := by cases b <;> simp_all
    exact ⟨by simpa using retT_aligned e mh c0, by decide, fun m' hm' hex hfr =>
      ret_goal (err_exit (v := .lit 3) n hs.fr hm' hfr hex (by decide) (by decide) (by decide)
        rfl (hbad (.inl hb)))⟩
  · -- more than 8 payload bytes
    iconds
    exact ⟨by simpa using retT_aligned e mh c0, by decide, fun m' hm' hex hfr =>
      ret_goal (err_exit (v := .lit 3) n hs.fr hm' hfr hex (by decide) (by decide) (by decide)
        rfl (hbad (.inr hcs.2.2)))⟩
  · -- empty payload: decodeItem for field 11
    iconds
    obtain ⟨-, hb', -, hp0⟩ := hcs
    subst hp0
    obtain ⟨hhp, -, hw'⟩ := hok hb' (by omega)
    rw [bigEndian_sl0] at hw'
    refine ⟨by simp, by decide, fun m1 hm1 hex hfr => ?_⟩
    refine to11 n e hs.fr hm1 hfr (by decide) hex (o := o + (h + 0)) (r := r - (h + 0))
      (by omega) rfl rfl ?_ ?_ rfl rfl v21 rfl hw' (by decide)
    · show (Sym.var 18).eval _ + (Sym.init 0 304 8).eval _ = _
      rw [v18, hcw, ofNat_add_ofNat]
    · show (Sym.var 20).eval _ - (Sym.init 0 304 8).eval _ = _
      rw [v20, hcw, adv_len' hr64 (by omega)]
  · -- the byte loop
    iconds
    obtain ⟨-, hb', hp8, hp0⟩ := hcs
    have hp0' : p ≠ 0 := fun h0 => by subst h0; simp at hp0
    have hp8' : p ≤ 8 := by omega
    obtain ⟨hhp, hptr, hw'⟩ := hok hb' hp8'
    refine ⟨by simp, by decide, fun m' hm' hex hfr => ?_⟩
    obtain ⟨hc', -, -⟩ := Fr.of_leaf n e hs.fr hm' hfr (by decide)
    have g := reg_eval hm'
    have hI : LInv m m' m' 22 loop10 o h p 0 := by
      refine ⟨hex, fun _ _ _ _ => rfl, rfl, hc', by omega, hp8', by omega, ?_, ?_, ?_⟩
      · rw [g 22]; show (Sym.lit 0).eval _ = _; rw [bigEndian_sl0]; rfl
      · rw [g 11]; show (Sym.init 0 280 8).eval _ = _; rw [hptr (by omega)]; rfl
      · rw [g 12]; show (Sym.init 0 280 8).eval _ + (Sym.init 0 288 8).eval _ = _
        rw [hptr (by omega), hpl, ofNat_add_ofNat]
    refine at_goal rfl (c' := cL10) (mem_cut (by simp [vcPlan])) hex
      ⟨e, m', o, r, h, p, 0, v0, hI, hfit, hhp, (g 18).trans v18, (g 20).trans v20,
        (g 10).trans hcw, (g 21).trans v21, hw'⟩ ?_
    show budL 1043 m' ≤ 1091 - 13
    rw [budL, hI.diff n]; omega

theorem leavesL10 : ∀ l ∈ runL10_leaves, LeafGoal (F6.plan img) cL10 l := by
  intro l hl
  refine lg rfl fun g mh hA hcs => ?_
  obtain ⟨m, _, _, _, _⟩ := g
  dsimp only [cL10, cutL] at hA
  obtain ⟨e, mh0, o, r, h, p, j, v0, hI, hfit, hhp, m18, m20, m10, m21, hw'⟩ := hA
  have n := e.nums
  dsimp only [cL10, cutL] at hcs ⊢
  have hbud : budL 1043 mh = (p - j - 1) * 5 + 1043 := by rw [budL, hI.diff n]
  rw [hbud]
  rw [hI.c] at hcs ⊢
  have hls : ∀ l ∈ runL10_leaves, BackOK 22 loop10 l ∨
      (l.exit ≠ .at loop10 ∧ l.conds.head? = some (.eq curL (.var 12))) := by decide
  rcases hls l hl with hB | ⟨hne, hhd⟩
  · obtain ⟨hj1, hob, hst, hK⟩ := back_step n e (by decide) hI hB hcs
    refine ⟨hob, by omega, fun m' hm' hex hfr => ?_⟩
    obtain ⟨hpc', hI'⟩ := hK m' hm' hex hfr
    rw [hB.1]
    refine at_goal rfl (c' := cL10) (mem_cut (by simp [vcPlan])) hpc'
      ⟨e, mh0, o, r, h, p, j + 1, v0, hI', hfit, hhp, m18, m20, m10, m21, hw'⟩ ?_
    show budL 1043 m' ≤ _
    rw [budL, hI'.diff n, hst]; omega
  have hj := exit_last hI n hhd hcs
  have hr64 : r < 2 ^ 64 := by have := n.inHi; unfold Layout.inputHi at this; omega
  have hjp := hI.jp
  have w : ∀ i : Fin 32, i.val ≠ 11 → i.val ≠ 13 → i ≠ 22 →
      (Sym.var i.val).eval (envC m mh (BitVec.ofNat 64 (o + h + j))) = mh0.reg i :=
    fun i h1 h2 h3 => (var_eval i).trans (hI.regs i h1 h2 h3)
  have w18 : (Sym.var 18).eval (envC m mh (BitVec.ofNat 64 (o + h + j))) =
      m.reg 11 + BitVec.ofNat 64 o := (w 18 (by decide) (by decide) (by decide)).trans m18
  have w20 : (Sym.var 20).eval (envC m mh (BitVec.ofNat 64 (o + h + j))) = BitVec.ofNat 64 r :=
    (w 20 (by decide) (by decide) (by decide)).trans m20
  have w10 : (Sym.var 10).eval (envC m mh (BitVec.ofNat 64 (o + h + j))) =
      BitVec.ofNat 64 (h + p) := (w 10 (by decide) (by decide) (by decide)).trans m10
  have w21 : (Sym.var 21).eval (envC m mh (BitVec.ofNat 64 (o + h + j))) = BitVec.ofNat 64 v0 :=
    (w 21 (by decide) (by decide) (by decide)).trans m21
  have wacc := hI.acc_eval n
  rw [show j + 1 = p from hj] at wacc
  have hob : Oblig.holds (envC m mh (BitVec.ofNat 64 (o + h + j))) (.inBounds 2 0 (.var 32) 1 1) := by
    have hfit' := hI.fit; have hlen := n.inHi; unfold Layout.inputHi at hlen
    simp only [Oblig.holds, Sym.eval, (envC_facts m mh _).v32, (envC_facts m mh _).s2]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [runL10_leaves, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact absurd rfl hne
  · refine ⟨by simpa using hob, by dsimp only; omega, fun m1 hm1 hex1 hfr1 => ?_⟩
    refine to11 n e (hI.frm (by decide)) hm1 hfr1 (by decide) hex1 (o := o + (h + p))
      (r := r - (h + p)) (by omega) rfl rfl ?_ ?_ rfl rfl w21 wacc hw' (by dsimp only; omega)
    · show (Sym.var 18).eval _ + (Sym.var 10).eval _ = _
      rw [w18, w10, ofNat_add_ofNat]
    · show (Sym.var 20).eval _ - (Sym.var 10).eval _ = _
      rw [w20, w10, adv_len' hr64 (by omega)]

theorem leaves9 : ∀ l ∈ run9_leaves, LeafGoal (F6.plan img) c9 l := by
  intro l hl
  refine lg rfl fun g mh hA hcs => ?_
  obtain ⟨m, _, _, _, _⟩ := g
  dsimp only [c9, cutR] at hA
  obtain ⟨e, hpc, o, r, hs, r18, r19, hw⟩ := hA
  have n := e.nums
  dsimp only [c9, cutR] at hcs ⊢
  have hr64 := hs.r64 n
  have hfit := hs.fit
  have hlen := n.inHi; unfold Layout.inputHi at hlen
  have v18 : (Sym.var 18).eval (envC m mh c0) = m.reg 11 + BitVec.ofNat 64 o :=
    (var_eval 18).trans r18
  have v19 : (Sym.var 19).eval (envC m mh c0) = BitVec.ofNat 64 r := (var_eval 19).trans r19
  simp only [run9_leaves, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases int_step hs hw with ⟨hwn, hst⟩ | ⟨b, h, p, hst, hfl, hpl, hcw, hp64, hbad, hok⟩
  · rcases hl with rfl | rfl | rfl | rfl | rfl
    all_goals try (leaf_infeasible; done)
    exact ⟨by simpa using retT_aligned e mh c0, by decide, fun m' hm' hex hfr =>
      ret_goal (err_exit (v := .lit 3) n hs.fr hm' hfr hex (by decide) (by decide)
        (by decide) rfl hwn)⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · -- a list
    iconds
    have hb : b = true := by cases b <;> simp_all
    exact ⟨by simpa using retT_aligned e mh c0, by decide, fun m' hm' hex hfr =>
      ret_goal (err_exit (v := .lit 3) n hs.fr hm' hfr hex (by decide) (by decide) (by decide)
        rfl (hbad (.inl hb)))⟩
  · -- more than 8 payload bytes
    iconds
    exact ⟨by simpa using retT_aligned e mh c0, by decide, fun m' hm' hex hfr =>
      ret_goal (err_exit (v := .lit 3) n hs.fr hm' hfr hex (by decide) (by decide) (by decide)
        rfl (hbad (.inr hcs.2.2)))⟩
  · -- empty payload: decodeItem for field 10
    iconds
    obtain ⟨-, hb', -, hp0⟩ := hcs
    subst hp0
    obtain ⟨hhp, -, hw'⟩ := hok hb' (by omega)
    rw [bigEndian_sl0] at hw'
    refine ⟨by simp, by decide, fun m1 hm1 hex hfr => ?_⟩
    refine to10 n e hs.fr hm1 hfr (by decide) hex (o := o + (h + 0)) (r := r - (h + 0))
      (by omega) rfl rfl ?_ ?_ rfl rfl rfl hw' (by decide)
    · show (Sym.var 18).eval _ + (Sym.init 0 304 8).eval _ = _
      rw [v18, hcw, ofNat_add_ofNat]
    · show (Sym.var 19).eval _ - (Sym.init 0 304 8).eval _ = _
      rw [v19, hcw, adv_len' hr64 (by omega)]
  · -- the byte loop
    iconds
    obtain ⟨-, hb', hp8, hp0⟩ := hcs
    have hp0' : p ≠ 0 := fun h0 => by subst h0; simp at hp0
    have hp8' : p ≤ 8 := by omega
    obtain ⟨hhp, hptr, hw'⟩ := hok hb' hp8'
    refine ⟨by simp, by decide, fun m' hm' hex hfr => ?_⟩
    obtain ⟨hc', -, -⟩ := Fr.of_leaf n e hs.fr hm' hfr (by decide)
    have g := reg_eval hm'
    have hI : LInv m m' m' 21 loop9 o h p 0 := by
      refine ⟨hex, fun _ _ _ _ => rfl, rfl, hc', by omega, hp8', by omega, ?_, ?_, ?_⟩
      · rw [g 21]; show (Sym.lit 0).eval _ = _; rw [bigEndian_sl0]; rfl
      · rw [g 11]; show (Sym.init 0 280 8).eval _ = _; rw [hptr (by omega)]; rfl
      · rw [g 12]; show (Sym.init 0 280 8).eval _ + (Sym.init 0 288 8).eval _ = _
        rw [hptr (by omega), hpl, ofNat_add_ofNat]
    refine at_goal rfl (c' := cL9) (mem_cut (by simp [vcPlan])) hex
      ⟨e, m', o, r, h, p, 0, hI, hfit, hhp, (g 18).trans v18, (g 19).trans v19,
        (g 10).trans hcw, hw'⟩ ?_
    show budL 1178 m' ≤ 1226 - 13
    rw [budL, hI.diff n]; omega
  · leaf_infeasible

theorem leavesL9 : ∀ l ∈ runL9_leaves, LeafGoal (F6.plan img) cL9 l := by
  intro l hl
  refine lg rfl fun g mh hA hcs => ?_
  obtain ⟨m, _, _, _, _⟩ := g
  dsimp only [cL9, cutL] at hA
  obtain ⟨e, mh0, o, r, h, p, j, hI, hfit, hhp, m18, m19, m10, hw'⟩ := hA
  have n := e.nums
  dsimp only [cL9, cutL] at hcs ⊢
  have hbud : budL 1178 mh = (p - j - 1) * 5 + 1178 := by rw [budL, hI.diff n]
  rw [hbud]
  rw [hI.c] at hcs ⊢
  have hls : ∀ l ∈ runL9_leaves, BackOK 21 loop9 l ∨
      (l.exit ≠ .at loop9 ∧ l.conds.head? = some (.eq curL (.var 12))) := by decide
  rcases hls l hl with hB | ⟨hne, hhd⟩
  · obtain ⟨hj1, hob, hst, hK⟩ := back_step n e (by decide) hI hB hcs
    refine ⟨hob, by omega, fun m' hm' hex hfr => ?_⟩
    obtain ⟨hpc', hI'⟩ := hK m' hm' hex hfr
    rw [hB.1]
    refine at_goal rfl (c' := cL9) (mem_cut (by simp [vcPlan])) hpc'
      ⟨e, mh0, o, r, h, p, j + 1, hI', hfit, hhp, m18, m19, m10, hw'⟩ ?_
    show budL 1178 m' ≤ _
    rw [budL, hI'.diff n, hst]; omega
  have hj := exit_last hI n hhd hcs
  have hr64 : r < 2 ^ 64 := by have := n.inHi; unfold Layout.inputHi at this; omega
  have hjp := hI.jp
  have w : ∀ i : Fin 32, i.val ≠ 11 → i.val ≠ 13 → i ≠ 21 →
      (Sym.var i.val).eval (envC m mh (BitVec.ofNat 64 (o + h + j))) = mh0.reg i :=
    fun i h1 h2 h3 => (var_eval i).trans (hI.regs i h1 h2 h3)
  have w18 : (Sym.var 18).eval (envC m mh (BitVec.ofNat 64 (o + h + j))) =
      m.reg 11 + BitVec.ofNat 64 o := (w 18 (by decide) (by decide) (by decide)).trans m18
  have w19 : (Sym.var 19).eval (envC m mh (BitVec.ofNat 64 (o + h + j))) = BitVec.ofNat 64 r :=
    (w 19 (by decide) (by decide) (by decide)).trans m19
  have w10 : (Sym.var 10).eval (envC m mh (BitVec.ofNat 64 (o + h + j))) =
      BitVec.ofNat 64 (h + p) := (w 10 (by decide) (by decide) (by decide)).trans m10
  have wacc := hI.acc_eval n
  rw [show j + 1 = p from hj] at wacc
  have hob : Oblig.holds (envC m mh (BitVec.ofNat 64 (o + h + j))) (.inBounds 2 0 (.var 32) 1 1) := by
    have hfit' := hI.fit; have hlen := n.inHi; unfold Layout.inputHi at hlen
    simp only [Oblig.holds, Sym.eval, (envC_facts m mh _).v32, (envC_facts m mh _).s2]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [runL9_leaves, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact absurd rfl hne
  · refine ⟨by simpa using hob, by dsimp only; omega, fun m1 hm1 hex1 hfr1 => ?_⟩
    refine to10 n e (hI.frm (by decide)) hm1 hfr1 (by decide) hex1 (o := o + (h + p))
      (r := r - (h + p)) (by omega) rfl rfl ?_ ?_ rfl rfl wacc hw' (by dsimp only; omega)
    · show (Sym.var 18).eval _ + (Sym.var 10).eval _ = _
      rw [w18, w10, ofNat_add_ofNat]
    · show (Sym.var 19).eval _ - (Sym.var 10).eval _ = _
      rw [w19, w10, adv_len' hr64 (by omega)]

/-! ## Leaf items of fields 9..11 -/

theorem F6.leaf_264_0 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[11]!
    (((F6.plan img).leaves addr% F6 + 0x264)[0]!) := fun _ => leaves9 _ (getElem!_mem _ 0 (by decide))
theorem F6.leaf_264_1 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[11]!
    (((F6.plan img).leaves addr% F6 + 0x264)[1]!) := fun _ => leaves9 _ (getElem!_mem _ 1 (by decide))
theorem F6.leaf_264_2 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[11]!
    (((F6.plan img).leaves addr% F6 + 0x264)[2]!) := fun _ => leaves9 _ (getElem!_mem _ 2 (by decide))
theorem F6.leaf_264_3 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[11]!
    (((F6.plan img).leaves addr% F6 + 0x264)[3]!) := fun _ => leaves9 _ (getElem!_mem _ 3 (by decide))
theorem F6.leaf_264_4 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[11]!
    (((F6.plan img).leaves addr% F6 + 0x264)[4]!) := fun _ => leaves9 _ (getElem!_mem _ 4 (by decide))
theorem F6.leaf_300_0 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[12]!
    (((F6.plan img).leaves addr% F6 + 0x300)[0]!) := fun _ => leaves10 _ (getElem!_mem _ 0 (by decide))
theorem F6.leaf_300_1 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[12]!
    (((F6.plan img).leaves addr% F6 + 0x300)[1]!) := fun _ => leaves10 _ (getElem!_mem _ 1 (by decide))
theorem F6.leaf_300_2 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[12]!
    (((F6.plan img).leaves addr% F6 + 0x300)[2]!) := fun _ => leaves10 _ (getElem!_mem _ 2 (by decide))
theorem F6.leaf_300_3 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[12]!
    (((F6.plan img).leaves addr% F6 + 0x300)[3]!) := fun _ => leaves10 _ (getElem!_mem _ 3 (by decide))
theorem F6.leaf_300_4 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[12]!
    (((F6.plan img).leaves addr% F6 + 0x300)[4]!) := fun _ => leaves10 _ (getElem!_mem _ 4 (by decide))
theorem F6.leaf_368_0 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[13]!
    (((F6.plan img).leaves addr% F6 + 0x368)[0]!) := fun _ => leaves11 _ (getElem!_mem _ 0 (by decide))
theorem F6.leaf_368_1 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[13]!
    (((F6.plan img).leaves addr% F6 + 0x368)[1]!) := fun _ => leaves11 _ (getElem!_mem _ 1 (by decide))
theorem F6.leaf_368_2 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[13]!
    (((F6.plan img).leaves addr% F6 + 0x368)[2]!) := fun _ => leaves11 _ (getElem!_mem _ 2 (by decide))
theorem F6.leaf_368_3 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[13]!
    (((F6.plan img).leaves addr% F6 + 0x368)[3]!) := fun _ => leaves11 _ (getElem!_mem _ 3 (by decide))
theorem F6.leaf_368_4 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[13]!
    (((F6.plan img).leaves addr% F6 + 0x368)[4]!) := fun _ => leaves11 _ (getElem!_mem _ 4 (by decide))
theorem F6.leaf_368_5 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[13]!
    (((F6.plan img).leaves addr% F6 + 0x368)[5]!) := fun _ => leaves11 _ (getElem!_mem _ 5 (by decide))
theorem F6.leaf_2d0_0 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[21]!
    (((F6.plan img).leaves addr% F6 + 0x2d0)[0]!) := fun _ => leavesL9 _ (getElem!_mem _ 0 (by decide))
theorem F6.leaf_2d0_1 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[21]!
    (((F6.plan img).leaves addr% F6 + 0x2d0)[1]!) := fun _ => leavesL9 _ (getElem!_mem _ 1 (by decide))
theorem F6.leaf_334_0 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[22]!
    (((F6.plan img).leaves addr% F6 + 0x334)[0]!) := fun _ => leavesL10 _ (getElem!_mem _ 0 (by decide))
theorem F6.leaf_334_1 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[22]!
    (((F6.plan img).leaves addr% F6 + 0x334)[1]!) := fun _ => leavesL10 _ (getElem!_mem _ 1 (by decide))
theorem F6.leaf_39c_0 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[23]!
    (((F6.plan img).leaves addr% F6 + 0x39c)[0]!) := fun _ => leavesL11 _ (getElem!_mem _ 0 (by decide))
theorem F6.leaf_39c_1 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[23]!
    (((F6.plan img).leaves addr% F6 + 0x39c)[1]!) := fun _ => leavesL11 _ (getElem!_mem _ 1 (by decide))
theorem F6.leaf_39c_2 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[23]!
    (((F6.plan img).leaves addr% F6 + 0x39c)[2]!) := fun _ => leavesL11 _ (getElem!_mem _ 2 (by decide))

end ZesuExec.Fn.F6
