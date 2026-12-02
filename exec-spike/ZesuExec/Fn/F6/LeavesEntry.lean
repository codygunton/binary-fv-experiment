import ZesuExec.Fn.F6.Vc

/-! # F6 leaves of the entry and the outer list (`F6+0x40`) and their items -/

namespace ZesuExec.Fn.F6
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

set_option linter.unusedSimpArgs false

variable {img : Image}

/-! ## The outer list (`F6+0x40`) and the entry -/

theorem leaves0 : ∀ l ∈ run0_leaves, LeafGoal (F6.plan img) cR0 l := by
  intro l hl
  refine lg rfl fun g mh hA hcs => ?_
  obtain ⟨m, _, _, _, _⟩ := g
  dsimp only [cR0, cutR] at hA
  obtain ⟨e, hpc, hs⟩ := hA
  have n := e.nums
  dsimp only [cR0, cutR] at hcs ⊢
  have ef := envC_facts m mh c0
  have hO : Out (envC m mh c0) 8 (m.reg 11 + BitVec.ofNat 64 0) (sl m 0 (m.reg 12).toNat) :=
    out_of hs.out
  rw [sl_all] at hO
  have hfits := e.fits (inputOf m) (F3.bytesAt_bytesOf e.inP) (inputOf_length m)
  simp only [run0_leaves, List.mem_cons, List.not_mem_nil, or_false] at hl
  cases hd : F2.decode (inputOf m) with
  | error =>
    have hst := out_err hO hd
    have hw := walk_outer_err (.inl hd)
    rcases hl with rfl | rfl | rfl | rfl
    all_goals try (conds; exfalso; simp [hst, Sym.eval_lit] at hcs; done)
    exact ⟨by simp, by decide, fun m' hm' hex hfr =>
      mc_goal (memcpy_exit n e hs.fr hm' hfr (by decide) hw) hex (by decide)⟩
  | success b h p =>
    obtain ⟨hst, hfl, hpl, -, hptr⟩ := out_ok hO hd
    have hfl' : (Sym.bin .and (.init 0 24 1) (.lit 1)).eval (envC m mh c0) =
        BitVec.ofNat 64 (if b then 1 else 0) := hfl
    have hpl' : (Sym.init 0 16 8).eval (envC m mh c0) = BitVec.ofNat 64 p := hpl
    obtain ⟨hh9, -, h128, hp64⟩ := F3.decode_success hd
    have hfit := decode_fits hfits hd
    rw [inputOf_length] at hfit
    rcases hl with rfl | rfl | rfl | rfl
    · -- not a list
      conds
      obtain ⟨-, h2⟩ := hcs
      rw [hfl', Sym.eval_lit, flag0] at h2
      have hb : b = false := by simpa using h2
      subst hb
      exact ⟨by simp, by decide, fun m' hm' hex hfr =>
        mc_goal (memcpy_exit n e hs.fr hm' hfr (by decide)
          (walk_outer_err (.inr (.inl ⟨h, p, hd⟩)))) hex (by decide)⟩
    · -- an empty list
      conds
      obtain ⟨-, h2, h3⟩ := hcs
      rw [hfl', Sym.eval_lit] at h2
      rw [hpl', Sym.eval_lit, beq0 hp64] at h3
      have hb' : b = true := by cases b <;> simp_all
      have hp0 : p = 0 := by simpa using h3
      subst hb' hp0
      exact ⟨by simp, by decide, fun m' hm' hex hfr =>
        mc_goal (memcpy_exit n e hs.fr hm' hfr (by decide)
          (walk_outer_err (.inr (.inr ⟨h, hd⟩)))) hex (by decide)⟩
    · -- field 0
      conds
      obtain ⟨-, h2, h3⟩ := hcs
      rw [hfl', Sym.eval_lit] at h2
      rw [hpl', Sym.eval_lit] at h3
      have hb' : b = true := by cases b <;> simp_all
      have hp0' : p ≠ 0 := fun h0 => by subst h0; simp at h3
      subst hb'
      have hw := walk_outer hd (by omega) (by rw [inputOf_length]; exact hfit)
      have e11 : (Sym.init 0 8 8).eval (envC m mh c0) = m.reg 11 + BitVec.ofNat 64 h := by
        rw [hptr, if_neg (fun h' => hp0' (h128 h')), ofNat_add_ofNat, Nat.zero_add]
      refine ⟨by simp, by decide, fun m1 hm1 hex hfr => ?_⟩
      refine call_goal (k := kD) (x := ()) (c' := cS0) rfl hex (mem_cut (by simp [vcPlan])) rfl
        (fun _ => by simp only [kD, cS0, cutR, F2.bound]; omega)
        (call_d n e hs.fr hm1 hfr (by decide) (off := 64) (o := h) (r := p)
          (ret := addr% F6 + 0x80) (by decide) (by decide) hfit rfl (by decide) (by decide)
          (by show (Sym.ptr 0 64).eval _ = _; simp [Sym.eval, ef.b0]) e11 hpl
          fun m2 hs2 hpc2 hregs _ => ⟨hpc2, e, hpc2, _, _, ⟨hs2, ?_, ?_, by omega, hw⟩⟩)
      · rw [hregs 19 (by decide)]; exact e11
      · rw [hregs 18 (by decide)]; exact hpl
    · conds; exfalso; simp [hst, Sym.eval_lit] at hcs

theorem leavesE : ∀ l ∈ runE_leaves, LeafGoal (F6.plan img) cE l := by
  intro l hl
  refine lg rfl fun g m hA hcs => ?_
  obtain ⟨m0, _, _, rr, sub⟩ := g
  dsimp only [cE] at hA
  obtain ⟨h, hpc, hpre⟩ := hA
  subst h
  have e := Entry.of_pre rr sub hpre
  have n := e.nums
  have ef := envC_facts m m c0
  dsimp only [cE] at hcs ⊢
  simp only [runE_leaves, List.mem_singleton] at hl
  subst hl
  refine ⟨by simp, by decide, fun m1 hm1 hex hfr => ?_⟩
  have hc1 := entry_fr n e hm1 hfr (by decide) (by decide)
  have g := reg_eval hm1
  have hlen := n.inHi; unfold Layout.inputHi at hlen
  obtain ⟨hpre1, hpost⟩ := dcall n e hc1 (off := 8) (o := 0) (r := (m.reg 12).toNat) (by decide)
    (by decide) (by omega)
    (by rw [g 10]; show (Sym.ptr 0 8).eval _ = _; simp [Sym.eval, ef.b0])
    (by rw [g 11]; show (Sym.ptr 2 0).eval _ = _; simp [Sym.eval, ef.b2])
    (by rw [g 12]; show (Sym.var 12).eval _ = _; exact (var_eval 12).trans (by simp))
    (by unfold RetAligned; rw [g 1]
        show (BitVec.ofNat 64 ret0 &&& ~~~(1 : Word)).toNat % 4 = 0; decide)
  refine call_goal (k := kD) (x := ()) (c' := cR0) rfl hex (mem_cut (by simp [vcPlan])) rfl
    (fun _ => by simp only [kD, cR0, cutR, F2.bound]; omega) ⟨hpre1, fun m2 ⟨hp, hpr⟩ => ?_⟩
  obtain ⟨hfr2, hpc2, -, hout, -⟩ := hpost m2 hp hpr
  have hpc2' : m2.pc.toNat = ret0 := by
    rw [hpc2, g 1]; show (BitVec.ofNat 64 ret0 &&& ~~~(1 : Word)).toNat = ret0; decide
  exact ⟨hpc2', e, hpc2', ⟨hfr2, by simp, hout⟩⟩

/-! ## Leaf items of the entry and the outer list -/

theorem F6.leaf_0_0 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[0]!
    (((F6.plan img).leaves addr% F6)[0]!) := fun _ => leavesE _ (getElem!_mem _ 0 (by decide))
theorem F6.leaf_40_0 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[1]!
    (((F6.plan img).leaves addr% F6 + 0x40)[0]!) := fun _ => leaves0 _ (getElem!_mem _ 0 (by decide))
theorem F6.leaf_40_1 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[1]!
    (((F6.plan img).leaves addr% F6 + 0x40)[1]!) := fun _ => leaves0 _ (getElem!_mem _ 1 (by decide))
theorem F6.leaf_40_2 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[1]!
    (((F6.plan img).leaves addr% F6 + 0x40)[2]!) := fun _ => leaves0 _ (getElem!_mem _ 2 (by decide))
theorem F6.leaf_40_3 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[1]!
    (((F6.plan img).leaves addr% F6 + 0x40)[3]!) := fun _ => leaves0 _ (getElem!_mem _ 3 (by decide))

end ZesuExec.Fn.F6
