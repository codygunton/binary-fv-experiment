import ZesuExec.Fn.F6.Vc

/-! # F6 leaves of fields 0..8 (the required skips) and their items -/

namespace ZesuExec.Fn.F6
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

set_option linter.unusedSimpArgs false

variable {img : Image}

/-! ## The required skips (fields 0..8) -/

/-- Fields 0..7: the error tail, the missing-field tail, or the next decodeItem. -/
theorem skip_leaves {k pc ret B' : Nat} {rR' : Fin 32} {ls : List Leaf}
    (hk : schedule[k]? = some .reqSkip)
    (hk1 : (schedule.drop (k + 1)).head?.map Kind.required = some true) (hR : rR' ∈ calleeSaved)
    (hls : ∀ l ∈ ls,
      (l.exit = .at Layout.memcpyEntry ∧ l.conds = [.ne (.init 0 96 2) (.lit 0)] ∧
        memcpyOK l.S = true ∧ l.S.steps = 20 ∧ l.obligs = []) ∨
      (l.exit = .at Layout.memcpyEntry ∧
        l.conds = [.eq (.init 0 96 2) (.lit 0), .eq (.var 18) (.init 0 88 8)] ∧
        memcpyOK l.S = true ∧ l.S.steps = 21 ∧ l.obligs = []) ∨
      (l.exit = .call F2.entry ret ∧
        l.conds = [.eq (.init 0 96 2) (.lit 0), .ne (.var 18) (.init 0 88 8)] ∧
        keepOK l.S = true ∧ l.S.steps = 11 ∧ l.obligs = [] ∧ l.S.reg 1 = .lit ret ∧
        l.S.reg 10 = .ptr 0 64 ∧ l.S.reg 11 = .bin .add (.var 19) (.init 0 88 8) ∧
        l.S.reg 12 = .bin .sub (.var 18) (.init 0 88 8) ∧ l.S.reg 19 = l.S.reg 11 ∧
        l.S.reg rR'.val = l.S.reg 12))
    (hra : (BitVec.ofNat 64 ret &&& ~~~(1 : Word)).toNat % 4 = 0)
    (hrp : (BitVec.ofNat 64 ret &&& ~~~(1 : Word)).toNat = ret)
    (hc' : cutR ret xN (AS img (k + 1) rR' ret) B' ∈ (F6.plan img).cuts)
    (hret : (F6.plan img).callee ret = some kD) :
    ∀ l ∈ ls, LeafGoal (F6.plan img) (cutR pc xN (AS img k 18 pc) (11 + 75 + B')) l := by
  intro l hl
  refine lg rfl fun g mh hA hcs => ?_
  obtain ⟨m, _, _, _, _⟩ := g
  dsimp only [cutR] at hA
  obtain ⟨e, hpc, o, r, hs⟩ := hA
  have n := e.nums
  dsimp only [cutR] at hcs ⊢
  have hr64 := hs.d.r64 n
  have v18 : (Sym.var 18).eval (envC m mh c0) = BitVec.ofNat 64 r := (var_eval 18).trans hs.rr
  have v19 : (Sym.var 19).eval (envC m mh c0) = m.reg 11 + BitVec.ofNat 64 o :=
    (var_eval 19).trans hs.r19
  rcases hls l hl with ⟨hex0, hc0, hk0, hst0, hob0⟩ | ⟨hex0, hc0, hk0, hst0, hob0⟩ |
    ⟨hex0, hc0, hk0, hst0, hob0, g1, g10, g11, g12, g19, gR⟩ <;> rw [hc0] at hcs
  · conds
    rcases hs.step hk with ⟨hw, hst⟩ | ⟨h, p, hst, -⟩
    · refine ⟨by simp [hob0], by omega, fun m' hm' hex hfr => ?_⟩
      rw [hex0] at hex ⊢
      exact mc_goal (memcpy_exit n e hs.d.fr hm' hfr hk0 hw) hex (by omega)
    · exfalso; simp [hst, Sym.eval_lit] at hcs
  · conds
    rcases hs.step hk with ⟨hd, hst⟩ | ⟨h, p, hst, hcw, hc, hw⟩
    · exfalso; simp [hst, Sym.eval_lit] at hcs
    obtain ⟨-, h1⟩ := hcs
    rw [v18, hcw] at h1
    have hrc := cond_len hr64 h1
    rw [show r - (h + p) % 2 ^ 64 = 0 by omega, (sl_nil (by have := hs.d.fit; omega)).mpr rfl] at hw
    have hw' : walk (inputOf m) = none := by
      rw [hw]
      cases hd' : schedule.drop (k + 1) with
      | nil => rw [hd'] at hk1; simp at hk1
      | cons k' later =>
        rw [hd'] at hk1
        simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hk1
        simp [fw_nil, hk1]
    refine ⟨by simp [hob0], by omega, fun m' hm' hex hfr => ?_⟩
    rw [hex0] at hex ⊢
    exact mc_goal (memcpy_exit n e hs.d.fr hm' hfr hk0 hw') hex (by omega)
  · conds
    rcases hs.step hk with ⟨hd, hst⟩ | ⟨h, p, hst, hcw, hc, hw⟩
    · exfalso; simp [hst, Sym.eval_lit] at hcs
    obtain ⟨-, h1⟩ := hcs
    rw [v18, hcw] at h1
    have hrc := cond_len' hr64 h1
    have e11 : (l.S.reg 11).eval (envC m mh c0) =
        m.reg 11 + BitVec.ofNat 64 (o + (h + p) % 2 ^ 64) := by
      rw [g11]; show (Sym.var 19).eval _ + (Sym.init 0 88 8).eval _ = _; rw [v19, hcw, adv_ptr]
    have e12 : (l.S.reg 12).eval (envC m mh c0) = BitVec.ofNat 64 (r - (h + p) % 2 ^ 64) := by
      rw [g12]; show (Sym.var 18).eval _ - (Sym.init 0 88 8).eval _ = _
      rw [v18, hcw, adv_len hr64 hc]
    refine ⟨by simp [hob0], by omega, fun m1 hm1 hex hfr => ?_⟩
    rw [hex0] at hex ⊢
    refine call_goal (k := kD) (x := ()) hret hex hc' rfl (fun _ => by simp only [kD, cutR, F2.bound]; omega)
      (call_d n e hs.d.fr hm1 hfr hk0 (off := 64) (by decide) (by decide)
        (by have := hs.d.fit; omega) g1 hra hrp
        (by rw [g10]; simp [Sym.eval, (envC_facts m mh c0).b0]) e11 e12
        fun m2 hs2 hpc2 hregs _ => ⟨hpc2, e, hpc2, _, _, ⟨hs2, ?_, ?_, by omega, hw⟩⟩)
    · rw [hregs 19 (by decide)]; show (l.S.reg 19).eval _ = _; rw [g19]; exact e11
    · rw [hregs rR' hR, gR]; exact e12

theorem leavesS0 : ∀ l ∈ runS0_leaves,
    LeafGoal (F6.plan img) (cutR addr% F6 + 0x80 xN (AS img 0 18 addr% F6 + 0x80) (11 + 75 + 1913)) l :=
  skip_leaves (k := 0) (ret := addr% F6 + 0x108) (rR' := 18) rfl rfl (by decide) (by decide)
    (by decide) (by decide) (mem_cut (by simp [vcPlan, cS1])) rfl
theorem leavesS1 : ∀ l ∈ runS1_leaves,
    LeafGoal (F6.plan img) (cutR addr% F6 + 0x108 xN (AS img 1 18 addr% F6 + 0x108) (11 + 75 + 1827)) l :=
  skip_leaves (k := 1) (ret := addr% F6 + 0x134) (rR' := 18) rfl rfl (by decide) (by decide)
    (by decide) (by decide) (mem_cut (by simp [vcPlan, cS2])) rfl
theorem leavesS2 : ∀ l ∈ runS2_leaves,
    LeafGoal (F6.plan img) (cutR addr% F6 + 0x134 xN (AS img 2 18 addr% F6 + 0x134) (11 + 75 + 1741)) l :=
  skip_leaves (k := 2) (ret := addr% F6 + 0x160) (rR' := 18) rfl rfl (by decide) (by decide)
    (by decide) (by decide) (mem_cut (by simp [vcPlan, cS3])) rfl
theorem leavesS3 : ∀ l ∈ runS3_leaves,
    LeafGoal (F6.plan img) (cutR addr% F6 + 0x160 xN (AS img 3 18 addr% F6 + 0x160) (11 + 75 + 1655)) l :=
  skip_leaves (k := 3) (ret := addr% F6 + 0x18c) (rR' := 18) rfl rfl (by decide) (by decide)
    (by decide) (by decide) (mem_cut (by simp [vcPlan, cS4])) rfl
theorem leavesS4 : ∀ l ∈ runS4_leaves,
    LeafGoal (F6.plan img) (cutR addr% F6 + 0x18c xN (AS img 4 18 addr% F6 + 0x18c) (11 + 75 + 1569)) l :=
  skip_leaves (k := 4) (ret := addr% F6 + 0x1b8) (rR' := 18) rfl rfl (by decide) (by decide)
    (by decide) (by decide) (mem_cut (by simp [vcPlan, cS5])) rfl
theorem leavesS5 : ∀ l ∈ runS5_leaves,
    LeafGoal (F6.plan img) (cutR addr% F6 + 0x1b8 xN (AS img 5 18 addr% F6 + 0x1b8) (11 + 75 + 1483)) l :=
  skip_leaves (k := 5) (ret := addr% F6 + 0x1e4) (rR' := 18) rfl rfl (by decide) (by decide)
    (by decide) (by decide) (mem_cut (by simp [vcPlan, cS6])) rfl
theorem leavesS6 : ∀ l ∈ runS6_leaves,
    LeafGoal (F6.plan img) (cutR addr% F6 + 0x1e4 xN (AS img 6 18 addr% F6 + 0x1e4) (11 + 75 + 1397)) l :=
  skip_leaves (k := 6) (ret := addr% F6 + 0x210) (rR' := 18) rfl rfl (by decide) (by decide)
    (by decide) (by decide) (mem_cut (by simp [vcPlan, cS7])) rfl
theorem leavesS7 : ∀ l ∈ runS7_leaves,
    LeafGoal (F6.plan img) (cutR addr% F6 + 0x210 xN (AS img 7 18 addr% F6 + 0x210) (11 + 75 + 1311)) l :=
  skip_leaves (k := 7) (ret := addr% F6 + 0x23c) (rR' := 20) rfl rfl (by decide) (by decide)
    (by decide) (by decide) (mem_cut (by simp [vcPlan, cS8])) rfl

theorem leavesS8 : ∀ l ∈ runS8_leaves, LeafGoal (F6.plan img) cS8 l := by
  intro l hl
  refine lg rfl fun g mh hA hcs => ?_
  obtain ⟨m, _, _, _, _⟩ := g
  dsimp only [cS8, cutR] at hA
  obtain ⟨e, hpc, o, r, hs⟩ := hA
  have n := e.nums
  dsimp only [cS8, cutR] at hcs ⊢
  have ef := envC_facts m mh c0
  have hr64 := hs.d.r64 n
  have v20 : (Sym.var 20).eval (envC m mh c0) = BitVec.ofNat 64 r := (var_eval 20).trans hs.rr
  have v19 : (Sym.var 19).eval (envC m mh c0) = m.reg 11 + BitVec.ofNat 64 o :=
    (var_eval 19).trans hs.r19
  simp only [runS8_leaves, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · conds
    rcases hs.step rfl with ⟨hw, hst⟩ | ⟨h, p, hst, -⟩
    · exact ⟨by simp, by decide, fun m' hm' hex hfr =>
        mc_goal (memcpy_exit n e hs.d.fr hm' hfr (by decide) hw) hex (by decide)⟩
    · exfalso; simp [hst, Sym.eval_lit] at hcs
  · conds
    rcases hs.step rfl with ⟨hd, hst⟩ | ⟨h, p, hst, hcw, hc, hw⟩
    · exfalso; simp [hst, Sym.eval_lit] at hcs
    have e11 : (Sym.bin .add (.var 19) (.init 0 88 8)).eval (envC m mh c0) =
        m.reg 11 + BitVec.ofNat 64 (o + (h + p) % 2 ^ 64) := by
      show (Sym.var 19).eval _ + (Sym.init 0 88 8).eval _ = _; rw [v19, hcw, adv_ptr]
    have e12 : (Sym.bin .sub (.var 20) (.init 0 88 8)).eval (envC m mh c0) =
        BitVec.ofNat 64 (r - (h + p) % 2 ^ 64) := by
      show (Sym.var 20).eval _ - (Sym.init 0 88 8).eval _ = _; rw [v20, hcw, adv_len hr64 hc]
    refine ⟨by simp, by decide, fun m1 hm1 hex hfr => ?_⟩
    refine call_goal (k := kD) (x := ()) (c' := c9) rfl hex (mem_cut (by simp [vcPlan])) rfl
      (fun _ => by simp only [kD, c9, cutR, F2.bound]; omega)
      (call_d n e hs.d.fr hm1 hfr (by decide) (off := 280)
        (o := o + (h + p) % 2 ^ 64) (r := r - (h + p) % 2 ^ 64) (ret := ret9) (by decide)
        (by decide) (by have := hs.d.fit; omega) rfl (by decide) (by decide)
        (by show (Sym.ptr 0 280).eval _ = _; simp [Sym.eval, ef.b0]) e11 e12
        fun m2 hs2 hpc2 hregs _ => ⟨hpc2, e, hpc2, _, _, hs2, ?_, ?_, hw⟩)
    · rw [hregs 18 (by decide)]; exact e11
    · rw [hregs 19 (by decide)]; exact e12

/-! ## Leaf items of fields 0..8 -/

theorem F6.leaf_80_0 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[2]!
    (((F6.plan img).leaves addr% F6 + 0x80)[0]!) := fun _ => leavesS0 _ (getElem!_mem _ 0 (by decide))
theorem F6.leaf_80_1 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[2]!
    (((F6.plan img).leaves addr% F6 + 0x80)[1]!) := fun _ => leavesS0 _ (getElem!_mem _ 1 (by decide))
theorem F6.leaf_80_2 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[2]!
    (((F6.plan img).leaves addr% F6 + 0x80)[2]!) := fun _ => leavesS0 _ (getElem!_mem _ 2 (by decide))
theorem F6.leaf_108_0 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[3]!
    (((F6.plan img).leaves addr% F6 + 0x108)[0]!) := fun _ => leavesS1 _ (getElem!_mem _ 0 (by decide))
theorem F6.leaf_108_1 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[3]!
    (((F6.plan img).leaves addr% F6 + 0x108)[1]!) := fun _ => leavesS1 _ (getElem!_mem _ 1 (by decide))
theorem F6.leaf_108_2 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[3]!
    (((F6.plan img).leaves addr% F6 + 0x108)[2]!) := fun _ => leavesS1 _ (getElem!_mem _ 2 (by decide))
theorem F6.leaf_134_0 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[4]!
    (((F6.plan img).leaves addr% F6 + 0x134)[0]!) := fun _ => leavesS2 _ (getElem!_mem _ 0 (by decide))
theorem F6.leaf_134_1 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[4]!
    (((F6.plan img).leaves addr% F6 + 0x134)[1]!) := fun _ => leavesS2 _ (getElem!_mem _ 1 (by decide))
theorem F6.leaf_134_2 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[4]!
    (((F6.plan img).leaves addr% F6 + 0x134)[2]!) := fun _ => leavesS2 _ (getElem!_mem _ 2 (by decide))
theorem F6.leaf_160_0 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[5]!
    (((F6.plan img).leaves addr% F6 + 0x160)[0]!) := fun _ => leavesS3 _ (getElem!_mem _ 0 (by decide))
theorem F6.leaf_160_1 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[5]!
    (((F6.plan img).leaves addr% F6 + 0x160)[1]!) := fun _ => leavesS3 _ (getElem!_mem _ 1 (by decide))
theorem F6.leaf_160_2 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[5]!
    (((F6.plan img).leaves addr% F6 + 0x160)[2]!) := fun _ => leavesS3 _ (getElem!_mem _ 2 (by decide))
theorem F6.leaf_18c_0 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[6]!
    (((F6.plan img).leaves addr% F6 + 0x18c)[0]!) := fun _ => leavesS4 _ (getElem!_mem _ 0 (by decide))
theorem F6.leaf_18c_1 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[6]!
    (((F6.plan img).leaves addr% F6 + 0x18c)[1]!) := fun _ => leavesS4 _ (getElem!_mem _ 1 (by decide))
theorem F6.leaf_18c_2 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[6]!
    (((F6.plan img).leaves addr% F6 + 0x18c)[2]!) := fun _ => leavesS4 _ (getElem!_mem _ 2 (by decide))
theorem F6.leaf_1b8_0 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[7]!
    (((F6.plan img).leaves addr% F6 + 0x1b8)[0]!) := fun _ => leavesS5 _ (getElem!_mem _ 0 (by decide))
theorem F6.leaf_1b8_1 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[7]!
    (((F6.plan img).leaves addr% F6 + 0x1b8)[1]!) := fun _ => leavesS5 _ (getElem!_mem _ 1 (by decide))
theorem F6.leaf_1b8_2 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[7]!
    (((F6.plan img).leaves addr% F6 + 0x1b8)[2]!) := fun _ => leavesS5 _ (getElem!_mem _ 2 (by decide))
theorem F6.leaf_1e4_0 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[8]!
    (((F6.plan img).leaves addr% F6 + 0x1e4)[0]!) := fun _ => leavesS6 _ (getElem!_mem _ 0 (by decide))
theorem F6.leaf_1e4_1 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[8]!
    (((F6.plan img).leaves addr% F6 + 0x1e4)[1]!) := fun _ => leavesS6 _ (getElem!_mem _ 1 (by decide))
theorem F6.leaf_1e4_2 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[8]!
    (((F6.plan img).leaves addr% F6 + 0x1e4)[2]!) := fun _ => leavesS6 _ (getElem!_mem _ 2 (by decide))
theorem F6.leaf_210_0 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[9]!
    (((F6.plan img).leaves addr% F6 + 0x210)[0]!) := fun _ => leavesS7 _ (getElem!_mem _ 0 (by decide))
theorem F6.leaf_210_1 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[9]!
    (((F6.plan img).leaves addr% F6 + 0x210)[1]!) := fun _ => leavesS7 _ (getElem!_mem _ 1 (by decide))
theorem F6.leaf_210_2 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[9]!
    (((F6.plan img).leaves addr% F6 + 0x210)[2]!) := fun _ => leavesS7 _ (getElem!_mem _ 2 (by decide))
theorem F6.leaf_23c_0 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[10]!
    (((F6.plan img).leaves addr% F6 + 0x23c)[0]!) := fun _ => leavesS8 _ (getElem!_mem _ 0 (by decide))
theorem F6.leaf_23c_1 : ∀ img : Image, LeafGoal (F6.plan img) (F6.plan img).cuts[10]!
    (((F6.plan img).leaves addr% F6 + 0x23c)[1]!) := fun _ => leavesS8 _ (getElem!_mem _ 1 (by decide))

end ZesuExec.Fn.F6
