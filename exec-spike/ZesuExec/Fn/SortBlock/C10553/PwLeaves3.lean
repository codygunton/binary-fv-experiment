import ZesuExec.Fn.SortBlock.C10553.PwLeaves2

/-!
# `sort.block.block__anon_10553`: the 2-way cache branch's rotation (programme plan S28)

`lt(items[B.end - 1], items[A.start])`: `mem.rotate(items[A.start..B.end], A.length)`
(`Rotate.C10572.r10572_spec`). The rotated pair is `B ++ A` (`rotG`, `rowsAt_rotG`), a sorted
permutation of the pair (`pair_rot`): `PInv g (j + 1)` (`pinv_step`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy Sorted Inv)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 4000

/-! ## `Common` across a callee writing items and the stack below the frame -/

section
variable {c : Cfg} {m mh m' : Machine}

theorem common_call_items (h : Pre c m) (hc : Common c m mh) {R : Word → Prop}
    (hR : ∀ a, R a → InRange (low c m) (c.stack - c.fs) a)
    (hso : SameOutside (fun a => InRange (ptr m) (c.E * len m) a ∨ R a) mh m') (hpr : Preserved mh m')
    (h2 : m'.reg 2 = mh.reg 2) (h8 : m'.reg 8 = mh.reg 8) : Common c m m' := by
  obtain ⟨hro, h2', h8', hsv, hpres, hout, hsc⟩ := hc
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  have hfs := c.fs_le
  have hRs : ∀ a, R a → InRange (low c m) c.stack a := fun a ha => by
    have := hR a ha; unfold InRange at *; omega
  refine ⟨fun a b hb => ?_, h2.trans h2', h8.trans h8', fun s hs t ht => ?_,
    fun j hj => hpr.1 _ (hpres j hj), fun a ha => ?_, fun j hj => hpr.1 _ (hsc j hj)⟩
  · rw [hso _ (fun hx => rodata_not_writes h hb (hx.elim .inl (fun hr => .inr (.inl (hRs _ hr)))))]
    exact hro a b hb
  · have hle := c.saved_le s hs
    rw [hso _ (fun hx => by
      rcases hx with hi | hr
      · exact items_not_stack h hi (by rw [frame_eq_low h (by omega)]; exact in_stack h (by omega))
      · have := hR _ hr; unfold InRange at this; rw [frame_addr h (by omega)] at this; omega)]
    exact hsv s hs t ht
  · rw [hso _ (fun hx => ha (hx.elim .inl (fun hr => .inr (.inl (hRs _ hr)))))]
    exact hout a ha

end

/-! ## The rotated pair -/

/-- The items with `[pa, pe)` rotated left by `pb - pa`. -/
def rotG (G : Nat → Nat → Byte) (a b e : Nat) (x o : Nat) : Byte :=
  if a ≤ x ∧ x < e then G (a + (x - a + (b - a)) % (e - a)) o else G x o

theorem rowsAt_rotG {E : Nat} (G : Nat → Nat → Byte) {a b e : Nat} (hab : a ≤ b) (hbe : b < e) :
    rowsAt E (rotG G a b e) a (e - a) = rowsAt E G b (e - b) ++ rowsAt E G a (b - a) := by
  apply List.ext_getElem
  · simp [rowsAt]; omega
  · intro t h1 h2
    simp only [rowsAt, List.length_map, List.length_range] at h1
    simp only [rowsAt, List.getElem_map, List.getElem_range]
    rw [List.getElem_append]
    split
    · next ht =>
      simp only [List.length_map, List.length_range] at ht
      simp only [List.getElem_map, List.getElem_range]
      unfold row
      congr 1; funext o
      simp only [rotG, show a ≤ a + t ∧ a + t < e from ⟨by omega, by omega⟩, and_self, if_true]
      congr 1
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · next ht =>
      simp only [List.length_map, List.length_range, Nat.not_lt] at ht
      simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      unfold row
      congr 1; funext o
      simp only [rotG, show a ≤ a + t ∧ a + t < e from ⟨by omega, by omega⟩, and_self, if_true]
      congr 1
      rw [show a + t - a + (b - a) = (t - (e - b)) + (e - a) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]

/-! ## The call -/

section
variable {m mh m'' : Machine}

theorem rot_pre (h : Pre cfg m) (hc : Common cfg m mh) {G : Nat → Nat → Byte}
    (hs : SliceIs cfg.E (len m) (ptr m) mh G) {a n k : Nat} (hk : k ≤ n) (han : a + n ≤ len m)
    (h10 : mh.reg 10 = ptr m + w (cfg.E * a)) (h11 : mh.reg 11 = w n) (h12 : mh.reg 12 = w k)
    (hra : RetAligned mh) : Rotate.PreAt Rotate.C10572.cfg imageC mh ∧ Ctx := by
  refine ⟨?_, h.ctx⟩
  obtain ⟨hro, h2, -, -, hpres, -⟩ := hc
  obtain ⟨hl, hf, hlo, hhi, hal⟩ := pre_stack h
  have hfit := pre_hfit h
  have hram := pre_ram h
  have hd := h.2.2.2.2.2.2.1
  have hl26 := len_lt h
  have hw := h.2.2.2.2.1
  simp only [cfgE, cfg_fs, cfg_stack] at *
  have hpt : (ptr m + w (104 * a)).toNat = (ptr m).toNat + 104 * a := toNat_add_ofNat (by omega)
  have hn : (w n).toNat = n := by simp only [w, BitVec.toNat_ofNat]; omega
  have hk' : (w k).toNat = k := by simp only [w, BitVec.toNat_ofNat]; omega
  have hfr : Rotate.frame Rotate.C10572.cfg mh = low cfg m + w 192 := by
    unfold Rotate.frame
    rw [h2, show Rotate.C10572.cfg.fs = 16 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat (by rw [hl]; unfold Layout.ramHi at hhi; omega), hl, BitVec.toNat_sub, hf]
    simp only [BitVec.toNat_ofNat]
    unfold Layout.ramLo at hlo; omega
  refine ⟨hro, ⟨?_, ?_, ?_, fun j hj => ?_⟩, hra, ?_, ?_, fun j hj => ?_, ?_⟩
  · rw [h2, hf]; omega
  · rw [h2, hf, show Rotate.C10572.cfg.fs = 16 from rfl]; unfold Layout.ramLo at hlo ⊢; omega
  · rw [h2, hf]; omega
  · show (mh.mem (Rotate.frame Rotate.C10572.cfg mh + BitVec.ofNat 64 j)).isSome
    rw [hfr, add_w_add]
    exact hpres _ (by simp only [show Rotate.C10572.cfg.fs = 16 from rfl] at hj; omega)
  · show (mh.reg 12).toNat ≤ (mh.reg 11).toNat
    rw [h11, h12, hn, hk']; exact hk
  · show Machine.writable (mh.reg 10).toNat (Rotate.C10572.cfg.E * (mh.reg 11).toNat) = true
    rw [h10, h11, hn, hpt, show Rotate.C10572.cfg.E = 104 from rfl]
    simp only [Machine.writable, Machine.inRange, Bool.and_eq_true, decide_eq_true_eq] at hw ⊢
    omega
  · show (mh.mem (mh.reg 10 + BitVec.ofNat 64 j)).isSome
    rw [h10, add_w_add]
    have hj' : j < 104 * n := by
      simpa [Rotate.len, h11, hn, show Rotate.C10572.cfg.E = 104 from rfl] using hj
    exact slice_some hs (by omega)
  · unfold Disjoint; dsimp only
    rw [hfr, show Rotate.ptr mh = mh.reg 10 from rfl, h10, hpt,
      toNat_add_ofNat (by rw [hl]; unfold Layout.ramHi at hhi; omega), hl]
    simp only [Rotate.len, h11, hn, show Rotate.C10572.cfg.E = 104 from rfl,
      show Rotate.C10572.cfg.fs = 16 from rfl]
    unfold Disjoint at hd; simp only at hd
    rw [hl] at hd
    omega

end

/-! ## After the call -/

section
variable {m mh m'' : Machine}

theorem rot_frame (h : Pre cfg m) (hc : Common cfg m mh) :
    Rotate.frame Rotate.C10572.cfg mh = low cfg m + w 192 := by
  obtain ⟨-, h2, -⟩ := hc
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  simp only [cfg_fs, cfg_stack] at *
  unfold Rotate.frame
  rw [h2, show Rotate.C10572.cfg.fs = 16 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat (by rw [hl]; unfold Layout.ramHi at hhi; omega), hl, BitVec.toNat_sub, hf]
  simp only [BitVec.toNat_ofNat]
  unfold Layout.ramLo at hlo; omega

/-- The callee's frame lies in the stack below the frame. -/
theorem rot_frame_in (h : Pre cfg m) (hc : Common cfg m mh) :
    ∀ a, InRange (Rotate.frame Rotate.C10572.cfg mh) Rotate.C10572.cfg.fs a →
      InRange (low cfg m) (cfg.stack - cfg.fs) a := by
  intro a ha
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  rw [rot_frame h hc, show Rotate.C10572.cfg.fs = 16 from rfl] at ha
  unfold InRange at *
  rw [toNat_add_ofNat (by rw [hl]; unfold Layout.ramHi at hhi; omega)] at ha
  simp only [cfg_fs, cfg_stack] at *
  omega

/-- The items after `mem.rotate(items[a..e], b - a)`: the pair rotated (`rotG`). -/
theorem rot_post (h : Pre cfg m) (hc : Common cfg m mh) {G : Nat → Nat → Byte}
    (hs : SliceIs cfg.E (len m) (ptr m) mh G) {a b e : Nat} (hab : a ≤ b) (hbe : b < e)
    (hel : e ≤ len m) (h10 : mh.reg 10 = ptr m + w (cfg.E * a)) (h11 : mh.reg 11 = w (e - a))
    (h12 : mh.reg 12 = w (b - a)) (hp : Rotate.Post Rotate.C10572.cfg mh m'') :
    SliceIs cfg.E (len m) (ptr m) m'' (rotG G a b e) := by
  have hl26 := len_lt h
  have hn : (w (e - a)).toNat = e - a := by simp only [w, BitVec.toNat_ofNat]; omega
  have hk : (w (b - a)).toNat = b - a := by simp only [w, BitVec.toNat_ofNat]; omega
  intro x hx o ho
  by_cases hin : a ≤ x ∧ x < e
  · have hr := hp.2.2 (x - a) (by simp only [Rotate.len, h11, hn]; omega) o
      (by simpa [cfgE] using ho)
    simp only [Rotate.ptr, Rotate.amt, Rotate.len, h10, h11, h12, hn, hk, cfgE,
      show Rotate.C10572.cfg.E = 104 from rfl] at hr
    simp only [cfgE] at hs ho ⊢
    rw [add_w_add, add_w_add, show 104 * a + (104 * (x - a) + o) = 104 * x + o by omega,
      show 104 * a + (104 * ((x - a + (b - a)) % (e - a)) + o) =
        104 * (a + (x - a + (b - a)) % (e - a)) + o by rw [Nat.mul_add]; omega] at hr
    have hlt : (x - a + (b - a)) % (e - a) < e - a := Nat.mod_lt _ (by omega)
    show m''.mem (ptr m + w (104 * x + o)) = _
    rw [hr, hs _ (by omega) o ho]
    simp only [rotG, hin, and_self, if_true]
  · have hout := hp.2.1 (ptr m + w (cfg.E * x + o)) (fun hw => by
      rcases hw with hw | hw
      · simp only [Rotate.ptr, Rotate.len, h10, h11, hn, show Rotate.C10572.cfg.E = 104 from rfl,
          InRange] at hw
        have hfit := pre_hfit h
        rw [item_addr h hx ho] at hw
        simp only [cfgE] at hfit ho hw
        rw [toNat_add_ofNat (by omega)] at hw
        exact hin ⟨by omega, by omega⟩
      · exact items_not_stack h (in_items h hx ho)
          (by have := rot_frame_in h hc _ hw; unfold InRange at this ⊢; omega))
    show m''.mem (ptr m + w (cfg.E * x + o)) = _
    rw [hout, hs x hx o ho]
    simp only [rotG, hin, if_false]

/-- Frame slots across the rotation. -/
theorem slotsW_rot {L : List (Nat × Word)} (h : Pre cfg m) (hc : Common cfg m mh)
    (hp : Rotate.Post Rotate.C10572.cfg mh m'')
    (hw : ∀ x, InRange (Rotate.ptr mh) (Rotate.C10572.cfg.E * Rotate.len mh) x →
      InRange (ptr m) (cfg.E * len m) x)
    (hs : SlotsAre mh (frame cfg m) L) (hL : (L.all fun p => decide (p.1 + 8 ≤ 54800)) = true) :
    SlotsAre m'' (frame cfg m) L := by
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  have keep : ∀ j < cfg.fs, m''.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
    intro j hj
    apply hp.2.1
    have hfa : InRange (low cfg m) cfg.stack (frame cfg m + w j) := by
      rw [frame_eq_low h (by omega)]; exact in_stack h (by simp only [cfg_fs, cfg_stack] at hj ⊢; omega)
    rintro (hx | hx)
    · exact items_not_stack h (hw _ hx) hfa
    · have := rot_frame_in h hc _ hx
      unfold InRange at this
      rw [frame_addr h hj] at this
      simp only [cfg_fs, cfg_stack] at *
      omega
  induction L with
  | nil => trivial
  | cons p L ih =>
    obtain ⟨o, v⟩ := p
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs hL
    obtain ⟨h1, h2'⟩ := hs
    exact ⟨h1.keep fun t ht => keep _ (by rw [cfg_fs]; omega), ih h2' hL.2⟩

end

/-! ## The leaf -/

def eR1 : Sym := .bin .sub (.var 22) (.var 24)
def eR2 : Sym := .bin .sub (.var 26) (.var 24)

theorem w_sub {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) : w a - w b = w (a - b) := by
  apply BitVec.eq_of_toNat_eq; simp only [w, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem B10553.leaf_343c_0 : LeafGoal B10553.plan B10553.plan.cuts[205]! (B10553.plan.leaves addr% B10553 + 0x343c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨⟨Gc, hinv, hs, h10⟩, hj⟩, hb, hr⟩ := pwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, hj2⟩ := pair_bounds hlv hj
  have hR : sR m D < D := Nat.mod_lt _ hlv.1
  have hr' := hr
  simp only [Pw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r24, r25, r26, -⟩ := hr'
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hS := slS_eq hsl (by simp [Pw.slots]) hlv hl26
  have hb0 : bP 24 600 m mh = 2 ^ 56 * (31 - Nat.log2 (lS m D g)) + 2 ^ 20 +
      2 ^ 30 * (len m - pa m D g j) + 600 := by
    unfold bP; rw [hS, r24]; simp only [w, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x33b0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ptr m + w (cfg.E * pa m D g j) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 19).eval _ = _
    rw [Sym.eval_var, v 19 (by decide), r19, cfgE]
  have g11 : m'.reg 11 = w (pe m D g j - pa m D g j) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show eR1.eval _ = _
    simp only [eR1, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), v 24 (by decide), r22, r24]
    exact w_sub (by omega) (by omega)
  have g12 : m'.reg 12 = w (pb m D g j - pa m D g j) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]
    show eR2.eval _ = _
    simp only [eR2, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 26 (by decide), v 24 (by decide), r26, r24]
    exact w_sub (by omega) (by omega)
  have hR' : RegsAre m' (pwBase m ++ rRegs m D g j) := by
    have hb' := hb
    simp only [pwBase, RegsAre] at hb'
    obtain ⟨r9, r18, r27, -⟩ := hb'
    simp only [pwBase, rRegs, List.cons_append, List.nil_append, RegsAre]
    exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, (ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19,
      (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20, (ZesuExec.Fn.Rotate.reg_at hm' 21).trans r21,
      (ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22, (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23,
      (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24, (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25,
      (ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26, trivial⟩
  have hn : (w (pe m D g j - pa m D g j)).toNat = pe m D g j - pa m D g j := by
    simp only [w, BitVec.toNat_ofNat]; omega
  have hwin : ∀ x, InRange (Rotate.ptr m') (Rotate.C10572.cfg.E * Rotate.len m') x →
      InRange (ptr m) (cfg.E * len m) x := by
    intro x hx
    have hfit := pre_hfit hpre
    simp only [Rotate.ptr, Rotate.len, g10, g11, hn, show Rotate.C10572.cfg.E = 104 from rfl,
      InRange, cfgE] at hx hfit ⊢
    rw [toNat_add_ofNat (by omega)] at hx
    omega
  exit_intro
  all_goals dsimp only
  · exact he
  · exact rot_pre hpre hst.1 hs' (a := pa m D g j) (n := pe m D g j - pa m D g j)
      (k := pb m D g j - pa m D g j) (by omega) (by omega) g10 g11 g12
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hpost, hpr⟩ := hpost
  · rw [hpost.1.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hR'' := regsW_call hpost.1.2 rfl hR'
    rw [regsAre_append] at hR''
    have hrs := rot_post hpre hst.1 hs' (by omega) (by omega) hel g10 g11 g12 hpost
    have hcm : Common cfg m m'' := common_call_items hpre hst.1 (rot_frame_in hpre hst.1)
      (SameOutside.mono hpost.2.1 fun x hx => hx.elim (fun h' => .inl (hwin x h')) .inr) hpr
      (hpost.1.2 2 (by decide)) (hpost.1.2 8 (by decide))
    refine pwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre,
      by rw [hpost.1.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hcm, hlv, h512, slotsW_rot hpre hst.1 hpost hwin hsl' rfl, ⟨⟨_, ?_, hrs⟩, hj⟩, hR''.1, ?_⟩
    · obtain ⟨hA, hB⟩ := pinv_pair hinv hj2
      refine pinv_step hR hinv hj2 (fun x o hx => ?_) ?_
      · have : ¬ (pa m D g j ≤ x ∧ x < pe m D g j) := by
          simp only [pa, pe] at hx ⊢; omega
        simp only [rotG, this, if_false]
      · rw [lvRows_two Gc hR]
        have e2 : lvRows cfg.E (rotG Gc (pa m D g j) (pb m D g j) (pe m D g j)) (sS m D) (sR m D) D (2 * g) j =
            rowsAt cfg.E (rotG Gc (pa m D g j) (pb m D g j) (pe m D g j)) (pa m D g j) (pe m D g j - pa m D g j) := by
          simp only [lvRows, lv_two, pa, pe, show 2 * (j + 1) = 2 * j + 2 by omega]
        rw [e2, rowsAt_rotG Gc (by omega) (by omega)]
        rw [lvRows_A] at hA ⊢
        rw [lvRows_B] at hB ⊢
        refine pair_rot hA hB ?_
        obtain ⟨a, ha⟩ : ∃ a, pb m D g j - pa m D g j = a + 1 := ⟨pb m D g j - pa m D g j - 1, by omega⟩
        obtain ⟨b, hb'⟩ : ∃ b, pe m D g j - pb m D g j = b + 1 := ⟨pe m D g j - pb m D g j - 1, by omega⟩
        rw [ha, rowsAt_cons] at hA ⊢
        rw [hb', rowsAt_snoc] at hB ⊢
        rw [show pb m D g j + b = pe m D g j - 1 by omega] at hB ⊢
        exact pair_rot_all hA hB hlt
    · simp only [rRegs, Pw.regs, RegsAre] at hR'' ⊢
      obtain ⟨-, q20, q21, q22, q23, -, q25, -, -⟩ := hR''.2
      exact ⟨q20, q21, q22, q23, q25, trivial⟩
  · have hS'' : slS m m'' = lS m D g :=
      slS_eq (slotsW_rot hpre hst.1 hpost hwin hsl' rfl) (by simp [Pw.slots]) hlv hl26
    have h22 : (m''.reg (Fin.ofNat 32 22)).toNat = pe m D g j := by
      rw [show m''.reg (Fin.ofNat 32 22) = m''.reg 22 from rfl, hpost.1.2 22 (by decide),
        show m'.reg 22 = m'.reg (Fin.ofNat 32 22) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 22]
      show (mh.reg (Fin.ofNat 32 22)).toNat = _
      rw [r22]; simp only [w, BitVec.toNat_ofNat]; omega
    unfold bP at hb0 ⊢; rw [hS'', h22, hb0]; simp only [rotC, Rotate.C10572.bound]; omega

end ZesuExec.Fn.SortBlock.C10553
