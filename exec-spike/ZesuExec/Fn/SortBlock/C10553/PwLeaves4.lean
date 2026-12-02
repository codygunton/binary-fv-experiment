import ZesuExec.Fn.SortBlock.C10553.PwLeaves3

/-!
# `sort.block.block__anon_10553`: the 2-way cache branch's copy into the cache (programme plan S28)

`lt(items[B.start], items[A.end - 1])`: `memcpy(cache, &items[A.start], A.length · 104)`
(`B10553+0x3458` → `B10553+0x348c`). The `memcpy` service writes its destination and the scratch word:
`common_cpy` keeps `Common` when the destination lies in the items or in the frame below the saved
registers (`0xd5a8`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy Sorted Inv)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 4000

/-! ## `memcpy` -/

/-- `memcpy`'s precondition (as `TX/Grow.memcpy_pre`). -/
theorem cpy_pre {mh : Machine} (hra : RetAligned mh) (hscr : ∀ j < 8, (mh.mem (scratch + w j)).isSome)
    (h : 0 < (mh.reg 12).toNat →
      (Layout.ramLo ≤ (mh.reg 11).toNat ∧ (mh.reg 11).toNat + (mh.reg 12).toNat ≤ Layout.ramHi) ∧
      (∀ j < (mh.reg 12).toNat, (mh.mem (mh.reg 11 + w j)).isSome) ∧
      (Layout.ramLo ≤ (mh.reg 10).toNat ∧ (mh.reg 10).toNat + (mh.reg 12).toNat ≤ Layout.ramHi) ∧
      (∀ j < (mh.reg 12).toNat, (mh.mem (mh.reg 10 + w j)).isSome)) : MemcpyPre mh := by
  unfold MemcpyPre ziskMemcpyDomain
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine ⟨⟨⟨hra, by decide⟩, ?_⟩, ?_⟩
  · unfold Machine.present
    exact readBytes_isSome_of fun t ht => by
      have := hscr t ht
      rwa [show scratch + w t = BitVec.ofNat 64 (Layout.extraParams + t) by
        simp only [scratch, w]; bv_omega] at this
  · rcases Nat.eq_zero_or_pos (mh.reg 12).toNat with h0 | h0
    · exact .inl h0
    · obtain ⟨r1, p1, r0, p0⟩ := h h0
      refine .inr ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simp only [Machine.readable, Machine.inRange, Layout.ramLo, Layout.ramHi, Layout.rodataLo,
          Layout.rodataHi, Layout.inputLo, Layout.inputHi, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq] at r1 ⊢; omega
      · unfold Machine.present
        exact readBytes_isSome_of fun t ht => by rw [ofNat_toNat_add]; exact p1 t ht
      · simp only [Machine.writable, Machine.inRange, Layout.ramLo, Layout.ramHi,
          Bool.and_eq_true, decide_eq_true_eq] at r0 ⊢; omega
      · unfold Machine.present
        exact readBytes_isSome_of fun t ht => by rw [ofNat_toNat_add]; exact p0 t ht

theorem saved_ge : ∀ s ∈ cfg.saved, 0xd5a8 ≤ s.1 := by decide

section
variable {m mh m'' : Machine}

/-- The frame below the saved registers lies in the stack. -/
theorem frameLo_stack (h : Pre cfg m) {x : Word} (hx : InRange (frame cfg m) 0xd5a8 x) :
    InRange (low cfg m) cfg.stack x := by
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  unfold InRange at *; simp only [cfg_fs, cfg_stack] at *; omega

/-- A `memcpy` into the items or the frame below the saved registers keeps `Common`. -/
theorem common_cpy (h : Pre cfg m) (hc : Common cfg m mh) (hp : ziskMemcpy mh = some m'')
    (hd : ∀ x, InRange (mh.reg 10) (mh.reg 12).toNat x →
      InRange (ptr m) (cfg.E * len m) x ∨ InRange (frame cfg m) 0xd5a8 x) : Common cfg m m'' := by
  obtain ⟨hro, h2', h8', hsv, hpres, hout, hsc⟩ := hc
  have hpr := memcpy_preserved hp
  have hW : ∀ x, InRange (mh.reg 10) (mh.reg 12).toNat x → Writes cfg m x := fun x hx =>
    (hd x hx).elim .inl fun hf => .inr (.inl (frameLo_stack h hf))
  have keep : ∀ x, ¬ Writes cfg m x → m''.mem x = mh.mem x := fun x hx =>
    memcpy_out hp (fun hx' => hx (hW x hx')) (fun hs => hx (.inr (.inr hs)))
  refine ⟨fun a b hb => ?_, (memcpy_reg hp 2).trans h2', (memcpy_reg hp 8).trans h8',
    fun s hs t ht => ?_, fun j hj => hpr.1 _ (hpres j hj), fun a ha => ?_, fun j hj => hpr.1 _ (hsc j hj)⟩
  · rw [keep _ (rodata_not_writes h hb)]; exact hro a b hb
  · have hle := cfg.saved_le s hs
    have hge := saved_ge s hs
    have hst : InRange (low cfg m) cfg.stack (frame cfg m + w (s.1 + t)) := frame_in_stack h (by omega)
    rw [memcpy_out hp (fun hx => by
        rcases hd _ hx with hi | hf
        · exact items_not_stack h hi hst
        · unfold InRange at hf; rw [frame_addr h (by omega)] at hf; omega)
      (stack_not_scratch h hst)]
    exact hsv s hs t ht
  · rw [keep _ ha]; exact hout a ha

/-- A byte outside a `memcpy`'s destination, in the items or the stack, is kept. -/
theorem cpy_keep (h : Pre cfg m) (hp : ziskMemcpy mh = some m'') {x : Word}
    (hx : InRange (ptr m) (cfg.E * len m) x ∨ InRange (low cfg m) cfg.stack x)
    (hd : ¬ InRange (mh.reg 10) (mh.reg 12).toNat x) : m''.mem x = mh.mem x :=
  memcpy_out hp hd (hx.elim (items_not_scratch h) (stack_not_scratch h))

/-- Frame slots below `lo`, with the `memcpy` destination from `frame + lo` on, are kept. -/
theorem slots_cpy {L : List (Nat × Word)} {lo : Nat} (h : Pre cfg m) (hp : ziskMemcpy mh = some m'')
    (hd : ∀ x, InRange (mh.reg 10) (mh.reg 12).toNat x →
      InRange (ptr m) (cfg.E * len m) x ∨ ∃ j, lo ≤ j ∧ j < cfg.fs ∧ x = frame cfg m + w j)
    (hs : SlotsAre mh (frame cfg m) L) (hL : (L.all fun p => decide (p.1 + 8 ≤ lo)) = true)
    (hlo : lo ≤ cfg.fs) : SlotsAre m'' (frame cfg m) L := by
  have keep : ∀ j < lo, m''.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
    intro j hj
    have hst := frame_in_stack h (show j < cfg.fs by omega)
    refine cpy_keep h hp (.inr hst) fun hx => ?_
    rcases hd _ hx with hi | ⟨j', hj', hj'', he⟩
    · exact items_not_stack h hi hst
    · have := congrArg BitVec.toNat he
      rw [frame_addr h (by omega), frame_addr h hj''] at this; omega
  induction L with
  | nil => trivial
  | cons p L ih =>
    obtain ⟨o, v⟩ := p
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs hL
    obtain ⟨h1, h2'⟩ := hs
    exact ⟨h1.keep fun t ht => keep _ (by omega), ih h2' hL.2⟩

/-- The items, kept by a `memcpy` into the stack. -/
theorem items_cpy (h : Pre cfg m) (hp : ziskMemcpy mh = some m'') {G : Nat → Nat → Byte}
    (hd : ∀ x, InRange (mh.reg 10) (mh.reg 12).toNat x → InRange (low cfg m) cfg.stack x)
    (hs : SliceIs cfg.E (len m) (ptr m) mh G) : SliceIs cfg.E (len m) (ptr m) m'' G :=
  hs.keep fun _ he _ ho => cpy_keep h hp (.inl (in_items h he ho))
    fun hx => items_not_stack h (in_items h he ho) (hd _ hx)

end

/-! ## The leaf -/

/-- `&cache` (`s0 - 0xd468`) as the run's frame pointer `ptr 0 424`. -/
theorem cbase_eq {m mh : Machine} : (Sym.ptr 0 424).eval (envF cfg m mh) = cbase m := rfl

theorem B10553.leaf_3458_1 : LeafGoal B10553.plan B10553.plan.cuts[206]! (B10553.plan.leaves addr% B10553 + 0x3458)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨⟨Gc, hinv, hs, hlt1, h10⟩, hj⟩, hb, hr⟩ := pwF_iff.mp hA
  have hl26 := len_lt hpre
  obtain ⟨hab, hbe, hel, hj2⟩ := pair_bounds hlv hj
  have hD := hlv.1
  have hlA : pb m D g j - pa m D g j ≤ 512 := by
    have := (pair_succ (m := m) (g := g) (j := j) hD).1
    split at this <;> omega
  have hr' := hr
  simp only [Pw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, r23, r24, r25, r26, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hS := slS_eq hsl (by simp [Pw.slots]) hlv hl26
  have hb0 : bP 24 100 m mh = 2 ^ 56 * (31 - Nat.log2 (lS m D g)) + 2 ^ 20 +
      2 ^ 30 * (len m - pa m D g j) + 100 := by
    unfold bP; rw [hS, r24]; simp only [w, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨by simp, by dsimp only; rw [hb0]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s408 : FrameU64 m' (frame cfg m) 408 (w (pb m D g j - pa m D g j)) :=
    frameU64_val hm' (by decide) (sv := eR2) rfl (by decide) (by
      simp only [eR2, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 26 (by decide), v 24 (by decide), r26, r24]
      exact w_sub (by omega) (by omega))
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x348c := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = cbase m := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    exact cbase_eq
  have g11 : m'.reg 11 = ptr m + w (cfg.E * pa m D g j) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 19).eval _ = _
    rw [Sym.eval_var, v 19 (by decide), r19, cfgE]
  have g12 : m'.reg 12 = w (104 * (pb m D g j - pa m D g j)) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .mul eR2 (.var 27)).eval _ = _
    simp only [eR2, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 26 (by decide), v 24 (by decide),
      v 27 (by decide), r26, r24, r27]
    rw [w_sub (by omega) (by omega), w_mul, Nat.mul_comm]
  have hn : (m'.reg 12).toNat = 104 * (pb m D g j - pa m D g j) := by
    rw [g12]; simp only [w, BitVec.toNat_ofNat]; omega
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack hpre
  have hfit := pre_hfit hpre
  have hram := pre_ram hpre
  have hcb : (cbase m).toNat = (frame cfg m).toNat + 424 := by
    unfold cbase; exact frame_addr hpre (by decide)
  have hsrc : (ptr m + w (cfg.E * pa m D g j)).toNat = (ptr m).toNat + 104 * pa m D g j := by
    rw [cfgE]; exact toNat_add_ofNat (by simp only [cfgE] at hfit; omega)
  have hdst : ∀ x, InRange (m'.reg 10) (m'.reg 12).toNat x →
      ∃ i, i < 104 * (pb m D g j - pa m D g j) ∧ x = frame cfg m + w (424 + i) := by
    intro x hx
    rw [g10, hn] at hx
    refine ⟨x.toNat - (cbase m).toNat, by unfold InRange at hx; omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    unfold InRange at hx
    rw [frame_addr hpre (by simp only [cfg_fs]; omega)]
    simp only [cfg_fs] at *; omega
  have hdF : ∀ x, InRange (m'.reg 10) (m'.reg 12).toNat x →
      ∃ j, 424 ≤ j ∧ j < cfg.fs ∧ x = frame cfg m + w j := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := hdst x hx
    exact ⟨424 + i, by omega, by simp only [cfg_fs]; omega, rfl⟩
  have post : ∀ m'', ziskMemcpy m' = some m'' → m''.pc.toNat = addr% B10553 + 0x348c ∧
      SlotsAre m'' (frame cfg m) (Pw.slots m g D j 0 .cp) := by
    intro m'' hpost
    refine ⟨?_, ?_⟩
    · rw [memcpy_eq hpost]; dsimp only
      rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
    · refine slots_cpy (lo := 424) hpre hpost (fun x hx => .inr (hdF x hx)) ?_ (by simp [Pw.slots, lvSlots])
        (by simp only [cfg_fs]; omega)
      simp only [Pw.slots] at hsl' ⊢
      have := SlotsAre.append hsl' (show SlotsAre m' (frame cfg m) [(408, w (pb m D g j - pa m D g j))] from ⟨s408, trivial⟩)
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using this
  exit_intro
  all_goals dsimp only
  · exact he
  · refine cpy_pre (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
      hst.1.2.2.2.2.2.2 fun h0 => ⟨?_, ?_, ?_, ?_⟩
    · rw [g11, hn, hsrc]; simp only [cfgE] at hram; omega
    · intro i hi; rw [hn] at hi; rw [g11, add_w_add]
      exact slice_some hs' (by simp only [cfgE]; omega)
    · rw [g10, hn, hcb]; unfold Layout.ramLo Layout.ramHi at *; simp only [cfg_fs, cfg_stack] at *; omega
    · intro i hi; rw [hn] at hi; rw [g10]
      unfold cbase; rw [add_w_add, frame_eq_low hpre (by simp only [cfg_fs]; omega)]
      exact hst.1.2.2.2.2.1 _ (by simp only [cfg_fs, cfg_stack]; omega)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals have hk : ∀ r, m''.reg r = m'.reg r := memcpy_reg hpost
  all_goals obtain ⟨hpc'', hsl''⟩ := post m'' hpost
  · exact hpc''
  · have hstk : ∀ x, InRange (m'.reg 10) (m'.reg 12).toNat x → InRange (low cfg m) cfg.stack x := by
      intro x hx
      obtain ⟨j', hj1, hj2, rfl⟩ := hdF x hx
      exact frame_in_stack hpre hj2
    have hcache : SliceIs cfg.E (pb m D g j - pa m D g j) (cbase m) m''
        (fun i o => Gc (pa m D g j + i) o) := by
      intro e he o ho
      simp only [cfgE] at ho ⊢
      have hne : m'.reg 10 ≠ m'.reg 11 := fun heq => by
        have := congrArg BitVec.toNat heq
        rw [g10, g11, hcb, hsrc] at this
        have hd := hpre.2.2.2.2.2.2.1
        unfold Disjoint at hd; simp only at hd
        simp only [cfg_fs, cfg_stack, cfgE] at *
        omega
      have hq := memcpy_dst hpost (i := 104 * e + o) (by rw [hn]; omega) hne
        (by rw [g10, hn, hcb]; unfold Layout.ramHi at hhi; simp only [cfg_fs, cfg_stack] at *; omega)
        (by rw [g11, hn, hsrc]; simp only [cfgE] at hfit; omega)
        (by
          rw [g11, add_w_add, show cfg.E * pa m D g j + (104 * e + o) = cfg.E * (pa m D g j + e) + o by
            rw [cfgE, Nat.mul_add]; omega]
          exact items_not_scratch hpre (in_items hpre (by omega) (by rw [cfgE]; omega)))
      rw [g10, g11, add_w_add, show cfg.E * pa m D g j + (104 * e + o) = cfg.E * (pa m D g j + e) + o by
        rw [cfgE, Nat.mul_add]; omega] at hq
      show m''.mem (cbase m + w (104 * e + o)) = _
      rw [hq]
      exact hs' (pa m D g j + e) (by omega) o (by rw [cfgE]; exact ho)
    refine pwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'',
      common_cpy hpre hst.1 hpost (fun x hx => .inr (by
        obtain ⟨j', hj1, hj2, rfl⟩ := hdF x hx
        obtain ⟨i, hi, he'⟩ := hdst _ hx
        unfold InRange; rw [frame_addr hpre hj2]
        have := congrArg BitVec.toNat he'
        rw [frame_addr hpre hj2, frame_addr hpre (by simp only [cfg_fs]; omega)] at this
        omega)),
      hlv, h512, hsl'', ⟨⟨Gc, hinv, items_cpy hpre hpost hstk hs', hcache⟩, hj⟩, ?_, ?_⟩
    · simp only [pwBase, RegsAre]
      exact ⟨(hk 9).trans ((ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9),
        (hk 18).trans ((ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18),
        (hk 27).trans ((ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27), trivial⟩
    · simp only [Pw.regs, RegsAre]
      exact ⟨(hk 20).trans ((ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20),
        (hk 21).trans ((ZesuExec.Fn.Rotate.reg_at hm' 21).trans r21),
        (hk 22).trans ((ZesuExec.Fn.Rotate.reg_at hm' 22).trans r22),
        (hk 23).trans ((ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23),
        (hk 24).trans ((ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24),
        (hk 25).trans ((ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25),
        (hk 26).trans ((ZesuExec.Fn.Rotate.reg_at hm' 26).trans r26), trivial⟩
  · have hS'' : slS m m'' = lS m D g := slS_eq hsl'' (by simp [Pw.slots]) hlv hl26
    have h22 : (m''.reg 22).toNat = pe m D g j := by
      rw [hk, show m'.reg 22 = m'.reg (Fin.ofNat 32 22) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 22]
      show (mh.reg (Fin.ofNat 32 22)).toNat = _
      rw [r22]; simp only [w, BitVec.toNat_ofNat]; omega
    have h24 : (m''.reg (Fin.ofNat 32 24)).toNat = pa m D g j := by
      rw [hk, ZesuExec.Fn.Rotate.reg_at hm' 24]
      show (mh.reg (Fin.ofNat 32 24)).toNat = _
      rw [r24]; simp only [w, BitVec.toNat_ofNat]; omega
    unfold bM; rw [hS'', h22, h24, hb0]; simp only [Callee.memcpy]; omega

end ZesuExec.Fn.SortBlock.C10553
