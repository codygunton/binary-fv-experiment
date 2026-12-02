import ZesuExec.Fn.SortBlock.C9057.IpW4Leaves3
import ZesuExec.Fn.SortBlock.C9057.NetLemmas

/-!
# `sort.block.block__anon_9057`: `mergeInternal`'s calls (S33 wave 2, W4)

* `i1` (`B9057+0x7570`) → `lt(items[la + ll + bi], items[b2s + ai])` → `i2` (`B9057+0x7584`);
* `i2` → `mem.swap` of the merge's destination with the B element (→ `i3`, `B9057+0x759c`) or with
  `buffer2`'s element (→ `i4`, `B9057+0x75c4`): `swap_pre_ne`/`swap_post_ne`, `NetLemmas.lean`'s
  `swap_pre_ab`/`swap_post_ab` for two elements in either order.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy MergeOf)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe neg cpyG)
open ZesuExec.Fn.SortBlock.C9057.S4 ZesuExec.Fn.SortBlock.C9057.W4

set_option maxRecDepth 8000

namespace W4

section
variable {m mh : Machine}

theorem swap_pre_ne (h : Pre cfg m) (hc : Common cfg m mh) {G : Nat → Nat → Byte}
    (hs : SliceIs cfg.E (len m) (ptr m) mh G) {a b : Nat} (hab : a ≠ b) (ha : a < len m) (hb : b < len m)
    (ha0 : mh.reg 10 = ptr m + w (cfg.E * a)) (ha1 : mh.reg 11 = ptr m + w (cfg.E * b))
    (hra : RetAligned mh) : MemSwap.C9080.PreAt imageC mh ∧ Ctx := by
  refine ⟨?_, h.ctx⟩
  obtain ⟨hl, hf, hlo, hhi, hal'⟩ := pre_stack h
  have hsp : mh.reg 2 = low cfg m + w 448 := hc.2.1.trans (frame_low h)
  have hsN := lowN h (j := 448) (by decide)
  have hfN := lowN h (j := 368) (by decide)
  have hd2 := items_stack h
  have t1 := itemN0 h (e := a) (by omega)
  have t0 := itemN0 h hb
  have hE : cfg.E * b + 24 ≤ cfg.E * len m := by simp only [cfgE] at *; omega
  have hfr : MemSwap.C9080.frame mh = low cfg m + w 368 := by
    unfold MemSwap.C9080.frame; rw [hsp, sub_w _ (by decide)]; rfl
  have elemOk : ∀ e, e < len m → MemSwap.C9080.ElemOk mh (ptr m + w (cfg.E * e)) := by
    intro e he
    have te := itemN0 h he
    have hE' : cfg.E * e + 24 ≤ cfg.E * len m := by simp only [cfgE] at *; omega
    have hram := pre_ram h
    refine ⟨?_, fun j hj => ?_⟩
    · rw [te]
      simp only [Machine.writable, Machine.inRange, Bool.and_eq_true, decide_eq_true_eq]
      simp only [MemSwap.C9080.E] at *; omega
    · rw [add_w_add]; exact slice_some hs (by simp only [MemSwap.C9080.E] at *; omega)
  rw [cfg_stack] at hl hlo
  have e2 : (mh.reg 2).toNat = (low cfg m).toNat + 448 := by rw [hsp, hsN]
  refine ⟨hc.1, ⟨?_, ?_, ?_, fun j hj => ?_⟩, hra, ?_, ?_, .inr ?_, ?_, ?_⟩
  · simp only [Layout.ramLo, Layout.ramHi] at hlo hhi ⊢; omega
  · simp only [Layout.ramLo, Layout.ramHi, MemSwap.C9080.fs] at hlo hhi ⊢; omega
  · simp only [Layout.ramLo, Layout.ramHi] at hlo hhi ⊢; omega
  · show (mh.mem (MemSwap.C9080.frame mh + w j)).isSome = true
    rw [hfr, add_w_add]
    exact hc.2.2.2.2.1 _ (by simp only [MemSwap.C9080.fs] at hj; simp only [cfg_stack]; omega)
  · rw [ha0]; exact elemOk a (by omega)
  · rw [ha1]; exact elemOk b hb
  · unfold Disjoint; dsimp only; rw [ha0, ha1, t1, t0]
    simp only [MemSwap.C9080.E, cfgE] at *; omega
  · unfold Disjoint; dsimp only; rw [ha0, hfr, t1, hfN]
    simp only [MemSwap.C9080.E, MemSwap.C9080.fs, cfg_stack, cfgE] at *; omega
  · unfold Disjoint; dsimp only; rw [ha1, hfr, t0, hfN]
    simp only [MemSwap.C9080.E, MemSwap.C9080.fs, cfg_stack, cfgE] at *; omega

/-- After `mem.swap` on elements `a ≠ b`: the items with the two exchanged (`xchB a b E`). -/
theorem swap_slice_ne {m'' : Machine} (h : Pre cfg m) {G : Nat → Nat → Byte}
    (hs : SliceIs cfg.E (len m) (ptr m) mh G) {a b : Nat} (hab : a ≠ b) (ha : a < len m) (hb : b < len m)
    (ha0 : mh.reg 10 = ptr m + w (cfg.E * a)) (ha1 : mh.reg 11 = ptr m + w (cfg.E * b))
    (hfr : ∀ x, InRange (MemSwap.C9080.frame mh) MemSwap.C9080.fs x → InRange (low cfg m) cfg.stack x)
    (hp : MemSwap.C9080.Post mh m'') : SliceIs cfg.E (len m) (ptr m) m'' (xchB a b cfg.E G) := by
  obtain ⟨-, hso, hsw⟩ := hp
  intro e he o ho
  have t1 := itemN0 h (e := a) (by omega)
  have t0 := itemN0 h hb
  have te := itemN h he (j := o) (by omega)
  by_cases e1 : e = a
  · subst e1
    have := (hsw o (by simpa [cfgE] using ho)).1
    rw [ha0, ha1, add_w_add, add_w_add] at this
    rw [this, hs _ hb o ho]
    simp [xchB, ho]
  · by_cases e2 : e = b
    · subst e2
      have := (hsw o (by simpa [cfgE] using ho)).2
      rw [ha0, ha1, add_w_add, add_w_add] at this
      rw [this, hs _ (by omega) o ho]
      simp [xchB, ho, e1]
    · have hr : xchB a b cfg.E G e o = G e o := by
        simp [xchB, e1, e2]
      rw [hr]
      rw [hso _ (fun hw => ?_)]
      · exact hs e he o ho
      · rcases hw with hw | hw | hw
        · rw [ha0] at hw; unfold InRange at hw; rw [t1, te] at hw
          simp only [MemSwap.C9080.E, cfgE] at *
          rcases Nat.lt_or_ge e a with hlt | hge
          · have : 24 * e + 24 ≤ 24 * a := by omega
            omega
          · have : 24 * (a + 1) ≤ 24 * e := by omega
            omega
        · rw [ha1] at hw; unfold InRange at hw; rw [t0, te] at hw
          simp only [MemSwap.C9080.E, cfgE] at *
          rcases Nat.lt_or_ge e b with hlt | hge
          · have : 24 * e + 24 ≤ 24 * b := by omega
            omega
          · have : 24 * (b + 1) ≤ 24 * e := by omega
            omega
        · exact items_not_stack h (in_items h he ho) (hfr _ hw)

theorem swap_post_ne {m'' : Machine} (h : Pre cfg m) (hc : Common cfg m mh) {G : Nat → Nat → Byte}
    (hs : SliceIs cfg.E (len m) (ptr m) mh G) {a b : Nat} (hab : a ≠ b) (ha : a < len m) (hb : b < len m)
    (ha0 : mh.reg 10 = ptr m + w (cfg.E * a)) (ha1 : mh.reg 11 = ptr m + w (cfg.E * b))
    (hp : MemSwap.C9080.Post mh m'' ∧ Fn.Preserved mh m'') :
    Common cfg m m'' ∧ SliceIs cfg.E (len m) (ptr m) m'' (xchB a b cfg.E G) ∧
      m''.pc = (mh.reg 1 &&& ~~~(1 : Word)) ∧ (∀ r ∈ calleeSaved, m''.reg r = mh.reg r) ∧
      (∀ x, InRange (low cfg m + w 368) 80 x ∨ m''.mem x = mh.mem x ∨ InRange (ptr m) (cfg.E * len m) x) := by
  obtain ⟨hpost, hpr⟩ := hp
  have ⟨⟨hpc, hcs⟩, hso, _⟩ := hpost
  have hfr : MemSwap.C9080.frame mh = low cfg m + w 368 := by
    unfold MemSwap.C9080.frame; rw [hc.2.1, frame_low h, sub_w _ (by decide)]; rfl
  have hfN := lowN h (j := 368) (by decide)
  have hR : ∀ x, InRange (MemSwap.C9080.frame mh) MemSwap.C9080.fs x →
      InRange (low cfg m) (cfg.stack - cfg.fs) x := fun x hx => by
    rw [hfr] at hx; unfold InRange at *; rw [hfN] at hx
    simp only [MemSwap.C9080.fs, cfg_stack, cfg_fs] at *; omega
  refine ⟨common_call_items h hc hR (fun x hx => hso x fun hw => hx ?_) hpr
    (hcs 2 (by decide)) (hcs 8 (by decide)),
    swap_slice_ne h hs hab ha hb ha0 ha1 (fun x hx => by
      have := hR x hx; unfold InRange at *; omega) hpost, hpc, hcs, fun x => ?_⟩
  · rcases hw with hw | hw | hw
    · rw [ha0] at hw; exact .inl (elem_in h (by omega) hw)
    · rw [ha1] at hw; exact .inl (elem_in h hb hw)
    · exact .inr hw
  · by_cases hw : MemSwap.C9080.Writes mh x
    · rcases hw with hw | hw | hw
      · rw [ha0] at hw; exact .inr (.inr (elem_in h (by omega) hw))
      · rw [ha1] at hw; exact .inr (.inr (elem_in h hb hw))
      · rw [hfr] at hw; exact .inl hw
    · exact .inr (.inl (hso x hw))

/-- The frame kept by a `mem.swap` call (its frame below `sp`, the items off the stack). -/
theorem swap_frame_keep {m' m'' : Machine} (h : Pre cfg m)
    (hkeep : ∀ x, InRange (low cfg m + w 368) 80 x ∨ m''.mem x = m'.mem x ∨ InRange (ptr m) (cfg.E * len m) x) :
    ∀ j < cfg.fs, m''.mem (frame cfg m + w j) = m'.mem (frame cfg m + w j) := by
  intro j hj
  rcases hkeep (frame cfg m + w j) with hr | hr | hr
  · exfalso
    unfold InRange at hr
    have hj' : j < 13104 := by rw [cfg_fs] at hj; exact hj
    rw [frame_low h, add_w_add, lowN h (j := 448 + j) (by rw [cfg_stack]; omega),
      lowN h (j := 368) (by decide)] at hr
    omega
  · exact hr
  · exact absurd (frame_in_stack h hj) (fun hs' => items_not_stack h hr hs')

/-- `xchB` on the element bytes is `swapE`. -/
theorem slice_xchB {mh : Machine} {n : Nat} {p : Word} {G : Nat → Nat → Byte} {a b : Nat}
    (h : SliceIs cfg.E n p mh (xchB a b cfg.E G)) : SliceIs cfg.E n p mh (swapE G a b) :=
  fun e he o ho => by rw [h e he o ho]; simp [xchB, swapE, ho]

end

end W4

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7570_0 : LeafGoal B9057.plan B9057.plan.cuts[366]! (B9057.plan.leaves addr% B9057 + 0x7570)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r18, r19, r20, r21, r22, r23, r24, r25, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hix, hmi, h10, h11⟩ := hP
  obtain ⟨hb2a, hb2b⟩ := hb2 hmi.1
  have h11' : x 11 < ye m x - (yla m x + yll m x) := by rw [s4_len_rowsAt] at h11; exact h11
  refine ⟨by simp, by simp only [S4.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hcom' := (lvStepF hpre hcom hm' hso ⟨rfl, rfl, rfl, rfl⟩).1
  have hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := fun j _ => hall _
  have hsl' := slots_frame hk (by simp [S4.slots, s4MI, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' G := hs.keep fun _ _ _ _ => hall _
  have hR : RegsAre m' (S4.regs m x .i2) := by
    simp only [S4.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 9).trans r9, (Rotate.reg_at hm' 18).trans r18, (Rotate.reg_at hm' 19).trans r19,
      (Rotate.reg_at hm' 20).trans r20, (Rotate.reg_at hm' 21).trans r21, (Rotate.reg_at hm' 22).trans r22,
      (Rotate.reg_at hm' 23).trans r23, (Rotate.reg_at hm' 24).trans r24, (Rotate.reg_at hm' 25).trans r25,
      (Rotate.reg_at hm' 26).trans r10, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  have g1 : m'.reg 1 = w addr% B9057 + 0x7584 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = ip m (yla m x + yll m x + x 11) := (Rotate.reg_at hm' 10).trans r22
  have g11 : m'.reg 11 = ip m (yb2s m x + x 10) := (Rotate.reg_at hm' 11).trans r20
  have E1 : EAt m m' (m'.reg 10) G (yla m x + yll m x + x 11) := .inl ⟨hs', by omega, g10⟩
  have E0 : EAt m m' (m'.reg 11) G (yb2s m x + x 10) := .inl ⟨hs', by omega, g11⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · refine callE_pre hpre hcom' E1 E0 ?_ (by unfold RetAligned; rw [g1]; decide)
    rw [g10, g11]; intro e
    have := congrArg BitVec.toNat e
    rw [ix_ip hpre (by omega), ix_ip hpre (by omega)] at this
    omega
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', h10'', hpc'', hcs, hfk, hik⟩ := callE_post hpre hcom' E1 E0 hpost
  all_goals have hsl'' := slots_frame hfk (by simp [S4.slots, s4MI, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl'
  all_goals have hk'' := qRegsSaved hcs (by simp [S4.regs]) hR
  · rw [hpc'', g1]; decide
  · exact s4F_of (ph := .i2) (vars13 x) (vars13_tail x) hpre (by rw [hpc'', g1]; decide) hcom'' hlv hip hsl''
      ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs'.keep hik, cache_frame hfk (cache_frame hk hch), hri, hix, hmi, h10, h11,
        h10''⟩ hk''
  · have h208 : sN4 208 m mh = ye m x := s4sN hsl (by simp [S4.slots]) (by omega)
    have h208' : sN4 208 m m'' = ye m x := s4sN hsl'' (by simp [S4.slots]) (by omega)
    have hk3 := hk''
    simp only [S4.regs, RegsAre] at hk3
    obtain ⟨q9, -, -, -, -, -, q23, -, q25, -⟩ := hk3
    simp only [S4.bud, bF9, W4.bI0_keep2 hsl hsl'', h208, h208']
    unfold rN4
    rw [q9, q23, q25, r9, r23, r25]
    simp only [ltC, AeLessThan.bound]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7584_1 : LeafGoal B9057.plan B9057.plan.cuts[367]! (B9057.plan.leaves addr% B9057 + 0x7584)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hix, hmi, h10, h11, hres⟩ := hP
  obtain ⟨hb2a, hb2b⟩ := hb2 hmi.1
  have h11' : x 11 < ye m x - (yla m x + yll m x) := by rw [s4_len_rowsAt] at h11; exact h11
  have hlt := res_ne hres (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  refine ⟨by simp, by simp only [S4.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hcom' := (lvStepF hpre hcom hm' hso ⟨rfl, rfl, rfl, rfl⟩).1
  have hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := fun j _ => hall _
  have hsl' := slots_frame hk (by simp [S4.slots, s4MI, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' G := hs.keep fun _ _ _ _ => hall _
  have hR : RegsAre m' (S4.regs m x .i3) := by
    simp only [S4.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 9).trans r9, (Rotate.reg_at hm' 18).trans r18, (Rotate.reg_at hm' 19).trans r19,
      (Rotate.reg_at hm' 20).trans r20, (Rotate.reg_at hm' 21).trans r21, (Rotate.reg_at hm' 22).trans r22,
      (Rotate.reg_at hm' 23).trans r23, (Rotate.reg_at hm' 24).trans r24, (Rotate.reg_at hm' 25).trans r25,
      (Rotate.reg_at hm' 26).trans r26, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  have g1 : m'.reg 1 = w addr% B9057 + 0x759c := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (yla m x + x 10 + x 11)) := (Rotate.reg_at hm' 10).trans r21
  have g11 : m'.reg 11 = ptr m + w (cfg.E * (yla m x + yll m x + x 11)) := (Rotate.reg_at hm' 11).trans r22
  exit_intro
  all_goals dsimp only
  · exact he
  · exact W4.swap_pre_ne hpre hcom' hs' (by omega) (by omega) (by omega) g10 g11
      (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', hS'', hpc'', hcs, hkeep⟩ :=
    W4.swap_post_ne hpre hcom' hs' (by omega) (by omega) (by omega) g10 g11 hpost
  all_goals have hfk := W4.swap_frame_keep hpre hkeep
  all_goals have hsl'' := slots_frame hfk (by simp [S4.slots, s4MI, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl'
  all_goals have hk'' := qRegsSaved hcs (by simp [S4.regs]) hR
  · rw [hpc'', g1]; decide
  · exact s4F_of (ph := .i3) (vars13 x) (vars13_tail x) hpre (by rw [hpc'', g1]; decide) hcom'' hlv hip hsl''
      ⟨G1, Gp, Chr, Gr, Ch, _, hctx, W4.slice_xchB hS'', cache_frame hfk (cache_frame hk hch), hri, hix,
        G, hmi, h10, h11, hlt, rfl⟩ hk''
  · have h208 : sN4 208 m mh = ye m x := s4sN hsl (by simp [S4.slots]) (by omega)
    have h208' : sN4 208 m m'' = ye m x := s4sN hsl'' (by simp [S4.slots]) (by omega)
    have hk3 := hk''
    simp only [S4.regs, RegsAre] at hk3
    obtain ⟨q9, -, -, -, -, -, q23, -, q25, -⟩ := hk3
    simp only [S4.bud, bF9, W4.bI0_keep2 hsl hsl'', h208, h208']
    unfold rN4
    rw [q9, q23, q25, r9, r23, r25]
    simp only [swapC, MemSwap.C9080.bound]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_7584_0 : LeafGoal B9057.plan B9057.plan.cuts[367]! (B9057.plan.leaves addr% B9057 + 0x7584)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := s4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  have hr' := hr
  simp only [S4.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hix, hmi, h10, h11, hres⟩ := hP
  obtain ⟨hb2a, hb2b⟩ := hb2 hmi.1
  have h11' : x 11 < ye m x - (yla m x + yll m x) := by rw [s4_len_rowsAt] at h11; exact h11
  have hge := res_eq hres (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  refine ⟨by simp, by simp only [S4.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hcom' := (lvStepF hpre hcom hm' hso ⟨rfl, rfl, rfl, rfl⟩).1
  have hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := fun j _ => hall _
  have hsl' := slots_frame hk (by simp [S4.slots, s4MI, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' G := hs.keep fun _ _ _ _ => hall _
  have hR : RegsAre m' (S4.regs m x .i4) := by
    simp only [S4.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 9).trans r9, (Rotate.reg_at hm' 18).trans r18, (Rotate.reg_at hm' 19).trans r19,
      (Rotate.reg_at hm' 20).trans r20, (Rotate.reg_at hm' 21).trans r21, (Rotate.reg_at hm' 22).trans r22,
      (Rotate.reg_at hm' 23).trans r23, (Rotate.reg_at hm' 24).trans r24, (Rotate.reg_at hm' 25).trans r25,
      (Rotate.reg_at hm' 26).trans r26, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  have g1 : m'.reg 1 = w addr% B9057 + 0x75c4 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (yla m x + x 10 + x 11)) := (Rotate.reg_at hm' 10).trans r21
  have g11 : m'.reg 11 = ptr m + w (cfg.E * (yb2s m x + x 10)) := (Rotate.reg_at hm' 11).trans r20
  exit_intro
  all_goals dsimp only
  · exact he
  · exact W4.swap_pre_ne hpre hcom' hs' (by omega) (by omega) (by omega) g10 g11
      (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', hS'', hpc'', hcs, hkeep⟩ :=
    W4.swap_post_ne hpre hcom' hs' (by omega) (by omega) (by omega) g10 g11 hpost
  all_goals have hfk := W4.swap_frame_keep hpre hkeep
  all_goals have hsl'' := slots_frame hfk (by simp [S4.slots, s4MI, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl'
  all_goals have hk'' := qRegsSaved hcs (by simp [S4.regs]) hR
  · rw [hpc'', g1]; decide
  · exact s4F_of (ph := .i4) (vars13 x) (vars13_tail x) hpre (by rw [hpc'', g1]; decide) hcom'' hlv hip hsl''
      ⟨G1, Gp, Chr, Gr, Ch, _, hctx, W4.slice_xchB hS'', cache_frame hfk (cache_frame hk hch), hri, hix,
        G, hmi, h10, h11, hge, rfl⟩ hk''
  · have h208 : sN4 208 m mh = ye m x := s4sN hsl (by simp [S4.slots]) (by omega)
    have h208' : sN4 208 m m'' = ye m x := s4sN hsl'' (by simp [S4.slots]) (by omega)
    have hk3 := hk''
    simp only [S4.regs, RegsAre] at hk3
    obtain ⟨q9, -, -, -, -, -, q23, -, q25, -⟩ := hk3
    simp only [S4.bud, bF9, W4.bI0_keep2 hsl hsl'', h208, h208']
    unfold rN4
    rw [q9, q23, q25, r9, r23, r25]
    simp only [swapC, MemSwap.C9080.bound]
    omega

end ZesuExec.Fn.SortBlock.C9057
