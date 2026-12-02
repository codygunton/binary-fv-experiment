import ZesuExec.Fn.SortBlock.C9057.Vc

/-!
# `sort.block.block__anon_9057`: lemmas for the short input's cut lemmas and leaves

* addresses: `frame_low` (the frame is `low + 448`), `sub_w`, `itemN`, `elem_in`;
* the comparator (`AeLessThan`, its 208-byte frame at `low + 240`): `key_at`, `call_pre`,
  `call_post` (as `C10553/Lemmas.lean` with the key at offset 4);
* `mem.swap` (`MemSwap.C9080`, its 80-byte frame below `sp`): `swap_pre` (its `Pre` on elements
  `i`, `i + 1` with `sp = low + d`), `swap_slice` (after it the items are `rev i 2 G`),
  `common_call_items` (as `C10553/PwLeaves3.lean`), `swap_post` (after a call in the body:
  `Common`, the items `rev i 2 G`, the callee-saved registers);
* the epilogue state `SE`: `stepE` (a run from `SE` that stores nothing keeps memory),
  `regs_of_ret` (a leaf state passing `retRegsB` has the entry's callee-saved registers);
* the model (`G1`, `G2`, the sorted permutations `sp_*`) and `res_ne`/`res_eq`, copied from
  `C10553/Lemmas.lean` (they are stated over the copy's `cfg`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy lexLt)
open ZesuExec.Fn.Rotate (SliceIs rev)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

theorem cfgE : cfg.E = 24 := rfl
theorem cfg_fs : cfg.fs = 13104 := rfl
theorem cfg_stack : cfg.stack = 13552 := rfl

/-! ## Addresses -/

theorem sub_w (p : Word) {a b : Nat} (hb : b ≤ a) : p + w a - w b = p + w (a - b) := by
  rw [show a = (a - b) + b by omega, ← add_w_add, BitVec.add_sub_cancel, Nat.add_sub_cancel]

section
variable {m mh : Machine}

theorem frame_low (h : Pre cfg m) : frame cfg m = low cfg m + w 448 := by
  have := frame_eq_low h (j := 0) (by decide)
  simpa [cfg_fs, cfg_stack] using this

theorem lowN (h : Pre cfg m) {j : Nat} (hj : j ≤ cfg.stack) :
    (low cfg m + w j).toNat = (low cfg m).toNat + j := by
  obtain ⟨hl, -, hlo, hhi, -⟩ := pre_stack h
  exact toNat_add_ofNat (by unfold Layout.ramHi at hhi; omega)

theorem itemN (h : Pre cfg m) {e j : Nat} (he : e < len m) (hj : j ≤ cfg.E) :
    (ptr m + w (cfg.E * e + j)).toNat = (ptr m).toNat + (cfg.E * e + j) := by
  have := pre_hfit h
  have : cfg.E * e + j ≤ cfg.E * len m := by simp only [cfgE] at *; omega
  exact toNat_add_ofNat (by omega)

theorem itemN0 (h : Pre cfg m) {e : Nat} (he : e < len m) :
    (ptr m + w (cfg.E * e)).toNat = (ptr m).toNat + cfg.E * e := by
  simpa using itemN h he (j := 0) (by decide)

/-- An address in element `i` is in the items. -/
theorem elem_in (h : Pre cfg m) {i : Nat} (hi : i < len m) {a : Word}
    (ha : InRange (ptr m + w (cfg.E * i)) 24 a) : InRange (ptr m) (cfg.E * len m) a := by
  have := itemN0 h hi
  have : cfg.E * i + 24 ≤ cfg.E * len m := by simp only [cfgE] at *; omega
  unfold InRange at *; omega

/-- The stack, `low` to the entry `sp`, against the items. -/
theorem items_stack (h : Pre cfg m) :
    (ptr m).toNat + cfg.E * len m ≤ (low cfg m).toNat ∨
      (low cfg m).toNat + cfg.stack ≤ (ptr m).toNat := h.2.2.2.2.2.2.1

/-! ## The comparator -/

theorem key_at {n : Nat} {p : Word} {G : Nat → Nat → Byte} (hs : SliceIs cfg.E n p mh G) {e : Nat}
    (he : e < n) : AeLessThan.keyAt mh (p + w (cfg.E * e)) = cfg.key (row cfg.E G e) := by
  apply List.ext_getElem
  · simp [AeLessThan.keyAt, cfg, AeLessThan.key, row, AeLessThan.klen, AeLessThan.off]
  · intro j h1 h2
    simp only [AeLessThan.keyAt, List.getElem_map, List.getElem_range] at h1 ⊢
    simp only [AeLessThan.klen, List.length_map, List.length_range] at h1
    rw [show (p + w (cfg.E * e) + AeLessThan.w (AeLessThan.off + j)) = p + w (cfg.E * e + (4 + j))
      from add_w_add _ _ _, hs e he (4 + j) (by simp [cfg]; omega)]
    simp [cfg, AeLessThan.key, row, AeLessThan.off]

theorem field_ok (h : Pre cfg m) {G : Nat → Nat → Byte} (hs : SliceIs cfg.E (len m) (ptr m) mh G)
    {e : Nat} (he : e < len m) : AeLessThan.FieldOk mh (ptr m + w (cfg.E * e)) := by
  have hram := pre_ram h
  have hlt : cfg.E * e + 24 ≤ cfg.E * len m := by simp only [cfgE] at *; omega
  refine ⟨?_, fun j hj => ?_⟩
  · rw [add_w_add, itemN h he (by simp [AeLessThan.off, cfgE])]
    simp only [Machine.readable, Machine.inRange, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    right
    simp only [AeLessThan.off, AeLessThan.klen] at *; omega
  · rw [add_w_add, add_w_add]
    exact slice_some hs (by simp only [AeLessThan.off, AeLessThan.klen] at *; omega)

/-- The comparator's frame: `208` bytes at `low + 240`. -/
theorem lt_frame (h : Pre cfg m) (hc : Common cfg m mh) :
    AeLessThan.frame mh = low cfg m + w 240 := by
  unfold AeLessThan.frame; rw [hc.2.1, frame_low h, sub_w _ (by decide)]; rfl

/-- The comparator's `Pre` at a call on elements `e1` (`a0`) and `e0` (`a1`). -/
theorem call_pre (h : Pre cfg m) (hc : Common cfg m mh) {G : Nat → Nat → Byte}
    (hs : SliceIs cfg.E (len m) (ptr m) mh G) {e1 e0 : Nat} (h1 : e1 < len m) (h0 : e0 < len m)
    (hne : e1 ≠ e0) (ha0 : mh.reg 10 = ptr m + w (cfg.E * e1))
    (ha1 : mh.reg 11 = ptr m + w (cfg.E * e0)) (hra : RetAligned mh) : AeLessThan.PreAt imageC mh ∧ Ctx := by
  refine ⟨?_, h.ctx⟩
  have hfr := lt_frame h hc
  obtain ⟨hl, hf, hlo, hhi, hal⟩ := pre_stack h
  have hsp : mh.reg 2 = low cfg m + w 448 := hc.2.1.trans (frame_low h)
  have hsN := lowN h (j := 448) (by decide)
  have hfN := lowN h (j := 240) (by decide)
  have hd := items_stack h
  have t1 := itemN h h1 (j := AeLessThan.off) (by decide)
  have t0 := itemN h h0 (j := AeLessThan.off) (by decide)
  have hsep : cfg.E * e1 + 20 ≤ cfg.E * e0 ∨ cfg.E * e0 + 20 ≤ cfg.E * e1 := by
    simp only [cfgE]; omega
  have hE1 : cfg.E * e1 + 24 ≤ cfg.E * len m := by simp only [cfgE] at *; omega
  have hE0 : cfg.E * e0 + 24 ≤ cfg.E * len m := by simp only [cfgE] at *; omega
  rw [cfg_stack] at hl hlo
  have e2 : (mh.reg 2).toNat = (low cfg m).toNat + 448 := by rw [hsp, hsN]
  refine ⟨hc.1, ⟨?_, ?_, ?_, fun j hj => ?_⟩, hra, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Layout.ramLo, Layout.ramHi, AeLessThan.fs] at hlo hhi ⊢; omega
  · simp only [Layout.ramLo, Layout.ramHi, AeLessThan.fs] at hlo hhi ⊢; omega
  · simp only [Layout.ramLo, Layout.ramHi, AeLessThan.fs] at hlo hhi ⊢; omega
  · show (mh.mem (AeLessThan.frame mh + w j)).isSome = true
    rw [hfr, add_w_add]
    exact hc.2.2.2.2.1 _ (by simp only [AeLessThan.fs] at hj; simp only [cfg_stack]; omega)
  · rw [ha0]; exact field_ok h hs h1
  · rw [ha1]; exact field_ok h hs h0
  · unfold Disjoint; dsimp only; rw [ha0, ha1, add_w_add, add_w_add, t1, t0]
    simp only [AeLessThan.off, AeLessThan.klen]; omega
  · unfold Disjoint; dsimp only; rw [ha0, hfr, add_w_add, t1, hfN]
    simp only [AeLessThan.off, AeLessThan.klen, AeLessThan.fs, cfg_stack] at *
    omega
  · unfold Disjoint; dsimp only; rw [ha1, hfr, add_w_add, t0, hfN]
    simp only [AeLessThan.off, AeLessThan.klen, AeLessThan.fs, cfg_stack] at *
    omega

/-- After the comparator call on elements `e1` and `e0`: `Common`, the items kept, `a0` the
result, the return address and the callee-saved registers. -/
theorem call_post {m'' : Machine} (h : Pre cfg m) (hc : Common cfg m mh) {G : Nat → Nat → Byte}
    (hs : SliceIs cfg.E (len m) (ptr m) mh G) {e1 e0 : Nat} (h1 : e1 < len m) (h0 : e0 < len m)
    (ha0 : mh.reg 10 = ptr m + w (cfg.E * e1)) (ha1 : mh.reg 11 = ptr m + w (cfg.E * e0))
    (hp : AeLessThan.Post mh m'' ∧ Fn.Preserved mh m'') :
    Common cfg m m'' ∧ SliceIs cfg.E (len m) (ptr m) m'' G ∧
      m''.reg 10 = AeLessThan.res (ltBy cfg.key (row cfg.E G e1) (row cfg.E G e0)) ∧
      m''.pc = (mh.reg 1 &&& ~~~(1 : Word)) ∧ ∀ i ∈ calleeSaved, m''.reg i = mh.reg i := by
  obtain ⟨⟨⟨hpc, hcs⟩, hso, h10⟩, hpr⟩ := hp
  have hfr := lt_frame h hc
  have hfN := lowN h (j := 240) (by decide)
  have hR : ∀ a, InRange (AeLessThan.frame mh) AeLessThan.fs a →
      InRange (low cfg m) (cfg.stack - cfg.fs) a := fun a ha => by
    rw [hfr] at ha; unfold InRange at *; rw [hfN] at ha
    simp only [AeLessThan.fs, cfg_stack, cfg_fs] at *; omega
  have hmono : ∀ a, InRange (low cfg m) (cfg.stack - cfg.fs) a → InRange (low cfg m) cfg.stack a :=
    fun a ha => by unfold InRange at *; omega
  refine ⟨common_call h hc hR hso hpr (hcs 2 (by decide)) (hcs 8 (by decide)),
    hs.keep fun e he o ho => hso _ fun ha =>
      items_not_stack h (in_items h he ho) (hmono _ (hR _ ha)), ?_, hpc, hcs⟩
  rw [h10, ha0, ha1, key_at hs h1, key_at hs h0]; rfl

/-! ## `mem.swap` -/

/-- `mem.swap`'s `Pre` on elements `i` (`a0`) and `i + 1` (`a1`), `sp = low + d`. -/
theorem swap_pre (h : Pre cfg m) (hro : RodataLoaded imageC mh) {G : Nat → Nat → Byte}
    (hs : SliceIs cfg.E (len m) (ptr m) mh G) {i d : Nat} (hi : i + 1 < len m)
    (hsp : mh.reg 2 = low cfg m + w d) (hd : 80 ≤ d) (hd' : d ≤ cfg.stack) (hal : d % 16 = 0)
    (hpres : ∀ j < 80, (mh.mem (low cfg m + w (d - 80 + j))).isSome)
    (ha0 : mh.reg 10 = ptr m + w (cfg.E * i)) (ha1 : mh.reg 11 = ptr m + w (cfg.E * (i + 1)))
    (hra : RetAligned mh) : MemSwap.C9080.PreAt imageC mh ∧ Ctx := by
  refine ⟨?_, h.ctx⟩
  obtain ⟨hl, hf, hlo, hhi, hal'⟩ := pre_stack h
  have hram := pre_ram h
  have hsN := lowN h hd'
  have hfN := lowN h (j := d - 80) (by omega)
  have hd2 := items_stack h
  have t1 := itemN0 h (e := i) (by omega)
  have t0 := itemN0 h hi
  have hE : cfg.E * (i + 1) + 24 ≤ cfg.E * len m := by simp only [cfgE] at *; omega
  have hfr : MemSwap.C9080.frame mh = low cfg m + w (d - 80) := by
    unfold MemSwap.C9080.frame; rw [hsp]; exact sub_w _ hd
  have elemOk : ∀ e, e < len m → MemSwap.C9080.ElemOk mh (ptr m + w (cfg.E * e)) := by
    intro e he
    have te := itemN0 h he
    have hE' : cfg.E * e + 24 ≤ cfg.E * len m := by simp only [cfgE] at *; omega
    refine ⟨?_, fun j hj => ?_⟩
    · rw [te]
      simp only [Machine.writable, Machine.inRange, Bool.and_eq_true, decide_eq_true_eq]
      simp only [MemSwap.C9080.E] at *; omega
    · rw [add_w_add]; exact slice_some hs (by simp only [MemSwap.C9080.E] at *; omega)
  rw [cfg_stack] at hl hlo
  have e2 : (mh.reg 2).toNat = (low cfg m).toNat + d := by rw [hsp, hsN]
  refine ⟨hro, ⟨?_, ?_, ?_, fun j hj => ?_⟩, hra, ?_, ?_, .inr ?_, ?_, ?_⟩
  · simp only [Layout.ramLo, Layout.ramHi, cfg_stack, MemSwap.C9080.fs] at hlo hhi hd' ⊢; omega
  · simp only [Layout.ramLo, Layout.ramHi, cfg_stack, MemSwap.C9080.fs] at hlo hhi hd' ⊢; omega
  · simp only [Layout.ramLo, Layout.ramHi, cfg_stack, MemSwap.C9080.fs] at hlo hhi hd' ⊢; omega
  · show (mh.mem (MemSwap.C9080.frame mh + w j)).isSome = true
    rw [hfr, add_w_add]
    exact hpres j hj
  · rw [ha0]; exact elemOk i (by omega)
  · rw [ha1]; exact elemOk (i + 1) hi
  · unfold Disjoint; dsimp only; rw [ha0, ha1, t1, t0]
    simp only [MemSwap.C9080.E, cfgE]; omega
  · unfold Disjoint; dsimp only; rw [ha0, hfr, t1, hfN]
    simp only [MemSwap.C9080.E, MemSwap.C9080.fs, cfg_stack, cfgE] at *; omega
  · unfold Disjoint; dsimp only; rw [ha1, hfr, t0, hfN]
    simp only [MemSwap.C9080.E, MemSwap.C9080.fs, cfg_stack, cfgE] at *; omega

/-- After `mem.swap` on elements `i` and `i + 1` (its frame off the items): the items with the
pair swapped. -/
theorem swap_slice {m'' : Machine} (h : Pre cfg m) {G : Nat → Nat → Byte}
    (hs : SliceIs cfg.E (len m) (ptr m) mh G) {i : Nat} (hi : i + 1 < len m)
    (ha0 : mh.reg 10 = ptr m + w (cfg.E * i)) (ha1 : mh.reg 11 = ptr m + w (cfg.E * (i + 1)))
    (hfr : ∀ a, InRange (MemSwap.C9080.frame mh) MemSwap.C9080.fs a → InRange (low cfg m) cfg.stack a)
    (hp : MemSwap.C9080.Post mh m'') : SliceIs cfg.E (len m) (ptr m) m'' (rev i 2 G) := by
  obtain ⟨-, hso, hsw⟩ := hp
  intro e he o ho
  have t1 := itemN0 h (e := i) (by omega)
  have t0 := itemN0 h hi
  have te := itemN h he (j := o) (by omega)
  by_cases e1 : e = i
  · subst e1
    have := (hsw o (by simpa [cfgE] using ho)).1
    rw [ha0, ha1, add_w_add, add_w_add] at this
    rw [this, hs _ hi o ho]
    simp [rev]
  · by_cases e2 : e = i + 1
    · subst e2
      have := (hsw o (by simpa [cfgE] using ho)).2
      rw [ha0, ha1, add_w_add, add_w_add] at this
      rw [this, hs _ (by omega) o ho]
      simp [rev]
    · have hr : rev i 2 G e o = G e o := by
        unfold rev; rw [if_neg (by omega)]
      rw [hr]
      rw [hso _ (fun hw => ?_)]
      · exact hs e he o ho
      · rcases hw with hw | hw | hw
        · rw [ha0] at hw; unfold InRange at hw; rw [t1, te] at hw
          simp only [MemSwap.C9080.E, cfgE] at *
          rcases Nat.lt_or_ge e i with hlt | hge
          · have : 24 * e + 24 ≤ 24 * i := by omega
            omega
          · have : 24 * (i + 1) ≤ 24 * e := by omega
            omega
        · rw [ha1] at hw; unfold InRange at hw; rw [t0, te] at hw
          simp only [MemSwap.C9080.E, cfgE] at *
          rcases Nat.lt_or_ge e (i + 1) with hlt | hge
          · have : 24 * e + 24 ≤ 24 * (i + 1) := by omega
            omega
          · have : 24 * (i + 2) ≤ 24 * e := by omega
            omega
        · exact items_not_stack h (in_items h he ho) (hfr _ hw)

end

section
variable {c : Cfg} {m mh m' : Machine}

theorem common_call_items (h : Pre c m) (hc : Common c m mh) {R : Word → Prop}
    (hR : ∀ a, R a → InRange (low c m) (c.stack - c.fs) a)
    (hso : SameOutside (fun a => InRange (ptr m) (c.E * len m) a ∨ R a) mh m') (hpr : Fn.Preserved mh m')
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

section
variable {m mh : Machine}

/-- A `mem.swap` call in the body on elements `i` and `i + 1`: its `Pre`. -/
theorem swap_pre_body (h : Pre cfg m) (hc : Common cfg m mh) {G : Nat → Nat → Byte}
    (hs : SliceIs cfg.E (len m) (ptr m) mh G) {i : Nat} (hi : i + 1 < len m)
    (ha0 : mh.reg 10 = ptr m + w (cfg.E * i)) (ha1 : mh.reg 11 = ptr m + w (cfg.E * (i + 1)))
    (hra : RetAligned mh) : MemSwap.C9080.PreAt imageC mh ∧ Ctx :=
  swap_pre h hc.1 hs hi (hc.2.1.trans (frame_low h)) (by decide) (by decide) (by decide)
    (fun j hj => hc.2.2.2.2.1 _ (by simp [cfg_stack]; omega)) ha0 ha1 hra

/-- After a `mem.swap` call in the body on elements `i` and `i + 1`: `Common`, the items with the
pair swapped, the return address and the callee-saved registers. -/
theorem swap_post {m'' : Machine} (h : Pre cfg m) (hc : Common cfg m mh) {G : Nat → Nat → Byte}
    (hs : SliceIs cfg.E (len m) (ptr m) mh G) {i : Nat} (hi : i + 1 < len m)
    (ha0 : mh.reg 10 = ptr m + w (cfg.E * i)) (ha1 : mh.reg 11 = ptr m + w (cfg.E * (i + 1)))
    (hp : MemSwap.C9080.Post mh m'' ∧ Fn.Preserved mh m'') :
    Common cfg m m'' ∧ SliceIs cfg.E (len m) (ptr m) m'' (rev i 2 G) ∧
      m''.pc = (mh.reg 1 &&& ~~~(1 : Word)) ∧ ∀ r ∈ calleeSaved, m''.reg r = mh.reg r := by
  obtain ⟨hpost, hpr⟩ := hp
  have ⟨⟨hpc, hcs⟩, hso, _⟩ := hpost
  have hfr : MemSwap.C9080.frame mh = low cfg m + w 368 := by
    unfold MemSwap.C9080.frame; rw [hc.2.1, frame_low h, sub_w _ (by decide)]; rfl
  have hfN := lowN h (j := 368) (by decide)
  have hR : ∀ a, InRange (MemSwap.C9080.frame mh) MemSwap.C9080.fs a →
      InRange (low cfg m) (cfg.stack - cfg.fs) a := fun a ha => by
    rw [hfr] at ha; unfold InRange at *; rw [hfN] at ha
    simp only [MemSwap.C9080.fs, cfg_stack, cfg_fs] at *; omega
  refine ⟨common_call_items h hc hR (fun a ha => hso a fun hw => ha ?_) hpr
    (hcs 2 (by decide)) (hcs 8 (by decide)),
    swap_slice h hs hi ha0 ha1 (fun a ha => by
      have := hR a ha; unfold InRange at *; omega) hpost, hpc, hcs⟩
  rcases hw with hw | hw | hw
  · rw [ha0] at hw; exact .inl (elem_in h (by omega) hw)
  · rw [ha1] at hw; exact .inl (elem_in h hi hw)
  · exact .inr hw

end

/-! ## The epilogue state -/

section
variable {m mh m' : Machine} {lS : SState}

/-- A run from `SE` that stores nothing (its memory list is `SE`'s known words): memory kept. -/
theorem stepE_mem (h : Pre cfg m) (hc : Common cfg m mh) (hm : Match (envE cfg m mh) lS m')
    (hso : SameOutside (InWritable (envE cfg m mh) (SE cfg)) mh m')
    (hmem : lS.mem = (SE cfg).mem) (hr : lS.regions.length = 1) : ∀ a, m'.mem a = mh.mem a := by
  have hmE := (cutE_facts h hc).2
  intro a
  by_cases hw : InWritable (envE cfg m mh) (SE cfg) a
  · obtain ⟨r, R, j, hR, -, hj, rfl⟩ := hw
    have hr0 : r = 0 := by
      rcases Nat.lt_or_ge r 1 with hc | hc
      · omega
      · simp [SE, entryState, List.getElem?_eq_none (show [frameR cfg].length ≤ r by simp; omega)] at hR
    subst hr0
    rw [hm.mem 0 j (by omega) hj, hmE.mem 0 j (by simp [SE, entryState]) hj, hmem]
  · exact hso a hw

/-- A leaf state passing `retRegsB` (`sp` and the saved registers restored) has the entry's
callee-saved registers. -/
theorem regs_of_ret (hm : Match (envE cfg m mh) lS m') (hregs : retRegsB cfg lS = true) :
    ∀ i ∈ calleeSaved, m'.reg i = m.reg i := by
  have hv : ∀ i, 32 ≤ i → (envE cfg m mh).vars i = m.reg (Fin.ofNat 32 (i - 32)) := by
    intro i hi; simp [envE, Env.setVars, hi]
  simp only [retRegsB, Bool.and_eq_true, beq_iff_eq] at hregs
  obtain ⟨hsp', hcs⟩ := hregs
  intro i hi
  have := List.all_eq_true.mp hcs i hi
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at this
  rw [← hm.regs i]
  have e : Fin.ofNat 32 i.val = i := Fin.ext (by simp [Fin.ofNat])
  rcases this with h2' | ⟨-, he⟩
  · have : i = 2 := Fin.ext h2'
    subst this
    show Sym.eval _ (lS.reg 2) = _
    rw [hsp']
    simp only [Sym.eval_ptr, envE, Env.setVars, entryEnv, Env.base, List.getD_cons_zero]
    unfold frame; exact ofInt_cancel _ _
  · rw [he, Sym.eval_var, hv _ (by omega), show 32 + i.val - 32 = i.val by omega, e]

end

/-! ## The tail call -/

/-- The tail call `swap(0, 1)` after the epilogue (from `SE`, nothing stored): `mem.swap`'s `Pre`
holds, and its return is the sort's `Post` when the swapped items are a sorted permutation. -/
theorem tail_post {m mh m' : Machine} {lS : SState} (h : Pre cfg m) (hc : Common cfg m mh)
    {G : Nat → Nat → Byte} (hs : SliceIs cfg.E (len m) (ptr m) mh G) (hn : 2 ≤ len m)
    (hm : Match (envE cfg m mh) lS m') (hmem : ∀ a, m'.mem a = mh.mem a)
    (hregs : retRegsB cfg lS = true) (h1 : m'.reg 1 = m.reg 1)
    (ha0 : m'.reg 10 = ptr m + w (cfg.E * 0)) (ha1 : m'.reg 11 = ptr m + w (cfg.E * (0 + 1)))
    (hsp : SortedPerm cfg.key (rows cfg.E (G0 cfg m) (len m)) (rows cfg.E (rev 0 2 G) (len m))) :
    (MemSwap.C9080.PreAt imageC m' ∧ Ctx) ∧
      ∀ m'', MemSwap.C9080.Post m' m'' ∧ Fn.Preserved m' m'' → Post cfg m m'' := by
  have hcs := regs_of_ret hm hregs
  have hs' : SliceIs cfg.E (len m) (ptr m) m' G := hs.keep fun e _ o _ => hmem _
  have hlow : m'.reg 2 = low cfg m + w 13552 := by
    rw [hcs 2 (by decide)]; unfold low; rw [cfg_stack]; exact (BitVec.sub_add_cancel _ _).symm
  have hfN := lowN h (j := 13472) (by decide)
  have hfr : MemSwap.C9080.frame m' = low cfg m + w 13472 := by
    unfold MemSwap.C9080.frame; rw [hlow, sub_w _ (by decide)]; rfl
  have hfrS : ∀ a, InRange (MemSwap.C9080.frame m') MemSwap.C9080.fs a →
      InRange (low cfg m) cfg.stack a := fun a ha => by
    rw [hfr] at ha; unfold InRange at *; rw [hfN] at ha
    simp only [MemSwap.C9080.fs, cfg_stack] at *; omega
  have hra : RetAligned m' := by unfold RetAligned; rw [h1]; exact h.2.2.1
  refine ⟨swap_pre h (fun a b hb => by rw [hmem]; exact hc.1 a b hb) hs' (i := 0) hn hlow
    (by decide) (by decide) (by decide)
    (fun j hj => by rw [hmem]; exact hc.2.2.2.2.1 _ (by simp [cfg_stack]; omega)) ha0 ha1 hra,
    fun m'' ⟨hpost, _⟩ => ?_⟩
  have hsl := swap_slice h hs' hn ha0 ha1 hfrS hpost
  obtain ⟨⟨hpc, hcs'⟩, hso, -⟩ := hpost
  refine ⟨⟨by rw [hpc, h1], fun i hi => (hcs' i hi).trans (hcs i hi)⟩, fun a ha => ?_, ?_⟩
  · rw [hso a fun hw => ha ?_, hmem]
    · exact hc.2.2.2.2.2.1 a ha
    rcases hw with hw | hw | hw
    · rw [ha0] at hw; exact .inl (elem_in h (by omega) hw)
    · rw [ha1] at hw; exact .inl (elem_in h hn hw)
    · exact .inr (.inl (hfrS _ hw))
  · rw [elems_of_slice cfg (Rotate.slice_bytesOf h.2.2.2.2.2.1), elems_of_slice cfg hsl]
    exact hsp

/-! ## The model -/

section
variable (G : Nat → Nat → Byte)

theorem rows2 : rows cfg.E G 2 = [row cfg.E G 0, row cfg.E G 1] := rfl
theorem rows3 : rows cfg.E G 3 = [row cfg.E G 0, row cfg.E G 1, row cfg.E G 2] := rfl

theorem row_rev0_0 : row cfg.E (rev 0 2 G) 0 = row cfg.E G 1 := by simp [row, rev]
theorem row_rev0_1 : row cfg.E (rev 0 2 G) 1 = row cfg.E G 0 := by simp [row, rev]
theorem row_rev0_2 : row cfg.E (rev 0 2 G) 2 = row cfg.E G 2 := by simp [row, rev]
theorem row_rev1_0 : row cfg.E (rev 1 2 G) 0 = row cfg.E G 0 := by simp [row, rev]
theorem row_rev1_1 : row cfg.E (rev 1 2 G) 1 = row cfg.E G 2 := by simp [row, rev]
theorem row_rev1_2 : row cfg.E (rev 1 2 G) 2 = row cfg.E G 1 := by simp [row, rev]

theorem lt_0 : lt G 0 = ltBy cfg.key (row cfg.E G 1) (row cfg.E G 0) := rfl
theorem lt_1 : lt G 1 = ltBy cfg.key (row cfg.E G 2) (row cfg.E G 1) := rfl

end

section
variable {m : Machine}

theorem sp_short (hn : len m ≤ 1) :
    SortedPerm cfg.key (rows cfg.E (G0 cfg m) (len m)) (rows cfg.E (G0 cfg m) (len m)) := by
  rcases (show len m = 0 ∨ len m = 1 by omega) with h | h <;> rw [h]
  · exact sortedPerm_nil
  · exact sortedPerm_one _

theorem sp2_keep (h : lt (G0 cfg m) 0 = false) :
    SortedPerm cfg.key (rows cfg.E (G0 cfg m) 2) (rows cfg.E (G0 cfg m) 2) := by
  have := sortedPerm_two (key := cfg.key) (row cfg.E (G0 cfg m) 0) (row cfg.E (G0 cfg m) 1)
  rw [lt_0] at h
  simpa [rows2, h] using this

theorem sp2_swap (h : lt (G0 cfg m) 0 = true) :
    SortedPerm cfg.key (rows cfg.E (G0 cfg m) 2) (rows cfg.E (rev 0 2 (G0 cfg m)) 2) := by
  have := sortedPerm_two (key := cfg.key) (row cfg.E (G0 cfg m) 0) (row cfg.E (G0 cfg m) 1)
  rw [lt_0] at h
  simpa [rows2, row_rev0_0, row_rev0_1, h] using this

theorem sp3_a (h : lt (G1 m) 1 = false) :
    SortedPerm cfg.key (rows cfg.E (G0 cfg m) 3) (rows cfg.E (G1 m) 3) := by
  have hs := sortedPerm_three (key := cfg.key) (row cfg.E (G0 cfg m) 0) (row cfg.E (G0 cfg m) 1)
    (row cfg.E (G0 cfg m) 2)
  rw [rows3, rows3]
  rw [lt_1] at h
  unfold G1 at h ⊢
  by_cases h0 : lt (G0 cfg m) 0 = true
  · rw [if_pos h0] at h ⊢
    rw [row_rev0_2, row_rev0_1] at h
    rw [row_rev0_0, row_rev0_1, row_rev0_2]
    rw [lt_0] at h0
    simpa [ins3, h0, h] using hs
  · rw [if_neg h0] at h ⊢
    rw [lt_0] at h0
    simpa [ins3, h0, h] using hs

theorem sp3_b (h1 : lt (G1 m) 1 = true) (h2 : lt (G2 m) 0 = false) :
    SortedPerm cfg.key (rows cfg.E (G0 cfg m) 3) (rows cfg.E (G2 m) 3) := by
  have hs := sortedPerm_three (key := cfg.key) (row cfg.E (G0 cfg m) 0) (row cfg.E (G0 cfg m) 1)
    (row cfg.E (G0 cfg m) 2)
  rw [rows3, rows3]
  have hG2 : G2 m = rev 1 2 (G1 m) := by unfold G2; rw [if_pos h1]
  rw [hG2] at h2 ⊢
  rw [lt_1] at h1; rw [lt_0] at h2
  rw [row_rev1_1, row_rev1_0] at h2
  rw [row_rev1_0, row_rev1_1, row_rev1_2]
  unfold G1 at h1 h2 ⊢
  by_cases h0 : lt (G0 cfg m) 0 = true
  · rw [if_pos h0] at h1 h2 ⊢
    rw [row_rev0_2, row_rev0_1] at h1
    rw [row_rev0_2, row_rev0_0] at h2
    rw [row_rev0_0, row_rev0_1, row_rev0_2]
    rw [lt_0] at h0
    simpa [ins3, h0, h1, h2] using hs
  · rw [if_neg h0] at h1 h2 ⊢
    rw [lt_0] at h0
    simpa [ins3, h0, h1, h2] using hs

theorem sp3_c (h1 : lt (G1 m) 1 = true) (h2 : lt (G2 m) 0 = true) :
    SortedPerm cfg.key (rows cfg.E (G0 cfg m) 3) (rows cfg.E (rev 0 2 (G2 m)) 3) := by
  have hs := sortedPerm_three (key := cfg.key) (row cfg.E (G0 cfg m) 0) (row cfg.E (G0 cfg m) 1)
    (row cfg.E (G0 cfg m) 2)
  rw [rows3, rows3, row_rev0_0, row_rev0_1, row_rev0_2]
  have hG2 : G2 m = rev 1 2 (G1 m) := by unfold G2; rw [if_pos h1]
  rw [hG2] at h2 ⊢
  rw [lt_1] at h1; rw [lt_0] at h2
  rw [row_rev1_1, row_rev1_0] at h2
  rw [row_rev1_0, row_rev1_1, row_rev1_2]
  unfold G1 at h1 h2 ⊢
  by_cases h0 : lt (G0 cfg m) 0 = true
  · rw [if_pos h0] at h1 h2 ⊢
    rw [row_rev0_2, row_rev0_1] at h1
    rw [row_rev0_2, row_rev0_0] at h2
    rw [row_rev0_0, row_rev0_1, row_rev0_2]
    rw [lt_0] at h0
    simpa [ins3, h0, h1, h2] using hs
  · rw [if_neg h0] at h1 h2 ⊢
    rw [lt_0] at h0
    simpa [ins3, h0, h1, h2] using hs

/-- After the first conditional swap, element 1 is not below element 0. -/
theorem lt_G1_0 : lt (G1 m) 0 = false := by
  unfold G1
  by_cases h0 : lt (G0 cfg m) 0 = true
  · rw [if_pos h0, lt_0, row_rev0_1, row_rev0_0]
    rw [lt_0] at h0
    exact MergeInPlace.leBy_of_lt h0
  · rw [if_neg h0]; simpa using h0

/-- The epilogue after the last comparison of three found no swap. -/
theorem sp3_keep2 (h2 : lt (G2 m) 0 = false) :
    SortedPerm cfg.key (rows cfg.E (G0 cfg m) 3) (rows cfg.E (G2 m) 3) := by
  by_cases h1 : lt (G1 m) 1 = true
  · exact sp3_b h1 h2
  · have hG2 : G2 m = G1 m := by unfold G2; rw [if_neg h1]
    rw [hG2]; exact sp3_a (by simpa using h1)

/-- The return of the tail-called last swap of three. -/
theorem sp3_swap2 (h2 : lt (G2 m) 0 = true) :
    SortedPerm cfg.key (rows cfg.E (G0 cfg m) 3) (rows cfg.E (rev 0 2 (G2 m)) 3) := by
  by_cases h1 : lt (G1 m) 1 = true
  · exact sp3_c h1 h2
  · have hG2 : G2 m = G1 m := by unfold G2; rw [if_neg h1]
    rw [hG2, lt_G1_0] at h2; exact absurd h2 (by decide)

end

/-! ## Leaf helpers -/

/-- The comparator's result tested by `andi a0, a0, 1; bnez`. -/
theorem res_ne {b : Bool} {x : Word} (hx : x = AeLessThan.res b) (h : ¬ (x &&& 1#64) = 0#64) :
    b = true := by
  cases b
  · rw [hx] at h; exact absurd (by decide) h
  · rfl

/-- The comparator's result tested by `andi a0, a0, 1; beqz`. -/
theorem res_eq {b : Bool} {x : Word} (hx : x = AeLessThan.res b) (h : (x &&& 1#64) = 0#64) :
    b = false := by
  cases b
  · rfl
  · rw [hx] at h; exact absurd h (by decide)

end ZesuExec.Fn.SortBlock.C9057
