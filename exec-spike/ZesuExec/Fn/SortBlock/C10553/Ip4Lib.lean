import ZesuExec.Fn.SortBlock.C10553.Ip4Cuts
import ZesuExec.Fn.SortBlock.C10553.QwLib

/-!
# `sort.block.block__anon_10553`: the in-place level's last phase, leaf library (S28)

* Sizes: `ip_sizes` (`2 ≤ bs ≤ F ≤ decimal_step < len`, `F < 2^15`), `iE_lt`.
* The frame value `items[bS]` is copied to (`vbase`, `ValIs`): kept by runs from `SF` that write
  only the frame's slots (`val_keepF`), by the comparator (`val_call`); written by `memcpy`
  (`cpy_val`). The comparator on an item and the frame value (`callV_pre`, `callV_post`).
* Runs: `stepWd2` (the insertion sort's byte swap, its two stores in the other order than
  `stepWd`'s), `stepRev` (a reversal byte loop, `Rotate.SI`), `stepPull` (the `pull` loop's head,
  `SPull`), and the frame across runs that write only the items (`frame_keep_items`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Machine
open ZesuExec.Fn.MergeInPlace (ltBy leBy lexLt Sorted Inv)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs rev revAt elem_lt addr_ne)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 4000

/-! ## Sizes -/

section
variable {m : Machine} {g D s : Nat}

/-- The in-place level's sizes. -/
theorem ip_sizes (hpre : Pre cfg m) (hlv : LvOk m g D) (hip : Ip4Ok m g D s) :
    2 ≤ iBs m D g s ∧ iBs m D g s ≤ iF4 m D g s ∧ iF4 m D g s ≤ lS m D g ∧ lS m D g < len m ∧
      iF4 m D g s < 2 ^ 15 ∧ len m < 2 ^ 26 := by
  have hl26 := len_lt hpre
  have hL := lS_bounds hlv
  refine ⟨two_le_ipBuf hip.2 hip.1, ipBuf_le_find, ipFind_le hip.2 hip.1, hL.2,
    ipFind_lt hip.2 hip.1 (by omega), hl26⟩

/-- The first pair's end lies in the items. -/
theorem iE_le' (hlv : LvOk m g D) : iE m D g ≤ len m := iE_le hlv (lv_two_le hlv).1

end

/-! ## The frame value -/

section
variable {m mh m' m'' : Machine}

theorem vbase_add (m : Machine) (o : Nat) : vbase m + w (cfg.E * 0 + o) = frame cfg m + w (54272 + o) := by
  unfold vbase; rw [add_w_add]; simp

/-- The frame value, kept by a run from `SF` that writes only below offset 424. -/
theorem val_keepF {ss : SState} (hm : Match (envF cfg m mh) ss m') (hr : 0 < ss.regions.length)
    (hw : (ss.mem.all fun x => x.r != 0 || decide (x.off + x.n ≤ 424)) = true)
    (hc : Common cfg m mh) (h : Pre cfg m) {G : Nat → Nat → Byte} {e : Nat} (hv : ValIs m mh G e) :
    ValIs m m' G e :=
  hv.keep fun e' he' o ho => by
    obtain rfl : e' = 0 := by omega
    rw [vbase_add]
    exact frame_keep_hi hm hr hw hc h (by omega) (by simp only [cfg_fs, cfgE] at *; omega)

/-- The frame value, kept by a callee that keeps memory off its own frame. -/
theorem val_call (h : Pre cfg m) (hk : ∀ x, ¬ InRange (low cfg m) 208 x → m''.mem x = mh.mem x)
    {G : Nat → Nat → Byte} {e : Nat} (hv : ValIs m mh G e) : ValIs m m'' G e :=
  hv.keep fun e' he' o ho => by
    obtain rfl : e' = 0 := by omega
    rw [vbase_add]
    exact hk _ (frame_off_call h (by simp only [cfg_fs, cfgE] at *; omega))

/-- The frame value, kept by a step that keeps every frame byte. -/
theorem val_keep_frame (hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j))
    {G : Nat → Nat → Byte} {e : Nat} (hv : ValIs m mh G e) : ValIs m m' G e :=
  hv.keep fun e' he' o ho => by
    obtain rfl : e' = 0 := by omega
    rw [vbase_add]; exact hk _ (by simp only [cfg_fs, cfgE] at *; omega)

/-- Frame slots kept by a step that keeps every frame byte. -/
theorem slots_keep_frame (hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) :
    ∀ {L : List (Nat × Word)}, (L.all fun p => decide (p.1 + 8 ≤ 54800)) = true →
      SlotsAre mh (frame cfg m) L → SlotsAre m' (frame cfg m) L
  | [], _, _ => trivial
  | (o, v) :: L, hL, ⟨h1, h2⟩ => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hL
    refine ⟨fun t ht => ?_, slots_keep_frame hk hL.2 h2⟩
    exact (hk (o + t) (by simp only [cfg_fs]; omega)).trans (h1 t ht)

/-- A step that changes memory only in the items keeps every frame byte. -/
theorem frame_keep_items (h : Pre cfg m)
    (hso : ∀ x, ¬ InRange (ptr m) (cfg.E * len m) x → m'.mem x = mh.mem x) :
    ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) :=
  fun j hj => hso _ (fun hi => items_not_frame' h hi hj rfl)
where
  items_not_frame' (h : Pre cfg m) {x : Word} (hi : InRange (ptr m) (cfg.E * len m) x) {j : Nat}
      (hj : j < cfg.fs) (he : x = frame cfg m + w j) : False := by
    subst he
    exact items_not_stack h hi (by
      rw [frame_eq_low h hj]; exact in_stack h (by have := cfg.fs_le; omega))

/-- Some contents of the frame value. -/
theorem val_any (h : Pre cfg m) (hc : Common cfg m mh) :
    ∃ Gv : Nat → Nat → Byte, SliceIs cfg.E 1 (vbase m) mh Gv := by
  refine ⟨fun e o => (mh.mem (vbase m + w (cfg.E * e + o))).getD 0, fun e he o ho => ?_⟩
  obtain rfl : e = 0 := by omega
  have hp : (mh.mem (vbase m + w (cfg.E * 0 + o))).isSome := by
    rw [vbase_add, frame_eq_low h (by simp only [cfg_fs, cfgE] at *; omega)]
    exact hc.2.2.2.2.1 _ (by simp only [cfg_fs, cfg_stack, cfgE] at *; omega)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hp
  simp only [hb, Option.getD_some]

theorem vbase_toNat (h : Pre cfg m) : (vbase m).toNat = (frame cfg m).toNat + 54272 := by
  unfold vbase; exact frame_addr h (by simp [cfg_fs])

/-- `memcpy` of item `e` into the frame value. -/
theorem cpy_val (h : Pre cfg m) (hc : Common cfg m mh) (hp : ziskMemcpy mh = some m'')
    {G : Nat → Nat → Byte} (hI : ItIs m mh G) {e : Nat} (he : e < len m)
    (h10 : mh.reg 10 = vbase m) (h11 : mh.reg 11 = ip m e) (h12 : mh.reg 12 = w 104) :
    Common cfg m m'' ∧ ItIs m m'' G ∧ ValIs m m'' G e ∧
      (∀ {L : List (Nat × Word)}, (L.all fun p => decide (p.1 + 8 ≤ 54272)) = true →
        SlotsAre mh (frame cfg m) L → SlotsAre m'' (frame cfg m) L) ∧
      (∀ r, m''.reg r = mh.reg r) := by
  have hfit := pre_hfit h
  have hv0 := vbase_toNat h
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  obtain ⟨Gv, hV⟩ := val_any h hc
  have hfitI : (ptr m).toNat + 104 * len m < 2 ^ 64 := by simpa [cfgE] using hfit
  have hd := h.2.2.2.2.2.2.1
  unfold Disjoint at hd; simp only at hd
  have hvn : ∀ x, InRange (vbase m) (104 * 1) x → ¬ InRange scratch 8 x := fun x hx =>
    stack_not_scratch h (by unfold InRange at *; simp only [cfg_fs, cfg_stack] at *; omega)
  obtain ⟨hV', hI'⟩ := cpy_slices hp hV hI (d := 0) (s := e) (n := 1)
    (by rw [h10]; simp) (by rw [h11]) (by rw [h12]) (by omega) (by omega)
    (by simp only [cfg_fs] at *; omega) hfitI
    (by simp only [cfg_fs, cfg_stack, cfgE] at *; omega) hvn (items_nscr h)
  have hdst : ∀ x, InRange (mh.reg 10) (mh.reg 12).toNat x →
      ∃ j, 54272 ≤ j ∧ j < cfg.fs ∧ x = frame cfg m + w j ∧ j < 0xd5a8 := by
    intro x hx
    rw [h10, h12] at hx
    unfold InRange at hx
    simp only [w, BitVec.toNat_ofNat] at hx
    refine ⟨x.toNat - (frame cfg m).toNat, by omega, by simp only [cfg_fs]; omega, ?_, by omega⟩
    apply BitVec.eq_of_toNat_eq
    rw [frame_addr h (by simp only [cfg_fs]; omega)]; omega
  refine ⟨common_cpy h hc hp fun x hx => .inr (by
      obtain ⟨j, -, h2, rfl, h4⟩ := hdst x hx
      unfold InRange; rw [frame_addr h h2]; omega), hI',
    hV'.congr fun e' he' o ho => by obtain rfl : e' = 0 := by omega
                                    simp [cpyG],
    fun hL hs => slots_cpy (lo := 54272) h hp (fun x hx => .inr (by
      obtain ⟨j, h1, h2, h3, -⟩ := hdst x hx; exact ⟨j, h1, h2, h3⟩)) hs hL (by simp [cfg_fs]),
    memcpy_reg hp⟩

/-- `memcpy`'s `Pre` for item `e` into the frame value. -/
theorem cpyV_pre (h : Pre cfg m) (hc : Common cfg m mh) {G : Nat → Nat → Byte} (hI : ItIs m mh G)
    {e : Nat} (he : e < len m) (h10 : mh.reg 10 = vbase m) (h11 : mh.reg 11 = ip m e)
    (h12 : mh.reg 12 = w 104) (hra : RetAligned mh) : MemcpyPre mh := by
  have hfit := pre_hfit h
  have hram := pre_ram h
  have hv0 := vbase_toNat h
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  simp only [cfgE] at hfit hram
  have h12' : (mh.reg 12).toNat = 104 := by rw [h12]; rfl
  refine cpy_pre hra hc.2.2.2.2.2.2 fun _ => ?_
  rw [h12']
  have hs := Nat.mul_le_mul_left 104 (show e + 1 ≤ len m by omega)
  have t10 : (mh.reg 10).toNat = (frame cfg m).toNat + 54272 := by rw [h10]; exact hv0
  have t11 : (mh.reg 11).toNat = (ptr m).toNat + 104 * e := by rw [h11]; exact toNat_add_ofNat (by omega)
  refine ⟨⟨by omega, by omega⟩, fun i hi => ?_, ⟨by simp only [cfg_fs, cfg_stack] at *; unfold Layout.ramLo Layout.ramHi at *; omega,
    by simp only [cfg_fs, cfg_stack] at *; unfold Layout.ramLo Layout.ramHi at *; omega⟩, fun i hi => ?_⟩
  · rw [h11, add_w_add]; exact slice_some hI (by rw [cfgE]; omega)
  · rw [h10]; unfold vbase; rw [add_w_add, frame_eq_low h (by simp only [cfg_fs]; omega)]
    exact hc.2.2.2.2.1 _ (by simp only [cfg_fs, cfg_stack] at *; omega)

/-- The comparator's `Pre` on item `e` and the frame value. -/
theorem callV_pre (h : Pre cfg m) (hc : Common cfg m mh) {G : Nat → Nat → Byte} (hI : ItIs m mh G)
    {e : Nat} (he : e < len m) (ha0 : mh.reg 10 = ip m e) (ha1 : mh.reg 11 = vbase m)
    (hra : RetAligned mh) : BaLessThan.PreAt imageC mh ∧ Ctx := by
  refine ⟨?_, h.ctx⟩
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  have hfit := pre_hfit h
  have hdj := h.2.2.2.2.2.2.1
  unfold Disjoint at hdj; simp only at hdj
  have t0 : (ip m e + w 80).toNat = (ptr m).toNat + 104 * e + 80 := by
    rw [add_w_add]; have := field_toNat h he (j := 80) (by decide); rw [cfgE] at this; omega
  have t1 : (vbase m + w 80).toNat = (frame cfg m).toNat + 54272 + 80 := by
    unfold vbase; rw [add_w_add, frame_addr h (by simp only [cfg_fs]; omega)]
  refine call_pre_gen h hc ha0 ha1 t0 t1 (by have := field_ok h hI he; rwa [cfgE] at this)
    (field_ok_frame h hc (by simp only [cfg_fs]; omega)) ?_ ?_ ?_ hra
  all_goals simp only [cfg_fs, cfg_stack, cfgE] at *; omega

theorem in_low_208 {x : Word} (hx : InRange (low cfg m) 208 x) : InRange (low cfg m) cfg.stack x := by
  unfold InRange at *; rw [cfg_stack]; omega

/-- After the comparator on item `e` and the frame value. -/
theorem callV_post (h : Pre cfg m) (hc : Common cfg m mh) {G Gv : Nat → Nat → Byte}
    (hI : ItIs m mh G) {e ev : Nat} (he : e < len m) (hv : ValIs m mh Gv ev)
    (ha0 : mh.reg 10 = ip m e) (ha1 : mh.reg 11 = vbase m)
    (hp : BaLessThan.Post mh m'' ∧ Fn.Preserved mh m'') :
    Common cfg m m'' ∧ ItIs m m'' G ∧ ValIs m m'' Gv ev ∧
      m''.reg 10 = BaLessThan.res (ltBy cfg.key (row cfg.E G e) (row cfg.E Gv ev)) ∧
      m''.pc = (mh.reg 1 &&& ~~~(1 : Word)) ∧ ∀ i ∈ calleeSaved, m''.reg i = mh.reg i := by
  have hq := call_post_gen h hc hp
  refine ⟨hq.1, hI.keep fun e' he' o ho => hq.2.1 _ (fun hx => items_not_stack h (in_items h he' ho)
      (in_low_208 hx)), val_call h hq.2.1 hv, ?_, hq.2.2.2.1,
    hq.2.2.2.2⟩
  rw [hq.2.2.1, ha0, ha1]
  have k1 := key_at hI he
  have k2 := key_at hv (show 0 < 1 by decide)
  rw [show ip m e = ptr m + w (cfg.E * e) by rw [cfgE]] 
  rw [k1, show vbase m = vbase m + w (cfg.E * 0) by simp, k2]
  have : row cfg.E (fun _ o => Gv ev o) 0 = row cfg.E Gv ev := rfl
  rw [this]; rfl

end

/-! ## The insertion sort's byte swap -/

/-- The swap's two stores, `dd` elements apart, the first byte's store newest. -/
def swapWd2 (dd : Nat) : List Write :=
  [⟨0, 0, 1, .init 0 (cfg.E * dd) 1⟩, ⟨0, cfg.E * dd, 1, .init 0 0 1⟩]

section
variable {m mh m' : Machine} {lS : SState}

/-- `stepWd` with the two stores in the other order. -/
theorem stepWd2 {r off a b k : Nat} {G : Nat → Nat → Byte} (h : Pre cfg m) (hc : Common cfg m mh)
    (hab : a < b) (hb : b < len m) (hk : k < cfg.E)
    (hs : SliceIs cfg.E (len m) (ptr m) mh (xchB a b k G))
    (hbase : mh.reg (Fin.ofNat 32 r) - w off = ptr m + w (cfg.E * a + k))
    (hm : Match (envWd cfg r off (b - a) m mh) lS m') (hr : lS.regions.length = 2)
    (hw0 : lS.mem.filter (fun x => x.r == 0) = swapWd2 (b - a))
    (hkeep : noCover lS.mem 1 (savedOffs cfg) = true)
    (hso : SameOutside (InWritable (envWd cfg r off (b - a) m mh) (SWd cfg r off (b - a))) mh m')
    (h2 : m'.reg 2 = mh.reg 2) (h8 : m'.reg 8 = mh.reg 8) :
    Common cfg m m' ∧ SliceIs cfg.E (len m) (ptr m) m' (xchB a b (k + 1) G) := by
  have hfs := cfg.fs_le
  have hfit := pre_hfit h
  have hpres := hc.2.2.2.2.1
  generalize hdd : b - a = dd at hm hw0 hso
  have hE0 : 0 < cfg.E := by rw [cfgE]; decide
  have hEd : cfg.E ≤ cfg.E * dd := Nat.le_mul_of_pos_right _ (by omega)
  have hEb : cfg.E * a + k + cfg.E * dd = cfg.E * b + k := by
    have : cfg.E * a + cfg.E * dd = cfg.E * b := by rw [← Nat.mul_add]; congr 1; omega
    omega
  have hEl : cfg.E * b + k < cfg.E * len m := elem_lt hb hk
  have hb0 : (envWd cfg r off dd m mh).base 0 = ptr m + w (cfg.E * a + k) := by
    simp [envWd, entryEnv, Env.base, hbase]
  have hb1 : (envWd cfg r off dd m mh).base 1 = frame cfg m := by simp [envWd, entryEnv, Env.base]
  have hsz0 : (envWd cfg r off dd m mh).size 0 = cfg.E * dd + 1 := by simp [envWd, entryEnv, Env.size]
  have hsz1 : (envWd cfg r off dd m mh).size 1 = cfg.fs := by simp [envWd, entryEnv, Env.size]
  have hmem0 : ∀ j < cfg.E * dd + 1, m'.mem (ptr m + w (cfg.E * a + k + j)) =
      some (memByte (envWd cfg r off dd m mh) (swapWd2 dd) 0 j) := by
    intro j hj
    have := hm.mem 0 j (by omega) (by omega)
    rw [hb0, add_w_add, memByte_filter, hw0] at this; exact this
  have hbyte0 : ∀ j < cfg.E * dd + 1, (envWd cfg r off dd m mh).byte0 0 j =
      (mh.mem (ptr m + w (cfg.E * a + k + j))).getD 0 := by
    intro j hj; simp [Env.byte0, envWd, entryEnv, hbase, add_w_add]
  have hsome : ∀ j < cfg.E * dd + 1, some ((mh.mem (ptr m + w (cfg.E * a + k + j))).getD 0) =
      mh.mem (ptr m + w (cfg.E * a + k + j)) := by
    intro j hj
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (slice_some hs (q := cfg.E * a + k + j) (by omega))
    simp [hx]
  have hsw : ∀ j, memByte (envWd cfg r off dd m mh) (swapWd2 dd) 0 j =
      if j = cfg.E * dd then (envWd cfg r off dd m mh).byte0 0 0
      else if j = 0 then (envWd cfg r off dd m mh).byte0 0 (cfg.E * dd)
      else (envWd cfg r off dd m mh).byte0 0 j := by
    intro j
    have hbyte : ∀ x : Byte, byteOf (ofBytesLE [x]) 0 = x := fun x =>
      byteOf_ofBytesLE [x] (by simp) 0 (by simp)
    have hne : cfg.E * dd ≠ 0 := by omega
    unfold memByte swapWd2
    by_cases h1 : j = cfg.E * dd
    · subst h1; simp [List.find?, Write.covers, hne, Sym.eval, byteList, hbyte]
    · by_cases h0 : j = 0
      · subst h0; simp [List.find?, Write.covers, hne, Ne.symm hne, Sym.eval, byteList, hbyte]
      · have : (decide (cfg.E * dd ≤ j) && decide (j < cfg.E * dd + 1)) = false := by simp; omega
        simp [List.find?, Write.covers, h1, h0, this]
  have hkept : ∀ j ∈ savedOffs cfg, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
    intro j hj
    have hjl := savedOffs_lt cfg j hj
    have hmj := hm.mem 1 j (by omega) (by omega)
    rw [hb1, memByte_noCover hkeep hj] at hmj
    rw [hmj]
    have := hpres (cfg.stack - cfg.fs + j) (by omega)
    rw [← frame_eq_low h hjl] at this
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp this
    simp [Env.byte0, envWd, entryEnv, hx]
  have w1 : m'.mem (ptr m + w (cfg.E * a + k)) = mh.mem (ptr m + w (cfg.E * b + k)) := by
    have := hmem0 0 (by omega)
    rw [Nat.add_zero] at this
    rw [this, hsw, if_neg (by omega), if_pos rfl, hbyte0 _ (by omega), hsome _ (by omega), hEb]
  have w2 : m'.mem (ptr m + w (cfg.E * b + k)) = mh.mem (ptr m + w (cfg.E * a + k)) := by
    have := hmem0 (cfg.E * dd) (by omega)
    rw [hEb] at this
    rw [this, hsw, if_pos rfl, hbyte0 _ (by omega), hsome _ (by omega), Nat.add_zero]
  have rest : ∀ x, x ≠ ptr m + w (cfg.E * a + k) → x ≠ ptr m + w (cfg.E * b + k) →
      (∀ j < cfg.fs, x ≠ frame cfg m + w j) → m'.mem x = mh.mem x := by
    intro x h1 h2 hf
    by_cases hw : InWritable (envWd cfg r off dd m mh) (SWd cfg r off dd) x
    · rcases inW_Wd hw with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · rw [hbase, add_w_add] at h1 h2 ⊢
        have hj0 : j ≠ 0 := fun e => h1 (by rw [e, Nat.add_zero])
        have hjE : j ≠ cfg.E * dd := fun e => h2 (by rw [e, hEb])
        rw [hmem0 j hj, hsw, if_neg hjE, if_neg hj0, hbyte0 j hj, hsome j hj]
      · exact absurd rfl (hf j hj)
    · exact hso x hw
  refine ⟨common_frame h hc (fun x hne => ?_) (fun j hj => ?_) h2 h8, ?_⟩
  · by_cases hf : ∃ j < cfg.fs, x = frame cfg m + w j
    · obtain ⟨j, hj, rfl⟩ := hf
      exact .inl ⟨j, hj, rfl, fun hs => hne (hkept j hs)⟩
    · right
      have hf' : ∀ j < cfg.fs, x ≠ frame cfg m + w j := fun j hj he => hf ⟨j, hj, he⟩
      by_cases h1 : x = ptr m + w (cfg.E * a + k)
      · subst h1; exact in_items h (by omega) hk
      · by_cases h2 : x = ptr m + w (cfg.E * b + k)
        · subst h2; exact in_items h hb hk
        · exact absurd (rest x h1 h2 hf') hne
  · have hmj := hm.mem 1 j (by omega) (by omega)
    rw [hb1] at hmj; rw [hmj]; rfl
  · exact slice_xchB_succ hfit hs (by omega) hb (by omega) hk w1 w2 fun e he o ho h1 h2 =>
      rest _ (addr_ne hfit he (by omega) ho hk h1) (addr_ne hfit he hb ho hk h2)
        fun j hj => items_not_frame h he ho hj

/-- The frame across a run from `SWd` that writes no frame byte. -/
theorem frame_keepWd {r off dd : Nat} (h : Pre cfg m) (hc : Common cfg m mh)
    (hm : Match (envWd cfg r off dd m mh) lS m') (hr : lS.regions.length = 2)
    (hw : (lS.mem.all fun x => x.r != 1) = true) :
    ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
  intro j hj
  have hb1 : (envWd cfg r off dd m mh).base 1 = frame cfg m := by simp [envWd, entryEnv, Env.base]
  have hmj := hm.mem 1 j (by omega) (by simpa [envWd, entryEnv, Env.size] using hj)
  rw [hb1] at hmj
  rw [hmj]
  unfold memByte
  rw [List.find?_eq_none.mpr fun x hx => by
    have := List.all_eq_true.mp hw x hx
    simp only [bne_iff_ne, ne_eq] at this
    simp [Write.covers, this]]
  have := hc.2.2.2.2.1 (cfg.stack - cfg.fs + j) (by have := cfg.fs_le; omega)
  rw [← frame_eq_low h hj] at this
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp this
  simp [Env.byte0, envWd, entryEnv, hx]

end

/-! ## A reversal's byte loop -/

section
variable {m mh m' : Machine} {lS : SState}

/-- One byte of swap `i` of the reversal of `[l0, l0 + L)` (`Rotate.SI lo hi`): the items move to
`revAt … (k+1)`, `Common` holds, memory off the items is kept. -/
theorem stepRev {lo hi l0 L i k : Nat} {F : Nat → Nat → Byte} (h : Pre cfg m) (hc : Common cfg m mh)
    (hL : l0 + L ≤ len m) (hi2 : 2 * i + 2 ≤ L) (hk : k < cfg.E)
    (hs : SliceIs cfg.E (len m) (ptr m) mh (revAt l0 L i k F))
    (hlo : mh.reg (Fin.ofNat 32 lo) = ptr m + w (cfg.E * (l0 + i) + k))
    (hhi : mh.reg (Fin.ofNat 32 hi) = ptr m + w (cfg.E * (l0 + (L - 1 - i)) + k))
    (hm : Match (Rotate.envI lo hi mh) lS m') (hr : lS.regions.length = 2) (hw : lS.mem = Rotate.swapW)
    (hso : SameOutside (InWritable (Rotate.envI lo hi mh) (Rotate.SI lo hi)) mh m')
    (h2 : m'.reg 2 = mh.reg 2) (h8 : m'.reg 8 = mh.reg 8) :
    Common cfg m m' ∧ SliceIs cfg.E (len m) (ptr m) m' (revAt l0 L i (k + 1) F) ∧
      (∀ x, ¬ InRange (ptr m) (cfg.E * len m) x → m'.mem x = mh.mem x) := by
  have hfit := pre_hfit h
  have hrest : ∀ a, a ≠ ptr m + w (cfg.E * (l0 + i) + k) →
      a ≠ ptr m + w (cfg.E * (l0 + (L - 1 - i)) + k) → m'.mem a = mh.mem a := by
    intro a h1 h2
    apply hso
    intro hw'
    rcases Rotate.inW_I hw' with rfl | rfl
    · exact h1 hlo
    · exact h2 hhi
  obtain ⟨hs1, hs2⟩ := Rotate.swap_mem hm hr hw
  rw [hlo, hhi] at hs1 hs2
  have e1 := hs (l0 + i) (by omega) k hk
  have e2 := hs (l0 + (L - 1 - i)) (by omega) k hk
  have hout : ∀ x, ¬ InRange (ptr m) (cfg.E * len m) x → m'.mem x = mh.mem x := by
    intro a ha
    apply hrest
    · rintro rfl; exact ha (in_items h (by omega) hk)
    · rintro rfl; exact ha (in_items h (by omega) hk)
  refine ⟨common_items h hc hout h2 h8, ?_, hout⟩
  refine Rotate.slice_revAt_succ hfit hs hL hi2 hk ?_ ?_ hrest
  · rw [hs1, e2]; rfl
  · rw [hs2, e1]; rfl

end

/-! ## The `pull` loop's head -/

section
variable {m mh m' : Machine} {lS : SState}

theorem inW_Pull {a : Word} (h : InWritable (envPull m mh) SPull a) :
    ∃ j < 53672, a = frame cfg m + w j := by
  obtain ⟨r, R, j, hR, hw, hj, rfl⟩ := h
  have hr : r = 0 := by
    rcases (show r = 0 ∨ r = 1 ∨ 2 ≤ r by omega) with h0 | h1 | h2
    · exact h0
    · subst h1; simp [SPull, entryState] at hR; subst hR; simp at hw
    · simp [SPull, entryState, List.getElem?_eq_none (show [_, _].length ≤ r by simp; omega)] at hR
  subst hr
  exact ⟨j, by simpa [envPull, entryEnv, Env.size] using hj, by simp [envPull, entryEnv, Env.base]⟩

/-- A run from `SPull`: `Common`, the items and the frame from offset 53672 on kept. -/
theorem stepPull (h : Pre cfg m) (hc : Common cfg m mh) (hm : Match (envPull m mh) lS m')
    (hr : lS.regions.length = 2)
    (hso : SameOutside (InWritable (envPull m mh) SPull) mh m')
    (h2 : m'.reg 2 = mh.reg 2) (h8 : m'.reg 8 = mh.reg 8) :
    Common cfg m m' ∧ (∀ x, ¬ (∃ j < 53672, x = frame cfg m + w j) → m'.mem x = mh.mem x) := by
  have hfs := cfg.fs_le
  have hout : ∀ x, ¬ (∃ j < 53672, x = frame cfg m + w j) → m'.mem x = mh.mem x :=
    fun x hx => hso x fun hw => hx (inW_Pull hw)
  have hb0 : (envPull m mh).base 0 = frame cfg m := by simp [envPull, entryEnv, Env.base]
  refine ⟨common_frame h hc (fun x hne => ?_) (fun j hj => ?_) h2 h8, hout⟩
  · by_cases hf : ∃ j < 53672, x = frame cfg m + w j
    · obtain ⟨j, hj, rfl⟩ := hf
      refine .inl ⟨j, by simp only [cfg_fs]; omega, rfl, fun hs => ?_⟩
      have := savedOffs_ge j hs
      omega
    · exact absurd (hout x hf) hne
  · by_cases hj' : j < 53672
    · have := hm.mem 0 j (by omega) (by simpa [envPull, entryEnv, Env.size] using hj')
      rw [hb0] at this; rw [this]; rfl
    · rw [hout _ (fun ⟨j', hj'', he⟩ => by
        have := congrArg BitVec.toNat he
        rw [frame_addr h hj, frame_addr h (by simp only [cfg_fs]; omega)] at this; omega)]
      rw [frame_eq_low h hj]; exact hc.2.2.2.2.1 _ (by simp only [cfg_fs, cfg_stack] at *; omega)
where
  savedOffs_ge (j : Nat) (hj : j ∈ savedOffs cfg) : 53672 ≤ j := by
    simp only [savedOffs, cfg, List.mem_flatMap, List.mem_map, List.mem_range] at hj
    obtain ⟨s, hs, t, ht, rfl⟩ := hj
    simp at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

/-- A frame slot written by a run from `SPull`. -/
theorem pullU64_val (hm : Match (envPull m mh) lS m') (hr : lS.regions.length = 2)
    {off : Nat} {sv : Sym} {v : Word} (hsl : slotR 0 off lS.mem = .val sv) (hfs : off + 8 ≤ 53672)
    (hv : sv.eval (envPull m mh) = v) : FrameU64 m' (frame cfg m) off v := by
  intro t ht
  have hb : (envPull m mh).base 0 = frame cfg m := by simp [envPull, entryEnv, Env.base]
  rw [← hb, hm.mem 0 (off + t) (by omega) (by simp [envPull, entryEnv, Env.size]; omega),
    slotR_val hsl ht, hv]

/-- A frame slot below 53672 kept by a run from `SPull`. -/
theorem pullU64_keep (hm : Match (envPull m mh) lS m') (hr : lS.regions.length = 2)
    {off : Nat} {v : Word} (hsl : slotR 0 off lS.mem = .keep) (hfs : off + 8 ≤ 53672)
    (h : FrameU64 mh (frame cfg m) off v) : FrameU64 m' (frame cfg m) off v := by
  intro t ht
  have hb : (envPull m mh).base 0 = frame cfg m := by simp [envPull, entryEnv, Env.base]
  have hb0 : ∀ x, (envPull m mh).byte0 0 x = (mh.mem (frame cfg m + w x)).getD 0 := fun _ => rfl
  rw [← hb, hm.mem 0 (off + t) (by omega) (by simp [envPull, entryEnv, Env.size]; omega),
    slotR_keep hsl ht, hb0, h t ht]
  rfl

/-- Slots kept by a run from `SPull`: below 53672 untouched by its writes, or from 53672 on. -/
def pullKeepB (ws : List Write) (off : Nat) : Bool :=
  (match slotR 0 off ws with | .keep => true | _ => false) && decide (off + 8 ≤ 53672) ||
    decide (53672 ≤ off) && decide (off + 8 ≤ 54800)

theorem slotsAre_keepPull (h : Pre cfg m) (hm : Match (envPull m mh) lS m') (hr : lS.regions.length = 2)
    (hout : ∀ x, ¬ (∃ j < 53672, x = frame cfg m + w j) → m'.mem x = mh.mem x) :
    ∀ {L : List (Nat × Word)}, (L.all fun p => pullKeepB lS.mem p.1) = true →
      SlotsAre mh (frame cfg m) L → SlotsAre m' (frame cfg m) L
  | [], _, _ => trivial
  | (o, v) :: L, hk, ⟨h1, h2⟩ => by
    simp only [List.all_cons, Bool.and_eq_true] at hk
    refine ⟨?_, slotsAre_keepPull h hm hr hout hk.2 h2⟩
    have hk1 := hk.1
    simp only [pullKeepB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk1
    rcases hk1 with ⟨hk1, hfs⟩ | ⟨hlo, hhi⟩
    · exact pullU64_keep hm hr (by split at hk1 <;> simp_all) hfs h1
    · intro t ht
      rw [hout _ (fun ⟨j, hj, he⟩ => by
        have := congrArg BitVec.toNat he
        rw [frame_addr h (by simp only [cfg_fs]; omega), frame_addr h (by simp only [cfg_fs]; omega)] at this
        omega)]
      exact h1 t ht

/-- A `pull` field read by a run from `SPull` (`a0` at `pull[p]`). -/
theorem pull_init {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) {p off : Nat} {v : Word}
    (h10 : mh.reg 10 = frame cfg m + w (53672 + 40 * p)) (hm : (53672 + 40 * p + off, v) ∈ L) :
    (Sym.init 1 off 8).eval (envPull m mh) = v := by
  refine init_frame (mh := mh) (f := mh.reg 10) (fun x => ?_) ?_
  · simp [envPull, entryEnv, Env.byte0]
  · intro t ht
    rw [h10, add_w_add, show 53672 + 40 * p + (off + t) = 53672 + 40 * p + off + t by omega]
    exact SlotsAre.get hs hm t ht

end

/-! ## Budgets read off slots and registers -/

section
variable {m mh : Machine} {g D s : Nat}

theorem sl_of {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) {off v : Nat}
    (hm : (off, w v) ∈ L) (hv : v < 2 ^ 64) : sl m mh off = v := by
  unfold sl; rw [MergeInPlace.u64_frame (SlotsAre.get hs hm), w_toNat hv]

theorem rg_of {r v : Nat} (h : mh.reg (Fin.ofNat 32 r) = w v) (hv : v < 2 ^ 64) : rg mh r = v := by
  unfold rg; rw [h, w_toNat hv]

theorem bB_of {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) (h280 : (280, w (lS m D g)) ∈ L)
    (hlv : LvOk m g D) (hl : len m < 2 ^ 26) : bB m mh = 2 ^ 56 * (31 - Nat.log2 (lS m D g)) + 2 ^ 20 := by
  unfold bB; rw [slS_eq hs h280 hlv hl]

theorem bRd_of {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L)
    (h1 : (53688, w (iF4 m D g s)) ∈ L) (h2 : (53704, w (iE m D g)) ∈ L)
    (hF : iF4 m D g s < 2 ^ 64) (hE : iE m D g < 2 ^ 64) :
    bRd m mh = 2 ^ 29 * iF4 m D g s + 2 ^ 11 * iE m D g + 2 ^ 11 := by
  unfold bRd; rw [sl_of hs h1 hF, sl_of hs h2 hE]

/-- `bB` and `bRd` of a phase's slots (all phases carry `ip4Base`). -/
theorem bBR_of {ph : Ip4} {a b : Nat} (hs : SlotsAre mh (frame cfg m) (ph.slots m g D s a b))
    (hpre : Pre cfg m) (hlv : LvOk m g D) (hip : Ip4Ok m g D s) :
    bB m mh = 2 ^ 56 * (31 - Nat.log2 (lS m D g)) + 2 ^ 20 ∧
      bRd m mh = 2 ^ 29 * iF4 m D g s + 2 ^ 11 * iE m D g + 2 ^ 11 := by
  have hz := ip_sizes hpre hlv hip
  have hE := iE_le' hlv
  have hsub : ∀ p ∈ ip4Base m g D s, p ∈ ph.slots m g D s a b := by
    intro p hp; cases ph <;> simp only [Ip4.slots] <;> simp [hp]
  have hs' := slots_sub hs hsub
  exact ⟨bB_of hs' (by simp [ip4Base]) hlv hz.2.2.2.2.2,
    bRd_of hs' (by simp [ip4Base, ip4Pull]) (by simp [ip4Base, ip4Pull]) (by omega) (by omega)⟩

end

end ZesuExec.Fn.SortBlock.C10553
