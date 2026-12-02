import ZesuExec.Fn.SortBlock.C9057.NetCheck

/-!
# `sort.block.block__anon_9057`: lemmas for the network loop's leaves (programme plan S28)

A copy of `C10553/NetLemmas.lean` and `C10553/NetLeafLib.lean` over this copy's forms (their
statements are over each copy's `cfg`, `NT` and comparator), without the swap loop and with the
`mem.swap` call (`net_swap_pre`, `net_swap_post`: `Pre` on two elements of the range, after it the
pair exchanged, `netItems_swap`):

* the order after one more swap (`sg_swap`, `sg_keep`) and the pair's test from the comparator's
  answers (`cond_lt1`, `cond_lt2`, `cond_not_lt2`, `cond_not_order`);
* the items across a leaf (`netItems_keep_mem`, `invItems_keep_mem`, `netItems_skip`,
  `netItems_init`, `invItems_done`);
* the comparator on two elements of the range (`net_call_pre`, `net_call_post`);
* budgets read off a register or slot (`bN_dc`, `bNs_dc`, `bN_eq`);
* glue for the register and slot checks (`redOf`, `redPair`, `sym_ord`, `ord_cmp`, `regsAre_call`,
  `slots_call`, `slots_swap`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy lexLt)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

section
variable {m mh m' : Machine} {k D n j : Nat}

/-! ## The order -/

theorem sg_zero : sg m D k n 0 = id := by simp [sg, sig, runNet]

theorem sg_succ (hj : j < (network n).length) :
    sg m D k n (j + 1) = cx (ltc (keysAt cfg (G0 cfg m) (dec m D k))) (sg m D k n j) (network n)[j] :=
  runNet_take_succ _ _ _ hj

theorem getElem_bang {l : List (Nat × Nat)} {j : Nat} (hj : j < l.length) : l[j]! = l[j] := by
  simp [hj]

theorem sg_swap (hj : j < (network n).length) (hc : Cond m k D n j = true) :
    sg m D k n (j + 1) = xch ((network n)[j]!).1 ((network n)[j]!).2 (sg m D k n j) := by
  rw [sg_succ hj, cx]; rw [Cond, getElem_bang hj] at hc; rw [getElem_bang hj, if_pos hc]

theorem sg_keep (hj : j < (network n).length) (hc : Cond m k D n j = false) :
    sg m D k n (j + 1) = sg m D k n j := by
  rw [sg_succ hj, cx]; rw [Cond, getElem_bang hj] at hc; rw [if_neg (by simp [hc])]

theorem ltAt_eq (x y : Nat) :
    ltAt m k D n j x y = lexLt (keysAt cfg (G0 cfg m) (dec m D k) (sg m D k n j y))
      (keysAt cfg (G0 cfg m) (dec m D k) (sg m D k n j x)) := rfl

theorem cond_lt1 (h : ltAt m k D n j ((network n)[j]!).1 ((network n)[j]!).2 = true) :
    Cond m k D n j = true := by
  rw [ltAt_eq] at h; unfold Cond ltc; rw [h, Bool.true_or]

theorem cond_lt2 (h1 : ltAt m k D n j ((network n)[j]!).1 ((network n)[j]!).2 = false)
    (hlt : sg m D k n j ((network n)[j]!).2 < sg m D k n j ((network n)[j]!).1)
    (h2 : ltAt m k D n j ((network n)[j]!).2 ((network n)[j]!).1 = false) :
    Cond m k D n j = true := by
  rw [ltAt_eq] at h1 h2; unfold Cond ltc
  rw [h1, h2, Bool.false_or, Bool.not_false, Bool.and_true, decide_eq_true hlt]

theorem cond_not_lt2 (h2 : ltAt m k D n j ((network n)[j]!).2 ((network n)[j]!).1 = true) :
    Cond m k D n j = false := by
  rw [ltAt_eq] at h2
  have h1 : ltAt m k D n j ((network n)[j]!).1 ((network n)[j]!).2 = false := by
    rw [ltAt_eq]
    cases e : lexLt (keysAt cfg (G0 cfg m) (dec m D k) (sg m D k n j ((network n)[j]!).2))
        (keysAt cfg (G0 cfg m) (dec m D k) (sg m D k n j ((network n)[j]!).1))
    · rfl
    · exact absurd (MergeInPlace.lexLt_trans e h2) (by rw [MergeInPlace.lexLt_irrefl]; decide)
  rw [ltAt_eq] at h1; unfold Cond ltc; rw [h1, h2, Bool.false_or, Bool.not_true, Bool.and_false]

theorem cond_not_order (h1 : ltAt m k D n j ((network n)[j]!).1 ((network n)[j]!).2 = false)
    (hge : sg m D k n j ((network n)[j]!).1 ≤ sg m D k n j ((network n)[j]!).2) :
    Cond m k D n j = false := by
  rw [ltAt_eq] at h1; unfold Cond ltc
  rw [h1, Bool.false_or, decide_eq_false (by omega), Bool.false_and]

/-! ## The items -/

theorem netItems_keep_mem
    (hk : ∀ e < len m, ∀ o < cfg.E,
      m'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)))
    (h : NetItems m mh k D n j) : NetItems m m' k D n j := by
  obtain ⟨Gc, hi, hs⟩ := h; exact ⟨Gc, hi, hs.keep hk⟩

theorem invItems_keep_mem {done : Bool}
    (hk : ∀ e < len m, ∀ o < cfg.E,
      m'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)))
    (h : InvItems m mh k D done) : InvItems m m' k D done := by
  obtain ⟨Gc, hi, hs⟩ := h; exact ⟨Gc, hi, hs.keep hk⟩

theorem netItems_init (h : InvItems m mh k D false) : NetItems m mh k D n 0 := by
  obtain ⟨Gc, hi, hs⟩ := h
  exact ⟨Gc, by simpa using hi, by rw [sg_zero, netG_id]; exact hs⟩

theorem netItems_skip (hj : j < (network n).length) (hc : Cond m k D n j = false)
    (h : NetItems m mh k D n j) : NetItems m mh k D n (j + 1) := by
  rw [NetItems, sg_keep hj hc]; exact h

/-! ## The range -/

theorem len_eq (_hlo : LoopOk m k D) : len m = D * sS m D + sR m D :=
  (Nat.div_add_mod (len m) D).symm

theorem sR_lt (hlo : LoopOk m k D) : sR m D < D := Nat.mod_lt _ hlo.1

theorem dec_le_len (hlo : LoopOk m k D) : dec m D (k + 1) ≤ len m := by
  have h := decAt_mono (S := sS m D) (sR_lt hlo) (show k + 1 ≤ D from hlo.2.2.2.1)
  rw [decAt_D (sR_lt hlo)] at h
  rw [len_eq hlo]; exact h

theorem dec_le_len' (hlo : LoopOk m k D) : dec m D k ≤ len m := by
  have h := decAt_mono (S := sS m D) (sR_lt hlo) (show k ≤ D from Nat.le_of_lt hlo.2.2.2.1)
  rw [decAt_D (sR_lt hlo)] at h
  rw [len_eq hlo]; exact h

theorem S_bounds (hlo : LoopOk m k D) : 4 ≤ sS m D ∧ sS m D ≤ 7 := by
  obtain ⟨hD, h4, h8, -⟩ := hlo
  constructor
  · exact (Nat.le_div_iff_mul_le hD).mpr h4
  · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hD).mpr (by simp only [Nat.succ_eq_add_one]; omega))

theorem rangeN_of (hlo : LoopOk m k D) :
    RangeN m k D (sS m D + if nc m D k then 0 else 1) := by
  unfold RangeN dec
  rw [decAt_succ (sR_lt hlo)]
  simp only [nc, decide_eq_true_eq]
  split <;> omega

/-- The range has one length. -/
theorem rangeN_unique {n n' : Nat} (h : RangeN m k D n) (h' : RangeN m k D n') : n = n' := by
  unfold RangeN at h h'; omega

/-- A range's length is between 4 and 8. -/
theorem rangeN_bounds (hlo : LoopOk m k D) (hn : RangeN m k D n) : 4 ≤ n ∧ n ≤ 8 := by
  have := rangeN_unique hn (rangeN_of hlo)
  have hS := S_bounds hlo
  split at this <;> omega

theorem pos_lt_len (hlo : LoopOk m k D) (hn : RangeN m k D n) {p : Nat} (hp : p < n) :
    dec m D k + p < len m := by
  have := dec_le_len hlo; unfold RangeN at hn; omega

theorem invItems_done (hlo : LoopOk m k D) (hn : RangeN m k D n) (hn4 : 4 ≤ n) (hn8 : n ≤ 8)
    (h : NetItems m mh k D n (network n).length) : InvItems m mh k D true := by
  obtain ⟨Gc, hi, hs⟩ := h
  exact ⟨_, loopInv_step (sR_lt hlo) hi hn hn4 hn8, hs⟩

/-! ## The comparator on the range -/

theorem row_net {Gc : Nat → Nat → Byte} (hi : LoopInv cfg (G0 cfg m) (sS m D) (sR m D) D k Gc)
    {p : Nat} (hp : p < n) :
    row cfg.E (netG (dec m D k) n (sg m D k n j) Gc) (dec m D k + p) =
      row cfg.E (G0 cfg m) (dec m D k + sg m D k n j p) := by
  rw [row_netG _ _ hp]
  unfold row; congr 1; funext o; exact hi.2 _ _ (Nat.le_add_right _ _)

theorem net_call_pre (h : Pre cfg m) (hc : Common cfg m mh) (hlo : LoopOk m k D)
    (hn : RangeN m k D n) (hi : NetItems m mh k D n j) {x y : Nat} (hx : x < n) (hy : y < n)
    (hxy : x ≠ y) (ha0 : mh.reg 10 = ptr m + w (cfg.E * (dec m D k + y)))
    (ha1 : mh.reg 11 = ptr m + w (cfg.E * (dec m D k + x))) (hra : RetAligned mh) :
    AeLessThan.PreAt imageC mh ∧ Ctx := by
  obtain ⟨Gc, -, hs⟩ := hi
  exact call_pre h hc hs (pos_lt_len hlo hn hy) (pos_lt_len hlo hn hx) (by omega) ha0 ha1 hra

theorem net_call_post {m'' : Machine} (h : Pre cfg m) (hc : Common cfg m mh) (hlo : LoopOk m k D)
    (hn : RangeN m k D n) (hi : NetItems m mh k D n j) {x y : Nat} (hx : x < n) (hy : y < n)
    (ha0 : mh.reg 10 = ptr m + w (cfg.E * (dec m D k + y)))
    (ha1 : mh.reg 11 = ptr m + w (cfg.E * (dec m D k + x)))
    (hp : AeLessThan.Post mh m'' ∧ Fn.Preserved mh m'') :
    Common cfg m m'' ∧ NetItems m m'' k D n j ∧
      m''.reg 10 = AeLessThan.res (ltAt m k D n j x y) ∧
      m''.pc = (mh.reg 1 &&& ~~~(1 : Word)) ∧ ∀ i ∈ calleeSaved, m''.reg i = mh.reg i := by
  obtain ⟨Gc, hinv, hs⟩ := hi
  have hq := call_post h hc hs (pos_lt_len hlo hn hy) (pos_lt_len hlo hn hx) ha0 ha1 hp
  refine ⟨hq.1, ⟨Gc, hinv, hq.2.1⟩, ?_, hq.2.2.2⟩
  rw [hq.2.2.1, row_net hinv hy, row_net hinv hx]; rfl

end

/-! ## `mem.swap` on two elements of the range -/

section
variable {m mh : Machine}

theorem swap_pre_ab (h : Pre cfg m) (hc : Common cfg m mh) {G : Nat → Nat → Byte}
    (hs : SliceIs cfg.E (len m) (ptr m) mh G) {a b : Nat} (hab : a < b) (hb : b < len m)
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
  have hEab : cfg.E * a + 24 ≤ cfg.E * b := by simp only [cfgE] at *; omega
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

/-- After `mem.swap` on elements `a < b`: the items with the two exchanged (`xchB a b E`). -/
theorem swap_slice_ab {m'' : Machine} (h : Pre cfg m) {G : Nat → Nat → Byte}
    (hs : SliceIs cfg.E (len m) (ptr m) mh G) {a b : Nat} (hab : a < b) (hb : b < len m)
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

theorem swap_post_ab {m'' : Machine} (h : Pre cfg m) (hc : Common cfg m mh) {G : Nat → Nat → Byte}
    (hs : SliceIs cfg.E (len m) (ptr m) mh G) {a b : Nat} (hab : a < b) (hb : b < len m)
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
    swap_slice_ab h hs hab hb ha0 ha1 (fun x hx => by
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

end

section
variable {m mh m' : Machine} {k D n j : Nat}

/-- After the swap call of pair `j` (its test true): the items one swap further. -/
theorem netItems_swap {m'' : Machine} (h : Pre cfg m) (hc : Common cfg m mh) (hlo : LoopOk m k D)
    (hn : RangeN m k D n) (hj : j < (network n).length) (hcd : Cond m k D n j = true)
    (hi : NetItems m mh k D n j) {x y : Nat} (hxy : (network n)[j]! = (x, y))
    (ha0 : mh.reg 10 = ptr m + w (cfg.E * (dec m D k + x)))
    (ha1 : mh.reg 11 = ptr m + w (cfg.E * (dec m D k + y)))
    (hp : MemSwap.C9080.Post mh m'' ∧ Fn.Preserved mh m'') :
    Common cfg m m'' ∧ NetItems m m'' k D n (j + 1) ∧
      m''.pc = (mh.reg 1 &&& ~~~(1 : Word)) ∧ (∀ r ∈ calleeSaved, m''.reg r = mh.reg r) ∧
      (∀ x, InRange (low cfg m + w 368) 80 x ∨ m''.mem x = mh.mem x ∨
        InRange (ptr m) (cfg.E * len m) x) := by
  obtain ⟨Gc, hinv, hs⟩ := hi
  have hb := network_bounds n (network n)[j] (List.getElem_mem hj)
  have hlt := network_lt n (network n)[j] (List.getElem_mem hj)
  rw [← getElem_bang hj, hxy] at hb hlt
  have hq := swap_post_ab h hc hs (a := dec m D k + x) (b := dec m D k + y) (by simp at hlt; omega)
    (pos_lt_len hlo hn hb.2) ha0 ha1 hp
  refine ⟨hq.1, ⟨Gc, hinv, ?_⟩, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2⟩
  rw [sg_swap hj hcd, hxy]
  exact hq.2.1.congr fun e _ o ho => xchB_netG hb.1 hb.2 (by simp at hlt; omega) ho

theorem net_swap_pre (h : Pre cfg m) (hc : Common cfg m mh) (hlo : LoopOk m k D)
    (hn : RangeN m k D n) (hj : j < (network n).length) (hi : NetItems m mh k D n j) {x y : Nat}
    (hxy : (network n)[j]! = (x, y))
    (ha0 : mh.reg 10 = ptr m + w (cfg.E * (dec m D k + x)))
    (ha1 : mh.reg 11 = ptr m + w (cfg.E * (dec m D k + y))) (hra : RetAligned mh) :
    MemSwap.C9080.PreAt imageC mh ∧ Ctx := by
  obtain ⟨Gc, -, hs⟩ := hi
  have hb := network_bounds n (network n)[j] (List.getElem_mem hj)
  have hlt := network_lt n (network n)[j] (List.getElem_mem hj)
  rw [← getElem_bang hj, hxy] at hb hlt
  exact swap_pre_ab h hc hs (by simp at hlt; omega) (pos_lt_len hlo hn hb.2) ha0 ha1 hra

/-! ## Cut facts, budgets -/

theorem cutF_of_net {pc n : Nat} {ph : Ph} {rs ss : List (Nat × NT)}
    (hA : (netF pc n ph rs ss).A m mh) :
    Env.WF (envF cfg m mh) (SF cfg) ∧ Match (envF cfg m mh) (SF cfg) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨k, D, kb, hpre, hpc, hcom, -⟩ := netF_iff.mp hA
  exact ⟨(cutF_facts hpre hcom).1, (cutF_facts hpre hcom).2, hcom.1, hpc⟩

theorem len_lt (h : Pre cfg m) : len m < 2 ^ 28 := by
  have := h.2.2.2.1; simp only [cfgE] at this; omega

theorem dc_toNat (h : Pre cfg m) (hlo : LoopOk m k D) : (w (dec m D k)).toNat = dec m D k := by
  have := dec_le_len' hlo; have := len_lt h
  simp only [w, BitVec.toNat_ofNat]; omega

theorem regsAre_get {l : List (Nat × Word)} (h : RegsAre m l) {r : Nat} {v : Word} (hm : (r, v) ∈ l) :
    m.reg (Fin.ofNat 32 r) = v := Regs.get (regsAre_iff.mp h) hm

theorem bN_dc {rd L : Nat} {rs : List (Nat × NT)}
    (hr : RegsAre mh (rs.map fun p => (p.1, p.2.eval m k D n j))) (hm : (rd, NT.dc) ∈ rs)
    (h : Pre cfg m) (hlo : LoopOk m k D) : bN rd L m mh = netB (len m) (dec m D k) + L := by
  have e : mh.reg (Fin.ofNat 32 rd) = w (dec m D k) := regsAre_get hr (List.mem_map.mpr ⟨_, hm, rfl⟩)
  unfold bN; rw [e, dc_toNat h hlo]

theorem u64_dc {sl : Nat} {ss : List (Nat × NT)} (hs : SlotsOk m mh k D n j ss) (hm : (sl, NT.dc) ∈ ss)
    (h : Pre cfg m) (hlo : LoopOk m k D) : MergeInPlace.u64 mh (frame cfg m) sl = dec m D k := by
  have e := MergeInPlace.SlotsAre.get hs (List.mem_map.mpr ⟨_, hm, rfl⟩)
  rw [MergeInPlace.u64_frame e]; exact dc_toNat h hlo

theorem bNs_dc {sl L : Nat} {ss : List (Nat × NT)} (hs : SlotsOk m mh k D n j ss)
    (hm : (sl, NT.dc) ∈ ss) (h : Pre cfg m) (hlo : LoopOk m k D) :
    bNs sl L m mh = netB (len m) (dec m D k) + L := by
  unfold bNs; rw [u64_dc hs hm h hlo]

theorem bN_eq {rd L d : Nat} (h : mh.reg (Fin.ofNat 32 rd) = w d) (hd : d < 2 ^ 64) :
    bN rd L m mh = netB (len m) d + L := by
  unfold bN; rw [h]; simp [w, Nat.mod_eq_of_lt hd]

theorem sp_s0_kept {env : Env} {lS : SState} {fr : Nat} (hc : Common cfg m mh)
    (hm : Match env lS m') (hb : env.base fr = frame cfg m)
    (h2 : lS.reg 2 = .ptr fr 0) (h8 : lS.reg 8 = .ptr fr cfg.fs) :
    m'.reg 2 = mh.reg 2 ∧ m'.reg 8 = mh.reg 8 := by
  obtain ⟨-, hs2, hs8, -⟩ := hc
  constructor
  · rw [← hm.regs 2]; show Sym.eval _ (lS.reg 2) = _; rw [h2]; simp [Sym.eval, hb, hs2]
  · rw [← hm.regs 8]; show Sym.eval _ (lS.reg 8) = _
    rw [h8, hs8]; simp only [Sym.eval, hb]; unfold frame; exact ofInt_cancel _ _

theorem stepF_net {lS : SState} (h : Pre cfg m) (hc : Common cfg m mh)
    (hm : Match (envF cfg m mh) lS m')
    (hso : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m')
    (hchk : lS.regions.length = 1 ∧ noCover lS.mem 0 (savedOffs cfg) = true ∧
      lS.reg 2 = .ptr 0 0 ∧ lS.reg 8 = .ptr 0 cfg.fs) :
    Common cfg m m' ∧ ∀ e < len m, ∀ o < cfg.E,
      m'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)) := by
  obtain ⟨hr, hk, h2, h8⟩ := hchk
  have hs := sp_s0_kept hc hm (by simp [envF, entryEnv, Env.base]) h2 h8
  have := stepF h hc hm hso hr hk hs.1 hs.2
  exact ⟨this.1, fun e he o ho => this.2 _ fun j hj => items_not_frame h he ho hj⟩

/-! ## Orders -/

def redOf (n j p : Nat) : Option Nat :=
  match reach ((network n).take j) p with
  | [v] => some v
  | _ => none

theorem redOf_ok : ∀ p v, redOf n j p = some v → sg m D k n j p = v := by
  intro p v h
  have hm := runNet_mem_reach (ltc (keysAt cfg (G0 cfg m) (dec m D k))) ((network n).take j) p
  unfold redOf at h
  split at h
  · next v' hv => simp only [Option.some.injEq] at h; subst h; rw [hv] at hm; simpa using hm
  · exact absurd h (by simp)

theorem sub_id : ∀ p, sg m D k n j p = sg m D k n j (id p) := fun _ => rfl

theorem sub_keep (hj : j < (network n).length) (hc : Cond m k D n j = false) :
    ∀ p, sg m D k n (j + 1) p = sg m D k n j p := by
  intro p; rw [sg_keep hj hc]

theorem sub_swap (hj : j < (network n).length) (hc : Cond m k D n j = true) :
    ∀ p, sg m D k n (j + 1) p =
      sg m D k n j (xch ((network n)[j]!).1 ((network n)[j]!).2 id p) := by
  intro p; rw [sg_swap hj hc, xch_eq]

theorem ord_ult {a b : Nat} {x y : Word} (hx : x = w (sg m D k n j a)) (hy : y = w (sg m D k n j b))
    (hn8 : n ≤ 8) (ha : a < n) (hb : b < n) :
    x.ult y = decide (sg m D k n j a < sg m D k n j b) := by
  have h1 := runNet_lt_n (ltc (keysAt cfg (G0 cfg m) (dec m D k))) ((network n).take j) n
    (fun q hq => network_bounds n q (List.mem_of_mem_take hq)) a ha
  have h2 := runNet_lt_n (ltc (keysAt cfg (G0 cfg m) (dec m D k))) ((network n).take j) n
    (fun q hq => network_bounds n q (List.mem_of_mem_take hq)) b hb
  subst hx hy
  simp only [BitVec.ult, w, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by unfold sg sig at *; omega), Nat.mod_eq_of_lt (by unfold sg sig at *; omega)]

theorem ord_lt_of_reach {a b : Nat}
    (h : ((reach ((network n).take j) a).all fun u => (reach ((network n).take j) b).all fun v => u < v) = true) :
    sg m D k n j a < sg m D k n j b := by
  have ha := runNet_mem_reach (ltc (keysAt cfg (G0 cfg m) (dec m D k))) ((network n).take j) a
  have hb := runNet_mem_reach (ltc (keysAt cfg (G0 cfg m) (dec m D k))) ((network n).take j) b
  have := List.all_eq_true.mp (List.all_eq_true.mp h _ ha) _ hb
  simpa using this

theorem sym_ord {fr : Nat} {regs slots : List (Nat × NT)} {red : Nat → Option Nat} {env : Env}
    {s : Sym} {p : Nat} (hv : ∀ i < 32, env.vars i = mh.reg (Fin.ofNat 32 i))
    (hr : RegsAre mh (regs.map fun q => (q.1, q.2.eval m k D n j)))
    (hs : SlotsAre mh (frame cfg m) (slots.map fun q => (q.1, q.2.eval m k D n j)))
    (hb : ∀ x, env.byte0 fr x = (mh.mem (frame cfg m + w x)).getD 0)
    (hred : ∀ p v, red p = some v → sg m D k n j p = v) (hl : LoopOk m k D) (hlen : len m < 2 ^ 28)
    (ht : trSym n j fr regs slots red s = some (NT.lin n j id red (.ord p))) :
    s.eval env = w (sg m D k n j p) := by
  have hregs : ∀ i t, i < 32 → (i, t) ∈ regs → env.vars i = NT.eval m k D n j t :=
    fun i t hi ht => (hv i hi).trans (hr.get (List.mem_map.2 ⟨(i, t), ht, rfl⟩))
  have hslots : ∀ off t, (off, t) ∈ slots → (Sym.init fr off 8).eval env = NT.eval m k D n j t :=
    fun off t ht => init_frame hb (hs.get (List.mem_map.2 ⟨(off, t), ht, rfl⟩))
  rw [trSym_eval hregs hslots hred hl hlen ht, NT.lin_eval (sub := id) (fun _ => rfl) hred hl]; rfl

theorem ord_cmp {env : Env} {a b : Sym} {p q : Nat}
    (ha : a.eval env = w (sg m D k n j p)) (hb : b.eval env = w (sg m D k n j q))
    (hn8 : n ≤ 8) (hp : p < n) (hq : q < n) :
    SBool.eval env (.ltu a b) = decide (sg m D k n j p < sg m D k n j q) ∧
      SBool.eval env (.geu a b) = !decide (sg m D k n j p < sg m D k n j q) := by
  have := ord_ult ha hb hn8 hp hq
  simp only [SBool.eval, this, and_self]

def redPair (n j x y : Nat) (p : Nat) : Option Nat :=
  let rx := reach ((network n).take j) x
  let ry := reach ((network n).take j) y
  if p = y then
    match ry.filter (fun b => rx.any (b < ·)) with
    | [v] => some v
    | _ => redOf n j p
  else if p = x then
    match rx.filter (fun a => ry.any (· < a)) with
    | [v] => some v
    | _ => redOf n j p
  else redOf n j p

theorem redPair_ok {x y : Nat} (hlt : sg m D k n j y < sg m D k n j x) :
    ∀ p v, redPair n j x y p = some v → sg m D k n j p = v := by
  intro p v h
  have hx : sg m D k n j x ∈ reach ((network n).take j) x := runNet_mem_reach _ _ x
  have hy : sg m D k n j y ∈ reach ((network n).take j) y := runNet_mem_reach _ _ y
  unfold redPair at h
  simp only at h
  split at h
  · next hp =>
    subst hp
    have hm : sg m D k n j p ∈ (reach ((network n).take j) p).filter
        (fun b => (reach ((network n).take j) x).any (b < ·)) :=
      List.mem_filter.mpr ⟨hy, List.any_eq_true.mpr ⟨_, hx, by simpa using hlt⟩⟩
    split at h
    · next l v' hl => rw [hl] at hm; simp only [Option.some.injEq] at h; subst h; simpa using hm
    · exact redOf_ok p v h
  · split at h
    · next hp =>
      subst hp
      have hm : sg m D k n j p ∈ (reach ((network n).take j) p).filter
          (fun a => (reach ((network n).take j) y).any (· < a)) :=
        List.mem_filter.mpr ⟨hx, List.any_eq_true.mpr ⟨_, hy, by simpa using hlt⟩⟩
      split at h
      · next l v' hl => rw [hl] at hm; simp only [Option.some.injEq] at h; subst h; simpa using hm
      · exact redOf_ok p v h
    · exact redOf_ok p v h

/-! ## Across a call -/

def savedRegs (l : List (Nat × NT)) : Bool :=
  l.all fun p => decide (p.1 ∈ [9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27])

theorem regsAre_call {m'' : Machine} {l : List (Nat × NT)} {f : NT → Word}
    (hcs : ∀ i ∈ calleeSaved, m''.reg i = m'.reg i) (hs : savedRegs l = true)
    (h : RegsAre m' (l.map fun p => (p.1, f p.2))) : RegsAre m'' (l.map fun p => (p.1, f p.2)) := by
  induction l with
  | nil => trivial
  | cons p l ih =>
    simp only [savedRegs, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ih hs.2 h2⟩
    rw [← h1]
    apply hcs
    have := hs.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- A callee that writes nothing in our frame keeps its slots. -/
theorem slots_keep {m'' : Machine} {L : List (Nat × NT)} {f : NT → Word} (h : Pre cfg m)
    (keep : ∀ j < cfg.fs, m''.mem (frame cfg m + w j) = m'.mem (frame cfg m + w j))
    (hs : SlotsAre m' (frame cfg m) (L.map fun p => (p.1, f p.2)))
    (hL : (L.all fun p => decide (p.1 + 8 ≤ 13104)) = true) :
    SlotsAre m'' (frame cfg m) (L.map fun p => (p.1, f p.2)) := by
  induction L with
  | nil => trivial
  | cons p L ih =>
    obtain ⟨o, v⟩ := p
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs hL
    obtain ⟨h1, h2'⟩ := hs
    exact ⟨h1.keep fun t ht => keep _ (by rw [cfg_fs]; omega), ih h2' hL.2⟩

theorem slots_call {m'' : Machine} {L : List (Nat × NT)} {f : NT → Word} (h : Pre cfg m)
    (hc : Common cfg m m') (hp : AeLessThan.Post m' m'' ∧ Fn.Preserved m' m'')
    (hs : SlotsAre m' (frame cfg m) (L.map fun p => (p.1, f p.2)))
    (hL : (L.all fun p => decide (p.1 + 8 ≤ 13104)) = true) :
    SlotsAre m'' (frame cfg m) (L.map fun p => (p.1, f p.2)) := by
  have hso := hp.1.2.1
  have hfr := lt_frame h hc
  have hfN := lowN h (j := 240) (by decide)
  refine slots_keep h (fun j hj => hso _ fun hr => ?_) hs hL
  have hj' : j < 13104 := by rw [cfg_fs] at hj; exact hj
  rw [hfr] at hr; unfold InRange at hr
  rw [hfN, frame_low h, add_w_add, lowN h (j := 448 + j) (by rw [cfg_stack]; omega)] at hr
  simp only [AeLessThan.fs] at hr; omega

theorem slots_swap {m'' : Machine} {L : List (Nat × NT)} {f : NT → Word} (h : Pre cfg m)
    (hkeep : ∀ x, InRange (low cfg m + w 368) 80 x ∨ m''.mem x = m'.mem x ∨
      InRange (ptr m) (cfg.E * len m) x)
    (hs : SlotsAre m' (frame cfg m) (L.map fun p => (p.1, f p.2)))
    (hL : (L.all fun p => decide (p.1 + 8 ≤ 13104)) = true) :
    SlotsAre m'' (frame cfg m) (L.map fun p => (p.1, f p.2)) := by
  refine slots_keep h (fun j hj => ?_) hs hL
  rcases hkeep (frame cfg m + w j) with hr | hr | hr
  · exfalso
    unfold InRange at hr
    have hj' : j < 13104 := by rw [cfg_fs] at hj; exact hj
    rw [frame_low h, add_w_add, lowN h (j := 448 + j) (by rw [cfg_stack]; omega),
      lowN h (j := 368) (by decide)] at hr
    omega
  · exact hr
  · exact absurd (frame_in_stack h hj) (fun hs' => items_not_stack h hr hs')

end

/-! ## Form glue -/

theorem nn_pos {n x : Nat} (h : n ≠ 0) : nn n x = n := by simp [nn, h]

@[simp] theorem J.val_ofNat (n j : Nat) : J.val n (no_index (OfNat.ofNat j)) = j := rfl

/-- The orders known after the swap of pair `j` = `(x, y)` (state `j + 1`): read at `j`. -/
def redSw (n j x y p : Nat) : Option Nat := redOf n j (xch x y id p)

theorem redSw_ok {m : Machine} {k D n j x y : Nat} (hj : j < (network n).length)
    (hcd : Cond m k D n j = true) (hxy : (network n)[j]! = (x, y)) :
    ∀ p v, redSw n j x y p = some v → sg m D k n (j + 1) p = v := by
  intro p v h
  have e := sub_swap hj hcd p
  rw [hxy] at e
  rw [e]; exact redOf_ok _ _ h

/-- No order byte in the list: its values are the same for every network and swap count. -/
def noOrd (l : List (Nat × NT)) : Bool :=
  l.all fun p => match p.2 with | .ord _ | .px | .py => false | _ => true

section
variable {m mh : Machine} {k D n j : Nat}

theorem NT.eval_nj {t : NT} (h : (match t with | .ord _ | .px | .py => false | _ => true) = true)
    (n' j' : Nat) : NT.eval m k D n j t = NT.eval m k D n' j' t := by
  cases t <;> first | rfl | simp at h

theorem regsAre_nj {n' j' : Nat} : ∀ {l : List (Nat × NT)}, noOrd l = true →
    RegsAre mh (l.map fun p => (p.1, p.2.eval m k D n j)) →
    RegsAre mh (l.map fun p => (p.1, p.2.eval m k D n' j'))
  | [], _, _ => trivial
  | (r, t) :: l, hl, ⟨h1, h2⟩ => by
    simp only [noOrd, List.all_cons, Bool.and_eq_true] at hl
    exact ⟨by rw [← NT.eval_nj hl.1]; exact h1, regsAre_nj hl.2 h2⟩

theorem slotsOk_nj {n' j' : Nat} : ∀ {l : List (Nat × NT)}, noOrd l = true →
    SlotsOk m mh k D n j l → SlotsOk m mh k D n' j' l
  | [], _, _ => trivial
  | (o, t) :: l, hl, ⟨h1, h2⟩ => by
    simp only [noOrd, List.all_cons, Bool.and_eq_true] at hl
    exact ⟨by rw [← NT.eval_nj hl.1]; exact h1, slotsOk_nj hl.2 h2⟩

end

end ZesuExec.Fn.SortBlock.C9057
