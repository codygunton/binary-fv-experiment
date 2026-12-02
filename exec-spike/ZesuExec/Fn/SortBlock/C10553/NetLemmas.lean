import ZesuExec.Fn.SortBlock.C10553.NetCheck

/-!
# `sort.block.block__anon_10553`: lemmas for the network loop's leaves (programme plan S28)

* the order after one more swap (`sg_swap`, `sg_keep`) and swap `j`'s test from the comparator's
  answers (`cond_lt1`, `cond_lt2`, `cond_not_lt2`, `cond_not_order`);
* the items across a leaf: kept (`netItems_keep_mem`, `invItems_keep_mem`), a swap started
  (`netItems_start`), finished (`netItems_done`), not taken (`netItems_skip`), the network's end
  (`invItems_done`), the network's start (`netItems_init`);
* the comparator on two elements of the range (`net_call_pre`, `net_call_post`);
* budgets read off a register (`bN_eq`, `bS_eq`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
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

/-- `ltAt` is `lexLt` of the original indices' keys. -/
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

theorem netItems_keep_mem {a b kb : Nat}
    (hk : ∀ e < len m, ∀ o < cfg.E,
      m'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)))
    (h : NetItems m mh k D n j a b kb) : NetItems m m' k D n j a b kb := by
  obtain ⟨Gc, hi, hs⟩ := h; exact ⟨Gc, hi, hs.keep hk⟩

theorem invItems_keep_mem {done : Bool}
    (hk : ∀ e < len m, ∀ o < cfg.E,
      m'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)))
    (h : InvItems m mh k D done) : InvItems m m' k D done := by
  obtain ⟨Gc, hi, hs⟩ := h; exact ⟨Gc, hi, hs.keep hk⟩

theorem netItems_start {a b : Nat} (h : NetItems m mh k D n j 0 0 0) : NetItems m mh k D n j a b 0 := by
  obtain ⟨Gc, hi, hs⟩ := h; exact ⟨Gc, hi, by rw [xchB_zero] at hs ⊢; exact hs⟩

theorem netItems_init (h : InvItems m mh k D false) : NetItems m mh k D n 0 0 0 0 := by
  obtain ⟨Gc, hi, hs⟩ := h
  exact ⟨Gc, by simpa using hi, by rw [xchB_zero, sg_zero, netG_id]; exact hs⟩

theorem netItems_skip (hj : j < (network n).length) (hc : Cond m k D n j = false)
    (h : NetItems m mh k D n j 0 0 0) : NetItems m mh k D n (j + 1) 0 0 0 := by
  rw [NetItems, sg_keep hj hc]; exact h

theorem netItems_done (hj : j < (network n).length) (hc : Cond m k D n j = true)
    (h : NetItems m mh k D n j (dec m D k + ((network n)[j]!).1) (dec m D k + ((network n)[j]!).2)
      cfg.E) : NetItems m mh k D n (j + 1) 0 0 0 := by
  obtain ⟨Gc, hi, hs⟩ := h
  have hb := network_bounds n (network n)[j] (List.getElem_mem hj)
  have hxy : ((network n)[j]).1 ≠ ((network n)[j]).2 :=
    Nat.ne_of_lt (network_lt n _ (List.getElem_mem hj))
  refine ⟨Gc, hi, ?_⟩
  rw [xchB_zero, sg_swap hj hc]
  rw [getElem_bang hj] at hs ⊢
  exact hs.congr fun e _ o ho => xchB_netG hb.1 hb.2 hxy ho

/-! ## The range -/

theorem len_eq (_hlo : LoopOk m k D) : len m = D * sS m D + sR m D :=
  (Nat.div_add_mod (len m) D).symm

theorem sR_lt (hlo : LoopOk m k D) : sR m D < D := Nat.mod_lt _ hlo.1

theorem dec_le_len (hlo : LoopOk m k D) : dec m D (k + 1) ≤ len m := by
  have h := decAt_mono (S := sS m D) (sR_lt hlo) (show k + 1 ≤ D from hlo.2.2.2.1)
  rw [decAt_D (sR_lt hlo)] at h
  rw [len_eq hlo]; exact h

theorem S_bounds (hlo : LoopOk m k D) : 4 ≤ sS m D ∧ sS m D ≤ 7 := by
  obtain ⟨hD, h4, h8, -⟩ := hlo
  constructor
  · exact (Nat.le_div_iff_mul_le hD).mpr h4
  · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hD).mpr (by simp only [Nat.succ_eq_add_one]; omega))

/-- Range `k`'s length is `S + carry`, between 4 and 8. -/
theorem rangeN_of (hlo : LoopOk m k D) :
    RangeN m k D (sS m D + if nc m D k then 0 else 1) := by
  unfold RangeN dec
  rw [decAt_succ (sR_lt hlo)]
  simp only [nc, decide_eq_true_eq]
  split <;> omega

theorem pos_lt_len (hlo : LoopOk m k D) (hn : RangeN m k D n) {p : Nat} (hp : p < n) :
    dec m D k + p < len m := by
  have := dec_le_len hlo; unfold RangeN at hn; omega

/-- The network's end: range `k` sorted, the invariant after `k + 1` ranges. -/
theorem invItems_done (hlo : LoopOk m k D) (hn : RangeN m k D n) (hn4 : 4 ≤ n) (hn8 : n ≤ 8)
    (h : NetItems m mh k D n (network n).length 0 0 0) : InvItems m mh k D true := by
  obtain ⟨Gc, hi, hs⟩ := h
  rw [xchB_zero] at hs
  exact ⟨_, loopInv_step (sR_lt hlo) hi hn hn4 hn8, hs⟩

/-! ## The comparator on the range -/

/-- Element `d + p` of the range after `j` swaps is the entry's element `d + σ p`. -/
theorem row_net {Gc : Nat → Nat → Byte} (hi : LoopInv cfg (G0 cfg m) (sS m D) (sR m D) D k Gc)
    {p : Nat} (hp : p < n) :
    row cfg.E (xchB 0 0 0 (netG (dec m D k) n (sg m D k n j) Gc)) (dec m D k + p) =
      row cfg.E (G0 cfg m) (dec m D k + sg m D k n j p) := by
  rw [xchB_zero, row_netG _ _ hp]
  unfold row; congr 1; funext o; exact hi.2 _ _ (Nat.le_add_right _ _)

theorem net_call_pre (h : Pre cfg m) (hc : Common cfg m mh) (hlo : LoopOk m k D)
    (hn : RangeN m k D n) (hi : NetItems m mh k D n j 0 0 0) {x y : Nat} (hx : x < n) (hy : y < n)
    (hxy : x ≠ y) (ha0 : mh.reg 10 = ptr m + w (cfg.E * (dec m D k + y)))
    (ha1 : mh.reg 11 = ptr m + w (cfg.E * (dec m D k + x))) (hra : RetAligned mh) :
    BaLessThan.PreAt imageC mh ∧ Ctx := by
  obtain ⟨Gc, -, hs⟩ := hi
  exact call_pre h hc hs (pos_lt_len hlo hn hy) (pos_lt_len hlo hn hx) (by omega) ha0 ha1 hra

theorem net_call_post {m'' : Machine} (h : Pre cfg m) (hc : Common cfg m mh) (hlo : LoopOk m k D)
    (hn : RangeN m k D n) (hi : NetItems m mh k D n j 0 0 0) {x y : Nat} (hx : x < n) (hy : y < n)
    (ha0 : mh.reg 10 = ptr m + w (cfg.E * (dec m D k + y)))
    (ha1 : mh.reg 11 = ptr m + w (cfg.E * (dec m D k + x)))
    (hp : BaLessThan.Post mh m'' ∧ Fn.Preserved mh m'') :
    Common cfg m m'' ∧ NetItems m m'' k D n j 0 0 0 ∧
      m''.reg 10 = BaLessThan.res (ltAt m k D n j x y) ∧
      m''.pc = (mh.reg 1 &&& ~~~(1 : Word)) ∧ ∀ i ∈ calleeSaved, m''.reg i = mh.reg i := by
  obtain ⟨Gc, hinv, hs⟩ := hi
  have hq := call_post h hc hs (pos_lt_len hlo hn hy) (pos_lt_len hlo hn hx) ha0 ha1 hp
  refine ⟨hq.1, ⟨Gc, hinv, hq.2.1⟩, ?_, hq.2.2.2⟩
  rw [hq.2.2.1, row_net hinv hy, row_net hinv hx]; rfl

/-! ## Cut facts from a form -/

theorem cutF_of_net {pc n : Nat} {ph : Ph} {rs ss : List (Nat × NT)}
    (hA : (netF pc n ph rs ss).A m mh) :
    Env.WF (envF cfg m mh) (SF cfg) ∧ Match (envF cfg m mh) (SF cfg) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨k, D, kb, hpre, hpc, hcom, -⟩ := netF_iff.mp hA
  exact ⟨(cutF_facts hpre hcom).1, (cutF_facts hpre hcom).2, hcom.1, hpc⟩

theorem cutW_of_net {pc n j lo off x y : Nat} {rs ss : List (Nat × NT)}
    (hxy : (network n)[j]! = (x, y)) (hlo32 : lo < 32) (hlo2 : lo ≠ 2) (hlo8 : lo ≠ 8)
    (hA : (netF pc n (.swp j lo off) rs ss).A m mh) :
    Env.WF (envWd cfg lo off (y - x) m mh) (SWd cfg lo off (y - x)) ∧
      Match (envWd cfg lo off (y - x) m mh) (SWd cfg lo off (y - x)) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨k, D, kb, hpre, hpc, hcom, hlo, hn, -, ⟨hj, -, hkb, Gc, -, hs⟩, hr, -⟩ := netF_iff.mp hA
  simp only [Ph.regs, RegsAre] at hr
  rw [hxy] at hs hr
  have hb := network_bounds n (network n)[j] (List.getElem_mem hj)
  have hlt := network_lt n (network n)[j] (List.getElem_mem hj)
  rw [← getElem_bang hj, hxy] at hb hlt
  have hn' : RangeN m k D n := hn.resolve_left (by intro h0; subst h0; simp [network] at hj)
  simp only at hr
  have hbase : mh.reg (Fin.ofNat 32 lo) - w off =
      ptr m + w (cfg.E * (dec m D k + x) + kb) := by
    rw [hr.1]; exact sub_off _ _ _ _
  have := cutWd_facts (c := cfg) (a := dec m D k + x) (b := dec m D k + y) (k := kb) hpre hcom
    hlo32 hlo2 hlo8 (by omega) (pos_lt_len hlo hn' hb.2) hkb hs hbase
  rw [show dec m D k + y - (dec m D k + x) = y - x by omega] at this
  exact ⟨this.1, this.2, hcom.1, hpc⟩

/-! ## Budgets -/

theorem bN_eq {rd L d : Nat} (h : mh.reg (Fin.ofNat 32 rd) = w d) (hd : d < 2 ^ 64) :
    bN rd L m mh = netB (len m) d + L := by
  unfold bN; rw [h]; simp [w, Nat.mod_eq_of_lt hd]

/-- Two item addresses of the range differ by `E·(b - a) + (o₂ - o₁)`. -/
theorem item_sub (h : Pre cfg m) (hlo : LoopOk m k D) (hn : RangeN m k D n) {a b o₁ o₂ : Nat}
    (hb : b < n) (hab : cfg.E * a + o₁ ≤ cfg.E * b + o₂) (ho₂ : o₂ ≤ cfg.E) :
    (ptr m + w (cfg.E * (dec m D k + b) + o₂) - (ptr m + w (cfg.E * (dec m D k + a) + o₁))).toNat =
      cfg.E * b + o₂ - (cfg.E * a + o₁) := by
  have hfit := pre_hfit h
  have hp := pos_lt_len hlo hn hb
  have h1 : cfg.E * (dec m D k + b) + o₂ ≤ cfg.E * len m := by
    have := Nat.mul_le_mul_left cfg.E (show dec m D k + b + 1 ≤ len m by omega)
    simp only [Nat.mul_add, Nat.mul_one] at this ⊢; omega
  have h2 : cfg.E * (dec m D k + a) + o₁ ≤ cfg.E * (dec m D k + b) + o₂ := by
    rw [Nat.mul_add, Nat.mul_add]; omega
  rw [BitVec.toNat_sub, toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]
  rw [Nat.mul_add, Nat.mul_add] at *
  have : 2 ^ 64 - ((ptr m).toNat + (cfg.E * dec m D k + cfg.E * a + o₁)) +
      ((ptr m).toNat + (cfg.E * dec m D k + cfg.E * b + o₂)) =
      2 ^ 64 + (cfg.E * b + o₂ - (cfg.E * a + o₁)) := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- `sp` and `s0` kept by a run whose state keeps them (`SF`: frame region 0; `SWd`: 1). -/
theorem sp_s0_kept {env : Env} {lS : SState} {fr : Nat} (hc : Common cfg m mh)
    (hm : Match env lS m') (hb : env.base fr = frame cfg m)
    (h2 : lS.reg 2 = .ptr fr 0) (h8 : lS.reg 8 = .ptr fr cfg.fs) :
    m'.reg 2 = mh.reg 2 ∧ m'.reg 8 = mh.reg 8 := by
  obtain ⟨-, hs2, hs8, -⟩ := hc
  constructor
  · rw [← hm.regs 2]; show Sym.eval _ (lS.reg 2) = _; rw [h2]; simp [Sym.eval, hb, hs2]
  · rw [← hm.regs 8]; show Sym.eval _ (lS.reg 8) = _
    rw [h8, hs8]; simp only [Sym.eval, hb]; unfold frame; exact ofInt_cancel _ _

/-- A run from `SF` that writes the frame only, not its saved slots: `Common`, the items kept. -/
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


/-! ## Glue for the register and slot checks (`C10553/NetCheck.lean`) -/

theorem len_lt (h : Pre cfg m) : len m < 2 ^ 26 := by
  have := h.2.2.2.1; simp only [cfgE] at this; omega

/-- The order bytes a position can hold only one value of after `j` swaps. -/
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

/-- The order bytes at positions `a`, `b` compared by `bltu`/`bgeu` on their registers. -/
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

/-- The order byte at `a` is below that at `b` when every value `a` can hold is below every
value `b` can hold (`reach`, by `decide`). -/
theorem ord_lt_of_reach {a b : Nat}
    (h : ((reach ((network n).take j) a).all fun u => (reach ((network n).take j) b).all fun v => u < v) = true) :
    sg m D k n j a < sg m D k n j b := by
  have ha := runNet_mem_reach (ltc (keysAt cfg (G0 cfg m) (dec m D k))) ((network n).take j) a
  have hb := runNet_mem_reach (ltc (keysAt cfg (G0 cfg m) (dec m D k))) ((network n).take j) b
  have := List.all_eq_true.mp (List.all_eq_true.mp h _ ha) _ hb
  simpa using this

/-- The swap loop's register at byte 0 is an `NT.item`. -/
theorem phregs_swp {kb j lo off x y : Nat} (hxy : (network n)[j]! = (x, y)) (hkb : kb = 0) :
    Ph.regs m k D n kb (.swp j lo off) = [(lo, NT.eval m k D n j (.item x off))] := by
  subst hkb; simp [Ph.regs, NT.eval, hxy]

theorem regsAre_get {l : List (Nat × Word)} (h : RegsAre m l) {r : Nat} {v : Word} (hm : (r, v) ∈ l) :
    m.reg (Fin.ofNat 32 r) = v := Regs.get (regsAre_iff.mp h) hm

/-! ## Across a comparator call -/

/-- Registers the comparator keeps (`calleeSaved`). -/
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

/-- The comparator writes below our frame only: our frame slots are kept. -/
theorem slots_call {m'' : Machine} {L : List (Nat × NT)} {f : NT → Word} (h : Pre cfg m)
    (hc : Common cfg m m') (hp : BaLessThan.Post m' m'' ∧ Fn.Preserved m' m'')
    (hs : SlotsAre m' (frame cfg m) (L.map fun p => (p.1, f p.2)))
    (hL : (L.all fun p => decide (p.1 + 8 ≤ 54800)) = true) :
    SlotsAre m'' (frame cfg m) (L.map fun p => (p.1, f p.2)) := by
  have hso := hp.1.2.1
  have h2 := hc.2.1
  have hfr : BaLessThan.frame m' = low cfg m := by
    unfold BaLessThan.frame; rw [h2]; exact low_eq h
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  have keep : ∀ j < cfg.fs, m''.mem (frame cfg m + w j) = m'.mem (frame cfg m + w j) := by
    intro j hj
    apply hso
    rw [hfr]; unfold InRange
    rw [frame_addr h hj]
    simp only [BaLessThan.fs, cfg_fs, cfg_stack] at *
    omega
  induction L with
  | nil => trivial
  | cons p L ih =>
    obtain ⟨o, v⟩ := p
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs hL
    obtain ⟨h1, h2'⟩ := hs
    exact ⟨h1.keep fun t ht => keep _ (by rw [cfg_fs]; omega), ih h2' hL.2⟩

end

end ZesuExec.Fn.SortBlock.C10553
