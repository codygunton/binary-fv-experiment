import ZesuExec.Fn.SortBlock.C9057.Ip1Leaves
import ZesuExec.Fn.SortBlock.C9057.Ip2Forms
import ZesuExec.Fn.SortBlock.C9057.LvElemFacts
import ZesuExec.Fn.SortBlock.Ip1Model

/-!
# `sort.block.block__anon_9057`: the buffer search's leaf library (S28, P1)

* `ip_strict`: with distinct keys, range 0 of the level (`[0, L)`) strictly increasing (as
  `C10553/Ip1Lib.lean`);
* the comparator on the frame copy at 12760 (`a0`) and an item (`a1`): `callV_pre`, `callV_post`;
* the run from `B9057+0x2640` (`SEi`): its three stores copy region 1 (the item) to frame 12760
  (`eiStep`), giving `Common`, the slots below 12760, the items and the copy (`eiCopy`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Sorted)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR)

set_option maxRecDepth 8000

/-! ## Distinct keys -/

/-- With distinct keys, two elements `x < y < L` of range 0 at the level's start compare `true`. -/
theorem ip_strict {m : Machine} {g D x y : Nat} {G1 : Nat → Nat → Byte} (hp : Pre cfg m)
    (hl : LvOk m g D) (hi : MInv cfg (G0 cfg m) (len m / D) (len m % D) D g G1) (hxy : x < y)
    (hy : y < lS m D g) : ltR G1 x y = true := by
  have hd : KeysDistinct cfg m := hp.2.2.2.2.2.2.2.2.1 rfl
  obtain ⟨hD, h4, h8, -, hg, hgD, -⟩ := hl
  have hR : len m % D < D := Nat.mod_lt _ hD
  have hlen : D * (len m / D) + len m % D = len m := Nat.div_add_mod _ _
  have hs : Sorted cfg.key (rowsAt cfg.E G1 0 (lS m D g)) := by
    have := hi.2 0 (by omega)
    simpa [lvRows, lv, decAt_zero] using this
  have hLle : lS m D g ≤ len m := by
    rw [← hlen, ← decAt_D hR]; exact decAt_mono hR (by omega)
  have hall : ((rowsAt cfg.E G1 0 (len m)).map cfg.key).Nodup := by
    have hp0 := hi.1
    rw [hlen] at hp0
    refine nodup_keys_perm hp0 ?_
    have : elems cfg m (ptr m) (len m) = rowsAt cfg.E (G0 cfg m) 0 (len m) := by
      simp [elems, rowsAt, elem, row, G0, Fn.Rotate.bytesOf]
    rw [← this]; exact hd
  have hsub : ((rowsAt cfg.E G1 0 (lS m D g)).map cfg.key).Nodup := by
    rw [show len m = lS m D g + (len m - lS m D g) by omega, rowsAt_add, List.map_append] at hall
    exact (List.nodup_append.mp hall).1
  have := strict_rows hs hsub hxy hy
  simpa [ltR] using this

/-! ## Words -/

theorem w_beq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (w a == w b) = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro e; have := congrArg BitVec.toNat e
    simpa [w, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
  · rintro rfl; rfl

theorem w_bne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (w a != w b) = !decide (a = b) := by
  rw [bne, w_beq ha hb]

theorem wdivN {x u : Nat} (hx : x < 2 ^ 64) (hu : u < 2 ^ 64) : w x / w u = w (x / u) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_udiv, w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hu]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]

theorem w_ne0 {x : Nat} (hx : x < 2 ^ 64) (h0 : 0 < x) : w x ≠ 0 := by
  intro h; have := congrArg BitVec.toNat h; simp [w, Nat.mod_eq_of_lt hx] at this; omega

theorem rN1_w {mh : Machine} {r x : Nat} (h : mh.reg (Fin.ofNat 32 r) = w x) (hx : x < 2 ^ 64) :
    rN1 mh r = x := by
  unfold rN1; rw [h]; simp [w, Nat.mod_eq_of_lt hx]

theorem log2_lt28 {x : Nat} (h : x < 2 ^ 28) : Nat.log2 x < 28 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [Nat.log2_zero]
  · exact (Nat.log2_lt (by omega)).2 h

theorem w_cmp1 (x : Word) : (((1 : Word) &&& 1#64) + 18446744073709551615#64) &&& x = 0#64 := by
  rw [show ((1 : Word) &&& 1#64) + 18446744073709551615#64 = 0#64 by decide, BitVec.zero_and]

theorem w_sub' {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 64) : w a - w b = w (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [w, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h ha)]
  omega

theorem w_srl1 {x : Nat} (hx : x < 2 ^ 64) : w x >>> ((BitVec.ofNat 64 1).toNat % 64) = w (x / 2) := by
  rw [show (BitVec.ofNat 64 1).toNat % 64 = 1 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, w, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hx]
  have : x / 2 ^ 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  rw [Nat.mod_eq_of_lt (by simpa using this)]

/-! ## Sizes -/

section
variable {m : Machine} {g D s : Nat}

/-- The sizes of the search. -/
theorem i2_sizes (hp : Pre cfg m) (hl : LvOk m g D) (hL : 512 ≤ lS m D g) (hs : IsSqrt (lS m D g) s) :
    21 < s ∧ 2 ≤ iB m D g s ∧ 2 * iB m D g s ≤ lS m D g ∧
      iF m D g s = (if s ≤ 512 then iB m D g s else 2 * iB m D g s) ∧ iB m D g s ≤ iF m D g s ∧
      iF m D g s ≤ lS m D g ∧ lS m D g < len m ∧ len m < 2 ^ 28 ∧ s ≤ lS m D g := by
  have h21 := sqrt_ge hs hL
  have h2 := two_buf_le hs hL
  have hb := C10553.lS_bounds hl
  have hlen := lvLen hp
  have hss : s ≤ s * s := Nat.le_mul_self s
  have hd : 1 ≤ lS m D g / s := (Nat.le_div_iff_mul_le (by omega)).2 (by have := hs.1; omega)
  refine ⟨h21, by simp only [iB, ipBuf]; omega, h2, rfl, ipBuf_le_find, ipFind_le hs hL, hb.2,
    hlen, by have := hs.1; omega⟩

/-- `skip` at count `a`: at least one, at most `L - a`. -/
theorem iSk_bounds {a : Nat} (ha : a < iF m D g s) (hF : iF m D g s ≤ lS m D g) :
    1 ≤ iSk m D g s a ∧ iSk m D g s a ≤ lS m D g - a :=
  ⟨skip_pos (by omega) (by omega), Nat.div_le_self _ _⟩

/-- `bI1` read off slot 112 (the slots of `.fc`). -/
theorem bI1_fc {mh : Machine} (hs : SlotsAre mh (frame cfg m) (I1.slots m g D s .fc))
    (hlv : LvOk m g D) (hl : len m < 2 ^ 28) :
    bI1 m mh = 2 ^ 56 * (31 - Nat.log2 (lS m D g)) + 2 ^ 20 + 2 ^ 53 + 2 ^ 27 * len m + 2 ^ 21 :=
  bI1_of hs hlv hl

end

/-- At `B9057+0x26c0` the comparison `lt(value, items[a + skip - 1])` returned true (distinct keys). -/
theorem fr_res {pc : Nat} {m mh : Machine} (hA : (i2F pc .fr).A m mh) : mh.reg 10 = 1 := by
  obtain ⟨g, D, s, a, b, hpre, -, -, hlv, hL, -, hP, -⟩ := i2F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF⟩ := hL
  have hz := i2_sizes hpre hlv hL5 hsq
  have hk := iSk_bounds haF hz.2.2.2.2.2.1
  obtain ⟨G1, hi, -, -, h10⟩ := hP
  rw [h10, ip_strict hpre hlv hi (by omega) (by omega)]; rfl

/-- At `B9057+0x2778` the comparison `lt(value, items[a + b/2])` returned true (distinct keys). -/
theorem br_res {pc : Nat} {m mh : Machine} (hA : (i2F pc .br).A m mh) : mh.reg 10 = 1 := by
  obtain ⟨g, D, s, a, b, hpre, -, -, hlv, hL, -, hP, -⟩ := i2F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, hb1, hbk⟩ := hL
  have hz := i2_sizes hpre hlv hL5 hsq
  have hk := iSk_bounds haF hz.2.2.2.2.2.1
  obtain ⟨G1, hi, -, -, h10⟩ := hP
  rw [h10, ip_strict hpre hlv hi (by omega) (by omega)]; rfl

/-! ## The comparator on the frame copy and an item -/

section
variable {m mh m'' : Machine}

/-- An address in the frame copy (12760 … 12784). -/
theorem vcpN (h : Pre cfg m) {j : Nat} (hj : j ≤ 24) :
    (frame cfg m + w 12760 + w j).toNat = (low cfg m).toNat + 448 + 12760 + j := by
  rw [add_w_add, frame_low h, add_w_add, lowN h (by rw [cfg_stack]; omega)]; omega

theorem vcp_field (h : Pre cfg m) {G : Nat → Nat → Byte} {x : Nat} (hv : VCp m mh G x) :
    AeLessThan.FieldOk mh (frame cfg m + w 12760) := by
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  refine ⟨?_, fun j hj => ?_⟩
  · rw [show (frame cfg m + w 12760 + AeLessThan.w AeLessThan.off) = frame cfg m + w 12760 + w 4 from rfl,
      vcpN h (by decide)]
    simp only [Machine.readable, Machine.inRange, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    right
    rw [cfg_stack] at hl hlo
    simp only [AeLessThan.klen, Layout.ramLo, Layout.ramHi] at *
    omega
  · rw [add_w_add]
    have := slice_some hv (q := 4 + j) (by simp only [AeLessThan.off, AeLessThan.klen, cfgE] at *; omega)
    simpa [AeLessThan.off] using this

/-- The comparator's `Pre` on the frame copy (`a0`) and item `e` (`a1`). -/
theorem callV_pre (h : Pre cfg m) (hc : Common cfg m mh) {G : Nat → Nat → Byte} {e x : Nat}
    (hI : SliceIs cfg.E (len m) (ptr m) mh G) (he : e < len m) (hv : VCp m mh G x)
    (ha0 : mh.reg 10 = frame cfg m + w 12760) (ha1 : mh.reg 11 = ptr m + w (cfg.E * e))
    (hra : RetAligned mh) : AeLessThan.PreAt imageC mh ∧ Ctx := by
  refine ⟨?_, h.ctx⟩
  have hfr := lt_frame h hc
  obtain ⟨hl, hf, hlo, hhi, hal⟩ := pre_stack h
  have hsp : mh.reg 2 = low cfg m + w 448 := hc.2.1.trans (frame_low h)
  have hsN := lowN h (j := 448) (by decide)
  have hfN := lowN h (j := 240) (by decide)
  have hd := items_stack h
  have r1 := vcpN h (j := AeLessThan.off) (by decide)
  have r0 := itemN h he (j := AeLessThan.off) (by decide)
  have hlt : cfg.E * e + 24 ≤ cfg.E * len m := by simp only [cfgE] at *; omega
  rw [cfg_stack] at hl hlo hd
  have e2 : (mh.reg 2).toNat = (low cfg m).toNat + 448 := by rw [hsp, hsN]
  refine ⟨hc.1, ⟨?_, ?_, ?_, fun j hj => ?_⟩, hra, ha0 ▸ vcp_field h hv, ha1 ▸ field_ok h hI he, ?_, ?_, ?_⟩
  · simp only [Layout.ramLo, Layout.ramHi, AeLessThan.fs] at hlo hhi ⊢; omega
  · simp only [Layout.ramLo, Layout.ramHi, AeLessThan.fs] at hlo hhi ⊢; omega
  · simp only [Layout.ramLo, Layout.ramHi, AeLessThan.fs] at hlo hhi ⊢; omega
  · show (mh.mem (AeLessThan.frame mh + w j)).isSome = true
    rw [hfr, add_w_add]
    exact hc.2.2.2.2.1 _ (by simp only [AeLessThan.fs] at hj; simp only [cfg_stack]; omega)
  · unfold Disjoint; dsimp only; rw [ha0, ha1, r1, add_w_add, r0]
    simp only [AeLessThan.off, AeLessThan.klen, cfgE] at *
    omega
  · unfold Disjoint; dsimp only; rw [ha0, r1, hfr, hfN]
    simp only [AeLessThan.off, AeLessThan.klen, AeLessThan.fs, cfgE] at *
    omega
  · unfold Disjoint; dsimp only; rw [ha1, add_w_add, r0, hfr, hfN]
    simp only [AeLessThan.off, AeLessThan.klen, AeLessThan.fs, cfgE] at *
    omega

/-- After the comparator on the frame copy (`a0`) and item `e` (`a1`): `Common`, the result, the
return address, the callee-saved registers, every frame byte and the items kept. -/
theorem callV_post (h : Pre cfg m) (hc : Common cfg m mh) {G : Nat → Nat → Byte} {e x : Nat}
    (hI : SliceIs cfg.E (len m) (ptr m) mh G) (he : e < len m) (hv : VCp m mh G x)
    (ha0 : mh.reg 10 = frame cfg m + w 12760) (ha1 : mh.reg 11 = ptr m + w (cfg.E * e))
    (hp : AeLessThan.Post mh m'' ∧ Fn.Preserved mh m'') :
    Common cfg m m'' ∧ m''.reg 10 = AeLessThan.res (ltR G x e) ∧
      m''.pc = (mh.reg 1 &&& ~~~(1 : Word)) ∧ (∀ i ∈ calleeSaved, m''.reg i = mh.reg i) ∧
      (∀ j < cfg.fs, m''.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) ∧
      ∀ e < len m, ∀ o < cfg.E, m''.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)) := by
  obtain ⟨⟨⟨hpc, hcs⟩, hso, h10⟩, hpr⟩ := hp
  have hfr := lt_frame h hc
  have hfN := lowN h (j := 240) (by decide)
  have hR : ∀ a, InRange (AeLessThan.frame mh) AeLessThan.fs a →
      InRange (low cfg m) (cfg.stack - cfg.fs) a := fun a ha => by
    rw [hfr] at ha; unfold InRange at *; rw [hfN] at ha
    simp only [AeLessThan.fs, cfg_stack, cfg_fs] at *; omega
  have hmono : ∀ a, InRange (low cfg m) (cfg.stack - cfg.fs) a → InRange (low cfg m) cfg.stack a :=
    fun a ha => by unfold InRange at *; omega
  have hframe : ∀ j < cfg.fs, m''.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
    intro j hj
    refine hso _ fun hr => ?_
    have hj' : j < 13104 := by rw [cfg_fs] at hj; exact hj
    rw [hfr] at hr; unfold InRange at hr
    rw [hfN, frame_low h, add_w_add, lowN h (j := 448 + j) (by rw [cfg_stack]; omega)] at hr
    simp only [AeLessThan.fs] at hr; omega
  refine ⟨common_call h hc hR hso hpr (hcs 2 (by decide)) (hcs 8 (by decide)), ?_, hpc, hcs,
    hframe, fun e he o ho => hso _ fun ha =>
      items_not_stack h (in_items h he ho) (hmono _ (hR _ ha))⟩
  rw [h10, ha0, ha1, key_at hI he]
  have k2 := key_at hv (e := 0) (by decide)
  rw [show frame cfg m + w 12760 + w (cfg.E * 0) = frame cfg m + w 12760 by simp] at k2
  rw [k2]; rfl

/-- The frame copy kept by a run or call keeping the frame. -/
theorem vcp_keep {m' : Machine} {G : Nat → Nat → Byte} {x : Nat}
    (hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) (hv : VCp m mh G x) :
    VCp m m' G x :=
  hv.keep fun e he o ho => by
    rw [add_w_add]; exact hk _ (by simp only [cfg_fs, cfgE] at *; omega)

/-- Frame slots kept by a call keeping the frame. -/
theorem slots_keepF {m' : Machine} {L : List (Nat × Word)}
    (hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j))
    (hL : (L.all fun p => decide (p.1 + 8 ≤ 13104)) = true) (hs : SlotsAre mh (frame cfg m) L) :
    SlotsAre m' (frame cfg m) L := by
  induction L with
  | nil => trivial
  | cons p L ih =>
    obtain ⟨o, v⟩ := p
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hL
    exact ⟨hs.1.keep fun t ht => hk _ (by rw [cfg_fs]; omega), ih hL.2 hs.2⟩

end

/-- Callee-saved registers across a call. -/
theorem regs_saved {m' m'' : Machine} (hcs : ∀ i ∈ calleeSaved, m''.reg i = m'.reg i) :
    ∀ {l : List (Nat × Word)}, (l.all fun p => decide (p.1 ∈ [9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27])) = true →
      RegsAre m' l → RegsAre m'' l
  | [], _, _ => trivial
  | (r, v) :: l, hk, ⟨h1, h2⟩ => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hk
    refine ⟨?_, regs_saved hcs hk.2 h2⟩
    rw [← h1]
    have := hk.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> exact hcs _ (by decide)

/-! ## The frame copy of `items[a - 1]` (`B9057+0x2640`, `SEi`) -/

/-- The run's three stores (newest first). -/
def cpF : List Write :=
  [⟨0, 12776, 8, .init 1 16 8⟩, ⟨0, 12768, 8, .init 1 8 8⟩, ⟨0, 12760, 8, .init 1 0 8⟩]

theorem byteOf_init8' {env : Env} {r off t : Nat} (ht : t < 8) :
    byteOf ((Sym.init r off 8).eval env) t = env.byte0 r (off + t) := by
  simp only [Sym.eval]
  rw [byteOf_ofBytesLE _ (by rw [byteList_length]; exact Nat.le_refl _) t (by rw [byteList_length]; exact ht),
    MergeInPlace.byteList_getElem']

theorem memByte_cpF {env : Env} {j : Nat} (hj : j < 24) : memByte env cpF 0 (12760 + j) = env.byte0 1 j := by
  unfold memByte cpF
  by_cases h1 : 16 ≤ j
  · simp [List.find?, Write.covers, show 12776 ≤ 12760 + j by omega, show 12760 + j < 12784 by omega]
    rw [byteOf_init8' (by omega), show 16 + (12760 + j - 12776) = j by omega]
  by_cases h2 : 8 ≤ j
  · simp [List.find?, Write.covers, show ¬ 12776 ≤ 12760 + j by omega, show 12768 ≤ 12760 + j by omega,
      show 12760 + j < 12776 by omega]
    rw [byteOf_init8' (by omega), show 8 + (12760 + j - 12768) = j by omega]
  · simp [List.find?, Write.covers, show ¬ 12776 ≤ 12760 + j by omega, show ¬ 12768 ≤ 12760 + j by omega,
      show 12760 + j < 12768 by omega]
    rw [byteOf_init8' (by omega)]; congr 1; omega

theorem memByte_cpF_out {env : Env} {j : Nat} (hj : j < 12760 ∨ 12784 ≤ j) :
    memByte env cpF 0 j = env.byte0 0 j := by
  unfold memByte cpF
  rcases hj with hj | hj
  · simp [List.find?, Write.covers, show ¬ 12776 ≤ j by omega, show ¬ 12768 ≤ j by omega,
      show ¬ 12760 ≤ j by omega]
  · simp [List.find?, Write.covers, show ¬ j < 12776 + 8 by omega, show ¬ j < 12768 + 8 by omega,
      show ¬ j < 12760 + 8 by omega]

section
variable {m mh m' : Machine} {lS : SState}

/-- The copy: frame 12760 … 12784 holds region 1's bytes, the rest of the frame and everything
outside it kept. -/
theorem eiStep (h : Pre cfg m) (hc : Common cfg m mh) (hm : Match (envEi m mh) lS m')
    (hso : SameOutside (InWritable (envEi m mh) SEi) mh m') (hreg : lS.regions.length = 2)
    (hw : lS.mem = cpF) :
    (∀ o < 24, m'.mem (frame cfg m + w (12760 + o)) =
      some ((mh.mem (ptr m + w (24 * (mh.reg (Fin.ofNat 32 21)).toNat) + w o)).getD 0)) ∧
    (∀ j < cfg.fs, j < 12760 ∨ 12784 ≤ j → m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) ∧
    ∀ x, (¬ ∃ j < cfg.fs, x = frame cfg m + w j) → m'.mem x = mh.mem x := by
  have hb0 : (envEi m mh).base 0 = frame cfg m := by simp [envEi, entryEnv, Env.base]
  refine ⟨fun o ho => ?_, fun j hj hout => ?_, fun x hx => ?_⟩
  · have := hm.mem 0 (12760 + o) (by omega) (by simp [envEi, entryEnv, Env.size, cfg_fs]; omega)
    rw [hw, memByte_cpF ho, hb0] at this
    rw [this]
    simp [envEi, entryEnv, Env.byte0, Env.base]
  · have := hm.mem 0 j (by omega) (by simpa [envEi, entryEnv, Env.size] using hj)
    rw [hw, memByte_cpF_out hout, hb0] at this
    rw [this]
    simp only [Env.byte0, envEi, entryEnv, List.getD_cons_zero]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (el_frame h hc hj)
    simp [hb]
  · by_cases hW : InWritable (envEi m mh) SEi x
    · obtain ⟨r, R, j, hR, hRw, hj, rfl⟩ := hW
      rcases (show r = 0 ∨ r = 1 ∨ 2 ≤ r by omega) with rfl | rfl | hr
      · exact absurd ⟨j, by simpa [envEi, entryEnv, Env.size] using hj, by rw [hb0]⟩ hx
      · simp [SEi, entryState, elemR] at hR; subst hR; simp at hRw
      · simp [SEi, entryState, List.getElem?_eq_none (show [frameR cfg, elemR].length ≤ r by
          simp; omega)] at hR
    · exact hso x hW

end

end ZesuExec.Fn.SortBlock.C9057
