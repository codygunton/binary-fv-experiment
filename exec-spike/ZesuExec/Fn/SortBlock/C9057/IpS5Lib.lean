import ZesuExec.Fn.SortBlock.C9057.Ip1Leaves10
import ZesuExec.Fn.SortBlock.C9057.IpCuts

/-!
# `sort.block.block__anon_9057`: segment 5's leaf library (S33)

The comparator on an item (`a0`) and the redistribution's frame copy of `items[bS]` at frame offset
12944 (`a1`, `-0xa0(s0)`): `callR_pre`, `callR_post` (as `Ip1Leaves4.lean`'s `callX_*` at 12808).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR w_ult w_add)

set_option maxRecDepth 8000

section
variable {m mh m'' : Machine}

theorem vcrN (h : Pre cfg m) {j : Nat} (hj : j ≤ 24) :
    (frame cfg m + w 12944 + w j).toNat = (low cfg m).toNat + 448 + 12944 + j := by
  rw [add_w_add, frame_low h, add_w_add, lowN h (by rw [cfg_stack]; omega)]; omega

theorem vcr_field (h : Pre cfg m) {G : Nat → Nat → Byte} {x : Nat} (hv : ValIs9 m mh G x) :
    AeLessThan.FieldOk mh (frame cfg m + w 12944) := by
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  refine ⟨?_, fun j hj => ?_⟩
  · rw [show (frame cfg m + w 12944 + AeLessThan.w AeLessThan.off) = frame cfg m + w 12944 + w 4 from rfl,
      vcrN h (by decide)]
    simp only [Machine.readable, Machine.inRange, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    right
    rw [cfg_stack] at hl hlo
    simp only [AeLessThan.klen, Layout.ramLo, Layout.ramHi] at *
    omega
  · rw [add_w_add]
    have := slice_some hv (q := 4 + j) (by simp only [AeLessThan.off, AeLessThan.klen, cfgE] at *; omega)
    simpa [AeLessThan.off] using this

/-- The comparator's `Pre` on item `e` (`a0`) and the frame copy at 12944 (`a1`). -/
theorem callR_pre (h : Pre cfg m) (hc : Common cfg m mh) {G : Nat → Nat → Byte} {e x : Nat}
    (hI : SliceIs cfg.E (len m) (ptr m) mh G) (he : e < len m) (hv : ValIs9 m mh G x)
    (ha0 : mh.reg 10 = ptr m + w (cfg.E * e)) (ha1 : mh.reg 11 = frame cfg m + w 12944)
    (hra : RetAligned mh) : AeLessThan.PreAt imageC mh ∧ Ctx := by
  refine ⟨?_, h.ctx⟩
  have hfr := lt_frame h hc
  obtain ⟨hl, hf, hlo, hhi, hal⟩ := pre_stack h
  have hsp : mh.reg 2 = low cfg m + w 448 := hc.2.1.trans (frame_low h)
  have hsN := lowN h (j := 448) (by decide)
  have hfN := lowN h (j := 240) (by decide)
  have hd := items_stack h
  have r1 := vcrN h (j := AeLessThan.off) (by decide)
  have r0 := itemN h he (j := AeLessThan.off) (by decide)
  have hlt : cfg.E * e + 24 ≤ cfg.E * len m := by simp only [cfgE] at *; omega
  rw [cfg_stack] at hl hlo hd
  have e2 : (mh.reg 2).toNat = (low cfg m).toNat + 448 := by rw [hsp, hsN]
  refine ⟨hc.1, ⟨?_, ?_, ?_, fun j hj => ?_⟩, hra, ha0 ▸ field_ok h hI he, ha1 ▸ vcr_field h hv, ?_, ?_, ?_⟩
  · simp only [Layout.ramLo, Layout.ramHi, AeLessThan.fs] at hlo hhi ⊢; omega
  · simp only [Layout.ramLo, Layout.ramHi, AeLessThan.fs] at hlo hhi ⊢; omega
  · simp only [Layout.ramLo, Layout.ramHi, AeLessThan.fs] at hlo hhi ⊢; omega
  · show (mh.mem (AeLessThan.frame mh + w j)).isSome = true
    rw [hfr, add_w_add]
    exact hc.2.2.2.2.1 _ (by simp only [AeLessThan.fs] at hj; simp only [cfg_stack]; omega)
  · unfold Disjoint; dsimp only; rw [ha0, ha1, r1, add_w_add, r0]
    simp only [AeLessThan.off, AeLessThan.klen, cfgE] at *
    omega
  · unfold Disjoint; dsimp only; rw [ha0, add_w_add, r0, hfr, hfN]
    simp only [AeLessThan.off, AeLessThan.klen, AeLessThan.fs, cfgE] at *
    omega
  · unfold Disjoint; dsimp only; rw [ha1, r1, hfr, hfN]
    simp only [AeLessThan.off, AeLessThan.klen, AeLessThan.fs, cfgE] at *
    omega

/-- After the comparator on item `e` (`a0`) and the frame copy at 12944 (`a1`). -/
theorem callR_post (h : Pre cfg m) (hc : Common cfg m mh) {G : Nat → Nat → Byte} {e x : Nat}
    (hI : SliceIs cfg.E (len m) (ptr m) mh G) (he : e < len m) (hv : ValIs9 m mh G x)
    (ha0 : mh.reg 10 = ptr m + w (cfg.E * e)) (ha1 : mh.reg 11 = frame cfg m + w 12944)
    (hp : AeLessThan.Post mh m'' ∧ Fn.Preserved mh m'') :
    Common cfg m m'' ∧ m''.reg 10 = AeLessThan.res (ltR G e x) ∧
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
  rw [show frame cfg m + w 12944 + w (cfg.E * 0) = frame cfg m + w 12944 by simp] at k2
  rw [k2]; rfl

theorem vcr_keep {m' : Machine} {G : Nat → Nat → Byte} {x : Nat}
    (hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) (hv : ValIs9 m mh G x) :
    ValIs9 m m' G x :=
  hv.keep fun e he o ho => by
    rw [add_w_add]; exact hk _ (by simp only [cfg_fs, cfgE] at *; omega)

end

/-! ## Budget pieces as numbers -/

section
variable {m mh : Machine}

theorem sl9_of {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) {off v : Nat}
    (hin : (off, w v) ∈ L) (hv : v < 2 ^ 64) : sl9 m mh off = v := by
  unfold sl9; rw [MergeInPlace.u64_frame (SlotsAre.get hs hin)]; simp [w, Nat.mod_eq_of_lt hv]

theorem rg9_of {r x : Nat} (h : mh.reg (Fin.ofNat 32 r) = w x) (hx : x < 2 ^ 64) : rg9 mh r = x := by
  unfold rg9; rw [h]; simp [w, Nat.mod_eq_of_lt hx]

theorem rgN9_of {r x : Nat} (h : mh.reg (Fin.ofNat 32 r) = w (2 ^ 64 - x)) (h0 : 0 < x)
    (hx : x < 2 ^ 64) : rgN9 mh r = x := by
  unfold rgN9; rw [h]
  simp only [w, BitVec.toNat_sub, BitVec.toNat_ofNat, show (0 : Word).toNat = 0 from rfl]
  omega

/-- `bE5` from slot 112. -/
theorem bE5_of {L : List (Nat × Word)} {g D : Nat} (hs : SlotsAre mh (frame cfg m) L)
    (h112 : (112, w (lS m D g)) ∈ L) (hlv : LvOk m g D) (hl : len m < 2 ^ 28) :
    bE5 m mh = 2 ^ 56 * (31 - Nat.log2 (lS m D g)) + 2 ^ 20 := by
  unfold bE5; rw [lvSlS hs h112 hlv hl]

theorem sl9_w {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) {off : Nat} {v : Word}
    (hin : (off, v) ∈ L) : sl9 m mh off = v.toNat := by
  unfold sl9; rw [MergeInPlace.u64_frame (SlotsAre.get hs hin)]

/-- `bRd5` from the `pull` slots. -/
theorem bRd5_of {g D s : Nat} {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) (s5B m g D s ++ L)) :
    bRd5 m mh = 2 ^ 29 * (w (iF m D g s)).toNat + 2 ^ 11 * (w (lS m D (2 * g))).toNat + 2 ^ 11 := by
  unfold bRd5
  rw [sl9_w hs (v := w (iF m D g s)) (by simp [s5B, ipPull]),
    sl9_w hs (v := w (lS m D (2 * g))) (by simp [s5B, ipPull])]

/-- `bE5` from slot 112 of `s5B`. -/
theorem bE5_s5 {g D s : Nat} {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) (s5B m g D s ++ L))
    (hlv : LvOk m g D) (hl : len m < 2 ^ 28) :
    bE5 m mh = 2 ^ 56 * (31 - Nat.log2 (lS m D g)) + 2 ^ 20 :=
  bE5_of hs (by simp [s5B, i1B]) hlv hl

/-- The comparator keeps the caller's frame. -/
theorem call_frame {m'' : Machine} (h : Pre cfg m) (hc : Common cfg m mh)
    (hp : AeLessThan.Post mh m'' ∧ Fn.Preserved mh m'') :
    ∀ j < cfg.fs, m''.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
  obtain ⟨⟨⟨-, -⟩, hso, -⟩, -⟩ := hp
  have hfr := lt_frame h hc
  have hfN := lowN h (j := 240) (by decide)
  intro j hj
  refine hso _ fun hr => ?_
  have hj' : j < 13104 := by rw [cfg_fs] at hj; exact hj
  rw [hfr] at hr; unfold InRange at hr
  rw [hfN, frame_low h, add_w_add, lowN h (j := 448 + j) (by rw [cfg_stack]; omega)] at hr
  simp only [AeLessThan.fs] at hr; omega

/-- The next element's address. -/
theorem ip_next {x : Nat} (hx : 1 ≤ x) (hx' : x < 2 ^ 58) :
    ip m (x - 1) + BitVec.ofNat 64 24 = ptr m + w (cfg.E * x) := by
  rw [ip, BitVec.add_assoc, cfgE]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat]
  omega

/-- `pull[0].range.end` (slot 12712) as a number. -/
theorem sE_of {g D s : Nat} {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) (s5B m g D s ++ L)) :
    sl9 m mh 12712 = (w (lS m D (2 * g))).toNat :=
  sl9_w hs (by simp [s5B, ipPull])

/-- A step's search budget from `s3 = 2·cnt`, `s4 = be`. -/
theorem bSr5_of {g D s a b : Nat} {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) (s5B m g D s ++ L))
    (hlv : LvOk m g D) (hl : len m < 2 ^ 28) (h19 : mh.reg (Fin.ofNat 32 19) = w (2 * b))
    (h20 : mh.reg (Fin.ofNat 32 20) = w (a + b)) (hb : 2 * b < 2 ^ 64) (hab : a + b < 2 ^ 64) :
    bSr5 m mh = 2 ^ 56 * (31 - Nat.log2 (lS m D g)) + 2 ^ 20 + 2 ^ 28 * (2 * b - 2) + 2 ^ 28 +
      2 ^ 11 * ((w (lS m D (2 * g))).toNat - (a + b)) := by
  unfold bSr5; rw [bE5_s5 hs hlv hl, rg9_of h19 hb, rg9_of h20 hab, sE_of hs]

/-- The first pair's end as the slot holds it. -/
theorem iE9_eq {m : Machine} {D g : Nat} : iE9 m D g = lS m D (2 * g) := by
  simp [iE9, lv, Nat.one_mul]

end

end ZesuExec.Fn.SortBlock.C9057
