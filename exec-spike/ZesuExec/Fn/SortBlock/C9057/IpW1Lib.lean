import ZesuExec.Fn.SortBlock.C9057.IpS2Leaves2
import ZesuExec.Fn.SortBlock.C9057.Ip2Lib
import ZesuExec.Fn.SortBlock.C9057.IpS5LeavesC
import ZesuExec.Fn.SortBlock.C10553.IpMergeLib

/-!
# `sort.block.block__anon_9057`: segment 2's leaf library (S33 wave 2, W1)

* the comparator on an item (`a0`) and the frame's temporary element at 12856 (`a1`, `s0 − 0xf8`,
  `Tmp2`): `callT_pre`, `callT_post` (as `IpS5Lib.lean`'s `callR_*` at 12944);
* one step of `binaryFirst` over `lastB` (`s2_bin_step`, with `IpS5LeavesC.lean`'s `binC9`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR w_ult w_add)
open ZesuExec.Fn.SortBlock.C9057.S2

set_option maxRecDepth 8000

namespace W1

section
variable {m mh m'' : Machine}

theorem vctN (h : Pre cfg m) {j : Nat} (hj : j ≤ 24) :
    (frame cfg m + w 12856 + w j).toNat = (low cfg m).toNat + 448 + 12856 + j := by
  rw [add_w_add, frame_low h, add_w_add, lowN h (by rw [cfg_stack]; omega)]; omega

theorem vct_field (h : Pre cfg m) {G : Nat → Nat → Byte} {x : Nat} (hv : Tmp2 m mh G x) :
    AeLessThan.FieldOk mh (frame cfg m + w 12856) := by
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  refine ⟨?_, fun j hj => ?_⟩
  · rw [show (frame cfg m + w 12856 + AeLessThan.w AeLessThan.off) = frame cfg m + w 12856 + w 4 from rfl,
      vctN h (by decide)]
    simp only [Machine.readable, Machine.inRange, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    right
    rw [cfg_stack] at hl hlo
    simp only [AeLessThan.klen, Layout.ramLo, Layout.ramHi] at *
    omega
  · rw [add_w_add]
    have := slice_some hv (q := 4 + j) (by simp only [AeLessThan.off, AeLessThan.klen, cfgE] at *; omega)
    simpa [AeLessThan.off] using this

/-- The comparator's `Pre` on item `e` (`a0`) and the frame's temporary element (`a1`). -/
theorem callT_pre (h : Pre cfg m) (hc : Common cfg m mh) {G : Nat → Nat → Byte} {e x : Nat}
    (hI : SliceIs cfg.E (len m) (ptr m) mh G) (he : e < len m) (hv : Tmp2 m mh G x)
    (ha0 : mh.reg 10 = ptr m + w (cfg.E * e)) (ha1 : mh.reg 11 = frame cfg m + w 12856)
    (hra : RetAligned mh) : AeLessThan.PreAt imageC mh ∧ Ctx := by
  refine ⟨?_, h.ctx⟩
  have hfr := lt_frame h hc
  obtain ⟨hl, hf, hlo, hhi, hal⟩ := pre_stack h
  have hsp : mh.reg 2 = low cfg m + w 448 := hc.2.1.trans (frame_low h)
  have hsN := lowN h (j := 448) (by decide)
  have hfN := lowN h (j := 240) (by decide)
  have hd := items_stack h
  have r1 := vctN h (j := AeLessThan.off) (by decide)
  have r0 := itemN h he (j := AeLessThan.off) (by decide)
  have hlt : cfg.E * e + 24 ≤ cfg.E * len m := by simp only [cfgE] at *; omega
  rw [cfg_stack] at hl hlo hd
  have e2 : (mh.reg 2).toNat = (low cfg m).toNat + 448 := by rw [hsp, hsN]
  refine ⟨hc.1, ⟨?_, ?_, ?_, fun j hj => ?_⟩, hra, ha0 ▸ field_ok h hI he, ha1 ▸ vct_field h hv, ?_, ?_, ?_⟩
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

/-- After the comparator on item `e` (`a0`) and the frame's temporary element (`a1`). -/
theorem callT_post (h : Pre cfg m) (hc : Common cfg m mh) {G : Nat → Nat → Byte} {e x : Nat}
    (hI : SliceIs cfg.E (len m) (ptr m) mh G) (he : e < len m) (hv : Tmp2 m mh G x)
    (ha0 : mh.reg 10 = ptr m + w (cfg.E * e)) (ha1 : mh.reg 11 = frame cfg m + w 12856)
    (hp : AeLessThan.Post mh m'' ∧ Fn.Preserved mh m'') :
    Common cfg m m'' ∧ m''.reg 10 = AeLessThan.res (lt2 G e x) ∧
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
  rw [show frame cfg m + w 12856 + w (cfg.E * 0) = frame cfg m + w 12856 by simp] at k2
  rw [k2]; rfl

theorem tmp_keepF {m' : Machine} {G : Nat → Nat → Byte} {x : Nat}
    (hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) (hv : Tmp2 m mh G x) :
    Tmp2 m m' G x :=
  hv.keep fun e he o ho => by
    rw [add_w_add]; exact hk _ (by simp only [cfg_fs, cfgE] at *; omega)

end

/-- One step of `binaryFirst` over `lastB`: the search's state at `binC9`. -/
theorem s2_bin_step {Gp G1 Ch G : Nat → Nat → Byte} {P : RPar} {lr lbl bAe ix cur sz : Nat}
    (hI : RollInv cfg.E cfg.key Gp G1 P Ch G lr lbl bAe ix)
    (h : Search cfg.E cfg.key P G lr lbl bAe ix cur sz) (hs : 0 < sz) :
    Search cfg.E cfg.key P G lr lbl bAe ix (binC9 G ix cur sz) (sz / 2) := by
  unfold binC9
  cases hl : ltR G (cur + sz / 2) ix
  · simp only [Bool.false_eq_true, if_false]; exact C10553.search_nlt' hI h hs hl
  · simp only [if_true]
    rw [show cur + (sz / 2 + sz % 2) = cur + sz / 2 + sz % 2 by omega]
    exact C10553.search_lt' hI h hs hl

/-- `block_size · buffer_size > L`, `buffer_size ≤ 2 · block_size`, `block_size ≥ 2` (as
`C10553/Ip3LeavesB2.lean`). -/
theorem blk_facts9 {L s : Nat} (hs : IsSqrt L s) (hL : 512 ≤ L) :
    L + 1 ≤ ipBlk L s * ipBuf L s ∧ ipBuf L s ≤ 2 * ipBlk L s ∧ 20 ≤ ipBlk L s := by
  have h22 := sqrt_ge hs hL
  have hd := div_sqrt_le hs (by omega)
  have hB : 0 < ipBuf L s := Nat.succ_pos _
  have hBle : ipBuf L s ≤ s + 3 := by unfold ipBuf; omega
  have h1 := Nat.div_add_mod L (ipBuf L s)
  have h2 := Nat.mod_lt L hB
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 3 := ⟨s - 3, by omega⟩
  have hsq : t * (t + 6) ≤ (t + 3) * (t + 3) := by
    simp only [Nat.mul_add, Nat.add_mul]; omega
  have hq : t ≤ L / ipBuf L (t + 3) := (Nat.le_div_iff_mul_le hB).2 (by
    have e1 : t * ipBuf L (t + 3) ≤ t * (t + 6) := Nat.mul_le_mul_left t (by omega)
    have e2 := hs.1
    omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold ipBlk
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
  · unfold ipBlk; omega
  · unfold ipBlk; omega

/-- At most `2 · block_size` full A blocks; `block_size ≥ 2`. -/
theorem s2n_le_K {m : Machine} {x : Vars} (hlv : LvOk m (x 0) (x 1)) (hip : IpOk9 m (x 0) (x 1) (x 3) (x 2)) :
    yn m x ≤ 2 * yK m x ∧ 20 ≤ yK m x := by
  obtain ⟨hKB, hBK, hK2⟩ := blk_facts9 hip.2.1 hip.1
  have hD : 0 < x 1 := hlv.1
  have hpb := (lv_succ (S := C10553.sS m (x 1)) (R := C10553.sR m (x 1)) hD (x 0) (2 * x 2)).1
  have hpab : ymA m x - ya m x ≤ lS m (x 1) (x 0) + 1 := by
    have hia : lv (C10553.sS m (x 1)) (C10553.sR m (x 1)) (x 1) (x 0) (2 * x 2) ≤ ya m x := by
      show _ ≤ ia m (x 1) (x 0) (x 3) (x 2)
      unfold ia; split
      · rename_i h; rw [h]; simp [lv, decAt]
      · exact Nat.le_refl _
    have hL : lS m (x 1) (x 0) = decAt (C10553.sS m (x 1)) (C10553.sR m (x 1)) (x 1) (x 0) := rfl
    show lv (C10553.sS m (x 1)) (C10553.sR m (x 1)) (x 1) (x 0) (2 * x 2 + 1) - ya m x ≤ _
    split at hpb <;> omega
  have hKpos : 0 < yK m x := by show 0 < ipBlk _ _; omega
  refine ⟨?_, hK2⟩
  show (ymA m x - ya m x) / yK m x ≤ _
  have h1 : (ymA m x - ya m x) / yK m x ≤ (lS m (x 1) (x 0) + 1) / yK m x := Nat.div_le_div_right hpab
  have h2 : (lS m (x 1) (x 0) + 1) / yK m x ≤ ipBuf (lS m (x 1) (x 0)) (x 3) :=
    Nat.div_le_of_le_mul hKB
  have h3 : ipBuf (lS m (x 1) (x 0)) (x 3) ≤ 2 * yK m x := hBK
  omega

/-- A drop is never taken before the first roll or drop (`ix = 0 ∧ lr = 0`): `lastB` is empty
there and `blockB` full (`blockA.end = A.end < B.end`). -/
theorem s2_not_first {m : Machine} {x : Vars} {G1 Gp Ch G : Nat → Nat → Byte} (hctx : S2Ctx m x G1 Gp)
    (hR : RollInv cfg.E cfg.key Gp G1 (s2P m x) Ch G (x 4) (x 5) (x 6) (x 9))
    (hB : BlkB (s2P m x) (x 6) (x 7) (x 8))
    (hD : DropCond cfg.E cfg.key (s2P m x) G (x 4) (x 5) (x 6) (x 9) (x 7) (x 8)) :
    ¬ (x 9 = 0 ∧ x 4 = 0) := by
  intro h04
  obtain ⟨hK0, -, hmAe, -⟩ := s2_pair hctx
  have h54 : x 5 ≤ x 4 := hR.1.2.2.1
  have h6 : x 6 = ymA m x + x 4 := hR.2.2.2.2.2.2.2.2.2 h04.1
  have hK0' : 0 < yK m x := hK0
  have hmAe' : ymA m x < ye m x := hmAe
  rcases hD with ⟨h0, -⟩ | hbb
  · omega
  · rcases hB with ⟨h1, h2⟩ | ⟨-, h2⟩
    · have : x 8 = min (x 6 + yK m x) (ye m x) := h2
      omega
    · have : x 6 = ye m x := h2
      omega

theorem s3sN_eq (o : Nat) (m mh : Machine) : S3.sN o m mh = sN2 o m mh := rfl
theorem s3rN_eq (r : Nat) (mh : Machine) : S3.rN r mh = rN2 r mh := rfl

/-- `x` with `mn` (`x 11`) and the scan count (`x 12`) set. -/
def setMS (x : Vars) (mn k : Nat) : Vars := fun j => if j = 11 then mn else if j = 12 then k else x j

end W1

end ZesuExec.Fn.SortBlock.C9057
