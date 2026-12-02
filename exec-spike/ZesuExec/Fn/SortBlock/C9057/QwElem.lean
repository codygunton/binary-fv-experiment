import ZesuExec.Fn.SortBlock.C9057.QwLib
import ZesuExec.Fn.SortBlock.C9057.LvElemFacts

/-!
# `sort.block.block__anon_9057`: the inlined element copy (programme plan S28)

A run from `SEl r0 r1 rd` that copies region `s` (0 or 1) into region 2 by three `ld`/`sd` pairs
(`cp3 s`): the destination's 24 bytes are the source's, every other byte kept (`elStep`); the
slice holding the destination then is `cpyG` of one element (`slice_el`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (cpyG)

theorem byteOf_init8 {env : Env} {r off t : Nat} (ht : t < 8) :
    byteOf ((Sym.init r off 8).eval env) t = env.byte0 r (off + t) := by
  simp only [Sym.eval]
  rw [byteOf_ofBytesLE _ (by rw [byteList_length]; exact Nat.le_refl _) t (by rw [byteList_length]; exact ht),
    MergeInPlace.byteList_getElem']

/-- The three stores of an element copy from region `s` (newest first). -/
def cp3 (s : Nat) : List Write :=
  [⟨2, 16, 8, .init s 16 8⟩, ⟨2, 8, 8, .init s 8 8⟩, ⟨2, 0, 8, .init s 0 8⟩]

theorem memByte_cp3 {env : Env} {s j : Nat} (hj : j < 24) : memByte env (cp3 s) 2 j = env.byte0 s j := by
  unfold memByte cp3
  by_cases h1 : 16 ≤ j
  · simp [List.find?, Write.covers, h1, hj]
    rw [byteOf_init8 (by omega)]; congr 1; omega
  by_cases h2 : 8 ≤ j
  · simp [List.find?, Write.covers, h1, h2, show j < 16 by omega]
    rw [byteOf_init8 (by omega)]; congr 1; omega
  · simp [List.find?, Write.covers, h1, h2, show j < 8 by omega]
    rw [byteOf_init8 (by omega), Nat.zero_add]

theorem memByte_cp3_ne {env : Env} {s r j : Nat} (hr : r ≠ 2) : memByte env (cp3 s) r j = env.byte0 r j := by
  unfold memByte cp3
  have : (2 == r) = false := by simp [Ne.symm hr]
  simp [List.find?, Write.covers, this]

section
variable {m mh m' : Machine}

/-- The element copy: the destination (`rd`) holds the source's bytes (register `rs`, region `s`),
every other byte is kept. -/
theorem elStep {r0 r1 rd s rs : Nat} {lS : SState} (h : Pre cfg m) (hc : Common cfg m mh)
    (hm : Match (envEl r0 r1 rd m mh) lS m')
    (hso : SameOutside (InWritable (envEl r0 r1 rd m mh) (SEl r0 r1 rd)) mh m')
    (hreg : lS.regions.length = 4) (hw : lS.mem = cp3 s)
    (hs : s = 0 ∧ rs = r0 ∨ s = 1 ∧ rs = r1)
    (hfit : (mh.reg (Fin.ofNat 32 rd)).toNat + 24 ≤ 2 ^ 64) :
    (∀ j < 24, m'.mem (mh.reg (Fin.ofNat 32 rd) + w j) =
      some ((mh.mem (mh.reg (Fin.ofNat 32 rs) + w j)).getD 0)) ∧
    ∀ x, ¬ InRange (mh.reg (Fin.ofNat 32 rd)) 24 x → m'.mem x = mh.mem x := by
  refine ⟨fun j hj => ?_, fun x hx => ?_⟩
  · have := hm.mem 2 j (by omega) (by simpa [envEl, entryEnv, Env.size] using hj)
    rw [hw, memByte_cp3 hj] at this
    simp only [envEl, entryEnv, Env.base, Env.byte0] at this
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa using this
  · by_cases hW : InWritable (envEl r0 r1 rd m mh) (SEl r0 r1 rd) x
    · obtain ⟨r, R, j, hR, hRw, hj, rfl⟩ := hW
      have hr4 : r < 4 := by
        rcases Nat.lt_or_ge r 4 with hc | hc
        · exact hc
        · simp [SEl, entryState, List.getElem?_eq_none (show [elemR, elemR, elemW, frameLoR].length ≤ r by
            simp; omega)] at hR
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
      · simp [SEl, entryState, elemR] at hR; subst hR; simp at hRw
      · simp [SEl, entryState, elemR] at hR; subst hR; simp at hRw
      · exfalso; apply hx
        have hj' : j < 24 := by simpa [envEl, entryEnv, Env.size] using hj
        simp only [envEl, entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
        unfold InRange
        rw [toNat_add_ofNat (by omega)]; omega
      · have hj' : j < 392 := by simpa [envEl, entryEnv, Env.size] using hj
        rw [hm.mem 3 j (by omega) hj, hw, memByte_cp3_ne (by decide)]
        simp only [envEl, entryEnv, Env.base, Env.byte0, List.getD_cons_succ, List.getD_cons_zero]
        have hp := el_frame h hc (j := j) (by rw [cfg_fs]; omega)
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hp
        simp [hb]
    · exact hso x hW

/-- The slice holding the destination element `k` after the copy of source element `s` of `Gs`. -/
theorem slice_el {N : Nat} {P src : Word} {G Gs : Nat → Nat → Byte} {k s : Nat} (hk : k < N)
    (hfit : P.toNat + 24 * N < 2 ^ 64)
    (hG : SliceIs cfg.E N P mh G) (hsrc : ∀ o < 24, mh.mem (src + w o) = some (Gs s o))
    (hd : ∀ j < 24, m'.mem (P + w (24 * k) + w j) = some ((mh.mem (src + w j)).getD 0))
    (hout : ∀ x, ¬ InRange (P + w (24 * k)) 24 x → m'.mem x = mh.mem x) :
    SliceIs cfg.E N P m' (cpyG G Gs k s 1) := by
  intro e he o ho
  simp only [cfgE] at ho ⊢
  unfold cpyG
  by_cases hek : k ≤ e ∧ e < k + 1
  · have : e = k := by omega
    subst this
    rw [if_pos hek, ← add_w_add, hd o ho, hsrc o ho]; simp
  · rw [if_neg hek, hout _ ?_]
    · exact hG e he o (by simp only [cfgE]; omega)
    · unfold InRange
      have h1 : 24 * (e + 1) ≤ 24 * N := Nat.mul_le_mul_left 24 he
      have h2 : 24 * (k + 1) ≤ 24 * N := Nat.mul_le_mul_left 24 hk
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]
      omega


theorem lo_not_saved {j : Nat} (hj : j < 12680) : j ∉ savedOffs cfg := by
  simp only [savedOffs, cfg, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, not_exists, not_and]
  intro s hs t ht
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem frame_toNat_low (h : Pre cfg m) : (frame cfg m).toNat = (low cfg m).toNat + 448 := by
  rw [frame_low h, lowN h (by rw [cfg_stack]; omega)]

/-- A run that changes only `dst`'s 24 bytes (which it leaves present), lying in the cache or the
items, keeps `Common`. -/
theorem elCommon (h : Pre cfg m) (hc : Common cfg m mh) {dst : Word}
    (hdst : (∃ k < 512, dst = cpk m k) ∨ (∃ k < len m, dst = ip m k))
    (hd : ∀ j < 24, (m'.mem (dst + w j)).isSome)
    (hout : ∀ x, ¬ InRange dst 24 x → m'.mem x = mh.mem x)
    (h2 : m'.reg 2 = mh.reg 2) (h8 : m'.reg 8 = mh.reg 8) : Common cfg m m' := by
  have hft := frame_toNat_low h
  have hfit := pre_hfit h
  have hd0 : dst.toNat + 24 ≤ 2 ^ 64 ∧ ((∃ k < 512, dst.toNat = (low cfg m).toNat + (840 + 24 * k)) ∨
      (∃ k < len m, dst.toNat = (ptr m).toNat + 24 * k ∧ 24 * k + 24 ≤ 24 * len m)) := by
    obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
    rcases hdst with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · have := cpkN h hk (j := 0) (by omega)
      rw [show cpk m k + w 0 = cpk m k from BitVec.add_zero _] at this
      rw [cfg_stack] at hl hlo; unfold Layout.ramHi at hhi
      exact ⟨by omega, .inl ⟨k, hk, by omega⟩⟩
    · have := itemN0 h hk
      simp only [ip, cfgE] at this hfit ⊢
      exact ⟨by omega, .inr ⟨k, hk, this, by omega⟩⟩
  refine common_frame h hc (fun a ha => ?_) (fun j hj => ?_) h2 h8
  · by_cases hx : InRange dst 24 a
    · unfold InRange at hx
      rcases hd0.2 with ⟨k, hk, he⟩ | ⟨k, hk, he, hk'⟩
      · left
        refine ⟨a.toNat - (frame cfg m).toNat, by rw [cfg_fs]; omega, ?_, lo_not_saved (by omega)⟩
        apply BitVec.eq_of_toNat_eq
        rw [frame_addr h (by rw [cfg_fs]; omega)]; omega
      · right; unfold InRange; simp only [cfgE]; omega
    · exact absurd (hout a hx) ha
  · by_cases hx : InRange dst 24 (frame cfg m + w j)
    · have hfa := frame_addr h hj
      unfold InRange at hx; rw [hfa] at hx
      have e : frame cfg m + w j = dst + w ((frame cfg m).toNat + j - dst.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [hfa, toNat_add_ofNat (by omega)]; omega
      rw [e]; exact hd _ (by omega)
    · rw [hout _ hx]; exact el_frame h hc hj

theorem slots_lo {L : List (Nat × Word)}
    (hk : ∀ j < 392, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j))
    (hL : (L.all fun p => decide (p.1 + 8 ≤ 392)) = true) (hs : SlotsAre mh (frame cfg m) L) :
    SlotsAre m' (frame cfg m) L := by
  induction L with
  | nil => trivial
  | cons p L ih =>
    obtain ⟨o, v⟩ := p
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hL
    exact ⟨hs.1.keep fun t ht => hk _ (by omega), ih hL.2 hs.2⟩

/-- `sp`, `s0` after a run from `SEl`. -/
theorem el_sp {r0 r1 rd : Nat} {lS : SState} (hc : Common cfg m mh) (hm : Match (envEl r0 r1 rd m mh) lS m')
    (h2 : lS.reg 2 = .ptr 3 0) (h8 : lS.reg 8 = .ptr 3 cfg.fs) :
    m'.reg 2 = mh.reg 2 ∧ m'.reg 8 = mh.reg 8 := by
  have hb : (envEl r0 r1 rd m mh).base 3 = frame cfg m := by simp [envEl, entryEnv, Env.base]
  obtain ⟨-, hs2, hs8, -⟩ := hc
  constructor
  · rw [← hm.regs 2]; show Sym.eval _ (lS.reg 2) = _; rw [h2]; simp [Sym.eval, hb, hs2]
  · rw [← hm.regs 8]; show Sym.eval _ (lS.reg 8) = _
    rw [h8, hs8]; simp only [Sym.eval, hb]; unfold frame; exact ofInt_cancel _ _

/-- An element copy into the cache. -/
theorem elToCache {r0 r1 rd s rs : Nat} {lS : SState} (h : Pre cfg m) (hc : Common cfg m mh)
    (hm : Match (envEl r0 r1 rd m mh) lS m')
    (hso : SameOutside (InWritable (envEl r0 r1 rd m mh) (SEl r0 r1 rd)) mh m')
    (hreg : lS.regions.length = 4) (hw : lS.mem = cp3 s) (hs : s = 0 ∧ rs = r0 ∨ s = 1 ∧ rs = r1)
    (h2 : lS.reg 2 = .ptr 3 0) (h8 : lS.reg 8 = .ptr 3 cfg.fs)
    {k e : Nat} (hk : k < 512) (hdst : mh.reg (Fin.ofNat 32 rd) = cpk m k)
    {Gs Ch Gi : Nat → Nat → Byte} (hsrc : ∀ o < 24, mh.mem (mh.reg (Fin.ofNat 32 rs) + w o) = some (Gs e o))
    (hC : CacheIs m mh Ch) (hI : SliceIs cfg.E (len m) (ptr m) mh Gi) :
    Common cfg m m' ∧ CacheIs m m' (cpyG Ch Gs k e 1) ∧ SliceIs cfg.E (len m) (ptr m) m' Gi ∧
      (∀ j < 392, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) := by
  have hft := frame_toNat_low h
  have hc0 := cpkN h hk (j := 0) (by omega)
  rw [show cpk m k + w 0 = cpk m k from BitVec.add_zero _] at hc0
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  rw [cfg_stack] at hl hlo; unfold Layout.ramHi at hhi
  obtain ⟨hd, hout⟩ := elStep h hc hm hso hreg hw hs (by rw [hdst]; omega)
  rw [hdst] at hd hout
  have hsp := el_sp hc hm h2 h8
  have hcb : (cbase m).toNat + 24 * 512 < 2 ^ 64 := by
    have := cpkN h (e := 0) (j := 0) (by omega) (by omega)
    simp only [cpk, Nat.mul_zero, Nat.add_zero] at this
    rw [show cbase m + w 0 + w 0 = cbase m by simp] at this; omega
  refine ⟨elCommon h hc (.inl ⟨k, hk, rfl⟩) (fun j hj => by rw [hd j hj]; rfl) hout hsp.1 hsp.2,
    slice_el hk hcb hC hsrc (fun j hj => by rw [hd j hj]) hout, hI.keep fun e' he' o ho => hout _ ?_,
    fun j hj => hout _ ?_⟩
  · have := itemN h he' (j := o) (by omega)
    have hd' := items_stack h
    unfold InRange; rw [this, hc0]; simp only [cfgE, cfg_stack] at *; omega
  · unfold InRange; rw [frame_addr h (by rw [cfg_fs]; omega), hc0]; omega

end

end ZesuExec.Fn.SortBlock.C9057
