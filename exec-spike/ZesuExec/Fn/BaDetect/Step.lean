import ZesuExec.Fn.BaDetect.Lemmas

/-!
# `detectAndRecord`: a leaf that writes only the frame keeps `Core` and `Heaped`

`step_frame`: memory changed only inside the frame `[fb, fb + 0x820)`, presence kept, the saved
registers and frame words the region reads still in place, `sp`/`s0`/`s3`/`s5` unchanged. The
frame lies in the entry's stack (`frame_stackR`), apart from the allocator's arena, `self` and
`evm_state`; the tracker blocks lie in the arena (`tblk_arena`).
-/

namespace ZesuExec.Fn.BaDetect
open ZesuExec ZesuExec.Machine ZesuExec.Sym ZesuExec.Vc ZesuExec.Fn.HashMap
variable {img : Image}

theorem fp_ge {σ : Sig img} (hpre : Pre σ) : Layout.ramLo + stackN ≤ σ.fp.toNat ∧
    σ.fp.toNat ≤ Layout.ramHi := ⟨hpre.2.2.1.2.1, hpre.2.2.1.2.2.1⟩

theorem fb_toNat {σ : Sig img} (hpre : Pre σ) : σ.fb.toNat = σ.fp.toNat - frameN := by
  have := (fp_ge hpre).1
  simp only [Sig.fb, BitVec.toNat_sub, BitVec.toNat_ofNat, stackN, frameN, hmStk,
    Layout.ramLo] at this ⊢
  omega

theorem frame_stackR {σ : Sig img} (hpre : Pre σ) {a : Word} (ha : InRange σ.fb frameN a) :
    StackR σ a := by
  have h1 := (fp_ge hpre).1
  have h2 := fb_toNat hpre
  simp only [StackR, InRange, BitVec.toNat_sub, BitVec.toNat_ofNat, stackN, frameN, hmStk,
    Layout.ramLo] at ha h1 h2 ⊢
  omega

theorem frame_ram {σ : Sig img} (hpre : Pre σ) {a : Word} (ha : InRange σ.fb frameN a) :
    Layout.ramLo ≤ a.toNat := by
  have h1 := (fp_ge hpre).1
  have h2 := fb_toNat hpre
  simp only [InRange, stackN, frameN, hmStk, Layout.ramLo] at ha h1 h2 ⊢
  omega

/-- Every tracker block lies in the allocator's arena. -/
theorem tblk_arena {σ : Sig img} {L : List (Word × Nat)} {m : Machine} {exA exW : Nat → Prop}
    (hh : σ.A.Heap L m) (ht : TrackOkX σ L m exA exW) {a : Word} (ha : TBlk σ m exA a) :
    σ.A.Arena a := by
  rw [σ.A.arena_split L m a hh]
  refine .inr ?_
  obtain ⟨_, hKb, _, hCb, hI, _⟩ := ht
  rcases ha with h | h | ⟨i, hl, h⟩
  · exact ⟨_, hKb h.1, h.2⟩
  · exact ⟨_, hCb h.1, h.2⟩
  · exact ⟨_, (hI i hl).2.2 h.1, h.2⟩

theorem step_frame {σ : Sig img} {m m' : Machine} {exA exW : Nat → Prop}
    (hc : Core σ m) (hh : Heaped σ m exA exW)
    (hmem : ∀ a, ¬ InRange σ.fb frameN a → m'.mem a = m.mem a)
    (hp : ∀ a, (m.mem a).isSome → (m'.mem a).isSome)
    (hs : Saved σ m') (hsl : Slots σ m')
    (h2 : m'.reg 2 = σ.fb) (h8 : m'.reg 8 = σ.fp) (h19 : m'.reg 19 = σ.self)
    (h21 : m'.reg 21 = σ.fp - w 0x128) :
    Core σ m' ∧ Heaped σ m' exA exW := by
  obtain ⟨hpre, hro, hpr, hso, -, -, -, -, -, -⟩ := hc
  have hstk := hpre.2.2.2.2.2.2.2.2.2.1
  have hself := hpre.2.2.2.2.2.2.2.2.1
  refine ⟨⟨hpre, fun a b hb => ?_, ⟨fun a ha => hp a (hpr.1 a ha), fun a ha => ?_⟩,
    fun a ha => ?_, h2, h8, h19, h21, hs, hsl⟩, ?_⟩
  · rw [hmem _ fun hin => ?_]; exact hro a b hb
    have := frame_ram hpre hin
    have hr := @Image.RoRange.range _ σ.ro _ _ hb
    have ha : a < 2 ^ 64 := by simp [Layout.rodataHi] at hr; omega
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Layout.ramLo, Layout.rodataHi] at this hr
    omega
  · rw [hmem _ fun hin => by have := frame_ram hpre hin; omega]; exact hpr.2 a ha
  · rw [hmem _ fun hin => ha (.inl (frame_stackR hpre hin))]; exact hso a ha
  · obtain ⟨L, hH, ht⟩ := hh
    have hnf : ∀ a, σ.A.Arena a → ¬ InRange σ.fb frameN a := fun a ha hin =>
      (hstk a (frame_stackR hpre hin)).1 ha
    refine ⟨L, σ.A.heap_frame L m m' hH (fun a ha => hmem a (hnf a ((σ.A.arena_split L m a hH).mpr
      (.inl ha)))) (fun b hb j hj => hp _ (((σ.A.live_ok L m hH).2 b hb).2 j hj)), ?_⟩
    refine trackOk_frame ht hp fun a ha => hmem a fun hin => ?_
    rcases tread_tblk ht ha with h | h | h
    · have : InRange σ.self 0x88 a := by
        have := hpre.2.2.2.2.1
        simp only [InRange, Sig.hK, BitVec.toNat_add, BitVec.toNat_ofNat, RamRange,
          Layout.ramHi] at h this ⊢
        omega
      exact (hself a this).1 (frame_stackR hpre hin)
    · have : InRange σ.self 0x88 a := by
        have := hpre.2.2.2.2.1
        simp only [InRange, Sig.hC, BitVec.toNat_add, BitVec.toNat_ofNat, RamRange,
          Layout.ramHi] at h this ⊢
        omega
      exact (hself a this).1 (frame_stackR hpre hin)
    · exact hnf a (tblk_arena hH ht h) hin

/-! ## The end of a leaf that writes only unprotected frame words -/

/-- A write the region's leaves may make: into the frame, away from the frame words `Slots`
reads (`[0x128, 0x130)`, `[0x138, 0x158)`) and the save area `[0x7b8, 0x820)`. -/
def protOk (wr : Write) : Bool :=
  wr.r == 0 && (wr.off + wr.n ≤ 0x128 || (0x130 ≤ wr.off && wr.off + wr.n ≤ 0x138) ||
    (0x158 ≤ wr.off && wr.off + wr.n ≤ 0x7b8))

/-- A protected frame offset. -/
def Prot (j : Nat) : Prop := (0x128 ≤ j ∧ j < 0x130) ∨ (0x138 ≤ j ∧ j < 0x158) ∨ (0x7b8 ≤ j ∧ j < 0x820)

theorem find_none_of_prot {ws : List Write} (h : ws.all protOk = true) {j : Nat} (hj : Prot j) :
    ws.find? (·.covers 0 j) = none := by
  rw [List.find?_eq_none]
  intro wr hw hc
  have := List.all_eq_true.mp h wr hw
  simp only [protOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  simp only [Write.covers, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  simp only [Prot] at hj
  omega

/-- A byte no write of the leaf covers is the cut's. -/
theorem mem_uncovered {env : Env} {S S' : SState} {m m' : Machine} (hm : Match env S m)
    (hm' : Match env S' m') (hS : S.mem = []) {r j : Nat} (hr : r < S.regions.length)
    (hr' : r < S'.regions.length) (hj : j < env.size r) (hf : S'.mem.find? (·.covers r j) = none) :
    m'.mem (env.base r + w j) = m.mem (env.base r + w j) := by
  rw [hm'.mem r j hr' hj, hm.mem r j hr hj]
  simp [memByte, hf, hS]

theorem leaf_frame {σ : Sig img} {env : Env} {S S' : SState} {m m' : Machine} {exA exW : Nat → Prop}
    (hc : Core σ m) (hh : Heaped σ m exA exW) (hb0 : env.base 0 = σ.fb)
    (hs0 : env.size 0 = frameN)
    (hwr : ∀ r R, S.regions[r]? = some R → R.writable = true → r = 0)
    (hS : S.mem = []) (hS' : S'.mem.all protOk = true) (h0 : 0 < S.regions.length)
    (h0' : 0 < S'.regions.length)
    (hm : Match env S m) (hm' : Match env S' m') (hso : SameOutside (InWritable env S) m m')
    (h2 : m'.reg 2 = σ.fb) (h8 : m'.reg 8 = σ.fp) (h19 : m'.reg 19 = σ.self)
    (h21 : m'.reg 21 = σ.fp - w 0x128) : Core σ m' ∧ Heaped σ m' exA exW := by
  have hpre := hc.1
  have hfr : ∀ a, InWritable env S a → ∃ j < frameN, a = σ.fb + w j := by
    rintro a ⟨r, R, j, hR, hw, hj, rfl⟩
    have := hwr r R hR hw; subst this
    exact ⟨j, by rwa [hs0] at hj, by rw [hb0]⟩
  have hkeep : ∀ j, Prot j → m'.mem (σ.fb + w j) = m.mem (σ.fb + w j) := fun j hj => by
    have hjl : j < frameN := by simp only [Prot] at hj; simp only [frameN]; omega
    rw [← hb0]
    exact mem_uncovered hm hm' hS h0 h0' (by rwa [hs0]) (find_none_of_prot hS' hj)
  refine step_frame hc hh (fun a ha => ?_) (fun a ha => ?_) (fun q hq => ?_) ?_ h2 h8 h19 h21
  · by_cases hin : InWritable env S a
    · obtain ⟨j, hj, rfl⟩ := hfr a hin
      have h1 := (fp_ge hpre).1
      have h1' := (fp_ge hpre).2
      have h3 := fb_toNat hpre
      refine absurd (inRange_ofNat ?_ hj) ha
      simp only [stackN, frameN, hmStk, Layout.ramLo, Layout.ramHi] at h1 h1' h3 ⊢
      omega
    · exact hso a hin
  · by_cases hin : InWritable env S a
    · obtain ⟨r, R, j, hR, hw, hj, rfl⟩ := hin
      have := hwr r R hR hw; subst this
      rw [hm'.mem 0 j h0' hj]; rfl
    · rw [hso a hin]; exact ha
  · refine FrameU64.keep (hc.2.2.2.2.2.2.2.2.1 q hq) fun t ht => hkeep _ ?_
    simp only [Prot]; omega
  · obtain ⟨s1, s2, s3, s4, s5⟩ := hc.2.2.2.2.2.2.2.2.2
    exact ⟨s1.keep fun t ht => hkeep _ (by simp only [Prot]; omega),
      s2.keep fun t ht => hkeep _ (by simp only [Prot]; omega),
      s3.keep fun t ht => hkeep _ (by simp only [Prot]; omega),
      s4.keep fun t ht => hkeep _ (by simp only [Prot]; omega),
      s5.keep fun t ht => hkeep _ (by simp only [Prot]; omega)⟩

/-! ## `evm_state`'s memory is the entry's -/

/-- A byte `detectAndRecord` reads from `evm_state` is the entry machine's. -/
theorem E_same {σ : Sig img} {m : Machine} (hc : Core σ m) {a : Word} (ha : E σ a) :
    m.mem a = σ.m.mem a := by
  have hpre := hc.1
  refine hc.2.2.2.1 a fun hf => ?_
  rcases hf with h | h | h
  · exact (hpre.2.2.2.2.2.2.2.2.2.1 a h).2 ha
  · exact (hpre.2.2.2.2.2.2.2.2.1 a h).2.2 ha
  · exact h.2 ha

/-- A read inside `E σ` is the entry machine's. -/
theorem rd_E {σ : Sig img} {m : Machine} (hc : Core σ m) {b : Word} {off n : Nat}
    (h : ∀ t < n, E σ (b + w (off + t))) : rd m b off n = rd σ.m b off n :=
  rd_congr fun t ht => E_same hc (h t ht)

/-- No inner slot is an exception: the exceptions can be dropped. -/
theorem trackOkX_noex {σ : Sig img} {L : List (Word × Nat)} {m : Machine} {exA exW : Nat → Prop}
    (h : ∀ i, ¬ exA i) (ht : TrackOkX σ L m exA exW) : TrackOkX σ L m noEx exW := by
  have hl : ∀ i, Live σ m noEx i ↔ Live σ m exA i := fun i => by
    simp only [Live, noEx, not_false_eq_true, and_true, h i]
  have hT : ∀ a, TBlk σ m noEx a ↔ TBlk σ m exA a := fun a => by
    simp only [TBlk, hl]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ht
  refine ⟨h1, h2, h3, h4, fun i hi => h5 i ((hl i).mp hi), h6,
    fun i hi => h7 i ((hl i).mp hi), fun i j hi hj => h8 i j ((hl i).mp hi) ((hl j).mp hj),
    fun a ha => h9 a ?_⟩
  rcases ha with ha | ha
  · exact .inl ha
  · exact .inr ((hT a).mp ha)

end ZesuExec.Fn.BaDetect
