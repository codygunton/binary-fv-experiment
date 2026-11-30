import ZesuExec.Fn.BaDetect.Plan

/-!
# `detectAndRecord`: memory lemmas for the region proofs

`rd_congr`: a read depends only on its bytes. `map_same`: a map whose header and block bytes
are unchanged has the same metadata, counts, capacity, arrays and used slots, so `WfB`, `Counts`,
`Wf`, `InBlock` and `block` carry over.
-/

namespace ZesuExec.Fn.BaDetect
open ZesuExec ZesuExec.Machine ZesuExec.Sym ZesuExec.Vc ZesuExec.Fn.HashMap
open ZesuExec.Fn.MergeInPlace (FrameU64)

theorem rd_congr {m m' : Machine} {b : Word} {off n : Nat}
    (h : ∀ t < n, m'.mem (b + w (off + t)) = m.mem (b + w (off + t))) :
    rd m' b off n = rd m b off n := by
  unfold rd; congr 1; exact byteList_congr fun t ht => by rw [h t ht]

theorem rd_frame {m : Machine} {f v : Word} {off : Nat} (h : FrameU64 m f off v) :
    rd m f off 8 = v := by
  unfold rd
  rw [show byteList (fun j => (m.mem (f + w j)).getD 0) off 8 = byteList (byteOf v) 0 8 from
    byteList_congr fun t ht => by
      simp only [Nat.zero_add]
      rw [show m.mem (f + w (off + t)) = some (byteOf v t) from h t ht]; rfl]
  exact ofBytesLE_bytes8 v

/-! ## Layout arithmetic of the five map types -/

/-- What the lemmas need of a layout: the block holds the 24-byte header and the metadata, and
the keys and values arrays end inside it in that order. -/
def _root_.ZesuExec.Fn.HashMap.Lay.Ok (l : Lay) : Prop :=
  ∀ c, 24 + c ≤ l.total c ∧ l.valsOff c + c * l.vsz ≤ l.total c ∧
  24 + c ≤ l.keysOff c ∧ l.keysOff c + c * l.ksz ≤ l.valsOff c

theorem acctLay_ok : acctLay.Ok := fun c => by
  have : acctLay.maxAl = 16 := rfl
  simp only [Lay.total, Lay.valsOff, Lay.keysOff, this]; simp only [acctLay, alignUp]; omega
theorem storLay_ok : storLay.Ok := fun c => by
  have : storLay.maxAl = 16 := rfl
  simp only [Lay.total, Lay.valsOff, Lay.keysOff, this]; simp only [storLay, alignUp]; omega
theorem knownLay_ok : knownLay.Ok := fun c => by
  have : knownLay.maxAl = 16 := rfl
  simp only [Lay.total, Lay.valsOff, Lay.keysOff, this]; simp only [knownLay, alignUp]; omega
theorem csLay_ok : csLay.Ok := fun c => by
  have : csLay.maxAl = 8 := rfl
  simp only [Lay.total, Lay.valsOff, Lay.keysOff, this]; simp only [csLay, alignUp]; omega
theorem slotLay_ok : slotLay.Ok := fun c => by
  have : slotLay.maxAl = 16 := rfl
  simp only [Lay.total, Lay.valsOff, Lay.keysOff, this]; simp only [slotLay, alignUp]; omega

/-! ## A map with unchanged bytes -/

/-- An address in the head of the map's block: the 24-byte block header and the metadata. -/
def InHead (m : Machine) (h a : Word) : Prop := mdp m h ≠ 0 ∧ InRange (blk m h) (24 + cap m h) a

/-- The bytes a map's observables read: its header and, with metadata, its block's head. The
keys and values arrays are not read (a write into a value slot keeps the map). -/
def MapBytes (m : Machine) (h a : Word) : Prop := InRange h 16 a ∨ InHead m h a

theorem inRange_ofNat {b : Word} {n j : Nat} (hb : b.toNat + n < 2 ^ 64) (hj : j < n) :
    InRange b n (b + w j) := by
  simp only [InRange]; rw [toNat_add_ofNat (by omega)]; omega

structure Same (l : Lay) (m m' : Machine) (h : Word) : Prop where
  md : mdp m' h = mdp m h
  sz : size m' h = size m h
  av : avail m' h = avail m h
  cp : mdp m h ≠ 0 → cap m' h = cap m h
  vs : mdp m h ≠ 0 → valsP m' h = valsP m h
  ks : mdp m h ≠ 0 → keysP m' h = keysP m h
  mbs : mdp m h ≠ 0 → ∀ i < cap m h, mb m' h i = mb m h i

theorem map_same {l : Lay} {m m' : Machine} {h : Word} (hl : l.Ok) (hw : WfB l m h)
    (hmem : ∀ a, MapBytes m h a → m'.mem a = m.mem a) : Same l m m' h := by
  obtain ⟨hr, _, hb⟩ := hw
  have hh : h.toNat + 16 < 2 ^ 64 := by simp [RamRange, Layout.ramHi] at hr; omega
  have hhd : ∀ t < 16, m'.mem (h + w t) = m.mem (h + w t) := fun t ht =>
    hmem _ (.inl (inRange_ofNat hh ht))
  have hmd : mdp m' h = mdp m h := rd_congr fun t ht => hhd _ (by omega)
  have hblk : mdp m h ≠ 0 → ∀ t < 24 + cap m h,
      m'.mem (blk m h + w t) = m.mem (blk m h + w t) := by
    intro hne t ht
    obtain ⟨_, _, hrb, _⟩ := hb hne
    have : (blk m h).toNat + (24 + cap m h) < 2 ^ 64 := by
      have := (hl (cap m h)).1
      simp [RamRange, Layout.ramHi] at hrb; omega
    exact hmem _ (.inr ⟨hne, inRange_ofNat this ht⟩)
  have hblk' : mdp m h ≠ 0 → blk m' h = blk m h := fun _ => by simp only [blk, hmd]
  have hcap : mdp m h ≠ 0 → cap m' h = cap m h := fun hne => by
    unfold cap; rw [hblk' hne]
    congr 1; exact rd_congr fun t ht => hblk hne _ (by omega)
  refine ⟨hmd, ?_, ?_, hcap, ?_, ?_, ?_⟩
  · unfold size; congr 1; exact rd_congr fun t ht => hhd _ (by omega)
  · unfold avail; congr 1; exact rd_congr fun t ht => hhd _ (by omega)
  · intro hne; unfold valsP; rw [hblk' hne]
    exact rd_congr fun t ht => hblk hne _ (by omega)
  · intro hne; unfold keysP; rw [hblk' hne]
    exact rd_congr fun t ht => hblk hne _ (by omega)
  · intro hne i hi; unfold mb; rw [hblk' hne]
    congr 1; exact rd_congr fun t ht => hblk hne _ (by omega)

theorem Same.inBlock {l : Lay} {m m' : Machine} {h : Word} (hs : Same l m m' h) (a : Word) :
    InBlock l m' h a ↔ InBlock l m h a := by
  unfold InBlock
  by_cases hne : mdp m h = 0
  · simp [hs.md, hne]
  · simp only [hs.md, hs.cp hne, blk]

theorem Same.block {l : Lay} {m m' : Machine} {h : Word} (hs : Same l m m' h) (hne : mdp m h ≠ 0) :
    block l m' h = block l m h := by
  simp only [HashMap.block, blk, hs.md, hs.cp hne]

theorem Same.used {l : Lay} {m m' : Machine} {h : Word} (hs : Same l m m' h) (hne : mdp m h ≠ 0)
    {i : Nat} (hi : i < cap m h) : Used m' h i ↔ Used m h i := by
  simp only [Used, hs.mbs hne i hi]

theorem Same.valAt {l l' : Lay} {m m' : Machine} {h : Word} (hs : Same l m m' h)
    (hne : mdp m h ≠ 0) (i : Nat) : valAt l' m' h i = valAt l' m h i := by
  simp only [HashMap.valAt, hs.vs hne]

theorem Same.keyAt {l l' : Lay} {m m' : Machine} {h : Word} (hs : Same l m m' h)
    (hne : mdp m h ≠ 0) (i : Nat) : keyAt l' m' h i = keyAt l' m h i := by
  simp only [HashMap.keyAt, hs.ks hne]

theorem Same.nUsed {l : Lay} {m m' : Machine} {h : Word} (hs : Same l m m' h)
    (hne : mdp m h ≠ 0) : nUsed m' h = nUsed m h := by
  unfold HashMap.nUsed; rw [hs.cp hne]
  apply List.countP_congr; intro i hi
  simp only [List.mem_range] at hi
  simp only [hs.mbs hne i hi]

theorem Same.wfB {l : Lay} {m m' : Machine} {h : Word} (hs : Same l m m' h) (hw : WfB l m h)
    (hp : ∀ a, (m.mem a).isSome → (m'.mem a).isSome) : WfB l m' h := by
  obtain ⟨hr, hph, hb⟩ := hw
  refine ⟨hr, fun j hj => hp _ (hph j hj), fun hne' => ?_⟩
  have hne : mdp m h ≠ 0 := by rwa [hs.md] at hne'
  obtain ⟨hk, hal, hrb, hpb, hdj, hv, hkk⟩ := hb hne
  have hb' : blk m' h = blk m h := by simp only [blk, hs.md]
  refine ⟨by rwa [hs.cp hne], by rwa [hb'], by rwa [hb', hs.cp hne], ?_, ?_, ?_, ?_⟩
  · rw [hb', hs.cp hne]; exact fun j hj => hp _ (hpb j hj)
  · rwa [hs.block hne]
  · rw [hs.vs hne, hb', hs.cp hne]; exact hv
  · rw [hs.ks hne, hb', hs.cp hne]; exact hkk

theorem Same.counts {l : Lay} {m m' : Machine} {h : Word} (hs : Same l m m' h)
    (hc : Counts m h) : Counts m' h := by
  obtain ⟨h0, h1⟩ := hc
  refine ⟨fun h' => ?_, fun h' => ?_⟩
  · rw [hs.md] at h'; rw [hs.sz, hs.av]; exact h0 h'
  · rw [hs.md] at h'; rw [hs.nUsed h', hs.sz, hs.av, hs.cp h']; exact h1 h'

theorem Same.wf {l : Lay} {m m' : Machine} {h : Word} (hs : Same l m m' h) (hw : Wf l m h)
    (hp : ∀ a, (m.mem a).isSome → (m'.mem a).isSome) : Wf l m' h :=
  ⟨hs.wfB hw.1 hp, hs.counts hw.2⟩

/-! ## Addresses inside a map's block -/

theorem blk_toNat {l : Lay} {m : Machine} {h : Word} (hw : WfB l m h) (hne : mdp m h ≠ 0) :
    (blk m h).toNat + l.total (cap m h) ≤ Layout.ramHi ∧ Layout.ramLo ≤ (blk m h).toNat :=
  ⟨(hw.2.2 hne).2.2.1.2, (hw.2.2 hne).2.2.1.1⟩

theorem valAt_toNat {l : Lay} {m : Machine} {h : Word} (hl : l.Ok) (hw : WfB l m h)
    (hne : mdp m h ≠ 0) {i : Nat} (hi : i < cap m h) :
    (valAt l m h i).toNat = (blk m h).toNat + l.valsOff (cap m h) + i * l.vsz := by
  obtain ⟨hb1, _⟩ := blk_toNat hw hne
  have hv := (hw.2.2 hne).2.2.2.2.2.1
  have h2 := (hl (cap m h)).2.1
  have : i * l.vsz ≤ cap m h * l.vsz := Nat.mul_le_mul_right _ (Nat.le_of_lt hi)
  simp only [HashMap.valAt, hv, BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [Layout.ramHi] at hb1
  omega

theorem keyAt_toNat {l : Lay} {m : Machine} {h : Word} (hl : l.Ok) (hw : WfB l m h)
    (hne : mdp m h ≠ 0) {i : Nat} (hi : i < cap m h) :
    (keyAt l m h i).toNat = (blk m h).toNat + l.keysOff (cap m h) + i * l.ksz := by
  obtain ⟨hb1, _⟩ := blk_toNat hw hne
  have hk := (hw.2.2 hne).2.2.2.2.2.2
  have h2 := (hl (cap m h)).2.1
  have h3 := (hl (cap m h)).2.2.2
  have : i * l.ksz ≤ cap m h * l.ksz := Nat.mul_le_mul_right _ (Nat.le_of_lt hi)
  simp only [HashMap.keyAt, hk, BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [Layout.ramHi] at hb1
  omega

theorem mdp_toNat {l : Lay} {m : Machine} {h : Word} (hl : l.Ok) (hw : WfB l m h)
    (hne : mdp m h ≠ 0) : (mdp m h).toNat = (blk m h).toNat + 24 := by
  obtain ⟨hb1, _⟩ := blk_toNat hw hne
  have := (hl (cap m h)).1
  have hb : mdp m h = blk m h + w 24 := by simp only [blk, BitVec.sub_add_cancel]
  rw [hb, BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [Layout.ramHi] at hb1
  omega

/-- A value slot lies in its map's block. -/
theorem valAt_inBlock {l : Lay} {m : Machine} {h : Word} (hl : l.Ok) (hw : WfB l m h)
    (hne : mdp m h ≠ 0) {i : Nat} (hi : i < cap m h) {a : Word}
    (ha : InRange (valAt l m h i) l.vsz a) : InBlock l m h a := by
  refine ⟨hne, ?_⟩
  have hv := valAt_toNat hl hw hne hi
  have h2 := (hl (cap m h)).2.1
  have : (i + 1) * l.vsz ≤ cap m h * l.vsz := Nat.mul_le_mul_right _ hi
  simp only [InRange] at ha ⊢
  rw [Nat.succ_mul] at this
  omega

/-! ## The tracker maps under unchanged bytes -/

/-- The bytes `TrackOkX` reads: the two headers in `self`, the heads of the two maps' blocks,
and each live inner map's header (in `committed_storage`'s values) and block head. -/
def TRead (σ : Sig) (m : Machine) (exA : Nat → Prop) (a : Word) : Prop :=
  InRange σ.hK 16 a ∨ InRange σ.hC 16 a ∨ InHead m σ.hK a ∨ InHead m σ.hC a ∨
    ∃ i, Live σ m exA i ∧ MapBytes m (inner σ m i) a

theorem inHead_inBlock {l : Lay} {m : Machine} {h a : Word} (hl : l.Ok) (ha : InHead m h a) :
    InBlock l m h a := by
  obtain ⟨hne, h1, h2⟩ := ha
  refine ⟨hne, h1, ?_⟩
  have := (hl (cap m h)).1
  omega

/-- A byte `TrackOkX` reads is in one of the two headers or in a tracker block. -/
theorem tread_tblk {σ : Sig} {L : List (Word × Nat)} {m : Machine} {exA exW : Nat → Prop}
    (ht : TrackOkX σ L m exA exW) {a : Word} (ha : TRead σ m exA a) :
    InRange σ.hK 16 a ∨ InRange σ.hC 16 a ∨ TBlk σ m exA a := by
  rcases ha with h | h | h | h | ⟨i, hl, h | h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl (inHead_inBlock knownLay_ok h)))
  · exact .inr (.inr (.inr (.inl (inHead_inBlock csLay_ok h))))
  · exact .inr (.inr (.inr (.inl (valAt_inBlock csLay_ok ht.2.2.1.1 hl.1 hl.2.1 h))))
  · exact .inr (.inr (.inr (.inr ⟨i, hl, inHead_inBlock slotLay_ok h⟩)))

theorem live_iff {σ : Sig} {m m' : Machine} {exA : Nat → Prop} (sC : Same csLay m m' σ.hC)
    (i : Nat) : Live σ m' exA i ↔ Live σ m exA i := by
  unfold Live
  by_cases hne : mdp m σ.hC = 0
  · simp [sC.md, hne]
  · rw [sC.md, sC.cp hne]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, (sC.used hne h2).mp h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, (sC.used hne h2).mpr h3, h4⟩

theorem trackOk_frame {σ : Sig} {L : List (Word × Nat)} {m m' : Machine}
    {exA exW : Nat → Prop} (ht : TrackOkX σ L m exA exW)
    (hp : ∀ a, (m.mem a).isSome → (m'.mem a).isSome)
    (hmem : ∀ a, TRead σ m exA a → m'.mem a = m.mem a) : TrackOkX σ L m' exA exW := by
  obtain ⟨hKw, hKb, hCw, hCb, hI, hd1, hd2, hd3, hE⟩ := ht
  have sK : Same knownLay m m' σ.hK := map_same knownLay_ok hKw.1 fun a ha => hmem a (by
    rcases ha with h | h
    · exact .inl h
    · exact .inr (.inr (.inl h)))
  have sC : Same csLay m m' σ.hC := map_same csLay_ok hCw.1 fun a ha => hmem a (by
    rcases ha with h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inl h))))
  have hinner : ∀ i, Live σ m exA i → inner σ m' i = inner σ m i := fun i hl =>
    sC.valAt hl.1 i
  have sI : ∀ i, Live σ m exA i → Same slotLay m m' (inner σ m i) := fun i hl =>
    map_same slotLay_ok (hI i hl).1 fun a ha => hmem a (.inr (.inr (.inr (.inr ⟨i, hl, ha⟩))))
  have hT : ∀ a, TBlk σ m' exA a ↔ TBlk σ m exA a := fun a => by
    unfold TBlk
    rw [sK.inBlock, sC.inBlock]
    constructor
    · rintro (h | h | ⟨i, hl, h⟩)
      · exact .inl h
      · exact .inr (.inl h)
      · have hl' := (live_iff sC i).mp hl
        rw [hinner i hl', (sI i hl').inBlock] at h
        exact .inr (.inr ⟨i, hl', h⟩)
    · rintro (h | h | ⟨i, hl, h⟩)
      · exact .inl h
      · exact .inr (.inl h)
      · refine .inr (.inr ⟨i, (live_iff sC i).mpr hl, ?_⟩)
        rw [hinner i hl, (sI i hl).inBlock]; exact h
  refine ⟨sK.wf hKw hp, fun h => ?_, sC.wf hCw hp, fun h => ?_, fun i hl => ?_, fun a ha => ?_,
    fun i hl a ha => ?_, fun i j hi hj hij a ha => ?_, fun a ha => ?_⟩
  · rw [sK.md] at h; rw [sK.block h]; exact hKb h
  · rw [sC.md] at h; rw [sC.block h]; exact hCb h
  · have hl' := (live_iff sC i).mp hl
    rw [hinner i hl']
    obtain ⟨h1, h2, h3⟩ := hI i hl'
    refine ⟨(sI i hl').wfB h1 hp, fun hw => (sI i hl').counts (h2 hw), fun hne => ?_⟩
    rw [(sI i hl').md] at hne; rw [(sI i hl').block hne]; exact h3 hne
  · rw [sK.inBlock] at ha; rw [sC.inBlock]; exact hd1 a ha
  · have hl' := (live_iff sC i).mp hl
    rw [hinner i hl', (sI i hl').inBlock] at ha
    rw [sK.inBlock, sC.inBlock]; exact hd2 i hl' a ha
  · have hi' := (live_iff sC i).mp hi
    have hj' := (live_iff sC j).mp hj
    rw [hinner i hi', (sI i hi').inBlock] at ha
    rw [hinner j hj', (sI j hj').inBlock]; exact hd3 i j hi' hj' hij a ha
  · rcases ha with h | h
    · exact hE a (.inl h)
    · exact hE a (.inr ((hT a).mp h))

end ZesuExec.Fn.BaDetect
