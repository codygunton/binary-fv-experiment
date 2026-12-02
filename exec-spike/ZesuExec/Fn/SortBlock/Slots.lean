import ZesuExec.Fn.MergeInPlace.Spec
import ZesuExec.Fn.Stage
import ZesuExec.Vc.Goals

/-!
# `std.sort.block.block` copies: frame slots and byte sources (shared with `mergeInPlace`)

The copy-independent part of `Fn/MergeInPlace/Bytes.lean`, `Steps.lean` and `Spill.lean` the
copies use: `memSrc` (which initial byte a leaf's write list leaves at an offset) and
`memSrc_sound`, `mem_of_src`, `inW_entry`; the frame slots `FrameU64`, `SlotsAre` and their
lemmas (`u64_frame`, `frame_keep`, `slot_of`, `keep_of`, …). Same names under
`SortBlock.MergeInPlace`, so that the copies' `MergeInPlace.u64_frame`, … resolve here and the
copies import no module of another function but its `Spec.lean` (programme plan S38.5).
-/

namespace ZesuExec.Fn.SortBlock.MergeInPlace
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Machine
open ZesuExec.Fn.MergeInPlace (u64)

/-- `n` as a word. -/
abbrev w (n : Nat) : Word := BitVec.ofNat 64 n

/-! ## Where a leaf's memory bytes come from -/

/-- Byte `t` of `v`'s value as a byte of a region's initial memory, read off the form. -/
def srcB : Sym → Nat → Option (Nat × Nat)
  | .init r off n, t => if t < n ∧ n ≤ 8 then some (r, off + t) else none
  | .sext bits a, t => if (bits = 32 ∧ t < 4) ∨ (bits = 16 ∧ t < 2) then srcB a t else none
  | .bytes a k n, t => if t < n ∧ n ≤ 8 ∧ k + t < 8 then srcB a (k + t) else none
  | _, _ => none

theorem byteList_getElem' (f : Nat → Byte) : ∀ (k n u : Nat) (h : u < (byteList f k n).length),
    (byteList f k n)[u] = f (k + u)
  | k, 0, u, h => by simp [byteList] at h
  | k, n + 1, 0, _ => by simp [byteList]
  | k, n + 1, u + 1, h => by
    simp only [byteList, List.getElem_cons_succ]
    rw [byteList_getElem' f (k + 1) n u (by simp only [byteList, List.length_cons] at h; omega)]
    congr 1; omega

theorem byteOf_byteList' {f : Nat → Byte} {k n u : Nat} (hn : n ≤ 8) (hu : u < n) :
    byteOf (ofBytesLE (byteList f k n)) u = f (k + u) := by
  rw [byteOf_ofBytesLE _ (by rw [byteList_length]; exact hn) u (by rw [byteList_length]; exact hu),
    byteList_getElem']

theorem byteOf_sext (x : Word) {bits u : Nat} (hb : bits = 32 ∧ u < 4 ∨ bits = 16 ∧ u < 2) :
    byteOf ((x.setWidth bits).signExtend 64) u = byteOf x u := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb'
  simp only [byteOf, BitVec.getLsbD_extractLsb', hb', decide_true, Bool.true_and,
    BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
  rcases hb with ⟨rfl, hu⟩ | ⟨rfl, hu⟩
  · simp [show 8 * u + b < 32 by omega, show 8 * u + b < 64 by omega]
  · simp [show 8 * u + b < 16 by omega, show 8 * u + b < 64 by omega]

theorem srcB_sound (env : Env) : ∀ {v : Sym} {t r o : Nat}, srcB v t = some (r, o) →
    t < 8 ∧ byteOf (v.eval env) t = env.byte0 r o
  | .init r' off n, t, r, o, h => by
    simp only [srcB] at h
    split at h
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by omega, by simp only [Sym.eval]; rw [byteOf_byteList' hc.2 hc.1]⟩
    · cases h
  | .sext bits a, t, r, o, h => by
    simp only [srcB] at h
    split at h
    · next hc =>
      obtain ⟨ht, he⟩ := srcB_sound env h
      exact ⟨ht, by simp only [Sym.eval]; rw [byteOf_sext _ hc, he]⟩
    · cases h
  | .bytes a k n, t, r, o, h => by
    simp only [srcB] at h
    split at h
    · next hc =>
      obtain ⟨-, he⟩ := srcB_sound env h
      refine ⟨by omega, ?_⟩
      simp only [Sym.eval]
      rw [byteOf_byteList' hc.2.1 hc.1, he]
    · cases h
  | .lit _, _, _, _, h => by simp [srcB] at h
  | .var _, _, _, _, h => by simp [srcB] at h
  | .ptr _ _, _, _, _, h => by simp [srcB] at h
  | .initx _ _ _ _ _, _, _, _, h => by simp [srcB] at h
  | .bin _ _ _, _, _, _, h => by simp [srcB] at h
  | .cat _ _ _, _, _, _, h => by simp [srcB] at h

/-- The initial byte at offset `j` of region `r` after the writes `ws`. -/
def memSrc (ws : List Write) (r j : Nat) : Option (Nat × Nat) :=
  match ws.find? (·.covers r j) with
  | some w => srcB w.v (j - w.off)
  | none => some (r, j)

theorem memSrc_sound {env : Env} {ws : List Write} {r j r' o : Nat} (h : memSrc ws r j = some (r', o)) :
    memByte env ws r j = env.byte0 r' o := by
  unfold memSrc at h; unfold memByte
  split at h
  · next w hw => rw [hw]; exact (srcB_sound env h).2
  · next hw =>
    rw [hw]; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl

theorem inW_entry {mh : Machine} {regs : List (Word × Nat)} {ov : Nat → Option Sym}
    {rs : List Region} {ks : List Write} {a : Word}
    (h : InWritable (entryEnv mh regs) (entryState ov rs ks) a) :
    ∃ k R j, rs[k]? = some R ∧ R.writable = true ∧ j < (regs.getD k (0, 0)).2 ∧
      a = (regs.getD k (0, 0)).1 + w j := by
  obtain ⟨k, R, j, hR, hw, hj, rfl⟩ := h
  exact ⟨k, R, j, by simpa [entryState] using hR, hw, by simpa [Env.size, entryEnv] using hj,
    by simp [Env.base, entryEnv]⟩

theorem mem_of_src {env : Env} {S : SState} {m' : Machine} (hm : Match env S m') {k j k' o : Nat}
    (hk : k < S.regions.length) (hj : j < env.size k) (h : memSrc S.mem k j = some (k', o)) :
    m'.mem (env.base k + w j) = some (env.byte0 k' o) := by
  rw [hm.mem k j hk hj, memSrc_sound h]

/-! ## Frame slots -/

/-- The 8 bytes at `f + off` are those of `v`. -/
def FrameU64 (mh : Machine) (f : Word) (off : Nat) (v : Word) : Prop :=
  ∀ t < 8, mh.mem (f + w (off + t)) = some (byteOf v t)

theorem FrameU64.keep {mh m' : Machine} {f : Word} {off : Nat} {v : Word} (h : FrameU64 mh f off v)
    (hk : ∀ t < 8, m'.mem (f + w (off + t)) = mh.mem (f + w (off + t))) : FrameU64 m' f off v :=
  fun t ht => by rw [hk t ht]; exact h t ht

theorem byteList_shift {f g : Nat → Byte} : ∀ {k j n : Nat}, (∀ t < n, f (k + t) = g (j + t)) →
    byteList f k n = byteList g j n
  | _, _, 0, _ => rfl
  | k, j, n + 1, h => by
    have h0 : f k = g j := by simpa using h 0 (by omega)
    have hr : byteList f (k + 1) n = byteList g (j + 1) n := byteList_shift fun t ht => by
      have := h (t + 1) (by omega)
      rw [show k + (t + 1) = k + 1 + t by omega, show j + (t + 1) = j + 1 + t by omega] at this
      exact this
    simp only [byteList, h0, hr]

/-- A slot load of region `k` of an entry environment. -/
theorem init_entry {mh : Machine} {regs : List (Word × Nat)} {k off : Nat} {v : Word}
    (hv : FrameU64 mh (regs.getD k (0, 0)).1 off v) :
    (Sym.init k off 8).eval (entryEnv mh regs) = v := by
  simp only [Sym.eval]
  rw [← ofBytesLE_bytes8 v]
  congr 1
  apply byteList_shift
  intro t ht
  simp only [Env.byte0, entryEnv, Nat.zero_add, hv t ht, Option.getD_some]

/-- The `u64` at a frame slot. -/
theorem u64_frame {mh : Machine} {f : Word} {off : Nat} {v : Word} (hv : FrameU64 mh f off v) :
    u64 mh f off = v.toNat := by
  unfold u64
  rw [← ofBytesLE_bytes8 v]
  congr 2
  apply byteList_shift
  intro t ht
  simp only [Nat.zero_add, hv t ht, Option.getD_some]

/-- Slot facts across a leaf that leaves the offsets `keep` alone. -/
theorem frame_keep {mh m' : Machine} {f : Word} {keep : List Nat}
    (hk : ∀ j ∈ keep, m'.mem (f + w j) = mh.mem (f + w j)) {off : Nat}
    (hin : (List.range 8).all (fun t => keep.contains (off + t)) = true) {v : Word}
    (h : FrameU64 mh f off v) : FrameU64 m' f off v :=
  h.keep fun t ht => hk _ (by
    have := List.all_eq_true.mp hin t (List.mem_range.mpr ht)
    simpa using this)

/-- A leaf that writes nothing changes no memory. -/
theorem mem_nowrite {mh m' : Machine} {regs : List (Word × Nat)} {S lS : SState}
    (hm : Match (entryEnv mh regs) lS m') (hso : SameOutside (InWritable (entryEnv mh regs) S) mh m')
    (hmem : lS.mem = []) (hlen : lS.regions.length = S.regions.length)
    (hpres : ∀ a, InWritable (entryEnv mh regs) S a → (mh.mem a).isSome) :
    ∀ a, m'.mem a = mh.mem a := by
  intro a
  by_cases hw : InWritable (entryEnv mh regs) S a
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hpres a hw)
    obtain ⟨k, R, j, hR, -, hj, rfl⟩ := hw
    have hk : k < lS.regions.length := by
      rw [hlen]; exact (List.getElem?_eq_some_iff.mp hR).1
    rw [hm.mem k j hk hj, hmem, hb]
    simp only [memByte, List.find?_nil, Env.byte0, entryEnv]
    simp only [Env.base, entryEnv] at hb
    rw [hb]; rfl
  · exact hso a hw

/-- Offsets `keep` of region `r` untouched by the writes `ws`. -/
def keepB (ws : List Write) (r : Nat) (keep : List Nat) : Bool :=
  keep.all fun j => memSrc ws r j == some (r, j)

/-- Slot `off` of region `r` holds the newest write `⟨r, off, 8, v⟩` on each of its bytes. -/
def slotB (ws : List Write) (r off : Nat) (v : Sym) : Bool :=
  (List.range 8).all fun t => ws.find? (·.covers r (off + t)) == some ⟨r, off, 8, v⟩

theorem slot_of {env : Env} {S : SState} {m' : Machine} (hm : Match env S m') {r off : Nat} {v : Sym}
    (hr : r < S.regions.length) (hs : off + 8 ≤ env.size r) (h : slotB S.mem r off v = true) :
    FrameU64 m' (env.base r) off (v.eval env) := by
  intro t ht
  rw [hm.mem r (off + t) hr (by omega)]
  have := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  simp only [beq_iff_eq] at this
  simp [memByte, this]

/-- `slot_of` with the region's base and the value named. -/
theorem slot_at {env : Env} {S : SState} {m' : Machine} (hm : Match env S m') {r off : Nat} {v : Sym}
    {f val : Word} (hr : r < S.regions.length) (hs : off + 8 ≤ env.size r)
    (h : slotB S.mem r off v = true) (hb : env.base r = f) (hv : v.eval env = val) :
    FrameU64 m' f off val := by
  have := slot_of hm hr hs h; rwa [hb, hv] at this

/-- Frame slot `off` holds `v`, for every pair `(off, v)`. -/
def SlotsAre (mh : Machine) (f : Word) : List (Nat × Word) → Prop
  | [] => True
  | (off, v) :: rest => FrameU64 mh f off v ∧ SlotsAre mh f rest

theorem SlotsAre.get {mh : Machine} {f : Word} : ∀ {L : List (Nat × Word)}, SlotsAre mh f L →
    ∀ {off : Nat} {v : Word}, (off, v) ∈ L → FrameU64 mh f off v
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (o', v') :: L, ⟨h1, h2⟩, off, v, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; exact h1
    · exact SlotsAre.get h2 h

theorem SlotsAre.keep {mh m' : Machine} {f : Word} {keep : List Nat}
    (hk : ∀ j ∈ keep, m'.mem (f + w j) = mh.mem (f + w j)) :
    ∀ {L : List (Nat × Word)},
      (L.all fun p => (List.range 8).all fun t => keep.contains (p.1 + t)) = true →
      SlotsAre mh f L → SlotsAre m' f L
  | [], _, _ => trivial
  | (o, v) :: L, hin, ⟨h1, h2⟩ => by
    simp only [List.all_cons, Bool.and_eq_true] at hin
    exact ⟨frame_keep hk hin.1 h1, SlotsAre.keep hk hin.2 h2⟩

theorem SlotsAre.same {mh m' : Machine} {f : Word} (hall : ∀ a, m'.mem a = mh.mem a) :
    ∀ {L : List (Nat × Word)}, SlotsAre mh f L → SlotsAre m' f L
  | [], _ => trivial
  | (o, v) :: L, ⟨h1, h2⟩ => ⟨h1.keep fun _ _ => hall _, SlotsAre.same hall h2⟩

theorem SlotsAre.append {mh : Machine} {f : Word} {L L' : List (Nat × Word)} (h : SlotsAre mh f L)
    (h' : SlotsAre mh f L') : SlotsAre mh f (L ++ L') := by
  induction L with
  | nil => exact h'
  | cons p L ih => obtain ⟨o, v⟩ := p; exact ⟨h.1, ih h.2⟩

theorem SlotsAre.left {mh : Machine} {f : Word} {L L' : List (Nat × Word)}
    (h : SlotsAre mh f (L ++ L')) : SlotsAre mh f L := by
  induction L with
  | nil => trivial
  | cons p L ih => obtain ⟨o, v⟩ := p; exact ⟨h.1, ih h.2⟩

theorem SlotsAre.right {mh : Machine} {f : Word} {L L' : List (Nat × Word)}
    (h : SlotsAre mh f (L ++ L')) : SlotsAre mh f L' := by
  induction L with
  | nil => exact h
  | cons p L ih => obtain ⟨o, v⟩ := p; exact ih h.2

theorem keep_of {mh m' : Machine} {regs : List (Word × Nat)} {S : SState} {r : Nat}
    {keep : List Nat} (hm : Match (entryEnv mh regs) S m') (hr : r < S.regions.length)
    (hk : keepB S.mem r keep = true) (hsz : ∀ j ∈ keep, j < (regs.getD r (0, 0)).2)
    (hpres : ∀ j ∈ keep, (mh.mem ((regs.getD r (0, 0)).1 + w j)).isSome) :
    ∀ j ∈ keep, m'.mem ((regs.getD r (0, 0)).1 + w j) = mh.mem ((regs.getD r (0, 0)).1 + w j) := by
  intro j hj
  have hs := List.all_eq_true.mp hk j hj
  simp only [beq_iff_eq] at hs
  have := mem_of_src hm hr (by simpa [Env.size, entryEnv] using hsz j hj) hs
  simp only [Env.base, entryEnv] at this
  rw [this]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hpres j hj)
  show some ((mh.mem ((regs.getD r (0, 0)).1 + w j)).getD 0) = _
  rw [hb]; rfl

end ZesuExec.Fn.SortBlock.MergeInPlace
