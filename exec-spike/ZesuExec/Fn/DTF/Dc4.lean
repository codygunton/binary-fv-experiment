import ZesuExec.Fn.DTF.Success
import ZesuExec.Fn.DTF.HashOrigin

/-!
# DTF: the success write's slices (`DTF+0x28b8 → DTF+0xcec`, programme plan S7 stage B)

The leaf from `DTF+0x28b8` stores the four slices of `TxAt` from the frame words and registers
of the cut's buffer rows (`cutBufs DTF+0x28b8`): `data` (`S-0x288`/`S-0x280`), the access list
(`S-0x2d8`/`S-0x2e0`), the blob hashes (`S-0x2b0`/`s9`), the authorization tuples
(`S-0x2a8`/`S-0x2f8`). On an arm without a buffer the row's location holds its empty-slice
value (`cutFields`). The rows' bytes lie in DTF's result blocks `Xo`, which the leaf does not
write (`heap_leaf`); `ram_of_in` puts them in RAM.
-/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

variable {img : Image}

/-- A nonempty stretch inside one of DTF's result blocks lies in RAM. -/
theorem ram_of_in {σ : Sig} {m : Machine} {L Xo Xl : List (Word × Nat)}
    (hlive : Live σ m L (Xo ++ Xl)) {x : Word} {n : Nat} (hn : 0 < n) (h : InBlocks Xo x n) :
    RamRange x n := by
  obtain ⟨b, hb, hc⟩ := h
  have hram := (hlive.2.2 b (List.mem_append_left _ hb)).2.1
  unfold RamRange Layout.ramLo Layout.ramHi at *
  have hx := x.isLt
  have hfit : x.toNat + n ≤ 2 ^ 64 := by
    refine Classical.byContradiction fun hlt => ?_
    have := hc (2 ^ 64 - x.toNat) (by omega)
    simp only [InRange, BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega
  have h0 := hc 0 hn
  simp only [InRange] at h0
  rw [toNat_add_ofNat (by omega)] at h0
  have h1 := hc (n - 1) (by omega)
  simp only [InRange] at h1
  rw [toNat_add_ofNat (by omega)] at h1
  omega

/-- The word after a result word. -/
theorem res_add8 (σ : Sig) (o : Nat) : σ.res + w o + 8 = σ.res + w (o + 8) := by
  rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl]; simp only [w]; rw [add_add_ofNat]

/-! ## The four slices from their rows -/

/-- `data`: item `k`'s payload, from its row and length entry. -/
theorem slice_data {σ : Sig} {m m' : Machine} {L Xo Xl : List (Word × Nat)}
    (hlive : Live σ m L (Xo ++ Xl)) (hk : XoKept Xo m m') {k : Nat} {x n : Word}
    (hrow : (BufVal.data k).At σ m Xo x n) (hlen : (FieldVal.len k).Holds σ m n)
    {c : Nat} (hs : skip k σ.payload = some c) (hf : TX.HeaderFits (σ.payload.drop c))
    {l : Bool} {h p : Nat} (hd : F2.decode (σ.payload.drop c) = .success l h p) {a : Word}
    (h0 : m'.load a 8 = some x) (h8 : m'.load (a + 8) 8 = some n) :
    SliceAt m' a (payOf (σ.payload.drop c)).length (payOf (σ.payload.drop c)) := by
  have hpl := payload_length hf hd
  have hn : n = w p := hlen c hs l h p hd
  simp only [payOf, hdOf_eq hd]
  refine ⟨x, h0, by rw [h8, hn, hpl], fun hne => ?_⟩
  have hp0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · exact absurd (List.eq_nil_of_length_eq_zero (by rw [hpl, h0])) hne
    · exact h0
  obtain ⟨-, hin, hby⟩ := hrow c hs hf l h p hd hp0
  exact ⟨ram_of_in hlive (by rw [hpl]; exact hp0) hin, (bytesIn_keep hk ⟨hin, hby⟩).2⟩

/-- The access list: the accepted entries of item `k`, from its row. -/
theorem slice_al {σ : Sig} {m m' : Machine} {L Xo Xl : List (Word × Nat)}
    (hlive : Live σ m L (Xo ++ Xl)) (hk : XoKept Xo m m') {k : Nat} {x n : Word}
    (hrow : (BufVal.al k).At σ m Xo x n) {c : Nat} (hs : skip k σ.payload = some c)
    {es : List TX.EntryValue} {n' : Nat} (hc : TX.candidate (σ.payload.drop c) = .accepted es n')
    {a : Word} (h0 : m'.load a 8 = some x) (h8 : m'.load (a + 8) 8 = some n) :
    ∃ is : List TX.EntryImage, is.length = es.length ∧
      SliceAt m' a es.length (TX.entriesBytes es is) ∧
      ∀ y ∈ List.zip es is, y.2.padding.length = 4 ∧
        (y.1.keys ≠ [] → RamRange y.2.keysPtr (TX.keySize * y.1.keys.length) ∧
          BytesAt m' y.2.keysPtr y.1.keys.flatten) := by
  obtain ⟨hn, is, hlis, hent, hkeys⟩ := hrow c hs es n' hc
  refine ⟨is, hlis, ⟨x, h0, by rw [h8, hn], fun hne => ?_⟩, fun y hy => ?_⟩
  · have hes : es ≠ [] := fun h => hne (by subst h; simp [TX.entriesBytes])
    have hb := hent hes
    exact ⟨ram_of_in hlive (List.length_pos_iff.mpr hne) hb.1, (bytesIn_keep hk hb).2⟩
  · obtain ⟨hpad, hky⟩ := hkeys y hy
    refine ⟨hpad, fun hne => ?_⟩
    obtain ⟨hin, hb⟩ := hky hne
    have hpos : 0 < TX.keySize * y.1.keys.length := by
      have := List.length_pos_iff.mpr hne
      unfold TX.keySize; omega
    exact ⟨ram_of_in hlive hpos hin, (bytesIn_keep hk hb).2⟩

/-- The blob hashes: item 10's walk, from its row. -/
theorem slice_hashes {σ : Sig} {m m' : Machine} {L Xo Xl : List (Word × Nat)}
    (hlive : Live σ m L (Xo ++ Xl)) (hk : XoKept Xo m m') {x n : Word}
    (hrow : (BufVal.hashes 10).At σ m Xo x n) {c h p : Nat} (hs : skip 10 σ.payload = some c)
    (hd : F2.decode (σ.payload.drop c) = .success true h p) {hs' : List (List Byte)}
    (hw : walkList hash (TX.itemPayload (σ.payload.drop c) h p).length
      (TX.itemPayload (σ.payload.drop c) h p) = some hs') {a : Word}
    (h0 : m'.load a 8 = some x) (h8 : m'.load (a + 8) 8 = some n) :
    SliceAt m' a hs'.length hs'.flatten := by
  obtain ⟨hn, hb⟩ := hrow c hs h p hd hs' hw
  refine ⟨x, h0, by rw [h8, hn], fun hne => ?_⟩
  have hb' := hb fun h => hne (by subst h; rfl)
  exact ⟨ram_of_in hlive (List.length_pos_iff.mpr hne) hb'.1, (bytesIn_keep hk hb').2⟩

/-- The authorization tuples: item `k`'s walk, from its row. -/
theorem slice_auths {σ : Sig} {m m' : Machine} {L Xo Xl : List (Word × Nat)}
    (hlive : Live σ m L (Xo ++ Xl)) (hk : XoKept Xo m m') {k : Nat} {x n : Word}
    (hrow : (BufVal.auths k).At σ m Xo x n) {c h p : Nat} (hs : skip k σ.payload = some c)
    (hd : F2.decode (σ.payload.drop c) = .success true h p) {ts : List Auth}
    (hw : walkList auth (TX.itemPayload (σ.payload.drop c) h p).length
      (TX.itemPayload (σ.payload.drop c) h p) = some ts) {a a' : Word}
    (h0 : m'.load a 8 = some x) (h8 : m'.load a' 8 = some n) :
    ∃ q : Word, m'.load a 8 = some q ∧ m'.load a' 8 = some (BitVec.ofNat 64 ts.length) ∧
      (ts ≠ [] → RamRange q (0x90 * ts.length)) ∧
      ∀ i (hi : i < ts.length), AuthAt m' (q + BitVec.ofNat 64 (0x90 * i)) ts[i] := by
  obtain ⟨hn, hin, hat⟩ := hrow c hs h p hd ts hw
  refine ⟨x, h0, by rw [h8, hn], fun hne => ?_, fun i hi => (authIn_keep hk (hat i hi)).1⟩
  have := List.length_pos_iff.mpr hne
  exact ram_of_in hlive (by omega) (hin hne)

/-! ## The slices at `DTF+0x28b8` -/

section
variable {σ : Sig} {m m' : Machine} {L Xo Xl : List (Word × Nat)}
  (hlive : Live σ m L (Xo ++ Xl)) (hk : XoKept Xo m m')
  (hB : BufsOk σ m Xo (cutBufs addr% DTF + 0x28b8)) (hF : FieldsOk σ m (cutFields addr% DTF + 0x28b8))
  (hck : ChecksL (armChecks σ.t) σ.payload)
include hlive hk hB hF hck

/-- Item `k` checked: it decodes at `restN k`. -/
theorem dc4_item {k : Nat} (hkl : k < (armChecks σ.t).length) :
    ∃ c, skip k σ.payload = some c ∧ restN k σ.payload = σ.payload.drop c ∧
      TX.HeaderFits (σ.payload.drop c) ∧ ∃ ch, (armChecks σ.t)[k]? = some ch ∧
        ch.Ok (σ.payload.drop c) := by
  obtain ⟨c, hs, hr, hfit, hch⟩ := checksL_at hck hkl
  exact ⟨c, hs, hr, hfit, _, List.getElem?_eq_getElem hkl, hch _ (List.getElem?_eq_getElem hkl)⟩

theorem dc4_data {k : Nat} {arms : List Nat}
    (hb : (⟨.slot 0xe8, .slot 0xf0, arms, .data k⟩ : BufRow) ∈ cutBufs addr% DTF + 0x28b8)
    (hf : (⟨.slot 0xf0, arms, .len k⟩ : Field) ∈ cutFields addr% DTF + 0x28b8) (ha : ArmOk σ arms)
    (hkl : k < (armChecks σ.t).length) {a : Word}
    (h0 : m'.load a 8 = some ((Loc.slot 0xe8).word σ m))
    (h8 : m'.load (a + 8) 8 = some ((Loc.slot 0xf0).word σ m)) :
    SliceAt m' a (payOf (restN k σ.payload)).length (payOf (restN k σ.payload)) := by
  obtain ⟨c, hs, hr, hfit, ch, -, hok⟩ := dc4_item hlive hk hB hF hck hkl
  obtain ⟨l, h, p, hd⟩ := chk_decodes hok
  rw [hr]
  exact slice_data hlive hk (hB _ hb ha) (hF _ hf ha) hs hfit hd h0 h8

theorem dc4_al {k : Nat} {arms : List Nat}
    (hb : (⟨.slot 0x98, .slot 0x90, arms, .al k⟩ : BufRow) ∈ cutBufs addr% DTF + 0x28b8)
    (ha : ArmOk σ arms) (hkl : k < (armChecks σ.t).length)
    (hal : (armChecks σ.t)[k]? = some .al) {a : Word}
    (h0 : m'.load a 8 = some ((Loc.slot 0x98).word σ m))
    (h8 : m'.load (a + 8) 8 = some ((Loc.slot 0x90).word σ m)) :
    ∃ is : List TX.EntryImage, is.length = (alOf (restN k σ.payload)).length ∧
      SliceAt m' a (alOf (restN k σ.payload)).length
        (TX.entriesBytes (alOf (restN k σ.payload)) is) ∧
      ∀ y ∈ List.zip (alOf (restN k σ.payload)) is, y.2.padding.length = 4 ∧
        (y.1.keys ≠ [] → RamRange y.2.keysPtr (TX.keySize * y.1.keys.length) ∧
          BytesAt m' y.2.keysPtr y.1.keys.flatten) := by
  obtain ⟨c, hs, hr, -, ch, hch, hok⟩ := dc4_item hlive hk hB hF hck hkl
  rw [hal, Option.some.injEq] at hch
  subst hch
  obtain ⟨es, n', hc⟩ := hok
  have he : alOf (restN k σ.payload) = es := by rw [hr, alOf, hc]
  rw [he]
  exact slice_al hlive hk (hB _ hb ha) hs hc h0 h8

theorem dc4_hashes (ht : σ.t = 3) {a : Word}
    (h0 : m'.load a 8 = some ((Loc.slot 0xc0).word σ m))
    (h8 : m'.load (a + 8) 8 = some ((Loc.reg 25).word σ m)) :
    SliceAt m' a (hashesOf (restN 10 σ.payload)).length (hashesOf (restN 10 σ.payload)).flatten := by
  have hkl : 10 < (armChecks σ.t).length := by rw [ht]; decide
  obtain ⟨c, hs, hr, -, ch, hch, hok⟩ := dc4_item hlive hk hB hF hck hkl
  rw [show (armChecks σ.t)[10]? = some .list by rw [ht]; rfl, Option.some.injEq] at hch
  subst hch
  obtain ⟨h, p, hd⟩ := hok
  have hw : FieldVal.AtB σ (restN 10 σ.payload) ((Loc.slot 0x130).word σ m) (.hwalk 10) :=
    row_val (f := ⟨.slot 0x130, [3], .hwalk 10⟩) hF hck (by decide) (by simp [ArmOk, ht])
      (by rw [ht]; decide)
  simp only [FieldVal.AtB, hr, payOf, hdOf_eq hd] at hw
  obtain ⟨hs', hw⟩ := hw
  have he : hashesOf (restN 10 σ.payload) = hs' := by
    simp only [hashesOf, hr, payOf, hdOf_eq hd, hw, Option.getD_some]
  rw [he]
  exact slice_hashes hlive hk (hB ⟨.slot 0xc0, .reg 25, [3], .hashes 10⟩ (by decide)
    (by simp [ArmOk, ht])) hs hd hw h0 h8

theorem dc4_auths (ht : σ.t = 4) {a a' : Word}
    (h0 : m'.load a 8 = some ((Loc.slot 0xc8).word σ m))
    (h8 : m'.load a' 8 = some ((Loc.slot 0x78).word σ m)) :
    ∃ q : Word, m'.load a 8 = some q ∧
      m'.load a' 8 = some (BitVec.ofNat 64 (authsOf (restN 9 σ.payload)).length) ∧
      (authsOf (restN 9 σ.payload) ≠ [] →
        RamRange q (0x90 * (authsOf (restN 9 σ.payload)).length)) ∧
      ∀ i (hi : i < (authsOf (restN 9 σ.payload)).length),
        AuthAt m' (q + BitVec.ofNat 64 (0x90 * i)) (authsOf (restN 9 σ.payload))[i] := by
  have hkl : 9 < (armChecks σ.t).length := by rw [ht]; decide
  obtain ⟨c, hs, hr, -, ch, hch, hok⟩ := dc4_item hlive hk hB hF hck hkl
  rw [show (armChecks σ.t)[9]? = some .list by rw [ht]; rfl, Option.some.injEq] at hch
  subst hch
  obtain ⟨h, p, hd⟩ := hok
  have hw : FieldVal.AtB σ (restN 9 σ.payload) ((Loc.slot 0x130).word σ m) (.awalk 9) :=
    row_val (f := ⟨.slot 0x130, [4], .awalk 9⟩) hF hck (by decide) (by simp [ArmOk, ht])
      (by rw [ht]; decide)
  simp only [FieldVal.AtB, hr, payOf, hdOf_eq hd] at hw
  obtain ⟨ts, hw⟩ := hw
  have he : authsOf (restN 9 σ.payload) = ts := by
    simp only [authsOf, hr, payOf, hdOf_eq hd, hw, Option.getD_some]
  rw [he]
  exact slice_auths hlive hk (hB ⟨.slot 0xc8, .slot 0x78, [4], .auths 9⟩ (by decide)
    (by simp [ArmOk, ht])) hs hd hw h0 h8

end

/-- The empty slice: the pointer word any, the length word 0. -/
theorem slice_nil {m : Machine} {a x : Word} (h0 : m.load a 8 = some x)
    (h8 : m.load (a + 8) 8 = some (w 0)) : SliceAt m a 0 [] :=
  ⟨x, h0, h8, fun h => absurd rfl h⟩

/-- An item value the row states as a constant. -/
theorem dc4_cst {σ : Sig} {m : Machine} (hF : FieldsOk σ m (cutFields addr% DTF + 0x28b8))
    (hck : ChecksL (armChecks σ.t) σ.payload) {loc : Loc} {arms : List Nat} {v : Nat}
    (hf : (⟨loc, arms, .cst v⟩ : Field) ∈ cutFields addr% DTF + 0x28b8) (ha : ArmOk σ arms)
    (hk : (FieldVal.cst v).k < (armChecks σ.t).length) : loc.word σ m = w v :=
  row_val (f := ⟨loc, arms, .cst v⟩) hF hck hf ha hk

/-! ## The leaf -/

/-- The source's facts at `DTF+0x28b8`: the row values, the checks, the buffer rows. -/
theorem dc4_src {σ : Sig} {m : Machine} (hA : (mkCut (table[152]!)).A σ m) :
    FieldsOk σ m (cutFields addr% DTF + 0x28b8) ∧ ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧
      ChecksOk σ (fieldCount σ.t) ∧ BufsOk σ m Xo (cutBufs addr% DTF + 0x28b8) := by
  have hne : (table[152]!).pc ≠ entry := by decide
  simp only [mkCut, if_neg hne, ACut, show (table[152]!).site = none by decide, reduceCtorEq,
    false_and, exists_false, or_false] at hA
  obtain ⟨-, -, -, -, -, -, ⟨L, Xo, Xl, hlive, hx, hb⟩, -, -, hfs⟩ := hA
  rw [show (table[152]!).pc = addr% DTF + 0x28b8 by decide] at hx hb hfs
  simp only [Extra, Nat.reduceEqDiff, if_false, or_true, if_true] at hx
  exact ⟨hfs, L, Xo, Xl, hlive, hx, hb⟩

/-- Two result words the leaf stores from row locations. -/
theorem res_pair {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {off : Nat} {loc loc' : Loc} (h0 : resWord d l off loc = true)
    (h8 : resWord d l (off + 8) loc' = true) :
    m'.load (σ.res + w off) 8 = some (loc.word σ m) ∧
      m'.load (σ.res + w off + 8) 8 = some (loc'.word σ m) :=
  ⟨res_word C h0, by rw [res_add8]; exact res_word C h8⟩

set_option hygiene false in
/-- A constant row entry of `DTF+0x28b8` (`hF`, `hck`, `ht` in scope). -/
local macro "cst " loc:term:max arms:term:max v:term:max : term =>
  `(dc4_cst (loc := $loc) (arms := $arms) (v := $v) hF hck (by decide) (by simp [ArmOk, ht])
    (by rw [ht]; decide))

/-- The success write's scalar fields, by arm. -/
theorem dc4_scal {σ : Sig} {m m' : Machine}
    (C : Ctx (table[152]!) ((leavesAt addr% DTF + 0x28b8)[0]!) σ m m')
    (hF : FieldsOk σ m (cutFields addr% DTF + 0x28b8)) (hck : ChecksL (armChecks σ.t) σ.payload)
    (h4 : σ.t ≤ 4) : TxScal m' σ.res (txOf σ.t σ.payload) := by
  obtain ht | ht | ht | ht | ht : σ.t = 0 ∨ σ.t = 1 ∨ σ.t = 2 ∨ σ.t = 3 ∨ σ.t = 4 := by omega
  · rw [show txOf σ.t σ.payload = legacyOf σ.payload by rw [ht]; rfl]
    exact scal_legacy C hF hck ht
  · rw [show txOf σ.t σ.payload = typedOf 1 σ.payload by rw [ht]; rfl]
    exact scal_t1 C hF hck ht
  · rw [show txOf σ.t σ.payload = typedOf 2 σ.payload by rw [ht]; rfl]
    exact scal_t2 C hF hck ht
  · rw [show txOf σ.t σ.payload = blobOf σ.payload by rw [ht]; rfl]
    exact scal_t3 C hF hck ht
  · rw [show txOf σ.t σ.payload = authOf σ.payload by rw [ht]; rfl]
    exact scal_t4 C hF hck ht

/-- The success write's four slices, by arm. -/
theorem dc4_bufs {σ : Sig} {m m' : Machine} {L Xo Xl : List (Word × Nat)}
    (C : Ctx (table[152]!) ((leavesAt addr% DTF + 0x28b8)[0]!) σ m m')
    (hlive : Live σ m L (Xo ++ Xl)) (hk : XoKept Xo m m')
    (hB : BufsOk σ m Xo (cutBufs addr% DTF + 0x28b8)) (hF : FieldsOk σ m (cutFields addr% DTF + 0x28b8))
    (hck : ChecksL (armChecks σ.t) σ.payload) (h4 : σ.t ≤ 4) :
    TxBufs m' σ.res (txOf σ.t σ.payload) := by
  obtain ⟨d0, d8⟩ := res_pair C (off := 0xc0) (loc := .slot 0xe8) (loc' := .slot 0xf0) (by decide)
    (by decide)
  obtain ⟨a0, a8⟩ := res_pair C (off := 0xd0) (loc := .slot 0x98) (loc' := .slot 0x90) (by decide)
    (by decide)
  obtain ⟨b0, b8⟩ := res_pair C (off := 0xe0) (loc := .slot 0xc0) (loc' := .reg 25) (by decide)
    (by decide)
  have t0 := res_word C (off := 0xf0) (loc := .slot 0xc8) (by decide)
  have t8 := res_word C (off := 0xf8) (loc := .slot 0x78) (by decide)
  obtain ht | ht | ht | ht | ht : σ.t = 0 ∨ σ.t = 1 ∨ σ.t = 2 ∨ σ.t = 3 ∨ σ.t = 4 := by omega
  · rw [show txOf σ.t σ.payload = legacyOf σ.payload by rw [ht]; rfl]
    exact ⟨dc4_data hlive hk hB hF hck (k := 5) (arms := [0]) (by decide) (by decide)
      (by simp [ArmOk, ht]) (by rw [ht]; decide) d0 d8,
      ⟨[], rfl, slice_nil a0 (a8.trans (congrArg some (cst (.slot 0x90) [0] 0))),
        fun y hy => by simp at hy⟩,
      slice_nil b0 (b8.trans (congrArg some (cst (.reg 25) [0, 1, 2, 4] 0))),
      ⟨_, t0, t8.trans (congrArg some (cst (.slot 0x78) [0, 1, 2, 3] 0)), fun h => absurd rfl h,
        fun i hi => absurd hi (Nat.not_lt_zero _)⟩⟩
  · rw [show txOf σ.t σ.payload = typedOf 1 σ.payload by rw [ht]; rfl]
    exact ⟨dc4_data hlive hk hB hF hck (k := 6) (arms := [1]) (by decide) (by decide)
      (by simp [ArmOk, ht]) (by rw [ht]; decide) d0 d8,
      dc4_al hlive hk hB hF hck (k := 7) (arms := [1]) (by decide) (by simp [ArmOk, ht])
        (by rw [ht]; decide) (by rw [ht]; rfl) a0 a8,
      slice_nil b0 (b8.trans (congrArg some (cst (.reg 25) [0, 1, 2, 4] 0))),
      ⟨_, t0, t8.trans (congrArg some (cst (.slot 0x78) [0, 1, 2, 3] 0)), fun h => absurd rfl h,
        fun i hi => absurd hi (Nat.not_lt_zero _)⟩⟩
  · rw [show txOf σ.t σ.payload = typedOf 2 σ.payload by rw [ht]; rfl]
    exact ⟨dc4_data hlive hk hB hF hck (k := 7) (arms := [2, 3, 4]) (by decide) (by decide)
      (by simp [ArmOk, ht]) (by rw [ht]; decide) d0 d8,
      dc4_al hlive hk hB hF hck (k := 8) (arms := [2, 3, 4]) (by decide) (by simp [ArmOk, ht])
        (by rw [ht]; decide) (by rw [ht]; rfl) a0 a8,
      slice_nil b0 (b8.trans (congrArg some (cst (.reg 25) [0, 1, 2, 4] 0))),
      ⟨_, t0, t8.trans (congrArg some (cst (.slot 0x78) [0, 1, 2, 3] 0)), fun h => absurd rfl h,
        fun i hi => absurd hi (Nat.not_lt_zero _)⟩⟩
  · rw [show txOf σ.t σ.payload = blobOf σ.payload by rw [ht]; rfl]
    exact ⟨dc4_data hlive hk hB hF hck (k := 7) (arms := [2, 3, 4]) (by decide) (by decide)
      (by simp [ArmOk, ht]) (by rw [ht]; decide) d0 d8,
      dc4_al hlive hk hB hF hck (k := 8) (arms := [2, 3, 4]) (by decide) (by simp [ArmOk, ht])
        (by rw [ht]; decide) (by rw [ht]; rfl) a0 a8,
      dc4_hashes hlive hk hB hF hck ht b0 b8,
      ⟨_, t0, t8.trans (congrArg some (cst (.slot 0x78) [0, 1, 2, 3] 0)), fun h => absurd rfl h,
        fun i hi => absurd hi (Nat.not_lt_zero _)⟩⟩
  · rw [show txOf σ.t σ.payload = authOf σ.payload by rw [ht]; rfl]
    exact ⟨dc4_data hlive hk hB hF hck (k := 7) (arms := [2, 3, 4]) (by decide) (by decide)
      (by simp [ArmOk, ht]) (by rw [ht]; decide) d0 d8,
      dc4_al hlive hk hB hF hck (k := 8) (arms := [2, 3, 4]) (by decide) (by simp [ArmOk, ht])
        (by rw [ht]; decide) (by rw [ht]; rfl) a0 a8,
      slice_nil b0 (b8.trans (congrArg some (cst (.reg 25) [0, 1, 2, 4] 0))),
      dc4_auths hlive hk hB hF hck ht t0 t8⟩

/-- The success write (`DTF+0x28b8`, leaf 0): the result is `txOf` of the payload, error 0. -/
theorem DTF.leaf_28b8_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[152]! (((DTF.plan img).leaves addr% DTF + 0x28b8)[0]!) := by
  intro img
  refine leaf_at_x (table[152]!) (table[58]!) ((leavesAt addr% DTF + 0x28b8)[0]!) (by decide)
    (DTF.cut_28b8 img) (by decide) (by decide) (by decide) rfl (by decide) ?_
  intro σ m m' hA hc C
  obtain ⟨hF, L, Xo, Xl, hlive, hchk, hB⟩ := dc4_src hA
  have hpre := C.F.common.2.1
  have hck := checksL_full hpre hchk
  obtain ⟨hlive', hkeep⟩ := heap_leaf C hlive
  have hk : XoKept Xo m m' := fun b hb a ha => hkeep b (List.mem_append_left _ hb) a ha
  have hsh : SrcHeap (table[152]!) σ m Xo := ⟨⟨L, Xl, hlive⟩, srcBufs_plain (by decide) C.wf C.hm
    C.hS (by rw [show (table[152]!).pc = addr% DTF + 0x28b8 by decide]; exact hB)⟩
  -- the error halfword
  have herr : m'.load (σ.res + w errOff) 2 = some 0 := by
    have hR : ((leavesAt addr% DTF + 0x28b8)[0]!).S.regions[1]? = some resR := by rw [C.hS']; rfl
    have hl := load_cst C.wf' C.hm' hR (off := errOff) (n := 2)
      (by simp only [envOf, entryEnv, Env.size, regionsOf]; simp [errOff, resultBytes])
    rw [env_base1, show readConst ((leavesAt addr% DTF + 0x28b8)[0]!).S 1 errOff 2 = .bytes (.lit 0) 0 2
      by decide] at hl
    rw [hl]
    simp only [Sym.eval]
    decide
  have h4 : σ.t ≤ 4 := hpre.2.2.2.2.2.2.2.2.2.1
  refine ⟨⟨L, Xo, Xl, hlive', ?_, .inl hsh⟩, ?_, ?_⟩
  · rw [show (table[58]!).pc = addr% DTF + 0xcec by decide]
    simp only [Extra, Nat.reduceEqDiff, if_false, if_true]
    exact .inr ⟨txOf σ.t σ.payload, decode_dc4 hpre hF hchk, herr,
      txAt_of (dc4_scal C hF hck h4) (dc4_bufs C hlive hk hB hF hck h4)⟩
  · rw [show budgetAt (table[58]!).pc = (15, .none) from rfl]; trivial
  · unfold budgetOf restLen
    rw [show budgetAt (table[58]!).pc = (15, .none) from rfl,
      show budgetAt (table[152]!).pc = (79, .none) from rfl,
      show (table[58]!).rest.find? (·.len) = none by decide,
      show (table[152]!).rest.find? (·.len) = none by decide,
      show ((leavesAt addr% DTF + 0x28b8)[0]!).S.steps - (table[152]!).shape.S.steps = 64 by decide]
    simp only [innerOf]
    omega

end ZesuExec.Fn.DTF
