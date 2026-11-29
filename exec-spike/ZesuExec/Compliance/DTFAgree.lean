import ZesuExec.Compliance.DTFSail
import ZesuExec.Compliance.TX
import ZesuExec.Fn.DTF.Spec

/-!
# DTF `rlp_decode.decodeTxFields`: the reference decoder against Sail's closed form

`decode_rel`: on `decodeTxFields`'s domain, `Fn.DTF.decode t payload` (the candidate `Post`
states) agrees with `sailDecode t limit payload` (`CandRel`: both reject, or both accept and the
compared fields agree, `Agree`), or a known divergence class applies (`bugTrigger`). The classes
were read off the disassembly-derived decoder (`Fn.DTF.body`) against `decode_*_tx`; each has a
witness in `DTF.lean`. The access list reuses TX's agreement (`TX.access_rel`) and TX's classes.

The proof walks both decoders field by field in item order (`Relates`): each field either decodes
on both sides to related values, fails on both, or meets a class at that item (`atField`).
-/

namespace ZesuExec.Compliance.DTF
open ZesuExec ZesuExec.Fn.F2 ZesuExec.Compliance ZesuExec.Compliance.F2

abbrev P := StateT (List Byte) Option

/-! ## Items -/

theorem skip_add : ∀ (n1 n2 : Nat) (xs : List Byte),
    skip (n1 + n2) xs = (skip n1 xs).bind (skip n2) := by
  intro n1
  induction n1 with
  | zero => intro n2 xs; simp [skip]
  | succ n ih =>
    intro n2 xs
    rw [Nat.add_right_comm]
    simp only [skip]
    rcases sailItem xs with _ | ⟨l, off, len⟩
    · rfl
    · exact ih n2 _

theorem bind_app {α β : Type} (p : P α) (f : α → P β) (xs : List Byte) :
    (p >>= f) xs = (p xs).bind fun ar => f ar.1 ar.2 := by
  show (p xs >>= fun ar => f ar.1 ar.2) = _
  rfl

@[simp] theorem failure_app {α : Type} (xs : List Byte) : (failure : P α) xs = none := rfl
@[simp] theorem pure_app {α : Type} (a : α) (xs : List Byte) : (pure a : P α) xs = some (a, xs) :=
  rfl
theorem ite_app {α : Type} (c : Prop) [Decidable c] (p q : P α) (xs : List Byte) :
    (if c then p else q) xs = if c then p xs else q xs := by
  split <;> rfl

/-- Under `HeaderFits` (and a length below `2^64`), `decodeItem` is Sail's item decoder. -/
theorem item_eq (xs : List Byte) (hf : Fn.TX.HeaderFits xs) (hl : xs.length ≤ 2 ^ 30) :
    Fn.DTF.item xs = match sailItem xs with
      | none => none
      | some (l, off, len) => some ((l, (xs.drop off).take len), xs.drop (off + len)) := by
  unfold Fn.DTF.item
  rw [Compliance.TX.fits_eq xs hf]
  rcases h : sailItem xs with _ | ⟨l, off, len⟩
  · rfl
  · have := sailItem_len_lt _ _ _ _ h
    simp only [ofSail, Fn.TX.itemPayload, Compliance.TX.itemRest_eq xs off len (by omega)]

theorem bv_bind {α : Type} (xs : List Byte) (hf : Fn.TX.HeaderFits xs) (hl : xs.length ≤ 2 ^ 30)
    (f : List Byte → P α) :
    (Fn.DTF.bytesView >>= f) xs = match sailItem xs with
      | some (false, off, len) => f ((xs.drop off).take len) (xs.drop (off + len))
      | _ => none := by
  simp only [Fn.DTF.bytesView, bind_app, item_eq xs hf hl]
  rcases sailItem xs with _ | ⟨_ | _, off, len⟩ <;> rfl

/-! ## Field kinds and divergence classes -/

/-- The kind of a top-level field: which `decodeTxFields` helper and which Sail decoder read it. -/
inductive FK
  /-- `txU64` / `rlp_decode_uint64` (chain id, gas limit). -/
  | u64
  /-- `txNonce` / `rlp_decode_u256`. -/
  | nonce
  /-- `txNonce` / `rlp_decode_uint64` (EIP-7702). -/
  | nonce64
  /-- `txU128` / `rlp_decode_u256` (gas price, fees). -/
  | fee
  /-- `txU256` / `rlp_decode_u256` (value, `r`, `s`). -/
  | u256
  /-- `txAddr` / `rlp_decode_word`. -/
  | to
  /-- `txBytesView` / `tx_input_span`. -/
  | data
  /-- `txAccessList` / `decode_access_list`. -/
  | al
  /-- `txHashList` / `decode_blob_hashes` with the blob limit. -/
  | blobs (limit : Nat)
  /-- `txAuthList` / `decode_auth_list`. -/
  | auths
  /-- typed `v`: `txU64` / `rlp_decode_word`. -/
  | vTyped
  /-- legacy `v`: `txU256` / `rlp_decode_word`. -/
  | vLegacy
  deriving DecidableEq, Repr

/-- The fields of envelope type `t ≤ 4`, in item order. -/
def sched (t limit : Nat) : List FK :=
  match t with
  | 0 => [.nonce, .fee, .u64, .to, .u256, .data, .vLegacy, .u256, .u256]
  | 1 => [.u64, .nonce, .fee, .u64, .to, .u256, .data, .al, .vTyped, .u256, .u256]
  | 2 => [.u64, .nonce, .fee, .fee, .u64, .to, .u256, .data, .al, .vTyped, .u256, .u256]
  | 3 => [.u64, .nonce, .fee, .fee, .u64, .to, .u256, .data, .al, .fee, .blobs limit, .vTyped,
      .u256, .u256]
  | _ => [.u64, .nonce64, .fee, .fee, .u64, .to, .u256, .data, .al, .auths, .vTyped, .u256, .u256]

/-- Divergence classes between `decodeTxFields` and EVM-Sail's `decode_*_tx` (derived here; no
zesislar transcription exists). `tx b` are TX's access-list classes, met by the access list. -/
inductive DtfBug
  | tx (b : KnownBug)
  /-- An integer field is a non-canonical string (leading zero byte, or a header that is not the
  short canonical form) of a length both accept; `txU64`/`txNonce`/`txU128`/`txU256` fold it,
  Sail's `rlp_decode_uint64`/`rlp_decode_u256` reject it. -/
  | uintNonCanonical
  /-- The nonce is a string longer than 8 bytes: `txNonce` clamps it to `2^64 - 1`, Sail decodes a
  256-bit integer (or, EIP-7702, rejects it). -/
  | nonceOver8
  /-- A gas price or fee is a string longer than 16 bytes: `txU128` clamps it to `2^128 - 1`, Sail
  decodes a 256-bit integer (or rejects more than 32 bytes). -/
  | feeOver16
  /-- The recipient is a string of 1 to 32 bytes other than 20: `txAddr` rejects it, Sail decodes
  it as a word. -/
  | toLength
  /-- The data field is a list: `txBytesView` rejects it, Sail's `tx_input_span` takes its
  content. -/
  | dataList
  /-- A typed `v` is a string of 9 to 32 bytes: `txU64` rejects it, Sail decodes it as a word. -/
  | vOver8
  /-- A blob hash is a 32-byte string whose header is not the single byte `a0`: `txHashList`
  accepts it, Sail rejects it. -/
  | blobHashHeader
  /-- A blob hash's version byte is not `01`: `txHashList` accepts it, Sail rejects it. -/
  | blobHashVersion
  /-- More blob hashes than the blob limit: `txHashList` has no limit, Sail rejects. -/
  | blobCountAboveLimit
  /-- An authorization tuple is a list whose fields `txAuthList` rejects; Sail validates only that
  each tuple is a list. -/
  | authTupleFields
  /-- Bytes follow the last field: `decodeTxFields` never reads them, Sail rejects them. -/
  | trailingBytes
  deriving DecidableEq, Repr

def dtfBugs : List DtfBug :=
  [.tx .accessListAddressLength, .tx .accessListKeyLength, .tx .accessListEntryTrailingBytes,
   .uintNonCanonical, .nonceOver8, .feeOver16, .toLength, .dataList, .vOver8, .blobHashHeader,
   .blobHashVersion, .blobCountAboveLimit, .authTupleFields, .trailingBytes]

/-- The item at `xs` is a string with header and content lengths meeting `p`. -/
def strItem (xs : List Byte) (p : Nat → Nat → Bool) : Bool :=
  match sailItem xs with
  | some (false, off, len) => p off len
  | _ => false

/-- The item at `xs` is a list. -/
def listItem (xs : List Byte) : Bool :=
  match sailItem xs with
  | some (true, _, _) => true
  | _ => false

/-- A non-canonical integer string of at most `w` bytes. -/
def nonCanon (w : Nat) (xs : List Byte) : Bool :=
  strItem xs fun off len => decide (len ≤ w) && !uintCanon xs off len

/-- The item starts of a list payload (at most `f` items). -/
def items : Nat → List Byte → List (List Byte)
  | _, [] => []
  | 0, _ :: _ => []
  | f + 1, xs@(_ :: _) =>
    match sailItem xs with
    | none => []
    | some (_, off, len) => xs :: items f (xs.drop (off + len))

/-- The item starts inside the list item at `xs`, if it is a list. -/
def inner (xs : List Byte) : Option (List (List Byte)) :=
  match sailItem xs with
  | some (true, off, len) => some (items len ((xs.drop off).take len))
  | _ => none

/-- A 32-byte string item `h`, with its header length and first two bytes. -/
def hashItem (h : List Byte) (p : Nat → Byte → Byte → Bool) : Bool :=
  strItem h fun off len => len == 32 && p off (h[0]?.getD 0) (h[1]?.getD 0)

/-- Class `bug` at a field of kind `k` whose item starts at `xs`. -/
def fieldBug : FK → DtfBug → List Byte → Bool
  | .u64, .uintNonCanonical, xs => nonCanon 8 xs
  | .nonce, .uintNonCanonical, xs => nonCanon 8 xs
  | .nonce64, .uintNonCanonical, xs => nonCanon 8 xs
  | .fee, .uintNonCanonical, xs => nonCanon 16 xs
  | .u256, .uintNonCanonical, xs => nonCanon 32 xs
  | .nonce, .nonceOver8, xs => strItem xs fun _ len => decide (8 < len)
  | .nonce64, .nonceOver8, xs => strItem xs fun _ len => decide (8 < len)
  | .fee, .feeOver16, xs => strItem xs fun _ len => decide (16 < len)
  | .to, .toLength, xs => strItem xs fun _ len => len != 0 && len != 20 && decide (len ≤ 32)
  | .data, .dataList, xs => listItem xs
  | .vTyped, .vOver8, xs => strItem xs fun _ len => decide (8 < len) && decide (len ≤ 32)
  | .al, .tx b, xs => Compliance.TX.bugTrigger b xs
  | .blobs _, .blobHashHeader, xs =>
    ((inner xs).getD []).any fun h => hashItem h fun off b0 _ => off != 1 || b0 != 0xa0
  | .blobs _, .blobHashVersion, xs =>
    ((inner xs).getD []).any fun h => hashItem h fun off b0 b1 => off == 1 && b0 == 0xa0 && b1 != 1
  | .blobs limit, .blobCountAboveLimit, xs => decide (limit < ((inner xs).getD []).length)
  | .auths, .authTupleFields, xs =>
    ((inner xs).getD []).any fun h => listItem h && (Fn.DTF.auth h).isNone
  | _, _, _ => false

/-- Class `bug` at some field of `ks` reached along the items of `xs`. -/
def atField : List FK → DtfBug → List Byte → Bool
  | [], _, _ => false
  | k :: ks, bug, xs => fieldBug k bug xs ||
    match sailItem xs with
    | some (_, off, len) => atField ks bug (xs.drop (off + len))
    | none => false

/-- Class `bug` for envelope type `t`, blob limit `limit`, on `payload`. -/
def bugTrigger (t limit : Nat) (payload : List Byte) : DtfBug → Bool
  | .trailingBytes =>
    match skip (sched t limit).length payload with
    | some (_ :: _) => true
    | _ => false
  | bug => atField (sched t limit) bug payload

/-! ## Walking both decoders -/

/-- At bytes `xs`, the decoders `p` (binary) and `q` (Sail) over the fields `ks` both succeed with
related values and the same rest (the bytes after `ks.length` items), both fail, or a class
applies at one of the fields. -/
def Relates {α β : Type} (R : α → β → Prop) (ks : List FK) (p : P α) (q : P β) (xs : List Byte) :
    Prop :=
  (∃ a b r, p xs = some (a, r) ∧ q xs = some (b, r) ∧ R a b ∧ skip ks.length xs = some r) ∨
  (p xs = none ∧ q xs = none) ∨ ∃ bug, atField ks bug xs = true

theorem atField_append_left (ks1 ks2 : List FK) (bug : DtfBug) :
    ∀ xs, atField ks1 bug xs = true → atField (ks1 ++ ks2) bug xs = true := by
  induction ks1 with
  | nil => intro xs h; simp [atField] at h
  | cons k ks ih =>
    intro xs h
    simp only [atField, List.cons_append, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact .inl h
    · right
      revert h
      rcases sailItem xs with _ | ⟨l, off, len⟩
      · exact id
      · exact ih _

theorem atField_append_right (ks1 ks2 : List FK) (bug : DtfBug) :
    ∀ xs r, skip ks1.length xs = some r → atField ks2 bug r = true →
      atField (ks1 ++ ks2) bug xs = true := by
  induction ks1 with
  | nil => intro xs r h h2; simp only [skip, List.length_nil, Option.some.injEq] at h; subst h; exact h2
  | cons k ks ih =>
    intro xs r h h2
    simp only [atField, List.cons_append, Bool.or_eq_true, List.length_cons, skip] at h ⊢
    right
    revert h
    rcases sailItem xs with _ | ⟨l, off, len⟩
    · intro h; cases h
    · intro h; exact ih _ r h h2

theorem Relates.bind {α β γ δ : Type} {R1 : α → β → Prop} {R2 : γ → δ → Prop} {ks1 ks2 : List FK}
    {p : P α} {q : P β} {f : α → P γ} {g : β → P δ} {xs : List Byte}
    (h1 : Relates R1 ks1 p q xs)
    (h2 : ∀ a b r, R1 a b → p xs = some (a, r) → q xs = some (b, r) →
      skip ks1.length xs = some r → Relates R2 ks2 (f a) (g b) r) :
    Relates R2 (ks1 ++ ks2) (p >>= f) (q >>= g) xs := by
  rcases h1 with ⟨a, b, r, hp, hq, hR, hs⟩ | ⟨hp, hq⟩ | ⟨bug, hb⟩
  · rcases h2 a b r hR hp hq hs with ⟨c, d, r', hf, hg, hR', hs'⟩ | ⟨hf, hg⟩ | ⟨bug, hb⟩
    · left
      refine ⟨c, d, r', by rw [bind_app, hp]; exact hf, by rw [bind_app, hq]; exact hg, hR', ?_⟩
      rw [List.length_append, skip_add, hs]; exact hs'
    · right; left
      exact ⟨by rw [bind_app, hp]; exact hf, by rw [bind_app, hq]; exact hg⟩
    · right; right; exact ⟨bug, atField_append_right ks1 ks2 bug xs r hs hb⟩
  · right; left
    exact ⟨by rw [bind_app, hp]; rfl, by rw [bind_app, hq]; rfl⟩
  · right; right; exact ⟨bug, atField_append_left ks1 ks2 bug xs hb⟩

theorem Relates.pure {α β : Type} {R : α → β → Prop} {a : α} {b : β} {xs : List Byte}
    (h : R a b) : Relates R [] (Pure.pure a) (Pure.pure b) xs :=
  .inl ⟨a, b, xs, rfl, rfl, h, rfl⟩

theorem Relates.map {α β γ δ : Type} {R1 : α → β → Prop} {R2 : γ → δ → Prop} {ks : List FK}
    {p : P α} {q : P β} {f : α → γ} {g : β → δ} {xs : List Byte} (h : Relates R1 ks p q xs)
    (hfg : ∀ a b, R1 a b → R2 (f a) (g b)) : Relates R2 ks (f <$> p) (g <$> q) xs := by
  have := Relates.bind (ks2 := []) (f := fun a => Pure.pure (f a)) (g := fun b => Pure.pure (g b))
    h (fun a b _ hR _ _ _ => Relates.pure (hfg a b hR))
  rw [List.append_nil] at this
  rwa [map_eq_pure_bind, map_eq_pure_bind]

/-- One field: on each item the decoders relate, or fail together, or the field's class applies;
without an item both fail. -/
theorem rel_one {α β : Type} {R : α → β → Prop} {k : FK} {p : P α} {q : P β} {xs : List Byte}
    (hn : sailItem xs = none → p xs = none ∧ q xs = none)
    (hs : ∀ l off len, sailItem xs = some (l, off, len) →
      (∃ a b, p xs = some (a, xs.drop (off + len)) ∧ q xs = some (b, xs.drop (off + len)) ∧
        R a b) ∨ (p xs = none ∧ q xs = none) ∨ ∃ bug, fieldBug k bug xs = true) :
    Relates R [k] p q xs := by
  rcases h : sailItem xs with _ | ⟨l, off, len⟩
  · exact .inr (.inl (hn h))
  · rcases hs l off len h with ⟨a, b, hp, hq, hR⟩ | hb | ⟨bug, hb⟩
    · exact .inl ⟨a, b, _, hp, hq, hR, by simp [skip, h]⟩
    · exact .inr (.inl hb)
    · exact .inr (.inr ⟨bug, by simp [atField, hb]⟩)

/-! ## The fields -/

theorem take_len {xs : List Byte} {l : Bool} {off len : Nat}
    (h : sailItem xs = some (l, off, len)) : ((xs.drop off).take len).length = len := by
  have := (sailItem_len_lt _ _ _ _ h).2.1
  simp; omega

theorem rel_u64 (xs : List Byte) (hf : Fn.TX.HeaderFits xs) (hl : xs.length ≤ 2 ^ 30) :
    Relates Eq [.u64] Fn.DTF.u64 (fld sU64) xs := by
  refine rel_one (fun h => by simp [Fn.DTF.u64, bv_bind xs hf hl, fld, h]) ?_
  intro l off len h
  have hb := take_len h
  simp only [Fn.DTF.u64, bv_bind xs hf hl, fld, h, sU64]
  cases l
  · by_cases h8 : len ≤ 8
    · by_cases hc : uintCanon xs off len = true
      · left
        exact ⟨bigEndian ((xs.drop off).take len), _, by simp [Fn.DTF.be, ite_app, hb, h8],
          by simp [h8, hc], rfl⟩
      · right; right
        exact ⟨.uintNonCanonical, by simp [fieldBug, nonCanon, strItem, h, h8, hc]⟩
    · right; left; simp [ite_app, hb, h8]
  · right; left; simp

theorem rel_nonce (xs : List Byte) (hf : Fn.TX.HeaderFits xs) (hl : xs.length ≤ 2 ^ 30) :
    Relates Eq [.nonce] Fn.DTF.nonce (fld sU256) xs := by
  refine rel_one (fun h => by simp [Fn.DTF.nonce, bv_bind xs hf hl, fld, h]) ?_
  intro l off len h
  have hb := take_len h
  simp only [Fn.DTF.nonce, bv_bind xs hf hl, fld, h, sU256]
  cases l
  · by_cases h8 : len ≤ 8
    · by_cases hc : uintCanon xs off len = true
      · left
        exact ⟨bigEndian ((xs.drop off).take len), _, by simp [Fn.DTF.be, hb, show ¬ 8 < len by omega],
          by simp [hc, show ¬ 32 < len by omega], rfl⟩
      · right; right
        exact ⟨.uintNonCanonical, by simp [fieldBug, nonCanon, strItem, h, h8, hc]⟩
    · right; right
      exact ⟨.nonceOver8, by simp [fieldBug, strItem, h]; omega⟩
  · right; left; simp

theorem rel_nonce64 (xs : List Byte) (hf : Fn.TX.HeaderFits xs) (hl : xs.length ≤ 2 ^ 30) :
    Relates Eq [.nonce64] Fn.DTF.nonce (fld sU64) xs := by
  refine rel_one (fun h => by simp [Fn.DTF.nonce, bv_bind xs hf hl, fld, h]) ?_
  intro l off len h
  have hb := take_len h
  simp only [Fn.DTF.nonce, bv_bind xs hf hl, fld, h, sU64]
  cases l
  · by_cases h8 : len ≤ 8
    · by_cases hc : uintCanon xs off len = true
      · left
        exact ⟨bigEndian ((xs.drop off).take len), _, by simp [Fn.DTF.be, hb, show ¬ 8 < len by omega],
          by simp [hc, h8], rfl⟩
      · right; right
        exact ⟨.uintNonCanonical, by simp [fieldBug, nonCanon, strItem, h, h8, hc]⟩
    · right; right
      exact ⟨.nonceOver8, by simp [fieldBug, strItem, h]; omega⟩
  · right; left; simp

theorem rel_fee (xs : List Byte) (hf : Fn.TX.HeaderFits xs) (hl : xs.length ≤ 2 ^ 30) :
    Relates Eq [.fee] Fn.DTF.u128 (fld sU256) xs := by
  refine rel_one (fun h => by simp [Fn.DTF.u128, bv_bind xs hf hl, fld, h]) ?_
  intro l off len h
  have hb := take_len h
  simp only [Fn.DTF.u128, bv_bind xs hf hl, fld, h, sU256]
  cases l
  · by_cases h16 : len ≤ 16
    · by_cases hc : uintCanon xs off len = true
      · left
        exact ⟨bigEndian ((xs.drop off).take len), _,
          by simp [Fn.DTF.be, hb, show ¬ 16 < len by omega],
          by simp [hc, show ¬ 32 < len by omega], rfl⟩
      · right; right
        exact ⟨.uintNonCanonical, by simp [fieldBug, nonCanon, strItem, h, h16, hc]⟩
    · right; right
      exact ⟨.feeOver16, by simp [fieldBug, strItem, h]; omega⟩
  · right; left; simp

theorem rel_u256 (xs : List Byte) (hf : Fn.TX.HeaderFits xs) (hl : xs.length ≤ 2 ^ 30) :
    Relates Eq [.u256] Fn.DTF.u256 (fld sU256) xs := by
  refine rel_one (fun h => by simp [Fn.DTF.u256, bv_bind xs hf hl, fld, h]) ?_
  intro l off len h
  have hb := take_len h
  simp only [Fn.DTF.u256, bv_bind xs hf hl, fld, h, sU256]
  cases l
  · by_cases h32 : len ≤ 32
    · by_cases hc : uintCanon xs off len = true
      · left
        exact ⟨bigEndian ((xs.drop off).take len), _, by simp [Fn.DTF.be, ite_app, hb, h32],
          by simp [hc, show ¬ 32 < len by omega], rfl⟩
      · right; right
        exact ⟨.uintNonCanonical, by simp [fieldBug, nonCanon, strItem, h, h32, hc]⟩
    · right; left; simp [ite_app, hb, h32]
  · right; left; simp

theorem rel_vLegacy (xs : List Byte) (hf : Fn.TX.HeaderFits xs) (hl : xs.length ≤ 2 ^ 30) :
    Relates Eq [.vLegacy] Fn.DTF.u256 (fld sWord) xs := by
  refine rel_one (fun h => by simp [Fn.DTF.u256, bv_bind xs hf hl, fld, h]) ?_
  intro l off len h
  have hb := take_len h
  simp only [Fn.DTF.u256, bv_bind xs hf hl, fld, h, sWord]
  cases l
  · by_cases h32 : len ≤ 32
    · left
      exact ⟨bigEndian ((xs.drop off).take len), _, by simp [Fn.DTF.be, ite_app, hb, h32],
        by simp [show ¬ 32 < len by omega], rfl⟩
    · right; left; simp [ite_app, hb, h32]
  · right; left; simp

theorem rel_vTyped (xs : List Byte) (hf : Fn.TX.HeaderFits xs) (hl : xs.length ≤ 2 ^ 30) :
    Relates Eq [.vTyped] Fn.DTF.u64 (fld sWord) xs := by
  refine rel_one (fun h => by simp [Fn.DTF.u64, bv_bind xs hf hl, fld, h]) ?_
  intro l off len h
  have hb := take_len h
  simp only [Fn.DTF.u64, bv_bind xs hf hl, fld, h, sWord]
  cases l
  · by_cases h8 : len ≤ 8
    · left
      exact ⟨bigEndian ((xs.drop off).take len), _, by simp [Fn.DTF.be, ite_app, hb, h8],
        by simp [show ¬ 32 < len by omega], rfl⟩
    · by_cases h32 : len ≤ 32
      · right; right
        exact ⟨.vOver8, by simp [fieldBug, strItem, h]; omega⟩
      · right; left; simp [ite_app, hb, h8]; omega
  · right; left; simp

/-- The recipient: `null` exactly when Sail's `is_create`; a 20-byte address is Sail's word. -/
def RTo (a : Option (List Byte)) (b : Bool × Nat) : Prop :=
  (b.1 = true ↔ a = none) ∧ ∀ x, a = some x → b.2 = bigEndian x

theorem rel_to (xs : List Byte) (hf : Fn.TX.HeaderFits xs) (hl : xs.length ≤ 2 ^ 30) :
    Relates RTo [.to] Fn.DTF.addr (fld sTo) xs := by
  refine rel_one (fun h => by simp [Fn.DTF.addr, bind_app, item_eq xs hf hl, fld, h]) ?_
  intro l off len h
  have hb := take_len h
  have hfit := (sailItem_len_lt _ _ _ _ h).2.1
  simp only [Fn.DTF.addr, bind_app, item_eq xs hf hl, fld, h, sTo, sWord]
  cases l
  · by_cases h0 : len = 0
    · subst h0
      left
      exact ⟨none, (true, bigEndian ((xs.drop off).take 0)), by simp [ite_app], by simp,
        by simp [RTo]⟩
    · by_cases h20 : len = 20
      · subst h20
        left
        exact ⟨some ((xs.drop off).take 20), (false, bigEndian ((xs.drop off).take 20)),
          by simp [ite_app, hb]; omega, by simp, by simp [RTo]⟩
      · by_cases h32 : len ≤ 32
        · right; right
          exact ⟨.toLength, by simp [fieldBug, strItem, h, h0, h20, h32]⟩
        · right; left; simp [ite_app, hb, h0, h20]; omega
  · right; left; simp

theorem rel_data (xs : List Byte) (hf : Fn.TX.HeaderFits xs) (hl : xs.length ≤ 2 ^ 30) :
    Relates Eq [.data] Fn.DTF.bytesView (fld sData) xs := by
  refine rel_one (fun h => by
    simp [show Fn.DTF.bytesView xs = (Fn.DTF.bytesView >>= pure) xs by rw [bind_pure],
      bv_bind xs hf hl, fld, h]) ?_
  intro l off len h
  have hfit := (sailItem_len_lt _ _ _ _ h).2.1
  rw [show Fn.DTF.bytesView xs = (Fn.DTF.bytesView >>= pure) xs by rw [bind_pure],
    bv_bind xs hf hl]
  simp only [fld, h, sData]
  cases l
  · left
    exact ⟨(xs.drop off).take len, _, by simp, by simp [show len ≤ 2 ^ 30 by omega], rfl⟩
  · right; right
    exact ⟨.dataList, by simp [fieldBug, listItem, h]⟩

/-! ## The access list (TX's agreement) -/

theorem sAl_eq {xs : List Byte} {l : Bool} {off len : Nat} (h : sailItem xs = some (l, off, len)) :
    sAl xs l off len = sailAccess xs := by
  simp [sAl, sailAccess, h]

theorem cand_consumed {xs : List Byte} (hf : Fn.TX.HeaderFits xs) (hl : xs.length ≤ 2 ^ 30)
    {l : Bool} {off len : Nat}
    (h : sailItem xs = some (l, off, len)) {es : List Fn.TX.EntryValue} {n : Nat}
    (hc : Fn.TX.candidate xs = .accepted es n) : n = off + len := by
  have hw := (sailItem_len_lt _ _ _ _ h)
  unfold Fn.TX.candidate Fn.TX.walk at hc
  rw [Compliance.TX.fits_eq xs hf, h] at hc
  cases l
  · simp [ofSail] at hc
  · simp only [ofSail] at hc
    split at hc
    · simp only [Fn.TX.Candidate.accepted.injEq] at hc
      rw [← hc.2, Fn.TX.itemConsumed, Nat.mod_eq_of_lt (by omega)]
    · cases hc

theorem rel_al (xs : List Byte) (hd : Fn.TX.Domain xs) (hl : xs.length ≤ 2 ^ 30) :
    Relates (fun es c => Compliance.TX.counts es = c) [.al] Fn.DTF.accessList (fld sAl) xs := by
  have hf : Fn.TX.HeaderFits xs :=
    hd.1 (Fn.TX.outerCall, xs) (by simp only [Fn.TX.calls, Fn.TX.walk]; split <;> simp)
  have hrel := Compliance.TX.access_rel xs hd
  refine rel_one (fun h => ?_) ?_
  · refine ⟨?_, by simp [fld, h]⟩
    simp [Fn.DTF.accessList, Fn.TX.candidate, Fn.TX.walk, Compliance.TX.fits_eq xs hf, h, ofSail]
  intro l off len h
  rcases hrel with hc | ht
  · simp only [Fn.DTF.accessList, fld, h, sAl_eq h]
    revert hc
    cases hcand : Fn.TX.candidate xs with
    | accepted es n =>
      intro hc
      rw [cand_consumed hf hl h hcand]
      simp only [Compliance.TX.candCounts] at hc
      left
      exact ⟨es, _, rfl, by rw [← hc]; rfl, rfl⟩
    | rejected c =>
      intro hc
      simp only [Compliance.TX.candCounts] at hc
      right; left
      exact ⟨rfl, by rw [← hc]; rfl⟩
  · obtain ⟨bug, hb, hap⟩ := Compliance.TX.trig_bug xs ht
    right; right
    exact ⟨.tx bug, by simpa [fieldBug] using hap⟩

/-! ## Lists of hashes and authorizations -/

theorem fits_step {I : List Byte → Prop} {n : Nat} {xs : List Byte}
    (hfit : Fn.DTF.ItemsFit I (n + 1) xs) (hl : xs.length ≤ 2 ^ 30) {l : Bool} {off len : Nat}
    (h : sailItem xs = some (l, off, len)) :
    Fn.TX.HeaderFits xs ∧ (l = true → I ((xs.drop off).take len)) ∧
      Fn.DTF.ItemsFit I n (xs.drop (off + len)) := by
  have hw := sailItem_len_lt _ _ _ _ h
  obtain ⟨hf, hm⟩ := hfit
  rw [Compliance.TX.fits_eq xs hf, h] at hm
  simp only [ofSail, Fn.TX.itemPayload, Compliance.TX.itemRest_eq xs off len (by omega)] at hm
  exact ⟨hf, hm.1, hm.2⟩

theorem fits_head {I : List Byte → Prop} {n : Nat} {xs : List Byte}
    (hfit : Fn.DTF.ItemsFit I (n + 1) xs) : Fn.TX.HeaderFits xs := hfit.1

theorem items_cons {f : Nat} {xs : List Byte} (hne : xs ≠ []) {l : Bool} {off len : Nat}
    (h : sailItem xs = some (l, off, len)) :
    items (f + 1) xs = xs :: items f (xs.drop (off + len)) := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons b rest => simp [items, h]

theorem hash_eq (xs : List Byte) (hf : Fn.TX.HeaderFits xs) (hl : xs.length ≤ 2 ^ 30) :
    Fn.DTF.hash xs = match sailItem xs with
      | some (false, off, len) =>
        if len = 32 then some ((xs.drop off).take len, xs.drop (off + len)) else none
      | _ => none := by
  simp only [Fn.DTF.hash, bv_bind xs hf hl]
  rcases h : sailItem xs with _ | ⟨_ | _, off, len⟩
  · rfl
  · simp only [ite_app, take_len h]; split <;> rfl
  · rfl

theorem blobs_walk {I : List Byte → Prop} (limit : Nat) :
    ∀ f1 count f2 f3 (p : List Byte), p.length ≤ f1 → p.length < f2 → p.length ≤ f3 →
      p.length ≤ 2 ^ 30 → Fn.DTF.ItemsFit I f1 p →
      (Fn.DTF.walkList Fn.DTF.hash f1 p).map (fun hs => count + hs.length) =
          sailBlobs limit count f2 p ∨
        (items f3 p).any (fun h => hashItem h fun off b0 _ => off != 1 || b0 != 0xa0) = true ∨
        (items f3 p).any
          (fun h => hashItem h fun off b0 b1 => off == 1 && b0 == 0xa0 && b1 != 1) = true ∨
        limit < count + (items f3 p).length := by
  intro f1
  induction f1 with
  | zero =>
    intro count f2 f3 p h1 _ _ _ _
    have : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; left; cases f2 <;> simp [Fn.DTF.walkList, sailBlobs]
  | succ f ih =>
    intro count f2 f3 p h1 h2 h3 hl hfit
    cases p with
    | nil => left; cases f2 <;> simp [Fn.DTF.walkList, sailBlobs]
    | cons b rest =>
    obtain ⟨g2, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by simp at h2; omega⟩
    obtain ⟨g3, rfl⟩ : ∃ g, f3 = g + 1 := ⟨f3 - 1, by simp at h3; omega⟩
    have hf := fits_head hfit
    rcases hsi : sailItem (b :: rest) with _ | ⟨l, off, len⟩
    · left; simp [Fn.DTF.walkList, sailBlobs, hash_eq _ hf hl, hsi]
    have hw := sailItem_len_lt _ _ _ _ hsi
    obtain ⟨-, -, hfit'⟩ := fits_step hfit hl hsi
    have hit := items_cons (f := g3) (by simp) hsi
    rw [hit]
    cases l
    · by_cases h32 : len = 32
      · subst h32
        by_cases hh : off ≠ 1 ∨ (b :: rest)[0]?.getD 0 ≠ 0xa0
        · right; left
          simp only [List.any_cons, Bool.or_eq_true]
          left
          simp only [hashItem, strItem, hsi]
          simpa [-ne_eq, bne_iff_ne] using hh
        have h1' : off = 1 := by simp at hh; exact hh.1
        by_cases hv : (b :: rest)[1]?.getD 0 ≠ 0x01
        · right; right; left
          simp only [List.any_cons, Bool.or_eq_true]
          left
          simp only [hashItem, strItem, hsi]
          have hb0 : b = 0xa0 := by simp at hh; exact hh.2
          simpa [-ne_eq, bne_iff_ne, h1', hb0] using hv
        have hrest := ih (count + 1) g2 g3 ((b :: rest).drop (off + 32))
          (by rw [List.length_drop]; omega)
          (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
          (by rw [List.length_drop]; omega) hfit'
        have hsail : sailBlobs limit count (g2 + 1) (b :: rest) =
            if count < limit then sailBlobs limit (count + 1) g2 ((b :: rest).drop (off + 32))
            else none := by
          simp only [sailBlobs, hsi]
          rw [if_neg (by simp at hh ⊢; omega), if_neg hv]
        have hdtf : Fn.DTF.walkList Fn.DTF.hash (f + 1) (b :: rest) =
            (Fn.DTF.walkList Fn.DTF.hash f ((b :: rest).drop (off + 32))).map
              (((b :: rest).drop off).take 32 :: ·) := by
          simp only [Fn.DTF.walkList, hash_eq _ hf hl, hsi, if_true]
        rw [hsail, hdtf]
        by_cases hk : count < limit
        · rw [if_pos hk]
          rcases hrest with hr | hr | hr | hr
          · left; rw [← hr, Option.map_map]
            congr 1; funext hs; simp; omega
          · right; left; simp only [List.any_cons, hr, Bool.or_true]
          · right; right; left; simp only [List.any_cons, hr, Bool.or_true]
          · right; right; right; simp only [List.length_cons]; omega
        · rw [if_neg hk]
          right; right; right; simp only [List.length_cons]; omega
      · left
        simp [Fn.DTF.walkList, sailBlobs, hash_eq _ hf hl, hsi, h32]
    · left; simp [Fn.DTF.walkList, sailBlobs, hash_eq _ hf hl, hsi]

theorem listPayload_eq (xs : List Byte) (hf : Fn.TX.HeaderFits xs) (hl : xs.length ≤ 2 ^ 30) :
    Fn.DTF.listPayload xs = match sailItem xs with
      | some (true, off, len) => some ((xs.drop off).take len, xs.drop (off + len))
      | _ => none := by
  simp only [Fn.DTF.listPayload, bind_app, item_eq xs hf hl]
  rcases sailItem xs with _ | ⟨_ | _, off, len⟩ <;> rfl

/-- The inner fits `Fn.DTF.Fits` gives a top-level list item's payload. -/
abbrev InnerFits (p : List Byte) : Prop :=
  Fn.DTF.ItemsFit (fun q => Fn.DTF.ItemsFit (fun _ => True) q.length q) p.length p

theorem rel_blobs (limit : Nat) (xs : List Byte) (hf : Fn.TX.HeaderFits xs)
    (hl : xs.length ≤ 2 ^ 30)
    (hin : ∀ off len, sailItem xs = some (true, off, len) → InnerFits ((xs.drop off).take len)) :
    Relates (fun hs c => hs.length = c) [.blobs limit] Fn.DTF.hashList (fld (sBlobs limit)) xs := by
  refine rel_one (fun h => ⟨by simp [Fn.DTF.hashList, bind_app, listPayload_eq xs hf hl, h],
    by simp [fld, h]⟩) ?_
  intro l off len h
  have hw := sailItem_len_lt _ _ _ _ h
  have hb := take_len h
  simp only [Fn.DTF.hashList, bind_app, listPayload_eq xs hf hl, fld, h, sBlobs]
  cases l
  · right; left; simp
  · have hwalk := blobs_walk (I := fun q => Fn.DTF.ItemsFit (fun _ => True) q.length q) limit
      len 0 (len + 1) len ((xs.drop off).take len) (by omega) (by omega) (by omega) (by omega)
      (by have := hin off len h; simp only [InnerFits, hb] at this; exact this)
    dsimp only
    simp only [Option.bind, Bool.true_eq_false, if_false, hb]
    rcases hwalk with hw' | hw' | hw' | hw'
    · revert hw'
      cases Fn.DTF.walkList Fn.DTF.hash len ((xs.drop off).take len) with
      | none => intro hw'; right; left; simp [← hw']
      | some hs => intro hw'; left; exact ⟨hs, hs.length, by simp, by simp [← hw'], rfl⟩
    · right; right; exact ⟨.blobHashHeader, by simpa [fieldBug, inner, h] using hw'⟩
    · right; right; exact ⟨.blobHashVersion, by simpa [fieldBug, inner, h] using hw'⟩
    · right; right; exact ⟨.blobCountAboveLimit, by simp [fieldBug, inner, h]; omega⟩

theorem auth_eq_none {xs : List Byte} (hf : Fn.TX.HeaderFits xs) (hl : xs.length ≤ 2 ^ 30)
    (h : ∀ off len, sailItem xs ≠ some (true, off, len)) : Fn.DTF.auth xs = none := by
  simp only [Fn.DTF.auth, bind_app, listPayload_eq xs hf hl]
  rcases hs : sailItem xs with _ | ⟨_ | _, off, len⟩
  · rfl
  · rfl
  · exact absurd hs (h off len)

/-- The tuple parser inside `Fn.DTF.auth`. -/
def authInner : P Fn.DTF.Auth := do
  let c ← Fn.DTF.u256
  let a ← Fn.DTF.bytesView
  if a.length ≠ 20 then failure
  let n ← Fn.DTF.u64
  let v ← Fn.DTF.u64
  let rr ← Fn.DTF.u256
  let ss ← Fn.DTF.u256
  pure ⟨c, a, n, v, rr, ss⟩

theorem auth_unfold (xs : List Byte) :
    Fn.DTF.auth xs = (Fn.DTF.listPayload xs).bind fun p =>
      (authInner p.1).map fun q => (q.1, p.2) := by
  show (Fn.DTF.listPayload xs).bind _ = _
  cases Fn.DTF.listPayload xs with
  | none => rfl
  | some p =>
    rw [Option.bind_some]
    show (match authInner p.1 with
      | some (t, _) => (pure t : P Fn.DTF.Auth)
      | none => failure) p.2 = (authInner p.1).map fun q => (q.1, p.2)
    cases authInner p.1 <;> rfl

theorem auth_rest {xs : List Byte} (hf : Fn.TX.HeaderFits xs) (hl : xs.length ≤ 2 ^ 30)
    {off len : Nat} (h : sailItem xs = some (true, off, len)) {t : Fn.DTF.Auth}
    {r : List Byte} (ha : Fn.DTF.auth xs = some (t, r)) : r = xs.drop (off + len) := by
  rw [auth_unfold, listPayload_eq xs hf hl, h, Option.bind_some] at ha
  cases hq : authInner ((xs.drop off).take len) with
  | none => rw [hq] at ha; cases ha
  | some q =>
    rw [hq] at ha
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
    exact ha.2.symm

theorem auths_walk {I : List Byte → Prop} :
    ∀ f1 count f2 f3 (p : List Byte), p.length ≤ f1 → p.length < f2 → p.length ≤ f3 →
      count + p.length ≤ 2 ^ 30 → Fn.DTF.ItemsFit I f1 p →
      (Fn.DTF.walkList Fn.DTF.auth f1 p).map (fun ts => count + ts.length) =
          sailTuples count f2 p ∨
        (items f3 p).any (fun h => listItem h && (Fn.DTF.auth h).isNone) = true := by
  intro f1
  induction f1 with
  | zero =>
    intro count f2 f3 p h1 _ _ _ _
    have : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; left; cases f2 <;> simp [Fn.DTF.walkList, sailTuples]
  | succ f ih =>
    intro count f2 f3 p h1 h2 h3 hl hfit
    cases p with
    | nil => left; cases f2 <;> simp [Fn.DTF.walkList, sailTuples]
    | cons b rest =>
    obtain ⟨g2, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by simp at h2; omega⟩
    obtain ⟨g3, rfl⟩ : ∃ g, f3 = g + 1 := ⟨f3 - 1, by simp at h3; omega⟩
    have hf := fits_head hfit
    have hl' : (b :: rest).length ≤ 2 ^ 30 := by omega
    rcases hsi : sailItem (b :: rest) with _ | ⟨l, off, len⟩
    · left
      simp [Fn.DTF.walkList, sailTuples, hsi,
        auth_eq_none hf hl' (fun off len h => by rw [hsi] at h; cases h)]
    have hw := sailItem_len_lt _ _ _ _ hsi
    obtain ⟨-, -, hfit'⟩ := fits_step hfit hl' hsi
    cases l
    · left
      simp [Fn.DTF.walkList, sailTuples, hsi,
        auth_eq_none hf hl' (fun off len h => by rw [hsi] at h; cases h)]
    · rw [items_cons (by simp) hsi]
      rcases ha : Fn.DTF.auth (b :: rest) with _ | ⟨t, r⟩
      · right
        simp [listItem, hsi, ha]
      have hr := auth_rest hf hl' hsi ha
      subst hr
      have hrest := ih (count + 1) g2 g3 ((b :: rest).drop (off + len))
        (by rw [List.length_drop]; omega)
        (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
        (by rw [List.length_drop]; omega) hfit'
      have hsail : sailTuples count (g2 + 1) (b :: rest) =
          sailTuples (count + 1) g2 ((b :: rest).drop (off + len)) := by
        simp only [sailTuples, hsi, Bool.true_eq_false, if_false]
        rw [if_pos (by simp at hl; omega)]
      have hdtf : Fn.DTF.walkList Fn.DTF.auth (f + 1) (b :: rest) =
          (Fn.DTF.walkList Fn.DTF.auth f ((b :: rest).drop (off + len))).map (t :: ·) := by
        simp only [Fn.DTF.walkList, ha]
      rw [hsail, hdtf]
      rcases hrest with hr | hr
      · left; rw [← hr, Option.map_map]
        congr 1; funext ts; simp; omega
      · right; simp only [List.any_cons, hr, Bool.or_true]

theorem rel_auths (xs : List Byte) (hf : Fn.TX.HeaderFits xs) (hl : xs.length ≤ 2 ^ 30)
    (hin : ∀ off len, sailItem xs = some (true, off, len) → InnerFits ((xs.drop off).take len)) :
    Relates (fun ts c => ts.length = c) [.auths] Fn.DTF.authList (fld sAuths) xs := by
  refine rel_one (fun h => ⟨by simp [Fn.DTF.authList, bind_app, listPayload_eq xs hf hl, h],
    by simp [fld, h]⟩) ?_
  intro l off len h
  have hw := sailItem_len_lt _ _ _ _ h
  have hb := take_len h
  simp only [Fn.DTF.authList, bind_app, listPayload_eq xs hf hl, fld, h, sAuths]
  cases l
  · right; left; simp
  · have hwalk := auths_walk (I := fun q => Fn.DTF.ItemsFit (fun _ => True) q.length q)
      len 0 (len + 1) len ((xs.drop off).take len) (by omega) (by omega) (by omega) (by omega)
      (by have := hin off len h; simp only [InnerFits, hb] at this; exact this)
    dsimp only
    simp only [Option.bind, Bool.true_eq_false, hb]
    rw [if_neg (by simp only [or_false, Nat.not_lt]; omega)]
    rcases hwalk with hw' | hw'
    · revert hw'
      cases Fn.DTF.walkList Fn.DTF.auth len ((xs.drop off).take len) with
      | none => intro hw'; right; left; simp [← hw']
      | some ts => intro hw'; left; exact ⟨ts, ts.length, by simp, by simp [← hw'], rfl⟩
    · right; right; exact ⟨.authTupleFields, by simpa [fieldBug, inner, h] using hw'⟩

/-! ## Fits along the walk -/

/-- The inner fit `Fn.DTF.Fits` asks of every top-level list item's payload. -/
abbrev IF : List Byte → Prop := fun p => InnerFits p

theorem fits_skip {I : List Byte → Prop} : ∀ (n m : Nat) (xs r : List Byte),
    Fn.DTF.ItemsFit I (m + n) xs → xs.length ≤ 2 ^ 30 → skip n xs = some r →
    Fn.DTF.ItemsFit I m r ∧ r.length ≤ xs.length := by
  intro n
  induction n with
  | zero =>
    intro m xs r hf _ hs
    simp only [skip, Option.some.injEq] at hs
    subst hs
    exact ⟨hf, Nat.le_refl _⟩
  | succ n ih =>
    intro m xs r hf hl hs
    rcases h : sailItem xs with _ | ⟨l, off, len⟩
    · simp [skip, h] at hs
    · have hw := sailItem_len_lt _ _ _ _ h
      have hs' : skip n (xs.drop (off + len)) = some r := by simpa [skip, h] using hs
      obtain ⟨-, -, hf'⟩ := fits_step hf hl h
      have hl' : (xs.drop (off + len)).length ≤ xs.length := by rw [List.length_drop]; omega
      obtain ⟨h1, h2⟩ := ih m _ r hf' (by omega) hs'
      exact ⟨h1, by omega⟩

/-- `Relates.bind` carrying the fits and the length bound to the rest. -/
theorem Relates.app {I : List Byte → Prop} {α β γ δ : Type} {R1 : α → β → Prop}
    {R2 : γ → δ → Prop} {ks1 ks2 : List FK} {m : Nat} {p : P α} {q : P β} {f : α → P γ}
    {g : β → P δ} {xs : List Byte} (hfit : Fn.DTF.ItemsFit I (m + ks2.length + ks1.length) xs)
    (hl : xs.length ≤ 2 ^ 30) (h1 : Relates R1 ks1 p q xs)
    (h2 : ∀ a b r, R1 a b → p xs = some (a, r) → Fn.DTF.ItemsFit I (m + ks2.length) r →
      r.length ≤ 2 ^ 30 → Relates R2 ks2 (f a) (g b) r) :
    Relates R2 (ks1 ++ ks2) (p >>= f) (q >>= g) xs :=
  Relates.bind h1 fun a b r hR hp _ hs =>
    have h := fits_skip ks1.length (m + ks2.length) xs r hfit hl hs
    h2 a b r hR hp h.1 (Nat.le_trans h.2 hl)

/-- One field, then the rest. -/
theorem Relates.cons {I : List Byte → Prop} {α β γ δ : Type} {R1 : α → β → Prop}
    {R2 : γ → δ → Prop} {k : FK} {ks : List FK} {m : Nat} {p : P α} {q : P β} {f : α → P γ}
    {g : β → P δ} {xs : List Byte} (hfit : Fn.DTF.ItemsFit I (m + (k :: ks).length) xs)
    (hl : xs.length ≤ 2 ^ 30)
    (h1 : Fn.TX.HeaderFits xs →
      (∀ off len, sailItem xs = some (true, off, len) → I ((xs.drop off).take len)) →
      Relates R1 [k] p q xs)
    (h2 : ∀ a b r, R1 a b → p xs = some (a, r) → Fn.DTF.ItemsFit I (m + ks.length) r →
      r.length ≤ 2 ^ 30 → Relates R2 ks (f a) (g b) r) :
    Relates R2 (k :: ks) (p >>= f) (q >>= g) xs :=
  Relates.app (ks1 := [k]) hfit hl
    (h1 hfit.1 fun _ _ h => (fits_step hfit hl h).2.1 rfl) h2

theorem Relates.pureBind {α β γ δ : Type} {R : γ → δ → Prop} {ks : List FK} {a : α} {b : β}
    {f : α → P γ} {g : β → P δ} {xs : List Byte} (h : Relates R ks (f a) (g b) xs) :
    Relates R ks (Pure.pure a >>= f) (Pure.pure b >>= g) xs := by
  simpa only [pure_bind] using h

theorem Relates.done {α β : Type} {R : α → β → Prop} {p : P α} {q : P β} {xs : List Byte}
    {a : α} {b : β} (hp : p xs = some (a, xs)) (hq : q xs = some (b, xs)) (h : R a b) :
    Relates R [] p q xs :=
  .inl ⟨a, b, xs, hp, hq, h, rfl⟩

/-! ## The typed head -/

/-- The fields of `typedHead prio` (`sailHead prio n64`). -/
def headSched : Bool → Bool → List FK
  | false, n64 => [.u64, if n64 then .nonce64 else .nonce, .fee, .u64, .to, .u256, .data]
  | true, n64 => [.u64, if n64 then .nonce64 else .nonce, .fee, .fee, .u64, .to, .u256, .data]

/-- The typed heads agree field by field. -/
def RHead : Nat × Nat × Option Nat × Nat × Nat × Option (List Byte) × Nat × List Byte →
    Nat × Nat × Option Nat × Nat × Nat × (Bool × Nat) × Nat × List Byte → Prop
  | (c, n, pf, gp, gl, to, val, d), (c', n', mp, gp', gl', to', val', d') =>
    c = c' ∧ n = n' ∧ pf = mp ∧ gp = gp' ∧ gl = gl' ∧ RTo to to' ∧ val = val' ∧ d = d'

theorem rel_head (prio n64 : Bool) (m : Nat) (xs : List Byte)
    (hfit : Fn.DTF.ItemsFit IF (m + (headSched prio n64).length) xs) (hl : xs.length ≤ 2 ^ 30) :
    Relates RHead (headSched prio n64) (Fn.DTF.typedHead prio) (sailHead prio n64) xs := by
  cases prio <;> cases n64 <;>
    simp only [Fn.DTF.typedHead, sailHead, Bool.false_eq_true, ↓reduceIte] at hfit ⊢
  all_goals refine Relates.cons hfit hl (fun hf _ => rel_u64 xs hf hl) fun c _ x1 h _ f1 l1 => ?_
  all_goals subst h
  all_goals
    refine Relates.cons f1 l1
      (fun hf _ => by first | exact rel_nonce x1 hf l1 | exact rel_nonce64 x1 hf l1)
      fun n _ x2 h _ f2 l2 => ?_
  all_goals subst h
  · refine Relates.pureBind ?_
    refine Relates.cons f2 l2 (fun hf _ => rel_fee x2 hf l2) fun gp _ x3 h _ f3 l3 => ?_
    subst h
    refine Relates.cons f3 l3 (fun hf _ => rel_u64 x3 hf l3) fun gl _ x4 h _ f4 l4 => ?_
    subst h
    refine Relates.cons f4 l4 (fun hf _ => rel_to x4 hf l4) fun to to' x5 hto _ f5 l5 => ?_
    refine Relates.cons f5 l5 (fun hf _ => rel_u256 x5 hf l5) fun val _ x6 h _ f6 l6 => ?_
    subst h
    refine Relates.cons f6 l6 (fun hf _ => rel_data x6 hf l6) fun d _ x7 h _ _ _ => ?_
    subst h
    exact Relates.done rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, hto, rfl, rfl⟩
  · refine Relates.pureBind ?_
    refine Relates.cons f2 l2 (fun hf _ => rel_fee x2 hf l2) fun gp _ x3 h _ f3 l3 => ?_
    subst h
    refine Relates.cons f3 l3 (fun hf _ => rel_u64 x3 hf l3) fun gl _ x4 h _ f4 l4 => ?_
    subst h
    refine Relates.cons f4 l4 (fun hf _ => rel_to x4 hf l4) fun to to' x5 hto _ f5 l5 => ?_
    refine Relates.cons f5 l5 (fun hf _ => rel_u256 x5 hf l5) fun val _ x6 h _ f6 l6 => ?_
    subst h
    refine Relates.cons f6 l6 (fun hf _ => rel_data x6 hf l6) fun d _ x7 h _ _ _ => ?_
    subst h
    exact Relates.done rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, hto, rfl, rfl⟩
  all_goals
    refine Relates.cons f2 l2 (fun hf _ => Relates.map (R2 := Eq) (rel_fee x2 hf l2)
      fun _ _ h => congrArg some h) fun pf _ x3 h _ f3 l3 => ?_
    subst h
    refine Relates.cons f3 l3 (fun hf _ => rel_fee x3 hf l3) fun gp _ x4 h _ f4 l4 => ?_
    subst h
    refine Relates.cons f4 l4 (fun hf _ => rel_u64 x4 hf l4) fun gl _ x5 h _ f5 l5 => ?_
    subst h
    refine Relates.cons f5 l5 (fun hf _ => rel_to x5 hf l5) fun to to' x6 hto _ f6 l6 => ?_
    refine Relates.cons f6 l6 (fun hf _ => rel_u256 x6 hf l6) fun val _ x7 h _ f7 l7 => ?_
    subst h
    refine Relates.cons f7 l7 (fun hf _ => rel_data x7 hf l7) fun d _ x8 h _ _ _ => ?_
    subst h
    exact Relates.done rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, hto, rfl, rfl⟩

/-- The access list's input once the typed head decodes. -/
theorem al_input {t : Nat} (ht : t ≠ 0) {xs r : List Byte}
    {a : Nat × Nat × Option Nat × Nat × Nat × Option (List Byte) × Nat × List Byte}
    (h : Fn.DTF.typedHead (t == 2 || 3 ≤ t) xs = some (a, r)) :
    Fn.DTF.accessListInput t xs = some r := by
  unfold Fn.DTF.accessListInput
  rw [if_neg ht]
  show Prod.fst <$> ((Fn.DTF.typedHead (t == 2 || 3 ≤ t) >>= fun _ => get) xs) = some r
  rw [bind_app, h]
  rfl

/-! ## The five bodies -/

/-- The compared fields: Sail's view of the record against `decodeTxFields`' transaction. A legacy
`v` is compared through `legacyV` (chain id and parity); a missing priority fee is the gas price,
as Sail stores it. -/
def Agree (tx : Fn.DTF.Tx) (v : SView) : Prop :=
  tx.txType = v.txType ∧ tx.nonce = v.nonce ∧
  (if tx.txType = 0 then Fn.DTF.legacyV v.v = (tx.chainId, tx.v)
   else tx.chainId = some v.chainId ∧ tx.v = v.v) ∧
  tx.gasLimit = v.gasLimit ∧ RTo tx.to (v.isCreate, v.recipient) ∧ tx.value = v.value ∧
  tx.data = v.data ∧ Compliance.TX.counts tx.accessList = v.access ∧ tx.gasPrice = v.maxFee ∧
  tx.gasPriorityFee.getD tx.gasPrice = v.maxPriorityFee ∧ tx.maxFeePerBlobGas = v.maxBlobFee ∧
  tx.blobHashes.length = v.blobCount ∧ tx.authorizationList.length = v.authCount ∧
  tx.r = v.r ∧ tx.s = v.s

theorem rel_body0 (limit m : Nat) (xs : List Byte)
    (hfit : Fn.DTF.ItemsFit IF (m + (sched 0 limit).length) xs) (hl : xs.length ≤ 2 ^ 30) :
    Relates Agree (sched 0 limit) (Fn.DTF.body 0) (sailBody 0 limit) xs := by
  refine Relates.cons hfit hl (fun hf _ => rel_nonce xs hf hl) fun n _ x1 h _ f1 l1 => ?_
  subst h
  refine Relates.cons f1 l1 (fun hf _ => rel_fee x1 hf l1) fun gp _ x2 h _ f2 l2 => ?_
  subst h
  refine Relates.cons f2 l2 (fun hf _ => rel_u64 x2 hf l2) fun gl _ x3 h _ f3 l3 => ?_
  subst h
  refine Relates.cons f3 l3 (fun hf _ => rel_to x3 hf l3) fun to to' x4 hto _ f4 l4 => ?_
  refine Relates.cons f4 l4 (fun hf _ => rel_u256 x4 hf l4) fun val _ x5 h _ f5 l5 => ?_
  subst h
  refine Relates.cons f5 l5 (fun hf _ => rel_data x5 hf l5) fun d _ x6 h _ f6 l6 => ?_
  subst h
  refine Relates.cons f6 l6 (fun hf _ => rel_vLegacy x6 hf l6) fun v _ x7 h _ f7 l7 => ?_
  subst h
  refine Relates.cons f7 l7 (fun hf _ => rel_u256 x7 hf l7) fun r _ x8 h _ f8 l8 => ?_
  subst h
  refine Relates.cons f8 l8 (fun hf _ => rel_u256 x8 hf l8) fun s _ x9 h _ _ _ => ?_
  subst h
  exact Relates.done rfl rfl
    ⟨rfl, rfl, rfl, rfl, hto, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rel_body12 (t limit m : Nat) (ht : t = 1 ∨ t = 2) (xs : List Byte)
    (hd : ∀ r, Fn.DTF.accessListInput t xs = some r → Fn.TX.Domain r)
    (hfit : Fn.DTF.ItemsFit IF (m + (sched t limit).length) xs) (hl : xs.length ≤ 2 ^ 30) :
    Relates Agree (sched t limit) (Fn.DTF.body t) (sailBody t limit) xs := by
  rcases ht with rfl | rfl <;>
  · refine Relates.app (ks1 := headSched _ false) (ks2 := [.al, .vTyped, .u256, .u256]) (m := m)
      (by exact hfit) hl (rel_head _ false (m + 4) xs (by exact hfit) hl)
      fun a b x1 hR hp f1 l1 => ?_
    obtain ⟨c, n, pf, gp, gl, to, val, d⟩ := a
    obtain ⟨c', n', mp, gp', gl', to', val', d'⟩ := b
    obtain ⟨rfl, rfl, rfl, rfl, rfl, hto, rfl, rfl⟩ := hR
    have hdom := hd x1 (al_input (by decide) hp)
    refine Relates.cons f1 l1 (fun _ _ => rel_al x1 hdom l1) fun al al' x2 hal _ f2 l2 => ?_
    refine Relates.cons f2 l2 (fun hf _ => rel_vTyped x2 hf l2) fun v _ x3 h _ f3 l3 => ?_
    subst h
    refine Relates.cons f3 l3 (fun hf _ => rel_u256 x3 hf l3) fun r _ x4 h _ f4 l4 => ?_
    subst h
    refine Relates.cons f4 l4 (fun hf _ => rel_u256 x4 hf l4) fun s _ x5 h _ _ _ => ?_
    subst h
    exact Relates.done rfl rfl
      ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, hto, rfl, rfl, hal, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rel_body3 (limit m : Nat) (xs : List Byte)
    (hd : ∀ r, Fn.DTF.accessListInput 3 xs = some r → Fn.TX.Domain r)
    (hfit : Fn.DTF.ItemsFit IF (m + (sched 3 limit).length) xs) (hl : xs.length ≤ 2 ^ 30) :
    Relates Agree (sched 3 limit) (Fn.DTF.body 3) (sailBody 3 limit) xs := by
  refine Relates.app (ks1 := headSched true false)
    (ks2 := [.al, .fee, .blobs limit, .vTyped, .u256, .u256]) (m := m)
    hfit hl (rel_head true false (m + 6) xs hfit hl) fun a b x1 hR hp f1 l1 => ?_
  obtain ⟨c, n, pf, gp, gl, to, val, d⟩ := a
  obtain ⟨c', n', mp, gp', gl', to', val', d'⟩ := b
  obtain ⟨rfl, rfl, rfl, rfl, rfl, hto, rfl, rfl⟩ := hR
  have hdom := hd x1 (al_input (by decide) hp)
  refine Relates.cons f1 l1 (fun _ _ => rel_al x1 hdom l1) fun al al' x2 hal _ f2 l2 => ?_
  refine Relates.cons f2 l2 (fun hf _ => rel_fee x2 hf l2) fun bf _ x3 h _ f3 l3 => ?_
  subst h
  refine Relates.cons f3 l3 (fun hf hin => rel_blobs limit x3 hf l3 hin)
    fun bh bc x4 hbc _ f4 l4 => ?_
  refine Relates.cons f4 l4 (fun hf _ => rel_vTyped x4 hf l4) fun v _ x5 h _ f5 l5 => ?_
  subst h
  refine Relates.cons f5 l5 (fun hf _ => rel_u256 x5 hf l5) fun r _ x6 h _ f6 l6 => ?_
  subst h
  refine Relates.cons f6 l6 (fun hf _ => rel_u256 x6 hf l6) fun s _ x7 h _ _ _ => ?_
  subst h
  exact Relates.done rfl rfl
    ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, hto, rfl, rfl, hal, rfl, rfl, rfl, hbc, rfl, rfl, rfl⟩

theorem rel_body4 (limit m : Nat) (xs : List Byte)
    (hd : ∀ r, Fn.DTF.accessListInput 4 xs = some r → Fn.TX.Domain r)
    (hfit : Fn.DTF.ItemsFit IF (m + (sched 4 limit).length) xs) (hl : xs.length ≤ 2 ^ 30) :
    Relates Agree (sched 4 limit) (Fn.DTF.body 4) (sailBody 4 limit) xs := by
  refine Relates.app (ks1 := headSched true true)
    (ks2 := [.al, .auths, .vTyped, .u256, .u256]) (m := m)
    hfit hl (rel_head true true (m + 5) xs hfit hl) fun a b x1 hR hp f1 l1 => ?_
  obtain ⟨c, n, pf, gp, gl, to, val, d⟩ := a
  obtain ⟨c', n', mp, gp', gl', to', val', d'⟩ := b
  obtain ⟨rfl, rfl, rfl, rfl, rfl, hto, rfl, rfl⟩ := hR
  have hdom := hd x1 (al_input (by decide) hp)
  refine Relates.cons f1 l1 (fun _ _ => rel_al x1 hdom l1) fun al al' x2 hal _ f2 l2 => ?_
  refine Relates.cons f2 l2 (fun hf hin => rel_auths x2 hf l2 hin)
    fun au ac x3 hac _ f3 l3 => ?_
  refine Relates.cons f3 l3 (fun hf _ => rel_vTyped x3 hf l3) fun v _ x4 h _ f4 l4 => ?_
  subst h
  refine Relates.cons f4 l4 (fun hf _ => rel_u256 x4 hf l4) fun r _ x5 h _ f5 l5 => ?_
  subst h
  refine Relates.cons f5 l5 (fun hf _ => rel_u256 x5 hf l5) fun s _ x6 h _ _ _ => ?_
  subst h
  exact Relates.done rfl rfl
    ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, hto, rfl, rfl, hal, rfl, rfl, rfl, rfl, hac, rfl, rfl⟩

theorem sched_len (t limit : Nat) : (sched t limit).length = Fn.DTF.fieldCount t := by
  rcases t with _ | _ | _ | _ | t <;> rfl

theorem body_rel (t limit : Nat) (ht : t ≤ 4) (payload : List Byte)
    (hd : Fn.DTF.Domain t payload) (hl : payload.length ≤ 2 ^ 30) :
    Relates Agree (sched t limit) (Fn.DTF.body t) (sailBody t limit) payload := by
  have hfit : Fn.DTF.ItemsFit IF (0 + (sched t limit).length) payload := by
    rw [Nat.zero_add, sched_len]; exact hd.2
  obtain rfl | rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  · exact rel_body0 limit 0 payload hfit hl
  · exact rel_body12 1 limit 0 (.inl rfl) payload hd.1 hfit hl
  · exact rel_body12 2 limit 0 (.inr rfl) payload hd.1 hfit hl
  · exact rel_body3 limit 0 payload hd.1 hfit hl
  · exact rel_body4 limit 0 payload hd.1 hfit hl

/-! ## The agreement -/

/-- Both reject, or both accept and the compared fields agree. -/
def CandRel (o : Option Fn.DTF.Tx) (s : Option SView) : Prop :=
  (o = none ∧ s = none) ∨ ∃ tx v, o = some tx ∧ s = some v ∧ Agree tx v

theorem fieldBug_mem (k : FK) (bug : DtfBug) (xs : List Byte) (h : fieldBug k bug xs = true) :
    bug ∈ dtfBugs ∧ bug ≠ .trailingBytes := by
  cases bug with
  | tx b =>
    refine ⟨?_, nofun⟩
    cases k <;> try cases h
    cases b <;> first | (simp [dtfBugs]; done) | cases h
  | trailingBytes => cases k <;> cases h
  | _ => exact ⟨by simp [dtfBugs], nofun⟩

theorem atField_mem : ∀ (ks : List FK) (bug : DtfBug) (xs : List Byte),
    atField ks bug xs = true → bug ∈ dtfBugs ∧ bug ≠ .trailingBytes
  | [], _, _, h => by cases h
  | k :: ks, bug, xs, h => by
    simp only [atField, Bool.or_eq_true] at h
    rcases h with h | h
    · exact fieldBug_mem k bug xs h
    · revert h
      rcases sailItem xs with _ | ⟨l, off, len⟩
      · intro h; cases h
      · exact atField_mem ks bug _

theorem decode_eq (t : Nat) (xs : List Byte) :
    Fn.DTF.decode t xs = (Fn.DTF.body t xs).map Prod.fst := by
  show Prod.fst <$> Fn.DTF.body t xs = _
  cases Fn.DTF.body t xs <;> rfl

/-- `decodeTxFields` against Sail's closed form: on the domain, the candidate and Sail both reject
or agree on the compared fields, or a listed divergence class applies. -/
theorem decode_rel (t limit : Nat) (ht : t ≤ 4) (payload : List Byte)
    (hd : Fn.DTF.Domain t payload) (hl : payload.length ≤ 2 ^ 30) :
    CandRel (Fn.DTF.decode t payload) (sailDecode t limit payload) ∨
      ∃ bug ∈ dtfBugs, bugTrigger t limit payload bug = true := by
  rw [decode_eq]
  unfold sailDecode
  rw [← sched_len t limit]
  rcases body_rel t limit ht payload hd hl with ⟨a, b, r, hp, hq, hR, hs⟩ | ⟨hp, hq⟩ | ⟨bug, hb⟩
  · rw [hp, hs]
    cases r with
    | nil => exact .inl (.inr ⟨a, b, rfl, by rw [hq]; rfl, hR⟩)
    | cons x r =>
      exact .inr ⟨.trailingBytes, by simp [dtfBugs], by simp [bugTrigger, hs]⟩
  · rw [hp]
    left; left
    refine ⟨rfl, ?_⟩
    split
    · rw [hq]; rfl
    · rfl
  · obtain ⟨hm, hn⟩ := atField_mem _ bug payload hb
    refine .inr ⟨bug, hm, ?_⟩
    cases bug <;> first | exact hb | exact absurd rfl hn

end ZesuExec.Compliance.DTF
