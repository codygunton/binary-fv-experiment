import ZesuExec.Compliance.TXSail
import ZesuExec.Fn.DTF.Spec

/-!
# EVM-Sail transaction-field decoding in closed form

EVM-Sail decodes the fields of a transaction envelope (`decode_legacy_tx`, `decode_access_list_tx`,
`decode_fee_market_tx`, `decode_blob_tx`, `decode_set_code_tx`,
`Evm/Lib/Rlp/Codecs/Transactions.lean`) from a cursor over the envelope's list payload: it decodes
every field item (`rlp_decode_item`), checks that nothing follows the last one
(`rlp_cursor_expect_end`), decodes some fields, computes the signing hash (`tx_signing_hash`), then
decodes the rest while it builds the record.

This file states the decoding as pure functions of the payload bytes: `fld g` decodes one item and
applies `g` (`sWord`, `sU256`, `sU64`, `sTo`, `sData`, `sAl`, `sBlobs`, `sAuths`) to it, `sailBody`
sequences the fields of each type in item order, `sailDecode` adds the end check. `DTFEval`
(`legacy_eval` … `set_code_eval`, gathered as `DTF.sail_eval` in `DTF.lean`) relates the five Sail
runs to `sailDecode` (`SailRelates`): a returned record shows the closed form's view
(`SailShows`), the `fatal_error` exit is `none`. The signing hash is not evaluated: it keeps the
stateless input and never fails with `Exit` (`tame_signing`); its other failures (an unset scratch
register, a failed encoder assertion) are Sail's own and relate to anything.
-/

namespace ZesuExec.Compliance
open ZesuExec ZesuExec.Fn.F2 Sail

/-! ## Running binds -/

theorem run_bind_eq {α β : Type} (x : Evm.SailM α) (f : α → Evm.SailM β) (hs : Evm.HostState)
    (σ : SailRegs) :
    ((x >>= f).run hs).run σ = match (x.run hs).run σ with
      | .ok (a, hs') σ' => ((f a).run hs').run σ'
      | .error e σ' => .error e σ' := by
  rw [StateT.run_bind]
  simp only [EStateM.run, bind, EStateM.bind]
  rcases StateT.run x hs σ with ⟨⟨a, hs'⟩, σ'⟩ | ⟨e, σ'⟩ <;> rfl

theorem SliceAt.of_input {hs hs' : Evm.HostState} {o : Nat} {xs : List Byte}
    (h : hs'.inputBytes = hs.inputBytes) (hx : SliceAt hs o xs) : SliceAt hs' o xs := by
  intro i hi; rw [h]; exact hx i hi

/-! ## Actions that keep the input and never exit -/

/-- A Sail action that keeps the stateless input when it returns and never fails with `Exit`. -/
def Tame {α : Type} (x : Evm.SailM α) : Prop :=
  ∀ hs σ, match (x.run hs).run σ with
    | .ok (_, hs') _ => hs'.inputBytes = hs.inputBytes
    | .error e _ => e ≠ .Exit

theorem tame_pure {α : Type} (a : α) : Tame (pure a : Evm.SailM α) := fun _ _ => rfl

theorem tame_bind {α β : Type} {x : Evm.SailM α} {f : α → Evm.SailM β} (hx : Tame x)
    (hf : ∀ a, Tame (f a)) : Tame (x >>= f) := by
  intro hs σ
  have h := hx hs σ
  rw [run_bind_eq]
  revert h
  rcases (x.run hs).run σ with ⟨⟨a, hs'⟩, σ'⟩ | ⟨e, σ'⟩
  · dsimp only
    intro h
    have h2 := hf a hs' σ'
    revert h2
    rcases ((f a).run hs').run σ' with ⟨⟨b, hs''⟩, σ''⟩ | ⟨e2, σ''⟩
    · dsimp only; intro h2; exact h2.trans h
    · exact id
  · exact id

theorem tame_lift {α : Type} (x : PreSail.PreSailM Evm.Defs.RegisterType trivialChoiceSource
      Evm.Defs.exception α)
    (hx : ∀ σ, match x.run σ with | .ok _ _ => True | .error e _ => e ≠ .Exit) :
    Tame (StateT.lift x : Evm.SailM α) := by
  intro hs σ
  have h := hx σ
  simp only [EStateM.run] at h
  simp only [StateT.lift, StateT.run, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  revert h
  rcases x σ with ⟨a, σ'⟩ | ⟨e, σ'⟩
  · intro _; rfl
  · exact id

theorem tame_readReg (r : Evm.Defs.Register) : Tame (Evm.readReg r) := by
  rw [show Evm.readReg r = StateT.lift (PreSail.readReg r) from rfl]
  apply tame_lift
  intro σ
  simp only [PreSail.readReg, EStateM.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.get]
  rcases σ.regs.get? r with _ | v <;>
    simp [pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw]

theorem tame_writeReg (r : Evm.Defs.Register) (v : Evm.Defs.RegisterType r) :
    Tame (Evm.writeReg r v) := by
  rw [show Evm.writeReg r v = StateT.lift (PreSail.writeReg r v) from rfl]
  apply tame_lift
  intro σ
  trivial

theorem tame_assert (b : Bool) (s : String) : Tame (Evm.assert b s) := by
  rw [show Evm.assert b s = StateT.lift (PreSail.assert b s) from rfl]
  apply tame_lift
  intro σ
  cases b <;> simp [PreSail.assert, EStateM.run, pure, EStateM.pure, throw, throwThe,
    MonadExceptOf.throw, EStateM.throw]

theorem tame_assert_false {α : Type} (s : String) (f : Unit → Evm.SailM α) :
    Tame (Evm.assert false s >>= f) := by
  intro hs σ
  rw [run_bind_eq]
  have := tame_assert false s hs σ
  revert this
  rw [show Evm.assert false s = StateT.lift (PreSail.assert false s) from rfl]
  simp [PreSail.assert, StateT.lift, StateT.run, EStateM.run, bind, EStateM.bind, throw, throwThe,
    MonadExceptOf.throw, EStateM.throw]

theorem tame_ite {α : Type} {c : Prop} [Decidable c] {x y : Evm.SailM α} (hx : Tame x)
    (hy : Tame y) : Tame (if c then x else y) := by
  split <;> assumption

theorem tame_dite {α : Type} {c : Prop} [Decidable c] {x : c → Evm.SailM α}
    {y : ¬ c → Evm.SailM α} (hx : ∀ h, Tame (x h)) (hy : ∀ h, Tame (y h)) :
    Tame (if h : c then x h else y h) := by
  split <;> simp_all

theorem tame_reserve (o n : Nat) : Tame (Evm.Functions.host_scratch_reserve o n) := fun _ _ => rfl
theorem tame_store_byte (o : Nat) (b : BitVec 8) :
    Tame (Evm.Functions.host_scratch_store_byte o b) := fun _ _ => rfl
theorem tame_store_input {o n : Nat} (d : Nat) (s : Evm.Defs.StatelessInputSliceFields o n) :
    Tame (Evm.Functions.host_scratch_store_stateless_input d s) := fun _ _ => rfl
theorem tame_store_word (o w n : Nat) : Tame (Evm.Functions.host_scratch_store_word o w n) :=
  fun _ _ => rfl
theorem tame_truncate (n : Nat) : Tame (Evm.Functions.host_scratch_truncate n) := fun _ _ => rfl
theorem tame_keccak (s : Evm.Defs.ScratchSlice) : Tame (Evm.Functions.scratch_keccak256 s) :=
  fun _ _ => rfl

/-- One step of `tame_signing`, matching the head symbol only (reducible unification). -/
macro "tame_step" : tactic => `(tactic| with_reducible first
  | apply tame_assert_false
  | refine tame_ite ?_ ?_
  | refine tame_dite (fun _ => ?_) (fun _ => ?_)
  | refine tame_bind ?_ (fun _ => ?_)
  | exact tame_readReg _
  | exact tame_writeReg _ _
  | exact tame_assert _ _
  | exact tame_reserve _ _
  | exact tame_store_byte _ _
  | exact tame_store_input _ _
  | exact tame_store_word _ _ _
  | exact tame_truncate _
  | exact tame_keccak _
  | exact tame_pure _)

/-- `tx_signing_hash` on a span of at most `2^30` bytes: the encoder writes only the scratch
arena, and every failure is a failed assertion or an unset register. -/
theorem tame_signing (t : Evm.Defs.TxType) (span : Evm.Defs.StatelessInputSlice) (v : Nat)
    (h : span.2.1 ≤ 2 ^ 30) : Tame (Evm.Functions.tx_signing_hash t span v) := by
  simp only [Evm.Functions.tx_signing_hash]
  rw [if_pos (by simpa using h)]
  apply tame_bind (tame_pure _); intro
  simp only [Evm.Functions.rlp_length_prefix_len, Evm.Functions.rlp_length_word,
    Evm.Functions.word_of_nat_byte_count, Evm.Functions.rlp_encoder_begin,
    Evm.Functions.scratch_reserve, Evm.Functions.scratch_push_byte,
    Evm.Functions.rlp_write_list_prefix, Evm.Functions.scratch_push_word_be,
    Evm.Functions.stateless_input_scratch_push_slice, Evm.Functions.rlp_write_uint_word,
    Evm.Functions.rlp_write_string_prefix, Evm.Functions.rlp_encoder_finish,
    Evm.Functions.scratch_finish, Evm.Functions.rlp_encoder_rewind, Evm.Functions.scratch_rewind]
  repeat' tame_step

/-! ## The field decoders -/

/-- `rlp_decode_word`: a string of at most 32 bytes, its big-endian value. -/
def sWord (xs : List Byte) (l : Bool) (off len : Nat) : Option Nat :=
  if l = true ∨ 32 < len then none else some (bigEndian ((xs.drop off).take len))

/-- `rlp_decode_u256`: `sWord` of a canonical integer. -/
def sU256 (xs : List Byte) (l : Bool) (off len : Nat) : Option Nat :=
  if l = true ∨ 32 < len ∨ uintCanon xs off len = false then none
  else some (bigEndian ((xs.drop off).take len))

/-- `rlp_decode_uint64`: a canonical integer of at most 8 bytes. -/
def sU64 (xs : List Byte) (l : Bool) (off len : Nat) : Option Nat :=
  if l = false ∧ len ≤ 8 ∧ uintCanon xs off len = true then
    some (bigEndian ((xs.drop off).take len)) else none

/-- The recipient field: `is_create` (empty content) and the word. -/
def sTo (xs : List Byte) (l : Bool) (off len : Nat) : Option (Bool × Nat) :=
  (sWord xs l off len).map fun w => (len == 0, w)

/-- `tx_input_span`: the content bytes, of any shape, at most `2^30` of them. -/
def sData (xs : List Byte) (_ : Bool) (off len : Nat) : Option (List Byte) :=
  if len ≤ 2 ^ 30 then some ((xs.drop off).take len) else none

/-- `decode_access_list`: the address and slot counts (`sailAccess` on the field's item). -/
def sAl (xs : List Byte) (l : Bool) (off len : Nat) : Option (Nat × Nat) :=
  if l = false ∨ 2 ^ 30 < off + len then none
  else sailEntries (len + 1) ((xs.drop off).take len)

/-- `_rec_decode_blob_hash_items` with `count` hashes seen and fuel `r`: each item is the
33-byte string `a0 01 …` (a 32-byte hash with version byte 1), at most `limit` of them. -/
def sailBlobs (limit : Nat) : Nat → Nat → List Byte → Option Nat
  | count, _, [] => some count
  | _, 0, _ :: _ => none
  | count, r + 1, xs@(_ :: _) =>
    match sailItem xs with
    | none => none
    | some (l, off, len) =>
      if l = true ∨ off + len ≠ 33 ∨ len ≠ 32 ∨ xs[0]?.getD 0 ≠ 0xa0 then none
      else if xs[1]?.getD 0 ≠ 0x01 then none
      else if count < limit then sailBlobs limit (count + 1) r (xs.drop (off + len))
      else none

/-- `decode_blob_hashes`: a list of hashes, their count. -/
def sBlobs (limit : Nat) (xs : List Byte) (l : Bool) (off len : Nat) : Option Nat :=
  if l = false then none else sailBlobs limit 0 (len + 1) ((xs.drop off).take len)

/-- `_rec_validate_auth_tuples` with `count` tuples seen and fuel `r`: each item is a list. -/
def sailTuples : Nat → Nat → List Byte → Option Nat
  | count, _, [] => some count
  | _, 0, _ :: _ => none
  | count, r + 1, xs@(_ :: _) =>
    match sailItem xs with
    | none => none
    | some (l, off, len) =>
      if l = false then none
      else if count < 2 ^ 30 then sailTuples (count + 1) r (xs.drop (off + len)) else none

/-- `decode_auth_list`: a list of lists, their count. -/
def sAuths (xs : List Byte) (l : Bool) (off len : Nat) : Option Nat :=
  if 2 ^ 30 < off + len ∨ l = false then none
  else sailTuples 0 (len + 1) ((xs.drop off).take len)

/-! ## Field decoders after `rlp_decode_item` -/

/-- The field of `rlp_decode_item` on the bytes `xs` at `o`. -/
abbrev Field (o off len : Nat) (l : Bool) : Evm.Defs.RlpFieldRef o (off + len) len := ⟨{}, l⟩

theorem item_bind {β : Type} (hs : Evm.HostState) (σ : SailRegs) (o : Nat) (xs : List Byte)
    (hx : SliceAt hs o xs) (n : Nat) (hn : xs.length = n)
    (c : Evm.Defs.StatelessInputSliceFields o n)
    (K : (Σ a, Σ b, Evm.Defs.RlpFieldRef o b a) → Evm.SailM β) :
    ((Evm.Functions.rlp_decode_item c >>= K).run hs).run σ = match sailItem xs with
      | some (l, off, len) => ((K ⟨len, ⟨off + len, Field o off len l⟩⟩).run hs).run σ
      | none => .error .Exit σ := by
  rw [run_bind_eq, decode_item_eval' hs o n xs hx hn σ c]
  rcases sailItem xs with _ | ⟨l, off, len⟩ <;> rfl

theorem word_bind {β : Type} (hs : Evm.HostState) (σ : SailRegs) (o : Nat) (xs : List Byte)
    (hx : SliceAt hs o xs) (l : Bool) (off len : Nat) (hfit : off + len ≤ xs.length)
    (K : Nat → Evm.SailM β) :
    ((Evm.Functions.rlp_decode_word (Field o off len l) >>= K).run hs).run σ =
      match sWord xs l off len with
      | some w => ((K w).run hs).run σ
      | none => .error .Exit σ := by
  rw [run_bind_eq, decode_word_eval hs σ o xs hx l off len hfit]
  unfold sWord
  by_cases h : l = true ∨ 32 < len
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

theorem u256_bind {β : Type} (hs : Evm.HostState) (σ : SailRegs) (o : Nat) (xs : List Byte)
    (hx : SliceAt hs o xs) (l : Bool) (off len : Nat) (hfit : off + len ≤ xs.length)
    (hpos : 0 < off + len) (hlt : len < 2 ^ 64) (K : Nat → Evm.SailM β) :
    ((Evm.Functions.rlp_decode_u256 (Field o off len l) >>= K).run hs).run σ =
      match sU256 xs l off len with
      | some w => ((K w).run hs).run σ
      | none => .error .Exit σ := by
  rw [run_bind_eq, decode_u256_eval hs σ o xs hx l off len hfit hpos (by omega)]
  unfold sU256
  by_cases h : l = true ∨ 32 < len ∨ uintCanon xs off len = false
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

theorem u64_bind {β : Type} (hs : Evm.HostState) (σ : SailRegs) (o : Nat) (xs : List Byte)
    (hx : SliceAt hs o xs) (l : Bool) (off len : Nat) (hfit : off + len ≤ xs.length)
    (hpos : 0 < off + len) (hlt : len < 2 ^ 64) (K : Nat → Evm.SailM β) :
    ((Evm.Functions.rlp_decode_uint64 (Field o off len l) >>= K).run hs).run σ =
      match sU64 xs l off len with
      | some w => ((K w).run hs).run σ
      | none => .error .Exit σ := by
  rw [run_bind_eq, decode_uint64_eval hs o xs hx σ l off len hfit hpos (by omega)]
  unfold sU64
  by_cases h : l = false ∧ len ≤ 8 ∧ uintCanon xs off len = true
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

theorem span_bind {β : Type} (hs : Evm.HostState) (σ : SailRegs) (o : Nat) (l : Bool)
    (off len : Nat) (K : Evm.Defs.StatelessInputSlice → Evm.SailM β) :
    ((Evm.Functions.tx_input_span (Field o off len l) >>= K).run hs).run σ =
      if len ≤ 2 ^ 30 then ((K ⟨o + (off + len - len), ⟨len, {}⟩⟩).run hs).run σ
      else .error .Exit σ := by
  rw [run_bind_eq]
  simp only [Evm.Functions.tx_input_span]
  by_cases h : len ≤ 2 ^ 30
  · rw [dif_pos (by simpa using h), if_pos h]; rfl
  · rw [dif_neg (by simpa using h), if_neg h]; rfl

theorem end_bind {β : Type} (hs : Evm.HostState) (σ : SailRegs) (o n : Nat)
    (c : Evm.Defs.StatelessInputSliceFields o n) (K : Unit → Evm.SailM β) :
    ((Evm.Functions.rlp_cursor_expect_end c >>= K).run hs).run σ =
      if n = 0 then ((K ()).run hs).run σ else .error .Exit σ := by
  rw [run_bind_eq]
  by_cases h : n = 0
  · rw [expect_end_eval hs σ o n c h, if_pos h]
  · rw [expect_end_eval' hs σ o n c h, if_neg h]

/-- A Sail action evaluated in closed form: `some a` returns `a` with the states unchanged,
`none` is the `fatal_error` exit. -/
def Evals {α : Type} (x : Evm.SailM α) (hs : Evm.HostState) (σ : SailRegs) : Option α → Prop
  | some a => ((x.run hs).run σ) = .ok (a, hs) σ
  | none => ((x.run hs).run σ) = .error .Exit σ

theorem evals_bind {α β : Type} {x : Evm.SailM α} {hs : Evm.HostState} {σ : SailRegs}
    {v : Option α} (h : Evals x hs σ v) (K : α → Evm.SailM β) :
    ((x >>= K).run hs).run σ = match v with
      | some a => ((K a).run hs).run σ
      | none => .error .Exit σ := by
  rcases v with _ | a
  · exact run_bind_error _ _ _ _ _ h
  · exact run_bind_ok _ _ _ _ _ h

theorem evals_ok_bind {α β : Type} {x : Evm.SailM α} {f : α → Evm.SailM β} {hs : Evm.HostState}
    {σ : SailRegs} {a : α} {v : Option β} (h : ((x.run hs).run σ) = .ok (a, hs) σ)
    (h2 : Evals (f a) hs σ v) : Evals (x >>= f) hs σ v := by
  rcases v with _ | b <;> (simp only [Evals] at h2 ⊢; rw [run_bind_ok _ _ _ _ _ h]; exact h2)

theorem evals_exit_bind {α β : Type} {x : Evm.SailM α} {f : α → Evm.SailM β}
    {hs : Evm.HostState} {σ : SailRegs} (h : ((x.run hs).run σ) = .error .Exit σ) :
    Evals (x >>= f) hs σ none :=
  run_bind_error _ _ _ _ _ h

theorem evals_some_bind {α β : Type} {x : Evm.SailM α} {f : α → Evm.SailM β}
    {hs : Evm.HostState} {σ : SailRegs} {a : α} {b : β}
    (h : ((x.run hs).run σ) = .ok (a, hs) σ) (h2 : ((f a).run hs).run σ = .ok (b, hs) σ) :
    Evals (x >>= f) hs σ (some b) :=
  (run_bind_ok _ _ _ _ _ h).trans h2

theorem access_list_eval (hs : Evm.HostState) (σ : SailRegs) (o : Nat) (xs : List Byte)
    (hx : SliceAt hs o xs) (l : Bool) (off len : Nat) (hfit : off + len ≤ xs.length) :
    Evals (Evm.Functions.decode_access_list (Field o off len l)) hs σ
      ((sAl xs l off len).map fun p =>
        ⟨Evm.Functions.transaction_rlp_content (Field o off len l), p.1, p.2⟩) := by
  simp only [Evm.Functions.decode_access_list, sAl]
  have hdl := decode_list_eval hs σ o (off + len) len l
  by_cases hc : off + len ≤ 2 ^ 30
  · cases l with
    | false =>
      rw [if_pos (show false = false ∨ 2 ^ 30 < off + len from .inl rfl)]
      rw [if_pos (by simpa using hc)]
      rw [if_neg (by simp)] at hdl
      exact evals_exit_bind hdl
    | true =>
      rw [if_neg (show ¬ (true = false ∨ 2 ^ 30 < off + len) by simp; omega)]
      rw [if_pos (by simpa using hc)]
      rw [if_pos rfl] at hdl
      refine evals_ok_bind hdl ?_
      simp only [Evm.Functions.decode_access_list_entries]
      rw [if_neg (by simp)]
      have hp : (List.take len (List.drop off xs)).length = len := by simp; omega
      have hxp : SliceAt hs (o + (off + len - len)) (List.take len (List.drop off xs)) := by
        rw [show off + len - len = off by omega]; exact (hx.drop off).take len
      have he := entries_eval hs σ (len + 1) len _ _ hxp hp {} (by omega)
      simp only [Int.toNat_natCast]
      revert he
      rcases sailEntries (len + 1) (List.take len (List.drop off xs)) with _ | ⟨a, s⟩
      · exact fun he => evals_exit_bind he
      · exact fun he => evals_some_bind he rfl
  · rw [if_pos (show l = false ∨ 2 ^ 30 < off + len from .inr (by omega))]
    rw [if_neg (by simpa using hc)]
    rfl

theorem slice_byte_bind {β : Type} (hs : Evm.HostState) (σ : SailRegs) (o m : Nat)
    (s : Evm.Defs.StatelessInputSliceFields o m) (i : Nat) (K : BitVec 8 → Evm.SailM β) :
    ((Evm.Functions.stateless_input_slice_byte ⟨o, ⟨m, s⟩⟩ i >>= K).run hs).run σ =
      ((K (if i < m then hs.inputBytes.getD (o + i) 0 else 0)).run hs).run σ := by
  simp only [Evm.Functions.stateless_input_slice_byte, Evm.Defs.StatelessInputSliceFields.len]
  by_cases h : i < m
  · rw [if_pos (by simpa using h), if_pos h]
    rfl
  · rw [if_neg (by simpa using h), if_neg h]
    rfl

theorem getD_of_slice {hs : Evm.HostState} {o : Nat} {xs : List Byte} (hx : SliceAt hs o xs)
    (i : Nat) (hi : i < xs.length) : hs.inputBytes.getD (o + i) 0 = xs[i]?.getD 0 := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem hi]
  exact hx i hi

theorem blob_items_eval (hs : Evm.HostState) (σ : SailRegs) (limit : Nat) :
    ∀ r count n o (xs : List Byte) (hx : SliceAt hs o xs) (hl : xs.length = n)
      (c : Evm.Defs.StatelessInputSliceFields o n), n < r →
      Evals (Evm.Functions._rec_decode_blob_hash_items c limit count r) hs σ
        (sailBlobs limit count r xs) := by
  intro r
  induction r with
  | zero => intro _ n _ _ _ _ _ h; omega
  | succ r ih =>
    intro count n o xs hx hl c hr
    subst hl
    rw [Evals.eq_def]
    rw [Evm.Functions._rec_decode_blob_hash_items]
    cases xs with
    | nil => simp [sailBlobs]
    | cons b rest =>
      simp only [sailBlobs]
      rw [if_neg (by simp)]
      rw [item_bind hs σ o (b :: rest) hx _ rfl c]
      rcases hsi : sailItem (b :: rest) with _ | ⟨l, off, len⟩
      · rfl
      obtain ⟨hpos, hfit, -⟩ := sailItem_len_lt _ l off len hsi
      dsimp only
      rw [slice_byte_bind, if_pos (show 0 < off + len from hpos), getD_of_slice hx 0 (by omega)]
      by_cases hc : l = true ∨ off + len ≠ 33 ∨ len ≠ 32 ∨ (b :: rest)[0]?.getD 0 ≠ 0xa0
      · rw [if_pos hc]
        dsimp only
        rw [if_pos (by simpa [-ne_eq, bne_iff_ne] using hc)]
        rfl
      have h33 : off + len = 33 := by omega
      by_cases hv : (b :: rest)[1]?.getD 0 ≠ 0x01
      · rw [if_neg hc, if_pos hv]
        dsimp only
        rw [if_neg (by simpa [-ne_eq, bne_iff_ne] using hc)]
        simp only [pure_bind]
        rw [slice_byte_bind, if_pos (show 1 < off + len by omega), getD_of_slice hx 1 (by omega)]
        rw [if_pos (by simpa [-ne_eq, bne_iff_ne] using hv)]
        rfl
      by_cases hk : count < limit
      · rw [if_neg hc, if_neg hv, if_pos hk]
        rw [if_neg (by simpa [-ne_eq, bne_iff_ne] using hc)]
        simp only [pure_bind]
        rw [slice_byte_bind, if_pos (show 1 < off + len by omega), getD_of_slice hx 1 (by omega)]
        rw [if_neg (by simpa [-ne_eq, bne_iff_ne] using hv)]
        rw [if_pos (by simp; omega)]
        exact ih (count + 1) _ _ _ (hx.drop _) (by simp)
          (Evm.Functions.rlp_cursor_advance c (off + len)) (by simp at hr ⊢; omega)
      · rw [if_neg hc, if_neg hv, if_neg hk]
        dsimp only
        rw [if_neg (by simpa [-ne_eq, bne_iff_ne] using hc)]
        simp only [pure_bind]
        rw [slice_byte_bind, if_pos (show 1 < off + len by omega), getD_of_slice hx 1 (by omega)]
        rw [if_neg (by simpa [-ne_eq, bne_iff_ne] using hv)]
        rw [if_neg (by simp; omega)]
        rfl

theorem blobs_eval (hs : Evm.HostState) (σ : SailRegs) (limit o : Nat) (xs : List Byte)
    (hx : SliceAt hs o xs) (l : Bool) (off len : Nat) (hfit : off + len ≤ xs.length) :
    Evals (Evm.Functions.decode_blob_hashes (Field o off len l) limit) hs σ
      ((sBlobs limit xs l off len).map fun k =>
        { bytes := Evm.Functions.transaction_rlp_content (Field o off len l), count := k }) := by
  simp only [Evm.Functions.decode_blob_hashes, sBlobs]
  have hdl := decode_list_eval hs σ o (off + len) len l
  cases l with
  | false =>
    rw [if_pos rfl]
    rw [if_neg (by simp)] at hdl
    exact evals_exit_bind hdl
  | true =>
    rw [if_neg (by simp)]
    rw [if_pos rfl] at hdl
    refine evals_ok_bind hdl ?_
    simp only [Evm.Functions.decode_blob_hash_items]
    rw [if_neg (by simp)]
    have hp : (List.take len (List.drop off xs)).length = len := by simp; omega
    have hxp : SliceAt hs (o + (off + len - len)) (List.take len (List.drop off xs)) := by
      rw [show off + len - len = off by omega]; exact (hx.drop off).take len
    have he := blob_items_eval hs σ limit (len + 1) 0 len _ _ hxp hp {} (by omega)
    simp only [Int.toNat_natCast]
    revert he
    rcases sailBlobs limit 0 (len + 1) (List.take len (List.drop off xs)) with _ | k
    · exact fun he => evals_exit_bind he
    · exact fun he => evals_some_bind he rfl

theorem tuples_eval (hs : Evm.HostState) (σ : SailRegs) :
    ∀ r count n o (xs : List Byte) (hx : SliceAt hs o xs) (hl : xs.length = n)
      (c : Evm.Defs.StatelessInputSliceFields o n), n < r →
      Evals (Evm.Functions._rec_validate_auth_tuples c count r) hs σ (sailTuples count r xs) := by
  intro r
  induction r with
  | zero => intro _ n _ _ _ _ _ h; omega
  | succ r ih =>
    intro count n o xs hx hl c hr
    subst hl
    rw [Evals.eq_def]
    rw [Evm.Functions._rec_validate_auth_tuples]
    cases xs with
    | nil => simp [sailTuples]
    | cons b rest =>
      simp only [sailTuples]
      rw [if_neg (by simp)]
      rw [item_bind hs σ o (b :: rest) hx _ rfl c]
      rcases hsi : sailItem (b :: rest) with _ | ⟨l, off, len⟩
      · rfl
      obtain ⟨hpos, hfit, -⟩ := sailItem_len_lt _ l off len hsi
      dsimp only
      have hdl := decode_list_eval hs σ o (off + len) len l
      cases l with
      | false =>
        rw [if_pos rfl]
        rw [if_neg (by simp)] at hdl
        exact run_bind_error _ _ _ _ _ hdl
      | true =>
        rw [if_neg (by simp)]
        rw [if_pos rfl] at hdl
        rw [run_bind_ok _ _ _ _ _ hdl]
        by_cases hk : count < 2 ^ 30
        · rw [if_pos hk, if_pos (by simp; omega)]
          exact ih (count + 1) _ _ _ (hx.drop _) (by simp)
            (Evm.Functions.rlp_cursor_advance c (off + len)) (by simp at hr ⊢; omega)
        · rw [if_neg hk]
          dsimp only
          rw [if_neg (by simp; omega)]
          rfl

theorem auths_eval (hs : Evm.HostState) (σ : SailRegs) (o : Nat) (xs : List Byte)
    (hx : SliceAt hs o xs) (l : Bool) (off len : Nat) (hfit : off + len ≤ xs.length) :
    Evals (Evm.Functions.decode_auth_list (Field o off len l)) hs σ
      ((sAuths xs l off len).map fun k =>
        ⟨k, Evm.Functions.authorization_list_ref
          (Evm.Functions.transaction_rlp_content (Field o off len l)) k⟩) := by
  simp only [Evm.Functions.decode_auth_list, sAuths]
  by_cases hc : off + len ≤ 2 ^ 30
  · have hdl := decode_list_eval hs σ o (off + len) len l
    cases l with
    | false =>
      rw [if_pos (.inr rfl), dif_pos (by simpa using hc)]
      rw [if_neg (by simp)] at hdl
      exact evals_exit_bind hdl
    | true =>
      rw [if_neg (by simp; omega), dif_pos (by simpa using hc)]
      rw [if_pos rfl] at hdl
      refine evals_ok_bind hdl ?_
      simp only [Evm.Functions.validate_auth_tuples]
      rw [if_neg (by simp)]
      have hp : (List.take len (List.drop off xs)).length = len := by simp; omega
      have hxp : SliceAt hs (o + (off + len - len)) (List.take len (List.drop off xs)) := by
        rw [show off + len - len = off by omega]; exact (hx.drop off).take len
      have he := tuples_eval hs σ (len + 1) 0 len _ _ hxp hp {} (by omega)
      simp only [Int.toNat_natCast]
      revert he
      rcases sailTuples 0 (len + 1) (List.take len (List.drop off xs)) with _ | k
      · exact fun he => evals_exit_bind he
      · exact fun he => evals_some_bind he rfl
  · rw [if_pos (.inl (by omega)), dif_neg (by simpa using hc)]
    rfl

/-! ## The closed form -/

/-- The fields of a decoded Sail record that `decodeTxFields` also returns. -/
structure SView where
  txType : Nat
  nonce : Nat
  chainId : Nat
  gasLimit : Nat
  isCreate : Bool
  recipient : Nat
  value : Nat
  data : List Byte
  access : Nat × Nat
  maxFee : Nat
  maxBlobFee : Nat
  maxPriorityFee : Nat
  authCount : Nat
  blobCount : Nat
  v : Nat
  r : Nat
  s : Nat
  deriving DecidableEq, Repr

/-- One field: `rlp_decode_item` on the cursor bytes, then `g` on its list flag, header and
content lengths; the cursor advances past the item. -/
def fld {α : Type} (g : List Byte → Bool → Nat → Nat → Option α) : StateT (List Byte) Option α :=
  fun xs => match sailItem xs with
    | none => none
    | some (l, off, len) => (g xs l off len).map fun a => (a, xs.drop (off + len))

/-- The fields every typed envelope shares before its access list:
`[chainId, nonce, (maxPriorityFee,) gasPrice/maxFee, gasLimit, to, value, data]`; `n64` decodes
the nonce as `rlp_decode_uint64` (EIP-7702), else as `rlp_decode_u256`. -/
def sailHead (prio n64 : Bool) :
    StateT (List Byte) Option
      (Nat × Nat × Option Nat × Nat × Nat × (Bool × Nat) × Nat × List Byte) := do
  let c ← fld sU64
  let n ← if n64 then fld sU64 else fld sU256
  let mp ← if prio then some <$> fld sU256 else pure none
  let gp ← fld sU256
  let gl ← fld sU64
  let to ← fld sTo
  let val ← fld sU256
  let d ← fld sData
  pure (c, n, mp, gp, gl, to, val, d)

/-- Sail's field decoding for envelope type `t ≤ 4` and blob limit `limit`, in item order. -/
def sailBody (t limit : Nat) : StateT (List Byte) Option SView :=
  match t with
  | 0 => do
    let n ← fld sU256
    let gp ← fld sU256
    let gl ← fld sU64
    let to ← fld sTo
    let val ← fld sU256
    let d ← fld sData
    let v ← fld sWord
    let r ← fld sU256
    let s ← fld sU256
    pure ⟨0, n, 0, gl, to.1, to.2, val, d, (0, 0), gp, 0, gp, 0, 0, v, r, s⟩
  | 1 | 2 => do
    let (c, n, mp, gp, gl, to, val, d) ← sailHead (t == 2) false
    let al ← fld sAl
    let v ← fld sWord
    let r ← fld sU256
    let s ← fld sU256
    pure ⟨t, n, c, gl, to.1, to.2, val, d, al, gp, 0, mp.getD gp, 0, 0, v, r, s⟩
  | 3 => do
    let (c, n, mp, gp, gl, to, val, d) ← sailHead true false
    let al ← fld sAl
    let bf ← fld sU256
    let bc ← fld (sBlobs limit)
    let v ← fld sWord
    let r ← fld sU256
    let s ← fld sU256
    pure ⟨3, n, c, gl, to.1, to.2, val, d, al, gp, bf, mp.getD gp, 0, bc, v, r, s⟩
  | _ => do
    let (c, n, mp, gp, gl, to, val, d) ← sailHead true true
    let al ← fld sAl
    let ac ← fld sAuths
    let v ← fld sWord
    let r ← fld sU256
    let s ← fld sU256
    pure ⟨4, n, c, gl, to.1, to.2, val, d, al, gp, 0, mp.getD gp, ac, 0, v, r, s⟩

theorem fld_bind_eq {α β : Type} (g : List Byte → Bool → Nat → Nat → Option α)
    (f : α → StateT (List Byte) Option β) (xs : List Byte) :
    (fld g >>= f) xs = match sailItem xs with
      | none => none
      | some (l, off, len) => (g xs l off len).bind fun a => f a (xs.drop (off + len)) := by
  show (fld g xs).bind _ = _
  unfold fld
  split
  · rfl
  · rename_i l off len _
    cases g xs l off len <;> rfl

theorem map_fld_bind_eq {α γ β : Type} (g : List Byte → Bool → Nat → Nat → Option α)
    (m : α → γ) (f : γ → StateT (List Byte) Option β) (xs : List Byte) :
    ((m <$> fld g) >>= f) xs = match sailItem xs with
      | none => none
      | some (l, off, len) => (g xs l off len).bind fun a => f (m a) (xs.drop (off + len)) := by
  rw [map_eq_pure_bind, bind_assoc, fld_bind_eq]
  rfl

theorem map_fld_eq {α γ : Type} (g : List Byte → Bool → Nat → Nat → Option α) (m : α → γ)
    (xs : List Byte) :
    (m <$> fld g) xs = match sailItem xs with
      | none => none
      | some (l, off, len) => (g xs l off len).map fun a => (m a, xs.drop (off + len)) := by
  rw [map_eq_pure_bind, fld_bind_eq]
  split
  · rfl
  · rename_i l off len _
    cases g xs l off len <;> rfl

theorem pure_bind_app {α β : Type} (a : α) (f : α → StateT (List Byte) Option β)
    (xs : List Byte) : (pure a >>= f) xs = f a xs := rfl

/-- The bytes after the first `n` items (`rlp_decode_item` and `rlp_cursor_advance`). -/
def skip : Nat → List Byte → Option (List Byte)
  | 0, xs => some xs
  | n + 1, xs => match sailItem xs with
    | none => none
    | some (_, off, len) => skip n (xs.drop (off + len))

/-- Sail decodes the `Fn.DTF.fieldCount t` field items, checks that no byte follows them
(`rlp_cursor_expect_end`), then decodes the fields (`sailBody`). -/
def sailDecode (t limit : Nat) (payload : List Byte) : Option SView :=
  match skip (Fn.DTF.fieldCount t) payload with
  | some [] => (sailBody t limit payload).map Prod.fst
  | _ => none

def txTypeNum : Evm.Defs.TxType → Nat
  | .LegacyTx => 0
  | .AccessListTx => 1
  | .FeeMarketTx => 2
  | .BlobTx => 3
  | .SetCodeTx => 4

/-- A Sail record shows `v`: the compared fields are `v`'s, and its calldata span holds `v.data`
in the stateless input `payload`. -/
def SailShows (payload : List Byte) {k : Nat} (f : Evm.Defs.TransactionFields k) (v : SView) :
    Prop :=
  txTypeNum f.tx_type = v.txType ∧ f.nonce = v.nonce ∧ f.chain_id = v.chainId ∧
  f.gas_limit = v.gasLimit ∧ f.is_create = v.isCreate ∧
  f.recipient = Evm.Functions.word_to_address v.recipient ∧ f.value = v.value ∧
  SliceAt (hostOf payload) f.input_src.1 v.data ∧ f.input_src.2.1 = v.data.length ∧
  f.access_list.address_count = v.access.1 ∧ f.access_list.slot_count = v.access.2 ∧
  f.max_fee = v.maxFee ∧ f.max_blob_fee = v.maxBlobFee ∧ f.max_priority_fee = v.maxPriorityFee ∧
  f.authorizations.1 = v.authCount ∧ f.blob_hashes.count = v.blobCount ∧ f.sig_v = v.v ∧
  f.sig_r = v.r ∧ f.sig_s = v.s

abbrev TxResult (k : Nat) :=
  EStateM.Result (Sail.Error Unit) SailRegs (Evm.Defs.TransactionFields k × Evm.HostState)

/-- A Sail run relates to the closed form: a returned record shows its view, the `fatal_error`
exit is `none`; any other failure is Sail's own (signing-hash encoder) and relates to anything. -/
def SailRelates (payload : List Byte) {k : Nat} : TxResult k → Option SView → Prop
  | .ok (f, _) _, o => ∃ v, o = some v ∧ SailShows payload f v
  | .error .Exit _, o => o = none
  | .error _ _, _ => True

/-- The cursor over the whole stateless input. -/
abbrev whole (payload : List Byte) : Evm.Defs.StatelessInputSliceFields 0 payload.length := {}

/-! ## Case splits that leave the goal alone

`rcases h : e` on a goal holding an unfolded decoder re-checks the whole decoder; these lemmas
split by `refine` instead. -/

theorem item_split {P : Prop} (xs : List Byte) (hn : sailItem xs = none → P)
    (hs : ∀ l off len, sailItem xs = some (l, off, len) → P) : P := by
  rcases h : sailItem xs with _ | ⟨l, off, len⟩
  · exact hn h
  · exact hs l off len h

theorem opt_split {α : Type} {P : Prop} (o : Option α) (hn : o = none → P)
    (hs : ∀ a, o = some a → P) : P := by
  rcases h : o with _ | a
  · exact hn h
  · exact hs a h

theorem res_split {ε σ α : Type} {P : Prop} (r : EStateM.Result ε σ (α × Evm.HostState))
    (hok : ∀ a hs' σ', r = .ok (a, hs') σ' → P) (herr : ∀ e σ', r = .error e σ' → P) : P := by
  rcases h : r with ⟨⟨a, hs'⟩, σ'⟩ | ⟨e, σ'⟩
  · exact hok a hs' σ' h
  · exact herr e σ' h

end ZesuExec.Compliance
