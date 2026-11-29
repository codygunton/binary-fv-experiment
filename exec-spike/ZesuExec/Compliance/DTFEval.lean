import ZesuExec.Compliance.DTFSail

/-!
# The five EVM-Sail field decoders against `sailDecode`

`legacy_eval`, `access_list_tx_eval`, `fee_market_eval`, `blob_eval`, `set_code_eval`: the Sail
run of `decode_*_tx` on a cursor over the whole stateless input relates to `sailDecode`
(`SailRelates`). Each proof unfolds the decoder once, then rewrites it item by item and field by
field with match-free forms of the `DTFSail` evaluation lemmas, splitting the closed form by
`item_split`/`opt_split`/`res_split` before each rewrite.
-/

namespace ZesuExec.Compliance
open ZesuExec ZesuExec.Fn.F2 Sail

theorem item_some {β : Type} {hs : Evm.HostState} {σ : SailRegs} {o : Nat} {xs : List Byte}
    (hx : SliceAt hs o xs) {n : Nat} (hn : xs.length = n) {l : Bool} {off len : Nat}
    (h : sailItem xs = some (l, off, len)) (c : Evm.Defs.StatelessInputSliceFields o n)
    (K : (Σ a, Σ b, Evm.Defs.RlpFieldRef o b a) → Evm.SailM β) :
    ((Evm.Functions.rlp_decode_item c >>= K).run hs).run σ =
      ((K ⟨len, ⟨off + len, Field o off len l⟩⟩).run hs).run σ := by
  rw [item_bind hs σ o xs hx n hn c K, h]

theorem item_none {β : Type} {hs : Evm.HostState} {σ : SailRegs} {o : Nat} {xs : List Byte}
    (hx : SliceAt hs o xs) {n : Nat} (hn : xs.length = n) (h : sailItem xs = none)
    (c : Evm.Defs.StatelessInputSliceFields o n)
    (K : (Σ a, Σ b, Evm.Defs.RlpFieldRef o b a) → Evm.SailM β) :
    ((Evm.Functions.rlp_decode_item c >>= K).run hs).run σ = .error .Exit σ := by
  rw [item_bind hs σ o xs hx n hn c K, h]

theorem end_ok {β : Type} {hs : Evm.HostState} {σ : SailRegs} {o n : Nat} {xs : List Byte}
    (hn : xs.length = n) (h : xs = []) (c : Evm.Defs.StatelessInputSliceFields o n)
    (K : Unit → Evm.SailM β) :
    ((Evm.Functions.rlp_cursor_expect_end c >>= K).run hs).run σ = ((K ()).run hs).run σ := by
  subst h; subst hn
  rw [end_bind, if_pos (by simp)]

theorem end_err {β : Type} {hs : Evm.HostState} {σ : SailRegs} {o n : Nat} {xs : List Byte}
    (hn : xs.length = n) (h : xs ≠ []) (c : Evm.Defs.StatelessInputSliceFields o n)
    (K : Unit → Evm.SailM β) :
    ((Evm.Functions.rlp_cursor_expect_end c >>= K).run hs).run σ = .error .Exit σ := by
  rw [end_bind, if_neg (by subst hn; simpa using h)]

theorem sign_ok {β : Type} {hs hs' : Evm.HostState} {σ σ' : SailRegs} {t : Evm.Defs.TxType}
    {span : Evm.Defs.StatelessInputSlice} {v : Nat} {hh : Vector (BitVec 8) 32}
    (h : ((Evm.Functions.tx_signing_hash t span v).run hs).run σ = .ok (hh, hs') σ')
    (K : Vector (BitVec 8) 32 → Evm.SailM β) :
    ((Evm.Functions.tx_signing_hash t span v >>= K).run hs).run σ = ((K hh).run hs').run σ' := by
  rw [run_bind_eq, h]

theorem sign_err {β : Type} {hs : Evm.HostState} {σ σ' : SailRegs} {t : Evm.Defs.TxType}
    {span : Evm.Defs.StatelessInputSlice} {v : Nat} {e : Sail.Error Unit}
    (h : ((Evm.Functions.tx_signing_hash t span v).run hs).run σ = .error e σ')
    (K : Vector (BitVec 8) 32 → Evm.SailM β) :
    ((Evm.Functions.tx_signing_hash t span v >>= K).run hs).run σ = .error e σ' := by
  rw [run_bind_eq, h]

theorem span_ok {β : Type} {hs : Evm.HostState} {σ : SailRegs} {o : Nat} {l : Bool}
    {off len : Nat} (h : len ≤ 2 ^ 30) (K : Evm.Defs.StatelessInputSlice → Evm.SailM β) :
    ((Evm.Functions.tx_input_span (Field o off len l) >>= K).run hs).run σ =
      ((K ⟨o + (off + len - len), ⟨len, {}⟩⟩).run hs).run σ := by
  rw [span_bind, if_pos h]

/-- A non-`Exit` failure relates to anything. -/
theorem relates_error (payload : List Byte) {k : Nat} (e : Sail.Error Unit) (σ : SailRegs)
    (o : Option SView) (h : e ≠ .Exit) :
    SailRelates payload (k := k) (.error e σ) o := by
  cases e <;> first | exact absurd rfl h | trivial

theorem tame_input {t : Evm.Defs.TxType} {span : Evm.Defs.StatelessInputSlice} {v : Nat}
    {hs hs' : Evm.HostState} {σ σ' : SailRegs} {hh : Vector (BitVec 8) 32}
    (hspan : span.2.1 ≤ 2 ^ 30)
    (h : ((Evm.Functions.tx_signing_hash t span v).run hs).run σ = .ok (hh, hs') σ') :
    hs'.inputBytes = hs.inputBytes := by
  have := tame_signing t span v hspan hs σ
  rw [h] at this
  exact this

theorem tame_error {t : Evm.Defs.TxType} {span : Evm.Defs.StatelessInputSlice} {v : Nat}
    {hs : Evm.HostState} {σ σ' : SailRegs} {e : Sail.Error Unit}
    (hspan : span.2.1 ≤ 2 ^ 30)
    (h : ((Evm.Functions.tx_signing_hash t span v).run hs).run σ = .error e σ') : e ≠ .Exit := by
  have := tame_signing t span v hspan hs σ
  rw [h] at this
  exact this

/-- Closes a leaf whose Sail run is the `Exit` failure. -/
macro "rhs_exit" : tactic => `(tactic| (
  try dsimp only
  simp only [SailRelates]
  simp [-List.drop_drop, sailDecode, skip, Fn.DTF.fieldCount, sailBody, sailHead, sTo, sData,
    bind_assoc, fld_bind_eq, map_fld_bind_eq, map_fld_eq, pure_bind_app, *]))

theorem name_eq {α : Type} {P : Prop} (a : α) (h : ∀ x, a = x → P) : P := h a rfl

/-- The calldata span of `tx_input_span` holds the field's content. -/
theorem data_shows {hs : Evm.HostState} {o : Nat} {xs : List Byte} (hx : SliceAt hs o xs)
    {off len : Nat} (hf : off + len ≤ xs.length) :
    SliceAt hs (o + (off + len - len)) ((xs.drop off).take len) ∧
      len = ((xs.drop off).take len).length := by
  refine ⟨?_, by simp; omega⟩
  rw [show off + len - len = off by omega]
  exact (hx.drop off).take len

/-- One field item at bytes `X` (slice `hx`, length `hn`): split on `sailItem X` (`h`, fields
`l o n`), close the failing branch, record the length facts `p f w`, rewrite the decoder, and name
the next item's bytes `X'` with their slice and length facts `hx' hn'`. -/
macro "item " X:term:max hx:term:max hn:term:max "=>" h:ident l:ident o:ident n:ident
    p:ident f:ident w:ident X':ident hX':ident hx':ident hn':ident : tactic => `(tactic| (
  refine item_split $X (fun $h => ?_) (fun $l $o $n $h => ?_)
  · rw [item_none $hx $hn $h]; rhs_exit
  have $p := (sailItem_len_lt _ _ _ _ $h).1
  have $f := (sailItem_len_lt _ _ _ _ $h).2.1
  have $w := (sailItem_len_lt _ _ _ _ $h).2.2
  rw [item_some $hx $hn $h]
  try dsimp only [Field, Evm.Defs.StatelessInputSliceFields.len]
  refine name_eq (List.drop ($o + $n) $X) (fun $X' $hX' => ?_)
  have $hx' := $hX' ▸ ($hx).drop ($o + $n)
  have $hn' := (congrArg List.length $hX').symm.trans (List.length_drop.trans
    (congrFun (congrArg HSub.hSub $hn) ($o + $n)))))

/-- A field decoded with a `*_bind` lemma `e` (the field's closed form `c`): split on `c`,
close the failing branch, rewrite the decoder. -/
macro "field " e:term:max c:term:max "=>" v:ident hv:ident : tactic => `(tactic| (
  refine opt_split $c (fun $hv => ?_) (fun $v $hv => ?_)
  · rw [$e:term, $hv:ident]; rhs_exit
  rw [$e:term, $hv:ident]
  dsimp only))

theorem evals_some {α β : Type} {x : Evm.SailM α} {hs : Evm.HostState} {σ : SailRegs}
    {v : Option α} {a : α} (h : Evals x hs σ v) (hv : v = some a) (K : α → Evm.SailM β) :
    ((x >>= K).run hs).run σ = ((K a).run hs).run σ := by
  subst hv; exact run_bind_ok _ _ _ _ _ h

theorem evals_none {α β : Type} {x : Evm.SailM α} {hs : Evm.HostState} {σ : SailRegs}
    {v : Option α} (h : Evals x hs σ v) (hv : v = none) (K : α → Evm.SailM β) :
    ((x >>= K).run hs).run σ = .error .Exit σ := by
  subst hv; exact run_bind_error _ _ _ _ _ h

/-- A field decoded through an `Evals` lemma `e` (closed form `c`). -/
macro "efield " e:term:max c:term:max "=>" v:ident hv:ident : tactic => `(tactic| (
  refine opt_split $c (fun $hv => ?_) (fun $v $hv => ?_)
  · rw [evals_none $e (by rw [$hv:ident]; rfl)]; rhs_exit
  rw [evals_some $e (by rw [$hv:ident]; rfl)]))

theorem legacy_eval (payload : List Byte) (hlen : payload.length ≤ 2 ^ 30) (limit : Nat)
    (raw pk : Evm.Defs.StatelessInputSlice) (sender : Vector (BitVec 8) 20) (σ : SailRegs) :
    SailRelates payload (((Evm.Functions.decode_legacy_tx raw pk sender (whole payload)).run
      (hostOf payload)).run σ) (sailDecode 0 limit payload) := by
  have hx1 : SliceAt (hostOf payload) 0 payload := sliceAt_whole _ payload rfl
  have hn1 : payload.length = payload.length := rfl
  simp only [Evm.Functions.decode_legacy_tx, Evm.Functions.rlp_decode_gas, bind_pure]
  item payload hx1 hn1 => h1 l1 o1 n1 p1 f1 w1 X2 hX2 hx2 hn2
  item X2 hx2 hn2 => h2 l2 o2 n2 p2 f2 w2 X3 hX3 hx3 hn3
  item X3 hx3 hn3 => h3 l3 o3 n3 p3 f3 w3 X4 hX4 hx4 hn4
  item X4 hx4 hn4 => h4 l4 o4 n4 p4 f4 w4 X5 hX5 hx5 hn5
  item X5 hx5 hn5 => h5 l5 o5 n5 p5 f5 w5 X6 hX6 hx6 hn6
  item X6 hx6 hn6 => h6 l6 o6 n6 p6 f6 w6 X7 hX7 hx7 hn7
  item X7 hx7 hn7 => h7 l7 o7 n7 p7 f7 w7 X8 hX8 hx8 hn8
  item X8 hx8 hn8 => h8 l8 o8 n8 p8 f8 w8 X9 hX9 hx9 hn9
  item X9 hx9 hn9 => h9 l9 o9 n9 p9 f9 w9 X10 hX10 hx10 hn10
  by_cases hend : X10 = []
  rotate_left
  · rw [end_err hn10 hend]; rhs_exit
  rw [end_ok hn10 hend]
  refine opt_split (sWord X7 l7 o7 n7) (fun hv => ?_) (fun v hv => ?_)
  · rw [word_bind _ _ _ X7 hx7 l7 o7 n7 f7, hv]; rhs_exit
  rw [word_bind _ _ _ X7 hx7 l7 o7 n7 f7, hv]; dsimp only
  refine opt_split (sU256 X2 l2 o2 n2) (fun hgp => ?_) (fun gp hgp => ?_)
  · rw [u256_bind _ _ _ X2 hx2 l2 o2 n2 f2 p2 w2, hgp]; rhs_exit
  rw [u256_bind _ _ _ X2 hx2 l2 o2 n2 f2 p2 w2, hgp]; dsimp only
  refine opt_split (sWord X4 l4 o4 n4) (fun hto => ?_) (fun to hto => ?_)
  · rw [word_bind _ _ _ X4 hx4 l4 o4 n4 f4, hto]; rhs_exit
  rw [word_bind _ _ _ X4 hx4 l4 o4 n4 f4, hto]; dsimp only
  have hspan : (Evm.Functions.tx_sig_span (Field 0 o1 n1 l1)
      (Field (0 + (o1 + n1) + (o2 + n2) + (o3 + n3) + (o4 + n4) + (o5 + n5) + (o6 + n6)) o7 n7
        l7)).2.1 ≤ 2 ^ 30 := by
    simp only [Evm.Functions.tx_sig_span]; omega
  refine res_split (((Evm.Functions.tx_signing_hash .LegacyTx (Evm.Functions.tx_sig_span
      (Field 0 o1 n1 l1)
      (Field (0 + (o1 + n1) + (o2 + n2) + (o3 + n3) + (o4 + n4) + (o5 + n5) + (o6 + n6)) o7 n7
        l7)) v).run (hostOf payload)).run σ) (fun hh hs' σ' hsg => ?_) (fun e σ' hsg => ?_)
  rotate_left
  · rw [sign_err hsg]; exact relates_error _ _ _ _ (tame_error hspan hsg)
  rw [sign_ok hsg]
  have hin := tame_input hspan hsg
  refine opt_split (sU256 payload l1 o1 n1) (fun hn => ?_) (fun nonce hn => ?_)
  · rw [u256_bind _ _ _ payload (hx1.of_input hin) l1 o1 n1 f1 p1 w1, hn]; rhs_exit
  rw [u256_bind _ _ _ payload (hx1.of_input hin) l1 o1 n1 f1 p1 w1, hn]; dsimp only
  refine opt_split (sU64 X3 l3 o3 n3) (fun hg => ?_) (fun gas hg => ?_)
  · rw [u64_bind _ _ _ X3 (hx3.of_input hin) l3 o3 n3 f3 p3 w3, hg]; rhs_exit
  rw [u64_bind _ _ _ X3 (hx3.of_input hin) l3 o3 n3 f3 p3 w3, hg]; dsimp only
  refine opt_split (sU256 X5 l5 o5 n5) (fun hval => ?_) (fun val hval => ?_)
  · rw [u256_bind _ _ _ X5 (hx5.of_input hin) l5 o5 n5 f5 p5 w5, hval]; rhs_exit
  rw [u256_bind _ _ _ X5 (hx5.of_input hin) l5 o5 n5 f5 p5 w5, hval]; dsimp only
  have hd : n6 ≤ 2 ^ 30 := by omega
  rw [span_ok hd]
  refine opt_split (sU256 X8 l8 o8 n8) (fun hr => ?_) (fun r hr => ?_)
  · rw [u256_bind _ _ _ X8 (hx8.of_input hin) l8 o8 n8 f8 p8 w8, hr]; rhs_exit
  rw [u256_bind _ _ _ X8 (hx8.of_input hin) l8 o8 n8 f8 p8 w8, hr]; dsimp only
  refine opt_split (sU256 X9 l9 o9 n9) (fun hs => ?_) (fun s hs => ?_)
  · rw [u256_bind _ _ _ X9 (hx9.of_input hin) l9 o9 n9 f9 p9 w9, hs]; rhs_exit
  rw [u256_bind _ _ _ X9 (hx9.of_input hin) l9 o9 n9 f9 p9 w9, hs]; dsimp only
  rw [run_pure]
  simp only [SailRelates]
  refine ⟨⟨0, nonce, 0, gas, n4 == 0, to, val, (X6.drop o6).take n6, (0, 0), gp, 0, gp, 0, 0, v,
    r, s⟩, ?_, ?_⟩
  · simp [-List.drop_drop, sailDecode, skip, Fn.DTF.fieldCount, sailBody, sTo, sData,
      fld_bind_eq, map_fld_eq, *]
  have hdat := data_shows hx6 f6
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdat.1, hdat.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

theorem access_list_tx_eval (payload : List Byte) (hlen : payload.length ≤ 2 ^ 30) (limit : Nat)
    (raw pk : Evm.Defs.StatelessInputSlice) (sender : Vector (BitVec 8) 20) (σ : SailRegs) :
    SailRelates payload (((Evm.Functions.decode_access_list_tx raw pk sender (whole payload)).run
      (hostOf payload)).run σ) (sailDecode 1 limit payload) := by
  have hx1 : SliceAt (hostOf payload) 0 payload := sliceAt_whole _ payload rfl
  have hn1 : payload.length = payload.length := rfl
  simp only [Evm.Functions.decode_access_list_tx, Evm.Functions.rlp_decode_gas, bind_pure]
  item payload hx1 hn1 => h1 l1 o1 n1 p1 f1 w1 X2 hX2 hx2 hn2
  item X2 hx2 hn2 => h2 l2 o2 n2 p2 f2 w2 X3 hX3 hx3 hn3
  item X3 hx3 hn3 => h3 l3 o3 n3 p3 f3 w3 X4 hX4 hx4 hn4
  item X4 hx4 hn4 => h4 l4 o4 n4 p4 f4 w4 X5 hX5 hx5 hn5
  item X5 hx5 hn5 => h5 l5 o5 n5 p5 f5 w5 X6 hX6 hx6 hn6
  item X6 hx6 hn6 => h6 l6 o6 n6 p6 f6 w6 X7 hX7 hx7 hn7
  item X7 hx7 hn7 => h7 l7 o7 n7 p7 f7 w7 X8 hX8 hx8 hn8
  item X8 hx8 hn8 => h8 l8 o8 n8 p8 f8 w8 X9 hX9 hx9 hn9
  item X9 hx9 hn9 => h9 l9 o9 n9 p9 f9 w9 X10 hX10 hx10 hn10
  item X10 hx10 hn10 => h10 l10 o10 n10 p10 f10 w10 X11 hX11 hx11 hn11
  item X11 hx11 hn11 => h11 l11 o11 n11 p11 f11 w11 X12 hX12 hx12 hn12
  by_cases hend : X12 = []
  rotate_left
  · rw [end_err hn12 hend]; rhs_exit
  rw [end_ok hn12 hend]
  field (word_bind _ _ _ X9 hx9 l9 o9 n9 f9) (sWord X9 l9 o9 n9) => v hv
  field (u256_bind _ _ _ X3 hx3 l3 o3 n3 f3 p3 w3) (sU256 X3 l3 o3 n3) => gp hgp
  efield (access_list_eval _ _ _ X8 hx8 l8 o8 n8 f8) (sAl X8 l8 o8 n8) => al hal
  field (word_bind _ _ _ X5 hx5 l5 o5 n5 f5) (sWord X5 l5 o5 n5) => to hto
  have hspan : (Evm.Functions.tx_sig_span (Field 0 o1 n1 l1)
      (Field (0 + (o1 + n1) + (o2 + n2) + (o3 + n3) + (o4 + n4) + (o5 + n5) + (o6 + n6) +
        (o7 + n7) + (o8 + n8)) o9 n9 l9)).2.1 ≤ 2 ^ 30 := by
    simp only [Evm.Functions.tx_sig_span]; omega
  refine res_split (((Evm.Functions.tx_signing_hash .AccessListTx (Evm.Functions.tx_sig_span
      (Field 0 o1 n1 l1)
      (Field (0 + (o1 + n1) + (o2 + n2) + (o3 + n3) + (o4 + n4) + (o5 + n5) + (o6 + n6) +
        (o7 + n7) + (o8 + n8)) o9 n9 l9)) v).run (hostOf payload)).run σ)
    (fun hh hs' σ' hsg => ?_) (fun e σ' hsg => ?_)
  rotate_left
  · rw [sign_err hsg]; exact relates_error _ _ _ _ (tame_error hspan hsg)
  rw [sign_ok hsg]
  have hin := tame_input hspan hsg
  field (u256_bind _ _ _ X2 (hx2.of_input hin) l2 o2 n2 f2 p2 w2) (sU256 X2 l2 o2 n2) => nonce hn
  field (u64_bind _ _ _ payload (hx1.of_input hin) l1 o1 n1 f1 p1 w1) (sU64 payload l1 o1 n1)
    => chain hc
  field (u64_bind _ _ _ X4 (hx4.of_input hin) l4 o4 n4 f4 p4 w4) (sU64 X4 l4 o4 n4) => gas hg
  field (u256_bind _ _ _ X6 (hx6.of_input hin) l6 o6 n6 f6 p6 w6) (sU256 X6 l6 o6 n6) => val hval
  have hd : n7 ≤ 2 ^ 30 := by omega
  rw [span_ok hd]
  field (u256_bind _ _ _ X10 (hx10.of_input hin) l10 o10 n10 f10 p10 w10)
    (sU256 X10 l10 o10 n10) => r hr
  field (u256_bind _ _ _ X11 (hx11.of_input hin) l11 o11 n11 f11 p11 w11)
    (sU256 X11 l11 o11 n11) => s hs
  rw [run_pure]
  simp only [SailRelates]
  refine ⟨⟨1, nonce, chain, gas, n5 == 0, to, val, (X7.drop o7).take n7, al, gp, 0, gp, 0, 0, v,
    r, s⟩, ?_, ?_⟩
  · simp [-List.drop_drop, sailDecode, skip, Fn.DTF.fieldCount, sailBody, sailHead, sTo, sData,
      bind_assoc, fld_bind_eq, map_fld_eq, pure_bind_app, *]
  have hdat := data_shows hx7 f7
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdat.1, hdat.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

theorem fee_market_eval (payload : List Byte) (hlen : payload.length ≤ 2 ^ 30) (limit : Nat)
    (raw pk : Evm.Defs.StatelessInputSlice) (sender : Vector (BitVec 8) 20) (σ : SailRegs) :
    SailRelates payload (((Evm.Functions.decode_fee_market_tx raw pk sender (whole payload)).run
      (hostOf payload)).run σ) (sailDecode 2 limit payload) := by
  have hx1 : SliceAt (hostOf payload) 0 payload := sliceAt_whole _ payload rfl
  have hn1 : payload.length = payload.length := rfl
  simp only [Evm.Functions.decode_fee_market_tx, Evm.Functions.rlp_decode_gas, bind_pure]
  item payload hx1 hn1 => h1 l1 o1 n1 p1 f1 w1 X2 hX2 hx2 hn2
  item X2 hx2 hn2 => h2 l2 o2 n2 p2 f2 w2 X3 hX3 hx3 hn3
  item X3 hx3 hn3 => h3 l3 o3 n3 p3 f3 w3 X4 hX4 hx4 hn4
  item X4 hx4 hn4 => h4 l4 o4 n4 p4 f4 w4 X5 hX5 hx5 hn5
  item X5 hx5 hn5 => h5 l5 o5 n5 p5 f5 w5 X6 hX6 hx6 hn6
  item X6 hx6 hn6 => h6 l6 o6 n6 p6 f6 w6 X7 hX7 hx7 hn7
  item X7 hx7 hn7 => h7 l7 o7 n7 p7 f7 w7 X8 hX8 hx8 hn8
  item X8 hx8 hn8 => h8 l8 o8 n8 p8 f8 w8 X9 hX9 hx9 hn9
  item X9 hx9 hn9 => h9 l9 o9 n9 p9 f9 w9 X10 hX10 hx10 hn10
  item X10 hx10 hn10 => h10 l10 o10 n10 p10 f10 w10 X11 hX11 hx11 hn11
  item X11 hx11 hn11 => h11 l11 o11 n11 p11 f11 w11 X12 hX12 hx12 hn12
  item X12 hx12 hn12 => h12 l12 o12 n12 p12 f12 w12 X13 hX13 hx13 hn13
  by_cases hend : X13 = []
  rotate_left
  · rw [end_err hn13 hend]; rhs_exit
  rw [end_ok hn13 hend]
  field (word_bind _ _ _ X10 hx10 l10 o10 n10 f10) (sWord X10 l10 o10 n10) => v hv
  efield (access_list_eval _ _ _ X9 hx9 l9 o9 n9 f9) (sAl X9 l9 o9 n9) => al hal
  field (word_bind _ _ _ X6 hx6 l6 o6 n6 f6) (sWord X6 l6 o6 n6) => to hto
  have hspan : (Evm.Functions.tx_sig_span (Field 0 o1 n1 l1)
      (Field (0 + (o1 + n1) + (o2 + n2) + (o3 + n3) + (o4 + n4) + (o5 + n5) + (o6 + n6) +
        (o7 + n7) + (o8 + n8) + (o9 + n9)) o10 n10 l10)).2.1 ≤ 2 ^ 30 := by
    simp only [Evm.Functions.tx_sig_span]; omega
  refine res_split (((Evm.Functions.tx_signing_hash .FeeMarketTx (Evm.Functions.tx_sig_span
      (Field 0 o1 n1 l1)
      (Field (0 + (o1 + n1) + (o2 + n2) + (o3 + n3) + (o4 + n4) + (o5 + n5) + (o6 + n6) +
        (o7 + n7) + (o8 + n8) + (o9 + n9)) o10 n10 l10)) v).run (hostOf payload)).run σ)
    (fun hh hs' σ' hsg => ?_) (fun e σ' hsg => ?_)
  rotate_left
  · rw [sign_err hsg]; exact relates_error _ _ _ _ (tame_error hspan hsg)
  rw [sign_ok hsg]
  have hin := tame_input hspan hsg
  field (u256_bind _ _ _ X2 (hx2.of_input hin) l2 o2 n2 f2 p2 w2) (sU256 X2 l2 o2 n2) => nonce hn
  field (u64_bind _ _ _ payload (hx1.of_input hin) l1 o1 n1 f1 p1 w1) (sU64 payload l1 o1 n1)
    => chain hc
  field (u64_bind _ _ _ X5 (hx5.of_input hin) l5 o5 n5 f5 p5 w5) (sU64 X5 l5 o5 n5) => gas hg
  field (u256_bind _ _ _ X7 (hx7.of_input hin) l7 o7 n7 f7 p7 w7) (sU256 X7 l7 o7 n7) => val hval
  have hd : n8 ≤ 2 ^ 30 := by omega
  rw [span_ok hd]
  field (u256_bind _ _ _ X4 (hx4.of_input hin) l4 o4 n4 f4 p4 w4) (sU256 X4 l4 o4 n4) => mf hmf
  field (u256_bind _ _ _ X3 (hx3.of_input hin) l3 o3 n3 f3 p3 w3) (sU256 X3 l3 o3 n3) => mp hmp
  field (u256_bind _ _ _ X11 (hx11.of_input hin) l11 o11 n11 f11 p11 w11)
    (sU256 X11 l11 o11 n11) => r hr
  field (u256_bind _ _ _ X12 (hx12.of_input hin) l12 o12 n12 f12 p12 w12)
    (sU256 X12 l12 o12 n12) => s hs
  rw [run_pure]
  simp only [SailRelates]
  refine ⟨⟨2, nonce, chain, gas, n6 == 0, to, val, (X8.drop o8).take n8, al, mf, 0, mp, 0, 0, v,
    r, s⟩, ?_, ?_⟩
  · simp [-List.drop_drop, sailDecode, skip, Fn.DTF.fieldCount, sailBody, sailHead, sTo, sData,
      bind_assoc, fld_bind_eq, map_fld_bind_eq, map_fld_eq, pure_bind_app, *]
  have hdat := data_shows hx8 f8
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdat.1, hdat.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

theorem blob_eval (payload : List Byte) (hlen : payload.length ≤ 2 ^ 30) (limit : Nat)
    (raw pk : Evm.Defs.StatelessInputSlice) (sender : Vector (BitVec 8) 20) (σ : SailRegs) :
    SailRelates payload (((Evm.Functions.decode_blob_tx raw pk limit sender (whole payload)).run
      (hostOf payload)).run σ) (sailDecode 3 limit payload) := by
  have hx1 : SliceAt (hostOf payload) 0 payload := sliceAt_whole _ payload rfl
  have hn1 : payload.length = payload.length := rfl
  simp only [Evm.Functions.decode_blob_tx, Evm.Functions.rlp_decode_gas, bind_pure]
  item payload hx1 hn1 => h1 l1 o1 n1 p1 f1 w1 X2 hX2 hx2 hn2
  item X2 hx2 hn2 => h2 l2 o2 n2 p2 f2 w2 X3 hX3 hx3 hn3
  item X3 hx3 hn3 => h3 l3 o3 n3 p3 f3 w3 X4 hX4 hx4 hn4
  item X4 hx4 hn4 => h4 l4 o4 n4 p4 f4 w4 X5 hX5 hx5 hn5
  item X5 hx5 hn5 => h5 l5 o5 n5 p5 f5 w5 X6 hX6 hx6 hn6
  item X6 hx6 hn6 => h6 l6 o6 n6 p6 f6 w6 X7 hX7 hx7 hn7
  item X7 hx7 hn7 => h7 l7 o7 n7 p7 f7 w7 X8 hX8 hx8 hn8
  item X8 hx8 hn8 => h8 l8 o8 n8 p8 f8 w8 X9 hX9 hx9 hn9
  item X9 hx9 hn9 => h9 l9 o9 n9 p9 f9 w9 X10 hX10 hx10 hn10
  item X10 hx10 hn10 => h10 l10 o10 n10 p10 f10 w10 X11 hX11 hx11 hn11
  item X11 hx11 hn11 => h11 l11 o11 n11 p11 f11 w11 X12 hX12 hx12 hn12
  item X12 hx12 hn12 => h12 l12 o12 n12 p12 f12 w12 X13 hX13 hx13 hn13
  item X13 hx13 hn13 => h13 l13 o13 n13 p13 f13 w13 X14 hX14 hx14 hn14
  item X14 hx14 hn14 => h14 l14 o14 n14 p14 f14 w14 X15 hX15 hx15 hn15
  by_cases hend : X15 = []
  rotate_left
  · rw [end_err hn15 hend]; rhs_exit
  rw [end_ok hn15 hend]
  field (word_bind _ _ _ X12 hx12 l12 o12 n12 f12) (sWord X12 l12 o12 n12) => v hv
  efield (access_list_eval _ _ _ X9 hx9 l9 o9 n9 f9) (sAl X9 l9 o9 n9) => al hal
  efield (blobs_eval _ _ limit _ X11 hx11 l11 o11 n11 f11) (sBlobs limit X11 l11 o11 n11)
    => bc hbc
  field (word_bind _ _ _ X6 hx6 l6 o6 n6 f6) (sWord X6 l6 o6 n6) => to hto
  have hspan : (Evm.Functions.tx_sig_span (Field 0 o1 n1 l1)
      (Field (0 + (o1 + n1) + (o2 + n2) + (o3 + n3) + (o4 + n4) + (o5 + n5) + (o6 + n6) +
        (o7 + n7) + (o8 + n8) + (o9 + n9) + (o10 + n10) + (o11 + n11)) o12 n12 l12)).2.1 ≤
        2 ^ 30 := by
    simp only [Evm.Functions.tx_sig_span]; omega
  refine res_split (((Evm.Functions.tx_signing_hash .BlobTx (Evm.Functions.tx_sig_span
      (Field 0 o1 n1 l1)
      (Field (0 + (o1 + n1) + (o2 + n2) + (o3 + n3) + (o4 + n4) + (o5 + n5) + (o6 + n6) +
        (o7 + n7) + (o8 + n8) + (o9 + n9) + (o10 + n10) + (o11 + n11)) o12 n12 l12)) v).run
      (hostOf payload)).run σ)
    (fun hh hs' σ' hsg => ?_) (fun e σ' hsg => ?_)
  rotate_left
  · rw [sign_err hsg]; exact relates_error _ _ _ _ (tame_error hspan hsg)
  rw [sign_ok hsg]
  have hin := tame_input hspan hsg
  field (u256_bind _ _ _ X2 (hx2.of_input hin) l2 o2 n2 f2 p2 w2) (sU256 X2 l2 o2 n2) => nonce hn
  field (u64_bind _ _ _ payload (hx1.of_input hin) l1 o1 n1 f1 p1 w1) (sU64 payload l1 o1 n1)
    => chain hc
  field (u64_bind _ _ _ X5 (hx5.of_input hin) l5 o5 n5 f5 p5 w5) (sU64 X5 l5 o5 n5) => gas hg
  field (u256_bind _ _ _ X7 (hx7.of_input hin) l7 o7 n7 f7 p7 w7) (sU256 X7 l7 o7 n7) => val hval
  have hd : n8 ≤ 2 ^ 30 := by omega
  rw [span_ok hd]
  field (u256_bind _ _ _ X4 (hx4.of_input hin) l4 o4 n4 f4 p4 w4) (sU256 X4 l4 o4 n4) => mf hmf
  field (u256_bind _ _ _ X10 (hx10.of_input hin) l10 o10 n10 f10 p10 w10)
    (sU256 X10 l10 o10 n10) => mbf hmbf
  field (u256_bind _ _ _ X3 (hx3.of_input hin) l3 o3 n3 f3 p3 w3) (sU256 X3 l3 o3 n3) => mp hmp
  field (u256_bind _ _ _ X13 (hx13.of_input hin) l13 o13 n13 f13 p13 w13)
    (sU256 X13 l13 o13 n13) => r hr
  field (u256_bind _ _ _ X14 (hx14.of_input hin) l14 o14 n14 f14 p14 w14)
    (sU256 X14 l14 o14 n14) => s hs
  rw [run_pure]
  simp only [SailRelates]
  refine ⟨⟨3, nonce, chain, gas, n6 == 0, to, val, (X8.drop o8).take n8, al, mf, mbf, mp, 0, bc,
    v, r, s⟩, ?_, ?_⟩
  · simp [-List.drop_drop, sailDecode, skip, Fn.DTF.fieldCount, sailBody, sailHead, sTo, sData,
      bind_assoc, fld_bind_eq, map_fld_bind_eq, map_fld_eq, pure_bind_app, *]
  have hdat := data_shows hx8 f8
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdat.1, hdat.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

theorem set_code_eval (payload : List Byte) (hlen : payload.length ≤ 2 ^ 30) (limit : Nat)
    (raw pk : Evm.Defs.StatelessInputSlice) (sender : Vector (BitVec 8) 20) (σ : SailRegs) :
    SailRelates payload (((Evm.Functions.decode_set_code_tx raw pk sender (whole payload)).run
      (hostOf payload)).run σ) (sailDecode 4 limit payload) := by
  have hx1 : SliceAt (hostOf payload) 0 payload := sliceAt_whole _ payload rfl
  have hn1 : payload.length = payload.length := rfl
  simp only [Evm.Functions.decode_set_code_tx, Evm.Functions.rlp_decode_gas, bind_pure]
  item payload hx1 hn1 => h1 l1 o1 n1 p1 f1 w1 X2 hX2 hx2 hn2
  item X2 hx2 hn2 => h2 l2 o2 n2 p2 f2 w2 X3 hX3 hx3 hn3
  item X3 hx3 hn3 => h3 l3 o3 n3 p3 f3 w3 X4 hX4 hx4 hn4
  item X4 hx4 hn4 => h4 l4 o4 n4 p4 f4 w4 X5 hX5 hx5 hn5
  item X5 hx5 hn5 => h5 l5 o5 n5 p5 f5 w5 X6 hX6 hx6 hn6
  item X6 hx6 hn6 => h6 l6 o6 n6 p6 f6 w6 X7 hX7 hx7 hn7
  item X7 hx7 hn7 => h7 l7 o7 n7 p7 f7 w7 X8 hX8 hx8 hn8
  item X8 hx8 hn8 => h8 l8 o8 n8 p8 f8 w8 X9 hX9 hx9 hn9
  item X9 hx9 hn9 => h9 l9 o9 n9 p9 f9 w9 X10 hX10 hx10 hn10
  item X10 hx10 hn10 => h10 l10 o10 n10 p10 f10 w10 X11 hX11 hx11 hn11
  item X11 hx11 hn11 => h11 l11 o11 n11 p11 f11 w11 X12 hX12 hx12 hn12
  item X12 hx12 hn12 => h12 l12 o12 n12 p12 f12 w12 X13 hX13 hx13 hn13
  item X13 hx13 hn13 => h13 l13 o13 n13 p13 f13 w13 X14 hX14 hx14 hn14
  by_cases hend : X14 = []
  rotate_left
  · rw [end_err hn14 hend]; rhs_exit
  rw [end_ok hn14 hend]
  field (word_bind _ _ _ X11 hx11 l11 o11 n11 f11) (sWord X11 l11 o11 n11) => v hv
  efield (access_list_eval _ _ _ X9 hx9 l9 o9 n9 f9) (sAl X9 l9 o9 n9) => al hal
  efield (auths_eval _ _ _ X10 hx10 l10 o10 n10 f10) (sAuths X10 l10 o10 n10) => ac hac
  field (u64_bind _ _ _ X2 hx2 l2 o2 n2 f2 p2 w2) (sU64 X2 l2 o2 n2) => nonce hn
  field (word_bind _ _ _ X6 hx6 l6 o6 n6 f6) (sWord X6 l6 o6 n6) => to hto
  have hspan : (Evm.Functions.tx_sig_span (Field 0 o1 n1 l1)
      (Field (0 + (o1 + n1) + (o2 + n2) + (o3 + n3) + (o4 + n4) + (o5 + n5) + (o6 + n6) +
        (o7 + n7) + (o8 + n8) + (o9 + n9) + (o10 + n10)) o11 n11 l11)).2.1 ≤ 2 ^ 30 := by
    simp only [Evm.Functions.tx_sig_span]; omega
  refine res_split (((Evm.Functions.tx_signing_hash .SetCodeTx (Evm.Functions.tx_sig_span
      (Field 0 o1 n1 l1)
      (Field (0 + (o1 + n1) + (o2 + n2) + (o3 + n3) + (o4 + n4) + (o5 + n5) + (o6 + n6) +
        (o7 + n7) + (o8 + n8) + (o9 + n9) + (o10 + n10)) o11 n11 l11)) v).run
      (hostOf payload)).run σ)
    (fun hh hs' σ' hsg => ?_) (fun e σ' hsg => ?_)
  rotate_left
  · rw [sign_err hsg]; exact relates_error _ _ _ _ (tame_error hspan hsg)
  rw [sign_ok hsg]
  have hin := tame_input hspan hsg
  field (u64_bind _ _ _ payload (hx1.of_input hin) l1 o1 n1 f1 p1 w1) (sU64 payload l1 o1 n1)
    => chain hc
  field (u64_bind _ _ _ X5 (hx5.of_input hin) l5 o5 n5 f5 p5 w5) (sU64 X5 l5 o5 n5) => gas hg
  field (u256_bind _ _ _ X7 (hx7.of_input hin) l7 o7 n7 f7 p7 w7) (sU256 X7 l7 o7 n7) => val hval
  have hd : n8 ≤ 2 ^ 30 := by omega
  rw [span_ok hd]
  field (u256_bind _ _ _ X4 (hx4.of_input hin) l4 o4 n4 f4 p4 w4) (sU256 X4 l4 o4 n4) => mf hmf
  field (u256_bind _ _ _ X3 (hx3.of_input hin) l3 o3 n3 f3 p3 w3) (sU256 X3 l3 o3 n3) => mp hmp
  field (u256_bind _ _ _ X12 (hx12.of_input hin) l12 o12 n12 f12 p12 w12)
    (sU256 X12 l12 o12 n12) => r hr
  field (u256_bind _ _ _ X13 (hx13.of_input hin) l13 o13 n13 f13 p13 w13)
    (sU256 X13 l13 o13 n13) => s hs
  rw [run_pure]
  simp only [SailRelates]
  refine ⟨⟨4, nonce, chain, gas, n6 == 0, to, val, (X8.drop o8).take n8, al, mf, 0, mp, ac, 0,
    v, r, s⟩, ?_, ?_⟩
  · simp [-List.drop_drop, sailDecode, skip, Fn.DTF.fieldCount, sailBody, sailHead, sTo, sData,
      bind_assoc, fld_bind_eq, map_fld_bind_eq, map_fld_eq, pure_bind_app, *]
  have hdat := data_shows hx8 f8
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdat.1, hdat.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

end ZesuExec.Compliance
