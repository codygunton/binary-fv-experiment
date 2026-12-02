import ZesuExec.Fn.DTF.HashStore

/-!
# DTF: tools for the `txAuthList` loop (programme plan S7 step 4)

The authorization list (arm 4's item 9) is read tuple by tuple from the list cursor `S-0x300`/
`S-0x308`; each tuple's fields from the field cursor `s6`/`s7` (`AuthTup`, `Cuts.lean`). Here:
header fit of a tuple (`auth_fits`, from `Fits`), a return site's call machine (`ret_parts`), a
`decodeItem` outcome on a payload slice (`f2_post_cur`), a field's consumed length
(`field_consumed`), and keeping the list cursor and buffer (`authOut_mono`, `authBuf_mono`).
-/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

variable {img : Image}

/-! ## Header fit of the list's items -/

/-- The payload of the list item after `k` items has `inner` (`Fits`'s `ItemsFit`). -/
theorem inner_at {inner : List Byte → Prop} : ∀ {k n : Nat} {b : List Byte} {c : Nat},
    ItemsFit inner n b → skip k b = some c → k < n → ∀ {h p : Nat},
    F2.decode (b.drop c) = .success true h p → inner (TX.itemPayload (b.drop c) h p)
  | 0, _ + 1, b, c, hf, hs, _, h, p, hd => by
    simp only [skip, Option.some.injEq] at hs; subst hs
    simp only [List.drop_zero] at hd ⊢
    simp only [ItemsFit, hd] at hf
    exact hf.2.1 trivial
  | k + 1, n + 1, b, c, hf, hs, hk, h, p, hd => by
    simp only [skip] at hs
    split at hs
    · next l h0 p0 hd0 =>
      obtain ⟨c', h', rfl⟩ := Option.map_eq_some_iff.mp hs
      simp only [ItemsFit, hd0] at hf
      have := inner_at hf.2.2 h' (by omega) (h := h) (p := p)
        (by rwa [TX.itemRest, List.drop_drop])
      rwa [TX.itemRest, List.drop_drop] at this
    · cases hs
  | _, 0, _, _, _, _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)

/-- Arm 4 at a cut only arm 4 reaches. -/
theorem arm4 {σ : Sig} {arms : List Nat} (h : ArmOk σ arms) (ha : arms = [4]) : σ.t = 4 := by
  rcases h with h | h
  · rw [ha] at h; cases h
  · rw [ha] at h; simpa using h

/-- The `n + 1`-th tuple's header fits (`Fits`: the items of a top-level list's payload). -/
theorem auth_fits {σ : Sig} (hpre : PreAt img σ.A σ.g σ.m) (h4 : σ.t = 4) {c h p n j : Nat}
    (hl : AuthList σ c h p) (hsk : skip n (TX.itemPayload (σ.payload.drop c) h p) = some j)
    (hn : n < p) (hp : p ≤ (σ.payload.drop (c + h)).length) :
    TX.HeaderFits ((σ.payload.drop (c + h + j)).take (p - j)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := hpre
  have hf := hd.2
  unfold Fits at hf
  rw [show (σ.m.reg 12).toNat = 4 from h4] at hf
  have hi := inner_at hf hl.1 (by decide) hl.2
  have hlen : (TX.itemPayload (σ.payload.drop c) h p).length = p := by
    simp only [TX.itemPayload, List.length_take, List.length_drop] at hp ⊢
    omega
  rw [hlen] at hi
  have := fits_at hi hsk hn
  rwa [itemPayload_drop] at this

/-- Field `f` of the `n + 1`-th tuple (payload `tupPay`) fits (`Fits`: the items of a tuple). -/
theorem field_fits {σ : Sig} (hpre : PreAt img σ.A σ.g σ.m) (h4 : σ.t = 4) {c h p n j ht pt f q : Nat}
    (hl : AuthList σ c h p) (hsk : skip n (TX.itemPayload (σ.payload.drop c) h p) = some j)
    (hn : n < p) (hp : p ≤ (σ.payload.drop (c + h)).length)
    (hd : F2.decode ((σ.payload.drop (c + h + j)).take (p - j)) = .success true ht pt)
    (hpt : ht + pt ≤ p - j) (hf : skip f (tupPay σ c h p j ht pt) = some q) (hfq : f < pt) :
    TX.HeaderFits ((tupPay σ c h p j ht pt).drop q) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hdom, -⟩ := hpre
  have hfit := hdom.2
  unfold Fits at hfit
  rw [show (σ.m.reg 12).toNat = 4 from h4] at hfit
  have hi := inner_at hfit hl.1 (by decide) hl.2
  have hlen : (TX.itemPayload (σ.payload.drop c) h p).length = p := by
    simp only [TX.itemPayload, List.length_take, List.length_drop] at hp ⊢
    omega
  rw [hlen] at hi
  have hi2 := inner_at hi hsk hn (by rwa [itemPayload_drop])
  rw [itemPayload_drop] at hi2
  have hlt : (tupPay σ c h p j ht pt).length = pt := by
    have hj := skip_le hsk
    simp only [TX.itemPayload, List.length_take, List.length_drop] at hj hp
    simp only [tupPay, TX.itemPayload, List.length_take, List.length_drop]
    omega
  exact fits_at (n := (tupPay σ c h p j ht pt).length) hi2 hf (by rw [hlt]; exact hfq)

/-! ## Return sites -/

/-- The call machine and the callee's `Post` at the return site `table[i]!` (a return site only). -/
theorem ret_parts {σ : Sig} {m : Machine} {i : Nat} (hne : (table[i]!).pc ≠ entry)
    (hpl : (table[i]!).plain = false) (hA : (mkCut (table[i]!)).A σ m) :
    ∃ mc x, SiteA (siteAt i) (table[i]!).pc σ x mc ∧
      (calleeOf (siteAt i).kind).Post σ x mc m := by
  simp only [mkCut, if_neg hne, ACut] at hA
  rcases hA with ⟨h, -⟩ | ⟨s, hs, mc, x, hsite, hpost⟩
  · rw [hpl] at h; cases h
  have hs' : s = siteAt i := by
    show s = ((table[i]!).site).getD default; rw [hs]; rfl
  subst hs'
  exact ⟨mc, x, hsite, hpost⟩

/-- The return site `table[i]!`'s call site is `siteAt i`. -/
theorem ret_site {σ : Sig} {m : Machine} {i : Nat} (hne : (table[i]!).pc ≠ entry)
    (hpl : (table[i]!).plain = false) (hA : (mkCut (table[i]!)).A σ m) :
    (table[i]!).site = some (siteAt i) := by
  simp only [mkCut, if_neg hne, ACut] at hA
  rcases hA with ⟨h, -⟩ | ⟨s, hs, -⟩
  · rw [hpl] at h; cases h
  have hs' : s = siteAt i := by
    show s = ((table[i]!).site).getD default; rw [hs]; rfl
  rw [hs, hs']

/-- `srcHeap_ret` at the return site `table[i]!` (`ret_parts`). -/
theorem srcHeap_at {i : Nat} {σ : Sig} {x : Idx} {mc m : Machine}
    (hpl : (table[i]!).plain = false) (hsite' : (table[i]!).site = some (siteAt i))
    (hk : (siteAt i).kind.SiteFine (siteAt i) = true)
    (hnp : (siteAt i).kind ≠ .memcpy ∨ (siteBufs (table[i]!).pc).all (fun b => !b.v.isCp) = true)
    (hsite : SiteA (siteAt i) (table[i]!).pc σ x mc)
    (hpost : (calleeOf (siteAt i).kind).Post σ x mc m)
    {L Xo Xl : List (Word × Nat)} (hlive : Live σ mc L (Xo ++ Xl))
    (hix : IdxX (siteAt i).kind x mc L Xl) (hb : BufsOk σ mc Xo (siteBufs (table[i]!).pc)) :
    SrcHeap (table[i]!) σ m Xo :=
  srcHeap_ret hsite' hpl hk hnp hsite hpost hlive hix hb

/-- `decodeItem`'s outcome at `fr + ko` on `n` payload bytes from `inp + c`. -/
theorem f2_post_cur {σ : Sig} {mc m : Machine} (hc : Common σ mc) (hq : F2.Post mc m) {ko c n : Nat}
    (hout : mc.reg 10 = σ.fr + w ko) (hko : ko + 40 ≤ frameBytes) (hin : mc.reg 11 = σ.inp + w c)
    (hn : mc.reg 12 = w n) (hcn : c + n ≤ σ.len) :
    ∃ before, BytesAt m (σ.fr + w ko)
      (F2.result40 (σ.inp + w c) ((σ.payload.drop c).take n) before) := by
  have hpre := hc.2.1
  have hav := hc.avail
  have hlen := payload_len hpre
  obtain ⟨before, hbl, hbb⟩ := bytes_of_present (m := mc) (a := mc.reg 10) (n := 40)
    fun i hi => by
      rw [hout, show σ.fr + w ko + BitVec.ofNat 64 i = σ.fr + BitVec.ofNat 64 (ko + i) by
        simp only [w]; rw [add_add_ofNat]]
      exact stack_present hav (by omega)
  have hin' : BytesAt mc (mc.reg 11) ((σ.payload.drop c).take n) := by
    rw [hin]; exact bytesAt_take (input_bytes hav (by omega)) _
  have hl12 : (mc.reg 12).toNat = n := by
    have : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
    rw [hn]; simp only [w, BitVec.toNat_ofNat]; omega
  have hres := hq.2.2 _ before hin'
    (by rw [hl12]; simp only [List.length_take, List.length_drop, hlen]; omega) hbb hbl
  rw [hout, hin] at hres
  exact ⟨before, hres⟩

/-! ## Field items -/

/-- A one-byte item has no header. -/
theorem decode_h0 {b : List Byte} {l : Bool} {p : Nat} (hd : F2.decode b = .success l 0 p) :
    p = 1 := by
  cases b with
  | nil => simp [F2.decode] at hd
  | cons pre rest =>
    simp only [F2.decode, F2.checkedPayload] at hd
    repeat' split at hd
    all_goals (try simp only [F2.Item.success.injEq, reduceCtorEq] at hd)
    all_goals (try (obtain ⟨-, hh, hp⟩ := hd))
    all_goals first | omega | simp_all

/-- A field item of at most 32 payload bytes: its consumed length does not wrap and is positive. -/
theorem field_consumed {b : List Byte} {l : Bool} {h p : Nat} (hd : F2.decode b = .success l h p)
    (hp : p % 2 ^ 64 ≤ 32) :
    (h + p) % 2 ^ 64 = h + p % 2 ^ 64 ∧ 1 ≤ h + p % 2 ^ 64 ∧ h + p % 2 ^ 64 ≤ b.length := by
  obtain ⟨hh9, -⟩ := decode_hdr hd
  have hc := decode_consumed_le hd
  unfold TX.itemConsumed at hc
  have e : (h + p) % 2 ^ 64 = h + p % 2 ^ 64 := by omega
  refine ⟨e, ?_, by omega⟩
  rcases Nat.eq_zero_or_pos h with h0 | h0
  · subst h0; have := decode_h0 hd; subst this; decide
  · omega

/-! ## The tuples' checks: `auth`'s walk -/

theorem tupOk_zero (tp : List Byte) : TupOk tp 0 := fun _ hi => absurd hi (Nat.not_lt_zero _)

theorem tupOk_mono {tp : List Byte} {f g : Nat} (h : TupOk tp f) (hg : g ≤ f) : TupOk tp g :=
  fun i hi => h i (by omega)

/-- Field `f` at `q` passes its check. -/
theorem tupOk_succ {tp : List Byte} {f q h p : Nat} (hok : TupOk tp f) (hs : skip f tp = some q)
    (hd : F2.decode (tp.drop q) = .success false h p) (hl : tupLen f p) : TupOk tp (f + 1) := by
  intro i hi c hc
  rcases Nat.lt_or_ge i f with hlt | hge
  · exact hok i hlt c hc
  · obtain rfl : i = f := by omega
    rw [hs, Option.some.injEq] at hc
    subst hc
    exact ⟨h, p, hd, hl⟩

theorem authsOk_zero (pl : List Byte) : AuthsOk pl 0 := fun _ hi => absurd hi (Nat.not_lt_zero _)

/-- The tuple at `j` after `n` tuples passes. -/
theorem authsOk_succ {pl : List Byte} {n j : Nat} (hok : AuthsOk pl n) (hs : skip n pl = some j)
    (ht : TupleOk (pl.drop j)) : AuthsOk pl (n + 1) := by
  intro i hi c hc
  rcases Nat.lt_or_ge i n with hlt | hge
  · exact hok i hlt c hc
  · obtain rfl : i = n := by omega
    rw [hs, Option.some.injEq] at hc
    subst hc
    exact ht

/-- The tuple payload after `q` bytes is the payload slice from the field cursor. -/
theorem tupPay_drop {σ : Sig} {c h p j ht pt : Nat} (hle : ht + pt ≤ p - j) (q : Nat) :
    (tupPay σ c h p j ht pt).drop q = (σ.payload.drop (c + h + j + ht + q)).take (pt - q) := by
  simp only [tupPay, TX.itemPayload, List.drop_take, List.take_take, List.drop_drop]
  rw [Nat.min_eq_left (by omega)]

/-- The `n + 1`-th tuple, a list with its six fields checked, passes. -/
theorem tupleOk_of {σ : Sig} {c h p j ht pt : Nat}
    (hd : F2.decode ((σ.payload.drop (c + h + j)).take (p - j)) = .success true ht pt)
    (h6 : 6 ≤ pt) (hok : TupOk (tupPay σ c h p j ht pt) 6) :
    TupleOk ((TX.itemPayload (σ.payload.drop c) h p).drop j) := by
  rw [itemPayload_drop]
  exact ⟨ht, pt, hd, h6, hok⟩

/-- A tuple whose six fields fit and pass their checks: `auth` reads it. -/
theorem auth_run {b : List Byte} {ht pt : Nat} (hfb : TX.HeaderFits b)
    (hd : F2.decode b = .success true ht pt) (h6 : 6 ≤ pt)
    (hin : ItemsFit (fun _ => True) (TX.itemPayload b ht pt).length (TX.itemPayload b ht pt))
    (hok : TupOk (TX.itemPayload b ht pt) 6) :
    ∃ t, auth.run b = some (t, TX.itemRest b ht pt) := by
  have hlen := payload_length hfb hd
  have hck : ChecksL [.le 32, .str, .le 8, .le 8, .le 32, .le 32] (TX.itemPayload b ht pt) := by
    refine checksL_of (fun i hi c hs => fits_at hin hs (by
      simp only [List.length_cons, List.length_nil] at hi; omega)) (fun i hi c hs ch hch => ?_)
    simp only [List.length_cons, List.length_nil] at hi
    obtain ⟨h, p, hd', hl⟩ := hok i (by omega) c hs
    obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
      omega
    all_goals
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hch
      subst hch
      simp [tupLen] at hl
    all_goals first | exact ⟨h, p, hd', by omega⟩ | exact ⟨h, p, hd'⟩
  obtain ⟨f0, k0, c1⟩ := checksL_cons hck
  obtain ⟨f1, k1, c2⟩ := checksL_cons c1
  obtain ⟨f2, k2, c3⟩ := checksL_cons c2
  obtain ⟨f3, k3, c4⟩ := checksL_cons c3
  obtain ⟨f4, k4, c5⟩ := checksL_cons c4
  obtain ⟨f5, k5, -⟩ := checksL_cons c5
  have h20 : (payOf (restOf (TX.itemPayload b ht pt))).length = 20 := by
    obtain ⟨l0, h0, p0, hd0⟩ := chk_decodes k0
    have hs1 : skip 1 (TX.itemPayload b ht pt) = some (TX.itemConsumed h0 p0) := by
      have := skip_snoc (k := 0) (b := TX.itemPayload b ht pt) rfl (by simpa using hd0)
      simpa using this
    obtain ⟨h, p, hd1, hl1⟩ := hok 1 (by decide) _ hs1
    simp only [tupLen, if_true] at hl1
    subst hl1
    have hr : restOf (TX.itemPayload b ht pt) =
        (TX.itemPayload b ht pt).drop (TX.itemConsumed h0 p0) := by
      rw [restOf, hdOf_eq hd0]; rfl
    rw [hr] at f1 ⊢
    rw [payOf, hdOf_eq hd1]
    exact payload_length f1 hd1
  have e0 := stepV_u256 _ f0 k0
  have e1 := stepV_bytesView _ f1 k1
  have e2 := stepV_u64 _ f2 k2
  have e3 := stepV_u64 _ f3 k3
  have e4 := stepV_u256 _ f4 k4
  have e5 := stepV_u256 _ f5 k5
  simp only [auth, listPayload, StateT.run_bind, item_run hd, Option.bind_eq_bind,
    Option.bind_some, if_true]
  simp only [StateT.run] at e0 e1 e2 e3 e4 e5
  have hb : ∀ {α β : Type} (x : P α) (f : α → P β) (s : List Byte),
      (x >>= f) s = (x s).bind (fun p => f p.1 p.2) := fun _ _ _ => rfl
  have hp : ∀ {α : Type} (a : α) (s : List Byte), (pure a : P α) s = some (a, s) :=
    fun _ _ => rfl
  simp only [Option.bind_some, StateT.run, hb, hp, e0, e1, e2, e3, e4, e5, h20, ne_eq,
    not_true_eq_false, if_false]
  exact ⟨_, rfl⟩

/-- The walk over `n` tuples `auth` accepts that fill `b` succeeds (the tuples' fields fit). -/
theorem walk_auth : ∀ (n : Nat) (b : List Byte) (fuel : Nat), n ≤ fuel →
    (∀ i < n, ∀ c, skip i b = some c → TX.HeaderFits (b.drop c) ∧ ∀ ht pt,
      F2.decode (b.drop c) = .success true ht pt →
      ItemsFit (fun _ => True) (TX.itemPayload (b.drop c) ht pt).length
        (TX.itemPayload (b.drop c) ht pt)) →
    AuthsOk b n → skip n b = some b.length → ∃ ts, walkList auth fuel b = some ts
  | 0, b, fuel, _, _, _, hs => by
    simp only [skip, Option.some.injEq] at hs
    rw [List.eq_nil_of_length_eq_zero hs.symm]
    exact ⟨[], walkList_nil _ _⟩
  | n + 1, b, fuel, hn, hfit, hok, hs => by
    obtain ⟨ht, pt, hd, h6, htok⟩ := hok 0 (by omega) 0 rfl
    obtain ⟨hf, hin⟩ := hfit 0 (by omega) 0 rfl
    simp only [List.drop_zero] at hd htok hf hin
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    cases b with
    | nil => simp [F2.decode] at hd
    | cons x xs =>
    obtain ⟨t, hrun⟩ := auth_run hf hd h6 (hin ht pt hd) htok
    have hsk : ∀ i c, skip i (TX.itemRest (x :: xs) ht pt) = some c →
        skip (i + 1) (x :: xs) = some (TX.itemConsumed ht pt + c) := by
      intro i c hc
      simp only [skip, hd]; rw [← TX.itemRest, hc]; rfl
    have hdrop : ∀ c, (TX.itemRest (x :: xs) ht pt).drop c =
        (x :: xs).drop (TX.itemConsumed ht pt + c) := by
      intro c; rw [TX.itemRest, List.drop_drop]
    have hs' : skip n (TX.itemRest (x :: xs) ht pt) =
        some (TX.itemRest (x :: xs) ht pt).length := by
      simp only [skip, hd] at hs
      obtain ⟨c', h', hc'⟩ := Option.map_eq_some_iff.mp hs
      rw [← TX.itemRest] at h'
      rw [h']
      simp only [TX.itemRest, List.length_drop]
      congr 1; omega
    obtain ⟨ts, hw⟩ := walk_auth n _ f (by omega)
      (fun i hi c hc => by rw [hdrop]; exact hfit (i + 1) (by omega) _ (hsk i c hc))
      (fun i hi c hc => by rw [hdrop]; exact hok (i + 1) (by omega) _ (hsk i c hc)) hs'
    refine ⟨t :: ts, ?_⟩
    simp only [walkList]
    rw [show auth (x :: xs) = auth.run (x :: xs) from rfl, hrun]
    simp only [hw, Option.map_some]

/-- The authorization list's walk succeeds once its `n` tuples passed and fill its payload. -/
theorem auth_walk_ok {σ : Sig} (hpre : PreAt img σ.A σ.g σ.m) (h4 : σ.t = 4) {c h p n : Nat}
    (hl : AuthList σ c h p) (hs : skip n (TX.itemPayload (σ.payload.drop c) h p) = some p)
    (hn : n ≤ p) (hok : AuthsOk (TX.itemPayload (σ.payload.drop c) h p) n) :
    ∃ ts, walkList auth (TX.itemPayload (σ.payload.drop c) h p).length
      (TX.itemPayload (σ.payload.drop c) h p) = some ts := by
  obtain ⟨hs9, hd⟩ := hl
  have hfits := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
  have h4' : (σ.m.reg 12).toNat = 4 := h4
  have hf := fits_at hfits hs9 (by rw [h4']; decide)
  have hlen := payload_length hf hd
  have hin := fits_inner hfits hs9 (by rw [h4']; decide) hd
  refine walk_auth n _ _ (by rw [hlen]; exact hn) (fun i hi c' hc => ⟨?_, fun ht pt hd' => ?_⟩)
    hok (by rw [hlen]; exact hs)
  · exact fits_at hin hc (by rw [hlen]; omega)
  · exact fits_inner hin hc (by rw [hlen]; omega) hd'

/-- Call-site entries that are all the tuple walk of item 9 hold once the walk succeeds. -/
theorem awalk_fields {σ : Sig} {m : Machine} {fs : List Field}
    (hv : ∀ f ∈ fs, f.v = .awalk 9) {c h p : Nat} (hl : AuthList σ c h p)
    (hw : ∃ ts, walkList auth (TX.itemPayload (σ.payload.drop c) h p).length
      (TX.itemPayload (σ.payload.drop c) h p) = some ts) : FieldsOk σ m fs := by
  intro f hf _
  rw [hv f hf]
  intro c' hs' l' h' p' hd'
  obtain ⟨hs9, hd⟩ := hl
  simp only [FieldVal.k] at hs'
  rw [hs9, Option.some.injEq] at hs'
  subst hs'
  rw [hd] at hd'
  cases hd'
  exact hw

/-- The entries `!(f.v != .awalk 9)` selects are the tuple walk. -/
theorem awalk_sel {fs : List Field} :
    ∀ f ∈ fs.filter (fun f => !(f.v != .awalk 9)), f.v = .awalk 9 := fun f hf => by
  simpa using (List.mem_filter.mp hf).2

/-! ## The tuples' values: `auth`'s result (`auth_val`), the walk's tuples (`walk_get`) -/

theorem tupFld_of {tp : List Byte} {i q : Nat} {l : Bool} {h p : Nat} (hs : skip i tp = some q)
    (hd : F2.decode (tp.drop q) = .success l h p) :
    tupFld tp i = (q + h, TX.itemPayload (tp.drop q) h p) := by
  simp only [tupFld, hs, hd]

theorem tupFld_zero {tp : List Byte} {l : Bool} {h p : Nat} (hd : F2.decode tp = .success l h p) :
    (tupFld tp 0).2 = TX.itemPayload tp h p := by
  simp [tupFld, skip, hd]

/-- Field `i + 1` of `tp` is field `i` after `tp`'s first item. -/
theorem tupFld_succ {tp : List Byte} {l : Bool} {h p : Nat} (hd : F2.decode tp = .success l h p)
    (i : Nat) : (tupFld tp (i + 1)).2 = (tupFld (TX.itemRest tp h p) i).2 := by
  unfold tupFld
  simp only [skip, hd, TX.itemRest]
  cases hs : skip i (tp.drop (TX.itemConsumed h p)) with
  | none => rfl
  | some q => simp only [Option.map_some, List.drop_drop, Nat.add_comm]; split <;> rfl

/-- A decoded field's payload byte `jj` is byte `off + jj` of the tuple payload. -/
theorem tupFld_get {tp : List Byte} {i jj : Nat} (hj : jj < (tupFld tp i).2.length) :
    (tupFld tp i).1 + jj < tp.length ∧ (tupFld tp i).2[jj]? = tp[(tupFld tp i).1 + jj]? := by
  cases hs : skip i tp with
  | none => simp [tupFld, hs] at hj
  | some q =>
    cases hd : F2.decode (tp.drop q) with
    | error => simp [tupFld, hs, hd] at hj
    | success l h p =>
      rw [tupFld_of hs hd] at hj ⊢
      simp only [TX.itemPayload, List.length_take, List.length_drop] at hj ⊢
      have h1 : jj < p := Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)
      refine ⟨by omega, ?_⟩
      simp only [List.getElem?_take, h1, if_true, List.getElem?_drop]
      congr 1; omega

/-- Byte `k` of the `n + 1`-th tuple's payload is the payload's byte `c + h + j + ht + k`. -/
theorem tupPay_get {σ : Sig} {c h p j ht pt k : Nat} (hk : k < (tupPay σ c h p j ht pt).length) :
    ∃ hk' : c + h + j + ht + k < σ.payload.length,
      (tupPay σ c h p j ht pt)[k] = σ.payload[c + h + j + ht + k] := by
  simp only [tupPay, TX.itemPayload, List.length_take, List.length_drop] at hk
  refine ⟨by omega, ?_⟩
  simp only [tupPay, TX.itemPayload, List.getElem_take, List.getElem_drop]
  congr 1; omega

theorem item_some {s : List Byte} {v : Bool × List Byte} {s' : List Byte}
    (h : item s = some (v, s')) : ∃ l hh p, F2.decode s = .success l hh p ∧
      v = (l, TX.itemPayload s hh p) ∧ s' = TX.itemRest s hh p := by
  unfold item at h
  split at h
  · next l hh p hd =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨l, hh, p, hd, h.1.symm, h.2.symm⟩
  · cases h

theorem bind_some {α β : Type} {x : P α} {f : α → P β} {s s' : List Byte} {b : β}
    (h : (x >>= f) s = some (b, s')) : ∃ a s1, x s = some (a, s1) ∧ f a s1 = some (b, s') := by
  change (x s).bind (fun p => f p.1 p.2) = some (b, s') at h
  cases hx : x s with
  | none => rw [hx] at h; cases h
  | some r => rw [hx] at h; exact ⟨r.1, r.2, rfl, h⟩

theorem bytesView_some {s b s' : List Byte} (h : bytesView s = some (b, s')) :
    ∃ hh p, F2.decode s = .success false hh p ∧ b = TX.itemPayload s hh p ∧
      s' = TX.itemRest s hh p := by
  obtain ⟨⟨l, pl⟩, s1, hi, hf⟩ := bind_some h
  obtain ⟨l', hh, p, hd, hv, hs1⟩ := item_some hi
  simp only [Prod.mk.injEq] at hv
  obtain ⟨rfl, rfl⟩ := hv
  cases l
  · simp only [Bool.false_eq_true, if_false] at hf
    change some (_, s1) = some (b, s') at hf
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    exact ⟨hh, p, hd, hf.1.symm, hf.2.symm ▸ hs1⟩
  · simp only [if_true] at hf; cases hf

theorem num_some {n : Nat} {s s' : List Byte} {x : Nat}
    (h : ((do let b ← bytesView; if b.length > n then failure else pure (be b)) : P Nat) s =
      some (x, s')) : ∃ b, bytesView s = some (b, s') ∧ x = be b := by
  obtain ⟨b, s1, hb, hf⟩ := bind_some h
  by_cases hn : b.length > n
  · simp only [hn, if_true] at hf; cases hf
  · simp only [hn, if_false] at hf
    change some (be b, s1) = some (x, s') at hf
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    exact ⟨b, hf.2 ▸ hb, hf.1.symm⟩

theorem matchPure_some {α : Type} {o : Option (α × List Byte)} {s s' : List Byte} {t : α}
    (h : (match o with | some (t, _) => (pure t : P α) | none => failure) s = some (t, s')) :
    ∃ rest, o = some (t, rest) ∧ s' = s := by
  cases o with
  | none => cases h
  | some r =>
    obtain ⟨t', rest⟩ := r
    change some (t', s) = some (t, s') at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rest, rfl, rfl⟩

/-- `auth`'s parser of the tuple payload's six fields. -/
def authR : P Auth := do
  let c ← u256
  let a ← bytesView
  if a.length ≠ 20 then failure
  let n ← u64
  let v ← u64
  let rr ← u256
  let ss ← u256
  pure ⟨c, a, n, v, rr, ss⟩

/-- `auth` reads one tuple: a list item whose payload's fields give `tupVal`. -/
theorem auth_val {b b' : List Byte} {t : Auth} (h : auth b = some (t, b')) :
    ∃ ht pt, F2.decode b = .success true ht pt ∧ b' = TX.itemRest b ht pt ∧
      t = tupVal (TX.itemPayload b ht pt) := by
  obtain ⟨ep, s1, hl, hf⟩ := bind_some h
  obtain ⟨⟨l, pl⟩, s2, hi, hl'⟩ := bind_some hl
  obtain ⟨l', ht, pt, hd, hv, hs2⟩ := item_some hi
  simp only [Prod.mk.injEq] at hv
  obtain ⟨rfl, rfl⟩ := hv
  cases l
  · simp only [Bool.false_eq_true, if_false] at hl'; cases hl'
  simp only [if_true] at hl'
  change some (TX.itemPayload b ht pt, s2) = some (ep, s1) at hl'
  simp only [Option.some.injEq, Prod.mk.injEq] at hl'
  obtain ⟨rfl, rfl⟩ := hl'
  refine ⟨ht, pt, hd, ?_⟩
  dsimp only at hf
  have key : ∃ rest, authR (TX.itemPayload b ht pt) = some (t, rest) ∧ b' = s2 := by
    cases hR : authR (TX.itemPayload b ht pt) with
    | none =>
      have hR' := hR
      dsimp only [authR] at hR'
      simp only [hR'] at hf
      cases hf
    | some r =>
      obtain ⟨t', rest⟩ := r
      have hR' := hR
      dsimp only [authR] at hR'
      simp only [hR'] at hf
      change some (t', s2) = some (t, b') at hf
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨rest, rfl, rfl⟩
  obtain ⟨rest, hr, rfl⟩ := key
  refine ⟨hs2, ?_⟩
  generalize TX.itemPayload b ht pt = ep at hr ⊢
  · obtain ⟨c, e0, h0, h1⟩ := bind_some hr
    obtain ⟨b0, hb0, rfl⟩ := num_some h0
    obtain ⟨a, e1, h1', h2⟩ := bind_some h1
    obtain ⟨hh0, p0, hd0, rfl, rfl⟩ := bytesView_some hb0
    obtain ⟨hh1, p1, hd1, rfl, rfl⟩ := bytesView_some h1'
    dsimp only at h2
    by_cases h20 : (TX.itemPayload (TX.itemRest ep hh0 p0) hh1 p1).length ≠ 20
    · rw [if_pos h20] at h2
      obtain ⟨u, e2, h2', -⟩ := bind_some h2
      cases h2'
    rw [if_neg h20] at h2
    obtain ⟨u, e2, h2', h3⟩ := bind_some h2
    change some ((), _) = some (u, e2) at h2'
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h2'
    subst h2'
    obtain ⟨nv, e3, h3', h4⟩ := bind_some h3
    obtain ⟨b3, hb3, rfl⟩ := num_some h3'
    obtain ⟨hh3, p3, hd3, rfl, rfl⟩ := bytesView_some hb3
    obtain ⟨vv, e4, h4', h5⟩ := bind_some h4
    obtain ⟨b4, hb4, rfl⟩ := num_some h4'
    obtain ⟨hh4, p4, hd4, rfl, rfl⟩ := bytesView_some hb4
    obtain ⟨rr, e5, h5', h6⟩ := bind_some h5
    obtain ⟨b5, hb5, rfl⟩ := num_some h5'
    obtain ⟨hh5, p5, hd5, rfl, rfl⟩ := bytesView_some hb5
    obtain ⟨ss, e6, h6', h7⟩ := bind_some h6
    obtain ⟨b6, hb6, rfl⟩ := num_some h6'
    obtain ⟨hh6, p6, hd6, rfl, rfl⟩ := bytesView_some hb6
    change some (_, _) = some (t, rest) at h7
    simp only [Option.some.injEq, Prod.mk.injEq] at h7
    obtain ⟨rfl, -⟩ := h7
    simp only [tupVal, tupFld_zero hd0, tupFld_succ hd0, tupFld_zero hd1, tupFld_succ hd1,
      tupFld_zero hd3, tupFld_succ hd3, tupFld_zero hd4, tupFld_succ hd4, tupFld_zero hd5,
      tupFld_succ hd5, tupFld_zero hd6]

theorem tupAt_zero {pl : List Byte} {l : Bool} {ht pt : Nat}
    (hd : F2.decode pl = .success l ht pt) : tupAt pl 0 = tupVal (TX.itemPayload pl ht pt) := by
  simp [tupAt, skip, hd]

theorem tupAt_succ {pl : List Byte} {l : Bool} {ht pt : Nat}
    (hd : F2.decode pl = .success l ht pt) (i : Nat) :
    tupAt pl (i + 1) = tupAt (TX.itemRest pl ht pt) i := by
  unfold tupAt
  simp only [skip, hd, TX.itemRest]
  cases hs : skip i (pl.drop (TX.itemConsumed ht pt)) with
  | none => rfl
  | some q => simp only [Option.map_some, List.drop_drop, Nat.add_comm]

/-- A successful tuple walk reads every byte (`skip`) and its `i`-th tuple is `tupAt`. -/
theorem walk_get : ∀ (fuel : Nat) (b : List Byte) (ts : List Auth),
    walkList auth fuel b = some ts →
    skip ts.length b = some b.length ∧ ∀ i (hi : i < ts.length), ts[i] = tupAt b i
  | _, [], ts, h => by
    simp only [walkList, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | 0, _ :: _, ts, h => by simp [walkList] at h
  | fuel + 1, x :: xs, ts, h => by
    simp only [walkList] at h
    split at h
    · next a p' ha =>
      obtain ⟨ts', hw, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ht, pt, hd, rfl, rfl⟩ := auth_val ha
      obtain ⟨hs, hg⟩ := walk_get fuel _ ts' hw
      have hc := decode_consumed_le hd
      refine ⟨?_, fun i hi => ?_⟩
      · simp only [List.length_cons, skip, hd]
        rw [show (x :: xs).drop (TX.itemConsumed ht pt) = TX.itemRest (x :: xs) ht pt from rfl, hs]
        simp only [TX.itemRest, List.length_drop, Option.map_some]
        simp only [List.length_cons] at hc ⊢
        congr 1; omega
      · cases i with
        | zero => simp [tupAt_zero hd]
        | succ i =>
          rw [tupAt_succ hd]
          exact hg i (by simp at hi; omega)
    · cases h

/-- Two counts of items that both read all of `b` are equal. -/
theorem skip_all_unique : ∀ {n k : Nat} {b : List Byte}, skip n b = some b.length →
    skip k b = some b.length → n = k
  | 0, 0, _, _, _ => rfl
  | 0, k + 1, b, h1, h2 => by
    simp only [skip, Option.some.injEq] at h1
    rw [List.eq_nil_of_length_eq_zero h1.symm] at h2
    simp [skip, F2.decode] at h2
  | n + 1, 0, b, h1, h2 => by
    simp only [skip, Option.some.injEq] at h2
    rw [List.eq_nil_of_length_eq_zero h2.symm] at h1
    simp [skip, F2.decode] at h1
  | n + 1, k + 1, b, h1, h2 => by
    simp only [skip] at h1 h2
    split at h1
    · next l h p hd =>
      rw [hd] at h2
      obtain ⟨c1, e1, hc1⟩ := Option.map_eq_some_iff.mp h1
      obtain ⟨c2, e2, hc2⟩ := Option.map_eq_some_iff.mp h2
      have hc := decode_consumed_le hd
      have hl : (b.drop (TX.itemConsumed h p)).length = b.length - TX.itemConsumed h p := by
        simp
      rw [show c1 = (b.drop (TX.itemConsumed h p)).length by rw [hl]; omega] at e1
      rw [show c2 = (b.drop (TX.itemConsumed h p)).length by rw [hl]; omega] at e2
      rw [skip_all_unique e1 e2]
    · cases h1

theorem authPl_of {σ : Sig} {c h p : Nat} (hl : AuthList σ c h p) :
    authPl σ = TX.itemPayload (σ.payload.drop c) h p := by
  simp only [authPl, hl.1, hl.2]

/-- The `n + 1`-th tuple of the list is `tupVal` of its payload. -/
theorem tupAt_of {σ : Sig} {c h p n j ht pt : Nat} (hl : AuthList σ c h p)
    (hs : skip n (TX.itemPayload (σ.payload.drop c) h p) = some j)
    (hd : F2.decode ((σ.payload.drop (c + h + j)).take (p - j)) = .success true ht pt) :
    tupAt (authPl σ) n = tupVal (tupPay σ c h p j ht pt) := by
  rw [authPl_of hl]
  simp only [tupAt, hs, itemPayload_drop, hd, tupPay]

/-! ## Bytes of numbers -/

theorem byteOf_w (x : Nat) {t : Nat} (ht : t < 8) : byteOf (w x) t = BitVec.ofNat 8 (x / 256 ^ t) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [byteOf, w, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
    BitVec.getLsbD_ofNat]
  rw [show (256 : Nat) ^ t = 2 ^ (8 * t) by rw [Nat.pow_mul]]
  rw [Nat.testBit_div_two_pow]
  have : k + 8 * t < 64 := by omega
  simp [this, Nat.add_comm]

theorem byteOf_limb (V i : Nat) {t : Nat} (ht : t < 8) :
    byteOf (limb V i) t = BitVec.ofNat 8 (V / 256 ^ (8 * i + t)) := by
  rw [limb, byteOf_w _ ht, Nat.div_div_eq_div_mul]
  congr 2
  rw [show (2 : Nat) ^ (64 * i) = 256 ^ (8 * i) by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]; congr 1; omega, ← Nat.pow_add]

theorem leBytes_getElem {n v j : Nat} (hj : j < (leBytes n v).length) :
    (leBytes n v)[j] = BitVec.ofNat 8 (v / 256 ^ j) := by simp [leBytes]

/-! ## Stored tuples -/

theorem stored_zero (σ : Sig) (m : Machine) (bp : Word) : Stored σ m bp 0 :=
  fun _ hi => absurd hi (Nat.not_lt_zero _)

theorem bytesAt_xfer {m m' : Machine} {a a' : Word} {bs : List Byte}
    (h : ∀ k < bs.length, m'.mem (a' + BitVec.ofNat 64 k) = m.mem (a + BitVec.ofNat 64 k))
    (hb : BytesAt m a bs) : BytesAt m' a' bs := fun k hk => (h k hk).trans (hb k hk)

/-- One tuple's bytes moved from `a` at `m` to `a'` at `m'`. -/
theorem authAt_xfer {m m' : Machine} {a a' : Word} {t : Auth} (hl : t.address.length ≤ 20)
    (h : ∀ k < 0x90, m'.mem (a' + BitVec.ofNat 64 k) = m.mem (a + BitVec.ofNat 64 k))
    (ht : AuthAt m a t) : AuthAt m' a' t := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ht
  have X : ∀ (o : Nat) (bs : List Byte), o + bs.length ≤ 0x90 →
      BytesAt m (a + BitVec.ofNat 64 o) bs → BytesAt m' (a' + BitVec.ofNat 64 o) bs :=
    fun o bs hob hb => bytesAt_xfer (fun k hk => by
      rw [add_add_ofNat, add_add_ofNat]; exact h _ (by omega)) hb
  have h0' : BytesAt m (a + BitVec.ofNat 64 0) (leBytes 32 t.chainId) := by simpa using h0
  have X0 := X 0 _ (by simp [leBytes_length']) h0'
  simp only [BitVec.add_zero] at X0
  exact ⟨X0, X 32 _ (by simp [leBytes_length']) h1, X 64 _ (by simp [leBytes_length']) h2,
    X 96 _ (by simp [leBytes_length']) h3, X 104 _ (by simp [leBytes_length']) h4,
    X 112 _ (by omega) h5⟩

/-- The stored tuples moved from `bp` at `m` to `bp'` at `m'` (kept bytes, or `memcpy`'s copy). -/
theorem stored_xfer {σ : Sig} {m m' : Machine} {bp bp' : Word} {n : Nat}
    (h : ∀ j < 0x90 * n, m'.mem (bp' + BitVec.ofNat 64 j) = m.mem (bp + BitVec.ofNat 64 j))
    (hs : Stored σ m bp n) : Stored σ m' bp' n := fun i hi => by
  obtain ⟨hl, ha⟩ := hs i hi
  refine ⟨hl, authAt_xfer hl (fun k hk => ?_) ha⟩
  simp only [w]
  rw [add_add_ofNat, add_add_ofNat]
  exact h _ (by omega)

/-- One more tuple stored at `bp + 0x90 n`, the first `n` kept. -/
theorem stored_snoc {σ : Sig} {m m' : Machine} {bp : Word} {n : Nat}
    (h : ∀ j < 0x90 * n, m'.mem (bp + BitVec.ofNat 64 j) = m.mem (bp + BitVec.ofNat 64 j))
    (hs : Stored σ m bp n) (hl : (tupAt (authPl σ) n).address.length ≤ 20)
    (ht : AuthAt m' (bp + w (0x90 * n)) (tupAt (authPl σ) n)) : Stored σ m' bp (n + 1) :=
  fun i hi => by
    rcases Nat.lt_or_ge i n with hlt | hge
    · exact stored_xfer h hs i hlt
    · obtain rfl : i = n := by omega
      exact ⟨hl, ht⟩

/-- The authorization list's row from `n` stored tuples at `x` that read the whole list. -/
theorem auths_row {σ : Sig} {m : Machine} {Xo : List (Word × Nat)} {x : Word} {n c h p : Nat}
    (hl : AuthList σ c h p) (hs : skip n (TX.itemPayload (σ.payload.drop c) h p) = some p)
    (hst : Stored σ m x n) (hin : n ≠ 0 → InBlocks Xo x (0x90 * n)) :
    BufVal.At σ m Xo x (w n) (.auths 9) := by
  intro c' hs' h' p' hd' ts hw
  rw [hl.1, Option.some.injEq] at hs'
  subst hs'
  rw [hl.2] at hd'
  simp only [F2.Item.success.injEq, true_and] at hd'
  obtain ⟨rfl, rfl⟩ := hd'
  obtain ⟨hall, hget⟩ := walk_get _ _ ts hw
  have hplen : (TX.itemPayload (σ.payload.drop c) h p).length = p := by
    have := skip_le hs
    simp only [TX.itemPayload, List.length_take] at this ⊢
    omega
  rw [hplen] at hall
  have hn : n = ts.length := skip_all_unique (by rw [hplen]; exact hs) (by rw [hplen]; exact hall)
  subst hn
  refine ⟨rfl, fun hne => hin (fun h0 => hne (List.eq_nil_of_length_eq_zero h0)), fun i hi => ?_⟩
  obtain ⟨hal, hat⟩ := hst i hi
  rw [authPl_of hl] at hal hat
  rw [hget i hi]
  refine ⟨hat, ?_, hal⟩
  obtain ⟨b, hb, hr⟩ := hin (by omega)
  exact ⟨b, hb, fun j hj => by
    rw [add_add_ofNat]; exact hr _ (by omega)⟩

/-! ## Keeping the list cursor, the buffer and the values -/

theorem authOut_mono {σ : Sig} {m m' : Machine} {n j c h p : Nat}
    (h70 : m'.load (σ.fr + w 0x70) 8 = m.load (σ.fr + w 0x70) 8)
    (h68 : m'.load (σ.fr + w 0x68) 8 = m.load (σ.fr + w 0x68) 8)
    (h30 : m'.load (σ.fr + w 0x30) 8 = m.load (σ.fr + w 0x30) 8)
    (ho : AuthOut σ m n j c h p) : AuthOut σ m' n j c h p := by
  obtain ⟨hl, hs, hnj, l70, l68, l30, hok⟩ := ho
  exact ⟨hl, hs, hnj, h70.trans l70, h68.trans l68, h30.trans l30, hok⟩

/-- The blocks `X` keep their bytes from `m` to `m'`, by offset. -/
def BlkKept (X : List (Word × Nat)) (m m' : Machine) : Prop :=
  ∀ b ∈ X, ∀ j < b.2, m'.mem (b.1 + BitVec.ofNat 64 j) = m.mem (b.1 + BitVec.ofNat 64 j)

/-- `BlkKept` for blocks `Y` of DTF's `X` whose bytes are kept. -/
theorem blkKept_of {σ : Sig} {m m' : Machine} {L X Y : List (Word × Nat)} (hlive : Live σ m L X)
    (hY : ∀ b ∈ Y, b ∈ X) (hk : ∀ b ∈ Y, ∀ a, InRange b.1 b.2 a → m'.mem a = m.mem a) :
    BlkKept Y m m' := fun b hb j hj => by
  have hram := (hlive.2.2 b (hY b hb)).2.1
  unfold RamRange Layout.ramHi at hram
  refine hk b hb _ ?_
  simp only [InRange]
  rw [toNat_add_ofNat (by omega)]
  omega

/-- The tuples a buffer of `Xl` holds survive `BlkKept Xl`. -/
theorem stored_buf {σ : Sig} {m m' : Machine} {Xl : List (Word × Nat)} {n r : Nat} {bp cap : Word}
    (hX : BlkKept Xl m m') (hb : BufIs n r Xl bp cap) (hs : Stored σ m bp n) :
    Stored σ m' bp n := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; exact stored_zero σ m' bp
  obtain ⟨hn, -, hmem⟩ := hb
  refine stored_xfer (fun j hj => hX _ (hmem (by omega)) j ?_) hs
  simp only
  have : n * 0x90 ≤ cap.toNat * 0x90 := Nat.mul_le_mul_right _ (by omega)
  omega

theorem authBuf_mono {σ : Sig} {m m' : Machine} {Xl : List (Word × Nat)} {n r : Nat}
    (h58 : m'.load (σ.fr + w 0x58) 8 = m.load (σ.fr + w 0x58) 8)
    (h60 : m'.load (σ.fr + w 0x60) 8 = m.load (σ.fr + w 0x60) 8) (hX : BlkKept Xl m m')
    (hb : AuthBuf σ m Xl n r) : AuthBuf σ m' Xl n r := by
  obtain ⟨bp, cap, l58, l60, hb, hs⟩ := hb
  exact ⟨bp, cap, h58.trans l58, h60.trans l60, hb, stored_buf hX hb hs⟩

theorem limbsAt_keep {σ : Sig} {m m' : Machine} {ls : List Loc} {x : Nat}
    (h : ∀ l ∈ ls, l.word σ m' = l.word σ m) (hv : LimbsAt σ m ls x) : LimbsAt σ m' ls x :=
  fun i hi => (h _ (List.getElem_mem hi)).trans (hv i hi)

/-- The frame words of the tuple's fields before `f` (`TupV`). -/
def vSlots (f : Nat) : List Nat :=
  (if 1 ≤ f then [216, 168, 160, 224] else []) ++ (if 2 ≤ f then [0x78] else []) ++
    (if 3 ≤ f then [208] else []) ++ (if 4 ≤ f then [200] else []) ++
    (if 5 ≤ f then [184, 136, 128, 192] else [])

theorem vSlots_le {f o : Nat} (h : o ∈ vSlots f) : o ≤ 224 := by
  simp only [vSlots, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h <;> split at h <;> simp at h <;> omega

/-- The values of the fields before `f` survive keeping their frame words. -/
theorem tupV_done {σ : Sig} {m m' : Machine} {tp : List Byte} {base f : Nat} {acc : Bool}
    (hk : ∀ o ∈ vSlots f, m'.load (σ.fr + w o) 8 = m.load (σ.fr + w o) 8)
    (hv : TupV σ m tp base f acc) : TupV σ m' tp base f false := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hv
  have hw : ∀ o ∈ vSlots f, (Loc.slot o).word σ m' = (Loc.slot o).word σ m := fun o ho => by
    simp only [Loc.word, TX.wordAt, hk o ho]
  refine ⟨fun hf => limbsAt_keep (fun l hl => ?_) (h1 hf), fun hf => ?_,
    fun hf => limbsAt_keep (fun l hl => ?_) (h3 hf), fun hf => limbsAt_keep (fun l hl => ?_) (h4 hf),
    fun hf => limbsAt_keep (fun l hl => ?_) (h5 hf), fun h => absurd h (by decide)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> exact hw _ (by simp [vSlots, hf])
  · obtain ⟨a, la, ha⟩ := h2 hf
    exact ⟨a, by rw [hk _ (by simp [vSlots, hf])]; exact la, ha⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl; exact hw _ (by simp [vSlots, hf])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl; exact hw _ (by simp [vSlots, hf])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> exact hw _ (by simp [vSlots, hf])

/-- The frame words `EndAt` names (with the values of its first five fields). -/
def endSlots : List Nat :=
  [0x70, 0x68, 0x30, 0x58, 0x60, 0x50, 0x48, 0x78, 216, 168, 160, 224, 208, 200, 184, 136, 128, 192]

theorem endAt_mono {σ : Sig} {m m' : Machine} {Xl : List (Word × Nat)}
    (hk : ∀ o ∈ endSlots, m'.load (σ.fr + w o) 8 = m.load (σ.fr + w o) 8) (hX : BlkKept Xl m m')
    {f : Nat} {sl : Bool} {c h p n j ht pt q : Nat}
    (he : EndAt σ m Xl f sl c h p n j ht pt q) : EndAt σ m' Xl f false c h p n j ht pt q := by
  obtain ⟨ho, l50, hb, hs, h22, l48, ⟨a, la, hla⟩, hd, hle, h5, hq, hs5, hok, hv⟩ := he
  exact ⟨authOut_mono (hk _ (by decide)) (hk _ (by decide)) (hk _ (by decide)) ho,
    (hk _ (by decide)).trans l50, authBuf_mono (hk _ (by decide)) (hk _ (by decide)) hX hb, hs,
    h22, (hk _ (by decide)).trans l48, ⟨a, (hk _ (by decide)).trans la, hla⟩, hd, hle, h5, hq,
    hs5, hok, tupV_done (fun o ho => hk o (by simp [vSlots, endSlots] at ho ⊢; omega)) hv⟩

/-- `AuthEnd` without the field cursor and the s loop survives keeping `endSlots`. -/
theorem end_mono {σ : Sig} {m m' : Machine} {Xl : List (Word × Nat)}
    (hk : ∀ o ∈ endSlots, m'.load (σ.fr + w o) 8 = m.load (σ.fr + w o) 8) (hX : BlkKept Xl m m')
    {f : Nat} {cur sl : Bool} (he : AuthEnd σ m Xl f cur sl) : AuthEnd σ m' Xl f false false := by
  obtain ⟨c, h, p, n, j, ht, pt, q, he, -⟩ := he
  exact ⟨c, h, p, n, j, ht, pt, q, endAt_mono hk hX he, fun h => absurd h (by decide)⟩

end ZesuExec.Fn.DTF
