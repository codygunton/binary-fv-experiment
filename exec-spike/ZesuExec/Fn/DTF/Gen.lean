import ZesuExec.Fn.DTF.Bufs

/-!
# DTF: `decodeItem` outcomes and `rest` advances (programme plan S7 step 4)

After a `decodeItem` return with a zero error halfword, `rest` after `k + 1` items is `rest` after
`k` items plus the consumed length the outcome holds (`AdvOk`, from the callee's `Post` at the
return site, `adv_of_A`).
-/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

/-! ## Item counts -/

theorem decode_consumed_le {b : List Byte} {l : Bool} {h p : Nat}
    (hd : F2.decode b = .success l h p) : TX.itemConsumed h p ≤ b.length := by
  cases b with
  | nil => simp [F2.decode] at hd
  | cons pre rest =>
    unfold TX.itemConsumed
    simp only [F2.decode, F2.checkedPayload] at hd
    simp only [List.length_cons]
    repeat' split at hd
    all_goals (try simp only [F2.Item.success.injEq, reduceCtorEq] at hd)
    all_goals (try (obtain ⟨-, rfl, rfl⟩ := hd))
    all_goals omega

theorem skip_le : ∀ {k : Nat} {b : List Byte} {c : Nat}, skip k b = some c → c ≤ b.length
  | 0, _, c, h => by simp [skip] at h; omega
  | k + 1, b, c, h => by
    simp only [skip] at h
    split at h
    · next l hh p hd =>
      obtain ⟨c', h', rfl⟩ := Option.map_eq_some_iff.mp h
      have := skip_le h'
      have := decode_consumed_le hd
      simp only [List.length_drop] at *
      omega
    · cases h

theorem skip_snoc : ∀ {k : Nat} {b : List Byte} {c : Nat}, skip k b = some c →
    ∀ {l : Bool} {h p : Nat}, F2.decode (b.drop c) = .success l h p →
    skip (k + 1) b = some (c + TX.itemConsumed h p)
  | 0, b, c, hs, l, h, p, hd => by
    simp [skip] at hs; subst hs
    simp only [List.drop_zero] at hd
    simp [skip, hd]
  | k + 1, b, c, hs, l, h, p, hd => by
    simp only [skip] at hs
    split at hs
    · next l0 h0 p0 hd0 =>
      obtain ⟨c', h', rfl⟩ := Option.map_eq_some_iff.mp hs
      have ih := skip_snoc h' (l := l) (h := h) (p := p) (by
        rw [List.drop_drop]; first | exact hd | (rw [Nat.add_comm]; exact hd))
      show (match F2.decode b with
        | .success _ h p => (skip (k + 1) (b.drop (TX.itemConsumed h p))).map
            (TX.itemConsumed h p + ·)
        | .error => none) = _
      rw [hd0]; simp only [ih, Option.map_some]; congr 1; omega
    · cases hs

/-- Every arm reaching a cut reads more than `k` top-level items (`fieldCount`). -/
def armsFit (arms : List Nat) (k : Nat) : Bool := !arms.isEmpty && arms.all (k < fieldCount ·)

/-- The item after `k` top-level items fits, by `Pre`'s `Fits`, when every arm reaching the cut
reads more than `k` items. -/
theorem fit_of_arms {σ : Sig} (hpre : Pre σ.A σ.g σ.m) {arms : List Nat} (ha : ArmOk σ arms)
    {k : Nat} (h : armsFit arms k = true) {c : Nat} (hs : skip k σ.payload = some c) :
    TX.HeaderFits (σ.payload.drop c) := by
  simp only [armsFit, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := hpre
  rcases ha with ha | ha
  · exact absurd ha h.1
  · exact fits_at hd.2 hs (h.2 _ ha)

theorem payload_len {σ : Sig} (hpre : Pre σ.A σ.g σ.m) : σ.payload.length = σ.len := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hl, -⟩ := hpre
  exact hl

/-- The payload after `c` bytes, at `inp + c`. -/
theorem input_bytes {σ : Sig} {m : Machine} (hc : Avail σ m) {c : Nat} (hcl : c ≤ σ.len) :
    BytesAt m (σ.inp + w c) (σ.payload.drop c) := by
  have hpre := hc.pre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hb, hl, -⟩ := hpre
  intro i hi
  simp only [List.length_drop] at hi
  have hl' : σ.payload.length = σ.len := hl
  have hlt : c + i < σ.len := by omega
  rw [show σ.inp + w c + BitVec.ofNat 64 i = σ.inp + BitVec.ofNat 64 (c + i) by
    simp only [w]; rw [F1.add_add_ofNat], hc.inp hlt, hb (c + i) (by rw [hl']; exact hlt)]
  simp

/-! ## Frame reads -/

/-- An initial frame read inside bytes `bs` at frame offset `ko`. -/
theorem init_frame {sh : Shape} {σ : Sig} {m : Machine} {ko : Nat} {bs : List Byte}
    (hb : BytesAt m (σ.fr + w ko) bs) {off n : Nat} (hn : off + n ≤ bs.length) :
    (Sym.init 0 (ko + off) n).eval (envOf sh σ m) = ofBytesLE ((bs.drop off).take n) := by
  simp only [Sym.eval]
  congr 1
  induction n generalizing off with
  | zero => simp [byteList]
  | succ n ih =>
    rw [show (bs.drop off).take (n + 1) = bs[off]'(by omega) :: (bs.drop (off + 1)).take n by
      rw [List.drop_eq_getElem_cons (by omega)]; rfl]
    simp only [byteList]
    congr 1
    · simp only [Env.byte0, envOf, entryEnv, regionsOf, List.cons_append, List.getD_cons_zero]
      rw [show σ.fr + BitVec.ofNat 64 (ko + off) = σ.fr + w ko + BitVec.ofNat 64 off by
        simp only [w]; rw [F1.add_add_ofNat], hb off (by omega)]
      rfl
    · rw [show ko + off + 1 = ko + (off + 1) by omega]
      exact ih (by omega)

/-! ## `decodeItem`'s outcome at a return site -/

/-- A `decodeItem` call site: the outcome's frame offset and the item count of the call's input
(`a1`/`a2` hold `rest` after `k` items). -/
def f2Site (s : Site) : Option (Nat × Nat) :=
  if s.kind = .f2 then
    match regFr s 10, s.rest.find? (fun r => r.loc == .reg 11 && !r.len),
      s.rest.find? (fun r => r.loc == .reg 12 && r.len) with
    | some ko, some r1, some r2 => if r1.k = r2.k then some (ko, r1.k) else none
    | _, _, _ => none
  else none

/-- A return site reached only from its `decodeItem` call. -/
def advOf (d : CutData) : Option (Nat × Nat) :=
  if d.plain then none else d.site.bind f2Site

/-- A zero error halfword means `rest` after `k + 1` items is `rest` after `k` plus the consumed
length at `ko + 24`. -/
def AdvOk (d : CutData) (σ : Sig) (m : Machine) (ko k : Nat) : Prop :=
  ∀ c, skip k σ.payload = some c → (Sym.init 0 (ko + 32) 2).eval (envOf d.shape σ m) = 0 →
    ∃ ic, skip (k + 1) σ.payload = some (c + ic) ∧
      (Sym.init 0 (ko + 24) 8).eval (envOf d.shape σ m) = w ic

theorem result40_consumed (p : Word) (input before : List Byte) :
    ((F2.result40 p input before).drop 24).take 8 =
      (List.range 8).map fun j => F2.resultByte p input before (24 + j) := rfl

theorem f2Site_spec {s : Site} {ko k : Nat} (h : f2Site s = some (ko, k)) :
    s.kind = .f2 ∧ regFr s 10 = some ko ∧
      (∃ r1 ∈ s.rest, r1.loc = .reg 11 ∧ r1.len = false ∧ r1.k = k) ∧
      (∃ r2 ∈ s.rest, r2.loc = .reg 12 ∧ r2.len = true ∧ r2.k = k) := by
  unfold f2Site at h
  by_cases hk : s.kind = .f2
  case neg => simp [hk] at h
  simp only [hk, if_true] at h
  cases hko : regFr s 10 <;> cases h1 : s.rest.find? (fun r => r.loc == .reg 11 && !r.len) <;>
    cases h2 : s.rest.find? (fun r => r.loc == .reg 12 && r.len) <;>
    simp only [hko, h1, h2, reduceCtorEq] at h
  rename_i ko' r1 r2
  by_cases h12 : r1.k = r2.k
  case neg => simp [h12] at h
  simp only [h12, if_true, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hr1 := List.find?_some h1
  have hr2 := List.find?_some h2
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hr1 hr2
  exact ⟨hk, rfl, ⟨r1, List.mem_of_find?_eq_some h1, hr1.1, hr1.2, h12⟩,
    ⟨r2, List.mem_of_find?_eq_some h2, hr2.1, hr2.2, rfl⟩⟩

theorem advOf_spec {d : CutData} {ko k : Nat} (h : advOf d = some (ko, k)) :
    d.plain = false ∧ ∃ s, d.site = some s ∧ s.kind = .f2 ∧ regFr s 10 = some ko ∧
      (∃ r1 ∈ s.rest, r1.loc = .reg 11 ∧ r1.len = false ∧ r1.k = k) ∧
      (∃ r2 ∈ s.rest, r2.loc = .reg 12 ∧ r2.len = true ∧ r2.k = k) := by
  unfold advOf at h
  cases hpl : d.plain
  case true => simp [hpl] at h
  simp only [hpl, Bool.false_eq_true, if_false] at h
  obtain ⟨s, hs, hf⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨rfl, s, hs, f2Site_spec hf⟩

/-- At a `decodeItem` return site: the outcome bytes at `ko` are `result40` of the call's input,
`rest` after `k` items. -/
theorem f2_out {d : CutData} {σ : Sig} {m : Machine} {ko k : Nat} (hpc : d.pc ≠ entry)
    (hsrc : SrcOk d = true) (hadv : advOf d = some (ko, k)) (hA : (mkCut d).A σ m) :
    ∃ c before, skip k σ.payload = some c ∧ c ≤ σ.len ∧ ko + 40 ≤ frameBytes ∧
      BytesAt m (σ.fr + w ko) (F2.result40 (σ.inp + w c) (σ.payload.drop c) before) := by
  obtain ⟨hpl, s, hs, hkind, hko, ⟨r1, hm1, hl1, hn1, hk1⟩, ⟨r2, hm2, hl2, hn2, hk2⟩⟩ :=
    advOf_spec hadv
  simp only [mkCut, if_neg hpc, ACut, hs] at hA
  rcases hA with ⟨h, -⟩ | ⟨s', hs', mc, x, hsite, hpost⟩
  · simp [hpl] at h
  simp only [Option.some.injEq] at hs'
  subst hs'
  simp only [SrcOk, hs, RetCheck, Bool.and_eq_true] at hsrc
  have hfine := hsrc.1.1.1
  rw [hkind] at hfine
  simp only [Kind.SiteFine, hko, Bool.and_eq_true, decide_eq_true_eq] at hfine
  have hko' := hfine.2
  have hc := hsite.2.1
  have hpre := hc.2.1
  have hav := hc.avail
  have hlen := payload_len hpre
  -- the call's registers
  have hout : mc.reg 10 = σ.fr + w ko := hsite.2.2.1.1 _ (lookup_mem (regFr_spec hko)) _ rfl
  obtain ⟨c1, hs1, hw1⟩ := hsite.2.2.2.2.1 r1 hm1
  obtain ⟨c2, hs2, hw2⟩ := hsite.2.2.2.2.1 r2 hm2
  rw [hk1] at hs1
  rw [hk2, hs1] at hs2
  simp only [Option.some.injEq] at hs2
  subst hs2
  rw [hl1, hn1] at hw1
  rw [hl2, hn2] at hw2
  simp only [Loc.word, if_true, Bool.false_eq_true, if_false] at hw1 hw2
  have hin : mc.reg 11 = σ.inp + w c1 := hw1
  have hln : mc.reg 12 = w σ.len - w c1 := hw2
  have hcl : c1 ≤ σ.len := by have := skip_le hs1; omega
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  have hl12 : (mc.reg 12).toNat = σ.len - c1 := by
    rw [hln]; simp only [w, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  -- the outcome bytes
  obtain ⟨before, hbl, hbb⟩ := TX.bytes_of_present (m := mc) (a := mc.reg 10) (n := 40) fun j hj => by
    rw [hout, show σ.fr + w ko + BitVec.ofNat 64 j = σ.fr + BitVec.ofNat 64 (ko + j) by
      simp only [w]; rw [F1.add_add_ofNat]]
    exact stack_present hav (by omega)
  have hkind' : s.kind = .f2 := hkind
  obtain ⟨hq, -⟩ := hpost
  replace hq : F2.Post mc m := by rw [hkind'] at hq; exact hq
  have hres := hq.2.2 (σ.payload.drop c1) before (by rw [hin]; exact input_bytes hav hcl)
    (by rw [hl12]; simp only [List.length_drop, hlen]) hbb hbl
  rw [hout, hin] at hres
  exact ⟨c1, before, hs1, hcl, by omega, hres⟩

theorem adv_of_A {d : CutData} {σ : Sig} {m : Machine} {ko k : Nat} (hpc : d.pc ≠ entry)
    (hsrc : SrcOk d = true) (hadv : advOf d = some (ko, k)) (hA : (mkCut d).A σ m) :
    AdvOk d σ m ko k := by
  intro c hskip herr
  obtain ⟨c1, before, hs1, -, -, hres⟩ := f2_out hpc hsrc hadv hA
  rw [hskip, Option.some.injEq] at hs1
  subst hs1
  have hrl : (F2.result40 (σ.inp + w c) (σ.payload.drop c) before).length = 40 := by
    simp [F2.result40]
  rw [init_frame hres (by rw [hrl]; decide), TX.result40_err] at herr
  have hne := (TX.err_half).mp (by simpa using herr)
  cases hd : F2.decode (σ.payload.drop c) with
  | error => exact absurd hd hne
  | success l h p =>
    refine ⟨TX.itemConsumed h p, skip_snoc hskip hd, ?_⟩
    rw [init_frame hres (by rw [hrl]; decide), result40_consumed]
    simp only [F2.resultByte, hd, F2.successByte]
    have e : ∀ j ∈ List.range 8, (if 24 + j < 8 then
          byteOf (if (σ.payload.drop c).head? = some 128 then 1 else σ.inp + w c + BitVec.ofNat 64 h)
            (24 + j)
        else if 24 + j < 16 then byteOf (BitVec.ofNat 64 p) (24 + j - 8)
        else if 24 + j = 16 then (if l = true then 1 else 0)
        else if 24 + j < 24 then before.getD (24 + j) 0
        else if 24 + j < 32 then byteOf (BitVec.ofNat 64 (h + p)) (24 + j - 24)
        else if 24 + j < 34 then 0 else before.getD (24 + j) 0) =
        byteOf (BitVec.ofNat 64 (h + p)) j := by
      intro j hj
      simp only [List.mem_range] at hj
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega), show 24 + j - 24 = j by omega]
    rw [List.map_congr_left e]
    have hb : (List.range 8).map (byteOf (BitVec.ofNat 64 (h + p))) =
        byteList (byteOf (BitVec.ofNat 64 (h + p))) 0 8 := rfl
    rw [hb, ofBytesLE_bytes8]
    simp only [w, TX.itemConsumed]
    apply BitVec.eq_of_toNat_eq
    simp

/-- A `decodeItem` success: the header is at most 9 bytes, and the empty string `0x80` has an
empty payload. -/
theorem decode_hdr {b : List Byte} {l : Bool} {h p : Nat}
    (hd : F2.decode b = .success l h p) : h ≤ 9 ∧ (b.head? = some 128 → p = 0) := by
  cases b with
  | nil => simp [F2.decode] at hd
  | cons pre rest =>
    have hlt := pre.isLt
    simp only [F2.decode, F2.checkedPayload] at hd
    simp only [List.head?_cons, Option.some.injEq]
    repeat' split at hd
    all_goals (try simp only [F2.Item.success.injEq, reduceCtorEq] at hd)
    all_goals (try (obtain ⟨-, rfl, rfl⟩ := hd))
    all_goals (refine ⟨by omega, fun h128 => ?_⟩; subst h128; simp_all)

theorem result40_len (p : Word) (input before : List Byte) :
    ((F2.result40 p input before).drop 8).take 8 =
      (List.range 8).map fun j => F2.resultByte p input before (8 + j) := rfl

/-- A word whose eight bytes are those of `y`. -/
theorem word_of_bytes {x y : Word} (h : ∀ t < 8, byteOf x t = byteOf y t) : x = y := by
  rw [← ofBytesLE_bytes8 x, ← ofBytesLE_bytes8 y]
  simp only [byteList]
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega), h 6 (by omega), h 7 (by omega)]

/-- At a `decodeItem` return site with a zero error halfword and a nonzero payload length that is
at most 32 or of an item whose header fits (`armsFit`): the payload pointer word at `ko` is
`inp + c'` and the payload ends inside the payload (the header is at most 9 bytes, so a short
payload's consumed length does not wrap). -/
theorem out_ptr {d : CutData} {σ : Sig} {m : Machine} {ko k : Nat} (hpc : d.pc ≠ entry)
    (hsrc : SrcOk d = true) (hadv : advOf d = some (ko, k)) (hA : (mkCut d).A σ m)
    (herr : (Sym.init 0 (ko + 32) 2).eval (envOf d.shape σ m) = 0)
    (hq0 : (Sym.init 0 (ko + 8) 8).eval (envOf d.shape σ m) ≠ 0)
    (hq : ((Sym.init 0 (ko + 8) 8).eval (envOf d.shape σ m)).toNat ≤ 32 ∨
      armsFit d.arms k = true) :
    ∃ c', TX.wordAt m (σ.fr + w ko) = σ.inp + w c' ∧
      c' + ((Sym.init 0 (ko + 8) 8).eval (envOf d.shape σ m)).toNat ≤ σ.len := by
  obtain ⟨c, before, hs, hcl, hko, hres⟩ := f2_out hpc hsrc hadv hA
  have hav : Avail σ m := (facts_of_A hpc hsrc hA).common.avail
  have hlen := payload_len hav.pre
  have hrl : (F2.result40 (σ.inp + w c) (σ.payload.drop c) before).length = 40 := by
    simp [F2.result40]
  rw [init_frame hres (by rw [hrl]; omega), TX.result40_err] at herr
  have hne := (TX.err_half).mp (by simpa using herr)
  rw [init_frame hres (by rw [hrl]; omega), result40_len] at hq0 hq ⊢
  cases hd : F2.decode (σ.payload.drop c) with
  | error => exact absurd hd hne
  | success l h p =>
    have hpw : ofBytesLE ((List.range 8).map fun j =>
        F2.resultByte (σ.inp + w c) (σ.payload.drop c) before (8 + j)) = w p := by
      simp only [F2.resultByte, hd, F2.successByte]
      have e : ∀ j ∈ List.range 8, (if 8 + j < 8 then
            byteOf (if (σ.payload.drop c).head? = some 128 then 1 else
              σ.inp + w c + BitVec.ofNat 64 h) (8 + j)
          else if 8 + j < 16 then byteOf (BitVec.ofNat 64 p) (8 + j - 8)
          else if 8 + j = 16 then (if l = true then 1 else 0)
          else if 8 + j < 24 then before.getD (8 + j) 0
          else if 8 + j < 32 then byteOf (BitVec.ofNat 64 (h + p)) (8 + j - 24)
          else if 8 + j < 34 then 0 else before.getD (8 + j) 0) =
          byteOf (BitVec.ofNat 64 p) j := by
        intro j hj
        simp only [List.mem_range] at hj
        rw [if_neg (by omega), if_pos (by omega), show 8 + j - 8 = j by omega]
      rw [List.map_congr_left e]
      exact ofBytesLE_bytes8 _
    rw [hpw] at hq0 hq ⊢
    have hp0 : p % 2 ^ 64 ≠ 0 := by
      intro h0; apply hq0; apply BitVec.eq_of_toNat_eq; simp [w, h0]
    have hpq : (w p).toNat = p % 2 ^ 64 := by simp [w]
    rw [hpq] at hq ⊢
    obtain ⟨hh9, h128⟩ := decode_hdr hd
    have hcons := decode_consumed_le hd
    simp only [TX.itemConsumed, List.length_drop] at hcons
    have hnot : (σ.payload.drop c).head? ≠ some 128 := fun h' => by
      have := h128 h'; subst this; simp at hp0
    have hbd : c + h + p % 2 ^ 64 ≤ σ.len := by
      rcases hq with hq | hq
      · omega
      · have hf := fit_of_arms hav.pre (facts_of_A hpc hsrc hA).arms hq hs
        obtain ⟨-, h2, h3⟩ := TX.fits_bounds hf hd
        simp only [List.length_drop] at h2
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    refine ⟨c + h, ?_, by omega⟩
    -- the pointer word is bytes 0..7 of the outcome
    have hl := frame_load hav (o := ko) (by omega)
    have hb := load_bytes hl (by omega)
    apply word_of_bytes
    intro t ht
    have h1 := hb t ht
    have h2 := hres t (by rw [hrl]; omega)
    rw [h1] at h2
    simp only [Option.some.injEq] at h2
    rw [h2]
    simp only [F2.result40, List.getElem_map, List.getElem_range, F2.resultByte, hd,
      F2.successByte, if_pos ht, hnot, if_false]
    congr 1
    simp only [w]; rw [F1.add_add_ofNat]

/-- A loaded frame word is what `init` reads there. -/
theorem frame_init {sh : Shape} {σ : Sig} {m : Machine} {o : Nat} {v : Word}
    (h : m.load (σ.fr + w o) 8 = some v) : (Sym.init 0 o 8).eval (envOf sh σ m) = v := by
  have hb : BytesAt m (σ.fr + w o) ((List.range 8).map (byteOf v)) := fun i hi => by
    simp only [List.length_map, List.length_range] at hi
    rw [load_bytes h (Nat.le_refl _) i hi]
    simp
  have := init_frame (sh := sh) (off := 0) (n := 8) hb (by simp)
  rw [Nat.add_zero] at this
  rw [this, List.drop_zero, List.take_of_length_le (by simp)]
  exact ofBytesLE_bytes8 v

/-- At a `decodeItem` return site, when item `k` decodes: the outcome's payload length word and
payload pointer word are `result40`'s. -/
theorem f2_words {d : CutData} {σ : Sig} {m : Machine} {ko k : Nat} (hpc : d.pc ≠ entry)
    (hsrc : SrcOk d = true) (hadv : advOf d = some (ko, k)) (hA : (mkCut d).A σ m) :
    ∀ c, skip k σ.payload = some c → ∀ l h p, F2.decode (σ.payload.drop c) = .success l h p →
      (Sym.init 0 (ko + 8) 8).eval (envOf d.shape σ m) = w p ∧
      TX.wordAt m (σ.fr + w ko) =
        if (σ.payload.drop c).head? = some 128 then 1 else σ.inp + w (c + h) := by
  intro c hs l h p hd
  obtain ⟨c1, before, hs1, -, hko, hres⟩ := f2_out hpc hsrc hadv hA
  rw [hs, Option.some.injEq] at hs1
  subst hs1
  have hav : Avail σ m := (facts_of_A hpc hsrc hA).common.avail
  have hrl : (F2.result40 (σ.inp + w c) (σ.payload.drop c) before).length = 40 := by
    simp [F2.result40]
  refine ⟨?_, ?_⟩
  · rw [init_frame hres (by rw [hrl]; omega), result40_len]
    simp only [F2.resultByte, hd, F2.successByte]
    have e : ∀ j ∈ List.range 8, (if 8 + j < 8 then
          byteOf (if (σ.payload.drop c).head? = some 128 then 1 else
            σ.inp + w c + BitVec.ofNat 64 h) (8 + j)
        else if 8 + j < 16 then byteOf (BitVec.ofNat 64 p) (8 + j - 8)
        else if 8 + j = 16 then (if l = true then 1 else 0)
        else if 8 + j < 24 then before.getD (8 + j) 0
        else if 8 + j < 32 then byteOf (BitVec.ofNat 64 (h + p)) (8 + j - 24)
        else if 8 + j < 34 then 0 else before.getD (8 + j) 0) =
        byteOf (BitVec.ofNat 64 p) j := by
      intro j hj
      simp only [List.mem_range] at hj
      rw [if_neg (by omega), if_pos (by omega), show 8 + j - 8 = j by omega]
    rw [List.map_congr_left e]
    exact ofBytesLE_bytes8 _
  · have hl := frame_load hav (o := ko) (by omega)
    have hb := load_bytes hl (by omega)
    apply word_of_bytes
    intro t ht
    have h1 := hb t ht
    have h2 := hres t (by rw [hrl]; omega)
    rw [h1] at h2
    simp only [Option.some.injEq] at h2
    rw [h2]
    simp only [F2.result40, List.getElem_map, List.getElem_range, F2.resultByte, hd,
      F2.successByte, if_pos ht]
    split
    · rfl
    · congr 1
      simp only [w]; rw [F1.add_add_ofNat]

/-! ## `decodeItem`'s precondition at a call -/

/-- A leaf callee's 16 bytes below DTF's frame (`sp = fr` at every call). -/
theorem stack16 {σ : Sig} {m : Machine} (hc : Common σ m) (hsp : m.reg 2 = σ.fr + w 0) :
    StackOk m 16 := by
  have hpre := hc.2.1
  have hav := hc.avail
  obtain ⟨hlo, hhi, hal⟩ := pre_sp hpre
  have hF : σ.fr.toNat = σ.S.toNat - frameBytes := fr_toNat hpre
  have hsp0 : (m.reg 2).toNat = σ.fr.toNat := by rw [hsp]; simp [w]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsp0, hF]; unfold frameBytes; omega
  · rw [hsp0, hF]; unfold Layout.ramLo stackBytes TX.stackBytes frameBytes at *; omega
  · rw [hsp0, hF]; unfold frameBytes; omega
  · intro j hj
    have := hav.stack (stackBytes - frameBytes - 16 + j) (by
      unfold stackBytes TX.stackBytes frameBytes; omega)
    rwa [show σ.S - w stackBytes + BitVec.ofNat 64 (stackBytes - frameBytes - 16 + j) =
      m.reg 2 - BitVec.ofNat 64 16 + BitVec.ofNat 64 j by
        rw [hsp]; simp only [Sig.fr, w]; unfold stackBytes TX.stackBytes frameBytes
        bv_omega] at this

theorem f2_pre_dtf {σ : Sig} {m : Machine} (hc : Common σ m) {ko c : Nat}
    (hsp : m.reg 2 = σ.fr + w 0) (hout : m.reg 10 = σ.fr + w ko) (hko : ko + 40 + 104 ≤ frameBytes)
    (hko8 : ko % 8 = 0) (hin : m.reg 11 = σ.inp + w c) (hlen : m.reg 12 = w σ.len - w c)
    (hcl : c ≤ σ.len) (hra : RetAligned m) : F2.Pre m := by
  have hpre := hc.2.1
  have hav := hc.avail
  obtain ⟨hlo, hhi, hal⟩ := pre_sp hpre
  have hF : σ.fr.toNat = σ.S.toNat - frameBytes := fr_toNat hpre
  have h2 : (σ.S - w stackBytes).toNat = σ.S.toNat - stackBytes :=
    S_sub_toNat hpre (Nat.le_refl _)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hia, -, -, -, -, -, -, -, -, -, -, hfi, -⟩ := hpre
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  have hia' : (Layout.inputLo ≤ σ.inp.toNat ∧ σ.inp.toNat + σ.len ≤ Layout.inputHi) ∨
      (Layout.ramLo ≤ σ.inp.toNat ∧ σ.inp.toNat + σ.len ≤ Layout.ramHi) := hia
  have hfi' : σ.S.toNat - stackBytes + stackBytes ≤ σ.inp.toNat ∨
      σ.inp.toNat + σ.len ≤ σ.S.toNat - stackBytes := by
    unfold TX.Apart at hfi; rw [← h2]; exact hfi
  clear hia hfi
  have hsp0 : (m.reg 2).toNat = σ.fr.toNat := by rw [hsp]; simp [w]
  have hio : (m.reg 11).toNat = σ.inp.toNat + c := by
    rw [hin]; exact toNat_add_ofNat (by
      unfold Layout.inputHi Layout.ramHi at hia'; omega)
  have hfrk : (m.reg 10).toNat = σ.fr.toNat + ko := by
    rw [hout]; exact toNat_add_ofNat (by unfold Layout.ramHi frameBytes at *; omega)
  have hl12 : (m.reg 12).toNat = σ.len - c := by
    rw [hlen]; simp only [w, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsub : (m.reg 2 - 16).toNat = σ.fr.toNat - 16 := by
    rw [BitVec.toNat_sub, hsp0]
    rw [show (16 : Word).toNat = 16 from rfl]
    unfold Layout.ramLo stackBytes TX.stackBytes frameBytes at *; omega
  refine ⟨hc.2.2.1, stack16 hc hsp, hra, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hio, hl12]
    simp only [Machine.readable, Machine.inRange, Layout.rodataLo, Layout.rodataHi,
      Layout.inputLo, Layout.inputHi, Layout.ramLo, Layout.ramHi, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    unfold Layout.inputLo Layout.inputHi Layout.ramLo Layout.ramHi at hia'
    omega
  · intro j hj
    rw [hl12] at hj
    have := input_present hav (j := c + j) (by omega)
    rwa [hin, show σ.inp + w c + BitVec.ofNat 64 j = σ.inp + BitVec.ofNat 64 (c + j) by
      simp only [w]; rw [F1.add_add_ofNat]]
  · rw [hfrk]
    simp only [Machine.writable, Machine.inRange, Layout.ramLo, Layout.ramHi,
      Bool.and_eq_true, decide_eq_true_eq]
    unfold Layout.ramLo Layout.ramHi stackBytes TX.stackBytes frameBytes at *; omega
  · rw [hfrk, hF]; unfold frameBytes at *; omega
  · intro j hj
    rw [hout, show σ.fr + w ko + BitVec.ofNat 64 j = σ.fr + BitVec.ofNat 64 (ko + j) by
      simp only [w]; rw [F1.add_add_ofNat]]
    exact stack_present hav (by unfold frameBytes at *; omega)
  · unfold Fn.Disjoint; simp only; rw [hio, hfrk, hl12, hF]
    unfold stackBytes TX.stackBytes frameBytes at *; omega
  · unfold Fn.Disjoint; simp only; rw [hio, hl12, hsub, hF]
    unfold stackBytes TX.stackBytes frameBytes at *; omega
  · have h16 : 16 ≤ σ.fr.toNat := by
      rw [hF]; simp only [Layout.ramLo, stackBytes, TX.stackBytes, frameBytes] at hlo ⊢; omega
    unfold Fn.Disjoint; simp only; rw [hfrk, hsub]; omega

/-! ## `txAccessList`'s precondition at a call -/

/-- `TX.Pre` at a call with `sp = fr`, the result slot `fr + ko` (24 bytes) and the `rest` slot
`fr + ro` (16 bytes) below the save area and apart, `rest` holding `{inp + c, len - c}`, the
input `payload.drop c` in TX's domain, and DTF's live list. -/
theorem tx_pre_dtf {σ : Sig} {m : Machine} (hc : Common σ m) {ko ro c : Nat}
    (hsp : m.reg 2 = σ.fr + w 0) (hres : m.reg 10 = σ.fr + w ko) (hao : m.reg 11 = σ.ao + w 0)
    (hrst : m.reg 12 = σ.fr + w ro) (hko : ko + 24 + 104 ≤ frameBytes)
    (hro : ro + 16 + 104 ≤ frameBytes) (hko8 : ko % 8 = 0) (hro8 : ro % 8 = 0)
    (hkr : ko + 24 ≤ ro ∨ ro + 16 ≤ ko)
    (hp : TX.wordAt m (σ.fr + w ro) = σ.inp + w c)
    (hl : TX.wordAt m (σ.fr + w (ro + 8)) = w σ.len - w c) (hcl : c ≤ σ.len)
    (hdom : TX.Domain (σ.payload.drop c)) (hra : RetAligned m) {L X : List (Word × Nat)}
    (hlive : Live σ m L X) : TX.Pre σ.A ⟨σ.payload.drop c, L⟩ m := by
  have hpre := hc.2.1
  have hav := hc.avail
  have hS := pre_sp hpre
  have hF : σ.fr.toNat = σ.S.toNat - frameBytes := fr_toNat hpre
  have hst : (σ.S - w stackBytes).toNat = σ.S.toNat - stackBytes :=
    S_sub_toNat hpre (Nat.le_refl _)
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  have hplen := payload_len hpre
  have eko : (σ.fr + w ko).toNat = σ.fr.toNat + ko := fr_add_toNat hpre (by omega)
  have ero : (σ.fr + w ro).toNat = σ.fr.toNat + ro := fr_add_toNat hpre (by omega)
  have hP : ∀ a, InRange σ.res resultBytes a ∨ InRange σ.ao 16 a ∨ InRange σ.inp σ.len a ∨
      InRange (σ.S - w stackBytes) stackBytes a ∨ InRange TX.scratch 8 a →
      ¬ σ.A.Priv σ.g.L a := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- the entry's separation facts, kept folded (`omega` would split every disjunction)
  obtain ⟨-, -, -, -, -, haoR, hao8, haoS, -, -, hia, -, -, -, -, -, -, -, d3, -, d5, d6,
    -, d8, d9, d10, -⟩ := hpre
  have hia' : TX.InputArea σ.inp σ.len := hia
  have haoR' : Layout.ramLo ≤ σ.ao.toNat ∧ σ.ao.toNat + 16 ≤ Layout.ramHi := haoR
  have hao8' : σ.ao.toNat % 8 = 0 := hao8
  have d5' : TX.Apart (σ.S - w stackBytes) stackBytes σ.ao 16 := d5
  have d6' : TX.Apart (σ.S - w stackBytes) stackBytes σ.inp σ.len := d6
  have d3' : TX.Apart σ.inp σ.len σ.ao 16 := d3
  have d8' : TX.Apart TX.scratch 8 σ.ao 16 := d8
  have d9' : TX.Apart TX.scratch 8 σ.inp σ.len := d9
  have d10' : TX.Apart TX.scratch 8 (σ.S - w stackBytes) stackBytes := d10
  clear hia haoR hao8 d3 d5 d6 d8 d9 d10
  have hscr : TX.scratch.toNat = Layout.extraParams := rfl
  have e8 : σ.fr + w ro + 8 = σ.fr + w (ro + 8) := by
    rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl]; simp only [w]; rw [F1.add_add_ofNat]
  have hsp0 : σ.fr + w 0 = σ.fr := by simp [w]
  have hao0 : σ.ao + w 0 = σ.ao := by simp [w]
  have efr : σ.fr - BitVec.ofNat 64 TX.stackBytes = σ.S - w stackBytes := by
    simp only [Sig.fr, w, frameBytes, stackBytes]; bv_omega
  have einp : (σ.inp + w c).toNat = σ.inp.toNat + c :=
    toNat_add_ofNat (by unfold TX.InputArea RamRange Layout.inputHi Layout.ramHi at hia'; omega)
  have elen : (w σ.len - w c).toNat = σ.len - c := by
    simp only [w, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [hsp0] at hsp
  rw [hao0] at hao
  unfold TX.Pre
  simp only [hsp, hres, hao, hrst, e8, hp, hl, efr, elen, List.length_drop, hplen]
  have hfa : ∀ {o j : Nat}, o + j < frameBytes →
      (m.mem (σ.fr + w o + BitVec.ofNat 64 j)).isSome := fun {o j} h => by
    rw [show σ.fr + w o + BitVec.ofNat 64 j = σ.fr + BitVec.ofNat 64 (o + j) by
      simp only [w]; rw [F1.add_add_ofNat]]
    exact stack_present hav h
  have hnp : ∀ a, InRange (σ.S - w stackBytes) stackBytes a → ¬ σ.A.Priv L a := fun a h hP' =>
    hP a (.inr (.inr (.inr (.inl h)))) (priv_sub hc.2.1 hlive hP')
  have hsb : stackBytes = 1584 := rfl
  have hfb : frameBytes = 880 := rfl
  have htsb : TX.stackBytes = 704 := rfl
  have hfS : σ.fr.toNat + 880 = σ.S.toNat := by
    rw [hF]; simp only [hfb, stackBytes, TX.stackBytes] at hS ⊢; omega
  refine ⟨hc.2.2.1, ?_, hra, ?_, ?_, fun j hj => hfa (by omega), ?_, hao8', ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, input_bytes hav hcl, trivial, hdom, hc.2.2.2.2.2.2.1, hlive.1, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha hPa => ?_⟩
  · refine ⟨?_, ?_, ?_, fun j hj => ?_⟩
    · rw [hsp, hF]; unfold frameBytes stackBytes at *; omega
    · rw [hsp, hF]; unfold frameBytes stackBytes TX.stackBytes at *; omega
    · rw [hsp, hF]; unfold frameBytes stackBytes at *; omega
    · rw [hsp, efr]; exact hav.stack j (by unfold stackBytes; omega)
  · unfold RamRange; rw [eko, hF]
    simp only [frameBytes, stackBytes, TX.stackBytes, Layout.ramLo, Layout.ramHi] at hko hS ⊢
    omega
  · rw [eko, hF]; unfold frameBytes at *; omega
  · exact haoR'
  · rw [load_congr (m := σ.m) fun t ht => hav.ao (by omega)]; exact haoS
  · exact common_vtable hav
  · unfold RamRange; rw [ero, hF]
    simp only [frameBytes, stackBytes, TX.stackBytes, Layout.ramLo, Layout.ramHi] at hro hS ⊢
    omega
  · rw [ero, hF]; unfold frameBytes at *; omega
  · rw [frame_load hav (by omega)]; rfl
  · rw [frame_load hav (by omega)]; rfl
  · unfold TX.InputArea RamRange at hia' ⊢; rw [einp]; omega
  -- the fifteen `Apart`s, each from at most one of the entry's
  all_goals try (unfold TX.Apart; simp only [eko, ero, einp, hst, hscr])
  all_goals first
    | omega
    | (have := d5'; unfold TX.Apart at this; omega)
    | (have := d6'; unfold TX.Apart at this; omega)
    | (have := d3'; unfold TX.Apart at this; omega)
    | (have := d8'; unfold TX.Apart at this; omega)
    | (have := d9'; unfold TX.Apart at this; omega)
    | (have := d10'; unfold TX.Apart at this; omega)
    | skip
  -- the owned ranges are not the allocator's
  have hP' := priv_sub hc.2.1 hlive hPa
  rcases ha with h | h | h | h | h | h
  · exact hnp a (by unfold InRange at h ⊢; rw [hst]; rw [eko] at h; omega) hPa
  · exact hP a (.inr (.inl h)) hP'
  · exact hnp a (by unfold InRange at h ⊢; rw [hst]; rw [ero] at h; omega) hPa
  · exact hP a (.inr (.inr (.inl (by unfold InRange at h ⊢; rw [einp] at h; omega)))) hP'
  · exact hnp a (by unfold InRange at h ⊢; rw [hst]; rw [hst] at h; omega) hPa
  · exact hP a (.inr (.inr (.inr (.inr h)))) hP'

/-- TX consumes at most its input. -/
theorem allowed_le {input : List Byte} {cls : TX.OutcomeClass} {n : Nat}
    (h : TX.OutcomeAllowed input cls n) : n ≤ input.length := by
  cases cls with
  | ok es =>
    simp only [TX.OutcomeAllowed, TX.candidate, TX.walk] at h
    split at h
    · next hh p hd =>
      split at h
      · simp only [TX.Candidate.accepted.injEq] at h
        rw [← h.2]; exact decode_consumed_le hd
      · cases h
    · cases h
  | invalidInput =>
    obtain ⟨-, rfl⟩ := h
    simp only [TX.candidate, TX.walk]
    split
    · next hh p hd => split <;> simp [TX.candidateConsumed, decode_consumed_le hd]
    · simp [TX.candidateConsumed]
  | allocationFailure =>
    obtain ⟨hh, p, hd, -, rfl⟩ := h
    exact decode_consumed_le hd

/-! ## The generic leaf -/

/-- The advance a leaf may use: the source's outcome, when the leaf's conditions say its error
halfword is zero. -/
def advUse (d : CutData) (l : Leaf) : Option (Nat × Nat) :=
  match advOf d with
  | some (ko, k) =>
    if l.conds.contains (.eq (.init 0 (ko + 32) 2) (.lit 0)) then some (ko, k) else none
  | none => none

/-- `r'` (in the leaf state `S'`) holds what `r` held (in `S`), or that advanced by one item. -/
def locFrom (S S' : SState) (adv : Option (Nat × Nat)) (r r' : RestLoc) : Bool :=
  r.loc.fine && r'.loc.fine && r.len == r'.len &&
    ((r.k == r'.k && r'.loc.sym S' == r.loc.sym S) ||
     match adv with
     | some (ko, k) => r.k == k && r'.k == k + 1 &&
         r'.loc.sym S' == .bin (if r.len then .sub else .add) (r.loc.sym S) (.init 0 (ko + 24) 8)
     | none => false)

def restFrom (S S' : SState) (adv : Option (Nat × Nat)) (rs rs' : List RestLoc) : Bool :=
  rs'.all fun r' => rs.any fun r => locFrom S S' adv r r'

/-- The target's `rest` length location against a source length location of the same item count
as the source's first (all of them hold the same length, `RestOk`). -/
def lenFrom (S S' : SState) (adv : Option (Nat × Nat)) (rs kr rs' : List RestLoc) : Bool :=
  match rs'.find? (·.len) with
  | none => true
  | some r' => match rs.find? (·.len) with
    | some r => kr.contains r && kr.any fun r0 => r0.len && r0.k == r.k && locFrom S S' adv r0 r'
    | none => false

/-! ## `rest` after an accepted access list (TX return sites) -/

/-- A TX call site: the frame offsets of TX's result and of the `rest` slice it moves. -/
def txSite (s : Site) : Option (Nat × Nat) :=
  if s.kind = .tx then
    match regFr s 10, regFr s 12 with
    | some ko, some ro => some (ko, ro)
    | _, _ => none
  else none

theorem txSite_spec {s : Site} {ko ro : Nat} (h : txSite s = some (ko, ro)) :
    s.kind = .tx ∧ regFr s 10 = some ko ∧ regFr s 12 = some ro := by
  unfold txSite at h
  split at h
  · next hk =>
    split at h
    · next a b ha hb =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hk, ha, hb⟩
    · cases h
  · cases h

/-- A return-site `rest` location of the slice TX moved, one item on from the call's, whose two
words the call site locates. -/
def txLoc (s : Site) (ro : Nat) (r : RestLoc) : Bool :=
  decide (0 < r.k) &&
    (r == ⟨.slot ro, false, r.k⟩ || r == ⟨.slot (ro + 8), true, r.k⟩) &&
    s.rest.contains ⟨.slot ro, false, r.k - 1⟩ && s.rest.contains ⟨.slot (ro + 8), true, r.k - 1⟩

/-- The return site's moved `rest` locations, for a leaf that tests TX's error halfword zero. -/
def txRest (d : CutData) (l : Leaf) : List RestLoc :=
  match d.site with
  | some s =>
    match txSite s with
    | some (ko, ro) =>
      if d.plain = false ∧ l.conds.contains (.eq (.init 0 (ko + 16) 2) (.lit 0)) then
        d.rest.filter (txLoc s ro)
      else []
    | none => []
  | none => []

/-- The source's `rest` locations a leaf may use. -/
def srcRest (d : CutData) (l : Leaf) : List RestLoc := kRest d ++ txRest d l

theorem bytes_unique {m : Machine} {a : Word} {xs ys : List Byte} (hx : BytesAt m a xs)
    (hy : BytesAt m a ys) (hl : xs.length = ys.length) : xs = ys :=
  List.ext_getElem hl fun i h1 h2 => by
    have e := (hx i h1).symm.trans (hy i h2)
    simpa using e

/-- TX's result word at a frame offset is three: its halfword reads three. -/
theorem init_three {sh : Shape} {σ : Sig} {m : Machine} {o : Nat}
    (h : m.load (σ.fr + w o) 8 = some 3) : (Sym.init 0 o 2).eval (envOf sh σ m) = 3 := by
  have hb : BytesAt m (σ.fr + w o) ((List.range 8).map (byteOf 3)) := fun i hi => by
    simp only [List.length_map, List.length_range] at hi
    rw [load_bytes h (Nat.le_refl _) i hi]
    simp
  have := init_frame (sh := sh) (off := 0) (n := 2) hb (by simp)
  rw [Nat.add_zero] at this
  rw [this]
  decide

/-- A moved `rest` location after TX: `rest` one item on, and that item is TX's accepted access
list. -/
theorem tx_rest_al {d : CutData} {l : Leaf} {σ : Sig} {m : Machine} (hpc : d.pc ≠ entry)
    (hA : (mkCut d).A σ m) (hc : ∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true) :
    ∀ r ∈ txRest d l, (∃ c, skip r.k σ.payload = some c ∧
      r.loc.word σ m = if r.len then w σ.len - w c else σ.inp + w c) ∧
      ∃ c0 es n, skip (r.k - 1) σ.payload = some c0 ∧
        TX.candidate (σ.payload.drop c0) = .accepted es n := by
  intro r hr
  unfold txRest at hr
  split at hr
  case h_2 => cases hr
  next s hs =>
  split at hr
  case h_2 => cases hr
  next ko ro hts =>
  split at hr
  case isFalse => cases hr
  next hcond =>
  obtain ⟨hpl, hcond⟩ := hcond
  obtain ⟨hkind, hko, hro⟩ := txSite_spec hts
  obtain ⟨-, hloc⟩ := List.mem_filter.mp hr
  simp only [txLoc, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.contains_iff_mem] at hloc
  obtain ⟨⟨⟨hk0, hrl⟩, hp⟩, hn⟩ := hloc
  simp only [mkCut, if_neg hpc, ACut, hs, hpl, Bool.false_eq_true, false_and, false_or,
    Option.some.injEq, exists_eq_left'] at hA
  obtain ⟨mc, x, hsite, hpost⟩ := hA
  have hcm := hsite.2.1
  have hav := hcm.avail
  have hlen := payload_len hcm.2.1
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  have hres : mc.reg 10 = σ.fr + w ko := hsite.2.2.1.1 _ (lookup_mem (regFr_spec hko)) _ rfl
  have hrst : mc.reg 12 = σ.fr + w ro := hsite.2.2.1.1 _ (lookup_mem (regFr_spec hro)) _ rfl
  -- `rest` at the call
  obtain ⟨c0, hs0, hw0⟩ := hsite.2.2.2.2.1 _ hp
  obtain ⟨c1, hs1, hw1⟩ := hsite.2.2.2.2.1 _ hn
  rw [hs0, Option.some.injEq] at hs1
  subst hs1
  simp only [Loc.word, Bool.false_eq_true, if_false, if_true] at hw0 hw1
  have hcl : c0 ≤ σ.len := by have := skip_le hs0; omega
  have hr8 : mc.reg 12 + 8 = σ.fr + w (ro + 8) := by
    rw [hrst, show (8 : Word) = BitVec.ofNat 64 8 from rfl]; simp only [w]
    rw [F1.add_add_ofNat]
  -- TX's input is the payload after `c0`
  have hidx := hsite.2.2.2.2.2.1
  rw [hkind] at hidx
  obtain ⟨hpre, -⟩ := hidx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hib, hil, -⟩ := hpre
  rw [hrst] at hib
  rw [hr8] at hil
  rw [hw0] at hib
  rw [hw1] at hil
  have hil' : x.2.2.input.length = σ.len - c0 := by
    rw [hil]; simp only [w, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hin : x.2.2.input = σ.payload.drop c0 :=
    bytes_unique hib (input_bytes hav hcl) (by rw [hil', List.length_drop, hlen])
  -- TX's outcome
  obtain ⟨hq, -⟩ := hpost
  replace hq : TX.Post σ.A x.2.2 mc m := by rw [hkind] at hq; exact hq
  obtain ⟨-, -, -, cls, consumed, hallow, hl0, hl8, himg⟩ := hq
  simp only at hl0 hl8 himg
  have hok : ∃ h p es, F2.decode (σ.payload.drop c0) = .success true h p ∧
      consumed = TX.itemConsumed h p ∧ TX.candidate (σ.payload.drop c0) = .accepted es consumed := by
    cases cls with
    | ok es =>
      have hc' : TX.candidate (σ.payload.drop c0) = .accepted es consumed := by
        rw [← hin]; exact hallow
      simp only [TX.OutcomeAllowed, TX.candidate, TX.walk, hin] at hallow
      split at hallow
      · next h p hd =>
        split at hallow
        · simp only [TX.Candidate.accepted.injEq] at hallow
          exact ⟨h, p, es, hd, hallow.2.symm, hc'⟩
        · cases hallow
      · cases hallow
    | invalidInput | allocationFailure =>
      exfalso
      obtain ⟨-, -, h3, -⟩ := himg
      rw [hres, show σ.fr + w ko + 16 = σ.fr + w (ko + 16) by
        rw [show (16 : Word) = BitVec.ofNat 64 16 from rfl]; simp only [w]
        rw [F1.add_add_ofNat]] at h3
      have := hc _ (List.contains_iff_mem.mp hcond)
      simp only [SBool.eval, Sym.eval_lit, beq_iff_eq, init_three h3] at this
      exact absurd this (by decide)
  obtain ⟨h, p, es, hd, rfl, hcand⟩ := hok
  have hskip := skip_snoc hs0 hd
  rw [show r.k - 1 + 1 = r.k by omega] at hskip
  refine ⟨⟨c0 + TX.itemConsumed h p, hskip, ?_⟩, c0, es, _, hs0, hcand⟩
  rcases hrl with e | e <;> rw [e] <;>
    simp only [Loc.word, Bool.false_eq_true, if_false, if_true, TX.wordAt]
  · rw [← hrst, hl0, hrst, hw0]
    simp only [Option.getD_some, w]
    rw [F1.add_add_ofNat]
  · rw [← hr8, hl8, hr8, hw1]
    simp only [Option.getD_some, w]
    bv_omega

theorem tx_rest {d : CutData} {l : Leaf} {σ : Sig} {m : Machine} (hpc : d.pc ≠ entry)
    (hA : (mkCut d).A σ m) (hc : ∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true) :
    RestOk σ m (txRest d l) := fun r hr => (tx_rest_al hpc hA hc r hr).1

/-- What a leaf of the source cut `d` ending in `m'` knows. -/
structure Ctx (d : CutData) (l : Leaf) (σ : Sig) (m m' : Machine) : Prop where
  F : Facts d σ m
  wf : Env.WF (envOf d.shape σ m) d.shape.S
  hm : Match (envOf d.shape σ m) d.shape.S m
  hS : BaseRegs d.shape.S
  wf' : Env.WF (envOf d.shape σ m) l.S
  hm' : Match (envOf d.shape σ m) l.S m'
  hS' : BaseRegs l.S
  so : SameOutside (InWritable (envOf d.shape σ m) d.shape.S) m m'
  low : writesLow l.S = true
  adv : ∀ ko k, advUse d l = some (ko, k) →
    AdvOk d σ m ko k ∧ (Sym.init 0 (ko + 32) 2).eval (envOf d.shape σ m) = 0
  rest : RestOk σ m (srcRest d l)

theorem locFrom_sound {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {r r' : RestLoc} (hr : r ∈ srcRest d l)
    (h : locFrom d.shape.S l.S (advUse d l) r r' = true) :
    (∃ c, skip r'.k σ.payload = some c ∧
      r'.loc.word σ m' = if r'.len then w σ.len - w c else σ.inp + w c) ∧
    (r'.len = true → (r'.loc.word σ m').toNat ≤ (r.loc.word σ m).toNat) := by
  simp only [locFrom, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hf, hf'⟩, hlen⟩, h⟩ := h
  obtain ⟨c, hs, hw⟩ := C.rest r hr
  have e' := loc_word_eval C.wf' C.hm' C.hS' hf'
  have e := loc_word_eval C.wf C.hm C.hS hf
  rcases h with ⟨hk, hsym⟩ | h
  · rw [e', hsym, ← e]
    exact ⟨⟨c, hk ▸ hs, hlen ▸ hw⟩, fun _ => Nat.le_refl _⟩
  · split at h
    · next ko k hadv =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hk, hk'⟩, hsym⟩ := h
      obtain ⟨hA, herr⟩ := C.adv ko k hadv
      obtain ⟨ic, hs', hic⟩ := hA c (hk ▸ hs) herr
      have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
      have hcl := skip_le hs'
      rw [payload_len C.F.common.2.1] at hcl
      rw [e', hsym]
      simp only [Sym.eval_bin, hic, ← e, hw, hk']
      rw [← hlen]
      refine ⟨⟨c + ic, hs', ?_⟩, fun hl => ?_⟩
      · cases r.len
        · simp only [Bool.false_eq_true, if_false, BinOp.eval, w]; rw [F1.add_add_ofNat]
        · simp only [if_true, BinOp.eval, w]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega
      · rw [hl]
        simp only [if_true, BinOp.eval, w, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
    · cases h

theorem restFrom_sound {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {rs' : List RestLoc} (h : restFrom d.shape.S l.S (advUse d l) (srcRest d l) rs' = true) :
    RestOk σ m' rs' := fun r' hr' => by
  simp only [restFrom, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨r, hr, hl⟩ := h r' hr'
  exact (locFrom_sound C hr hl).1

theorem lenFrom_sound {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {rs' : List RestLoc}
    (h : lenFrom d.shape.S l.S (advUse d l) d.rest (srcRest d l) rs' = true) :
    (match rs'.find? (·.len) with
      | some r => (r.loc.word σ m').toNat
      | none => 0) ≤ restLen d σ m := by
  unfold lenFrom at h
  unfold restLen
  split at h
  · next hn => rw [hn]; exact Nat.zero_le _
  · next r' h' =>
    split at h
    · next r hr =>
      rw [h', hr]
      have hl' : r'.len = true := by have := List.find?_some h'; simpa using this
      have hrl : r.len = true := by have := List.find?_some hr; simpa using this
      simp only [Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq] at h
      obtain ⟨hrk, r0, hr0, ⟨hl0, hk0⟩, h0⟩ := h
      have hle := (locFrom_sound C hr0 h0).2 hl'
      obtain ⟨c0, hs0, hw0⟩ := C.rest r0 hr0
      obtain ⟨c, hs, hw⟩ := C.rest r hrk
      rw [hk0, hs] at hs0
      simp only [Option.some.injEq] at hs0
      subst hs0
      rw [hw0, hl0] at hle
      show (r'.loc.word σ m').toNat ≤ (r.loc.word σ m).toNat
      rw [hw, hrl]
      exact hle
    · cases h

/-- The target shape holds at the end of a leaf whose state carries it syntactically. -/
theorem shapeOk_of_holds {sh0 sh : Shape} {σ : Sig} {m m' : Machine} {S' : SState}
    (hwf' : Env.WF (envOf sh0 σ m) S') (hm' : Match (envOf sh0 σ m) S' m')
    (hR : S'.regions[0]? = some frameR) (hfine : sh.Fine = true)
    (hsh : shapeHolds S' sh = true) : ShapeOk σ sh m' := by
  simp only [shapeHolds, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq] at hsh
  simp only [Shape.Fine, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfine
  refine ⟨fun p hp v hv => ?_, fun p hp v hv => ?_⟩
  · rcases hsh.1 p hp with h | h
    · rw [Val.isWord_of hv] at h; cases h
    · have hi := (hfine.1 p hp).1
      have e : (Fin.ofNat 32 p.1 : Fin 32) = ⟨p.1, hi⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt hi])
      rw [e, ← hm'.regs ⟨p.1, hi⟩]
      show (S'.reg p.1).eval _ = v
      rw [h]
      exact Val.sym_eval 0 hv
  · rcases hsh.2 p hp with h | h
    · rw [Val.isWord_of hv] at h; cases h
    · have ho := (hfine.2 p hp).1.2
      have := load_cst hwf' hm' hR (by rw [envOf_size0]; exact ho)
      rw [env_base0, h, Val.sym_eval 0 hv] at this
      exact this

/-- The target's facts at the end of the leaf. -/
theorem target_facts {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {sh : Shape} {arms : List Nat} {rs : List RestLoc} (hfine : sh.Fine = true)
    (hsh : shapeHolds l.S sh = true) (harms : armsKeep d.arms arms = true)
    (hrest : restFrom d.shape.S l.S (advUse d l) (srcRest d l) rs = true) :
    Common σ m' ∧ ShapeOk σ sh m' ∧ ArmOk σ arms ∧ RestOk σ m' rs :=
  ⟨common_leaf C.F.common C.wf C.hS C.hS' C.hm' C.so C.low,
    shapeOk_of_holds C.wf' C.hm' (by rw [C.hS']; rfl) hfine hsh,
    armOk_keep harms C.F.arms, restFrom_sound C hrest⟩

/-- DTF's blocks at the end of the leaf: the source's live list. -/
theorem target_live {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m') :
    ∃ L Xo Xl, Live σ m' L (Xo ++ Xl) := by
  obtain ⟨L, Xo, Xl, hlive⟩ := C.F.heap
  exact ⟨L, Xo, Xl, (live_leaf C.F.common C.wf C.hS C.hS' C.hm' C.so hlive).1⟩

/-- A return-site `rest` location keeps its value across the call. -/
theorem ret_loc_keep {d : CutData} {s : Site} {σ : Sig} {x : Idx} {r : Nat} {mc m : Machine}
    (hk : s.kind.SiteFine s = true) (hsite : SiteA s r σ x mc)
    (hpost : (calleeOf s.kind).Post σ x mc m) (hrr : restRet d s = true) {r0 : RestLoc}
    (hr : r0 ∈ d.rest) : r0.loc.word σ m = r0.loc.word σ mc := by
  obtain ⟨hret, -, hkeep⟩ := ret_common hk hsite hpost
  simp only [restRet, retKeep, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hrr
  obtain ⟨-, hloc⟩ := hrr r0 hr
  revert hloc
  cases r0.loc with
  | reg i =>
    intro hloc
    simp only [decide_eq_true_eq] at hloc
    exact hret.2 _ hloc
  | slot o =>
    intro hloc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hloc
    simp only [Loc.word, TX.wordAt]
    rw [hkeep o hloc.1 hloc.2]

/-- A leaf's target cut. -/
def targetOf (pc : Nat) : Option CutData := table.find? (·.pc = pc)

/-- A call's budget: the callee's bound and the return site's constant part. -/
def budgetCall (pc pc' b steps : Nat) : Bool :=
  match (budgetAt pc').2 with
  | .none => decide (b + (budgetAt pc').1 + steps ≤ (budgetAt pc).1)
  | _ => false

/-! ## Byte-loop cursors -/

/-- The cursor and end registers of a byte-loop head. -/
def beOf : Inner → Option (Nat × Nat)
  | .be cur fin => some (cur, fin)
  | _ => none

theorem beOf_spec {i : Inner} {cur fin : Nat} (h : beOf i = some (cur, fin)) :
    i = .be cur fin := by
  cases i with
  | be a b =>
    simp only [beOf, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1, h.2]
  | _ => simp [beOf] at h

/-- A symbolic value as the payload base plus `x`. -/
def inpOf (s : Sym) : Option Sym :=
  match s with
  | .bin op a x => if op = .add ∧ a = .ptr 3 0 then some x else none
  | _ => none

theorem inpOf_spec {s x : Sym} (h : inpOf s = some x) : s = .bin .add (.ptr 3 0) x := by
  unfold inpOf at h
  split at h
  · next op a y =>
    split at h
    · next hc =>
      obtain ⟨rfl, rfl⟩ := hc
      simp only [Option.some.injEq] at h
      rw [h]
    · cases h
  · cases h

/-- Register `i` of `S` as the payload base plus `x`. -/
def inpIdx (S : SState) (i : Nat) : Option Sym := inpOf (S.reg i)

theorem inpIdx_spec {S : SState} {i : Nat} {x : Sym} (h : inpIdx S i = some x) :
    S.reg i = .bin .add (.ptr 3 0) x := inpOf_spec h

theorem reg_eval {env : Env} {S : SState} {mm : Machine} (hm : Match env S mm) {i : Nat}
    (hi : i < 32) : mm.reg (Fin.ofNat 32 i) = (S.reg i).eval env := by
  have := hm.regs ⟨i, hi⟩
  have e : (Fin.ofNat 32 i : Fin 32) = ⟨i, hi⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt hi])
  rw [e, ← this]

theorem env_size3 (sh : Shape) (σ : Sig) (m : Machine) : (envOf sh σ m).size 3 = σ.len := by
  simp [envOf, entryEnv, Env.size, regionsOf]

theorem sub_inp (a : Word) {c e : Nat} (hce : c ≤ e) (he : e < 2 ^ 64) :
    (a + w e - (a + w c)).toNat = e - c := by
  rw [show a + w e - (a + w c) = w e - w c by bv_omega]
  simp only [w, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A byte-loop head reached only by jumps and branches has its cursor. -/
theorem cur_of_A {d : CutData} {σ : Sig} {m : Machine} (hpc : d.pc ≠ entry)
    (hs : d.site = none) (hA : (mkCut d).A σ m) : CurOk σ m (budgetAt d.pc).2 := by
  simp only [mkCut, if_neg hpc, ACut, hs, reduceCtorEq, false_and, exists_false,
    or_false] at hA
  exact hA.2.2.2.2.2.2.2.1

/-- The cursor of the source, as the payload offset `c` its index `x` evaluates to. -/
theorem cur_idx {d : CutData} {σ : Sig} {m : Machine} (hpc : d.pc ≠ entry) (hs : d.site = none)
    (hA : (mkCut d).A σ m) (hm : Match (envOf d.shape σ m) d.shape.S m) {cur fin : Nat}
    (hbe : beOf (budgetAt d.pc).2 = some (cur, fin)) (hc32 : cur < 32) {x : Sym}
    (hx : inpIdx d.shape.S cur = some x) :
    ∃ c e, x.eval (envOf d.shape σ m) = w c ∧ m.reg (Fin.ofNat 32 cur) = σ.inp + w c ∧
      m.reg (Fin.ofNat 32 fin) = σ.inp + w e ∧ c < e ∧ e ≤ σ.len ∧ e ≤ c + 32 := by
  have hcur := cur_of_A hpc hs hA
  rw [beOf_spec hbe] at hcur
  obtain ⟨c, e, h1, h2, hlt, hle, h32⟩ := hcur
  refine ⟨c, e, ?_, h1, h2, hlt, hle, h32⟩
  have h := reg_eval hm hc32
  rw [inpIdx_spec hx, h1] at h
  simp only [Sym.eval, BinOp.eval, env_base3] at h
  simp at h
  bv_omega

/-- An obligation of a byte-loop head's leaf: the read at the cursor is inside the payload. -/
def curObl (d : CutData) (o : Oblig) : Bool :=
  d.site.isNone && match beOf (budgetAt d.pc).2 with
    | some (cur, _) => decide (cur < 32) && match inpIdx d.shape.S cur with
      | some x => o == .inBounds 3 0 x 1 1
      | none => false
    | none => false

theorem curObl_holds {d : CutData} {σ : Sig} {m : Machine} (hpc : d.pc ≠ entry)
    (hA : (mkCut d).A σ m) (hm : Match (envOf d.shape σ m) d.shape.S m) {o : Oblig}
    (h : curObl d o = true) : o.holds (envOf d.shape σ m) := by
  unfold curObl at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨hs, h⟩ := h
  split at h
  case h_2 => cases h
  next cur fin hbe =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hc32, h⟩ := h
  split at h
  case h_2 => cases h
  next x hx =>
  simp only [beq_iff_eq] at h
  subst h
  obtain ⟨c, e, hxc, -, -, hlt, hle, -⟩ := cur_idx hpc hs hA hm hbe hc32 hx
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  simp only [Oblig.holds, env_size3, hxc, w, BitVec.toNat_ofNat]
  omega

/-- A leaf from a byte-loop head back to it: the cursor advances by one byte, the end is kept,
and the leaf's condition says they differ. -/
def stepOk (d : CutData) (l : Leaf) (pc' steps : Nat) : Bool :=
  d.site.isNone && match beOf (budgetAt d.pc).2 with
    | some (cur, fin) =>
      beOf (budgetAt pc').2 == some (cur, fin) && decide (cur < 32) && decide (fin < 32) &&
      match inpIdx d.shape.S cur with
      | some x => l.S.reg cur == .bin .add (.ptr 3 1) x && l.S.reg fin == d.shape.S.reg fin &&
          l.conds.contains (.ne (l.S.reg cur) (l.S.reg fin)) &&
          decide ((budgetAt pc').1 + steps ≤ (budgetAt d.pc).1 + 20)
      | none => false
    | none => false

/-- The bound `b` a condition `b ≥ len` of the leaf puts on the outcome's payload length. -/
def lenBound (conds : List SBool) (ko : Nat) : Option Nat :=
  conds.findSome? fun c => match c with
    | .geu (.lit b) x => if x = .init 0 (ko + 8) 8 then some b else none
    | _ => none

theorem lenBound_spec {conds : List SBool} {ko b : Nat} (h : lenBound conds ko = some b) :
    SBool.geu (.lit b) (.init 0 (ko + 8) 8) ∈ conds := by
  obtain ⟨c, hc, hf⟩ := List.exists_of_findSome?_eq_some h
  split at hf
  · next b' x =>
    split at hf
    · next hx =>
      simp only [Option.some.injEq] at hf
      subst hf hx
      exact hc
    · cases hf
  · cases hf

/-- A leaf from a `decodeItem` return site into a byte loop over the outcome's payload: the
cursor is the payload pointer at `ko`, the end that plus the payload length at `ko + 8`, which
the leaf's conditions say is nonzero and at most `b ≤ 32`. -/
def entryOk (d : CutData) (l : Leaf) (adv : Option (Nat × Nat)) (pc' steps : Nat) : Bool :=
  match adv, beOf (budgetAt pc').2 with
  | some (ko, _), some (cur, fin) =>
    decide (cur < 32) && decide (fin < 32) && decide (ko + 8 ≤ frameBytes) &&
    l.S.reg cur == (Loc.slot ko).sym d.shape.S &&
    l.S.reg fin == .bin .add ((Loc.slot ko).sym d.shape.S) (.init 0 (ko + 8) 8) &&
    l.conds.contains (.ne (.init 0 (ko + 8) 8) (.lit 0)) &&
    match lenBound l.conds ko with
    | some b => decide (b ≤ 32) && decide ((budgetAt pc').1 + 20 * b + steps ≤ (budgetAt d.pc).1)
    | none => false
  | _, _ => false

/-- The target's cursor and budget: no inner budget (`budgetKeep`), the source's loop
(`stepOk`) or a loop entered from a `decodeItem` outcome (`entryOk`). -/
def tgtOk (d : CutData) (l : Leaf) (pc' : Nat) : Bool :=
  budgetKeep d.pc pc' (l.S.steps - d.shape.S.steps) ||
    stepOk d l pc' (l.S.steps - d.shape.S.steps) ||
    entryOk d l (advUse d l) pc' (l.S.steps - d.shape.S.steps)

theorem advUse_spec {d : CutData} {l : Leaf} {ko k : Nat} (h : advUse d l = some (ko, k)) :
    advOf d = some (ko, k) ∧ SBool.eq (.init 0 (ko + 32) 2) (.lit 0) ∈ l.conds := by
  unfold advUse at h
  split at h
  · next ko0 k0 h0 =>
    split at h
    · next hcond =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨h0, List.contains_iff_mem.mp hcond⟩
    · cases h
  · cases h

theorem tgt_steps {d : CutData} {l : Leaf} {σ : Sig} {m : Machine} {pc' : Nat}
    (hpc : d.pc ≠ entry) (hA : (mkCut d).A σ m) (hm : Match (envOf d.shape σ m) d.shape.S m)
    (h : tgtOk d l pc' = true) : l.S.steps - d.shape.S.steps ≤ budgetOf d σ m := by
  unfold tgtOk at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · unfold budgetKeep at h
    split at h
    · simp only [decide_eq_true_eq] at h; unfold budgetOf; omega
    · cases h
  · unfold stepOk at h
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨hs, h⟩ := h
    split at h
    case h_2 => cases h
    next cur fin hbe =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨-, hc32⟩, hf32⟩, h⟩ := h
    split at h
    case h_2 => cases h
    next x hx =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨c, e, -, h1, h2, hlt, hle, -⟩ := cur_idx hpc hs hA hm hbe hc32 hx
    have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
    unfold budgetOf
    rw [beOf_spec hbe]
    simp only [innerOf]
    rw [h1, h2, sub_inp _ (Nat.le_of_lt hlt) (by omega)]
    omega
  · unfold entryOk at h
    split at h
    case h_2 => cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, h⟩ := h
    split at h
    case h_2 => cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    unfold budgetOf; omega

theorem tgt_ok {d d' : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (hpc : d.pc ≠ entry) (hsrc : SrcOk d = true) (hA : (mkCut d).A σ m)
    (hc : ∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true)
    (hlen : restLen d' σ m' ≤ restLen d σ m) (h : tgtOk d l d'.pc = true) :
    CurOk σ m' (budgetAt d'.pc).2 ∧
      budgetOf d' σ m' + (l.S.steps - d.shape.S.steps) ≤ budgetOf d σ m := by
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  unfold tgtOk at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · unfold budgetKeep at h
    split at h
    · next hinner =>
      simp only [decide_eq_true_eq] at h
      refine ⟨by rw [hinner]; trivial, ?_⟩
      unfold budgetOf; rw [hinner]; simp only [innerOf]; omega
    · cases h
  · unfold stepOk at h
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨hs, h⟩ := h
    split at h
    case h_2 => cases h
    next cur fin hbe =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hbe', hc32⟩, hf32⟩, h⟩ := h
    split at h
    case h_2 => cases h
    next x hx =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem] at h
    obtain ⟨⟨⟨hl1, hl2⟩, hne⟩, hb⟩ := h
    obtain ⟨c, e, hxc, h1, h2, hlt, hle, h32⟩ := cur_idx hpc hs hA C.hm hbe hc32 hx
    have hm1 : m'.reg (Fin.ofNat 32 cur) = σ.inp + w (c + 1) := by
      rw [reg_eval C.hm' hc32, hl1]
      simp only [Sym.eval, BinOp.eval, env_base3, hxc, w]
      rw [show BitVec.ofInt 64 1 = 1 from rfl, BitVec.ofNat_add]; bv_omega
    have hm2 : m'.reg (Fin.ofNat 32 fin) = σ.inp + w e := by
      rw [reg_eval C.hm' hf32, hl2, ← reg_eval C.hm hf32, h2]
    have hd := hc _ hne
    simp only [SBool.eval, bne_iff_ne, ne_eq] at hd
    rw [← reg_eval C.hm' hc32, ← reg_eval C.hm' hf32, hm1, hm2] at hd
    have hce : c + 1 ≠ e := fun h' => hd (by rw [h'])
    have htb := beOf_spec hbe'
    refine ⟨by rw [htb]; exact ⟨c + 1, e, hm1, hm2, by omega, hle, by omega⟩, ?_⟩
    unfold budgetOf
    rw [htb, beOf_spec hbe]
    simp only [innerOf]
    rw [hm1, hm2, h1, h2, sub_inp _ (Nat.le_of_lt hlt) (by omega), sub_inp _ (by omega) (by omega)]
    omega
  · unfold entryOk at h
    split at h
    case h_2 => cases h
    next ko k cur fin hadv hbe =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem] at h
    obtain ⟨⟨⟨⟨⟨⟨hc32, hf32⟩, hko⟩, hl1⟩, hl2⟩, hne⟩, h⟩ := h
    split at h
    case h_2 => cases h
    next b hb =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hb32, hbud⟩ := h
    obtain ⟨hadv', herrc⟩ := advUse_spec hadv
    have herr := hc _ herrc
    simp only [SBool.eval, Sym.eval_lit, beq_iff_eq] at herr
    have hq0 := hc _ hne
    simp only [SBool.eval, Sym.eval_lit, bne_iff_ne, ne_eq] at hq0
    have hqb := hc _ (lenBound_spec hb)
    simp only [SBool.eval, Sym.eval_lit, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not,
      Nat.not_lt, BitVec.toNat_ofNat] at hqb
    have hq : ((Sym.init 0 (ko + 8) 8).eval (envOf d.shape σ m)).toNat ≤ b := by omega
    obtain ⟨c', hw, hcl⟩ := out_ptr hpc hsrc hadv' hA herr hq0 (.inl (by omega))
    generalize hP : (Sym.init 0 (ko + 8) 8).eval (envOf d.shape σ m) = P at hq0 hq hcl
    have hcur : m'.reg (Fin.ofNat 32 cur) = σ.inp + w c' := by
      rw [reg_eval C.hm' hc32, hl1, ← loc_word_eval C.wf C.hm C.hS
        (by simp only [Loc.fine, decide_eq_true_eq]; omega)]
      exact hw
    have hfin : m'.reg (Fin.ofNat 32 fin) = σ.inp + w (c' + P.toNat) := by
      rw [reg_eval C.hm' hf32, hl2, Sym.eval_bin, ← loc_word_eval C.wf C.hm C.hS
        (by simp only [Loc.fine, decide_eq_true_eq]; omega), hP]
      show TX.wordAt m (σ.fr + w ko) + P = _
      rw [hw]; simp only [w]; bv_omega
    have hP0 : P.toNat ≠ 0 := fun h0 => hq0 (BitVec.eq_of_toNat_eq (by simp [h0]))
    have htb := beOf_spec hbe
    refine ⟨by rw [htb]; exact ⟨c', c' + P.toNat, hcur, hfin, by omega, hcl, by omega⟩, ?_⟩
    unfold budgetOf
    rw [htb]
    simp only [innerOf]
    rw [hcur, hfin, sub_inp _ (by omega) (by omega)]
    omega

/-- The leaf writes error code 3 into the result and ends at the result-written cut. -/
def errDone (pc : Nat) (l : Leaf) : Bool :=
  pc == 0x800011f8 && readConst l.S 1 errOff 2 == .bytes (.lit 3) 0 2

theorem extra_err {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {pc : Nat} (h : errDone pc l = true) (Xl : List (Word × Nat)) : Extra pc σ m' Xl := by
  simp only [errDone, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, hr⟩ := h
  unfold Extra
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  left
  have hR : l.S.regions[1]? = some resR := by rw [C.hS']; rfl
  have := load_cst C.wf' C.hm' hR (off := errOff) (n := 2)
    (by simp [envOf, entryEnv, Env.size, regionsOf, resultBytes, errOff])
  rw [env_base1, hr] at this
  rw [this]
  congr 1
  simp [Sym.eval, byteList]
  decide

/-- The payload length a leaf's condition fixes at `ko + 8`. -/
def outLen (conds : List SBool) (ko : Nat) : Option Nat :=
  conds.findSome? fun c => match c with
    | .eq x (.lit n) => if x = .init 0 (ko + 8) 8 then some n else none
    | _ => none

theorem outLen_spec {conds : List SBool} {ko n : Nat} (h : outLen conds ko = some n) :
    SBool.eq (.init 0 (ko + 8) 8) (.lit n) ∈ conds := by
  obtain ⟨c, hc, hf⟩ := List.exists_of_findSome?_eq_some h
  split at hf
  · next x n' =>
    split at hf
    · next hx =>
      simp only [Option.some.injEq] at hf
      subst hf hx
      exact hc
    · cases hf
  · cases hf

/-- An obligation of a leaf from a `decodeItem` return site: a read inside the outcome's payload,
whose length the leaf's condition fixes to `L ≤ 32`. -/
def outObl (d : CutData) (l : Leaf) (o : Oblig) : Bool :=
  match advUse d l, o with
  | some (ko, _), .inBounds r off y sc n =>
    decide (r = 3 ∧ sc = 1 ∧ ko + 8 ≤ frameBytes) &&
    match inpOf ((Loc.slot ko).sym d.shape.S), outLen l.conds ko with
    | some x, some L => y == x && decide (0 < L ∧ L ≤ 32 ∧ off + n ≤ L)
    | _, _ => false
  | _, _ => false

theorem outObl_holds {d : CutData} {l : Leaf} {σ : Sig} {m : Machine} (hpc : d.pc ≠ entry)
    (hsrc : SrcOk d = true) (hA : (mkCut d).A σ m) (hwf : Env.WF (envOf d.shape σ m) d.shape.S)
    (hm : Match (envOf d.shape σ m) d.shape.S m) (hS : BaseRegs d.shape.S)
    (hc : ∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true) {o : Oblig}
    (h : outObl d l o = true) : o.holds (envOf d.shape σ m) := by
  unfold outObl at h
  split at h
  case h_2 => cases h
  next ko k r off y sc n hadv =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨rfl, rfl, hko⟩, h⟩ := h
  split at h
  case h_2 => cases h
  next x L hx hL =>
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨hyx, hL0, hL32, hoff⟩ := h
  obtain ⟨hadv', herrc⟩ := advUse_spec hadv
  have herr := hc _ herrc
  simp only [SBool.eval, Sym.eval_lit, beq_iff_eq] at herr
  have hlc := hc _ (outLen_spec hL)
  simp only [SBool.eval, Sym.eval_lit, beq_iff_eq] at hlc
  have hPn : ((Sym.init 0 (ko + 8) 8).eval (envOf d.shape σ m)).toNat = L := by
    rw [hlc]; simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨c', hw, hcl⟩ := out_ptr hpc hsrc hadv' hA herr
    (fun h0 => by rw [h0] at hPn; simp at hPn; omega) (.inl (by omega))
  have hxe := loc_word_eval hwf hm hS (loc := .slot ko)
    (by simp only [Loc.fine, decide_eq_true_eq]; omega)
  rw [inpOf_spec hx] at hxe
  simp only [Loc.word, Sym.eval, BinOp.eval, env_base3] at hxe
  rw [hw] at hxe
  have hxc : x.eval (envOf d.shape σ m) = w c' := by simp at hxe; bv_omega
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  rw [hPn] at hcl
  simp only [Oblig.holds, env_size3, hyx, hxc, w, BitVec.toNat_ofNat]
  omega

/-! ## Item values at call sites, `memcpy` calls -/

/-- `rest` after `k + 1` items means item `k` decodes. -/
theorem skip_succ_inv : ∀ {k : Nat} {b : List Byte} {c' : Nat}, skip (k + 1) b = some c' →
    ∃ c l h p, skip k b = some c ∧ F2.decode (b.drop c) = .success l h p
  | 0, b, c', hs => by
    simp only [skip] at hs
    split at hs
    · next l h p hd => exact ⟨0, l, h, p, rfl, by simpa using hd⟩
    · cases hs
  | k + 1, b, c', hs => by
    simp only [skip] at hs
    split at hs
    · next l0 h0 p0 hd0 =>
      obtain ⟨c'', h', rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨c, l, h, p, hs1, hd⟩ := skip_succ_inv h'
      refine ⟨TX.itemConsumed h0 p0 + c, l, h, p, ?_, ?_⟩
      · show (match F2.decode b with
          | .success _ h p => (skip k (b.drop (TX.itemConsumed h p))).map
              (TX.itemConsumed h p + ·)
          | .error => none) = _
        rw [hd0]; simp [hs1]
      · rwa [List.drop_drop] at hd
    · cases hs

/-- `memcpy`'s domain from its arguments: a nonzero length's source readable and present, its
destination RAM and present. -/
theorem memcpy_pre_gen {m : Machine} (hra : RetAligned m) (hscr : Present m TX.scratch 8)
    (h : 0 < (m.reg 12).toNat → Machine.readable (m.reg 11).toNat (m.reg 12).toNat = true ∧
      Present m (m.reg 11) (m.reg 12).toNat ∧ RamRange (m.reg 10) (m.reg 12).toNat ∧
      Present m (m.reg 10) (m.reg 12).toNat) : MemcpyPre m := by
  unfold MemcpyPre ziskMemcpyDomain
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine ⟨⟨⟨hra, by decide⟩, ?_⟩, ?_⟩
  · unfold Machine.present
    exact readBytes_isSome_of fun t ht => by
      have := hscr t ht
      rwa [show TX.scratch + BitVec.ofNat 64 t = BitVec.ofNat 64 (Layout.extraParams + t) by
        simp only [TX.scratch]; bv_omega] at this
  · rcases Nat.eq_zero_or_pos (m.reg 12).toNat with h0 | h0
    · exact .inl h0
    · obtain ⟨r1, p1, r0, p0⟩ := h h0
      unfold RamRange at r0
      refine .inr ⟨⟨⟨r1, ?_⟩, ?_⟩, ?_⟩
      · unfold Machine.present
        exact readBytes_isSome_of fun t ht => by rw [ofNat_toNat_add]; exact p1 t ht
      · simp only [Machine.writable, Machine.inRange, Layout.ramLo, Layout.ramHi,
          Bool.and_eq_true, decide_eq_true_eq] at r0 ⊢; omega
      · unfold Machine.present
        exact readBytes_isSome_of fun t ht => by rw [ofNat_toNat_add]; exact p0 t ht

/-- The item whose length a call site keeps in `a1` (the allocator's size), for every arm. -/
def allocItem (r : Nat) : Option Nat :=
  ((siteFields r).find? (fun f => f.loc == .reg 11 && f.arms.isEmpty)).bind fun f => match f.v with
    | .len k => some k
    | _ => none

theorem allocItem_spec {r k : Nat} (h : allocItem r = some k) :
    (⟨.reg 11, [], .len k⟩ : Field) ∈ siteFields r := by
  unfold allocItem at h
  obtain ⟨f, hf, h2⟩ := Option.bind_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some hf
  have h11 : f.loc = .reg 11 ∧ f.arms = [] := by simpa using List.find?_some hf
  obtain ⟨loc, g, v⟩ := f
  cases v with
  | len k' =>
    simp only [Option.some.injEq] at h2
    simp only at h11
    obtain ⟨rfl, rfl⟩ := h11
    subst h2
    exact hm
  | _ => simp at h2

/-- A location a call keeps, as the return site's leaves read it: a callee-saved register or a
frame word. -/
def keptSym : Loc → Option Sym
  | .reg i => if i < 32 ∧ Fin.ofNat 32 i ∈ calleeSaved then some (.var i) else none
  | .slot o => if o + 8 ≤ frameBytes then some (.init 0 o 8) else none

/-- The same location read as a payload pointer (base plus offset). -/
def keptPtr : Loc → Option Sym
  | .reg i => if i < 32 ∧ Fin.ofNat 32 i ∈ calleeSaved then
      some (.bin .add (.ptr 3 0) (.var (32 + i))) else none
  | .slot o => if o + 8 ≤ frameBytes ∧ o % 8 = 0 then
      some (.bin .add (.ptr 3 0) (.var (64 + o / 8))) else none

theorem kept_sym {sh : Shape} {σ : Sig} {mc m : Machine} (hav : Avail σ m) (hret : Returns mc m)
    {loc : Loc}
    (hkeep : ∀ o, loc = .slot o → o + 8 ≤ frameBytes → m.load (σ.fr + w o) 8 = mc.load (σ.fr + w o) 8)
    {s : Sym} (h : keptSym loc = some s) : s.eval (envOf sh σ m) = loc.word σ mc := by
  cases loc with
  | reg i =>
    simp only [keptSym] at h
    split at h
    · next hi =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [Sym.eval, envOf, hi.1, if_true, Loc.word]
      exact hret.2 _ hi.2
    · cases h
  | slot o =>
    simp only [keptSym] at h
    split at h
    · next ho =>
      simp only [Option.some.injEq] at h
      subst h
      rw [frame_init (frame_load hav ho)]
      simp only [Loc.word, TX.wordAt, hkeep o rfl ho]
    · cases h

theorem kept_ptr {sh : Shape} {σ : Sig} {mc m : Machine} (hret : Returns mc m) {loc : Loc}
    (hkeep : ∀ o, loc = .slot o → o + 8 ≤ frameBytes → m.load (σ.fr + w o) 8 = mc.load (σ.fr + w o) 8)
    {s : Sym} (h : keptPtr loc = some s) : s.eval (envOf sh σ m) = loc.word σ mc := by
  cases loc with
  | reg i =>
    simp only [keptPtr] at h
    split at h
    · next hi =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [Sym.eval, BinOp.eval, env_base3, Loc.word]
      simp only [envOf, show ¬ (32 + i < 32) by omega, show 32 + i < 64 by omega, if_false,
        if_true, show 32 + i - 32 = i by omega]
      rw [hret.2 _ hi.2]
      bv_omega
    · cases h
  | slot o =>
    simp only [keptPtr] at h
    split at h
    · next ho =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [Sym.eval, BinOp.eval, env_base3, Loc.word]
      simp only [envOf, show ¬ (64 + o / 8 < 32) by omega, show ¬ (64 + o / 8 < 64) by omega,
        if_false, show 8 * (64 + o / 8 - 64) = o by omega]
      simp only [TX.wordAt, hkeep o rfl ho.1]
      bv_omega
    · cases h

/-- A `memcpy` call's arguments: a zero length, or, from an allocator return site, the new
block (`a0`, nonzero by the leaf's condition) and the copied item's length and payload pointer
the call site kept (`siteFields`), of an item that decoded (`rest` is past it) and fits. -/
def memcpyArgs (d : CutData) (l : Leaf) : Bool :=
  l.conds.contains (.eq (l.S.reg 12) (.lit 0)) ||
  (!d.plain && (match d.site with | some s => s.kind == .alloc | none => false) &&
   l.S.reg 10 == .var 10 && l.conds.contains (.ne (.var 10) (.lit 0)) &&
   match allocItem d.pc with
   | some k => armsFit d.arms k && (kRest d).any (·.k == k + 1) &&
       (siteFields d.pc).any (fun g => g.arms.isEmpty && g.v == .len k &&
         keptSym g.loc == some (l.S.reg 12)) &&
       (siteFields d.pc).any (fun g => g.arms.isEmpty && g.v == .ptr k &&
         keptPtr g.loc == some (l.S.reg 11))
   | none => false)

/-! ## Item values carried by a leaf (open assertion items 1 and 4) -/

/-- A location a call keeps: a register (`keptSym`/`keptPtr` take the callee-saved ones) or a
frame word the callee does not write (`Kind.Keeps`). -/
def siteKeeps (s : Site) : Loc → Bool
  | .reg _ => true
  | .slot o => s.kind.Keeps s o

/-- At a source reached only by the arms `arms`, a value stated for the arms `g0` serves one stated
for the arms `g`: whenever `g`'s guard holds, `g0`'s does (every arm of `g` reaching the source is
one of `g0`). -/
def guardOk (arms g0 g : List Nat) : Bool :=
  g0.isEmpty || (!g.isEmpty && g.all (g0.contains ·)) ||
    (!arms.isEmpty && arms.all (g0.contains ·)) ||
    (!g.isEmpty && !arms.isEmpty && g.all (fun t => !arms.contains t || g0.contains t))

theorem guard_ok {σ : Sig} {arms g0 g : List Nat} (h : guardOk arms g0 g = true)
    (ha : ArmOk σ arms) (hg : ArmOk σ g) : ArmOk σ g0 := by
  simp only [guardOk, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true, List.contains_iff_mem] at h
  rcases h with ((h | ⟨hne, hsub⟩) | ⟨hne, hsub⟩) | ⟨⟨hgne, hane⟩, hsub⟩
  · exact .inl h
  · rcases hg with hg | hg
    · exact absurd hg hne
    · exact .inr (hsub _ hg)
  · rcases ha with ha | ha
    · exact absurd ha hne
    · exact .inr (hsub _ ha)
  · rcases hg with hg | hg
    · exact absurd hg hgne
    rcases ha with ha | ha
    · exact absurd ha hane
    have := hsub _ hg
    rw [List.contains_iff_mem.mpr ha] at this
    exact .inr (by simpa using this)

/-- No arm reaching the source (`arms`) is one of `g`: a value stated for `g` holds vacuously. -/
def armsOff (arms g : List Nat) : Bool :=
  !g.isEmpty && !arms.isEmpty && arms.all (!g.contains ·)

theorem armsOff_sound {σ : Sig} {arms g : List Nat} (h : armsOff arms g = true)
    (ha : ArmOk σ arms) (hg : ArmOk σ g) : False := by
  simp only [armsOff, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at h
  obtain ⟨⟨hgne, hane⟩, hall⟩ := h
  rcases ha with ha | ha
  · exact hane ha
  rcases hg with hg | hg
  · exact hgne hg
  have h1 := hall _ ha
  rw [List.contains_iff_mem.mpr hg] at h1
  cases h1

/-- The source's item values as symbolic values of its state, with the entries stating them, from
the tables `cf` (cuts reached by jumps) and `sf` (call sites): at a cut reached by jumps its `cf`
row (`PlainA`); at a return site the call site's `sf` row's values free of the machine, at
locations the call keeps, read as `keptSym`/`keptPtr`; at a cut that is both, the `cf` entries the
call site's row also states, free, at kept locations read alike either way. -/
def srcFieldsOf (cf sf : Nat → List Field) (d : CutData) : List (Sym × Field) :=
  match d.site with
  | none => (cf d.pc).filterMap fun f =>
      if f.loc.fine then some (f.loc.sym d.shape.S, f) else none
  | some s => if d.plain then
      (cf d.pc).filterMap fun f =>
        if f.loc.fine && f.v.free && siteKeeps s f.loc && (sf d.pc).contains f &&
          keptSym f.loc == some (f.loc.sym d.shape.S) then some (f.loc.sym d.shape.S, f) else none
    else
      (sf d.pc).flatMap fun f => if f.v.free && siteKeeps s f.loc then
        ((keptSym f.loc).map (·, f)).toList ++ ((keptPtr f.loc).map (·, f)).toList else []

def srcFields (d : CutData) : List (Sym × Field) := srcFieldsOf cutFields siteFields d

theorem srcFields_sound {d : CutData} {σ : Sig} {m : Machine} (hpc : d.pc ≠ entry)
    (hsrc : SrcOk d = true) (hA : (mkCut d).A σ m) (hwf : Env.WF (envOf d.shape σ m) d.shape.S)
    (hm : Match (envOf d.shape σ m) d.shape.S m) (hS : BaseRegs d.shape.S) :
    ∀ a ∈ srcFields d, ArmOk σ a.2.arms → a.2.v.Holds σ m (a.1.eval (envOf d.shape σ m)) := by
  intro a ha hg
  unfold srcFields srcFieldsOf at ha
  have hA' := hA
  simp only [mkCut, if_neg hpc, ACut] at hA'
  split at ha
  · next hs =>
    obtain ⟨f, hf, hfa⟩ := List.mem_filterMap.mp ha
    split at hfa
    case isFalse => cases hfa
    next hfine =>
    simp only [Option.some.injEq] at hfa
    subst hfa
    rcases hA' with ⟨-, hP⟩ | ⟨s, hs', -⟩
    · have := hP.2.2.2.2.2.2.2.2 f hf hg
      rw [loc_word_eval hwf hm hS hfine] at this
      exact this
    · rw [hs] at hs'; cases hs'
  · next s hs =>
    split at ha
    · next hpl =>
      obtain ⟨f, hf, hfa⟩ := List.mem_filterMap.mp ha
      split at hfa
      case isFalse => cases hfa
      next hk =>
      simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hk
      obtain ⟨⟨⟨⟨hfine, hfree⟩, hkeeps⟩, hfs⟩, hks⟩ := hk
      simp only [Option.some.injEq] at hfa
      subst hfa
      rcases hA' with ⟨-, hP⟩ | ⟨s', hs', mc, x, hsite, hpost⟩
      · have := hP.2.2.2.2.2.2.2.2 f hf hg
        rw [loc_word_eval hwf hm hS hfine] at this
        exact this
      rw [hs, Option.some.injEq] at hs'
      subst hs'
      have hSF : s.kind.SiteFine s = true := by
        simp only [SrcOk, hs, RetCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1
      obtain ⟨hret, hcm, hkeep⟩ := ret_common hSF hsite hpost
      have hkeep' : ∀ o, f.loc = .slot o → o + 8 ≤ frameBytes →
          m.load (σ.fr + w o) 8 = mc.load (σ.fr + w o) 8 := fun o he ho =>
        hkeep o ho (by rw [he] at hkeeps; exact hkeeps)
      show f.v.Holds σ m ((f.loc.sym d.shape.S).eval _)
      rw [kept_sym hcm.avail hret hkeep' hks]
      exact holds_free hfree (hsite.2.2.2.2.2.2.1 f hfs hg)
    next hpl =>
    obtain ⟨f, hf, hfa⟩ := List.mem_flatMap.mp ha
    split at hfa
    case isFalse => cases hfa
    next hk =>
    simp only [Bool.and_eq_true] at hk
    obtain ⟨hfree, hkeeps⟩ := hk
    rcases hA' with ⟨hpl', -⟩ | ⟨s', hs', mc, x, hsite, hpost⟩
    · exact absurd hpl' hpl
    rw [hs, Option.some.injEq] at hs'
    subst hs'
    have hSF : s.kind.SiteFine s = true := by
      simp only [SrcOk, hs, RetCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1
    obtain ⟨hret, hcm, hkeep⟩ := ret_common hSF hsite hpost
    have hkeep' : ∀ o, f.loc = .slot o → o + 8 ≤ frameBytes →
        m.load (σ.fr + w o) 8 = mc.load (σ.fr + w o) 8 := fun o he ho =>
      hkeep o ho (by rw [he] at hkeeps; exact hkeeps)
    have hv := hsite.2.2.2.2.2.2.1 f hf
    rcases List.mem_append.mp hfa with h1 | h1
    · cases h2 : keptSym f.loc with
      | none => simp [h2] at h1
      | some s0 =>
        simp only [h2, Option.map_some, Option.toList_some, List.mem_singleton] at h1
        subst h1
        show f.v.Holds σ m (s0.eval _)
        rw [kept_sym hcm.avail hret hkeep' h2]
        exact holds_free hfree (hv hg)
    · cases h2 : keptPtr f.loc with
      | none => simp [h2] at h1
      | some s0 =>
        simp only [h2, Option.map_some, Option.toList_some, List.mem_singleton] at h1
        subst h1
        show f.v.Holds σ m (s0.eval _)
        rw [kept_ptr hret hkeep' h2]
        exact holds_free hfree (hv hg)

/-- The leaf's conditions say `s` is nonzero. -/
def nonzero (conds : List SBool) (s : Sym) : Bool :=
  conds.contains (.ne s (.lit 0)) ||
    conds.any fun c => match c with
      | .eq a (.lit q) => a == s && decide (q % 2 ^ 64 ≠ 0)
      | _ => false

theorem nonzero_sound {conds : List SBool} {s : Sym} {env : Env} (h : nonzero conds s = true)
    (hc : ∀ b ∈ conds, b.eval env = true) : s.eval env ≠ 0 := by
  simp only [nonzero, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at h
  rcases h with h | ⟨c, hc', h⟩
  · have := hc _ h
    simpa [SBool.eval] using this
  · split at h
    · next a q =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨rfl, hq⟩ := h
      have := hc _ hc'
      simp only [SBool.eval, Sym.eval_lit, beq_iff_eq] at this
      rw [this]
      intro h0
      apply hq
      have := congrArg BitVec.toNat h0
      simpa using this
    · cases h

/-- Bytes `j < n` of `s` are zero. -/
def zeroBytes (s : Sym) (n : Nat) : Bool :=
  decide (n ≤ 8) && (List.range n).all fun j => byteAt s j == some (.lit 0)

/-- Bytes `j < n` of `s` are the input bytes at `o + j` past the offset variable `x`. -/
def payBytes (s x : Sym) (o n : Nat) : Bool :=
  decide (n ≤ 8) && (List.range n).all fun j => byteAt s j == some (.initx 3 (o + j) x 1 1)

theorem zeroBytes_sound {s : Sym} {n : Nat} (h : zeroBytes s n = true) (env : Env) :
    ∀ j < n, byteOf (s.eval env) j = 0 := by
  intro j hj
  simp only [zeroBytes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  rw [byteAt_sound (h.2 j hj) (by omega) env]
  simp [Sym.eval]

theorem payBytes_sound {s x : Sym} {o n : Nat} (h : payBytes s x o n = true) (env : Env) :
    ∀ j < n, byteOf (s.eval env) j = byteOf ((Sym.initx 3 (o + j) x 1 1).eval env) 0 := by
  intro j hj
  simp only [payBytes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  exact byteAt_sound (h.2 j hj) (by omega) env

/-- The input byte at offset `q + t`, read at offset `q` past a variable holding `t`. -/
theorem initx_byte_at {sh : Shape} {σ : Sig} {m : Machine} (hav : Avail σ m) {x : Sym}
    {q t : Nat} (hx : x.eval (envOf sh σ m) = w t) (ht : q + t < σ.payload.length) :
    byteOf ((Sym.initx 3 q x 1 1).eval (envOf sh σ m)) 0 = σ.payload[q + t] := by
  have hl := payload_len hav.pre
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  have hb := input_bytes hav (c := 0) (Nat.zero_le _) (q + t)
    (by simp only [List.length_drop]; omega)
  simp only [w] at hb
  rw [show σ.inp + BitVec.ofNat 64 0 + BitVec.ofNat 64 (q + t) =
    σ.inp + BitVec.ofNat 64 (q + t) by simp] at hb
  show byteOf (ofBytesLE (byteList ((envOf sh σ m).byte0 3) (q + 1 * (x.eval (envOf sh σ m)).toNat)
    1)) 0 = _
  rw [hx]
  simp only [byteList, Env.byte0, envOf, entryEnv, regionsOf, List.cons_append,
    List.getD_cons_succ, List.getD_cons_zero, w, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.one_mul, hb]
  simp only [List.drop_zero, Option.getD_some, ofBytesLE_one, w]
  apply BitVec.eq_of_toNat_eq
  simp [byteOf]
  exact BitVec.isLt _

/-- A target item value from the source's `decodeItem` outcome at `ko` (item `k`): its length or
pointer word; a number, tag or bytes of an empty payload (zero); a number of a payload longer
than `n` (`numVal`'s clamp); a nonempty payload's tag (one); bytes of a 20-byte payload read at
its pointer (the address copy); the start of a byte loop over the payload (accumulator zero,
cursor the pointer, end the pointer plus the length, the length nonzero and at most
`b ≤ min n 32` by the leaf's condition). -/
def fieldFrom (d : CutData) (l : Leaf) (f : Loc × FieldVal) : Bool :=
  match advOf d with
  | some (ko, k) => f.2.k == k && decide (ko + 8 ≤ frameBytes) &&
    match f.2 with
    | .len _ => f.1.sym l.S == .init 0 (ko + 8) 8
    | .ptr _ => f.1.sym l.S == (Loc.slot ko).sym d.shape.S
    | .num _ n i => (f.1.sym l.S == .lit 0 && l.conds.contains (.eq (.init 0 (ko + 8) 8) (.lit 0))) ||
        (f.1.sym l.S == .lit (((2 ^ (8 * n) - 1) / 2 ^ (64 * i)) % 2 ^ 64) && decide (n < 2 ^ 64) &&
          l.conds.contains (.ltu (.lit n) (.init 0 (ko + 8) 8)))
    | .nz _ => (f.1.sym l.S == .lit 0 && l.conds.contains (.eq (.init 0 (ko + 8) 8) (.lit 0))) ||
        (f.1.sym l.S == .lit 1 && nonzero l.conds (.init 0 (ko + 8) 8))
    | .raw _ o n =>
        (zeroBytes (f.1.sym l.S) n && l.conds.contains (.eq (.init 0 (ko + 8) 8) (.lit 0))) ||
        (decide (o + n ≤ 20 ∧ ko % 8 = 0) && l.conds.contains (.eq (.init 0 (ko + 8) 8) (.lit 20)) &&
          payBytes (f.1.sym l.S) (.var (64 + ko / 8)) o n)
    | .lc _ | .lt _ | .lv _ | .ty | .cst _ | .hwalk _ | .awalk _ => false
    | .acc _ n _ cur fin => f.1.sym l.S == .lit 0 && decide (cur < 32 ∧ fin < 32) &&
        l.S.reg cur == (Loc.slot ko).sym d.shape.S &&
        l.S.reg fin == .bin .add ((Loc.slot ko).sym d.shape.S) (.init 0 (ko + 8) 8) &&
        nonzero l.conds (.init 0 (ko + 8) 8) &&
        match lenBound l.conds ko with
        | some b => decide (b ≤ n ∧ b ≤ 32)
        | none => false
  | none => false

theorem fieldFrom_sound {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine}
    (C : Ctx d l σ m m') (hpc : d.pc ≠ entry) (hsrc : SrcOk d = true) (hA : (mkCut d).A σ m)
    (hc : ∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true) {f : Loc × FieldVal}
    (hfine : f.1.fine = true) (h : fieldFrom d l f = true) : f.2.Holds σ m' (f.1.word σ m') := by
  obtain ⟨loc, v⟩ := f
  simp only at hfine ⊢
  unfold fieldFrom at h
  split at h
  case h_2 => cases h
  next ko k hadv =>
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hk, hko⟩, h⟩ := h
  rw [loc_word_eval C.wf' C.hm' C.hS' hfine]
  intro c hs l' hh p hd
  rw [hk] at hs
  obtain ⟨hlen, hptr⟩ := f2_words hpc hsrc hadv hA c hs l' hh p hd
  have hplt := decode_p_lt hd
  have hempty : SBool.eq (.init 0 (ko + 8) 8) (.lit 0) ∈ l.conds → p = 0 := fun hm => by
    have := hc _ hm
    simp only [SBool.eval, Sym.eval_lit, beq_iff_eq, hlen] at this
    have := congrArg BitVec.toNat this
    simp only [w, BitVec.toNat_ofNat] at this
    omega
  have hpay0 : p = 0 → TX.itemPayload (σ.payload.drop c) hh p = [] := fun h0 => by
    simp [TX.itemPayload, h0]
  have hslot : ((Loc.slot ko).sym d.shape.S).eval (envOf d.shape σ m) = TX.wordAt m (σ.fr + w ko) :=
    (loc_word_eval C.wf C.hm C.hS (loc := .slot ko)
      (by simp only [Loc.fine, decide_eq_true_eq]; exact hko)).symm
  cases v with
  | len _ =>
    simp only [beq_iff_eq] at h
    show _ = _
    rw [h, hlen]
  | ptr _ =>
    simp only [beq_iff_eq] at h
    show _ = _
    rw [h, hslot, hptr]
  | num _ n i =>
    show _ = _
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
      decide_eq_true_eq] at h
    rcases h with ⟨h0, he⟩ | ⟨⟨h0, hn⟩, hlt⟩
    · have hp := hempty he
      rw [h0, numVal, if_neg (by omega), hpay0 hp]
      simp [Sym.eval, limb, be, F2.bigEndian, w]
    · have := hc _ hlt
      simp only [SBool.eval, Sym.eval_lit, hlen, BitVec.ult, decide_eq_true_eq, w,
        BitVec.toNat_ofNat] at this
      rw [h0, numVal, if_pos (by omega)]
      simp only [Sym.eval, limb, w]
      apply BitVec.eq_of_toNat_eq
      simp
  | nz _ =>
    show _ = _
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with ⟨h0, he⟩ | ⟨h0, hnz⟩
    · rw [h0, if_pos (hempty he)]; rfl
    · have hne := nonzero_sound hnz hc
      rw [hlen] at hne
      rw [h0, if_neg (fun h0 => hne (by rw [h0]; rfl))]; rfl
  | raw _ o n =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
    intro j hj
    rcases h with ⟨hz, he⟩ | ⟨⟨⟨ho, hko8⟩, h20⟩, hpb⟩
    · rw [zeroBytes_sound hz _ j hj, hpay0 (hempty he)]
      simp
    · have hp20 : p = 20 := by
        have := hc _ h20
        simp only [SBool.eval, Sym.eval_lit, beq_iff_eq, hlen] at this
        have := congrArg BitVec.toNat this
        simp only [w, BitVec.toNat_ofNat] at this
        omega
      obtain ⟨hh9, h128⟩ := decode_hdr hd
      have hnot : (σ.payload.drop c).head? ≠ some 128 := fun h' => by
        have := h128 h'; omega
      rw [if_neg hnot] at hptr
      have hcons := decode_consumed_le hd
      simp only [TX.itemConsumed, List.length_drop] at hcons
      have hcl := skip_le hs
      have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
      have hplen := payload_len C.F.common.2.1
      have hx : (Sym.var (64 + ko / 8)).eval (envOf d.shape σ m) = w (c + hh) := by
        have e : (Sym.var (64 + ko / 8)).eval (envOf d.shape σ m) =
            TX.wordAt m (σ.fr + w ko) - σ.inp := by
          simp only [Sym.eval, envOf, show ¬ (64 + ko / 8 < 32) by omega,
            show ¬ (64 + ko / 8 < 64) by omega, if_false, show 8 * (64 + ko / 8 - 64) = ko by omega]
        rw [e, hptr]
        bv_omega
      rw [payBytes_sound hpb _ j hj, initx_byte_at C.F.common.avail hx (by omega)]
      have hlt : o + j < (TX.itemPayload (σ.payload.drop c) hh p).length := by
        simp only [TX.itemPayload, List.length_take, List.length_drop]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      simp only [TX.itemPayload, List.getElem_take, List.getElem_drop]
      congr 1
      omega
  | acc _ n i cur fin =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h0, hcf⟩, hcur⟩, hfin⟩, hnz⟩, hb⟩ := h
    split at hb
    case h_2 => cases hb
    next b hbnd =>
    simp only [decide_eq_true_eq] at hb
    have hne := nonzero_sound hnz hc
    rw [hlen] at hne
    have hp0 : p ≠ 0 := fun h0 => hne (by rw [h0]; rfl)
    have hqb := hc _ (lenBound_spec hbnd)
    simp only [SBool.eval, Sym.eval_lit, hlen, Bool.not_eq_true', BitVec.ult,
      decide_eq_false_iff_not, Nat.not_lt, w, BitVec.toNat_ofNat] at hqb
    obtain ⟨hh9, h128⟩ := decode_hdr hd
    have hnot : (σ.payload.drop c).head? ≠ some 128 := fun h' => hp0 (h128 h')
    rw [if_neg hnot] at hptr
    have hcons := decode_consumed_le hd
    simp only [TX.itemConsumed, List.length_drop] at hcons
    have hplen := payload_len C.F.common.2.1
    have hcl := skip_le hs
    have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
    refine ⟨by omega, by omega, 0, by omega, ?_, ?_, ?_⟩
    · rw [reg_eval C.hm' hcf.1, hcur, hslot, hptr]
      rfl
    · rw [reg_eval C.hm' hcf.2, hfin, Sym.eval_bin, hslot, hptr, hlen]
      simp only [BinOp.eval, w]
      rw [F1.add_add_ofNat]
    · rw [h0]
      simp [Sym.eval, limb, be, F2.bigEndian, w]
  | lc _ | lt _ | lv _ | ty | cst _ | hwalk _ | awalk _ => simp at h

/-- `s` is `A` shifted up by a byte with `B` below. -/
def orShift (s A B : Sym) : Bool :=
  s == .bin .or (.bin .sll A (.lit 8)) B || s == .bin .or B (.bin .sll A (.lit 8))

theorem orShift_eval {s A B : Sym} {env : Env} (h : orShift s A B = true) :
    s.eval env = (A.eval env <<< 8) ||| B.eval env := by
  simp only [orShift, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl
  · simp [Sym.eval, BinOp.eval]
  · simp only [Sym.eval, BinOp.eval]
    rw [BitVec.or_comm]
    simp

/-- `s` is limb `i` of item `k`'s accumulator after the byte at the cursor (payload base plus
`x`): the source's limb `i` shifted up by a byte over the byte (`i = 0`) or over the top byte of
the source's limb `i - 1`, source values whose guards the target's `g` implies (`guardOk`). -/
def accNext (src : List (Sym × Field)) (arms g : List Nat) (k n i cur fin : Nat) (x s : Sym) :
    Bool :=
  src.any fun a => a.2.v == .acc k n i cur fin && guardOk arms a.2.arms g && match i with
    | 0 => orShift s a.1 (.initx 3 0 x 1 1)
    | i' + 1 => src.any fun b => b.2.v == .acc k n i' cur fin && guardOk arms b.2.arms g &&
        orShift s a.1 (.bin .srl b.1 (.lit 56))

/-- A byte-loop leaf (cursor register `cur` = payload base plus `x` at the source, end register
`fin`): one byte more, and the leaf's condition `cursor + 1 ≠ end` with the cursor stepped and
the end kept (a target accumulator), or `cursor + 1 = end` (a target number, the loop's
result). -/
def loopFrom (src : List (Sym × Field)) (d : CutData) (l : Leaf) (g : List Nat)
    (f : Loc × FieldVal) : Bool :=
  match f.2 with
  | .acc k n i cur fin => decide (cur < 32 ∧ fin < 32) && match inpIdx d.shape.S cur with
      | some x => l.S.reg cur == .bin .add (.ptr 3 1) x && l.S.reg fin == d.shape.S.reg fin &&
          l.conds.contains (.ne (.bin .add (.ptr 3 1) x) (d.shape.S.reg fin)) &&
          accNext src d.arms g k n i cur fin x (f.1.sym l.S)
      | none => false
  | .num k n i => src.any fun a => match a.2.v with
      | .acc k' n' i' cur fin => k' == k && n' == n && i' == i && decide (cur < 32 ∧ fin < 32) &&
          match inpIdx d.shape.S cur with
          | some x => l.conds.contains (.eq (.bin .add (.ptr 3 1) x) (d.shape.S.reg fin)) &&
              accNext src d.arms g k n i cur fin x (f.1.sym l.S)
          | none => false
      | _ => false
  | _ => false

theorem inp_inj {σ : Sig} {a b : Nat} (h : σ.inp + w a = σ.inp + w b) (ha : a < 2 ^ 64)
    (hb : b < 2 ^ 64) : a = b := by
  have h' : w a = w b := by simpa using h
  have := congrArg BitVec.toNat h'
  simp only [w, BitVec.toNat_ofNat] at this
  omega

/-- The byte at payload offset `t`, read at a cursor `x`. -/
theorem initx_byte {sh : Shape} {σ : Sig} {m : Machine} (hav : Avail σ m) {x : Sym} {t : Nat}
    (hx : x.eval (envOf sh σ m) = w t) (ht : t < σ.payload.length) :
    (Sym.initx 3 0 x 1 1).eval (envOf sh σ m) = w σ.payload[t].toNat := by
  have hl := payload_len hav.pre
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  have hb := input_bytes hav (c := 0) (Nat.zero_le _) t (by simp only [List.length_drop]; omega)
  simp only [w] at hb
  rw [show σ.inp + BitVec.ofNat 64 0 + BitVec.ofNat 64 t = σ.inp + BitVec.ofNat 64 t by
    simp] at hb
  show ofBytesLE (byteList ((envOf sh σ m).byte0 3) (0 + 1 * (x.eval (envOf sh σ m)).toNat) 1) = _
  rw [hx]
  simp only [byteList, Env.byte0, envOf, entryEnv, regionsOf, List.cons_append,
    List.getD_cons_succ, List.getD_cons_zero, w, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.zero_add, Nat.one_mul, hb]
  simp only [List.drop_zero, Option.getD_some, ofBytesLE_one, w]

/-- A byte-loop leaf's accumulator after one byte: the cursor at payload offset `c + h + j`
inside item `k`'s payload, and the target's symbolic value limb `i` of the first `j + 1` bytes. -/
theorem accNext_sound {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {src : List (Sym × Field)}
    (hsrcF : ∀ a ∈ src, ArmOk σ a.2.arms → a.2.v.Holds σ m (a.1.eval (envOf d.shape σ m)))
    {g : List Nat} (hg : ArmOk σ g)
    {k n i cur fin : Nat} {x s : Sym} (hc32 : cur < 32) (hx : inpIdx d.shape.S cur = some x)
    (h : accNext src d.arms g k n i cur fin x s = true) {c : Nat} (hs : skip k σ.payload = some c)
    {l' : Bool} {hh p : Nat} (hd : F2.decode (σ.payload.drop c) = .success l' hh p) :
    ∃ j < p, p ≤ n ∧ c + hh + p ≤ σ.len ∧
      x.eval (envOf d.shape σ m) = w (c + hh + j) ∧
      m.reg (Fin.ofNat 32 fin) = σ.inp + w (c + hh + p) ∧
      s.eval (envOf d.shape σ m) =
        limb (be ((TX.itemPayload (σ.payload.drop c) hh p).take (j + 1))) i := by
  have hav : Avail σ m := C.F.common.avail
  have hplen := payload_len hav.pre
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  simp only [accNext, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨a, ha, ⟨hav2, hga⟩, h⟩ := h
  have hA := hsrcF a ha (guard_ok hga C.F.arms hg)
  rw [hav2] at hA
  obtain ⟨hpn, hle, j, hj, hcur, hfin, hval⟩ := hA c hs l' hh p hd
  -- the cursor index
  have hxe : x.eval (envOf d.shape σ m) = w (c + hh + j) := by
    have e := reg_eval C.hm hc32
    rw [inpIdx_spec hx, hcur] at e
    simp only [Sym.eval, BinOp.eval, env_base3] at e
    simp only [w] at e ⊢
    bv_omega
  -- the byte at the cursor
  have hbl : (TX.itemPayload (σ.payload.drop c) hh p).length = p := by
    simp only [TX.itemPayload, List.length_take, List.length_drop]; omega
  have hjl : j < (TX.itemPayload (σ.payload.drop c) hh p).length := by omega
  have hbyte : (Sym.initx 3 0 x 1 1).eval (envOf d.shape σ m) =
      w (TX.itemPayload (σ.payload.drop c) hh p)[j].toNat := by
    rw [initx_byte hav hxe (by omega)]
    simp only [TX.itemPayload, List.getElem_take, List.getElem_drop]
    congr 3
    omega
  have hy := ((TX.itemPayload (σ.payload.drop c) hh p)[j]).isLt
  refine ⟨j, hj, hpn, hle, hxe, hfin, ?_⟩
  rw [be_take_succ _ hjl]
  revert h
  cases i with
  | zero =>
    intro h
    dsimp only at h
    rw [orShift_eval h, hval, hbyte, limb_step0 _ _ hy]
  | succ i' =>
    intro h
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨b, hb, ⟨hbv, hgb⟩, h⟩ := h
    have hB := hsrcF b hb (guard_ok hgb C.F.arms hg)
    rw [hbv] at hB
    obtain ⟨-, -, j', hj', hcur', -, hval'⟩ := hB c hs l' hh p hd
    have : j' = j := by
      have := inp_inj (hcur'.symm.trans hcur) (by omega) (by omega)
      omega
    subst this
    rw [orShift_eval h, hval, Sym.eval_bin, hval', limb_stepS _ _ _ hy]
    simp [BinOp.eval, Sym.eval_lit]

theorem loopFrom_sound {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (hc : ∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true) {src : List (Sym × Field)}
    (hsrcF : ∀ a ∈ src, ArmOk σ a.2.arms → a.2.v.Holds σ m (a.1.eval (envOf d.shape σ m)))
    {g : List Nat} (hg : ArmOk σ g) {f : Loc × FieldVal}
    (hfine : f.1.fine = true) (h : loopFrom src d l g f = true) :
    f.2.Holds σ m' (f.1.word σ m') := by
  obtain ⟨loc, v⟩ := f
  simp only at hfine ⊢
  rw [loc_word_eval C.wf' C.hm' C.hS' hfine]
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  -- the cursor plus one at the source
  have hstep : ∀ {x : Sym} {c j : Nat}, x.eval (envOf d.shape σ m) = w (c + j) →
      (Sym.bin .add (.ptr 3 1) x).eval (envOf d.shape σ m) = σ.inp + w (c + (j + 1)) := by
    intro x c j hx
    simp only [Sym.eval, BinOp.eval, env_base3, hx, w]
    rw [show BitVec.ofInt 64 1 = 1 from rfl, BitVec.ofNat_add]
    bv_omega
  unfold loopFrom at h
  cases v with
  | acc k n i cur fin =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hc32, hf32⟩, h⟩ := h
    split at h
    case h_2 => cases h
    next x hx =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    obtain ⟨⟨⟨hl1, hl2⟩, hne⟩, hacc⟩ := h
    intro c hs l' hh p hd
    obtain ⟨j, hj, hpn, hle, hxe, hfin, hval⟩ := accNext_sound C hsrcF hg hc32 hx hacc hs hd
    have hcur' := hstep hxe
    have hd' := hc _ hne
    simp only [SBool.eval, bne_iff_ne, ne_eq] at hd'
    rw [hcur', ← reg_eval C.hm hf32, hfin] at hd'
    have hj1 : j + 1 ≠ p := fun h' => hd' (by rw [h'])
    refine ⟨hpn, hle, j + 1, by omega, ?_, ?_, hval⟩
    · rw [reg_eval C.hm' hc32, hl1, hcur']
    · rw [reg_eval C.hm' hf32, hl2, ← reg_eval C.hm hf32, hfin]
  | num k n i =>
    simp only [List.any_eq_true] at h
    obtain ⟨a, ha, h⟩ := h
    split at h
    case h_2 => cases h
    next k' n' i' cur fin hav =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hc32, hf32⟩, h⟩ := h
    split at h
    case h_2 => cases h
    next x hx =>
    simp only [Bool.and_eq_true, List.contains_iff_mem] at h
    obtain ⟨heq, hacc⟩ := h
    intro c hs l' hh p hd
    obtain ⟨j, hj, hpn, hle, hxe, hfin, hval⟩ := accNext_sound C hsrcF hg hc32 hx hacc hs hd
    have hcur' := hstep hxe
    have hd' := hc _ heq
    simp only [SBool.eval, beq_iff_eq] at hd'
    rw [hcur', ← reg_eval C.hm hf32, hfin] at hd'
    have hj1 : c + hh + (j + 1) = c + hh + p := inp_inj hd' (by omega) (by omega)
    show _ = _
    rw [hval, numVal, if_neg (by omega), show j + 1 = p by omega, List.take_of_length_le]
    simp only [TX.itemPayload, List.length_take]
    omega
  | _ => cases h

/-- A target address-copy value kept byte by byte (sub-word loads and stores): a source value
`raw k o n` (guard implied) whose bytes `j < n` are the target's bytes. -/
def rawKept (src : List (Sym × Field)) (d : CutData) (l : Leaf) (f : Field) : Bool :=
  match f.v with
  | .raw _ _ n => decide (n ≤ 8) && src.any fun a => a.2.v == f.v &&
      guardOk d.arms a.2.arms f.arms && (List.range n).all fun j =>
        (byteAt a.1 j).isSome && byteAt (f.loc.sym l.S) j == byteAt a.1 j
  | _ => false

theorem rawKept_sound {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine}
    (harm : ArmOk σ d.arms) {src : List (Sym × Field)}
    (hsrcF : ∀ a ∈ src, ArmOk σ a.2.arms → a.2.v.Holds σ m (a.1.eval (envOf d.shape σ m)))
    {f : Field} (hg : ArmOk σ f.arms)
    (hloc : f.loc.word σ m' = (f.loc.sym l.S).eval (envOf d.shape σ m))
    (h : rawKept src d l f = true) : f.v.Holds σ m' (f.loc.word σ m') := by
  obtain ⟨loc, g, v⟩ := f
  cases v with
  | raw k o n =>
    simp only [rawKept, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq,
      List.all_eq_true, List.mem_range] at h
    obtain ⟨hn, a, ha, ⟨hav, hga⟩, hb⟩ := h
    have hA := hsrcF a ha (guard_ok hga harm hg)
    rw [hav] at hA
    rw [hloc]
    intro c hs l' hh p hd j hj
    obtain ⟨hsome, heq⟩ := hb j hj
    obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp hsome
    rw [byteAt_sound (heq.trans hb') (by omega), ← byteAt_sound hb' (by omega)]
    exact hA c hs l' hh p hd j hj
  | _ => simp [rawKept] at h

/-- A target item value that rests on the source's row alone: vacuous (no arm reaching the source
is one of its arms, `armsOff`), kept (a source value free of the machine with the same symbolic
value, whose guard the target's implies), or an address copy kept byte by byte (`rawKept`). -/
def keptOk (src : List (Sym × Field)) (d : CutData) (l : Leaf) (f : Field) : Bool :=
  armsOff d.arms f.arms ||
    (f.v.free && src.any fun a =>
      a.2.v == f.v && guardOk d.arms a.2.arms f.arms && a.1 == f.loc.sym l.S) ||
    rawKept src d l f

theorem keptOk_sound {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine}
    (harm : ArmOk σ d.arms) {src : List (Sym × Field)}
    (hsrcF : ∀ a ∈ src, ArmOk σ a.2.arms → a.2.v.Holds σ m (a.1.eval (envOf d.shape σ m)))
    {f : Field} (hg : ArmOk σ f.arms)
    (hloc : f.loc.word σ m' = (f.loc.sym l.S).eval (envOf d.shape σ m))
    (h : keptOk src d l f = true) : f.v.Holds σ m' (f.loc.word σ m') := by
  simp only [keptOk, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  rcases h with (hoff | ⟨hfree, a, ha, ⟨hav, hga⟩, hsym⟩) | h
  · exact (armsOff_sound hoff harm hg).elim
  · rw [hloc, ← hsym]
    have := hsrcF a ha (guard_ok hga harm hg)
    rw [hav] at this
    exact holds_free hfree this
  · exact rawKept_sound harm hsrcF hg hloc h

/-! ## Legacy chain id, tag and `v` (the leaves from `0x80001fac` and `0x80002004`) -/

/-- The source's symbolic value of limb `i` of item `k`'s `u256`, its guard implied by `g`. -/
def limbSym (src : List (Sym × Field)) (arms g : List Nat) (k i : Nat) : Option Sym :=
  (src.find? fun a => a.2.v == .num k 32 i && guardOk arms a.2.arms g).map (·.1)

theorem limbSym_spec {src : List (Sym × Field)} {arms g : List Nat} {k i : Nat} {s : Sym}
    (h : limbSym src arms g k i = some s) :
    ∃ a ∈ src, a.1 = s ∧ a.2.v = .num k 32 i ∧ guardOk arms a.2.arms g = true := by
  unfold limbSym at h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  have hp := List.find?_some ha
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨a, List.mem_of_find?_eq_some ha, rfl, hp.1, hp.2⟩

/-- `v_raw < q` (1 or 0) as the binary computes it from the limbs `A0..A3`. -/
def ltSym (A0 A1 A2 A3 : Sym) (q : Nat) : Sym :=
  .bin .and (.bin .sltu (.bin .or A1 (.bin .or A2 A3)) (.lit 1)) (.bin .sltu A0 (.lit q))

/-- The legacy chain id `(v_raw - 35) / 2 mod 2^64` as the binary computes it from limbs 0, 1. -/
def lcSym (A0 A1 : Sym) : Sym :=
  .bin .or (.bin .srl (.bin .add A0 (.lit (2 ^ 64 - 35))) (.lit 1))
    (.bin .sll (.bin .add (.bin .add A1 (.bin .sltu (.bin .add A0 (.lit (2 ^ 64 - 35))) A0))
      (.lit (2 ^ 64 - 1))) (.lit 63))

/-- A target legacy chain id, tag or `v` (`legacyV`) from the source's limbs of `v_raw` (item `k`,
guards implied) under the leaf's conditions on `v_raw < 35` and `v_raw < 27`: the chain id
`lcSym` when `35 ≤ v_raw` (anything otherwise); the tag 1 when `35 ≤ v_raw`, else 0 (a literal or
a value the conditions say is zero); `v` the low bit of `v_raw - 35`, `v_raw - 27` when
`27 ≤ v_raw < 35`, or 0 below 27. -/
def legacyOk (src : List (Sym × Field)) (d : CutData) (l : Leaf) (f : Field) : Bool :=
  match limbSym src d.arms f.arms f.v.k 0, limbSym src d.arms f.arms f.v.k 1,
    limbSym src d.arms f.arms f.v.k 2, limbSym src d.arms f.arms f.v.k 3 with
  | some A0, some A1, some A2, some A3 =>
    let s := f.loc.sym l.S
    let ge := fun q => l.conds.contains (.eq (ltSym A0 A1 A2 A3 q) (.lit 0))
    let lt := fun q => l.conds.contains (.ne (ltSym A0 A1 A2 A3 q) (.lit 0))
    match f.v with
    | .lc _ => lt 35 || (ge 35 && s == lcSym A0 A1)
    | .lt _ => (ge 35 && s == .lit 1) ||
        (lt 35 && (s == .lit 0 || l.conds.contains (.eq s (.lit 0))))
    | .lv _ => (ge 35 && s == .bin .and (.bin .add A0 (.lit (2 ^ 64 - 35))) (.lit 1)) ||
        (lt 35 && ge 27 && s == .bin .add A0 (.lit (2 ^ 64 - 27))) || (lt 27 && s == .lit 0)
    | _ => false
  | _, _, _, _ => false

theorem numVal32_lt (p : Nat) (bs : List Byte) (h : Nat) :
    numVal 32 p (TX.itemPayload bs h p) < 2 ^ 256 := by
  unfold numVal
  split
  · exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  · have hb := be_lt (TX.itemPayload bs h p)
    have hl : (TX.itemPayload bs h p).length ≤ 32 := by
      simp only [TX.itemPayload, List.length_take]; omega
    calc _ < 256 ^ _ := hb
      _ ≤ 256 ^ 32 := Nat.pow_le_pow_right (by decide) hl
      _ = 2 ^ 256 := rfl

theorem legacyOk_sound {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine}
    (harm : ArmOk σ d.arms) {src : List (Sym × Field)}
    (hsrcF : ∀ a ∈ src, ArmOk σ a.2.arms → a.2.v.Holds σ m (a.1.eval (envOf d.shape σ m)))
    (hc : ∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true)
    {f : Field} (hg : ArmOk σ f.arms)
    (hloc : f.loc.word σ m' = (f.loc.sym l.S).eval (envOf d.shape σ m))
    (h : legacyOk src d l f = true) : f.v.Holds σ m' (f.loc.word σ m') := by
  unfold legacyOk at h
  split at h
  case h_2 => cases h
  next A0 A1 A2 A3 h0 h1 h2 h3 =>
  have hlimb : ∀ {i A}, limbSym src d.arms f.arms f.v.k i = some A →
      FieldVal.Holds σ m (.num f.v.k 32 i) (A.eval (envOf d.shape σ m)) := by
    intro i A hA
    obtain ⟨a, ha, rfl, hv, hga⟩ := limbSym_spec hA
    have := hsrcF a ha (guard_ok hga harm hg)
    rwa [hv] at this
  have H0 := hlimb h0; have H1 := hlimb h1; have H2 := hlimb h2; have H3 := hlimb h3
  rw [hloc]
  intro c hs l' hh p hd
  have e0 : A0.eval (envOf d.shape σ m) = _ := H0 c hs l' hh p hd
  have e1 : A1.eval (envOf d.shape σ m) = _ := H1 c hs l' hh p hd
  have e2 : A2.eval (envOf d.shape σ m) = _ := H2 c hs l' hh p hd
  have e3 : A3.eval (envOf d.shape σ m) = _ := H3 c hs l' hh p hd
  generalize hV : numVal 32 p (TX.itemPayload (σ.payload.drop c) hh p) = V at e0 e1 e2 e3
  have hV256 : V < 2 ^ 256 := hV ▸ numVal32_lt p _ hh
  have hlt : ∀ q, q < 2 ^ 64 → (ltSym A0 A1 A2 A3 q).eval (envOf d.shape σ m) =
      if V < q then 1 else 0 := fun q hq => by
    simp only [ltSym, Sym.eval_bin, BinOp.eval, Sym.eval_lit, e0, e1, e2, e3]
    exact lt_word hV256 hq
  have hge : ∀ q, q < 2 ^ 64 → SBool.eq (ltSym A0 A1 A2 A3 q) (.lit 0) ∈ l.conds → q ≤ V :=
    fun q hq hm => by
      have := hc _ hm
      simp only [SBool.eval, hlt q hq, Sym.eval_lit, beq_iff_eq] at this
      by_cases hn : V < q
      · rw [if_pos hn] at this
        exact absurd this (by decide)
      · omega
  have hlt' : ∀ q, q < 2 ^ 64 → SBool.ne (ltSym A0 A1 A2 A3 q) (.lit 0) ∈ l.conds → V < q :=
    fun q hq hm => by
      have := hc _ hm
      simp only [SBool.eval, hlt q hq, Sym.eval_lit, bne_iff_ne, ne_eq] at this
      by_cases hn : V < q
      · exact hn
      · rw [if_neg hn] at this
        exact absurd rfl this
  obtain ⟨loc, g, v⟩ := f
  cases v with
  | lc k =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    show 35 ≤ _ → _ = _
    rw [hV]
    intro h35
    rcases h with hm | ⟨-, hs'⟩
    · exact absurd (hlt' 35 (by decide) hm) (by omega)
    · rw [hs']
      simp only [lcSym, Sym.eval_bin, BinOp.eval, Sym.eval_lit, e0, e1]
      exact lc35 h35
  | lt k =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    show _ = if 35 ≤ _ then 1 else 0
    rw [hV]
    rcases h with ⟨hm, hs'⟩ | ⟨hm, hs' | hs'⟩
    · rw [hs', if_pos (hge 35 (by decide) hm)]; rfl
    · rw [hs', if_neg (by have := hlt' 35 (by decide) hm; omega)]; rfl
    · have := hc _ hs'
      simp only [SBool.eval, Sym.eval_lit, beq_iff_eq] at this
      rw [this, if_neg (by have := hlt' 35 (by decide) hm; omega)]; rfl
  | lv k =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    show _ = w (legacyV _).2
    rw [hV]
    rcases h with (⟨hm, hs'⟩ | ⟨⟨hm, hm'⟩, hs'⟩) | ⟨hm, hs'⟩
    · have h35 := hge 35 (by decide) hm
      rw [hs']
      simp only [Sym.eval_bin, BinOp.eval, Sym.eval_lit, e0]
      rw [lv35 h35]
      simp only [legacyV, if_pos h35]
    · have h35 := hlt' 35 (by decide) hm
      have h27 := hge 27 (by decide) hm'
      rw [hs']
      simp only [Sym.eval_bin, BinOp.eval, Sym.eval_lit, e0]
      rw [lv27 h27 h35]
      simp only [legacyV, if_neg (show ¬ 35 ≤ V by omega), if_pos h27]
    · have h27 := hlt' 27 (by decide) hm
      rw [hs']
      simp only [legacyV, if_neg (show ¬ 35 ≤ V by omega), if_neg (show ¬ 27 ≤ V by omega)]
      rfl
  | _ => simp at h

/-- A target constant word: the leaf's literal, or a value the leaf's conditions fix. -/
def cstOk (l : Leaf) (f : Field) : Bool :=
  match f.v with
  | .cst v => f.loc.sym l.S == .lit v || l.conds.contains (.eq (f.loc.sym l.S) (.lit v))
  | _ => false

theorem cstOk_sound {l : Leaf} {σ : Sig} {m' : Machine} {env : Env} {f : Field}
    (hc : ∀ b ∈ l.conds, b.eval env = true)
    (hloc : f.loc.word σ m' = (f.loc.sym l.S).eval env) (h : cstOk l f = true) :
    f.v.Holds σ m' (f.loc.word σ m') := by
  obtain ⟨loc, g, v⟩ := f
  cases v with
  | cst v =>
    simp only [cstOk, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    intro _ _ _ _ _ _
    show _ = _
    rw [hloc]
    rcases h with h | h
    · rw [h]; rfl
    · have := hc _ h
      simpa [SBool.eval] using this
  | _ => simp [cstOk] at h

/-- A target item value: one that rests on the source's row (`keptOk`), from the source's
`decodeItem` outcome (`fieldFrom`), a byte-loop step (`loopFrom`), the legacy chain id, tag
or `v` from the source's limbs of `v_raw` (`legacyOk`), or a constant (`cstOk`). -/
def fieldOk (src : List (Sym × Field)) (d : CutData) (l : Leaf) (f : Field) : Bool :=
  f.loc.fine && (keptOk src d l f || fieldFrom d l (f.loc, f.v) ||
    loopFrom src d l f.arms (f.loc, f.v) || legacyOk src d l f || cstOk l f)

/-- The carry check of a leaf for the target's item values `fs`, from the source's `src`. -/
def fieldsCarry (src : List (Sym × Field)) (d : CutData) (l : Leaf) (fs : List Field) : Bool :=
  fs.all (fieldOk src d l)

theorem fieldsCarry_sound {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine}
    (C : Ctx d l σ m m') (hpc : d.pc ≠ entry) (hsrc : SrcOk d = true) (hA : (mkCut d).A σ m)
    (hc : ∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true) {fs : List Field}
    (h : fieldsCarry (srcFields d) d l fs = true) : FieldsOk σ m' fs := by
  have hsrcF := srcFields_sound hpc hsrc hA C.wf C.hm C.hS
  intro f hf hg
  have h1 := List.all_eq_true.mp h f hf
  simp only [fieldOk, Bool.and_eq_true, Bool.or_eq_true] at h1
  obtain ⟨hfine, (((h1 | h1) | h1) | h1) | h1⟩ := h1
  · exact keptOk_sound C.F.arms hsrcF hg (loc_word_eval C.wf' C.hm' C.hS' hfine) h1
  · exact fieldFrom_sound C hpc hsrc hA hc hfine h1
  · exact loopFrom_sound C hc hsrcF hg hfine h1
  · exact legacyOk_sound C.F.arms hsrcF hc hg (loc_word_eval C.wf' C.hm' C.hS' hfine) h1
  · exact cstOk_sound hc (loc_word_eval C.wf' C.hm' C.hS' hfine) h1

/-! ## Checks of the current item (open assertion item 2) -/

/-- The `isList` bit of the outcome at `ko`. -/
def isL (ko : Nat) : Sym := .bin .and (.init 0 (ko + 16) 1) (.lit 1)

/-- At a `decodeItem` return site, when item `k` decodes: the outcome's `isList` bit. -/
theorem f2_list {d : CutData} {σ : Sig} {m : Machine} {ko k : Nat} (hpc : d.pc ≠ entry)
    (hsrc : SrcOk d = true) (hadv : advOf d = some (ko, k)) (hA : (mkCut d).A σ m) :
    ∀ c, skip k σ.payload = some c → ∀ l h p, F2.decode (σ.payload.drop c) = .success l h p →
      (isL ko).eval (envOf d.shape σ m) = if l then 1 else 0 := by
  intro c hs l h p hd
  obtain ⟨c1, before, hs1, -, hko, hres⟩ := f2_out hpc hsrc hadv hA
  rw [hs, Option.some.injEq] at hs1
  subst hs1
  have hrl : (F2.result40 (σ.inp + w c) (σ.payload.drop c) before).length = 40 := by
    simp [F2.result40]
  simp only [isL, Sym.eval_bin, Sym.eval_lit, BinOp.eval]
  rw [init_frame hres (by rw [hrl]; omega),
    List.drop_eq_getElem_cons (by rw [hrl]; omega)]
  simp only [List.take_succ_cons, List.take_zero, F2.result40, List.getElem_map,
    List.getElem_range, F2.resultByte, hd, F2.successByte, if_neg (show ¬ (16 < 8) by decide),
    if_neg (show ¬ (16 < 16) by decide), if_pos (show (16 = 16) from rfl)]
  cases l <;> simp only [if_true, Bool.false_eq_true, if_false] <;> decide

/-- When the outcome at `ko` holds item `k` (`decodeItem` success), the leaf's conditions say its
error halfword is zero. -/
theorem f2_ok {d : CutData} {σ : Sig} {m : Machine} {ko k : Nat} (hpc : d.pc ≠ entry)
    (hsrc : SrcOk d = true) (hadv : advOf d = some (ko, k)) (hA : (mkCut d).A σ m)
    (herr : (Sym.init 0 (ko + 32) 2).eval (envOf d.shape σ m) = 0) :
    ∃ c l h p, skip k σ.payload = some c ∧ F2.decode (σ.payload.drop c) = .success l h p := by
  obtain ⟨c, before, hs, -, hko, hres⟩ := f2_out hpc hsrc hadv hA
  have hrl : (F2.result40 (σ.inp + w c) (σ.payload.drop c) before).length = 40 := by
    simp [F2.result40]
  rw [init_frame hres (by rw [hrl]; omega), TX.result40_err] at herr
  have hne := (TX.err_half).mp (by simpa using herr)
  cases hd : F2.decode (σ.payload.drop c) with
  | error => exact absurd hd hne
  | success l h p => exact ⟨c, l, h, p, hs, hd⟩

/-- The leaf's conditions on the outcome at `ko` for the check `ch`. -/
def chkCond (conds : List SBool) (ko : Nat) : Chk → Bool
  | .str => conds.contains (.eq (isL ko) (.lit 0))
  | .le n => conds.contains (.eq (isL ko) (.lit 0)) &&
      match lenBound conds ko with | some b => decide (b ≤ n) | none => false
  | .addr => conds.contains (.eq (isL ko) (.lit 0)) &&
      match outLen conds ko with | some n => n == 0 || n == 20 | none => false
  | .list => conds.contains (.ne (isL ko) (.lit 0))
  | .al => false

theorem chkCond_ok {d : CutData} {l : Leaf} {σ : Sig} {m : Machine} {ko k : Nat}
    (hpc : d.pc ≠ entry) (hsrc : SrcOk d = true) (hadv : advOf d = some (ko, k))
    (hA : (mkCut d).A σ m) (hc : ∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true)
    {c : Nat} (hs : skip k σ.payload = some c) {li : Bool} {h p : Nat}
    (hd : F2.decode (σ.payload.drop c) = .success li h p) (hfit : h + p < 2 ^ 64) {ch : Chk}
    (hch : chkCond l.conds ko ch = true) : ch.Ok (σ.payload.drop c) := by
  have hli := f2_list hpc hsrc hadv hA c hs li h p hd
  have hP := (f2_words hpc hsrc hadv hA c hs li h p hd).1
  have hstr : ∀ (hstr : l.conds.contains (.eq (isL ko) (.lit 0)) = true), li = false := by
    intro hstr
    have := hc _ (List.contains_iff_mem.mp hstr)
    simp only [SBool.eval, Sym.eval_lit, beq_iff_eq, hli] at this
    cases li
    · rfl
    · exact absurd this (by decide)
  cases ch with
  | str => exact ⟨h, p, by rw [← hstr hch]; exact hd⟩
  | le n =>
    simp only [chkCond, Bool.and_eq_true] at hch
    obtain ⟨h1, h2⟩ := hch
    split at h2
    case h_2 => cases h2
    next b hb =>
    simp only [decide_eq_true_eq] at h2
    have hqb := hc _ (lenBound_spec hb)
    simp only [SBool.eval, Sym.eval_lit, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not,
      Nat.not_lt, BitVec.toNat_ofNat, hP, w] at hqb
    refine ⟨h, p, by rw [← hstr h1]; exact hd, ?_⟩
    have : p % 2 ^ 64 = p := Nat.mod_eq_of_lt (by omega)
    omega
  | addr =>
    simp only [chkCond, Bool.and_eq_true] at hch
    obtain ⟨h1, h2⟩ := hch
    split at h2
    case h_2 => cases h2
    next n hn =>
    simp only [Bool.or_eq_true, beq_iff_eq] at h2
    have hql := hc _ (outLen_spec hn)
    simp only [SBool.eval, Sym.eval_lit, beq_iff_eq, hP, w] at hql
    have := congrArg BitVec.toNat hql
    simp only [BitVec.toNat_ofNat] at this
    refine ⟨h, p, by rw [← hstr h1]; exact hd, ?_⟩
    have : p % 2 ^ 64 = p := Nat.mod_eq_of_lt (by omega)
    omega
  | list =>
    simp only [chkCond] at hch
    have := hc _ (List.contains_iff_mem.mp hch)
    simp only [SBool.eval, Sym.eval_lit, bne_iff_ne, ne_eq, hli] at this
    cases li
    · exact absurd rfl this
    · exact ⟨h, p, hd⟩
  | al => simp [chkCond] at hch

/-- The target's checked items: no more than the source's, or one more, the item whose outcome the
source holds passing its check for every arm (or TX's access list, accepted). -/
def chkStep (d : CutData) (l : Leaf) (K' : Nat) : Bool :=
  decide (K' ≤ srcChk d) ||
  (decide (K' = srcChk d + 1) && !d.arms.isEmpty &&
   match advUse d l with
   | some (ko, k) => k == srcChk d && d.arms.all fun a => armsFit [a] k &&
       match (armChecks a)[k]? with
       | some ch => chkCond l.conds ko ch
       | none => true
   | none => (txRest d l).any (·.k == srcChk d + 1) &&
       d.arms.all fun a => (armChecks a)[srcChk d]? == some .al)

theorem chkStep_sound {d : CutData} {l : Leaf} {σ : Sig} {m : Machine} (hpc : d.pc ≠ entry)
    (hsrc : SrcOk d = true) (hA : (mkCut d).A σ m)
    (hc : ∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true) (F : Facts d σ m) {K' : Nat}
    (h : chkStep d l K' = true) : ChecksOk σ K' := by
  simp only [chkStep, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at h
  rcases h with h | ⟨⟨hK, hne⟩, h⟩
  · exact F.chk.mono h
  have ht : σ.t ∈ d.arms := by
    rcases F.arms with h0 | h0
    · exact absurd h0 hne
    · exact h0
  subst hK
  intro i hi c hs ch hch
  by_cases hik : i < srcChk d
  · exact F.chk i hik c hs ch hch
  have hi' : i = srcChk d := by omega
  subst hi'
  split at h
  · next ko k hadv =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨hk, hall⟩ := h
    subst hk
    obtain ⟨hadv', herrc⟩ := advUse_spec hadv
    have herr := hc _ herrc
    simp only [SBool.eval, Sym.eval_lit, beq_iff_eq] at herr
    obtain ⟨c1, li, h, p, hs1, hd⟩ := f2_ok hpc hsrc hadv' hA herr
    rw [hs, Option.some.injEq] at hs1
    subst hs1
    have hta := hall σ.t ht
    simp only [Bool.and_eq_true, hch] at hta
    obtain ⟨hfit, hcond⟩ := hta
    have hf := fit_of_arms F.common.2.1 (.inr (List.mem_singleton_self _)) hfit hs
    obtain ⟨-, -, h64⟩ := TX.fits_bounds hf hd
    exact chkCond_ok hpc hsrc hadv' hA hc hs hd h64 hcond
  · simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨r, hr, hrk⟩, hall⟩ := h
    have hal := hall σ.t ht
    rw [hch, Option.some.injEq] at hal
    subst hal
    obtain ⟨-, c0, es, n, hs0, hcand⟩ := tx_rest_al hpc hA hc r hr
    rw [hrk, Nat.add_sub_cancel, hs, Option.some.injEq] at hs0
    subst hs0
    exact ⟨es, n, hcand⟩

/-- An `alloc` call's arguments: alignment `a2 ≤ 4`; size `a1` a literal in `(0, 2^63)`, or the
payload length of the source's `decodeItem` outcome, nonzero by the leaf's condition, of an item
whose header fits (`armsFit`: then it is at most the payload length). -/
def allocArgs (d : CutData) (l : Leaf) : Bool :=
  (match l.S.reg 12 with
   | .lit v => decide (v % 2 ^ 64 ≤ 4)
   | _ => false) &&
  match l.S.reg 11 with
  | .lit n => decide (0 < n % 2 ^ 64 ∧ n % 2 ^ 64 < 2 ^ 63)
  | x => match advUse d l with
    | some (ko, k) => x == .init 0 (ko + 8) 8 && l.conds.contains (.ne x (.lit 0)) &&
        armsFit d.arms k
    | none => false

/-- A TX call's arguments: the result and `rest` slots 8-aligned and apart, `a1` the allocator
object, and for every arm reaching the call `rest` after its typed head (`alIdx`), which the
site's checks cover. -/
def txArgs (s : Site) : Bool :=
  match txSite s with
  | some (ko, ro) => decide (ko % 8 = 0 ∧ ro % 8 = 0 ∧ (ko + 24 ≤ ro ∨ ro + 16 ≤ ko)) &&
      s.shape.regs.lookup 11 == some (.ao 0) && !s.arms.isEmpty &&
      s.arms.all fun a => decide (1 ≤ a ∧ a ≤ 4 ∧ alIdx a ≤ chkCount s.rest) &&
        s.rest.contains ⟨.slot ro, false, alIdx a⟩ &&
        s.rest.contains ⟨.slot (ro + 8), true, alIdx a⟩
  | none => false

/-- A call's arguments by callee kind: `decodeItem` (an 8-aligned outcome slot and the `rest`
slice, `f2Site`), `alloc` (`allocArgs`), `memcpy` (`memcpyArgs`), TX (`txArgs`). -/
def argsOk (d : CutData) (l : Leaf) (s : Site) : Bool :=
  match s.kind with
  | .f2 => match f2Site s with
    | some (ko, _) => decide (ko % 8 = 0)
    | none => false
  | .alloc => allocArgs d l
  | .memcpy => memcpyArgs d l
  | .tx => txArgs s
  | _ => false

/-- The payload is shorter than `2^63` (it is in the input buffer or RAM). -/
theorem len_lt {σ : Sig} (hpre : Pre σ.A σ.g σ.m) : σ.len < 2 ^ 63 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hia, -⟩ := hpre
  have hia' : (Layout.inputLo ≤ σ.inp.toNat ∧ σ.inp.toNat + σ.len ≤ Layout.inputHi) ∨
      (Layout.ramLo ≤ σ.inp.toNat ∧ σ.inp.toNat + σ.len ≤ Layout.ramHi) := hia
  unfold Layout.inputHi Layout.ramHi at hia'
  omega

/-! ## Result buffers carried by a leaf (stage B) -/

theorem ret_noCp (v : BufVal) : v.ret.isCp = false := by cases v <;> rfl

/-- The source's buffer rows, pointer and length as symbolic values of its state, from the tables
`cb` (cuts reached by jumps) and `sb` (call sites): at a cut reached by jumps its `cb` rows; at a
return site the call site's `sb` rows at locations the call keeps, read as `keptSym` (a `memcpy`
makes the pending copy, `BufVal.ret`); at a cut that is both, the `cb` rows the call site's row
also states at kept locations read alike either way. -/
def srcBufsOf (cb sb : Nat → List BufRow) (d : CutData) : List (Sym × Sym × BufRow) :=
  match d.site with
  | none => (cb d.pc).filterMap fun b =>
      if b.loc.fine && b.len.fine && !b.v.isCp then
        some (b.loc.sym d.shape.S, b.len.sym d.shape.S, b) else none
  | some s => if d.plain then
      (cb d.pc).filterMap fun b =>
        if b.loc.fine && b.len.fine && !b.v.isCp && siteKeeps s b.loc && siteKeeps s b.len &&
            (sb d.pc).contains b && keptSym b.loc == some (b.loc.sym d.shape.S) &&
            keptSym b.len == some (b.len.sym d.shape.S) then
          some (b.loc.sym d.shape.S, b.len.sym d.shape.S, b) else none
    else
      (sb d.pc).filterMap fun b =>
        if siteKeeps s b.loc && siteKeeps s b.len && (!b.v.isCp || s.kind == .memcpy) then
          match keptSym b.loc, keptSym b.len with
          | some x, some y => some (x, y, { b with v := b.v.ret })
          | _, _ => none
        else none

def srcBufs (d : CutData) : List (Sym × Sym × BufRow) := srcBufsOf cutBufs siteBufs d

/-- The source's buffer rows hold over the blocks `Xo`. -/
def SrcBufsOk (d : CutData) (σ : Sig) (m : Machine) (Xo : List (Word × Nat)) : Prop :=
  ∀ a ∈ srcBufs d, ArmOk σ a.2.2.arms →
    a.2.2.v.At σ m Xo (a.1.eval (envOf d.shape σ m)) (a.2.1.eval (envOf d.shape σ m))

theorem srcBufs_noCp {d : CutData} {a : Sym × Sym × BufRow} (ha : a ∈ srcBufs d) :
    a.2.2.v.isCp = false := by
  unfold srcBufs srcBufsOf at ha
  split at ha
  · obtain ⟨b, -, hb⟩ := List.mem_filterMap.mp ha
    split at hb
    · next h =>
      simp only [Option.some.injEq] at hb; subst hb
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2
    · cases hb
  · split at ha
    · obtain ⟨b, -, hb⟩ := List.mem_filterMap.mp ha
      split at hb
      · next h =>
        simp only [Option.some.injEq] at hb; subst hb
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1.1.1.1.1.2
      · cases hb
    · obtain ⟨b, -, hb⟩ := List.mem_filterMap.mp ha
      split at hb
      · split at hb
        · simp only [Option.some.injEq] at hb; subst hb; exact ret_noCp _
        · cases hb
      · cases hb

/-- The rows of a cut reached by jumps from its `BufsOk`. -/
theorem srcBufs_plain {d : CutData} {σ : Sig} {m : Machine} {Xo : List (Word × Nat)}
    (hs : d.site = none) (hwf : Env.WF (envOf d.shape σ m) d.shape.S)
    (hm : Match (envOf d.shape σ m) d.shape.S m) (hS : BaseRegs d.shape.S)
    (hb : BufsOk σ m Xo (cutBufs d.pc)) : SrcBufsOk d σ m Xo := by
  intro a ha hg
  unfold srcBufs srcBufsOf at ha
  rw [hs] at ha
  obtain ⟨b, hbm, hba⟩ := List.mem_filterMap.mp ha
  split at hba
  · next h =>
    simp only [Option.some.injEq] at hba; subst hba
    simp only [Bool.and_eq_true] at h
    have := hb b hbm hg
    rwa [loc_word_eval hwf hm hS h.1.1, loc_word_eval hwf hm hS h.1.2] at this
  · cases hba

/-- A location a call keeps, read as `keptSym` at the return machine, is its word at the call. -/
theorem kept_word {d : CutData} {s : Site} {σ : Sig} {x : Idx} {r : Nat} {mc m : Machine}
    (hk : s.kind.SiteFine s = true) (hsite : SiteA s r σ x mc)
    (hpost : (calleeOf s.kind).Post σ x mc m) {loc : Loc} (hl : siteKeeps s loc = true)
    {y : Sym} (hy : keptSym loc = some y) : y.eval (envOf d.shape σ m) = loc.word σ mc := by
  obtain ⟨hret, hcm, hkeep⟩ := ret_common hk hsite hpost
  exact kept_sym hcm.avail hret (fun o he ho => hkeep o ho (by rw [he] at hl; exact hl)) hy

/-- `memcpy`'s pending copy of item `k`'s payload into the block `b`, once made. -/
theorem memcpy_data {σ : Sig} {mc m : Machine} (hc : Common σ mc) (hq : ziskMemcpy mc = some m)
    {L X Xo : List (Word × Nat)} (hlive : Live σ mc L X) {b : Word × Nat} (hbX : b ∈ X)
    (hbo : b ∈ Xo) (hcov : ∀ j < (mc.reg 12).toNat, InRange b.1 b.2 (mc.reg 10 + BitVec.ofNat 64 j))
    {k : Nat} (hlen : (FieldVal.len k).Holds σ mc (mc.reg 12))
    (hptr : (FieldVal.ptr k).Holds σ mc (mc.reg 11)) :
    BufVal.At σ m Xo (mc.reg 10) (mc.reg 12) (.data k) := by
  intro c hs hf l h p hd hp
  have hpre := hc.2.1
  have hl12 : mc.reg 12 = w p := hlen c hs l h p hd
  have hp11 := hptr c hs l h p hd
  simp only [FieldVal.At] at hl12 hp11
  obtain ⟨-, hle, h64⟩ := TX.fits_bounds hf hd
  have hpl := payload_length hf hd
  have hlen' := payload_len hpre
  have hcl := skip_le hs
  simp only [List.length_drop] at hle
  have hnot : (σ.payload.drop c).head? ≠ some 128 := fun h' => by
    have := (decode_hdr hd).2 h'; omega
  rw [if_neg hnot] at hp11
  have h12 : (mc.reg 12).toNat = p := by rw [hl12]; simp only [w, BitVec.toNat_ofNat]; omega
  have hlt := len_lt hpre
  have hfit := pre_fit hpre ((σ.inp, σ.len), inR) (by simp [shapeFull])
  simp only at hfit
  have hio : (mc.reg 11).toNat = σ.inp.toNat + (c + h) := by
    rw [hp11]; exact toNat_add_ofNat (by omega)
  obtain ⟨hpos, hram, -⟩ := hlive.2.2 b hbX
  have hb0 := hcov 0 (by omega)
  rw [show mc.reg 10 + BitVec.ofNat 64 0 = mc.reg 10 by simp] at hb0
  unfold RamRange at hram
  simp only [InRange] at hb0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hia, hbytes, -, -, -, -, -, -, -, -, -, -, -, -, d24, -,
    hP⟩ := hpre
  have hia' : (Layout.inputLo ≤ σ.inp.toNat ∧ σ.inp.toNat + σ.len ≤ Layout.inputHi) ∨
      (Layout.ramLo ≤ σ.inp.toNat ∧ σ.inp.toNat + σ.len ≤ Layout.ramHi) := hia
  have hne : mc.reg 10 ≠ mc.reg 11 := by
    intro he
    apply hP (mc.reg 11) (.inr (.inr (.inl ?_)))
    · rw [← he]
      exact blk_gpriv hlive hbX (a := mc.reg 10) (by simp only [InRange]; omega)
    · show σ.inp.toNat ≤ (mc.reg 11).toNat ∧ (mc.reg 11).toNat < σ.inp.toNat + σ.len
      rw [hio]; omega
  refine ⟨hl12, ⟨b, hbo, fun j hj => hcov j (by rw [hpl] at hj; omega)⟩, fun j hj => ?_⟩
  rw [hpl] at hj
  rw [memcpy_dst hq (by omega) hne (by unfold Layout.ramHi at hram; omega) (by
    rw [hio]; unfold Layout.inputHi Layout.ramHi at hia'; omega) (by
    show ¬ ((BitVec.ofNat 64 Layout.extraParams).toNat ≤ (mc.reg 11 + BitVec.ofNat 64 j).toNat ∧
      (mc.reg 11 + BitVec.ofNat 64 j).toNat < (BitVec.ofNat 64 Layout.extraParams).toNat + 8)
    rw [toNat_add_ofNat (by rw [hio]; omega), hio]
    change TX.Apart TX.scratch 8 σ.inp σ.len at d24
    unfold TX.Apart TX.scratch at d24
    simp only [BitVec.toNat_ofNat, Layout.extraParams] at d24 ⊢
    omega)]
  rw [hp11, show σ.inp + w (c + h) + BitVec.ofNat 64 j = σ.inp + BitVec.ofNat 64 (c + h + j) by
    simp only [w]; rw [F1.add_add_ofNat], input_same hc (by omega),
    hbytes (c + h + j) (by rw [hlen']; omega)]
  simp only [TX.itemPayload, List.getElem_take, List.getElem_drop]
  congr 2; omega

/-- `memcpy` keeps `Live` and the blocks `Xo`. -/
theorem memcpy_live {σ : Sig} {mc m : Machine} (hc : Common σ mc) (hq : ziskMemcpy mc = some m)
    (hp : Preserved mc m) {L Xo Xl : List (Word × Nat)} (hlive : Live σ mc L (Xo ++ Xl))
    (hix : MemDst mc Xl) : Live σ m L (Xo ++ Xl) ∧ XoKept Xo mc m := by
  have hpre := hc.2.1
  let R : Word → Prop := fun a =>
    InRange (mc.reg 10) (mc.reg 12).toNat a ∨ InRange TX.scratch 8 a
  have hso : SameOutside R mc m := fun a ha =>
    memcpy_out hq (fun h => ha (.inl h)) (fun h => ha (.inr h))
  refine ⟨live_keep hlive hso hp fun a h hP => h.elim (fun h => ?_)
      (fun h => (scratch_R hpre h).2.1 (priv_sub hpre hlive hP)),
    xoKept_of hlive hso fun a h => h.elim (fun h => .inr (.inr (memDst_in hix h)))
      (fun h => .inr (.inl (scratch_R hpre h).2.1))⟩
  obtain ⟨b, hb, hin⟩ := memDst_in hix h
  exact blk_not_priv hlive (List.mem_append_right _ hb) hin hP

/-- A return site's rows (not also a jump target) from the call site's live list and rows:
the blocks `Xo` and their rows survive the call; after `memcpy` its destination block joins
`Xo` with the copied item. -/
theorem srcBufs_ret {d : CutData} {s : Site} {σ : Sig} {x : Idx} {mc m : Machine}
    (hs : d.site = some s) (hpl : d.plain = false) (hk : s.kind.SiteFine s = true)
    (hsite : SiteA s d.pc σ x mc) (hpost : (calleeOf s.kind).Post σ x mc m)
    {L Xo Xl : List (Word × Nat)} (hlive : Live σ mc L (Xo ++ Xl)) (hix : IdxX s.kind x mc L Xl)
    (hb : BufsOk σ mc Xo (siteBufs d.pc)) :
    ∃ L' Xo' Xl', Live σ m L' (Xo' ++ Xl') ∧ SrcBufsOk d σ m Xo' ∧
      (s.kind ≠ .memcpy ∨ (siteBufs d.pc).all (fun b => !b.v.isCp) = true → Xo' = Xo) := by
  have hrow : ∀ a ∈ srcBufs d, ∃ b ∈ siteBufs d.pc, a.2.2 = { b with v := b.v.ret } ∧
      (!b.v.isCp || s.kind == .memcpy) = true ∧
      a.1.eval (envOf d.shape σ m) = b.loc.word σ mc ∧
      a.2.1.eval (envOf d.shape σ m) = b.len.word σ mc := by
    intro a ha
    unfold srcBufs srcBufsOf at ha
    rw [hs] at ha
    simp only [hpl, Bool.false_eq_true, if_false] at ha
    obtain ⟨b, hbm, hba⟩ := List.mem_filterMap.mp ha
    split at hba
    · next h =>
      simp only [Bool.and_eq_true] at h
      split at hba
      · next y1 y2 h1 h2 =>
        simp only [Option.some.injEq] at hba; subst hba
        exact ⟨b, hbm, rfl, h.2, kept_word hk hsite hpost h.1.1 h1,
          kept_word hk hsite hpost h.1.2 h2⟩
      · cases hba
    · cases hba
  have hret_keep : ∀ a ∈ srcBufs d, ∀ (X : List (Word × Nat)), (∀ c ∈ Xo, c ∈ X) →
      XoKept Xo mc m → ArmOk σ a.2.2.arms →
      a.2.2.v.At σ m X (a.1.eval (envOf d.shape σ m)) (a.2.1.eval (envOf d.shape σ m)) ∨
        (s.kind = .memcpy ∧ (∃ b ∈ siteBufs d.pc, b.v.isCp = true) ∧ ∃ k, a.2.2.v = .data k ∧
          BufVal.At σ mc Xo (a.1.eval (envOf d.shape σ m)) (a.2.1.eval (envOf d.shape σ m))
            (.cp k)) := by
    intro a ha X hX hkp hg
    obtain ⟨b, hbm, he, hcp, h1, h2⟩ := hrow a ha
    rw [he] at hg ⊢
    have hbv := hb b hbm hg
    rw [← h1, ← h2] at hbv
    cases hv : b.v with
    | cp k =>
      rw [hv] at hbv hcp
      simp only [BufVal.isCp, Bool.not_true, Bool.false_or, beq_iff_eq] at hcp
      exact .inr ⟨hcp, ⟨b, hbm, by rw [hv]; rfl⟩, k, by simp [BufVal.ret, hv], hbv⟩
    | _ =>
      rw [hv] at hbv
      left
      simp only [hv, BufVal.ret]
      exact bufAt_mono hX (bufAt_keep hkp rfl hbv)
  by_cases hkd : s.kind = .memcpy
  · have hix' : MemDst mc Xl := by rw [hkd] at hix; exact hix
    have hq : ziskMemcpy mc = some m := by have := hpost.1; rw [hkd] at this; exact this
    obtain ⟨hlive', hkp⟩ := memcpy_live hsite.2.1 hq hpost.2 hlive hix'
    by_cases hnc : (siteBufs d.pc).all (fun b => !b.v.isCp) = true
    · refine ⟨L, Xo, Xl, hlive', fun a ha hg => ?_, fun _ => rfl⟩
      rcases hret_keep a ha Xo (fun _ h => h) hkp hg with h | ⟨-, ⟨b, hbm, hbc⟩, -⟩
      · exact h
      · have := List.all_eq_true.mp hnc b hbm
        rw [hbc] at this; cases this
    have hcp : ∀ a ∈ srcBufs d, ∀ X, (∀ c ∈ Xo, c ∈ X) → ArmOk σ a.2.2.arms →
        (∀ k, (FieldVal.len k).Holds σ mc (mc.reg 12) → (FieldVal.ptr k).Holds σ mc (mc.reg 11) →
          BufVal.At σ m X (mc.reg 10) (mc.reg 12) (.data k)) →
        a.2.2.v.At σ m X (a.1.eval (envOf d.shape σ m)) (a.2.1.eval (envOf d.shape σ m)) := by
      intro a ha X hX hg hdat
      rcases hret_keep a ha X hX hkp hg with h | ⟨-, -, k, hk', hcp⟩
      · exact h
      · obtain ⟨e1, e2, hl, hp⟩ := hcp
        rw [hk', e1, e2]
        exact hdat k hl hp
    rcases hix' with h0 | ⟨b, hbXl, hcov⟩
    · refine ⟨L, Xo, Xl, hlive', fun a ha hg => hcp a ha Xo (fun _ h => h) hg fun k hl _ => ?_,
        fun h => h.elim (absurd hkd) (absurd · hnc)⟩
      intro c hs' hf l h p hd hp
      have := hl c hs' l h p hd
      simp only [FieldVal.At] at this
      obtain ⟨-, -, h64⟩ := TX.fits_bounds hf hd
      rw [this] at h0
      simp only [w, BitVec.toNat_ofNat] at h0
      omega
    · have hperm : (Xo ++ Xl).Perm ((Xo ++ [b]) ++ Xl.erase b) := by
        rw [List.append_assoc, List.singleton_append]
        exact (List.perm_cons_erase hbXl).append_left Xo
      refine ⟨L, Xo ++ [b], Xl.erase b, live_perm hlive' hperm, fun a ha hg =>
        hcp a ha (Xo ++ [b]) (fun _ h => List.mem_append_left _ h) hg fun k hl hp =>
          memcpy_data hsite.2.1 hq hlive (List.mem_append_right _ hbXl)
            (List.mem_append_right _ (List.mem_singleton_self _)) hcov hl hp,
        fun h => h.elim (absurd hkd) (absurd · hnc)⟩
  · obtain ⟨L', Xl', hlive', hkp⟩ := ret_heap hk hsite hpost L Xo Xl hlive hix
    refine ⟨L', Xo, Xl', hlive', fun a ha hg => ?_, fun _ => rfl⟩
    rcases hret_keep a ha Xo (fun _ h => h) hkp hg with h | ⟨hm, -⟩
    · exact h
    · exact absurd hm hkd

/-- The source's rows over one of its live lists' `Xo`. -/
theorem srcHeap_of {d : CutData} {σ : Sig} {m : Machine} (hpc : d.pc ≠ entry)
    (hsrc : SrcOk d = true) (hA : (mkCut d).A σ m) (hwf : Env.WF (envOf d.shape σ m) d.shape.S)
    (hm : Match (envOf d.shape σ m) d.shape.S m) (hS : BaseRegs d.shape.S) :
    ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ SrcBufsOk d σ m Xo := by
  have hA' := hA
  simp only [mkCut, if_neg hpc, ACut] at hA'
  cases hs : d.site with
  | none =>
    rcases hA' with ⟨-, hP⟩ | ⟨s, hs', -⟩
    · obtain ⟨L, Xo, Xl, hlive, -, hb⟩ := hP.2.2.2.2.2.1
      exact ⟨L, Xo, Xl, hlive, srcBufs_plain hs hwf hm hS hb⟩
    · rw [hs] at hs'; cases hs'
  | some s =>
    have hSF : s.kind.SiteFine s = true := by
      simp only [SrcOk, hs, RetCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1
    cases hpl : d.plain with
    | false =>
      rcases hA' with ⟨hpl', -⟩ | ⟨s', hs', mc, x, hsite, hpost⟩
      · rw [hpl] at hpl'; cases hpl'
      rw [hs, Option.some.injEq] at hs'
      subst hs'
      obtain ⟨L, Xo, Xl, hlive, hix, -, hb⟩ := hsite.2.2.2.2.2.1.2
      obtain ⟨L', Xo', Xl', h1, h2, -⟩ := srcBufs_ret hs hpl hSF hsite hpost hlive hix hb
      exact ⟨L', Xo', Xl', h1, h2⟩
    | true =>
      have hrow : ∀ a ∈ srcBufs d, ∃ b ∈ cutBufs d.pc, a.2.2 = b ∧ b.loc.fine = true ∧
          b.len.fine = true ∧ b.v.isCp = false ∧ siteKeeps s b.loc = true ∧
          siteKeeps s b.len = true ∧ b ∈ siteBufs d.pc ∧ a.1 = b.loc.sym d.shape.S ∧
          a.2.1 = b.len.sym d.shape.S ∧ keptSym b.loc = some (b.loc.sym d.shape.S) ∧
          keptSym b.len = some (b.len.sym d.shape.S) := by
        intro a ha
        unfold srcBufs srcBufsOf at ha
        rw [hs] at ha
        simp only [hpl, if_true] at ha
        obtain ⟨b, hbm, hba⟩ := List.mem_filterMap.mp ha
        split at hba
        · next h =>
          simp only [Option.some.injEq] at hba
          subst hba
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem, beq_iff_eq] at h
          obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
          exact ⟨b, hbm, rfl, h1, h2, h3, h4, h5, h6, rfl, rfl, h7, h8⟩
        · cases hba
      rcases hA' with ⟨-, hP⟩ | ⟨s', hs', mc, x, hsite, hpost⟩
      · obtain ⟨L, Xo, Xl, hlive, -, hb⟩ := hP.2.2.2.2.2.1
        refine ⟨L, Xo, Xl, hlive, fun a ha hg => ?_⟩
        obtain ⟨b, hbm, he, hf1, hf2, -, -, -, -, e1, e2, -, -⟩ := hrow a ha
        rw [he] at hg ⊢
        rw [e1, e2, ← loc_word_eval hwf hm hS hf1, ← loc_word_eval hwf hm hS hf2]
        exact hb b hbm hg
      · rw [hs, Option.some.injEq] at hs'
        subst hs'
        obtain ⟨L, Xo, Xl, hlive, hix, -, hb⟩ := hsite.2.2.2.2.2.1.2
        obtain ⟨L', Xl', hlive', hkp⟩ := ret_heap hSF hsite hpost L Xo Xl hlive hix
        refine ⟨L', Xo, Xl', hlive', fun a ha hg => ?_⟩
        obtain ⟨b, -, he, -, -, hnc, hk1, hk2, hbs, e1, e2, hy1, hy2⟩ := hrow a ha
        rw [he] at hg ⊢
        rw [e1, e2, kept_word hSF hsite hpost hk1 hy1, kept_word hSF hsite hpost hk2 hy2]
        exact bufAt_keep hkp hnc (hb b hbs hg)

/-- A cut that is both a jump target and a return site: its rows are cut rows the call site
also states, at kept locations read alike either way. -/
theorem srcBufs_both_row {d : CutData} {s : Site} (hs : d.site = some s) (hpl : d.plain = true)
    {a : Sym × Sym × BufRow} (ha : a ∈ srcBufs d) :
    ∃ b ∈ cutBufs d.pc, a.2.2 = b ∧ b.loc.fine = true ∧ b.len.fine = true ∧ b.v.isCp = false ∧
      siteKeeps s b.loc = true ∧ siteKeeps s b.len = true ∧ b ∈ siteBufs d.pc ∧
      a.1 = b.loc.sym d.shape.S ∧ a.2.1 = b.len.sym d.shape.S ∧
      keptSym b.loc = some (b.loc.sym d.shape.S) ∧ keptSym b.len = some (b.len.sym d.shape.S) := by
  unfold srcBufs srcBufsOf at ha
  rw [hs] at ha
  simp only [hpl, if_true] at ha
  obtain ⟨b, hbm, hba⟩ := List.mem_filterMap.mp ha
  split at hba
  · next h =>
    simp only [Option.some.injEq] at hba
    subst hba
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    exact ⟨b, hbm, rfl, h1, h2, h3, h4, h5, h6, rfl, rfl, h7, h8⟩
  · cases hba

/-- The rows of a cut that is both, from its jump branch's `BufsOk`. -/
theorem srcBufs_both_plain {d : CutData} {s : Site} {σ : Sig} {m : Machine}
    {Xo : List (Word × Nat)} (hs : d.site = some s) (hpl : d.plain = true)
    (hwf : Env.WF (envOf d.shape σ m) d.shape.S) (hm : Match (envOf d.shape σ m) d.shape.S m)
    (hS : BaseRegs d.shape.S) (hb : BufsOk σ m Xo (cutBufs d.pc)) : SrcBufsOk d σ m Xo := by
  intro a ha hg
  obtain ⟨b, hbm, he, hf1, hf2, -, -, -, -, e1, e2, -, -⟩ := srcBufs_both_row hs hpl ha
  rw [he] at hg ⊢
  rw [e1, e2, ← loc_word_eval hwf hm hS hf1, ← loc_word_eval hwf hm hS hf2]
  exact hb b hbm hg

/-- The rows of a cut that is both, from its return branch: the call site's rows over its `Xo`. -/
theorem srcBufs_both_ret {d : CutData} {s : Site} {σ : Sig} {x : Idx} {mc m : Machine}
    (hs : d.site = some s) (hpl : d.plain = true) (hk : s.kind.SiteFine s = true)
    (hsite : SiteA s d.pc σ x mc) (hpost : (calleeOf s.kind).Post σ x mc m)
    {L Xo Xl : List (Word × Nat)} (hlive : Live σ mc L (Xo ++ Xl)) (hix : IdxX s.kind x mc L Xl)
    (hb : BufsOk σ mc Xo (siteBufs d.pc)) :
    (∃ L' Xl', Live σ m L' (Xo ++ Xl')) ∧ SrcBufsOk d σ m Xo := by
  obtain ⟨L', Xl', hlive', hkp⟩ := ret_heap hk hsite hpost L Xo Xl hlive hix
  refine ⟨⟨L', Xl', hlive'⟩, fun a ha hg => ?_⟩
  obtain ⟨b, -, he, -, -, hnc, hk1, hk2, hbs, e1, e2, hy1, hy2⟩ := srcBufs_both_row hs hpl ha
  rw [he] at hg ⊢
  rw [e1, e2, kept_word hk hsite hpost hk1 hy1, kept_word hk hsite hpost hk2 hy2]
  exact bufAt_keep hkp hnc (hb b hbs hg)

/-- A target buffer row a leaf carries: vacuous (`armsOff`), kept (a source row with the same
value, guard and symbolic pointer and length), or a `memcpy` call's pending copy of item `k`
(destination `a0`, length `a2` at the row's locations; `a2` and `a1` item `k`'s length and
payload pointer by the item-value carry rules). -/
def bufOk (src : List (Sym × Sym × BufRow)) (d : CutData) (l : Leaf) (b : BufRow) : Bool :=
  b.loc.fine && b.len.fine &&
  (armsOff d.arms b.arms ||
   (!b.v.isCp && src.any fun a => a.2.2.v == b.v && guardOk d.arms a.2.2.arms b.arms &&
      a.1 == b.loc.sym l.S && a.2.1 == b.len.sym l.S) ||
   match b.v with
   | .cp k => b.loc.sym l.S == l.S.reg 10 && b.len.sym l.S == l.S.reg 12 &&
       fieldOk (srcFields d) d l ⟨.reg 12, b.arms, .len k⟩ &&
       fieldOk (srcFields d) d l ⟨.reg 11, b.arms, .ptr k⟩
   | _ => false)

/-- The carry check of a leaf for the target's buffer rows `bs`. -/
def bufsCarry (d : CutData) (l : Leaf) (bs : List BufRow) : Bool := bs.all (bufOk (srcBufs d) d l)

theorem bufsCarry_sound {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine}
    (C : Ctx d l σ m m') (hpc : d.pc ≠ entry) (hsrc : SrcOk d = true) (hA : (mkCut d).A σ m)
    (hc : ∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true) {Xo : List (Word × Nat)}
    (hsb : SrcBufsOk d σ m Xo) (hk : XoKept Xo m m') {bs : List BufRow}
    (h : bufsCarry d l bs = true) : BufsOk σ m' Xo bs := by
  intro b hb hg
  have h1 := List.all_eq_true.mp h b hb
  simp only [bufOk, Bool.and_eq_true, Bool.or_eq_true] at h1
  obtain ⟨⟨hf1, hf2⟩, (hoff | ⟨hnc, hany⟩) | hcp⟩ := h1
  · exact (armsOff_sound hoff C.F.arms hg).elim
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hany
    obtain ⟨a, ha, ⟨⟨hv, hga⟩, hs1⟩, hs2⟩ := hany
    have := hsb a ha (guard_ok hga C.F.arms hg)
    rw [loc_word_eval C.wf' C.hm' C.hS' hf1, loc_word_eval C.wf' C.hm' C.hS' hf2, ← hs1, ← hs2,
      ← hv]
    exact bufAt_keep hk (srcBufs_noCp ha) this
  · split at hcp
    · next k hk' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcp
      obtain ⟨⟨⟨h10, h12⟩, hl⟩, hp⟩ := hcp
      have hF := fieldsCarry_sound C hpc hsrc hA hc (fs := [⟨.reg 12, b.arms, .len k⟩,
        ⟨.reg 11, b.arms, .ptr k⟩]) (by simp [fieldsCarry, hl, hp])
      rw [hk', loc_word_eval C.wf' C.hm' C.hS' hf1, loc_word_eval C.wf' C.hm' C.hS' hf2, h10, h12]
      refine ⟨C.hm'.regs 10, C.hm'.regs 12, ?_, ?_⟩
      · exact hF _ (List.mem_cons_self ..) hg
      · exact hF _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) hg
    · cases hcp

/-- The source's rows over `Xo`, the blocks of one of its live lists. -/
def SrcHeap (d : CutData) (σ : Sig) (m : Machine) (Xo : List (Word × Nat)) : Prop :=
  (∃ L Xl, Live σ m L (Xo ++ Xl)) ∧ SrcBufsOk d σ m Xo

/-- The target's buffer rows by the carry check, from the source's rows over `Xo`. -/
theorem bufs_of_src {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine}
    (C : Ctx d l σ m m') (hpc : d.pc ≠ entry) (hsrc : SrcOk d = true) (hA : (mkCut d).A σ m)
    (hc : ∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true) {Xo : List (Word × Nat)}
    (hs : SrcHeap d σ m Xo) {bs : List BufRow} (h : bufsCarry d l bs = true) :
    BufsOk σ m' Xo bs := by
  obtain ⟨⟨L, Xl, hlive⟩, hsb⟩ := hs
  have hk := (live_leaf C.F.common C.wf C.hS C.hS' C.hm' C.so hlive).2
  exact bufsCarry_sound C hpc hsrc hA hc hsb (fun b hb => hk b (List.mem_append_left _ hb)) h

/-- The source's rows at the end of a leaf (`Ctx`). -/
theorem src_heap {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (hpc : d.pc ≠ entry) (hsrc : SrcOk d = true) (hA : (mkCut d).A σ m) :
    ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ SrcHeap d σ m Xo := by
  obtain ⟨L, Xo, Xl, hlive, hsb⟩ := srcHeap_of hpc hsrc hA C.wf C.hm C.hS
  exact ⟨L, Xo, Xl, hlive, ⟨L, Xl, hlive⟩, hsb⟩

/-- At the end of a leaf calling the callee of the return site `s`, given the leaf's live list `L`
with DTF's blocks `Xo ++ Xl`: an index, the callee's precondition and `IdxX` for a live list
(the leaf's, or after an `alloc` the one with the new block for its `memcpy`). -/
theorem call_idx {d : CutData} {l : Leaf} {s : Site} {σ : Sig} {m m' : Machine}
    (C : Ctx d l σ m m') (hpc : d.pc ≠ entry) (hsrc : SrcOk d = true) (hA : (mkCut d).A σ m)
    (hc : ∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true)
    (hcm : Common σ m') (hshp : ShapeOk σ s.shape m') (harm : ArmOk σ s.arms)
    (hrst : RestOk σ m' s.rest) (hchk : ChecksOk σ (chkCount s.rest))
    (hSF : s.kind.SiteFine s = true) (hargs : argsOk d l s = true) (hraM : RetAligned m')
    {L Xo Xl : List (Word × Nat)} (hlive : Live σ m' L (Xo ++ Xl)) (hsh : SrcHeap d σ m Xo) :
    ∃ x L' Xo' Xl', Live σ m' L' (Xo' ++ Xl') ∧ SrcHeap d σ m Xo' ∧ s.kind.Pre σ x m' ∧
      IdxX s.kind x m' L' Xl' := by
  have hpre := hcm.2.1
  unfold argsOk at hargs
  split at hargs
  · next hkind =>
    split at hargs
    case h_2 => cases hargs
    next ko k' hf2 =>
    simp only [decide_eq_true_eq] at hargs
    obtain ⟨-, hko, ⟨r1, hm1, hl1, hn1, hk1⟩, ⟨r2, hm2, hl2, hn2, hk2⟩⟩ := f2Site_spec hf2
    have hSF' := hSF
    rw [hkind] at hSF'
    simp only [Kind.SiteFine, hko, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSF'
    obtain ⟨h2, hko'⟩ := hSF'
    have hsp : m'.reg 2 = σ.fr + w 0 := hshp.1 _ (lookup_mem (regFr_spec h2)) _ rfl
    have hout : m'.reg 10 = σ.fr + w ko := hshp.1 _ (lookup_mem (regFr_spec hko)) _ rfl
    obtain ⟨c1, hs1, hw1⟩ := hrst r1 hm1
    obtain ⟨c2, hs2, hw2⟩ := hrst r2 hm2
    rw [hk1] at hs1
    rw [hk2, hs1] at hs2
    simp only [Option.some.injEq] at hs2
    subst hs2
    rw [hl1, hn1] at hw1
    rw [hl2, hn2] at hw2
    simp only [Loc.word, if_true, Bool.false_eq_true, if_false] at hw1 hw2
    have hcl : c1 ≤ σ.len := by
      have := skip_le hs1; rw [payload_len hpre] at this; exact this
    refine ⟨([], [], ⟨[], []⟩), L, Xo, Xl, hlive, hsh, ?_⟩
    rw [hkind]
    exact ⟨f2_pre_dtf hcm hsp hout hko' hargs hw1 hw2 hcl hraM, trivial⟩
  · next hkind =>
    have hSF' := hSF
    rw [hkind] at hSF'
    simp only [Kind.SiteFine, beq_iff_eq] at hSF'
    have hsp : m'.reg 2 = σ.fr + w 0 := hshp.1 _ (lookup_mem (regFr_spec hSF')) _ rfl
    simp only [allocArgs, Bool.and_eq_true] at hargs
    obtain ⟨h12, h11⟩ := hargs
    have e12 : m'.reg 12 = (l.S.reg 12).eval (envOf d.shape σ m) := (C.hm'.regs 12).symm
    have e11 : m'.reg 11 = (l.S.reg 11).eval (envOf d.shape σ m) := (C.hm'.regs 11).symm
    have hsize : 0 < (m'.reg 11).toNat ∧ (m'.reg 11).toNat < 2 ^ 63 := by
      rw [e11]
      split at h11
      · next n hn =>
        simp only [decide_eq_true_eq] at h11
        rw [hn]; simpa [Sym.eval] using h11
      · next x _ =>
        split at h11
        case h_2 => cases h11
        next ko k hadv =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h11
        obtain ⟨⟨hx, hne⟩, hfit⟩ := h11
        obtain ⟨hadv', herrc⟩ := advUse_spec hadv
        have herr := hc _ herrc
        simp only [SBool.eval, Sym.eval_lit, beq_iff_eq] at herr
        have hq0 := hc _ hne
        simp only [SBool.eval, Sym.eval_lit, bne_iff_ne, ne_eq, hx] at hq0
        obtain ⟨c', -, hcl⟩ := out_ptr hpc hsrc hadv' hA herr hq0 (.inr hfit)
        have := len_lt hpre
        rw [hx]
        refine ⟨?_, by omega⟩
        rcases Nat.eq_zero_or_pos ((Sym.init 0 (ko + 8) 8).eval (envOf d.shape σ m)).toNat with
          h0 | h0
        · exact absurd (BitVec.eq_of_toNat_eq (by simp [h0])) hq0
        · exact h0
    have halign : (m'.reg 12).toNat ≤ 4 := by
      rw [e12]
      split at h12
      · next v hv => simp only [decide_eq_true_eq] at h12; rw [hv]; simpa [Sym.eval] using h12
      · cases h12
    refine ⟨(L, [], ⟨[], []⟩), L, Xo, Xl, hlive, hsh, ?_⟩
    rw [hkind]
    refine ⟨⟨hlive.1, hsize.1, hsize.2, halign, stack16 hcm hsp, hraM, fun a ha hP => ?_⟩, rfl⟩
    rw [hsp] at ha
    have e2 := below_fr_toNat hpre
    have hsp' := pre_sp hpre
    have hfr := fr_toNat hpre
    unfold frameBytes stackBytes TX.stackBytes Layout.ramLo at *
    exact (stack_R hpre (by rw [e2]; unfold stackBytes TX.stackBytes; omega) (by rw [e2]; omega)
      ha).2 (priv_sub hpre hlive hP)
  · next hkind =>
    have hscr : Present m' TX.scratch 8 := hcm.2.2.2.2.2.2.1
    refine ⟨([], [], ⟨[], []⟩), ?_⟩
    rw [hkind]
    have e10 : m'.reg 10 = (l.S.reg 10).eval (envOf d.shape σ m) := (C.hm'.regs 10).symm
    have e11 : m'.reg 11 = (l.S.reg 11).eval (envOf d.shape σ m) := (C.hm'.regs 11).symm
    have e12 : m'.reg 12 = (l.S.reg 12).eval (envOf d.shape σ m) := (C.hm'.regs 12).symm
    simp only [memcpyArgs, Bool.or_eq_true, beq_iff_eq] at hargs
    rcases hargs with h0 | hargs
    · have h0' := hc _ (List.contains_iff_mem.mp h0)
      simp only [SBool.eval, Sym.eval_lit, beq_iff_eq] at h0'
      have hz : (m'.reg 12).toNat = 0 := by rw [e12, h0']; rfl
      exact ⟨L, Xo, Xl, hlive, hsh, memcpy_pre_gen hraM hscr fun h => absurd hz (by omega), .inl hz⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.contains_iff_mem] at hargs
    obtain ⟨⟨⟨⟨hpl, hsk⟩, h10⟩, hne⟩, hk⟩ := hargs
    split at hsk
    case h_2 => cases hsk
    next s0 hs0 =>
    simp only [beq_iff_eq] at hsk
    have F := facts_of_A hpc hsrc hA
    have hA' := hA
    simp only [mkCut, if_neg hpc, ACut, hs0, hpl, Bool.false_eq_true, false_and, false_or,
      Option.some.injEq, exists_eq_left'] at hA'
    obtain ⟨mc, x, hsite, hpost⟩ := hA'
    have hSF0 : s0.kind.SiteFine s0 = true := by
      simp only [SrcOk, hs0, RetCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1
    obtain ⟨hret, -, hkeep⟩ := ret_common hSF0 hsite hpost
    have hkeep' : ∀ o, o + 8 ≤ frameBytes → m.load (σ.fr + w o) 8 = mc.load (σ.fr + w o) 8 :=
      fun o ho => hkeep o ho (by rw [hsk]; rfl)
    have hapre := hsite.2.2.2.2.2.1.1
    rw [hsk] at hapre
    obtain ⟨L0, Xo0, Xl0, hlive0, hix0, -, hb0⟩ := hsite.2.2.2.2.2.1.2
    obtain ⟨-, Xo1, -, -, hsb1, hXo1⟩ :=
      srcBufs_ret hs0 (by simpa using hpl) hSF0 hsite hpost hlive0 hix0 hb0
    obtain rfl : Xo0 = Xo1 := (hXo1 (.inl (by rw [hsk]; decide))).symm
    rw [hsk] at hix0
    have hL0 : x.1 = L0 := hix0
    have hpost' : allocPost σ.A x.1 mc m := by have := hpost.1; rw [hsk] at this; exact this
    have hfld := hsite.2.2.2.2.2.2.1
    split at hk
    case h_2 => cases hk
    next k hak =>
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨⟨hfit, r, hr, hrk⟩, g, hg, ⟨hga, hgv⟩, hgs⟩, g', hg', ⟨hga', hgv'⟩, hgs'⟩ := hk
    -- item `k` decodes and fits
    obtain ⟨c', hs', -⟩ := F.rest r hr
    rw [hrk] at hs'
    obtain ⟨c, l0, h, p, hs, hd⟩ := skip_succ_inv hs'
    have hf := fit_of_arms hpre F.arms hfit hs
    obtain ⟨-, hhp, hhp64⟩ := TX.fits_bounds hf hd
    have hlen := payload_len hpre
    have hcl := skip_le hs
    simp only [List.length_drop] at hhp
    have hlt := len_lt hpre
    -- the values the call site kept
    have hv11 := hfld _ (allocItem_spec hak) (.inl rfl) c hs l0 h p hd
    have hv12 := hfld g hg (.inl (List.isEmpty_iff.mp hga))
    have hv11' := hfld g' hg' (.inl (List.isEmpty_iff.mp hga'))
    rw [hgv] at hv12
    rw [hgv'] at hv11'
    have ha2 : m'.reg 12 = w p := by
      rw [e12, kept_sym (sh := d.shape) F.common.avail hret (fun o _ ho => hkeep' o ho) hgs]
      exact hv12 c hs l0 h p hd
    have ha1 : m'.reg 11 =
        if (σ.payload.drop c).head? = some 128 then 1 else σ.inp + w (c + h) := by
      rw [e11, kept_ptr (sh := d.shape) hret (fun o _ ho => hkeep' o ho) hgs']
      exact hv11' c hs l0 h p hd
    have hsz : (mc.reg 11).toNat = p := by
      have : mc.reg 11 = w p := hv11
      rw [this]; simp only [w, BitVec.toNat_ofNat]; omega
    have hp12 : (m'.reg 12).toNat = p := by rw [ha2]; simp only [w, BitVec.toNat_ofNat]; omega
    -- the new block
    have ha0 : m'.reg 10 = m.reg 10 := by
      rw [e10, h10]; simp [Sym.eval, envOf]
    have hb0 := hc _ hne
    simp only [SBool.eval, Sym.eval_lit, bne_iff_ne, ne_eq] at hb0
    have hb0' : m.reg 10 ≠ 0 := by
      intro h0; apply hb0; simp [Sym.eval, envOf, h0]
    obtain ⟨-, -, hnew⟩ := hpost'
    rw [hL0] at hnew
    rcases hnew with ⟨h0, -⟩ | ⟨-, hheap, hram, hpres, hin, -⟩
    · exact absurd h0 hb0'
    rw [hsz] at hheap hram hpres hin
    have hliveM : Live σ m (L0 ++ [(m.reg 10, p)]) (Xo0 ++ (Xl0 ++ [(m.reg 10, p)])) :=
      live_assoc (live_ext hpre hlive0 (fun b hb => by
        simp only [List.mem_singleton] at hb; subst hb; exact ⟨by have := hapre.2.1; omega, hram⟩)
        (List.Perm.refl _) hheap)
    have hpM : Preserved m m' := F1.preserved_of_leaf C.wf C.hm'
      (Nat.le_of_eq (congrArg List.length ((show d.shape.S.regions = baseRegions from C.hS).trans
        (show l.S.regions = baseRegions from C.hS').symm))) C.so
    have hliveM' : Live σ m' (L0 ++ [(m.reg 10, p)]) (Xo0 ++ (Xl0 ++ [(m.reg 10, p)])) :=
      live_keep hliveM C.so hpM fun a hw hP =>
        owned_not_priv hpre (inWritable_owned hpre C.hS hw).1 (priv_sub hpre hliveM hP)
    refine ⟨_, _, _, hliveM', ⟨⟨_, _, hliveM⟩, hsb1⟩, memcpy_pre_gen hraM hscr fun hpos => ?_, .inr ⟨(m.reg 10, p),
      List.mem_append_right _ (List.mem_singleton_self _), fun j hj => ?_⟩⟩
    · rw [hp12] at hpos ⊢
      obtain ⟨hh9, h128⟩ := decode_hdr hd
      have hnot : (σ.payload.drop c).head? ≠ some 128 := fun h' => by
        have := h128 h'; omega
      rw [if_neg hnot] at ha1
      have hia : (Layout.inputLo ≤ σ.inp.toNat ∧ σ.inp.toNat + σ.len ≤ Layout.inputHi) ∨
          (Layout.ramLo ≤ σ.inp.toNat ∧ σ.inp.toNat + σ.len ≤ Layout.ramHi) :=
        hpre.2.2.2.2.2.2.2.2.2.2.1
      have hio : (m'.reg 11).toNat = σ.inp.toNat + (c + h) := by
        rw [ha1]; exact toNat_add_ofNat (by unfold Layout.inputHi Layout.ramHi at hia; omega)
      refine ⟨?_, fun j hj => ?_, ?_, ?_⟩
      · rw [hio]
        simp only [Machine.readable, Machine.inRange, Layout.rodataLo, Layout.rodataHi,
          Layout.inputLo, Layout.inputHi, Layout.ramLo, Layout.ramHi, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq]
        unfold Layout.inputLo Layout.inputHi Layout.ramLo Layout.ramHi at hia
        omega
      · have := input_present hcm.avail (j := c + h + j) (by omega)
        rwa [ha1, show σ.inp + w (c + h) + BitVec.ofNat 64 j = σ.inp + BitVec.ofNat 64 (c + h + j) by
          simp only [w]; rw [F1.add_add_ofNat]]
      · rw [ha0]; exact hram
      · rw [ha0]; exact Present.of_preserved hpres hpM
    · rw [hp12] at hj
      rw [ha0]
      unfold RamRange at hram
      simp only [InRange]
      rw [toNat_add_ofNat (by unfold Layout.ramHi at hram; omega)]
      omega
  · next hkind =>
    simp only [txArgs] at hargs
    split at hargs
    case h_2 => cases hargs
    next ko ro hts =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.all_eq_true, List.contains_iff_mem] at hargs
    obtain ⟨⟨⟨⟨hko8, hro8, hkr⟩, h11⟩, hne⟩, hall⟩ := hargs
    obtain ⟨-, h10, h12⟩ := txSite_spec hts
    have hSF' := hSF
    rw [hkind] at hSF'
    simp only [Kind.SiteFine, h10, h12, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSF'
    obtain ⟨h2, hko, hro⟩ := hSF'
    have hsp : m'.reg 2 = σ.fr + w 0 := hshp.1 _ (lookup_mem (regFr_spec h2)) _ rfl
    have hres : m'.reg 10 = σ.fr + w ko := hshp.1 _ (lookup_mem (regFr_spec h10)) _ rfl
    have hrs : m'.reg 12 = σ.fr + w ro := hshp.1 _ (lookup_mem (regFr_spec h12)) _ rfl
    have hao : m'.reg 11 = σ.ao + w 0 := hshp.1 _ (lookup_mem h11) _ rfl
    have ht : σ.t ∈ s.arms := harm.resolve_left hne
    obtain ⟨⟨⟨h1, -, hk⟩, hp0⟩, hp8⟩ := hall σ.t ht
    obtain ⟨c, hs0, hw0⟩ := hrst _ hp0
    obtain ⟨c', hs8, hw8⟩ := hrst _ hp8
    rw [hs0, Option.some.injEq] at hs8
    subst hs8
    simp only [Loc.word, Bool.false_eq_true, if_false, if_true] at hw0 hw8
    have hcl : c ≤ σ.len := by have := skip_le hs0; rwa [payload_len hpre] at this
    have hdom := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 _ (al_input hpre h1 (hchk.mono hk) hs0)
    refine ⟨(L, [], ⟨σ.payload.drop c, L⟩), L, Xo, Xl, hlive, hsh, ?_⟩
    rw [hkind]
    exact ⟨tx_pre_dtf hcm hsp hres hao hrs hko hro hko8 hro8 hkr hw0 hw8 hcl hdom hraM hlive, rfl,
      rfl⟩
  · cases hargs

/-- After TX the `rest` length it moved is at most the one it was handed (it consumes at most
its input). -/
theorem tx_ret_len {s : Site} {σ : Sig} {x : Idx} {r ro : Nat} {mc m : Machine}
    (hkind : s.kind = .tx) (h12 : regFr s 12 = some ro) (hsite : SiteA s r σ x mc)
    (hpost : (calleeOf s.kind).Post σ x mc m) :
    (TX.wordAt m (σ.fr + w (ro + 8))).toNat ≤ (TX.wordAt mc (σ.fr + w (ro + 8))).toNat := by
  have hrst : mc.reg 12 = σ.fr + w ro := hsite.2.2.1.1 _ (lookup_mem (regFr_spec h12)) _ rfl
  have hr8 : mc.reg 12 + 8 = σ.fr + w (ro + 8) := by
    rw [hrst, show (8 : Word) = BitVec.ofNat 64 8 from rfl]; simp only [w]; rw [F1.add_add_ofNat]
  have hidx := hsite.2.2.2.2.2.1
  rw [hkind] at hidx
  obtain ⟨hpre, -⟩ := hidx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hil, -⟩ := hpre
  obtain ⟨hq, -⟩ := hpost
  replace hq : TX.Post σ.A x.2.2 mc m := by rw [hkind] at hq; exact hq
  obtain ⟨-, -, -, cls, consumed, hallow, -, hl8, -⟩ := hq
  have hle := allowed_le hallow
  rw [hr8] at hil hl8
  rw [hil] at hle
  rw [show TX.wordAt m (σ.fr + w (ro + 8)) =
      TX.wordAt mc (σ.fr + w (ro + 8)) - BitVec.ofNat 64 consumed by simp [TX.wordAt, hl8]]
  generalize TX.wordAt mc (σ.fr + w (ro + 8)) = a at hle ⊢
  have := a.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A TX return site's `rest` length is the slot TX moves, and the call site's is that slot. -/
def txLen (s : Site) (d' : CutData) : Bool :=
  match txSite s with
  | some (_, ro) => (d'.rest.find? (·.len)).all (·.loc == .slot (ro + 8)) &&
      (s.rest.find? (·.len)).any (·.loc == .slot (ro + 8))
  | none => false

/-- The return site's `rest` length after the call is at most the source's: kept by the call
(`restRet`) and at most the source's at the call, or TX's moved slot (`txLen`) and the call
site's at most the source's. -/
def retLen (d : CutData) (l : Leaf) (s : Site) (d' : CutData) : Bool :=
  (lenFrom d.shape.S l.S (advUse d l) d.rest (srcRest d l) d'.rest && restRet d' s) ||
  (txLen s d' && lenFrom d.shape.S l.S (advUse d l) d.rest (srcRest d l) s.rest)

theorem ret_len {d d' : CutData} {l : Leaf} {s : Site} {σ : Sig} {x : Idx}
    {m m' m'' : Machine} (C : Ctx d l σ m m') (hSF : s.kind.SiteFine s = true)
    (hsite : SiteA s d'.pc σ x m') (hpost : (calleeOf s.kind).Post σ x m' m'')
    (h : retLen d l s d' = true) : restLen d' σ m'' ≤ restLen d σ m := by
  unfold retLen at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨hlen, hrr⟩ | ⟨htl, hlen⟩
  · have hl2 : restLen d' σ m' ≤ restLen d σ m := lenFrom_sound C hlen
    have hkeep : restLen d' σ m'' = restLen d' σ m' := by
      unfold restLen
      split
      · next r0 h0 => rw [ret_loc_keep hSF hsite hpost hrr (List.mem_of_find?_eq_some h0)]
      · rfl
    omega
  · have hl2 := lenFrom_sound C hlen
    unfold txLen at htl
    split at htl
    case h_2 => cases htl
    next ko ro hts =>
    obtain ⟨hkind, -, h12⟩ := txSite_spec hts
    have hle := tx_ret_len hkind h12 hsite hpost
    simp only [Bool.and_eq_true] at htl
    obtain ⟨hd', hs'⟩ := htl
    cases h2 : s.rest.find? (·.len) with
    | none => simp [h2] at hs'
    | some r0 =>
      simp only [h2, Option.any_some, beq_iff_eq] at hs'
      simp only [h2, hs', Loc.word] at hl2
      have : restLen d' σ m'' ≤ (TX.wordAt m'' (σ.fr + w (ro + 8))).toNat := by
        unfold restLen
        cases h1 : d'.rest.find? (·.len) with
        | none => exact Nat.zero_le _
        | some r' =>
          simp only [h1, Option.all_some, beq_iff_eq] at hd'
          simp only [hd', Loc.word, Nat.le_refl]
      omega

/-- A success-write cut (`Extra`: every item checked). -/
def succPc (pc : Nat) : Bool := pc == 0x80002db8 || pc == 0x80002dbc || pc == 0x80002dc4

/-- A leaf into a success-write cut: from another one (reached by jumps), or from a one-arm source
whose leaf checks the arm's last item (`chkStep` up to `fieldCount t`). -/
def succOk (d : CutData) (l : Leaf) (pc' : Nat) : Bool :=
  succPc pc' && ((succPc d.pc && d.site.isNone) ||
    match d.arms with
    | [t] => chkStep d l (fieldCount t)
    | _ => false)

theorem extra_succ {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (hpc : d.pc ≠ entry)
    (hsrc : SrcOk d = true) (hA : (mkCut d).A σ m)
    (hc : ∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true) (F : Facts d σ m) {pc' : Nat}
    (h : succOk d l pc' = true) (Xl : List (Word × Nat)) : Extra pc' σ m' Xl := by
  have hsx : ∀ pc, succPc pc = true → ∀ m Xl, Extra pc σ m Xl = ChecksOk σ (fieldCount σ.t) := by
    intro pc hp m Xl
    simp only [succPc, Bool.or_eq_true, beq_iff_eq] at hp
    unfold Extra
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos (by omega)]
  simp only [succOk, Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨hp', h⟩ := h
  rw [hsx _ hp']
  rcases h with ⟨hp, hs⟩ | h
  · have hA' := hA
    simp only [mkCut, if_neg hpc, ACut, hs, reduceCtorEq, false_and, exists_false,
      or_false] at hA'
    obtain ⟨L0, Xo0, Xl0, -, hx, -⟩ := hA'.2.2.2.2.2.2.1
    rwa [hsx _ hp] at hx
  · split at h
    case h_2 => cases h
    next t ht =>
    have hst : σ.t = t := by
      rcases F.arms with h0 | h0
      · rw [ht] at h0; cases h0
      · rw [ht] at h0; simpa using h0
    rw [hst]
    exact chkStep_sound hpc hsrc hA hc F h

/-- The checks of `leaf_gen`: a leaf whose only obligations are the reads at a byte-loop
cursor, writing only frame words below the save area, ending at a plain cut or calling
`decodeItem` with a return site, whose target facts hold (`shapeHolds`, `armsKeep`, `restFrom`
— kept or advanced by one item —, the cursor and the budget, `tgtOk`, the item values,
`fieldsCarry`). -/
def GenCheck (d : CutData) (l : Leaf) : Bool :=
  let adv := advUse d l
  let steps := l.S.steps - d.shape.S.steps
  d.shape.extra.isEmpty && l.S.regions == baseRegions &&
    l.obligs.all (fun o => curObl d o || outObl d l o) &&
    writesLow l.S &&
  match l.exit with
  | .at pc' =>
    match targetOf pc' with
    | some d' => d'.pc != entry && d'.plain &&
        (noExtra d'.pc || errDone d'.pc l || succOk d l d'.pc) &&
        d'.shape.extra.isEmpty &&
        d'.shape.Fine && shapeHolds l.S d'.shape && armsKeep d.arms d'.arms &&
        restFrom d.shape.S l.S adv (srcRest d l) d'.rest &&
        lenFrom d.shape.S l.S adv d.rest (srcRest d l) d'.rest &&
        tgtOk d l d'.pc && chkStep d l (chkCount d'.rest) &&
        fieldsCarry (srcFields d) d l (cutFields d'.pc) && bufsCarry d l (cutBufs d'.pc)
    | none => false
  | .call t r =>
    match targetOf r with
    | some d' =>
      match d'.site with
      | some s => t == s.kind.entry && d'.pc != entry && SrcOk d' && argsOk d l s && noSiteX r &&
          s.shape.Fine && shapeHolds l.S s.shape && armsKeep d.arms s.arms &&
          restFrom d.shape.S l.S adv (srcRest d l) s.rest &&
          retLen d l s d' &&
          l.S.reg 1 == .lit r && decide ((w r &&& ~~~(1 : Word)).toNat = r) &&
          decide (r % 4 = 0) && budgetCall d.pc d'.pc s.kind.bound steps &&
          fieldsCarry (srcFields d) d l (siteFields r) && chkStep d l (chkCount s.rest) &&
          bufsCarry d l (siteBufs r)
      | none => false
    | none => false
  | _ => false

theorem targetOf_spec {pc : Nat} {d' : CutData} (h : targetOf pc = some d') :
    d' ∈ table ∧ d'.pc = pc := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

theorem leaf_gen (d : CutData) (l : Leaf) (hpc : d.pc ≠ entry) (hcut : CutOK vcPlan (mkCut d))
    (hsrc : SrcOk d = true) (hck : GenCheck d l = true) : LeafGoal vcPlan (mkCut d) l := by
  intro σ m hA hc
  have F := facts_of_A hpc hsrc hA
  obtain ⟨hwf, hm, -, -⟩ := hcut σ m hA
  simp only [mkCut] at hwf hm hc
  unfold GenCheck at hck
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hck
  obtain ⟨⟨⟨⟨hx, hreg⟩, hob⟩, hlow⟩, hex⟩ := hck
  have hS : BaseRegs d.shape.S := baseRegs_shape hx
  have hS' : BaseRegs l.S := hreg
  have hwf' : Env.WF (envOf d.shape σ m) l.S :=
    wf_of_regions hwf ((show l.S.regions = baseRegions from hS').trans hS.symm)
  have hadv : ∀ ko k, advUse d l = some (ko, k) →
      AdvOk d σ m ko k ∧ (Sym.init 0 (ko + 32) 2).eval (envOf d.shape σ m) = 0 := by
    intro ko k h
    unfold advUse at h
    split at h
    · next ko0 k0 h0 =>
      split at h
      · next hcond =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨adv_of_A hpc hsrc h0 hA, ?_⟩
        have := hc _ (List.contains_iff_mem.mp hcond)
        simpa [SBool.eval, Sym.eval_lit] using this
      · cases h
    · cases h
  have hob' : ∀ o ∈ l.obligs, o.holds (envOf d.shape σ m) := fun o ho => by
    have h := List.all_eq_true.mp hob o ho
    simp only [Bool.or_eq_true] at h
    exact h.elim (curObl_holds hpc hA hm) (outObl_holds hpc hsrc hA hwf hm hS hc)
  have hsteps0 : d.shape.S.steps = 0 := by simp [Shape.S, entryState]
  have hrest0 : RestOk σ m (srcRest d l) := fun r hr =>
    (List.mem_append.mp hr).elim (F.rest r) (tx_rest hpc hA hc r)
  cases hexit : l.exit with
  | «at» pc' =>
    rw [hexit] at hex
    simp only at hex
    split at hex
    case h_2 => cases hex
    rename_i d' ht
    obtain ⟨hd', hpc'⟩ := targetOf_spec ht
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hex
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne, hpl⟩, hnx⟩, hx'⟩, hfine'⟩, hsh⟩, harms⟩, hrest⟩, hlen⟩, hbud⟩,
      hchk⟩, hfc⟩, hbc⟩ := hex
    refine ⟨hob', tgt_steps hpc hA hm hbud, fun m' hm' hexok hso => ?_⟩
    simp only [mkCut] at hm' hso
    simp only [ExitOk] at hexok
    have C : Ctx d l σ m m' := ⟨F, hwf, hm, hS, hwf', hm', hS', hso, hlow, hadv, hrest0⟩
    obtain ⟨hcm, hshp, harm, hrst⟩ := target_facts C hfine' hsh harms hrest
    obtain ⟨L, Xo, Xl, hliveS, hsrcH⟩ := src_heap C hpc hsrc hA
    have hlive' := (live_leaf C.F.common C.wf C.hS C.hS' C.hm' C.so hliveS).1
    have hlen' := lenFrom_sound C hlen
    obtain ⟨hcur', hbud'⟩ := tgt_ok C hpc hsrc hA hc
      (show restLen d' σ m' ≤ restLen d σ m from hlen') hbud
    refine ExitGoal.at_cut rfl ⟨mkCut d', List.mem_map_of_mem hd', hexok.trans hpc'.symm, ?_, ?_⟩
    · simp only [mkCut, if_neg hne, ACut]
      refine .inl ⟨hpl, hexok.trans hpc'.symm, hcm, hshp, harm, hrst,
        ⟨L, Xo, Xl, hlive', ?_, bufs_of_src C hpc hsrc hA hc hsrcH hbc⟩, hcur',
        chkStep_sound hpc hsrc hA hc F hchk, fieldsCarry_sound C hpc hsrc hA hc hfc⟩
      simp only [Bool.or_eq_true] at hnx
      rcases hnx with (hnx | hnx) | hnx
      · exact extra_of_no hnx σ m' Xl
      · exact extra_err C hnx Xl
      · exact extra_succ hpc hsrc hA hc F hnx Xl
    · show budgetOf d' σ m' ≤ budgetOf d σ m - (l.S.steps - d.shape.S.steps)
      omega
  | call t r =>
    rw [hexit] at hex
    simp only at hex
    split at hex
    case h_2 => cases hex
    rename_i d' ht
    obtain ⟨hd', hpc'⟩ := targetOf_spec ht
    split at hex
    case h_2 => cases hex
    rename_i s hs
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hex
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht', hne⟩, hsrc'⟩, hargs⟩, hnsx⟩, hfine'⟩, hsh⟩, harms⟩, hrest⟩, hlr⟩,
      hra1⟩, hra⟩, hr4⟩, hbud⟩, hfld⟩, hchk⟩, hbc⟩ := hex
    simp only [budgetCall] at hbud
    split at hbud
    case h_2 => cases hbud
    rename_i hinner
    simp only [decide_eq_true_eq] at hbud
    refine ⟨hob', ?_, fun m' hm' hexok hso => ?_⟩
    · show l.S.steps - d.shape.S.steps ≤ budgetOf d σ m
      unfold budgetOf; omega
    simp only [mkCut] at hm' hso
    simp only [ExitOk] at hexok
    have C : Ctx d l σ m m' := ⟨F, hwf, hm, hS, hwf', hm', hS', hso, hlow, hadv, hrest0⟩
    obtain ⟨hcm, hshp, harm, hrst⟩ := target_facts C hfine' hsh harms hrest
    obtain ⟨L, Xo, Xl, hliveS, hsrcH⟩ := src_heap C hpc hsrc hA
    have hlive' := (live_leaf C.F.common C.wf C.hS C.hS' C.hm' C.so hliveS).1
    -- the call site's facts
    have hSF : s.kind.SiteFine s = true := by
      simp only [SrcOk, hs, RetCheck, Bool.and_eq_true] at hsrc'; exact hsrc'.1.1.1
    have hr1 : m'.reg 1 = w r := by
      rw [← C.hm'.regs 1]; show (l.S.reg 1).eval _ = _; rw [hra1]; rfl
    have hraM : RetAligned m' := by unfold RetAligned; rw [hr1, hra]; exact hr4
    have hchk' := chkStep_sound hpc hsrc hA hc F hchk
    obtain ⟨x0, L', Xo', Xl', hl', hsrcH', hpre0, hix0⟩ :=
      call_idx C hpc hsrc hA hc hcm hshp harm hrst hchk' hSF hargs hraM hlive' hsrcH
    have hidx : IdxOk s.kind d'.pc σ x0 m' :=
      ⟨hpre0, L', Xo', Xl', hl', hix0, by rw [hpc']; exact siteX_of_no hnsx σ m' Xl',
        by rw [hpc']; exact bufs_of_src C hpc hsrc hA hc hsrcH' hbc⟩
    have hsite : SiteA s d'.pc σ x0 m' := ⟨by rw [hpc']; exact hr1, hcm, hshp, harm, hrst, hidx,
      by rw [hpc']; exact fieldsCarry_sound C hpc hsrc hA hc hfld, hchk'⟩
    refine ⟨calleeOf s.kind, x0, ?_, ?_, hidx.1, fun m'' hpost => ?_⟩
    · show calleeAt r = _
      unfold calleeAt
      rw [show table.find? (·.pc = r) = targetOf r from rfl, ht]
      simp [hs]
    · rw [hexok, ht']; rfl
    have hpc'' : m''.pc.toNat = r := by rw [(ret_common hSF hsite hpost).1.1, hr1, hra]
    refine ⟨mkCut d', List.mem_map_of_mem hd', hpc', hpc'', ?_, ?_⟩
    · simp only [mkCut, if_neg hne, ACut]
      exact .inr ⟨s, hs, m', x0, hsite, hpost⟩
    · show s.kind.bound + budgetOf d' σ m'' ≤ budgetOf d σ m - (l.S.steps - d.shape.S.steps)
      have hl2 : restLen d' σ m'' ≤ restLen d σ m := ret_len C hSF hsite hpost hlr
      unfold budgetOf
      rw [hinner]
      simp only [innerOf]
      omega
  | _ => simp [hexit] at hex

end ZesuExec.Fn.DTF
