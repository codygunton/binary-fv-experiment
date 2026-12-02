import ZesuExec.Logic

/-!
# Images and sub-images (programme plan S38.4 step 2)

`Image.Sub a b`: every transition of the machine over `a` is one over `b`, and every read-only
byte of `a` is one of `b`. It carries `RunsIn`, `Reaches` and `Spec` from `a` to `b`
(`RunsIn.of_sub`, `Reaches.of_sub`, `Spec.of_sub`) and `RodataLoaded` from `b` back to `a`
(`RodataLoaded.of_sub`). Runs: `Sym.go_sound` and `Sym.goW_sound` evaluate the symbolic run over
one image and conclude `RunsIn` over any image that contains it (`Sym.run_sound_of_sub`,
`Sym.runWith_sound_of_sub`); `Vc.vc_sound_of` and `Vc.vc_soundW_of` carry that to plans. A
proof over a function's own image `F.image` (its code and the read-only data it reads,
`Fn/<F>/Image.lean`) holds over any image that contains it.

`Image.Sub.of_segs` proves `Image.Sub a b` from `Image.SegsIn a b`: every code segment of `a`
(at a 4-aligned base) and every read-only segment of `a` occurs in `b`, at an index before which
no segment of `b` overlaps it (`b` looks up the first segment that holds an address, so a
segment is used only where no earlier one is). `Image.segsCheck` decides it for given indices;
the generated `Image.Sub` facts (`Image/All.lean`) are `segsCheck … = true` by kernel `decide`.
-/

namespace ZesuExec

/-! ## Sub-images -/

/-- `b` extends `a`: each machine transition over `a` is one over `b`; each read-only byte of
`a` is one of `b`. -/
structure Image.Sub (a b : Image) : Prop where
  next : ∀ m r, next a m = some r → next b m = some r
  rodata : ∀ x v, a.rodataByte? x = some v → b.rodataByte? x = some v

theorem Image.Sub.refl (a : Image) : a.Sub a := ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem Image.Sub.trans {a b c : Image} (h₁ : a.Sub b) (h₂ : b.Sub c) : a.Sub c :=
  ⟨fun m r h => h₂.next m r (h₁.next m r h), fun x v h => h₂.rodata x v (h₁.rodata x v h)⟩

theorem RunsIn.of_sub {a b : Image} (h : a.Sub b) {k : Nat} {m m' : Machine}
    (hr : RunsIn a k m m') : RunsIn b k m m' := by
  induction hr with
  | refl => exact .refl
  | step hn _ ih => exact .step (h.next _ _ hn) ih

theorem Reaches.of_sub {a b : Image} (h : a.Sub b) {bound : Nat} {Q : Machine → Prop}
    {m : Machine} (hr : Reaches a bound Q m) : Reaches b bound Q m := by
  obtain ⟨k, m', hk, hr, hQ⟩ := hr
  exact ⟨k, m', hk, hr.of_sub h, hQ⟩

/-- `Spec` from `a` to `b`, the precondition at `b` giving the one at `a` (for a precondition
`PreAt img` that holds `RodataLoaded img`, by `RodataLoaded.of_sub`). -/
theorem Spec.of_sub {a b : Image} (h : a.Sub b) {entry bound : Nat}
    {Pa Pb : Machine → Prop} {Post : Machine → Machine → Prop}
    (hs : Spec a entry bound Pa Post) (hp : ∀ m, Pb m → Pa m) : Spec b entry bound Pb Post :=
  fun m hpc hpre => (hs m hpc (hp m hpre)).of_sub h

theorem RodataLoaded.of_sub {a b : Image} (h : a.Sub b) {m : Machine}
    (hro : RodataLoaded b m) : RodataLoaded a m :=
  fun x v hx => hro x v (h.rodata x v hx)

/-- The read-only bytes of `img` lie in `.rodata` (`[Layout.rodataLo, Layout.rodataHi)`): what a
proof over an arbitrary image needs to tell them from RAM. An instance for each function image
(`Fn/<F>/Image.lean`) and for `zesuImage` (`Fn/Common.lean`). -/
class Image.RoRange (img : Image) : Prop where
  range : ∀ {a b : Nat}, img.rodataByte? a = some b → Layout.rodataLo ≤ a ∧ a < Layout.rodataHi

/-- `RoRange` from a check of every read-only segment's bounds. -/
theorem Image.RoRange.of_check (img : Image)
    (h : img.rodata.all (fun r => decide (Layout.rodataLo ≤ r.base) &&
      decide (r.base + r.bytes.length ≤ Layout.rodataHi)) = true) : img.RoRange := by
  refine ⟨fun {a b} hb => ?_⟩
  obtain ⟨s, hs, hb⟩ := List.exists_of_findSome?_eq_some hb
  have := List.all_eq_true.mp h s hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  unfold RoSeg.byte? at hb
  split at hb
  · have := (List.getElem?_eq_some_iff.mp hb).1; omega
  · simp at hb

/-! ## Segments -/

/-- The first address past a code segment. -/
def Seg.hi (s : Seg) : Nat := s.base + 4 * s.words.length

/-- The first address past a read-only segment. -/
def RoSeg.hi (r : RoSeg) : Nat := r.base + r.bytes.length

/-- `t` and `s` hold no common address. -/
def Seg.apart (t s : Seg) : Bool := t.hi ≤ s.base || s.hi ≤ t.base

def RoSeg.apart (t r : RoSeg) : Bool := t.hi ≤ r.base || r.hi ≤ t.base

/-- `s` is `b[i]`, and no segment before it overlaps it. -/
def segAt (b : List Seg) (i : Nat) (s : Seg) : Bool :=
  match b[i]? with
  | some t => t.base == s.base && t.words == s.words && (b.take i).all (Seg.apart · s)
  | none => false

def roSegAt (b : List RoSeg) (i : Nat) (r : RoSeg) : Bool :=
  match b[i]? with
  | some t => t.base == r.base && t.bytes == r.bytes && (b.take i).all (RoSeg.apart · r)
  | none => false

/-- Each segment of the first list at a 4-aligned base and at its index in `b`. -/
def textIn (b : List Seg) : List Seg → List Nat → Bool
  | [], [] => true
  | s :: ss, i :: is => s.base % 4 == 0 && segAt b i s && textIn b ss is
  | _, _ => false

def rodataIn (b : List RoSeg) : List RoSeg → List Nat → Bool
  | [], [] => true
  | r :: rs, i :: is => roSegAt b i r && rodataIn b rs is
  | _, _ => false

/-- `a`'s segments occur in `b` at the indices `ti` (code) and `ri` (read-only). -/
def Image.segsCheck (a b : Image) (ti ri : List Nat) : Bool :=
  textIn b.text a.text ti && rodataIn b.rodata a.rodata ri

/-- Every code segment of `a` is at a 4-aligned base and occurs in `b` with no earlier
overlapping segment; likewise every read-only segment. -/
structure Image.SegsIn (a b : Image) : Prop where
  text : ∀ s ∈ a.text, s.base % 4 = 0 ∧ ∃ i, b.text[i]? = some s ∧ ∀ t ∈ b.text.take i, Seg.apart t s = true
  rodata : ∀ r ∈ a.rodata, ∃ i, b.rodata[i]? = some r ∧ ∀ t ∈ b.rodata.take i, RoSeg.apart t r = true

theorem segAt_sound {b : List Seg} {i : Nat} {s : Seg} (h : segAt b i s = true) :
    b[i]? = some s ∧ ∀ t ∈ b.take i, Seg.apart t s = true := by
  unfold segAt at h
  split at h
  · next t ht =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨hb, hw⟩, ha⟩ := h
    refine ⟨?_, ha⟩
    rw [ht]; cases t; cases s; simp_all
  · simp at h

theorem roSegAt_sound {b : List RoSeg} {i : Nat} {r : RoSeg} (h : roSegAt b i r = true) :
    b[i]? = some r ∧ ∀ t ∈ b.take i, RoSeg.apart t r = true := by
  unfold roSegAt at h
  split at h
  · next t ht =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨hb, hw⟩, ha⟩ := h
    refine ⟨?_, ha⟩
    rw [ht]; cases t; cases r; simp_all
  · simp at h

theorem textIn_sound {b : List Seg} : ∀ {ss : List Seg} {is : List Nat}, textIn b ss is = true →
    ∀ s ∈ ss, s.base % 4 = 0 ∧ ∃ i, b[i]? = some s ∧ ∀ t ∈ b.take i, Seg.apart t s = true
  | [], [], _ => by simp
  | s :: ss, i :: is, h => by
    simp only [textIn, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hal, hat⟩, hr⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hal, i, segAt_sound hat⟩
    · exact textIn_sound hr x hx
  | [], _ :: _, h => by simp [textIn] at h
  | _ :: _, [], h => by simp [textIn] at h

theorem rodataIn_sound {b : List RoSeg} : ∀ {rs : List RoSeg} {is : List Nat},
    rodataIn b rs is = true →
    ∀ r ∈ rs, ∃ i, b[i]? = some r ∧ ∀ t ∈ b.take i, RoSeg.apart t r = true
  | [], [], _ => by simp
  | r :: rs, i :: is, h => by
    simp only [rodataIn, Bool.and_eq_true] at h
    obtain ⟨hat, hr⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨i, roSegAt_sound hat⟩
    · exact rodataIn_sound hr x hx
  | [], _ :: _, h => by simp [rodataIn] at h
  | _ :: _, [], h => by simp [rodataIn] at h

theorem Image.SegsIn.of_check {a b : Image} {ti ri : List Nat}
    (h : Image.segsCheck a b ti ri = true) : a.SegsIn b := by
  simp only [Image.segsCheck, Bool.and_eq_true] at h
  exact ⟨textIn_sound h.1, rodataIn_sound h.2⟩

/-! ## Lookups -/

/-- The first element of `l` where `f` is defined is the one at index `i` when `f` is undefined
before it. -/
theorem findSome?_at {α β : Type} {f : α → Option β} {v : β} :
    ∀ {l : List α} {i : Nat} {x : α}, l[i]? = some x → (∀ t ∈ l.take i, f t = none) →
      f x = some v → l.findSome? f = some v
  | [], _, _, h, _, _ => by simp at h
  | y :: l, 0, x, h, _, hx => by
    simp at h; subst h
    simp [List.findSome?, hx]
  | y :: l, i + 1, x, h, hb, hx => by
    have hy : f y = none := hb y (by simp)
    simp only [List.getElem?_cons_succ] at h
    rw [List.findSome?, hy]
    exact findSome?_at h (fun t ht => hb t (by simp [ht])) hx

theorem Seg.word?_range {s : Seg} {pc w : Nat} (h : s.word? pc = some w) :
    s.base ≤ pc ∧ pc < s.hi := by
  unfold Seg.word? at h
  split at h
  · next hc =>
    have := (List.getElem?_eq_some_iff.mp h).1
    unfold Seg.hi; omega
  · simp at h

theorem Seg.byte?_range {s : Seg} {x v : Nat} (h : s.byte? x = some v) :
    s.base ≤ x ∧ x < s.hi := by
  unfold Seg.byte? at h
  split at h
  · next hc =>
    obtain ⟨w, hw, -⟩ := Option.map_eq_some_iff.mp h
    have := (List.getElem?_eq_some_iff.mp hw).1
    unfold Seg.hi; omega
  · simp at h

theorem RoSeg.byte?_range {r : RoSeg} {x v : Nat} (h : r.byte? x = some v) :
    r.base ≤ x ∧ x < r.hi := by
  unfold RoSeg.byte? at h
  split at h
  · next hc =>
    have := (List.getElem?_eq_some_iff.mp h).1
    unfold RoSeg.hi; omega
  · simp at h

theorem Seg.word?_none_of_apart {t s : Seg} {pc : Nat} (ha : Seg.apart t s = true)
    (hs : s.base ≤ pc ∧ pc < s.hi) : t.word? pc = none := by
  cases h : t.word? pc with
  | none => rfl
  | some w =>
    have := Seg.word?_range h
    simp only [Seg.apart, Bool.or_eq_true, decide_eq_true_eq] at ha
    omega

theorem Seg.byte?_none_of_apart {t s : Seg} {x : Nat} (ha : Seg.apart t s = true)
    (hs : s.base ≤ x ∧ x < s.hi) : t.byte? x = none := by
  cases h : t.byte? x with
  | none => rfl
  | some w =>
    have := Seg.byte?_range h
    simp only [Seg.apart, Bool.or_eq_true, decide_eq_true_eq] at ha
    omega

theorem RoSeg.byte?_none_of_apart {t r : RoSeg} {x : Nat} (ha : RoSeg.apart t r = true)
    (hs : r.base ≤ x ∧ x < r.hi) : t.byte? x = none := by
  cases h : t.byte? x with
  | none => rfl
  | some w =>
    have := RoSeg.byte?_range h
    simp only [RoSeg.apart, Bool.or_eq_true, decide_eq_true_eq] at ha
    omega

namespace Image.SegsIn
variable {a b : Image} (h : a.SegsIn b)
include h

theorem word {pc w : Nat} (hw : a.word? pc = some w) : b.word? pc = some w := by
  obtain ⟨s, hs, hsw⟩ := List.exists_of_findSome?_eq_some hw
  obtain ⟨-, i, hi, hb⟩ := h.text s hs
  unfold Image.word?
  exact findSome?_at hi (fun t ht => Seg.word?_none_of_apart (hb t ht) (Seg.word?_range hsw)) hsw

theorem textByte {x v : Nat} (hv : a.textByte? x = some v) : b.textByte? x = some v := by
  obtain ⟨s, hs, hsv⟩ := List.exists_of_findSome?_eq_some hv
  obtain ⟨-, i, hi, hb⟩ := h.text s hs
  unfold Image.textByte?
  exact findSome?_at hi (fun t ht => Seg.byte?_none_of_apart (hb t ht) (Seg.byte?_range hsv)) hsv

theorem rodataByte {x v : Nat} (hv : a.rodataByte? x = some v) : b.rodataByte? x = some v := by
  obtain ⟨r, hr, hrv⟩ := List.exists_of_findSome?_eq_some hv
  obtain ⟨i, hi, hb⟩ := h.rodata r hr
  unfold Image.rodataByte?
  exact findSome?_at hi (fun t ht => RoSeg.byte?_none_of_apart (hb t ht) (RoSeg.byte?_range hrv)) hrv

theorem half {x v : Nat} (hv : a.half? x = some v) : b.half? x = some v := by
  unfold Image.half? at hv ⊢
  cases h0 : a.textByte? x with
  | none => simp [h0] at hv
  | some b0 =>
    cases h1 : a.textByte? (x + 1) with
    | none => simp [h0, h1] at hv
    | some b1 => simp only [h0, h1] at hv; rw [h.textByte h0, h.textByte h1]; exact hv

theorem fetchable {pc : Nat} (hf : a.fetchable pc = true) : b.fetchable pc = true := by
  unfold Image.fetchable at hf ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isSome_iff_exists] at hf ⊢
  obtain ⟨⟨v, hv⟩, hr⟩ := hf
  refine ⟨⟨v, h.half hv⟩, ?_⟩
  rcases hr with hr | ⟨v', hv'⟩
  · exact .inl hr
  · exact .inr ⟨v', h.half hv'⟩

/-- In `a`, a code byte at a 4-aligned address is the low byte of the word there. -/
theorem word_of_textByte {pc v : Nat} (hpc : pc % 4 = 0) (hv : a.textByte? pc = some v) :
    ∃ w, a.word? pc = some w ∧ v = w % 256 := by
  obtain ⟨l₁, s, l₂, hl, hsv, hpre⟩ := List.findSome?_eq_some_iff.mp hv
  obtain ⟨hal, -⟩ := h.text s (by rw [hl]; simp)
  have hrs := Seg.byte?_range hsv
  have hal' : (pc - s.base) % 4 = 0 := by omega
  -- the first segment holding the byte is the first holding the word
  have hw : ∀ t ∈ l₁, t.word? pc = none := by
    intro t ht
    have hb := hpre t ht
    obtain ⟨halt, -⟩ := h.text t (by rw [hl]; simp [ht])
    unfold Seg.byte? at hb; unfold Seg.word?
    split at hb
    · next hle =>
      have : t.words[(pc - t.base) / 4]? = none := by simpa using hb
      rw [if_pos ⟨hle, by omega⟩, this]
    · next hle => rw [if_neg fun hc => hle hc.1]
  unfold Seg.byte? at hsv
  rw [if_pos hrs.1] at hsv
  obtain ⟨w, hw', rfl⟩ := Option.map_eq_some_iff.mp hsv
  refine ⟨w, ?_, by rw [hal']; simp⟩
  unfold Image.word?
  rw [hl, List.findSome?_append, List.findSome?_eq_none_iff.mpr hw]
  simp [List.findSome?, Seg.word?, hrs.1, hal', hw']

end Image.SegsIn

/-! ## One transition -/

theorem Svc.fetch_aligned {img : Image} {pc w : Nat} (h : Svc.fetch img pc = some w) :
    pc % 4 = 0 := by
  unfold Svc.fetch at h
  split at h
  · next hc => exact hc.2.2
  · simp at h

theorem step_congr {a b : Image} {m : Machine} (h : a.word? m.pc.toNat = b.word? m.pc.toNat) :
    step a m = step b m := by
  unfold step; rw [h]

theorem step_unaligned {img : Image} {m : Machine} (h : m.pc.toNat % 4 ≠ 0) : step img m = none := by
  unfold step; rw [if_neg fun hc => h hc.2.2]

theorem decodeC_low {x : Nat} {i : Instr} (h : decodeC x = some i) : x % 4 ≠ 3 := by
  intro hx
  have hf : Decode.field x 0 2 = 3 := by simp [Decode.field]; omega
  simp [decodeC, hf] at h

theorem Image.half_low {img : Image} {pc x : Nat} (h : img.half? pc = some x) :
    ∃ b0, img.textByte? pc = some b0 ∧ x % 4 = b0 % 4 := by
  unfold Image.half? at h
  cases h0 : img.textByte? pc with
  | none => simp [h0] at h
  | some b0 =>
    cases h1 : img.textByte? (pc + 1) with
    | none => simp [h0, h1] at h
    | some b1 =>
      simp only [h0, h1, Option.some.injEq] at h
      exact ⟨b0, rfl, by omega⟩

/-- The word of every service pattern is a `SYSTEM` instruction (low bits `11`). -/
theorem isCsrs_low {w c : Nat} (h : Svc.isCsrs w c = true) : Svc.csrF w = c ∧ w % 4 = 3 := by
  simp only [Svc.isCsrs, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have := h.1.1.1.1.2
  simp only [Svc.opc, Decode.field] at this; omega

theorem isCsrsi816_low {w : Nat} (h : Svc.isCsrsi816 w = true) :
    Svc.csrF w = 0x816 ∧ w % 4 = 3 := by
  simp only [Svc.isCsrsi816, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have := h.1.1.1.1.2
  simp only [Svc.opc, Decode.field] at this; omega

theorem isMarchidRead_low {w : Nat} (h : Svc.isMarchidRead w = true) :
    Svc.csrF w = 0xf12 ∧ w % 4 = 3 := by
  simp only [Svc.isMarchidRead, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have := h.1.1.1.1.2
  simp only [Svc.opc, Decode.field] at this; omega

/-- A service step's head word: the `csrs`/`csrr` word at `pc`, with its CSR number. -/
def SvcHead (img : Image) (m : Machine) (c : Nat) : Prop :=
  ∃ w, Svc.fetch img m.pc.toNat = some w ∧ Svc.csrF w = c ∧ w % 4 = 3

theorem csr813_head {img : Image} {m : Machine} {e : SvcEffect} (h : csr813 img m = some e) :
    SvcHead img m 0x813 := by
  unfold csr813 at h
  cases h0 : Svc.fetch img m.pc.toNat with
  | none => simp [h0] at h
  | some w0 =>
    cases h1 : Svc.fetch img (m.pc.toNat + 4) with
    | none => simp [h0, h1] at h
    | some w1 =>
      simp only [h0, h1] at h
      split at h
      · next hc => exact ⟨w0, h0, isCsrs_low hc⟩
      · simp at h

theorem csr816_head {img : Image} {m : Machine} {e : SvcEffect} (h : csr816 img m = some e) :
    SvcHead img m 0x816 := by
  unfold csr816 at h
  cases h0 : Svc.fetch img m.pc.toNat with
  | none => simp [h0] at h
  | some w0 =>
    cases h1 : Svc.fetch img (m.pc.toNat + 4) with
    | none => simp [h0, h1] at h
    | some w1 =>
      simp only [h0, h1] at h
      split at h
      · next hc => exact ⟨w0, h0, isCsrs_low hc.1⟩
      · split at h
        · next hc => exact ⟨w0, h0, isCsrsi816_low hc.1⟩
        · simp at h

theorem csr805_head {img : Image} {m : Machine} {e : SvcEffect} (h : csr805 img m = some e) :
    SvcHead img m 0x805 := by
  unfold csr805 at h
  cases h0 : Svc.fetch img m.pc.toNat with
  | none => simp [h0] at h
  | some w0 =>
    simp only [h0] at h
    split at h
    · next hc => exact ⟨w0, h0, isCsrs_low hc⟩
    · simp at h

theorem csrF12_head {img : Image} {m : Machine} {e : SvcEffect} (h : csrF12 img m = some e) :
    SvcHead img m 0xf12 := by
  unfold csrF12 at h
  cases h0 : Svc.fetch img m.pc.toNat with
  | none => simp [h0] at h
  | some w0 =>
    simp only [h0] at h
    split at h
    · next hc => exact ⟨w0, h0, isMarchidRead_low hc⟩
    · simp at h

/-- Two heads at one machine name the same CSR, when both images fetch the same word. -/
theorem SvcHead.same {a b : Image} {m : Machine} {c d : Nat} (ha : SvcHead a m c)
    (hb : SvcHead b m d)
    (hab : ∀ w, Svc.fetch a m.pc.toNat = some w → Svc.fetch b m.pc.toNat = some w) : c = d := by
  obtain ⟨w, hw, hc, -⟩ := ha
  obtain ⟨w', hw', hd, -⟩ := hb
  rw [hab w hw] at hw'; cases hw'; omega

theorem svc_head {img : Image} {m : Machine} {e : SvcEffect} (h : svc img m = some e) :
    ∃ c, SvcHead img m c := by
  unfold svc at h
  cases h1 : csr813 img m with
  | some _ => exact ⟨_, csr813_head h1⟩
  | none =>
    cases h2 : csr816 img m with
    | some _ => exact ⟨_, csr816_head h2⟩
    | none =>
      cases h3 : csr805 img m with
      | some _ => exact ⟨_, csr805_head h3⟩
      | none =>
        simp only [h1, h2, h3, Option.orElse] at h
        exact ⟨_, csrF12_head h⟩

namespace Image.SegsIn
variable {a b : Image} (h : a.SegsIn b)
include h

theorem fetch {pc w : Nat} (hw : Svc.fetch a pc = some w) : Svc.fetch b pc = some w := by
  unfold Svc.fetch at hw ⊢
  split at hw
  · next hc => rw [if_pos hc]; exact h.word hw
  · simp at hw

theorem csr813 {m : Machine} {e : SvcEffect} (he : csr813 a m = some e) :
    csr813 b m = some e := by
  unfold ZesuExec.csr813 at he ⊢
  cases h0 : Svc.fetch a m.pc.toNat with
  | none => simp [h0] at he
  | some w0 =>
    cases h1 : Svc.fetch a (m.pc.toNat + 4) with
    | none => simp [h0, h1] at he
    | some w1 => simp only [h0, h1] at he; simp only [h.fetch h0, h.fetch h1]; exact he

theorem csr816 {m : Machine} {e : SvcEffect} (he : csr816 a m = some e) :
    csr816 b m = some e := by
  unfold ZesuExec.csr816 at he ⊢
  cases h0 : Svc.fetch a m.pc.toNat with
  | none => simp [h0] at he
  | some w0 =>
    cases h1 : Svc.fetch a (m.pc.toNat + 4) with
    | none => simp [h0, h1] at he
    | some w1 =>
      simp only [h0, h1] at he; simp only [h.fetch h0, h.fetch h1]
      cases h2 : Svc.fetch a (m.pc.toNat + 8) with
      | some w2 => simp only [h2] at he; simp only [h.fetch h2]; exact he
      | none =>
        simp only [h2] at he
        split at he
        · next hc => rw [if_pos hc]; exact he
        · next hc =>
          rw [if_neg hc]
          split at he
          · simp at he
          · simp at he

theorem csr805 {m : Machine} {e : SvcEffect} (he : csr805 a m = some e) :
    csr805 b m = some e := by
  unfold ZesuExec.csr805 at he ⊢
  cases h0 : Svc.fetch a m.pc.toNat with
  | none => simp [h0] at he
  | some w0 => simp only [h0] at he; simp only [h.fetch h0]; exact he

theorem csrF12 {m : Machine} {e : SvcEffect} (he : csrF12 a m = some e) :
    csrF12 b m = some e := by
  unfold ZesuExec.csrF12 at he ⊢
  cases h0 : Svc.fetch a m.pc.toNat with
  | none => simp [h0] at he
  | some w0 => simp only [h0] at he; simp only [h.fetch h0]; exact he

/-- A service step over `a` is the same over `b`: the CSR at `pc` picks one service, whose
result reads only words `a` holds. -/
theorem svc {m : Machine} {e : SvcEffect} (he : svc a m = some e) : svc b m = some e := by
  have hf : ∀ w, Svc.fetch a m.pc.toNat = some w → Svc.fetch b m.pc.toNat = some w :=
    fun _ hw => h.fetch hw
  -- a service of `b` other than the one of `a` has another CSR at the same word
  have none_of : ∀ {c d : Nat} {o : Option SvcEffect}, SvcHead a m c → c ≠ d →
      (∀ {e'}, o = some e' → SvcHead b m d) → o = none := by
    intro c d o hc hcd hd
    cases ho : o with
    | none => rfl
    | some e' => exact absurd (hc.same (hd ho) hf) hcd
  unfold ZesuExec.svc at he ⊢
  cases h1 : ZesuExec.csr813 a m with
  | some e1 => simp only [h1, Option.orElse] at he; cases he; rw [h.csr813 h1]; rfl
  | none =>
    cases h2 : ZesuExec.csr816 a m with
    | some e2 =>
      simp only [h1, h2, Option.orElse] at he; cases he
      have hh := csr816_head h2
      rw [none_of hh (by decide) csr813_head, h.csr816 h2]; rfl
    | none =>
      cases h3 : ZesuExec.csr805 a m with
      | some e3 =>
        simp only [h1, h2, h3, Option.orElse] at he; cases he
        have hh := csr805_head h3
        rw [none_of hh (by decide) csr813_head, none_of hh (by decide) csr816_head, h.csr805 h3]
        rfl
      | none =>
        simp only [h1, h2, h3, Option.orElse] at he
        have hh := csrF12_head he
        rw [none_of hh (by decide) csr813_head, none_of hh (by decide) csr816_head,
          none_of hh (by decide) csr805_head]
        simp only [Option.orElse]
        exact h.csrF12 he

theorem stepC {m m' : Machine} (he : stepC a m = some m') : stepC b m = some m' := by
  unfold ZesuExec.stepC at he ⊢
  split at he
  · next hc =>
    rw [if_pos ⟨hc.1, hc.2.1, hc.2.2.1, h.fetchable hc.2.2.2⟩]
    cases hh : a.half? m.pc.toNat with
    | none => simp [hh] at he
    | some x => simp only [hh] at he; rw [h.half hh]; exact he
  · simp at he

omit h in
theorem stepC_low {m m' : Machine} (he : ZesuExec.stepC a m = some m') :
    m.pc.toNat % 2 = 0 ∧ ∃ x, a.half? m.pc.toNat = some x ∧ x % 4 ≠ 3 := by
  unfold ZesuExec.stepC at he
  split at he
  · next hc =>
    cases hh : a.half? m.pc.toNat with
    | none => simp [hh] at he
    | some x =>
      simp only [hh] at he
      split at he
      · next i hi => exact ⟨hc.2.2.1, x, rfl, decodeC_low hi⟩
      · simp at he
  · simp at he

/-- One transition over `a` is one over `b`. -/
theorem next {m : Machine} {r : Machine × Nat} (hn : ZesuExec.next a m = some r) :
    ZesuExec.next b m = some r := by
  unfold ZesuExec.next at hn ⊢
  split
  · next hm => rw [if_pos hm] at hn; exact hn
  · next hm =>
    rw [if_neg hm] at hn
    cases hs : step a m with
    | some m' =>
      rw [hs] at hn
      cases hw : a.word? m.pc.toNat with
      | none => simp [step, hw] at hs
      | some w => rw [← step_congr (hw.trans (h.word hw).symm), hs]; exact hn
    | none =>
      rw [hs] at hn
      cases hv : ZesuExec.svc a m with
      | some e =>
        rw [hv] at hn
        obtain ⟨c, w, hf, -, -⟩ := svc_head hv
        have hw : a.word? m.pc.toNat = some w := by
          unfold Svc.fetch at hf; split at hf
          · exact hf
          · simp at hf
        rw [← step_congr (hw.trans (h.word hw).symm), hs, h.svc hv]; exact hn
      | none =>
        rw [hv] at hn
        cases hc : ZesuExec.stepC a m with
        | none => simp [hc] at hn
        | some m' =>
          rw [hc] at hn
          obtain ⟨h2, x, hx, hlow⟩ := stepC_low hc
          -- `b` has no ordinary step and no service step here
          have hsb : step b m = none ∧ ZesuExec.svc b m = none := by
            by_cases h4 : m.pc.toNat % 4 = 0
            · obtain ⟨b0, hb0, hxb⟩ := Image.half_low hx
              obtain ⟨w, hw, rfl⟩ := h.word_of_textByte h4 hb0
              refine ⟨(step_congr (hw.trans (h.word hw).symm)).symm.trans hs, ?_⟩
              cases hvb : ZesuExec.svc b m with
              | none => rfl
              | some e =>
                obtain ⟨c, w', hf, -, hw3⟩ := svc_head hvb
                have hwb : b.word? m.pc.toNat = some w' := by
                  unfold Svc.fetch at hf; split at hf
                  · exact hf
                  · simp at hf
                rw [h.word hw] at hwb; cases hwb
                omega
            · refine ⟨step_unaligned h4, ?_⟩
              cases hvb : ZesuExec.svc b m with
              | none => rfl
              | some e =>
                obtain ⟨c, w', hf, -, -⟩ := svc_head hvb
                exact absurd (Svc.fetch_aligned hf) h4
          rw [hsb.1, hsb.2, h.stepC hc]; exact hn

end Image.SegsIn

theorem Image.Sub.of_segs {a b : Image} (h : a.SegsIn b) : a.Sub b :=
  ⟨fun _ _ hn => h.next hn, fun _ _ hv => h.rodataByte hv⟩

theorem Image.Sub.of_check {a b : Image} {ti ri : List Nat}
    (h : Image.segsCheck a b ti ri = true) : a.Sub b :=
  .of_segs (.of_check h)

end ZesuExec
