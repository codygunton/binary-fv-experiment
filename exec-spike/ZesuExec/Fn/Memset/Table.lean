import ZesuExec.Fn.Memset.Spec
import ZesuExec.Image.Names

/-! # `memset`: the code facts its proof reads from `zesuImage` (kernel evaluation) -/

namespace ZesuExec.Fn.Memset
open ZesuExec ZesuExec.Sym

/-- The `addi zero, a2, b` word of table entry `b`. -/
def addiWord (b : Nat) : Nat := b * 2 ^ 20 + 0x60013

/-! ## The table's words, one block of at most 256 words at a time

`zesuImage.word? pc` scans the image's segments for every `pc`, so one `decide` over the
table's 768 words evaluated the image 768 times (41 GiB, S37). Instead each block of at most
64 entries is checked once, against the one segment that meets it (rule 26). -/

/-- `t` meets the bytes `[lo, hi]`. -/
def segHits (lo hi : Nat) (t : Seg) : Bool :=
  decide (t.base ≤ hi) && decide (lo < t.base + 4 * t.words.length)

theorem segHits_of_word? {t : Seg} {pc w lo hi : Nat} (h : t.word? pc = some w) (hlo : lo ≤ pc)
    (hhi : pc ≤ hi) : segHits lo hi t = true := by
  unfold Seg.word? at h
  split at h
  · rename_i hc
    have := (List.getElem?_eq_some_iff.mp h).1
    simp only [segHits, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · simp at h

theorem findSome?_word?_of_filter_nil {l : List Seg} {pc lo hi : Nat} (hlo : lo ≤ pc)
    (hhi : pc ≤ hi) (h : l.filter (segHits lo hi) = []) : l.findSome? (·.word? pc) = none := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.filter_cons] at h
    split at h
    · simp at h
    · rename_i ht
      cases hw : t.word? pc with
      | none => simp only [List.findSome?_cons, hw]; exact ih h
      | some w => exact absurd (segHits_of_word? hw hlo hhi) ht

theorem findSome?_word?_of_filter {l : List Seg} {s : Seg} {pc lo hi : Nat} (hlo : lo ≤ pc)
    (hhi : pc ≤ hi) (h : l.filter (segHits lo hi) = [s]) :
    l.findSome? (·.word? pc) = s.word? pc := by
  induction l with
  | nil => simp at h
  | cons t l ih =>
    rw [List.filter_cons] at h
    split at h
    · obtain ⟨rfl, hl⟩ := List.cons.inj h
      cases hw : t.word? pc with
      | none => simp only [List.findSome?_cons, hw]; exact findSome?_word?_of_filter_nil hlo hhi hl
      | some w => simp only [List.findSome?_cons, hw]
    · rename_i ht
      cases hw : t.word? pc with
      | none => simp only [List.findSome?_cons, hw]; exact ih h
      | some w => exact absurd (segHits_of_word? hw hlo hhi) ht

/-- The one segment of `img` that meets `[lo, hi]` passes `c`. -/
def segCheck (img : Image) (lo hi : Nat) (c : Seg → Bool) : Bool :=
  match img.text.filter (segHits lo hi) with
  | [s] => c s
  | _ => false

theorem segCheck_spec {img : Image} {lo hi : Nat} {c : Seg → Bool}
    (h : segCheck img lo hi c = true) :
    ∃ s, c s = true ∧ ∀ pc, lo ≤ pc → pc ≤ hi → img.word? pc = s.word? pc := by
  unfold segCheck at h
  split at h
  · rename_i s hs
    exact ⟨s, h, fun pc hlo hhi => findSome?_word?_of_filter hlo hhi hs⟩
  · simp at h

/-- Entries `b0`, …, `b0 + n - 1` of the table in the segment `s`. -/
def entriesOk (b0 n : Nat) (s : Seg) : Bool :=
  (List.range n).all fun j =>
    s.word? (table + 16 * (b0 + j)) == some 0x81652073 &&
    s.word? (table + 16 * (b0 + j) + 4) == some (addiWord (b0 + j)) &&
    s.word? (table + 16 * (b0 + j) + 8) == some 0x8067

/-- Entries `b0`, …, `b0 + n - 1` (`4 n` words) in the one segment of `zesuImage` holding them. -/
def blockOk (b0 n : Nat) : Bool :=
  segCheck zesuImage (table + 16 * b0) (table + 16 * (b0 + n) - 1) (entriesOk b0 n)

theorem block_words {b0 n : Nat} (h : blockOk b0 n = true) {b : Nat} (h0 : b0 ≤ b)
    (h1 : b < b0 + n) :
    zesuImage.word? (table + 16 * b) = some 0x81652073 ∧
    zesuImage.word? (table + 16 * b + 4) = some (addiWord b) ∧
    zesuImage.word? (table + 16 * b + 8) = some 0x8067 := by
  obtain ⟨s, hc, hs⟩ := segCheck_spec h
  have hj := List.all_eq_true.mp hc (b - b0) (List.mem_range.mpr (by omega))
  rw [show b0 + (b - b0) = b by omega] at hj
  simp only [Bool.and_eq_true, beq_iff_eq] at hj
  obtain ⟨⟨w0, w1⟩, w2⟩ := hj
  exact ⟨(hs _ (by omega) (by omega)).trans w0, (hs _ (by omega) (by omega)).trans w1,
    (hs _ (by omega) (by omega)).trans w2⟩

/-! Entries 0 to 252 lie in `memset`'s first part (words 12 to 1023), 253 to 255 in its second. -/

theorem block0 : blockOk 0 64 = true := by decide +kernel
theorem block1 : blockOk 64 64 = true := by decide +kernel
theorem block2 : blockOk 128 64 = true := by decide +kernel
theorem block3 : blockOk 192 61 = true := by decide +kernel
theorem block4 : blockOk 253 3 = true := by decide +kernel

/-- The `addi` word of every entry (no image). -/
theorem addi_facts : ∀ b : Fin 256,
    Svc.isAddiX0 (addiWord b.val) = true ∧ Decode.reg (addiWord b.val) 15 = 12 ∧
    Svc.byteImm? (addiWord b.val) = some (BitVec.ofNat 8 b.val) := by
  decide +kernel

theorem table_range :
    Layout.textLo ≤ table ∧ table + 16 * 256 ≤ Layout.textHi ∧ table % 4 = 0 := by
  decide +kernel

/-- The table: entry `b` is `csrs 0x816, a0; addi zero, a2, b; ret`. -/
theorem table_words : ∀ b : Fin 256,
    fetchI zesuImage (table + 16 * b.val) = none ∧
    Svc.fetch zesuImage (table + 16 * b.val) = some 0x81652073 ∧
    Svc.fetch zesuImage (table + 16 * b.val + 4) = some (addiWord b.val) ∧
    fetchI zesuImage (table + 16 * b.val + 8) = some (.jalr 0 1 0) ∧
    Svc.isAddiX0 (addiWord b.val) = true ∧ Decode.reg (addiWord b.val) 15 = 12 ∧
    Svc.byteImm? (addiWord b.val) = some (BitVec.ofNat 8 b.val) := by
  intro ⟨b, hb⟩
  obtain ⟨w0, w1, w2⟩ : zesuImage.word? (table + 16 * b) = some 0x81652073 ∧
      zesuImage.word? (table + 16 * b + 4) = some (addiWord b) ∧
      zesuImage.word? (table + 16 * b + 8) = some 0x8067 := by
    by_cases h1 : b < 64; · exact block_words block0 (by omega) (by omega)
    by_cases h2 : b < 128; · exact block_words block1 (by omega) (by omega)
    by_cases h3 : b < 192; · exact block_words block2 (by omega) (by omega)
    by_cases h4 : b < 253; · exact block_words block3 (by omega) (by omega)
    exact block_words block4 (by omega) (by omega)
  obtain ⟨r0, r1, r2⟩ := table_range
  have hin : ∀ c, c < 16 → c % 4 = 0 → Layout.textLo ≤ table + 16 * b + c ∧
      table + 16 * b + c < Layout.textHi ∧ (table + 16 * b + c) % 4 = 0 := by
    intro c hc hc4; omega
  obtain ⟨ha, hr, hy⟩ := addi_facts ⟨b, hb⟩
  have h0 := hin 0 (by decide) (by decide)
  simp only [Nat.add_zero] at h0
  refine ⟨?_, ?_, ?_, ?_, ha, hr, hy⟩
  · unfold fetchI; rw [if_pos h0, w0]; decide
  · unfold Svc.fetch; rw [if_pos h0, w0]
  · unfold Svc.fetch; rw [if_pos (hin 4 (by decide) (by decide)), w1]
  · unfold fetchI; rw [if_pos (hin 8 (by decide) (by decide)), w2]; decide

theorem fetch_bne : fetchI zesuImage addr% memset = some (.bne 11 0 16) := by decide +kernel
theorem fetch_zero_csr : fetchI zesuImage addr% memset + 0x4 = none := by decide +kernel
theorem svc_zero_w0 : Svc.fetch zesuImage addr% memset + 0x4 = some 0x81652073 := by decide +kernel
theorem svc_zero_w1 : Svc.fetch zesuImage addr% memset + 0x8 = some 0x00060013 := by decide +kernel
theorem fetch_zero_ret : fetchI zesuImage addr% memset + 0xc = some (.jalr 0 1 0) := by decide +kernel
theorem fetch_andi : fetchI zesuImage addr% memset + 0x10 = some (.andi 11 11 0xff) := by decide +kernel
theorem fetch_slli : fetchI zesuImage addr% memset + 0x14 = some (.slli 11 11 4) := by decide +kernel
theorem fetch_auipc : fetchI zesuImage addr% memset + 0x18 = some (.auipc 5 0) := by decide +kernel
theorem fetch_addi : fetchI zesuImage addr% memset + 0x1c = some (.addi 5 5 0x18) := by decide +kernel
theorem fetch_add : fetchI zesuImage addr% memset + 0x20 = some (.add 5 5 11) := by decide +kernel
theorem fetch_jr : fetchI zesuImage addr% memset + 0x24 = some (.jalr 0 5 0) := by decide +kernel

end ZesuExec.Fn.Memset
