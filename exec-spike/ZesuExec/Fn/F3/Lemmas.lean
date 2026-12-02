import ZesuExec.Fn.F3.Regions
import ZesuExec.Fn.Stage

/-!
# Lemmas for the F3 proof

Loads that succeed, words read back from bytes, struct views over any region, and facts about
`F2.decode` that `nextUint64` needs (header and payload bounds, the `0x80` case).

The generic lemmas F3 shares with decodeItem's proof (entry match with extra variables, struct
views, memory after a run, byte and big-endian arithmetic, lists read from memory) are copies of
those in `Fn/F2/Lemmas.lean`: a converted function imports only its callee's `Spec.lean`
(programme plan S38.5).
-/

namespace ZesuExec.Fn.F3
open ZesuExec ZesuExec.Sym ZesuExec.Machine

/-! ## Shared with decodeItem's proof (copies from `Fn/F2/Lemmas.lean`) -/

theorem entry_match_vars {m : Machine} {regs : List (Word × Nat)} {ov : Nat → Option Sym}
    {rs : List Region} {ks : List Write} {F : Nat} {f : Nat → Word} (hF : 32 ≤ F)
    (hov : ∀ i : Fin 32, i.val ≠ 0 → ∀ s, ov i.val = some s →
      s.eval ((entryEnv m regs).setVars F f) = m.reg i)
    (hpres : ∀ r j, r < rs.length → j < (entryEnv m regs).size r →
      (m.mem ((entryEnv m regs).base r + BitVec.ofNat 64 j)).isSome)
    (hknown : ∀ k ∈ ks, ∀ t < k.n,
      (entryEnv m regs).byte0 k.r (k.off + t) = byteOf (k.v.eval ((entryEnv m regs).setVars F f)) t) :
    Match ((entryEnv m regs).setVars F f) (entryState ov rs ks) m where
  regsLen := by simp [entryState]
  regs i := by
    rw [entryState_reg]
    split
    · next h0 => simp [Sym.eval, Machine.reg, h0]
    · next h0 =>
      cases h : ov i.val with
      | none =>
        simp only [Option.getD_none, Sym.eval, Env.setVars]
        rw [if_neg (by omega)]
        exact entryEnv_var m regs i
      | some s => simpa using hov i h0 s h
  mem r j hr hj := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hpres r j hr hj)
    simp [memByte, entryState, Env.byte0, Env.base, entryEnv, Env.setVars] at hb ⊢
    simp [hb]
  known := by simpa [entryState] using hknown

theorem setVars_wf {env : Env} {S : SState} (hwf : Env.WF env S) (F : Nat) (f : Nat → Word) :
    Env.WF (env.setVars F f) S :=
  hwf.ext ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    (by simpa [Env.setVars] using hwf.len)

/-- The newest write covering byte `j` of region `r`, and the byte index inside it. -/
def wview (ws : List Write) (r j : Nat) : Option (Sym × Nat) :=
  (ws.find? (·.covers r j)).map fun w => (w.v, j - w.off)

theorem memByte_wview (env : Env) (ws : List Write) (r j : Nat) :
    memByte env ws r j = match wview ws r j with
      | some (v, k) => byteOf (v.eval env) k
      | none => env.byte0 r j := by
  unfold memByte wview
  cases ws.find? (·.covers r j) <;> rfl

/-- A region the leaf never wrote keeps its initial bytes. -/
theorem match_nowrite {env : Env} {S : SState} {m : Machine} (hm : Match env S m) {r : Nat}
    (hr : r < S.regions.length) (hw : S.mem.all (·.r != r) = true) {j : Nat}
    (hj : j < env.size r) : m.mem (env.base r + BitVec.ofNat 64 j) = some (env.byte0 r j) := by
  rw [hm.mem r j hr hj]
  have : S.mem.find? (·.covers r j) = none := by
    rw [List.find?_eq_none]
    intro w hw' hc
    have := List.all_eq_true.mp hw w hw'
    simp [Write.covers] at hc this
    exact this hc.1.1
  simp [memByte, this]

/-- A leaf without writes leaves memory as it was at the start of the run, provided the
environment's initial bytes are the start machine's. -/
theorem mem_eq_of_nowrite {env : Env} {S lS : SState} {m m' : Machine}
    (hm' : Match env lS m') (hfr : SameOutside (InWritable env S) m m') (hnil : lS.mem = [])
    (hreg : lS.regions = S.regions)
    (hinit : ∀ r j, r < S.regions.length → j < env.size r →
      m.mem (env.base r + BitVec.ofNat 64 j) = some (env.byte0 r j)) :
    m'.mem = m.mem := by
  funext a
  by_cases ha : InWritable env S a
  · obtain ⟨r, R, j, hR, -, hj, rfl⟩ := ha
    have hr := (List.getElem?_eq_some_iff.mp hR).1
    rw [hm'.mem r j (by rw [hreg]; exact hr) hj, hinit r j hr hj, hnil]
    rfl
  · exact hfr a ha

theorem ofBytes1 (f : Nat → Byte) (off : Nat) : ofBytesLE (byteList f off 1) = (f off).setWidth 64 := by
  simp [byteList, ofBytesLE]

/-- `bigEndian` of a list with one more byte. -/
theorem bigEndian_append (l : List Byte) (c : Byte) :
    F2.bigEndian (l ++ [c]) = 256 * F2.bigEndian l + c.toNat := by
  simp [F2.bigEndian, List.foldl_append]

theorem foldl_lt (l : List Byte) : ∀ acc,
    l.foldl (fun acc b => 256 * acc + b.toNat) acc < (acc + 1) * 256 ^ l.length := by
  induction l with
  | nil => intro acc; simp
  | cons c l ih =>
    intro acc
    have hc := c.isLt
    simp only [Nat.reducePow] at hc
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    refine Nat.lt_of_lt_of_le (ih _) ?_
    rw [Nat.mul_comm (256 ^ l.length) 256, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

theorem bigEndian_lt (l : List Byte) : F2.bigEndian l < 256 ^ l.length := by
  have := foldl_lt l 0
  simpa [F2.bigEndian] using this

/-- One loop step on the accumulator: `(a << 8) | c`. -/
theorem shl_or (a : Nat) (c : Byte) (ha : a < 2 ^ 56) :
    (BitVec.ofNat 64 a <<< 8) ||| c.setWidth 64 = BitVec.ofNat 64 (256 * a + c.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hc := c.isLt
  simp only [Nat.reducePow] at hc
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  have h1 : a % 2 ^ 64 = a := Nat.mod_eq_of_lt (by omega)
  have h3 : c.toNat % 2 ^ 64 = c.toNat := Nat.mod_eq_of_lt (by omega)
  rw [h1, h3, Nat.shiftLeft_eq]
  have h4 : a * 2 ^ 8 % 2 ^ 64 = a * 2 ^ 8 := Nat.mod_eq_of_lt (by omega)
  rw [h4, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (i := 8) (by omega)]
  have : (2 ^ 8 * a + c.toNat) % 2 ^ 64 = 2 ^ 8 * a + c.toNat := Nat.mod_eq_of_lt (by omega)
  rw [this]

/-- The `n` bytes at `a` (absent bytes read as 0). -/
def bytesOf (m : Machine) (a : Word) (n : Nat) : List Byte :=
  (List.range n).map fun j => (m.mem (a + BitVec.ofNat 64 j)).getD 0

theorem eq_bytesOf {m : Machine} {a : Word} {l : List Byte} (h : BytesAt m a l) :
    l = bytesOf m a l.length := by
  apply List.ext_getElem (by simp [bytesOf])
  intro i h1 h2
  simp [bytesOf, h i h1]

theorem notOne : BitVec.ofNat 64 18446744073709551614 = ~~~(1 : Word) := by decide

/-! ## Loads and bytes -/

theorem load_some {m : Machine} {a : Word} {n : Nat} (_ha : a.toNat % n = 0)
    (hr : readable a.toNat n = true) (hp : ∀ t < n, (m.mem (a + BitVec.ofNat 64 t)).isSome) :
    ∃ v, m.load a n = some v := by
  have hs : (readBytes m.mem a.toNat n).isSome := readBytes_isSome_of fun t ht => by
    rw [ofNat_toNat_add]; exact hp t ht
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨ofBytesLE bs, by unfold Machine.load; rw [if_pos hr, hbs]; rfl⟩

theorem byteList_map (f : Nat → Byte) : ∀ a n, byteList f a n = (List.range n).map fun t => f (a + t)
  | _, 0 => rfl
  | a, n + 1 => by
    rw [byteList, byteList_map f (a + 1) n, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro t _
    simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 t]

theorem ofBytesLE_byteOf (w : Word) : ofBytesLE ((List.range 8).map (byteOf w)) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_ofBytesLE _ i (by simp) hi]
  have h8 : i / 8 < 8 := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h8,
    Option.map_some, Option.getD_some, byteOf, BitVec.getLsbD_extractLsb']
  have : i % 8 < 8 := Nat.mod_lt _ (by decide)
  simp only [this, decide_true, Bool.true_and]
  congr 1; omega

/-- Eight bytes that are the bytes of `w` read back as `w`. -/
theorem word_of_bytes {f : Nat → Byte} {a : Nat} {w : Word} (h : ∀ t < 8, f (a + t) = byteOf w t) :
    ofBytesLE (byteList f a 8) = w := by
  rw [byteList_map, ← ofBytesLE_byteOf w]
  congr 1
  apply List.map_congr_left
  intro t ht
  exact h t (List.mem_range.mp ht)

theorem bytesAt_bytesOf {m : Machine} {a : Word} {n : Nat}
    (h : ∀ j < n, (m.mem (a + BitVec.ofNat 64 j)).isSome) : BytesAt m a (bytesOf m a n) := by
  intro i hi
  simp only [bytesOf, List.length_map, List.length_range] at hi
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h i hi)
  simp [bytesOf, hb]

/-! ## Views of a region -/

/-- The `n` bytes of region `r` are as `v` says. -/
def viewOK (ws : List Write) (r n : Nat) (v : Nat → Option (Sym × Nat)) : Bool :=
  (List.range n).all fun j => wview ws r j == v j

theorem memByte_view {env : Env} {ws : List Write} {r n : Nat} {v : Nat → Option (Sym × Nat)}
    (h : viewOK ws r n v = true) {j : Nat} (hj : j < n) :
    memByte env ws r j = match v j with
      | some (s, k) => byteOf (s.eval env) k
      | none => env.byte0 r j := by
  have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simp only [beq_iff_eq] at this
  rw [memByte_wview, this]

/-- A word at offset 0 and a word at offset 8. -/
def twoWords (a b : Sym) (j : Nat) : Option (Sym × Nat) :=
  if j < 8 then some (a, j) else some (b, j - 8)

/-- A word at offset 0 and a zero halfword at offset 8; bytes 10..15 untouched. -/
def wordTag (a : Sym) (j : Nat) : Option (Sym × Nat) :=
  if j < 8 then some (a, j) else if j < 10 then some (.lit 0, j - 8) else none

/-! ## `decode` facts -/

theorem checked_success {len h p h' p' : Nat} {b b' : Bool}
    (hc : F2.checkedPayload len h p b = .success b' h' p') :
    h' = h ∧ p' = p ∧ (h + p) % 2 ^ 64 ≤ len := by
  unfold F2.checkedPayload at hc
  split at hc
  · cases hc; exact ⟨rfl, rfl, by assumption⟩
  · cases hc

theorem bigEndian_lt8 {l : List Byte} (hl : l.length ≤ 8) : F2.bigEndian l < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (bigEndian_lt l)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) hl) (by decide))

/-- A success has a header of at most 9 bytes that fits the input with its payload (mod `2^64`),
the empty string `0x80` is the only success whose input starts with `0x80`, and the payload
length is below `2^64`. -/
theorem decode_success {input : List Byte} {b : Bool} {h p : Nat}
    (hd : F2.decode input = .success b h p) :
    h ≤ 9 ∧ (h + p) % 2 ^ 64 ≤ input.length ∧ (input.head? = some 128 → p = 0) ∧ p < 2 ^ 64 := by
  cases input with
  | nil => simp [F2.decode] at hd
  | cons c rest =>
    have hc := c.isLt
    simp only [F2.decode] at hd
    simp only [List.length_cons, List.head?_cons, Option.some.injEq]
    by_cases h1 : c.toNat ≤ 127
    · rw [if_pos h1] at hd; cases hd
      refine ⟨by omega, by simp only [Nat.reducePow]; omega, fun e => ?_, by decide⟩
      rw [e] at h1; simp at h1
    rw [if_neg h1] at hd
    by_cases h2 : c.toNat = 128
    · rw [if_pos h2] at hd; cases hd
      exact ⟨by omega, by simp only [Nat.reducePow]; omega, fun _ => rfl, by decide⟩
    rw [if_neg h2] at hd
    have hne : c ≠ 128 := fun e => h2 (by rw [e]; rfl)
    by_cases h3 : c.toNat ≤ 183
    · rw [if_pos h3] at hd
      obtain ⟨e1, e2, hl⟩ := checked_success hd
      clear hd; rw [e1, e2]
      exact ⟨by omega, hl, fun e => absurd e hne, by omega⟩
    rw [if_neg h3] at hd
    by_cases h4 : c.toNat ≤ 191
    · rw [if_pos h4] at hd
      split at hd
      · obtain ⟨e1, e2, hl⟩ := checked_success hd
        clear hd; rw [e1, e2]
        exact ⟨by omega, hl, fun e => absurd e hne, bigEndian_lt8 (by simp; omega)⟩
      · cases hd
    rw [if_neg h4] at hd
    by_cases h5 : c.toNat ≤ 247
    · rw [if_pos h5] at hd
      obtain ⟨e1, e2, hl⟩ := checked_success hd
      clear hd; rw [e1, e2]
      exact ⟨by omega, hl, fun e => absurd e hne, by omega⟩
    rw [if_neg h5] at hd
    split at hd
    · obtain ⟨e1, e2, hl⟩ := checked_success hd
      clear hd; rw [e1, e2]
      exact ⟨by omega, hl, fun e => absurd e hne, bigEndian_lt8 (by simp; omega)⟩
    · cases hd

end ZesuExec.Fn.F3
