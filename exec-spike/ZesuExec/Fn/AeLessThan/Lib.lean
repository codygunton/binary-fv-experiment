import ZesuExec.Fn.AeLessThan.Spec
import ZesuExec.Sym.SmartLemmas

/-!
# `buildAccessedEntries…lt`: the shared lemmas its proof uses

The lemmas this proof took from the `mergeInPlace` family's proof modules (`Fn/MergeInPlace/Cuts`,
`Win`, `Steps`, `Lemmas`, `Spill`), restated here with the same statements and proofs, since a
converted function imports no proof module of another function (programme plan S38.4 step 5):

* register overrides from a list `ovL`, `match_ovL`; kept registers `keepsB`, `keeps_of`, `reg_at`;
* frame slots: `FrameU64`, `init_entry` (a slot load), `slotB`/`slot_of` (a slot written);
* a leaf that writes nothing: `inW_entry`, `mem_nowrite`;
* the byte comparison: `lex_step`, `lex_prefix`, `init1_eval`, `byte_word_eq`, `byte_word_ult`.
-/

namespace ZesuExec.Fn.AeLessThan
open ZesuExec ZesuExec.Fn ZesuExec.Sym ZesuExec.Vc ZesuExec.Machine
open ZesuExec.Fn.MergeInPlace (lexLt)

/-! ## Registers -/

/-- Register overrides from a list. -/
def ovL (l : List (Nat × Sym)) (i : Nat) : Option Sym := (l.find? (·.1 == i)).map (·.2)

theorem ovL_mem {l : List (Nat × Sym)} {i : Nat} {s : Sym} (h : ovL l i = some s) : (i, s) ∈ l := by
  unfold ovL at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.find?_some hp
  have h2 := List.mem_of_find?_eq_some hp
  simp only [beq_iff_eq] at h1
  rw [← h1]; exact h2

theorem match_ovL {m : Machine} {regs : List (Word × Nat)} {l : List (Nat × Sym)}
    {rs : List Region} {ks : List Write}
    (hov : ∀ p ∈ l, p.2.eval (entryEnv m regs) = m.reg (Fin.ofNat 32 p.1))
    (hpres : ∀ r j, r < rs.length → j < (entryEnv m regs).size r →
      (m.mem ((entryEnv m regs).base r + BitVec.ofNat 64 j)).isSome)
    (hknown : ∀ k ∈ ks, ∀ t < k.n,
      (entryEnv m regs).byte0 k.r (k.off + t) = byteOf (k.v.eval (entryEnv m regs)) t) :
    Match (entryEnv m regs) (entryState (ovL l) rs ks) m :=
  entry_match (fun i _ s hs => by
    have := hov _ (ovL_mem hs)
    rw [this]; congr 1; apply Fin.ext; simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]) hpres hknown

/-- The registers of `l` that `S` leaves as their own variable. -/
def keepsB (S : SState) (l : List Nat) : Bool := l.all fun i => decide (i < 32) && S.reg i == .var i

theorem keeps_of {env : Env} {S : SState} {mh m' : Machine} (hm : Match env S m')
    (hv : ∀ i < 32, env.vars i = mh.reg (Fin.ofNat 32 i)) {l : List Nat}
    (h : keepsB S l = true) : ∀ i ∈ l, m'.reg (Fin.ofNat 32 i) = mh.reg (Fin.ofNat 32 i) := by
  intro i hi
  have := List.all_eq_true.mp h i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  rw [← hm.regs (Fin.ofNat 32 i)]
  simp only [Fin.ofNat, Nat.mod_eq_of_lt this.1, this.2, Sym.eval_var]
  have := hv i this.1
  simp only [Fin.ofNat, Nat.mod_eq_of_lt (show i < 32 from by omega)] at this
  exact this

/-- A register of a leaf's machine as its symbolic value, with a literal index. -/
theorem reg_at {env : Env} {S : SState} {m' : Machine} (hm : Match env S m') (r : Nat)
    (hr : r < 32 := by decide) : m'.reg (Fin.ofNat 32 r) = (S.reg r).eval env := by
  rw [← hm.regs (Fin.ofNat 32 r)]; simp [Fin.ofNat, Nat.mod_eq_of_lt hr]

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

/-! ## A leaf that writes nothing -/

theorem inW_entry {mh : Machine} {regs : List (Word × Nat)} {ov : Nat → Option Sym}
    {rs : List Region} {ks : List Write} {a : Word}
    (h : InWritable (entryEnv mh regs) (entryState ov rs ks) a) :
    ∃ k R j, rs[k]? = some R ∧ R.writable = true ∧ j < (regs.getD k (0, 0)).2 ∧
      a = (regs.getD k (0, 0)).1 + w j := by
  obtain ⟨k, R, j, hR, hw, hj, rfl⟩ := h
  exact ⟨k, R, j, by simpa [entryState] using hR, hw, by simpa [Env.size, entryEnv] using hj,
    by simp [Env.base, entryEnv]⟩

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

/-! ## The byte comparison -/

/-- One byte of `std.mem.lessThan` on two suffixes. -/
theorem lex_step (f g : Nat → Byte) (k n : Nat) :
    lexLt ((List.range' k (n + 1)).map f) ((List.range' k (n + 1)).map g) =
      if f k = g k then lexLt ((List.range' (k + 1) n).map f) ((List.range' (k + 1) n).map g)
      else decide ((f k).toNat < (g k).toNat) := by
  simp only [List.range'_succ, List.map_cons, lexLt]

theorem lex_prefix (f g : Nat → Byte) : ∀ k n, (∀ j < k, f j = g j) → k ≤ n →
    lexLt ((List.range' 0 n).map f) ((List.range' 0 n).map g) =
      lexLt ((List.range' k (n - k)).map f) ((List.range' k (n - k)).map g)
  | 0, n, _, _ => by simp
  | k + 1, n, hp, hk => by
    rw [lex_prefix f g k n (fun j hj => hp j (by omega)) (by omega),
      show n - k = (n - (k + 1)) + 1 by omega, lex_step, if_pos (hp k (by omega))]

theorem init1_eval (env : Env) (r off : Nat) :
    (Sym.init r off 1).eval env = w (env.byte0 r off).toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [Sym.eval, byteList, ofBytesLE]

theorem byte_word_eq {a b : Byte} : w a.toNat = w b.toNat ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    apply BitVec.eq_of_toNat_eq
    have := a.isLt; have := b.isLt
    omega
  · rintro rfl; rfl

theorem byte_word_ult {a b : Byte} : (w a.toNat).ult (w b.toNat) = decide (a.toNat < b.toNat) := by
  have := a.isLt; have := b.isLt
  simp only [BitVec.ult, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

end ZesuExec.Fn.AeLessThan
