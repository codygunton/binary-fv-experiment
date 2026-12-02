import ZesuExec.Fn.Alloc.FreeF.Spec
import ZesuExec.Sym.Sound
import ZesuExec.Sym.Tactic

/-!
# Lemmas for `alt_fl_alloc.free`

`free`'s own copies (programme plan S38.5: a function's lemmas are its own; it imports only
another function's `Spec.lean`) of the generic facts its plan shares with `alloc`'s
(`Fn/Alloc/Lemmas.lean`, `AllocVc.lean`, `AllocCuts.lean`, `Runs.lean`): the ghost state `Sig`,
the cut environments `envOf`, the regions `wordR`, `frameR`; words read at constant offsets
(`rd_cst`), bytes a run leaves alone (`written_only`), presence (`pres_of`, `present_lit`);
region placement (`regionOk_word`, `regionOk_frame`, `disjoint_of_avoid`, `frame_avoid`).
-/

namespace ZesuExec.Fn.Alloc.FreeF
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Fn.Alloc

/-- The plan's ghost state: the live list and the entry machine. -/
structure Sig where
  L : List (Word × Nat)
  m : Machine

/-- An 8-byte word (`free_lists[class]`, or the first word of a free block). -/
def wordR : Region := ⟨some 8, 1, true⟩
/-- The 16-byte frame below `sp`. -/
def frameR : Region := ⟨some 16, 16, true⟩

def envOf (sh : Machine → Shape) (_ : Sig) (m : Machine) : Env := entryEnv m ((sh m).map (·.1))

theorem envOf_var (sh : Machine → Shape) (g : Sig) (m : Machine) (i : Fin 32) :
    (envOf sh g m).vars i.val = m.reg i := by
  simp [envOf, entryEnv]

theorem wf_regions {env : Env} {S S' : SState} (h : Env.WF env S) (hr : S'.regions = S.regions) :
    Env.WF env S' where
  len := hr ▸ h.len
  disjoint := h.disjoint
  size r R s hR := h.size r R s (hr ▸ hR)
  align r R hR := h.align r R (hr ▸ hR)
  range r R hR := h.range r R (hr ▸ hR)

/-- The word at a constant offset of a region. -/
theorem rd_cst {env : Env} {S : SState} {m : Machine} (hwf : Env.WF env S) (hm : Match env S m)
    {r off : Nat} {R : Region} (hR : S.regions[r]? = some R) (hb : off + 8 ≤ env.size r) :
    rd m ((env.base r).toNat + off) = some ((readConst S r off 8).eval env) := by
  unfold rd
  rw [ofNat_toNat_add]
  exact load_cst hwf hm hR hb

/-- A run from a state without writes changes only the bytes it wrote. -/
theorem written_only {env : Env} {S S' : SState} {m m' : Machine} (hm : Match env S m)
    (hS : S.mem = []) (hm' : Match env S' m') (hr : S'.regions = S.regions)
    (hso : SameOutside (InWritable env S) m m') :
    SameOutside (fun a => ∃ w ∈ S'.mem, ∃ j, w.off ≤ j ∧ j < w.off + w.n ∧
      a = env.base w.r + BitVec.ofNat 64 j) m m' := by
  intro a ha
  by_cases hw : InWritable env S a
  · obtain ⟨r, R, j, hR, -, hj, rfl⟩ := hw
    have hlt : r < S.regions.length := (List.getElem?_eq_some_iff.mp hR).1
    rw [hm'.mem r j (hr ▸ hlt) hj, hm.mem r j hlt hj, hS]
    congr 1
    unfold memByte
    rw [List.find?_eq_none.mpr]
    · rfl
    · intro w hwm hc
      simp only [Write.covers, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      exact ha ⟨w, hwm, j, hc.1.2, hc.2, by rw [hc.1.1]⟩
  · exact hso a hw

theorem pres_of {env : Env} {S S' : SState} {m m' : Machine} (hm' : Match env S' m')
    (hr : S'.regions = S.regions) (hso : SameOutside (InWritable env S) m m') :
    ∀ a, (m.mem a).isSome → (m'.mem a).isSome := by
  intro a ha
  by_cases hw : InWritable env S a
  · obtain ⟨r, R, j, hR, -, hj, rfl⟩ := hw
    rw [hm'.mem r j (hr ▸ (List.getElem?_eq_some_iff.mp hR).1) hj]; rfl
  · rw [hso a hw]; exact ha

/-- Two ranges with no common address are disjoint. -/
theorem disjoint_of_avoid {b1 b2 : Word} {n1 n2 : Nat} (hn1 : 0 < n1) (hn2 : 0 < n2)
    (h : ∀ a, InRange b1 n1 a → ¬ InRange b2 n2 a) :
    Fn.Disjoint (b1, n1) (b2, n2) := by
  unfold Fn.Disjoint
  simp only
  refine Classical.byContradiction fun hc => ?_
  simp only [not_or, Nat.not_le] at hc
  by_cases hle : b1.toNat ≤ b2.toNat
  · exact h b2 ⟨hle, by omega⟩ ⟨Nat.le_refl _, by omega⟩
  · exact h b1 ⟨Nat.le_refl _, by omega⟩ ⟨by omega, by omega⟩

theorem rd_present {m : Machine} {a : Nat} {v : Word} (h : rd m a = some v) (ha : a < 2 ^ 64) :
    ∀ t < 8, (m.mem (BitVec.ofNat 64 (a + t))).isSome := by
  unfold rd Machine.load at h
  split at h
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at h
    exact readBytes_isSome_get (by cases hr : readBytes m.mem a 8 <;> simp_all)
  · simp at h

theorem toNat_ofNat_lt {k : Nat} (h : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem inRange_lit {b n : Nat} {a : Word} (hb : b + n < 2 ^ 64)
    (h : InRange (BitVec.ofNat 64 b) n a) : ∃ t < n, a = BitVec.ofNat 64 (b + t) := by
  unfold InRange at h
  rw [toNat_ofNat_lt (by omega)] at h
  exact ⟨a.toNat - b, by omega, by
    apply BitVec.eq_of_toNat_eq; rw [toNat_ofNat_lt (by omega)]; omega⟩

theorem notOne : BitVec.ofNat 64 18446744073709551614 = ~~~(1 : Word) := by decide

theorem rd_mem {m m' : Machine} (h : m'.mem = m.mem) (a : Nat) : rd m' a = rd m a := by
  unfold rd Machine.load; rw [h]

theorem reg_var {env : Env} {S : SState} {m' : Machine} (hm : Match env S m') (i : Fin 32)
    (h : S.reg i.val = .var i.val) : m'.reg i = env.vars i.val := by
  rw [← hm.regs i, h]; rfl

theorem ofNat_add_nat {b j : Nat} : BitVec.ofNat 64 (b + j) = BitVec.ofNat 64 b + BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

/-! ## The arena and the regions -/

theorem heap_present {L : List (Word × Nat)} {m : Machine} (h : Heap L m) {a : Word}
    (ha : Arena a) : (m.mem a).isSome := by
  obtain ⟨st, hd, -⟩ := h; exact hd.present a ha

theorem arena_ofNat {x : Nat} (h : (flBase ≤ x ∧ x < flBase + 176) ∨ (posAddr ≤ x ∧ x < heapTop)) :
    Arena (BitVec.ofNat 64 x) := by
  unfold Arena; rw [toNat_ofNat_lt (by unfold flBase heapTop at h; omega)]; exact h

/-- Bytes of an arena range given by a literal base. -/
theorem present_lit {L : List (Word × Nat)} {m : Machine} (h : Heap L m) {b n j : Nat}
    (hj : j < n) (hr : (flBase ≤ b ∧ b + n ≤ flBase + 176) ∨ (posAddr ≤ b ∧ b + n ≤ heapTop)) :
    (m.mem (BitVec.ofNat 64 b + BitVec.ofNat 64 j)).isSome := by
  rw [← ofNat_add_ofNat_nat]
  exact heap_present h (arena_ofNat (by omega))
where
  ofNat_add_ofNat_nat : BitVec.ofNat 64 (b + j) = BitVec.ofNat 64 b + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

theorem regionOk_word {b : Word} (hlo : Layout.ramLo ≤ b.toNat) (hhi : b.toNat + 8 ≤ Layout.ramHi) :
    RegionOk ((b, 8), wordR) := by
  refine ⟨by simp [wordR], by simp [wordR, Nat.mod_one], ?_⟩
  simp [wordR, writable, inRange]; omega

theorem sp16 {m : Machine} (h : StackOk m 16) : (m.reg 2 - 16).toNat = (m.reg 2).toNat - 16 := by
  obtain ⟨-, hlo, -, -⟩ := h
  rw [BitVec.toNat_sub]; unfold Layout.ramLo at hlo; simp; omega

theorem regionOk_frame {m : Machine} (h : StackOk m 16) : RegionOk ((m.reg 2 - 16, 16), frameR) := by
  have hs := sp16 h
  obtain ⟨hal, hlo, hhi, -⟩ := h
  refine ⟨by simp [frameR], by simp [frameR]; omega, ?_⟩
  simp [frameR, writable, inRange]; unfold Layout.ramLo Layout.ramHi at *; omega

/-- An arena word outside the live blocks avoids the callee frame. -/
theorem frame_avoid {L : List (Word × Nat)} {m : Machine} (hfr : CalleeFrameFree (Priv L) m)
    {b : Nat} (hb : b + 8 < 2 ^ 64) (hp : ∀ t < 8, Priv L (BitVec.ofNat 64 (b + t))) :
    ∀ a, InRange (BitVec.ofNat 64 b) 8 a → ¬ InRange (m.reg 2 - 16) 16 a := fun a ha hf => by
  obtain ⟨t, ht, rfl⟩ := inRange_lit hb ha
  exact hfr _ hf (hp t ht)

end ZesuExec.Fn.Alloc.FreeF
