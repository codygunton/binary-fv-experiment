import ZesuExec.Fn.Stage

/-!
# `runDispatch`: words, register overrides, frame slots, byte lists

The same definitions and lemmas as `Fn/MergeInPlace/Cuts.lean`, `Bytes.lean`, `Lemmas.lean` and
`Spill.lean` (`w`, `ovL`, `match_ovL`, `FrameU64`, `byteList_shift`, `byteOf_byteList'`,
`mem_nowrite`), here so that `runDispatch` imports no module of another function
(programme plan S38.5).
-/

namespace ZesuExec.Fn.Interp
open ZesuExec ZesuExec.Sym ZesuExec.Machine

/-- `n` as a word. -/
abbrev w (n : Nat) : Word := BitVec.ofNat 64 n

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

/-- The 8 bytes at `f + off` are those of `v`. -/
def FrameU64 (mh : Machine) (f : Word) (off : Nat) (v : Word) : Prop :=
  ∀ t < 8, mh.mem (f + w (off + t)) = some (byteOf v t)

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

theorem byteList_getElem' (f : Nat → Byte) : ∀ (k n u : Nat) (h : u < (byteList f k n).length),
    (byteList f k n)[u] = f (k + u)
  | k, 0, u, h => by simp [byteList] at h
  | k, n + 1, 0, _ => by simp [byteList]
  | k, n + 1, u + 1, h => by
    simp only [byteList, List.getElem_cons_succ]
    rw [byteList_getElem' f (k + 1) n u (by simp only [byteList, List.length_cons] at h; omega)]
    congr 1; omega

theorem byteOf_byteList' {f : Nat → Byte} {k n u : Nat} (hn : n ≤ 8) (hu : u < n) :
    byteOf (ofBytesLE (byteList f k n)) u = f (k + u) := by
  rw [byteOf_ofBytesLE _ (by rw [byteList_length]; exact hn) u (by rw [byteList_length]; exact hu),
    byteList_getElem']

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

end ZesuExec.Fn.Interp
