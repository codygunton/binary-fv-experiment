import ZesuExec.Fn.MemSwap.C9080.Spec
import ZesuExec.Fn.Stage

/-!
# `mem.swap__anon_9080`: the shared lemmas its proof uses

The lemmas this proof took from the `mergeInPlace` family's proof modules (`Fn/MergeInPlace/Cuts`,
`Bytes`, `Steps`, `Lemmas`), restated here with the same statements and proofs, since a converted
function imports no proof module of another function (programme plan S38.4 step 5):

* register overrides from a list `ovL`, `match_ovL`; kept registers `keepsB`, `keeps_of`, `reg_at`;
* where a leaf's memory bytes come from: `srcB`, `memSrc`, `memSrc_sound`, `mem_of_src`;
* the writable bytes of an entry state: `inW_entry`.
-/

namespace ZesuExec.Fn.MemSwap.C9080
open ZesuExec ZesuExec.Fn ZesuExec.Sym ZesuExec.Vc ZesuExec.Machine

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

/-! ## Where a leaf's memory bytes come from -/

/-- Byte `t` of `v`'s value as a byte of a region's initial memory, read off the form. -/
def srcB : Sym → Nat → Option (Nat × Nat)
  | .init r off n, t => if t < n ∧ n ≤ 8 then some (r, off + t) else none
  | .sext bits a, t => if (bits = 32 ∧ t < 4) ∨ (bits = 16 ∧ t < 2) then srcB a t else none
  | .bytes a k n, t => if t < n ∧ n ≤ 8 ∧ k + t < 8 then srcB a (k + t) else none
  | _, _ => none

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

theorem byteOf_sext (x : Word) {bits u : Nat} (hb : bits = 32 ∧ u < 4 ∨ bits = 16 ∧ u < 2) :
    byteOf ((x.setWidth bits).signExtend 64) u = byteOf x u := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb'
  simp only [byteOf, BitVec.getLsbD_extractLsb', hb', decide_true, Bool.true_and,
    BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
  rcases hb with ⟨rfl, hu⟩ | ⟨rfl, hu⟩
  · simp [show 8 * u + b < 32 by omega, show 8 * u + b < 64 by omega]
  · simp [show 8 * u + b < 16 by omega, show 8 * u + b < 64 by omega]

theorem srcB_sound (env : Env) : ∀ {v : Sym} {t r o : Nat}, srcB v t = some (r, o) →
    t < 8 ∧ byteOf (v.eval env) t = env.byte0 r o
  | .init r' off n, t, r, o, h => by
    simp only [srcB] at h
    split at h
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by omega, by simp only [Sym.eval]; rw [byteOf_byteList' hc.2 hc.1]⟩
    · cases h
  | .sext bits a, t, r, o, h => by
    simp only [srcB] at h
    split at h
    · next hc =>
      obtain ⟨ht, he⟩ := srcB_sound env h
      exact ⟨ht, by simp only [Sym.eval]; rw [byteOf_sext _ hc, he]⟩
    · cases h
  | .bytes a k n, t, r, o, h => by
    simp only [srcB] at h
    split at h
    · next hc =>
      obtain ⟨-, he⟩ := srcB_sound env h
      refine ⟨by omega, ?_⟩
      simp only [Sym.eval]
      rw [byteOf_byteList' hc.2.1 hc.1, he]
    · cases h
  | .lit _, _, _, _, h => by simp [srcB] at h
  | .var _, _, _, _, h => by simp [srcB] at h
  | .ptr _ _, _, _, _, h => by simp [srcB] at h
  | .initx _ _ _ _ _, _, _, _, h => by simp [srcB] at h
  | .bin _ _ _, _, _, _, h => by simp [srcB] at h
  | .cat _ _ _, _, _, _, h => by simp [srcB] at h

/-- The initial byte at offset `j` of region `r` after the writes `ws`. -/
def memSrc (ws : List Write) (r j : Nat) : Option (Nat × Nat) :=
  match ws.find? (·.covers r j) with
  | some w => srcB w.v (j - w.off)
  | none => some (r, j)

theorem memSrc_sound {env : Env} {ws : List Write} {r j r' o : Nat} (h : memSrc ws r j = some (r', o)) :
    memByte env ws r j = env.byte0 r' o := by
  unfold memSrc at h; unfold memByte
  split at h
  · next w hw => rw [hw]; exact (srcB_sound env h).2
  · next hw =>
    rw [hw]; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl

theorem mem_of_src {env : Env} {S : SState} {m' : Machine} (hm : Match env S m') {k j k' o : Nat}
    (hk : k < S.regions.length) (hj : j < env.size k) (h : memSrc S.mem k j = some (k', o)) :
    m'.mem (env.base k + w j) = some (env.byte0 k' o) := by
  rw [hm.mem k j hk hj, memSrc_sound h]

/-! ## The writable bytes of an entry state -/

theorem inW_entry {mh : Machine} {regs : List (Word × Nat)} {ov : Nat → Option Sym}
    {rs : List Region} {ks : List Write} {a : Word}
    (h : InWritable (entryEnv mh regs) (entryState ov rs ks) a) :
    ∃ k R j, rs[k]? = some R ∧ R.writable = true ∧ j < (regs.getD k (0, 0)).2 ∧
      a = (regs.getD k (0, 0)).1 + w j := by
  obtain ⟨k, R, j, hR, hw, hj, rfl⟩ := h
  exact ⟨k, R, j, by simpa [entryState] using hR, hw, by simpa [Env.size, entryEnv] using hj,
    by simp [Env.base, entryEnv]⟩

end ZesuExec.Fn.MemSwap.C9080
