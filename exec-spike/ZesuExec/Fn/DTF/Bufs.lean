import ZesuExec.Fn.DTF.Fields

/-!
# DTF result buffers: what keeps a buffer row (programme plan S7, stage B)

A buffer row (`BufVal.At`) states bytes inside the blocks `Xo`; it survives every step that leaves
those blocks' bytes alone (`bufAt_keep`, `XoKept`) and a larger `Xo` (`bufAt_mono`). The pending
copy `cp` of a `memcpy` call site becomes `data` at its return (`BufVal.ret`).
-/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

variable {img : Image}

def BufVal.isCp : BufVal → Bool
  | .cp _ => true
  | _ => false

/-- The row a return site reads off its call site's row: the pending copy is made. -/
def BufVal.ret : BufVal → BufVal
  | .cp k => .data k
  | v => v

theorem inBlocks_mono {X X' : List (Word × Nat)} (h : ∀ b ∈ X, b ∈ X') {x : Word} {n : Nat}
    (hb : InBlocks X x n) : InBlocks X' x n :=
  let ⟨b, hb, hc⟩ := hb
  ⟨b, h b hb, hc⟩

theorem inBlocks_le {X : List (Word × Nat)} {x : Word} {n n' : Nat} (hb : InBlocks X x n)
    (hle : n' ≤ n) : InBlocks X x n' :=
  let ⟨b, hb, hc⟩ := hb
  ⟨b, hb, fun j hj => hc j (by omega)⟩

/-- Bytes at `a + off` inside a stretch `[a, a + N)` of one of the blocks keep their values. -/
theorem bytesAt_keep_off {Xo : List (Word × Nat)} {m m' : Machine} (hk : XoKept Xo m m')
    {a : Word} {N off : Nat} (hb : InBlocks Xo a N) {bs : List Byte} (hle : off + bs.length ≤ N)
    (h : BytesAt m (a + BitVec.ofNat 64 off) bs) : BytesAt m' (a + BitVec.ofNat 64 off) bs := by
  intro j hj
  obtain ⟨b, hbX, hc⟩ := hb
  have e : a + BitVec.ofNat 64 off + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (off + j) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [e, hk b hbX _ (hc _ (by omega)), ← e]
  exact h j hj

theorem bytesIn_keep {Xo : List (Word × Nat)} {m m' : Machine} (hk : XoKept Xo m m') {x : Word}
    {bs : List Byte} (h : BytesIn Xo m x bs) : BytesIn Xo m' x bs := by
  refine ⟨h.1, ?_⟩
  have := bytesAt_keep_off hk h.1 (off := 0) (bs := bs) (by omega)
  simpa using this (by simpa using h.2)

theorem bytesIn_mono {X X' : List (Word × Nat)} (hX : ∀ b ∈ X, b ∈ X') {m : Machine} {x : Word}
    {bs : List Byte} (h : BytesIn X m x bs) : BytesIn X' m x bs :=
  ⟨inBlocks_mono hX h.1, h.2⟩

theorem leBytes_length' (n v : Nat) : (leBytes n v).length = n := by simp [leBytes]

theorem authIn_keep {Xo : List (Word × Nat)} {m m' : Machine} (hk : XoKept Xo m m') {a : Word}
    {t : Auth} (h : AuthIn Xo m a t) : AuthIn Xo m' a t := by
  obtain ⟨⟨h0, h1, h2, h3, h4, h5⟩, hb, hl⟩ := h
  have k : ∀ (off : Nat) (bs : List Byte), off + bs.length ≤ 0x90 →
      BytesAt m (a + BitVec.ofNat 64 off) bs → BytesAt m' (a + BitVec.ofNat 64 off) bs :=
    fun off bs hle h => bytesAt_keep_off hk hb hle h
  refine ⟨⟨?_, k 0x20 _ (by simp [leBytes_length']) h1, k 0x40 _ (by simp [leBytes_length']) h2,
    k 0x60 _ (by simp [leBytes_length']) h3, k 0x68 _ (by simp [leBytes_length']) h4,
    k 0x70 _ (by omega) h5⟩, hb, hl⟩
  have := k 0 (leBytes 32 t.chainId) (by simp [leBytes_length']) (by simpa using h0)
  simpa using this

theorem authIn_mono {X X' : List (Word × Nat)} (hX : ∀ b ∈ X, b ∈ X') {m : Machine} {a : Word}
    {t : Auth} (h : AuthIn X m a t) : AuthIn X' m a t :=
  ⟨h.1, inBlocks_mono hX h.2.1, h.2.2⟩

/-- A buffer row survives a step that keeps the bytes of the blocks `Xo`. -/
theorem bufAt_keep {σ : Sig} {m m' : Machine} {Xo : List (Word × Nat)} (hk : XoKept Xo m m')
    {x n : Word} {v : BufVal} (hv : v.isCp = false) (h : v.At σ m Xo x n) : v.At σ m' Xo x n := by
  cases v with
  | data k =>
    intro c hs hf l hh p hd hp
    obtain ⟨hn, hb⟩ := h c hs hf l hh p hd hp
    exact ⟨hn, bytesIn_keep hk hb⟩
  | al k =>
    intro c hs es n' hc
    obtain ⟨hn, is, hl, hb, hy⟩ := h c hs es n' hc
    refine ⟨hn, is, hl, fun hne => bytesIn_keep hk (hb hne), fun y hy' => ?_⟩
    obtain ⟨hp, hk'⟩ := hy y hy'
    exact ⟨hp, fun hne => ⟨(hk' hne).1, bytesIn_keep hk (hk' hne).2⟩⟩
  | hashes k =>
    intro c hs hh p hd hs' hw
    obtain ⟨hn, hb⟩ := h c hs hh p hd hs' hw
    exact ⟨hn, fun hne => bytesIn_keep hk (hb hne)⟩
  | auths k =>
    intro c hs hh p hd ts hw
    obtain ⟨hn, hb, ha⟩ := h c hs hh p hd ts hw
    exact ⟨hn, hb, fun i hi => authIn_keep hk (ha i hi)⟩
  | cp k => simp [BufVal.isCp] at hv

/-- A buffer row holds for a larger set of blocks. -/
theorem bufAt_mono {σ : Sig} {m : Machine} {X X' : List (Word × Nat)} (hX : ∀ b ∈ X, b ∈ X')
    {x n : Word} {v : BufVal} (h : v.At σ m X x n) : v.At σ m X' x n := by
  cases v with
  | data k =>
    intro c hs hf l hh p hd hp
    obtain ⟨hn, hb⟩ := h c hs hf l hh p hd hp
    exact ⟨hn, bytesIn_mono hX hb⟩
  | al k =>
    intro c hs es n' hc
    obtain ⟨hn, is, hl, hb, hy⟩ := h c hs es n' hc
    refine ⟨hn, is, hl, fun hne => bytesIn_mono hX (hb hne), fun y hy' => ?_⟩
    obtain ⟨hp, hk'⟩ := hy y hy'
    exact ⟨hp, fun hne => ⟨inBlocks_mono hX (hk' hne).1, bytesIn_mono hX (hk' hne).2⟩⟩
  | hashes k =>
    intro c hs hh p hd hs' hw
    obtain ⟨hn, hb⟩ := h c hs hh p hd hs' hw
    exact ⟨hn, fun hne => bytesIn_mono hX (hb hne)⟩
  | auths k =>
    intro c hs hh p hd ts hw
    obtain ⟨hn, hb, ha⟩ := h c hs hh p hd ts hw
    exact ⟨hn, fun hne => inBlocks_mono hX (hb hne), fun i hi => authIn_mono hX (ha i hi)⟩
  | cp k => exact h

/-- `Live` does not depend on the order of DTF's blocks. -/
theorem live_perm {σ : Sig} {m : Machine} {L X X' : List (Word × Nat)} (h : Live σ m L X)
    (hp : X.Perm X') : Live σ m L X' :=
  ⟨h.1, h.2.1.trans (hp.append_left _), fun b hb => h.2.2 b (hp.symm.subset hb)⟩

end ZesuExec.Fn.DTF
