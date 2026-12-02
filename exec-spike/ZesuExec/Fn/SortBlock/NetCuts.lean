import ZesuExec.Fn.SortBlock.Cuts
import ZesuExec.Fn.SortBlock.Net
import ZesuExec.Fn.SortBlock.Iter
import ZesuExec.Fn.SortBlock.Slots

/-!
# `std.sort.block.block` copies: cut states of the sorting-network loop (programme plan S28)

The network loop of `block` (`std/sort/block.zig`, groups of 4–8 items) keeps live values in frame
slots and swaps two elements `x < y` of a range byte by byte. Its cut states:

* `SF c`: the frame only (`sp` = `.ptr 0 0`, `s0` = `.ptr 0 fs`); after a comparator call, at the
  loop head and at the range's end.
* `SWd c r off dd`: an element-pair swap loop whose two elements are `dd` elements apart: region 0
  the `E·dd + 1` bytes from the first byte exchanged (register `r` is its base plus `off`),
  region 1 the frame.
* `ST c`: the frame and the 8-byte jump-table word at `a0` (the `switch` on the range length).

Items: `xchB a b k G` (elements `a`, `b` with their first `k` bytes exchanged), `netG d n σ G`
(the range `[d, d+n)` permuted by `σ`, the original index at each position, as `runNet` computes
it). The loop invariant `LoopInv` (after `k` ranges: each range sorted, a permutation of the
entry's; the items from `decAt k` on the entry's).

Step lemmas: `stepF` (a run that writes the frame only, not the saved slots), `stepWd` (a run
from a swap loop: the pair's two bytes exchanged, the frame written outside the saved slots).
-/

namespace ZesuExec.Fn.SortBlock
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Machine
open ZesuExec.Fn.Rotate (SliceIs elem_lt addr_ne)

/-! ## States and environments -/

section
variable (c : Cfg)

/-- An element pair `dd` elements apart: `E·dd + 1` bytes from the first byte exchanged. -/
def pairRd (dd : Nat) : Region := ⟨some (c.E * dd + 1), 1, true⟩
/-- The jump-table word. -/
def wordR : Region := ⟨some 8, 1, false⟩

def SF : SState :=
  entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 c.fs) else none)
    [frameR c] []
def SWd (r off dd : Nat) : SState :=
  entryState (fun i => if i = r then some (.ptr 0 (off : Int)) else if i = 2 then some (.ptr 1 0)
    else if i = 8 then some (.ptr 1 c.fs) else none) [pairRd c dd, frameR c] []
def ST : SState :=
  entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 c.fs)
    else if i = 10 then some (.ptr 1 0) else none) [frameR c, wordR] []

def envF (m mh : Machine) : Env := entryEnv mh [(frame c m, c.fs)]
def envWd (r off dd : Nat) (m mh : Machine) : Env :=
  entryEnv mh [(mh.reg (Fin.ofNat 32 r) - w off, c.E * dd + 1), (frame c m, c.fs)]
def envT (m mh : Machine) : Env := entryEnv mh [(frame c m, c.fs), (mh.reg 10, 8)]

/-- The frame offsets of the saved registers' slots. -/
def savedOffs : List Nat := c.saved.flatMap fun s => (List.range 8).map (s.1 + ·)

/-- The swap's two stores, `dd` elements apart: the first byte gets the last and back. -/
def swapWd (dd : Nat) : List Write := [⟨0, c.E * dd, 1, .init 0 0 1⟩, ⟨0, 0, 1, .init 0 (c.E * dd) 1⟩]

end

/-! ## The items -/

/-- Elements `a` and `b` of `G` with their first `k` bytes exchanged. -/
def xchB (a b k : Nat) (G : Nat → Nat → Byte) : Nat → Nat → Byte :=
  fun e o => if o < k then (if e = a then G b o else if e = b then G a o else G e o) else G e o

/-- The range `[d, d+n)` of `G` with position `p` holding original element `d + σ p`. -/
def netG (d n : Nat) (σ : Nat → Nat) (G : Nat → Nat → Byte) : Nat → Nat → Byte :=
  fun e o => if d ≤ e ∧ e < d + n then G (d + σ (e - d)) o else G e o

theorem xchB_zero (a b : Nat) (G : Nat → Nat → Byte) : xchB a b 0 G = G := by
  funext e o; simp [xchB]

/-- A finished swap of positions `x < y` of the range: `σ` with `x`, `y` exchanged. -/
theorem xchB_netG {d n x y E : Nat} {σ : Nat → Nat} {G : Nat → Nat → Byte} (hx : x < n) (hy : y < n)
    (hxy : x ≠ y) {e o : Nat} (ho : o < E) :
    xchB (d + x) (d + y) E (netG d n σ G) e o = netG d n (xch x y σ) G e o := by
  simp only [xchB, netG, xch, if_pos ho]
  by_cases h1 : e = d + x
  · subst h1; simp [show d + x - d = x by omega, show d ≤ d + y ∧ d + y < d + n by omega,
      show d ≤ d + x ∧ d + x < d + n by omega, show d + y - d = y by omega]
  · by_cases h2 : e = d + y
    · subst h2
      simp [show d + y - d = y by omega, show d ≤ d + y ∧ d + y < d + n by omega,
        show d ≤ d + x ∧ d + x < d + n by omega, show d + x - d = x by omega, Ne.symm hxy]
    · rw [if_neg h1, if_neg h2]
      by_cases hr : d ≤ e ∧ e < d + n
      · rw [if_pos hr, if_pos hr, if_neg (by omega), if_neg (by omega)]
      · rw [if_neg hr, if_neg hr]

theorem netG_id (d n : Nat) (G : Nat → Nat → Byte) : netG d n id G = G := by
  funext e o; simp only [netG, id]; split
  · congr 1; omega
  · rfl

theorem row_netG {d n p E : Nat} (σ : Nat → Nat) (G : Nat → Nat → Byte) (hp : p < n) :
    row E (netG d n σ G) (d + p) = row E G (d + σ p) := by
  unfold row; congr 1; funext o
  simp only [netG, show d ≤ d + p ∧ d + p < d + n by omega, and_self, if_true,
    show d + p - d = p by omega]

/-! ## Facts from `Pre` about the frame -/

section
variable {c : Cfg} {m mh m' : Machine} {lS : SState}

theorem frame_regionOk (h : PreI c m) : RegionOk ((frame c m, c.fs), frameR c) := by
  have hfs := c.fs_le
  obtain ⟨hl, hf, hlo, hhi, hal⟩ := pre_stack h
  refine ⟨by simp [frameR], ?_, ?_⟩
  · show (frame c m).toNat % 16 = 0
    have := c.fs_align; omega
  · show Machine.writable (frame c m).toNat c.fs = true
    simp [Machine.writable, Machine.inRange]; unfold Layout.ramLo Layout.ramHi at *; omega

theorem frame_in_stack (h : PreI c m) {j : Nat} (hj : j < c.fs) :
    InRange (low c m) c.stack (frame c m + w j) := by
  have := c.fs_le
  rw [frame_eq_low h hj]; exact in_stack h (by omega)

/-- A saved slot byte is not written by a write list that keeps `savedOffs`. -/
theorem saved_mem (c : Cfg) {s : Nat × Nat} (hs : s ∈ c.saved) {t : Nat} (ht : t < 8) :
    s.1 + t ∈ savedOffs c := by
  simp only [savedOffs, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨s, hs, t, ht, rfl⟩

theorem savedOffs_lt (c : Cfg) : ∀ j ∈ savedOffs c, j < c.fs := by
  intro j hj
  simp only [savedOffs, List.mem_flatMap, List.mem_map, List.mem_range] at hj
  obtain ⟨s, hs, t, ht, rfl⟩ := hj
  have := c.saved_le s hs; omega

/-- `Common` after a run that changes memory only in the items and in frame bytes off the saved
slots. -/
theorem common_frame (h : PreI c m) (hc : Common c m mh)
    (hW : ∀ a, m'.mem a ≠ mh.mem a →
      (∃ j < c.fs, a = frame c m + w j ∧ j ∉ savedOffs c) ∨ InRange (ptr m) (c.E * len m) a)
    (hpres : ∀ j < c.fs, (m'.mem (frame c m + w j)).isSome)
    (h2 : m'.reg 2 = mh.reg 2) (h8 : m'.reg 8 = mh.reg 8) : Common c m m' := by
  obtain ⟨hro, h2', h8', hsv, hpr, hout, hsc⟩ := hc
  have hfs := c.fs_le
  have same : ∀ a, ¬ ((∃ j < c.fs, a = frame c m + w j ∧ j ∉ savedOffs c) ∨
      InRange (ptr m) (c.E * len m) a) → m'.mem a = mh.mem a :=
    fun a ha => Classical.byContradiction fun hne => ha (hW a hne)
  refine ⟨fun a b hb => ?_, h2.trans h2', h8.trans h8', fun s hs t ht => ?_, fun j hj => ?_,
    fun a ha => ?_, fun j hj => ?_⟩
  · rw [same _ (fun hx => rodata_not_writes h hb (by
      rcases hx with ⟨j, hj, he, _⟩ | hi
      · exact .inr (.inl (he ▸ frame_in_stack h hj))
      · exact .inl hi))]
    exact hro a b hb
  · have hle := c.saved_le s hs
    have hst : InRange (low c m) c.stack (frame c m + w (s.1 + t)) := frame_in_stack h (by omega)
    rw [same _ (fun hx => by
      rcases hx with ⟨j, hj, he, hn⟩ | hi
      · apply hn
        have := (frame_addr h (j := s.1 + t) (by omega)).symm.trans
          (congrArg BitVec.toNat he ▸ frame_addr h hj)
        have hj' : s.1 + t = j := by omega
        exact hj' ▸ saved_mem c hs ht
      · exact items_not_stack h hi hst)]
    exact hsv s hs t ht
  · by_cases hx : ∃ j' < c.fs, low c m + w j = frame c m + w j' ∧ j' ∉ savedOffs c
    · obtain ⟨j', hj', he, -⟩ := hx; rw [he]; exact hpres j' hj'
    · rw [same _ (fun hy => by
        rcases hy with hy | hi
        · exact hx hy
        · exact items_not_stack h hi (in_stack h hj))]
      exact hpr j hj
  · rw [same _ (fun hx => by
      rcases hx with ⟨j, hj, he, _⟩ | hi
      · exact ha (.inr (.inl (he ▸ frame_in_stack h hj)))
      · exact ha (.inl hi))]
    exact hout a ha
  · rw [same _ (fun hx => by
      rcases hx with ⟨j', hj', he, _⟩ | hi
      · exact stack_not_scratch h (he ▸ frame_in_stack h hj') (in_scratch hj)
      · exact items_not_scratch h hi (in_scratch hj))]
    exact hsc j hj

/-- The items are not in the frame. -/
theorem items_not_frame (h : PreI c m) {e o j : Nat} (he : e < len m) (ho : o < c.E) (hj : j < c.fs) :
    ptr m + w (c.E * e + o) ≠ frame c m + w j := fun hq =>
  items_not_stack h (in_items h he ho) (hq ▸ frame_in_stack h hj)

end

/-! ## Writes that keep offsets -/

/-- No write of `ws` covers offset `j` of region `r`, for each `j ∈ js`. -/
def noCover (ws : List Write) (r : Nat) (js : List Nat) : Bool :=
  js.all fun j => ws.all fun x => !x.covers r j

theorem memByte_noCover {env : Env} {ws : List Write} {r : Nat} {js : List Nat}
    (h : noCover ws r js = true) {j : Nat} (hj : j ∈ js) : memByte env ws r j = env.byte0 r j := by
  have := List.all_eq_true.mp h j hj
  unfold memByte
  rw [List.find?_eq_none.mpr fun x hx => by simpa using List.all_eq_true.mp this x hx]

/-! ## Cut facts -/

section
variable {c : Cfg} {m mh m' : Machine} {lS : SState}

theorem envF_vars (c : Cfg) (m mh : Machine) :
    ∀ i < 32, (envF c m mh).vars i = mh.reg (Fin.ofNat 32 i) := fun _ _ => rfl

theorem cutF_facts (h : PreI c m) (hc : Common c m mh) :
    Env.WF (envF c m mh) (SF c) ∧ Match (envF c m mh) (SF c) mh := by
  have hfs := c.fs_le
  obtain ⟨-, h2, h8, -, hpres, -⟩ := hc
  refine ⟨entry_wf (m := mh) [((frame c m, c.fs), frameR c)] (by
    simp only [List.mem_singleton]; rintro p rfl; exact frame_regionOk h) (by simp), ?_⟩
  refine entry_match (fun i _ s hs => ?_) (fun r j hr hj => ?_) (by simp)
  · by_cases e2 : i.val = 2
    · simp only [e2, if_true, Option.some.injEq] at hs; subst hs
      have : i = 2 := Fin.ext e2
      subst this
      simp [Sym.eval, entryEnv, Env.base, h2]
    · by_cases e8 : i.val = 8
      · simp only [e8, if_true, if_false, Option.some.injEq, show (8 : Nat) ≠ 2 by decide] at hs
        subst hs
        have : i = 8 := Fin.ext e8
        subst this
        simp only [Sym.eval_ptr, entryEnv, Env.base, List.getD_cons_zero]
        rw [show mh.reg 8 = m.reg 2 from h8]; unfold frame; exact ofInt_cancel _ _
      · simp [e2, e8] at hs
  · simp at hr; subst hr
    have hj' : j < c.fs := by simpa [entryEnv, Env.size] using hj
    simp only [entryEnv, Env.base, List.getD_cons_zero]
    rw [frame_eq_low h hj']; exact hpres _ (by omega)

theorem inW_F {a : Word} (h : InWritable (envF c m mh) (SF c) a) : ∃ j < c.fs, a = frame c m + w j := by
  obtain ⟨r, R, j, hR, -, hj, rfl⟩ := h
  have hr : r = 0 := by
    rcases Nat.lt_or_ge r 1 with hc | hc
    · omega
    · simp [SF, entryState, List.getElem?_eq_none (show [frameR c].length ≤ r by simp; omega)] at hR
  subst hr
  exact ⟨j, by simpa [envF, entryEnv, Env.size] using hj, by simp [envF, entryEnv, Env.base]⟩

/-- A run from `SF` that writes no saved slot: `Common` holds, every byte off the frame kept. -/
theorem stepF (h : PreI c m) (hc : Common c m mh) (hm : Match (envF c m mh) lS m')
    (hso : SameOutside (InWritable (envF c m mh) (SF c)) mh m') (hr : lS.regions.length = 1)
    (hkeep : noCover lS.mem 0 (savedOffs c) = true)
    (h2 : m'.reg 2 = mh.reg 2) (h8 : m'.reg 8 = mh.reg 8) :
    Common c m m' ∧ ∀ a, (∀ j < c.fs, a ≠ frame c m + w j) → m'.mem a = mh.mem a := by
  have hfs := c.fs_le
  have hpres := hc.2.2.2.2.1
  have hb : (envF c m mh).base 0 = frame c m := by simp [envF, entryEnv, Env.base]
  have hsz : ∀ j, j < c.fs → j < (envF c m mh).size 0 := fun j hj => by
    simpa [envF, entryEnv, Env.size] using hj
  have hkept : ∀ j ∈ savedOffs c, m'.mem (frame c m + w j) = mh.mem (frame c m + w j) := by
    intro j hj
    have hjl := savedOffs_lt c j hj
    have hmj := hm.mem 0 j (by omega) (hsz j hjl)
    rw [hb, memByte_noCover hkeep hj] at hmj
    rw [hmj]
    have := hpres (c.stack - c.fs + j) (by omega)
    rw [← frame_eq_low h hjl] at this
    obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp this
    simp [Env.byte0, envF, entryEnv, hb']
  have off : ∀ a, (∀ j < c.fs, a ≠ frame c m + w j) → m'.mem a = mh.mem a := fun a ha =>
    hso a fun hw => by obtain ⟨j, hj, rfl⟩ := inW_F hw; exact ha j hj rfl
  refine ⟨common_frame h hc (fun a hne => ?_) (fun j hj => ?_) h2 h8, off⟩
  · by_cases hw : InWritable (envF c m mh) (SF c) a
    · obtain ⟨j, hj, rfl⟩ := inW_F hw
      exact .inl ⟨j, hj, rfl, fun hs => hne (hkept j hs)⟩
    · exact absurd (hso a hw) hne
  · have hmj := hm.mem 0 j (by omega) (hsz j hj)
    rw [hb] at hmj; rw [hmj]; rfl

/-- The entry run to the loop head: the prologue's saved registers, after them frame writes `ex`
(region 0, off the saved slots); `Common` holds and the items are the entry's. -/
theorem entry_step_ex {ex : List Write} (h : PreI c m) (hm : Match (env0 c m) lS m')
    (hso : SameOutside (InWritable (env0 c m) (S0 c)) m m')
    (hw : lS.mem = ex ++ (c.saved.map fun s => (⟨0, s.1, 8, .var s.2⟩ : Write)).reverse)
    (hex0 : ex.all (fun x => x.r == 0) = true) (hex : noCover ex 0 (savedOffs c) = true)
    (hr : lS.regions.length = 2) (hsp : lS.reg 2 = .ptr 0 0) (hs0 : lS.reg 8 = .ptr 0 c.fs) :
    Common c m m' ∧ SliceIs c.E (len m) (ptr m) m' (G0 c m) := by
  have hfs := c.fs_le
  have hb0 : (env0 c m).base 0 = frame c m := by simp [env0, entryEnv, Env.base]
  have hb1 : (env0 c m).base 1 = ptr m := by simp [env0, entryEnv, Env.base]
  have hd : (c.saved.reverse).Pairwise (fun x y => x.1 + 8 ≤ y.1 ∨ y.1 + 8 ≤ x.1) :=
    List.pairwise_reverse.mpr (c.saved_disj.imp fun h => h.symm)
  have hw' : lS.mem = ex ++ c.saved.reverse.map fun s => (⟨0, s.1, 8, .var s.2⟩ : Write) := by
    rw [hw, List.map_reverse]
  refine ⟨⟨fun a b hb => ?_, ?_, ?_, fun s hs t ht => ?_, fun j hj => ?_, fun a ha => ?_,
    fun j hj => ?_⟩, ?_⟩
  · rw [hso _ (fun hw => rodata_not_writes h hb (inW_0_writes h hw))]; exact h.1 a b hb
  · rw [← hm.regs 2]; show Sym.eval _ (lS.reg 2) = _
    rw [hsp]; simp [Sym.eval, env0, entryEnv, Env.base]
  · rw [← hm.regs 8]; show Sym.eval _ (lS.reg 8) = _
    rw [hs0]
    simp only [Sym.eval_ptr, env0, entryEnv, Env.base, List.getD_cons_zero]
    exact ofInt_cancel _ _
  · have hle := c.saved_le s hs
    have hnone : ex.find? (·.covers 0 (s.1 + t)) = none := by
      rw [List.find?_eq_none]
      intro x hx
      have := List.all_eq_true.mp (List.all_eq_true.mp hex (s.1 + t) (saved_mem c hs ht)) x hx
      simpa using this
    rw [← hb0, hm.mem 0 (s.1 + t) (by omega) (by simp [env0, entryEnv, Env.size]; omega), hw']
    have e : memByte (env0 c m) (ex ++ c.saved.reverse.map fun s => (⟨0, s.1, 8, .var s.2⟩ : Write))
        0 (s.1 + t) = memByte (env0 c m) (c.saved.reverse.map fun s => (⟨0, s.1, 8, .var s.2⟩ : Write))
        0 (s.1 + t) := by
      unfold memByte; rw [List.find?_append, hnone, Option.none_or]
    rw [e, Rotate.memByte_slot _ _ _ hd (List.mem_reverse.mpr hs) ht]
    rfl
  · by_cases hw : InWritable (env0 c m) (S0 c) (low c m + w j)
    · exact inW_some hm (by simp [S0, entryState, hr]) hw
    · rw [hso _ hw]; exact entry_some h hj
  · exact hso a fun hw => ha (inW_0_writes h hw)
  · rw [hso _ fun hw => inW_0_not_scratch h hw (in_scratch hj)]; exact h.2.2.2.2.2.2.2.1.1 j hj
  · intro e he o ho
    have hq := elem_lt he ho
    rw [← hb1, hm.mem 1 (c.E * e + o) (by omega) (by simpa [env0, entryEnv, Env.size] using hq),
      memByte_none (fun x hx => by
        rw [hw'] at hx
        rcases List.mem_append.mp hx with hx | hx
        · have := List.all_eq_true.mp hex0 x hx; simp at this; omega
        · simp at hx; obtain ⟨s, t, -, rfl⟩ := hx; simp)]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h.2.2.2.2.2.1 _ hq)
    simp [Env.byte0, env0, entryEnv, G0, Rotate.bytesOf, hb]

end

/-! ## Swap loops -/

/-- One more byte of the exchange of elements `a`, `b`: `xchB a b k` to `xchB a b (k+1)`. -/
theorem slice_xchB_succ {E n a b k : Nat} {p : Word} {mh m' : Machine} {G : Nat → Nat → Byte}
    (hfit : p.toNat + E * n < 2 ^ 64) (hG : SliceIs E n p mh (xchB a b k G)) (ha : a < n) (hb : b < n)
    (hab : a ≠ b) (hk : k < E)
    (hw₁ : m'.mem (p + w (E * a + k)) = mh.mem (p + w (E * b + k)))
    (hw₂ : m'.mem (p + w (E * b + k)) = mh.mem (p + w (E * a + k)))
    (rest : ∀ e < n, ∀ o < E, ¬ (e = a ∧ o = k) → ¬ (e = b ∧ o = k) →
      m'.mem (p + w (E * e + o)) = mh.mem (p + w (E * e + o))) :
    SliceIs E n p m' (xchB a b (k + 1) G) := by
  intro e he o ho
  by_cases h1 : e = a ∧ o = k
  · obtain ⟨rfl, rfl⟩ := h1
    rw [hw₁, hG b hb o ho]; simp [xchB, Ne.symm hab]
  · by_cases h2 : e = b ∧ o = k
    · obtain ⟨rfl, rfl⟩ := h2
      rw [hw₂, hG a ha o ho]; simp [xchB, hab, Ne.symm hab]
    · rw [rest e he o ho h1 h2, hG e he o ho]
      simp only [xchB]
      by_cases hok : o = k
      · subst hok
        have hea : e ≠ a := fun h => h1 ⟨h, rfl⟩
        have heb : e ≠ b := fun h => h2 ⟨h, rfl⟩
        simp [hea, heb]
      · by_cases hlt : o < k
        · simp [hlt, show o < k + 1 by omega]
        · simp [hlt, show ¬ o < k + 1 by omega]

/-- The newest write covering an offset of region `r` is among the writes to region `r`. -/
theorem memByte_filter (env : Env) (ws : List Write) (r j : Nat) :
    memByte env ws r j = memByte env (ws.filter fun x => x.r == r) r j := by
  unfold memByte
  congr 1
  induction ws with
  | nil => rfl
  | cons x ws ih =>
    by_cases hx : x.r = r
    · simp only [List.filter_cons, hx, beq_self_eq_true, if_true, List.find?_cons]
      split <;> simp_all
    · have hc : x.covers r j = false := by simp [Write.covers, hx]
      simp only [List.filter_cons, show (x.r == r) = false by simpa using hx, Bool.false_eq_true,
        if_false, List.find?_cons, hc]
      exact ih

section
variable {c : Cfg} {m mh m' : Machine} {lS : SState}

theorem inW_Wd {r off dd : Nat} {a : Word} (h : InWritable (envWd c r off dd m mh) (SWd c r off dd) a) :
    (∃ j < c.E * dd + 1, a = mh.reg (Fin.ofNat 32 r) - w off + w j) ∨
      (∃ j < c.fs, a = frame c m + w j) := by
  obtain ⟨r', R, j, hR, -, hj, rfl⟩ := h
  have hr : r' < 2 := by
    rcases Nat.lt_or_ge r' 2 with hc | hc
    · exact hc
    · simp [SWd, entryState,
        List.getElem?_eq_none (show [pairRd c dd, frameR c].length ≤ r' by simp; omega)] at hR
  rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl
  · left; exact ⟨j, by simpa [envWd, entryEnv, Env.size] using hj, by simp [envWd, entryEnv, Env.base]⟩
  · right; exact ⟨j, by simpa [envWd, entryEnv, Env.size] using hj, by simp [envWd, entryEnv, Env.base]⟩

theorem envWd_vars (c : Cfg) (r off dd : Nat) (m mh : Machine) :
    ∀ i < 32, (envWd c r off dd m mh).vars i = mh.reg (Fin.ofNat 32 i) := fun _ _ => rfl

/-- The cut facts of a swap loop of elements `a < b`, at byte `k`. -/
theorem cutWd_facts {r off a b k : Nat} {G : Nat → Nat → Byte} (h : PreI c m) (hc : Common c m mh)
    (hr32 : r < 32) (hr2 : r ≠ 2) (hr8 : r ≠ 8) (hab : a < b) (hb : b < len m) (hk : k < c.E)
    (hs : SliceIs c.E (len m) (ptr m) mh G)
    (hbase : mh.reg (Fin.ofNat 32 r) - w off = ptr m + w (c.E * a + k)) :
    Env.WF (envWd c r off (b - a) m mh) (SWd c r off (b - a)) ∧
      Match (envWd c r off (b - a) m mh) (SWd c r off (b - a)) mh := by
  have hfs := c.fs_le
  obtain ⟨-, h2, h8, -, hpres, -⟩ := hc
  have hfit := pre_hfit h
  have hram := pre_ram h
  have hEb : c.E * a + k + (c.E * (b - a) + 1) ≤ c.E * len m := by
    have h1 : c.E * a + c.E * (b - a) = c.E * b := by rw [← Nat.mul_add]; congr 1; omega
    have h2 := Nat.mul_le_mul_left c.E (show b + 1 ≤ len m by omega)
    rw [Nat.mul_add, Nat.mul_one] at h2; omega
  have hbn : (ptr m + w (c.E * a + k)).toNat = (ptr m).toNat + (c.E * a + k) :=
    toNat_add_ofNat (by omega)
  have hd := h.2.2.2.2.2.2.1
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  refine ⟨entry_wf (m := mh) [((mh.reg (Fin.ofNat 32 r) - w off, c.E * (b - a) + 1), pairRd c (b - a)),
    ((frame c m, c.fs), frameR c)] ?_ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    · refine ⟨by simp [pairRd], by simp [pairRd, Nat.mod_one], ?_⟩
      simp only [pairRd, if_true]
      rw [hbase]; simp only [Machine.writable, Machine.inRange, hbn, Bool.and_eq_true, decide_eq_true_eq]
      unfold Layout.ramLo Layout.ramHi at *; omega
    · exact frame_regionOk h
  · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_singleton, forall_eq,
      List.not_mem_nil, List.Pairwise.nil, and_true, Disjoint, false_implies, implies_true]
    rw [hbase, hbn]; unfold Disjoint at hd; simp only at hd
    have := c.fs_le
    omega
  · refine entry_match (fun i _ s hs => ?_) (fun r' j hr' hj => ?_) (by simp)
    · by_cases e : i.val = r
      · simp only [e, if_true, Option.some.injEq] at hs; subst hs
        have : i = Fin.ofNat 32 r := by apply Fin.ext; simp [Fin.ofNat]; omega
        subst this
        simp only [Sym.eval_ptr, entryEnv, Env.base, List.getD_cons_zero]
        exact ofInt_cancel _ _
      · by_cases e2 : i.val = 2
        · simp only [e, e2, if_true, if_false, Option.some.injEq, Ne.symm hr2] at hs; subst hs
          have : i = 2 := Fin.ext e2
          subst this
          simp [Sym.eval, entryEnv, Env.base, h2]
        · by_cases e8 : i.val = 8
          · simp only [e, e2, e8, if_true, if_false, Option.some.injEq, Ne.symm hr8,
              show (8 : Nat) ≠ 2 by decide] at hs
            subst hs
            have : i = 8 := Fin.ext e8
            subst this
            simp only [Sym.eval_ptr, entryEnv, Env.base, List.getD_cons_zero, List.getD_cons_succ]
            rw [show mh.reg 8 = m.reg 2 from h8]; unfold frame; exact ofInt_cancel _ _
          · simp [e, e2, e8] at hs
    · simp at hr'
      rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl
      · have hj' : j < c.E * (b - a) + 1 := by simpa [entryEnv, Env.size] using hj
        simp only [entryEnv, Env.base, List.getD_cons_zero]
        rw [hbase, add_w_add]; exact slice_some hs (by omega)
      · have hj' : j < c.fs := by simpa [entryEnv, Env.size] using hj
        simp only [entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
        rw [frame_eq_low h hj']; exact hpres _ (by omega)

/-- A run from the swap loop of elements `a < b` at byte `k`: the pair's writes are the
exchange of byte `k` (`swapWd`), the frame's miss the saved slots. -/
theorem stepWd {r off a b k : Nat} {G : Nat → Nat → Byte} (h : PreI c m) (hc : Common c m mh)
    (hab : a < b) (hb : b < len m) (hk : k < c.E)
    (hs : SliceIs c.E (len m) (ptr m) mh (xchB a b k G))
    (hbase : mh.reg (Fin.ofNat 32 r) - w off = ptr m + w (c.E * a + k))
    (hm : Match (envWd c r off (b - a) m mh) lS m') (hr : lS.regions.length = 2)
    (hw0 : lS.mem.filter (fun x => x.r == 0) = swapWd c (b - a))
    (hkeep : noCover lS.mem 1 (savedOffs c) = true)
    (hso : SameOutside (InWritable (envWd c r off (b - a) m mh) (SWd c r off (b - a))) mh m')
    (h2 : m'.reg 2 = mh.reg 2) (h8 : m'.reg 8 = mh.reg 8) :
    Common c m m' ∧ SliceIs c.E (len m) (ptr m) m' (xchB a b (k + 1) G) := by
  have hfs := c.fs_le
  have hfit := pre_hfit h
  have hpres := hc.2.2.2.2.1
  generalize hdd : b - a = dd at hm hw0 hso
  have hE0 : 0 < c.E := by omega
  have hEd : c.E ≤ c.E * dd := Nat.le_mul_of_pos_right _ (by omega)
  have hEb : c.E * a + k + c.E * dd = c.E * b + k := by
    have : c.E * a + c.E * dd = c.E * b := by rw [← Nat.mul_add]; congr 1; omega
    omega
  have hEl : c.E * b + k < c.E * len m := elem_lt hb hk
  have hb0 : (envWd c r off dd m mh).base 0 = ptr m + w (c.E * a + k) := by
    simp [envWd, entryEnv, Env.base, hbase]
  have hb1 : (envWd c r off dd m mh).base 1 = frame c m := by simp [envWd, entryEnv, Env.base]
  have hsz0 : (envWd c r off dd m mh).size 0 = c.E * dd + 1 := by simp [envWd, entryEnv, Env.size]
  have hsz1 : (envWd c r off dd m mh).size 1 = c.fs := by simp [envWd, entryEnv, Env.size]
  have hmem0 : ∀ j < c.E * dd + 1, m'.mem (ptr m + w (c.E * a + k + j)) =
      some (memByte (envWd c r off dd m mh) (swapWd c dd) 0 j) := by
    intro j hj
    have := hm.mem 0 j (by omega) (by omega)
    rw [hb0, add_w_add, memByte_filter, hw0] at this; exact this
  have hbyte0 : ∀ j < c.E * dd + 1, (envWd c r off dd m mh).byte0 0 j =
      (mh.mem (ptr m + w (c.E * a + k + j))).getD 0 := by
    intro j hj; simp [Env.byte0, envWd, entryEnv, hbase, add_w_add]
  have hsome : ∀ j < c.E * dd + 1, some ((mh.mem (ptr m + w (c.E * a + k + j))).getD 0) =
      mh.mem (ptr m + w (c.E * a + k + j)) := by
    intro j hj
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (slice_some hs (q := c.E * a + k + j) (by omega))
    simp [hx]
  have hsw : ∀ j, memByte (envWd c r off dd m mh) (swapWd c dd) 0 j =
      if j = c.E * dd then (envWd c r off dd m mh).byte0 0 0
      else if j = 0 then (envWd c r off dd m mh).byte0 0 (c.E * dd)
      else (envWd c r off dd m mh).byte0 0 j := by
    intro j
    have hbyte : ∀ x : Byte, byteOf (ofBytesLE [x]) 0 = x := fun x =>
      byteOf_ofBytesLE [x] (by simp) 0 (by simp)
    have hne : c.E * dd ≠ 0 := by omega
    unfold memByte swapWd
    by_cases h1 : j = c.E * dd
    · subst h1; simp [List.find?, Write.covers, Sym.eval, byteList, hbyte]
    · by_cases h0 : j = 0
      · subst h0; simp [List.find?, Write.covers, hne, Ne.symm hne, Sym.eval, byteList, hbyte]
      · have : (decide (c.E * dd ≤ j) && decide (j < c.E * dd + 1)) = false := by simp; omega
        simp [List.find?, Write.covers, h1, h0, this]
  have hkept : ∀ j ∈ savedOffs c, m'.mem (frame c m + w j) = mh.mem (frame c m + w j) := by
    intro j hj
    have hjl := savedOffs_lt c j hj
    have hmj := hm.mem 1 j (by omega) (by omega)
    rw [hb1, memByte_noCover hkeep hj] at hmj
    rw [hmj]
    have := hpres (c.stack - c.fs + j) (by omega)
    rw [← frame_eq_low h hjl] at this
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp this
    simp [Env.byte0, envWd, entryEnv, hx]
  have w1 : m'.mem (ptr m + w (c.E * a + k)) = mh.mem (ptr m + w (c.E * b + k)) := by
    have := hmem0 0 (by omega)
    rw [Nat.add_zero] at this
    rw [this, hsw, if_neg (by omega), if_pos rfl, hbyte0 _ (by omega), hsome _ (by omega), hEb]
  have w2 : m'.mem (ptr m + w (c.E * b + k)) = mh.mem (ptr m + w (c.E * a + k)) := by
    have := hmem0 (c.E * dd) (by omega)
    rw [hEb] at this
    rw [this, hsw, if_pos rfl, hbyte0 _ (by omega), hsome _ (by omega), Nat.add_zero]
  have rest : ∀ x, x ≠ ptr m + w (c.E * a + k) → x ≠ ptr m + w (c.E * b + k) →
      (∀ j < c.fs, x ≠ frame c m + w j) → m'.mem x = mh.mem x := by
    intro x h1 h2 hf
    by_cases hw : InWritable (envWd c r off dd m mh) (SWd c r off dd) x
    · rcases inW_Wd hw with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · rw [hbase, add_w_add] at h1 h2 ⊢
        have hj0 : j ≠ 0 := fun e => h1 (by rw [e, Nat.add_zero])
        have hjE : j ≠ c.E * dd := fun e => h2 (by rw [e, hEb])
        rw [hmem0 j hj, hsw, if_neg hjE, if_neg hj0, hbyte0 j hj, hsome j hj]
      · exact absurd rfl (hf j hj)
    · exact hso x hw
  refine ⟨common_frame h hc (fun x hne => ?_) (fun j hj => ?_) h2 h8, ?_⟩
  · by_cases hf : ∃ j < c.fs, x = frame c m + w j
    · obtain ⟨j, hj, rfl⟩ := hf
      exact .inl ⟨j, hj, rfl, fun hs => hne (hkept j hs)⟩
    · right
      have hf' : ∀ j < c.fs, x ≠ frame c m + w j := fun j hj he => hf ⟨j, hj, he⟩
      by_cases h1 : x = ptr m + w (c.E * a + k)
      · subst h1; exact in_items h (by omega) hk
      · by_cases h2 : x = ptr m + w (c.E * b + k)
        · subst h2; exact in_items h hb hk
        · exact absurd (rest x h1 h2 hf') hne
  · have hmj := hm.mem 1 j (by omega) (by omega)
    rw [hb1] at hmj; rw [hmj]; rfl
  · exact slice_xchB_succ hfit hs (by omega) hb (by omega) hk w1 w2 fun e he o ho h1 h2 =>
      rest _ (addr_ne hfit he (by omega) ho hk h1) (addr_ne hfit he hb ho hk h2)
        fun j hj => items_not_frame h he ho hj

end

/-! ## The loop invariant -/

/-- The `l` elements of `G` from `a`. -/
def rowsAt (E : Nat) (G : Nat → Nat → Byte) (a l : Nat) : List (List Byte) :=
  (List.range l).map fun t => row E G (a + t)

/-- After `k` ranges of the network loop (`decAt S R D`): each range done is a sorted permutation
of the entry's (`G0`), the items from `decAt k` on are the entry's. -/
def LoopInv (c : Cfg) (G0 : Nat → Nat → Byte) (S R D k : Nat) (Gc : Nat → Nat → Byte) : Prop :=
  (∀ i < k, SortedPerm c.key
    (rowsAt c.E G0 (decAt S R D i) (decAt S R D (i + 1) - decAt S R D i))
    (rowsAt c.E Gc (decAt S R D i) (decAt S R D (i + 1) - decAt S R D i))) ∧
  ∀ e o, decAt S R D k ≤ e → Gc e o = G0 e o

theorem loopInv_zero (c : Cfg) (G0 : Nat → Nat → Byte) (S R D : Nat) : LoopInv c G0 S R D 0 G0 :=
  ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ => rfl⟩

/-- The keys of range `k`'s elements by original index. -/
def keysAt (c : Cfg) (G0 : Nat → Nat → Byte) (d : Nat) (i : Nat) : List Byte := c.key (row c.E G0 (d + i))

/-- The network's order on range `[d, …)`: after the first `j` swaps of `network n`. -/
def sig (c : Cfg) (G0 : Nat → Nat → Byte) (d n j : Nat) : Nat → Nat :=
  runNet (ltc (keysAt c G0 d)) ((network n).take j) id

theorem rowsAt_congr {E a l : Nat} {G G' : Nat → Nat → Byte} (h : ∀ t < l, ∀ o, G (a + t) o = G' (a + t) o) :
    rowsAt E G a l = rowsAt E G' a l := by
  unfold rowsAt row
  exact List.map_congr_left fun t ht => List.map_congr_left fun o _ => h t (List.mem_range.mp ht) o

/-- One range of 4–8 items through its network: the invariant moves to `k + 1`. -/
theorem loopInv_step {c : Cfg} {G0 Gc : Nat → Nat → Byte} {S R D k n : Nat} (hR : R < D)
    (hinv : LoopInv c G0 S R D k Gc) (hn : decAt S R D (k + 1) = decAt S R D k + n)
    (hn4 : 4 ≤ n) (hn8 : n ≤ 8) :
    LoopInv c G0 S R D (k + 1)
      (netG (decAt S R D k) n (sig c G0 (decAt S R D k) n (network n).length) Gc) := by
  obtain ⟨hdone, hrest⟩ := hinv
  generalize hd : decAt S R D k = d at hn hrest ⊢
  have hσn := runNet_lt_n (ltc (keysAt c G0 d)) (network n) n (network_bounds n)
  have hsig : sig c G0 d n (network n).length = runNet (ltc (keysAt c G0 d)) (network n) id := by
    simp [sig]
  refine ⟨fun i hi => ?_, fun e o he => ?_⟩
  · rcases Nat.lt_or_ge i k with hik | hik
    · rw [rowsAt_congr (G := netG d n (sig c G0 d n (network n).length) Gc) (G' := Gc) fun t ht o => by
        have := decAt_mono (S := S) hR (show i + 1 ≤ k by omega); rw [hd] at this
        simp only [netG]; rw [if_neg (by omega)]]
      exact hdone i hik
    · have hik : i = k := by omega
      subst hik
      rw [hd, hn, show d + n - d = n by omega]
      have hrows : rowsAt c.E (netG d n (sig c G0 d n (network n).length) Gc) d n =
          ((List.range n).map (runNet (ltc (keysAt c G0 d)) (network n) id)).map
            fun t => row c.E G0 (d + t) := by
        rw [List.map_map]; unfold rowsAt
        refine List.map_congr_left fun t ht => ?_
        have ht := List.mem_range.mp ht
        rw [row_netG _ _ ht, hsig]
        unfold row
        exact List.map_congr_left fun o _ => hrest _ _ (by omega)
      rw [hrows]
      refine ⟨?_, ?_⟩
      · have hp := (runNet_perm (ltc (keysAt c G0 d)) (network n) n (network_bounds n) id).map
          (fun t => row c.E G0 (d + t))
        simpa [rowsAt, List.map_map] using hp
      · unfold MergeInPlace.Sorted
        rw [List.pairwise_map, List.pairwise_iff_getElem]
        intro p q hp hq hpq
        simp only [List.length_map, List.length_range] at hp hq
        simp only [List.getElem_map, List.getElem_range]
        exact network_sorted_keys (keysAt c G0 d) hn4 hn8 p q hpq hq
  · rw [hn] at he
    simp only [netG]; rw [if_neg (by omega)]; exact hrest e o (by omega)

end ZesuExec.Fn.SortBlock
