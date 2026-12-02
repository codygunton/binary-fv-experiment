import ZesuExec.Fn.MergeInPlace.Spill
import ZesuExec.Fn.MergeInPlace.Slice
import ZesuExec.Fn.AeLessThan.Spec
import ZesuExec.Fn.Base

/-!
# `sort.block.mergeInPlace__anon_9098`: the family contract for 24-byte elements

The shared `Fn/MergeInPlace` library (`Spec`, `Win`) is written for 32-byte elements and a body
that calls nothing. `__anon_9098` sorts 24-byte `SortEntry` values and calls the comparator
`main.buildAccessedEntries__struct_5732.lt` (`AeLessThan`, a 208-byte frame below this one's).
This file and `C9098/FamCuts.lean` are the 24-byte instance of the shared definitions and
lemmas, under the same names in the copy's namespace, with two changes: the elements are 24 bytes
(`el`, `win`, `items`, the stride `24·e`), and the stack the copy uses is its frame plus the
callee's (`stk c = c.fs + cs`, in `Pre` and `Writes`). A generalization of the shared family over
the element size and a callee stack replaces both files; the generic parts of the shared family
(`Cfg`, `u64`, `ptr`, `aS`…`bE`, `frame`, the model, `rot`, the cut states without elements, the
frame slots of `Spill`) are used as they are.

`PreAt c img` (over the image `img`; programme plan S38.5) and `Post` are the shared ones with these
changes (see `Fn/MergeInPlace/Spec.lean`); `Final.lean` states `Pre c` (`PreAt c zesuImage`).
-/

namespace ZesuExec.Fn.MergeInPlace.C9098
open ZesuExec ZesuExec.Sym ZesuExec.Fn.Rotate

/-! ## The contract -/

/-- Element `e` of a byte function: its 24 bytes. -/
def el (G : Nat → Nat → Byte) (e : Nat) : List Byte := (List.range 24).map (G e)

/-- Elements `[lo, hi)`. -/
def win (G : Nat → Nat → Byte) (lo hi : Nat) : List (List Byte) := (List.range' lo (hi - lo)).map (el G)

/-- The items as a byte function. -/
def items (m : Machine) (p : Word) : Nat → Nat → Byte := bytesOf 24 p m

/-- The bytes the comparator uses below the copy's frame. -/
def cs : Nat := 208

section
variable (c : Cfg)

/-- The stack the copy and its callee use below the entry `sp`. -/
def stk : Nat := c.fs + cs

/-- The lowest stack byte the copy or its callee writes. -/
def low (m : Machine) : Word := m.reg 2 - BitVec.ofNat 64 (stk c)

/-- The precondition over the image `img` (`Final.lean`: `Pre c` is `PreAt c zesuImage`). -/
def PreAt (img : Image) (m : Machine) : Prop :=
  RodataLoaded img m ∧ StackOk m (stk c) ∧ RetAligned m ∧
  Machine.readable (m.reg 11).toNat 16 = true ∧ (∀ j < 16, (m.mem (m.reg 11 + BitVec.ofNat 64 j)).isSome) ∧
  Machine.readable (m.reg 12).toNat 16 = true ∧ (∀ j < 16, (m.mem (m.reg 12 + BitVec.ofNat 64 j)).isSome) ∧
  aS m ≤ aE m ∧ aE m = bS m ∧ bS m ≤ bE m ∧
  Machine.writable (ptr m).toNat (24 * bE m) = true ∧
  (∀ j < 24 * bE m, (m.mem (ptr m + BitVec.ofNat 64 j)).isSome) ∧
  Disjoint (ptr m, 24 * bE m) (low c m, stk c) ∧
  Disjoint (m.reg 11, 16) (m.reg 12, 16) ∧ Disjoint (m.reg 11, 16) (frame c m, c.fs) ∧
  Disjoint (m.reg 12, 16) (frame c m, c.fs) ∧
  Sorted (c.key m) (win (items m (ptr m)) (aS m) (aE m)) ∧
  Sorted (c.key m) (win (items m (ptr m)) (bS m) (bE m)) ∧ c.pre m

/-- The output range or the stack. -/
def Writes (m : Machine) (a : Word) : Prop :=
  InRange (ptr m + BitVec.ofNat 64 (24 * aS m)) (24 * (bE m - aS m)) a ∨ InRange (low c m) (stk c) a

def Post (m m' : Machine) : Prop :=
  Returns m m' ∧ SameOutside (Writes c m) m m' ∧
  MergeOf (c.key m) (win (items m (ptr m)) (aS m) (aE m)) (win (items m (ptr m)) (bS m) (bE m))
    (win (items m' (ptr m)) (aS m) (bE m))

end

/-! ## Windows -/

section
variable {G G' : Nat → Nat → Byte}

theorem win_split {lo mid hi : Nat} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    win G lo hi = win G lo mid ++ win G mid hi := by
  unfold win
  have : List.range' lo (hi - lo) = List.range' lo (mid - lo) ++ List.range' (lo + (mid - lo)) (hi - mid) := by
    rw [List.range'_append_1]; congr 1; omega
  rw [this, show lo + (mid - lo) = mid by omega, List.map_append]

theorem win_nil {lo hi : Nat} (h : hi ≤ lo) : win G lo hi = [] := by
  simp [win, show hi - lo = 0 by omega]

theorem win_cons {lo hi : Nat} (h : lo < hi) : win G lo hi = el G lo :: win G (lo + 1) hi := by
  unfold win
  rw [show hi - lo = (hi - (lo + 1)) + 1 by omega, List.range'_succ]
  simp

theorem win_one (lo : Nat) : win G lo (lo + 1) = [el G lo] := by
  rw [win_cons (by omega), win_nil (by omega)]

theorem mem_win {lo hi : Nat} {x : List Byte} :
    x ∈ win G lo hi ↔ ∃ e, lo ≤ e ∧ e < hi ∧ el G e = x := by
  simp only [win, List.mem_map, List.mem_range']
  constructor
  · rintro ⟨e, ⟨i, hi', rfl⟩, rfl⟩; exact ⟨_, by omega, by omega, rfl⟩
  · rintro ⟨e, h1, h2, rfl⟩; exact ⟨e, ⟨e - lo, by omega, by omega⟩, rfl⟩

theorem win_congr {lo hi : Nat} (h : ∀ e, lo ≤ e → e < hi → el G e = el G' e) :
    win G lo hi = win G' lo hi := by
  unfold win
  apply List.map_congr_left
  intro e he
  rw [List.mem_range'] at he
  obtain ⟨i, hi', rfl⟩ := he
  exact h _ (by omega) (by omega)

theorem el_congr {e : Nat} (h : ∀ o < 24, G e o = G' e o) : el G e = el G' e := by
  unfold el; apply List.map_congr_left; intro o ho; exact h o (List.mem_range.mp ho)

theorem el_eq {e e' : Nat} (h : ∀ o < 24, G e o = G' e' o) : el G e = el G' e' := by
  unfold el; apply List.map_congr_left; intro o ho; exact h o (List.mem_range.mp ho)

theorem length_win (lo hi : Nat) : (win G lo hi).length = hi - lo := by simp [win]

variable {key : List Byte → List Byte}

theorem sorted_sub {lo hi lo' hi' : Nat} (hs : Sorted key (win G lo hi)) (h1 : lo ≤ lo')
    (h2 : lo' ≤ hi') (h3 : hi' ≤ hi) : Sorted key (win G lo' hi') := by
  rw [win_split h1 (show lo' ≤ hi by omega), win_split h2 h3] at hs
  unfold Sorted at *
  exact (List.pairwise_append.mp (List.pairwise_append.mp hs).2.1).1

theorem sorted_le {lo hi i j : Nat} (hs : Sorted key (win G lo hi)) (h1 : lo ≤ i) (h2 : i ≤ j)
    (h3 : j < hi) : leBy key (el G i) (el G j) := by
  rcases Nat.lt_or_ge i j with hij | hij
  · rw [win_split (show lo ≤ j by omega) (show j ≤ hi by omega)] at hs
    exact (List.pairwise_append.mp hs).2.2 _ (mem_win.mpr ⟨i, h1, hij, rfl⟩) _
      (mem_win.mpr ⟨j, Nat.le_refl _, h3, rfl⟩)
  · rw [show j = i by omega]; exact leBy_refl _

end

/-! ## The rotation -/

theorem win_rot {lo a n : Nat} (F : Nat → Nat → Byte) (ha : a ≤ n) :
    win (rot lo a n F) lo (lo + n) = win F (lo + a) (lo + n) ++ win F lo (lo + a) := by
  apply List.ext_getElem
  · simp [length_win]; omega
  · intro i h1 h2
    simp only [length_win] at h1
    rw [List.getElem_append]
    simp only [win, List.getElem_map, List.getElem_range', List.length_map, List.length_range']
    split
    · apply el_eq; intro o _; simp only [rot]
      rw [if_pos (by omega)]; congr 1
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · apply el_eq; intro o _; simp only [rot]
      rw [if_pos (by omega)]; congr 1
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem el_rot_out {lo a n e : Nat} (F : Nat → Nat → Byte) (he : ¬ (lo ≤ e ∧ e < lo + n)) :
    el (rot lo a n F) e = el F e :=
  el_congr fun o _ => by simp only [rot]; rw [if_neg he]

/-! ## The searches -/

section
variable {key : List Byte → List Byte} {G : Nat → Nat → Byte}

/-- `binaryFirst(v, [lo, hi))` before a probe. -/
def First (key : List Byte → List Byte) (G : Nat → Nat → Byte) (v : List Byte)
    (lo hi curr size : Nat) : Prop :=
  lo ≤ curr ∧ curr + size ≤ hi ∧ (∀ i, lo ≤ i → i < curr → ltBy key (el G i) v = true) ∧
    ∀ i, curr + size ≤ i → i < hi → ltBy key (el G i) v = false

/-- `binaryLast(v, [lo, hi))` before a probe. -/
def Last (key : List Byte → List Byte) (G : Nat → Nat → Byte) (v : List Byte)
    (lo hi curr size : Nat) : Prop :=
  lo ≤ curr ∧ curr + size ≤ hi ∧ (∀ i, lo ≤ i → i < curr → ltBy key v (el G i) = false) ∧
    ∀ i, curr + size ≤ i → i < hi → ltBy key v (el G i) = true

theorem first_init {v : List Byte} {lo hi : Nat} (h : lo ≤ hi) : First key G v lo hi lo (hi - lo) :=
  ⟨Nat.le_refl _, by omega, fun i h1 h2 => absurd h2 (by omega), fun i h1 h2 => absurd h2 (by omega)⟩

theorem last_init {v : List Byte} {lo hi : Nat} (h : lo ≤ hi) : Last key G v lo hi lo (hi - lo) :=
  ⟨Nat.le_refl _, by omega, fun i h1 h2 => absurd h2 (by omega), fun i h1 h2 => absurd h2 (by omega)⟩

/-- A probe of `binaryFirst` at `curr + size/2`. -/
theorem first_step {v : List Byte} {lo hi curr size : Nat} (hs : Sorted key (win G lo hi))
    (h : First key G v lo hi curr size) (hsz : 0 < size) :
    First key G v lo hi
      (if ltBy key (el G (curr + size / 2)) v then curr + size % 2 + size / 2 else curr) (size / 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hmid : curr + size / 2 < hi := by omega
  cases hr : ltBy key (el G (curr + size / 2)) v <;> simp only [Bool.false_eq_true, if_false, if_true]
  · refine ⟨h1, by omega, h3, fun i hi1 hi2 => ?_⟩
    cases h' : ltBy key (el G i) v
    · rfl
    · exfalso
      have := lt_of_le_lt (sorted_le hs (by omega) hi1 hi2) h'
      rw [hr] at this; exact absurd this (by simp)
  · refine ⟨by omega, by omega, fun i hi1 hi2 => ?_, fun i hi1 hi2 => h4 i (by omega) hi2⟩
    rcases Nat.lt_or_ge i curr with hc | hc
    · exact h3 i hi1 hc
    · exact lt_of_le_lt (sorted_le hs hi1 (by omega) hmid) hr

/-- A probe of `binaryLast` at `curr + size/2`. -/
theorem last_step {v : List Byte} {lo hi curr size : Nat} (hs : Sorted key (win G lo hi))
    (h : Last key G v lo hi curr size) (hsz : 0 < size) :
    Last key G v lo hi
      (if ltBy key v (el G (curr + size / 2)) then curr else curr + size % 2 + size / 2) (size / 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hmid : curr + size / 2 < hi := by omega
  cases hr : ltBy key v (el G (curr + size / 2)) <;> simp only [Bool.false_eq_true, if_false, if_true]
  · refine ⟨by omega, by omega, fun i hi1 hi2 => ?_, fun i hi1 hi2 => h4 i (by omega) hi2⟩
    rcases Nat.lt_or_ge i curr with hc | hc
    · exact h3 i hi1 hc
    · cases h' : ltBy key v (el G i)
      · rfl
      · exfalso
        have := lt_of_lt_le h' (sorted_le hs (by omega) (show i ≤ curr + size / 2 by omega) hmid)
        rw [hr] at this; exact absurd this (by simp)
  · refine ⟨h1, by omega, h3, fun i hi1 hi2 => ?_⟩
    exact lt_of_lt_le hr (sorted_le hs (by omega) (by omega) hi2)

end

end ZesuExec.Fn.MergeInPlace.C9098
