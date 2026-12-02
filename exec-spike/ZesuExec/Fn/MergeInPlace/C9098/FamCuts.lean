import ZesuExec.Fn.MergeInPlace.C9098.Fam
import ZesuExec.Fn.MergeInPlace.Spill
import ZesuExec.Fn.Preserve

/-!
# `sort.block.mergeInPlace__anon_9098`: cut states, `Common`, steps, rounds, the comparator call

The 24-byte instance of the shared `Cuts`, `Steps`, `Lemmas` and `Spill` (see `C9098/Fam.lean`),
under the same names in the copy's namespace. Cut states:

* `S0`, `SN`, `SF`, `SE` are the shared ones.
* `SP c r`: the frame and one read-only element at register `r` (a search's value).
* `SR c lo hi`: two writable elements at `lo - 11` and `hi - 12` (the compiled swap loop of
  `mem.rotate` addresses an element pair by these biased pointers) and the frame as region 2.

`Common c img` is the shared one with `Writes` of `Fam.lean` and three more conjuncts: the
comparator's 208 bytes below the frame stay present, and the comparator's contract over `img` and
`img.RoRange` hold (facts about the image, which `Common` carries from the entry to every cut;
`Common.ro`). The call lemmas: `keyAt_items` / `keyAt_copy` (the comparator's key of an item or
of its copy in the frame), `callee_preF` / `callee_preL` (its `PreAt img` and `Contract img` at a
`binaryFirst` / `binaryLast` call), `common_call` (`Common` across the call from its `Post` and
`Fn.Preserved`).
-/

namespace ZesuExec.Fn.MergeInPlace.C9098
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Machine
open ZesuExec.Fn.Rotate (SliceIs revAt rev bytesOf elem_lt addr_ne SliceIs.keep slice_bytesOf)

/-! ## Cut states and environments -/

def elemR : Region := ⟨some 24, 1, false⟩
def elemW : Region := ⟨some 24, 1, true⟩

def SP (c : Cfg) (r : Nat) : SState :=
  entryState (ovL [(2, .ptr 0 0), (8, .ptr 0 c.fs), (r, .ptr 1 0)]) [frameR c.fs, elemR] []
def envP (c : Cfg) (r : Nat) (mh : Machine) : Env :=
  entryEnv mh [(mh.reg 2, c.fs), (mh.reg (Fin.ofNat 32 r), 24)]
def SR (c : Cfg) (lo hi : Nat) : SState :=
  entryState (ovL [(lo, .ptr 0 11), (hi, .ptr 1 12), (2, .ptr 2 0), (8, .ptr 2 c.fs)])
    [elemW, elemW, frameR c.fs] []
def envR (c : Cfg) (lo hi : Nat) (mh : Machine) : Env :=
  entryEnv mh [(mh.reg (Fin.ofNat 32 lo) - w 11, 24), (mh.reg (Fin.ofNat 32 hi) - w 12, 24),
    (mh.reg 2, c.fs)]

/-! ## What every cut keeps -/

section
variable (c : Cfg) (img : Image)

def Common (m mh : Machine) : Prop :=
  RodataLoaded img mh ∧ mh.reg 2 = frame c m ∧ mh.reg 8 = m.reg 2 ∧
  (∀ i ∈ c.kept, mh.reg (Fin.ofNat 32 i) = m.reg (Fin.ofNat 32 i)) ∧
  (∀ s ∈ c.saved, ∀ t < 8, mh.mem (frame c m + w (s.1 + t)) =
    some (byteOf (m.reg (Fin.ofNat 32 s.2)) t)) ∧
  (∀ j < c.fs, (mh.mem (frame c m + w j)).isSome) ∧
  SameOutside (Writes c m) m mh ∧
  (∀ j < cs, (mh.mem (low c m + w j)).isSome) ∧
  AeLessThan.Contract img ∧ img.RoRange

def X (m : Machine) : List (List Byte) := win (items m (ptr m)) (aS m) (aE m)
def Y (m : Machine) : List (List Byte) := win (items m (ptr m)) (bS m) (bE m)

def Round (m : Machine) (G : Nat → Nat → Byte) (as ae : Nat) : Prop :=
  aS m ≤ as ∧ as ≤ ae ∧ ae ≤ bE m ∧
    Inv (c.key m) (X m) (Y m) (win G (aS m) as) (win G as ae) (win G ae (bE m))

def MidR (m : Machine) (G : Nat → Nat → Byte) (as ae mid : Nat) : Prop :=
  Round c m G as ae ∧ as < ae ∧ First (c.key m) G (el G as) ae (bE m) mid 0

def JoinR (m : Machine) (G : Nat → Nat → Byte) (as ae : Nat) : Prop :=
  Round c m G as ae ∧ as < ae ∧ ∀ i, ae ≤ i → i < bE m → ltBy (c.key m) (el G i) (el G as) = false

end

variable {img : Image}

theorem Common.ro {c : Cfg} {m mh : Machine} (hc : Common c img m mh) : img.RoRange :=
  hc.2.2.2.2.2.2.2.2.2

abbrev Items (m mh : Machine) (G : Nat → Nat → Byte) : Prop := SliceIs 24 (bE m) (ptr m) mh G

/-! ## Facts from `Pre` -/

section
variable {c : Cfg} {m : Machine}

theorem pre_items (h : PreAt c img m) :
    Layout.ramLo ≤ (ptr m).toNat ∧ (ptr m).toNat + 24 * bE m ≤ Layout.ramHi := by
  have := h.2.2.2.2.2.2.2.2.2.2.1
  simp [Machine.writable, Machine.inRange] at this; exact ⟨this.1, this.2⟩

theorem pre_hfit (h : PreAt c img m) : (ptr m).toNat + 24 * bE m < 2 ^ 64 := by
  have := (pre_items h).2; unfold Layout.ramHi at this; omega

theorem pre_frame (h : PreAt c img m) : (frame c m).toNat = (m.reg 2).toNat - c.fs ∧
    Layout.ramLo ≤ (frame c m).toNat ∧ (m.reg 2).toNat ≤ Layout.ramHi ∧
    Layout.ramLo + c.fs ≤ (m.reg 2).toNat := by
  obtain ⟨-, ⟨-, hlo, hhi, -⟩, -⟩ := h
  unfold frame
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  simp only [stk, cs, Layout.ramLo, Layout.ramHi] at hlo hhi ⊢
  have : (m.reg 2).toNat < 2 ^ 64 := (m.reg 2).isLt
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem pre_low (h : PreAt c img m) : (low c m).toNat + stk c = (m.reg 2).toNat ∧
    Layout.ramLo ≤ (low c m).toNat ∧ (frame c m).toNat = (low c m).toNat + cs := by
  have hf := (pre_frame h).1
  obtain ⟨-, ⟨-, hlo, hhi, -⟩, -⟩ := h
  unfold low
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  simp only [stk, cs, Layout.ramLo, Layout.ramHi] at hlo hhi hf ⊢
  have : (m.reg 2).toNat < 2 ^ 64 := (m.reg 2).isLt
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem frame_eq_low (c : Cfg) (m : Machine) (j : Nat) : frame c m + w j = low c m + w (cs + j) := by
  unfold frame low stk; simp only [cs, w]; bv_omega

theorem low_frame (c : Cfg) (m : Machine) : frame c m - w cs = low c m := by
  unfold frame low stk; simp only [cs, w]; bv_omega

theorem pre_runs (h : PreAt c img m) : aS m ≤ aE m ∧ aE m = bS m ∧ bS m ≤ bE m :=
  ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩

theorem pre_disjL (h : PreAt c img m) : Disjoint (ptr m, 24 * bE m) (low c m, stk c) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem pre_disj (h : PreAt c img m) : Disjoint (ptr m, 24 * bE m) (frame c m, c.fs) := by
  have hd := pre_disjL h
  have hl := pre_low h
  unfold Disjoint at hd ⊢; simp only [stk, cs] at hd hl ⊢; omega

theorem slice_addr24 {n e o : Nat} {p : Word} (hfit : p.toNat + 24 * n < 2 ^ 64) (he : e < n)
    (ho : o < 24) : (p + w (24 * e + o)).toNat = p.toNat + (24 * e + o) := by
  have := elem_lt (E := 24) he ho
  exact toNat_add_ofNat (by omega)

theorem in_out (h : PreAt c img m) {e o : Nat} (he1 : aS m ≤ e) (he : e < bE m) (ho : o < 24) :
    Writes c m (ptr m + w (24 * e + o)) := by
  left
  have hfit := pre_hfit h
  have := elem_lt (E := 24) he ho
  unfold InRange
  rw [slice_addr24 hfit he ho, toNat_add_ofNat (by omega)]
  omega

theorem frame_addr (h : PreAt c img m) {j : Nat} (hj : j < c.fs) :
    (frame c m + w j).toNat = (frame c m).toNat + j := by
  obtain ⟨hf, hlo, hhi, hsp⟩ := pre_frame h
  exact toNat_add_ofNat (by unfold Layout.ramHi at hhi; omega)

theorem low_addr (h : PreAt c img m) {j : Nat} (hj : j < stk c) :
    (low c m + w j).toNat = (low c m).toNat + j := by
  obtain ⟨hl, -, -⟩ := pre_low h
  obtain ⟨hf, hlo, hhi, hsp⟩ := pre_frame h
  exact toNat_add_ofNat (by unfold Layout.ramHi at hhi; omega)

theorem in_low (h : PreAt c img m) {j : Nat} (hj : j < stk c) : Writes c m (low c m + w j) := by
  right; unfold InRange; rw [low_addr h hj]; omega

theorem in_frame (h : PreAt c img m) {j : Nat} (hj : j < c.fs) : Writes c m (frame c m + w j) := by
  rw [frame_eq_low]; exact in_low h (by unfold stk; omega)

theorem slice_ne_frame (h : PreAt c img m) {e o j : Nat} (he : e < bE m) (ho : o < 24) (hj : j < c.fs) :
    ptr m + w (24 * e + o) ≠ frame c m + w j := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [slice_addr24 (pre_hfit h) he ho, frame_addr h hj] at h1
  have hd := pre_disj h
  unfold Disjoint at hd; simp only at hd
  have := elem_lt (E := 24) he ho
  omega

theorem low_ne_frame (h : PreAt c img m) {j j' : Nat} (hj : j < cs) (hj' : j' < c.fs) :
    low c m + w j ≠ frame c m + w j' := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [low_addr h (by unfold stk; omega), frame_addr h hj', (pre_low h).2.2] at h1
  omega

theorem low_ne_items (h : PreAt c img m) {j e o : Nat} (hj : j < stk c) (he : e < bE m) (ho : o < 24) :
    low c m + w j ≠ ptr m + w (24 * e + o) := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [low_addr h hj, slice_addr24 (pre_hfit h) he ho] at h1
  have hd := pre_disjL h
  unfold Disjoint at hd; simp only at hd
  have := elem_lt (E := 24) he ho
  omega

theorem rodata_not_items [Image.RoRange img] (h : PreAt c img m) {a b : Nat}
    (hb : img.rodataByte? a = some b) {e o : Nat}
    (he : e < bE m) (ho : o < 24) : BitVec.ofNat 64 a ≠ ptr m + w (24 * e + o) := by
  intro heq
  have := Image.RoRange.range hb
  have hr := (pre_items h).1
  have h1 := congrArg BitVec.toNat heq
  rw [slice_addr24 (pre_hfit h) he ho, BitVec.toNat_ofNat] at h1
  unfold Layout.rodataHi at this; unfold Layout.ramLo at hr
  rw [Nat.mod_eq_of_lt (by omega)] at h1
  omega

theorem rodata_ne_frame [Image.RoRange img] (h : PreAt c img m) {a b : Nat}
    (hb : img.rodataByte? a = some b) {j : Nat}
    (hj : j < c.fs) : BitVec.ofNat 64 a ≠ frame c m + w j := by
  intro he
  have := Image.RoRange.range hb
  obtain ⟨hf, hlo, hhi, hsp⟩ := pre_frame h
  have h2 := congrArg BitVec.toNat he
  unfold Layout.rodataHi at this; unfold Layout.ramLo at hlo
  rw [frame_addr h hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2
  omega

theorem pre_bE (h : PreAt c img m) : bE m ≤ 22369621 := by
  have := pre_items h; unfold Layout.ramLo Layout.ramHi at this; omega

end

/-! ## `Common` across a leaf -/

theorem common_step {c : Cfg} {m mh m' : Machine} (h : PreAt c img m) (hc : Common c img m mh)
    (hso : ∀ a, (∀ j < c.fs, a ≠ frame c m + w j) →
      ¬ (∃ e o, aS m ≤ e ∧ e < bE m ∧ o < 24 ∧ a = ptr m + w (24 * e + o)) → m'.mem a = mh.mem a)
    (hfr : ∀ s ∈ c.saved, ∀ t < 8, m'.mem (frame c m + w (s.1 + t)) = mh.mem (frame c m + w (s.1 + t)))
    (hpres : ∀ j < c.fs, (m'.mem (frame c m + w j)).isSome)
    (hk : ∀ i ∈ [2, 8] ++ c.kept, m'.reg (Fin.ofNat 32 i) = mh.reg (Fin.ofNat 32 i)) :
    Common c img m m' := by
  obtain ⟨hro, h2, h8, hkept, hsv, -, hout, hcp, hae, hri⟩ := hc
  refine ⟨fun a b hb => ?_, ?_, ?_, fun i hi => ?_, fun s hs t ht => ?_, hpres,
    fun a ha => ?_, fun j hj => ?_, hae, hri⟩
  · rw [hso _ (fun j hj => rodata_ne_frame h hb hj) (fun ⟨e, o, _, he, ho, hq⟩ =>
      rodata_not_items h hb he ho hq)]
    exact hro a b hb
  · rw [← h2]; exact hk 2 (by simp)
  · rw [← h8]; exact hk 8 (by simp)
  · rw [← hkept i hi]; exact hk i (by simp [hi])
  · rw [hfr s hs t ht]; exact hsv s hs t ht
  · have hw : ∀ j < c.fs, a ≠ frame c m + w j := fun j hj he => ha (he ▸ in_frame h hj)
    have hi : ¬ (∃ e o, aS m ≤ e ∧ e < bE m ∧ o < 24 ∧ a = ptr m + w (24 * e + o)) :=
      fun ⟨e, o, h1, he, ho, hq⟩ => ha (hq ▸ in_out h h1 he ho)
    rw [hso a hw hi]; exact hout a ha
  · rw [hso _ (fun j' hj' => low_ne_frame h hj hj') (fun ⟨e, o, _, he, ho, hq⟩ =>
      low_ne_items h (by unfold stk; omega) he ho hq)]
    exact hcp j hj

theorem common_same {c : Cfg} {m mh m' : Machine} (h : PreAt c img m) (hc : Common c img m mh)
    (hall : ∀ a, m'.mem a = mh.mem a)
    (hk : ∀ i ∈ [2, 8] ++ c.kept, m'.reg (Fin.ofNat 32 i) = mh.reg (Fin.ofNat 32 i)) :
    Common c img m m' :=
  common_step h hc (fun a _ _ => hall a) (fun _ _ _ _ => hall _)
    (fun j hj => by rw [hall]; exact hc.2.2.2.2.2.1 j hj) hk

theorem items_keep {m mh m' : Machine} {G : Nat → Nat → Byte} (hs : Items m mh G)
    (hall : ∀ a, m'.mem a = mh.mem a) : Items m m' G :=
  hs.keep fun _ _ _ _ => hall _

theorem step_none {c : Cfg} {m mh m' : Machine} {env : Env} {S lS : SState}
    (h : PreAt c img m) (hc : Common c img m mh) (hnw : ∀ a, ¬ InWritable env S a)
    (hm : Match env lS m') (hv : ∀ i < 32, env.vars i = mh.reg (Fin.ofNat 32 i))
    (hso : SameOutside (InWritable env S) mh m')
    (hkeep : keepsB lS ([2, 8] ++ c.kept) = true) :
    Common c img m m' ∧ ∀ a, m'.mem a = mh.mem a := by
  have hall : ∀ a, m'.mem a = mh.mem a := fun a => hso a (hnw a)
  exact ⟨common_same h hc hall (keeps_of hm hv hkeep), hall⟩

/-- `sp` and `s0` of a leaf whose frame region is region `k`, and the kept registers. -/
theorem regs_frame {c : Cfg} {m mh m' : Machine} {regs : List (Word × Nat)} {lS : SState} {k : Nat}
    (hc : Common c img m mh) (hm : Match (entryEnv mh regs) lS m') (hb : (regs.getD k (0, 0)).1 = mh.reg 2)
    (hsp : lS.reg 2 = .ptr k 0) (hs0 : lS.reg 8 = .ptr k c.fs) (hkeep : keepsB lS c.kept = true) :
    ∀ i ∈ [2, 8] ++ c.kept, m'.reg (Fin.ofNat 32 i) = mh.reg (Fin.ofNat 32 i) := by
  have h2 : mh.reg 2 = frame c m := hc.2.1
  intro i hi
  simp only [List.cons_append, List.nil_append, List.mem_cons] at hi
  rcases hi with rfl | rfl | hi
  · rw [reg_at hm 2, hsp, Sym.eval_ptr]; simp only [Env.base, entryEnv, hb]; simp
  · rw [reg_at hm 8, hs0, show mh.reg (Fin.ofNat 32 8) = m.reg 2 from hc.2.2.1]
    simp only [Sym.eval, Env.base, entryEnv, hb, h2]
    unfold frame; rw [BitVec.ofInt_natCast]; exact BitVec.sub_add_cancel _ _
  · exact keeps_of hm (entryEnv_vars_lt _ _) hkeep i hi

/-! ## Runs from `SF` and `SP` -/

theorem step_frame {c : Cfg} {m mh m' : Machine} {G : Nat → Nat → Byte} {lS : SState}
    {keep : List Nat} (h : PreAt c img m) (hc : Common c img m mh) (hs : Items m mh G)
    (hm : Match (envF c mh) lS m') (hso : SameOutside (InWritable (envF c mh) (SF c)) mh m')
    (hlen : lS.regions.length = 1)
    (hsv : ∀ s ∈ c.saved, ∀ t < 8, s.1 + t ∈ keep) (hkl : ∀ j ∈ keep, j < c.fs)
    (hkp : keepB lS.mem 0 keep = true)
    (hsp : lS.reg 2 = .ptr 0 0) (hs0 : lS.reg 8 = .ptr 0 c.fs) (hkeep : keepsB lS c.kept = true) :
    Common c img m m' ∧ Items m m' G ∧
      (∀ j ∈ keep, m'.mem (frame c m + w j) = mh.mem (frame c m + w j)) := by
  have h2 : mh.reg 2 = frame c m := hc.2.1
  have hpres := hc.2.2.2.2.2.1
  have hkeepm : ∀ j ∈ keep, m'.mem (frame c m + w j) = mh.mem (frame c m + w j) := by
    have := keep_of (regs := [(mh.reg 2, c.fs)]) hm (by omega) hkp hkl
      (fun j hj => by simpa [h2] using hpres j (hkl j hj))
    simpa [h2] using this
  have hout : ∀ a, (∀ j < c.fs, a ≠ frame c m + w j) → m'.mem a = mh.mem a := by
    intro a ha; apply hso; intro hw
    obtain ⟨j, hj, rfl⟩ := inW_F hw
    exact ha j hj (by rw [h2])
  refine ⟨common_step h hc (fun a ha _ => hout a ha) (fun s hs t ht => hkeepm _ (hsv s hs t ht))
    (fun j hj => ?_) (regs_frame (regs := [(mh.reg 2, c.fs)]) hc hm rfl hsp hs0 hkeep), ?_, hkeepm⟩
  · have := hm.mem 0 j (by omega) (by simpa [envF, entryEnv, Env.size] using hj)
    simp only [envF, entryEnv, Env.base, List.getD_cons_zero, h2] at this
    rw [this]; rfl
  · exact hs.keep fun e' he' o ho => hout _ fun j hj => slice_ne_frame h he' ho hj

theorem step_roF {c : Cfg} {m mh m' : Machine} {lS : SState} (h : PreAt c img m) (hc : Common c img m mh)
    (hm : Match (envF c mh) lS m') (hso : SameOutside (InWritable (envF c mh) (SF c)) mh m')
    (hmem : lS.mem = []) (hlen : lS.regions.length = 1)
    (hsp : lS.reg 2 = .ptr 0 0) (hs0 : lS.reg 8 = .ptr 0 c.fs) (hkeep : keepsB lS c.kept = true) :
    Common c img m m' ∧ ∀ a, m'.mem a = mh.mem a := by
  have h2 : mh.reg 2 = frame c m := hc.2.1
  have hall := mem_nowrite hm hso hmem (by simpa [SF, entryState] using hlen) fun a hw => by
    obtain ⟨j, hj, rfl⟩ := inW_F hw; rw [h2]; exact hc.2.2.2.2.2.1 j hj
  exact ⟨common_same h hc hall (regs_frame (regs := [(mh.reg 2, c.fs)]) hc hm rfl hsp hs0 hkeep), hall⟩

theorem inW_P {c : Cfg} {r : Nat} {mh : Machine} {a : Word}
    (h : InWritable (envP c r mh) (SP c r) a) : ∃ j < c.fs, a = mh.reg 2 + w j := by
  obtain ⟨k, R, j, hR, hw, hj, rfl⟩ := inW_entry h
  rcases k with _ | _ | k
  · exact ⟨j, by simpa using hj, by simp⟩
  · simp at hR; subst hR; simp [elemR] at hw
  · simp at hR

/-- Bytes `[d, d+24)` of region 0 come from region 1; the offsets `keep` are untouched. -/
def copyB (ws : List Write) (d : Nat) (keep : List Nat) : Bool :=
  (List.range 24).all (fun j => memSrc ws 0 (d + j) == some (1, j)) &&
    keep.all fun j => memSrc ws 0 j == some (0, j)

/-- A run from `SP` that copies the element at its register into the frame at `d`. -/
theorem step_copy {c : Cfg} {m mh m' : Machine} {G : Nat → Nat → Byte} {r e d : Nat}
    {lS : SState} {keep : List Nat}
    (h : PreAt c img m) (hc : Common c img m mh) (hs : Items m mh G) (he : e < bE m)
    (hr : mh.reg (Fin.ofNat 32 r) = ptr m + w (24 * e))
    (hm : Match (envP c r mh) lS m') (hso : SameOutside (InWritable (envP c r mh) (SP c r)) mh m')
    (hlen : lS.regions.length = 2) (hd : d + 24 ≤ c.fs)
    (hsv : ∀ s ∈ c.saved, ∀ t < 8, s.1 + t ∈ keep) (hkl : ∀ j ∈ keep, j < c.fs)
    (hcp : copyB lS.mem d keep = true)
    (hsp : lS.reg 2 = .ptr 0 0) (hs0 : lS.reg 8 = .ptr 0 c.fs)
    (hkeep : keepsB lS c.kept = true) :
    Common c img m m' ∧ Items m m' G ∧
      (∀ j < 24, m'.mem (frame c m + w (d + j)) = some (G e j)) ∧
      (∀ j ∈ keep, m'.mem (frame c m + w j) = mh.mem (frame c m + w j)) := by
  have h2 : mh.reg 2 = frame c m := hc.2.1
  simp only [copyB, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hcp
  obtain ⟨hcopy, hkp⟩ := hcp
  have hb0 : (envP c r mh).base 0 = frame c m := by simp [envP, entryEnv, Env.base, h2]
  have hpres := hc.2.2.2.2.2.1
  have hkeepm : ∀ j ∈ keep, m'.mem (frame c m + w j) = mh.mem (frame c m + w j) := by
    intro j hj
    have := mem_of_src hm (by omega) (by simpa [envP, entryEnv, Env.size] using hkl j hj) (hkp j hj)
    rw [hb0] at this; rw [this]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hpres j (hkl j hj))
    simp [envP, entryEnv, Env.byte0, h2, hb]
  have hout : ∀ a, (∀ j < c.fs, a ≠ frame c m + w j) → m'.mem a = mh.mem a := by
    intro a ha; apply hso; intro hw
    obtain ⟨j, hj, rfl⟩ := inW_P hw
    exact ha j hj (by rw [h2])
  refine ⟨common_step h hc (fun a ha _ => hout a ha) (fun s hs t ht => hkeepm _ (hsv s hs t ht))
    (fun j hj => ?_) (regs_frame (regs := [(mh.reg 2, c.fs), (mh.reg (Fin.ofNat 32 r), 24)])
      hc hm rfl hsp hs0 hkeep), ?_, fun j hj => ?_, hkeepm⟩
  · have := hm.mem 0 j (by omega) (by simpa [envP, entryEnv, Env.size] using hj)
    rw [hb0] at this; rw [this]; rfl
  · exact hs.keep fun e' he' o ho => hout _ fun j hj => slice_ne_frame h he' ho hj
  · have := mem_of_src hm (by omega) (by simp [envP, entryEnv, Env.size]; omega) (hcopy j hj)
    rw [hb0] at this; rw [this]
    have hx := hs e he j hj
    simp only [envP, entryEnv, Env.byte0, List.getD_cons_succ, List.getD_cons_zero, hr]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hx]; rfl

/-! ## A swap of two elements (`SR`) -/

def swapB (ws : List Write) : Bool :=
  (List.range 24).all fun j => memSrc ws 0 j == some (1, j) && memSrc ws 1 j == some (0, j)

theorem inW_R {c : Cfg} {lo hi : Nat} {mh : Machine} {a : Word}
    (h : InWritable (envR c lo hi mh) (SR c lo hi) a) :
    (∃ j < 24, a = mh.reg (Fin.ofNat 32 lo) - w 11 + w j ∨ a = mh.reg (Fin.ofNat 32 hi) - w 12 + w j) ∨
      ∃ j < c.fs, a = mh.reg 2 + w j := by
  obtain ⟨k, R, j, hR, hw, hj, rfl⟩ := inW_entry h
  rcases k with _ | _ | _ | k
  · exact .inl ⟨j, by simpa using hj, .inl (by simp)⟩
  · exact .inl ⟨j, by simpa using hj, .inr (by simp)⟩
  · exact .inr ⟨j, by simpa using hj, by simp⟩
  · simp at hR

theorem items_add {m : Machine} {e j : Nat} : ptr m + w (24 * e) + w j = ptr m + w (24 * e + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem elem_base {m : Machine} {c : Cfg} (h : PreAt c img m) {e k : Nat} (he : e < bE m) (hk : k < 24)
    {x : Word} (hx : x = ptr m + w (24 * e + k)) : x - w k = ptr m + w (24 * e) := by
  rw [hx]; apply BitVec.eq_of_toNat_eq
  have := elem_lt (E := 24) he hk
  have hfit := pre_hfit h
  rw [BitVec.toNat_sub, toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]
  simp; omega

theorem step_swap {c : Cfg} {m mh m' : Machine} {G : Nat → Nat → Byte} {lo hi e₁ e₂ : Nat}
    {lS : SState} {keep : List Nat} (h : PreAt c img m) (hc : Common c img m mh) (hs : Items m mh G)
    (h1 : aS m ≤ e₁) (h1' : e₁ < bE m) (h2 : aS m ≤ e₂) (h2' : e₂ < bE m) (hne : e₁ ≠ e₂)
    (hlo : mh.reg (Fin.ofNat 32 lo) = ptr m + w (24 * e₁ + 11))
    (hhi : mh.reg (Fin.ofNat 32 hi) = ptr m + w (24 * e₂ + 12))
    (hm : Match (envR c lo hi mh) lS m')
    (hso : SameOutside (InWritable (envR c lo hi mh) (SR c lo hi)) mh m')
    (hlen : lS.regions.length = 3) (hsw : swapB lS.mem = true)
    (hsv : ∀ s ∈ c.saved, ∀ t < 8, s.1 + t ∈ keep) (hkl : ∀ j ∈ keep, j < c.fs)
    (hkp : keepB lS.mem 2 keep = true)
    (hsp : lS.reg 2 = .ptr 2 0) (hs0 : lS.reg 8 = .ptr 2 c.fs) (hkeep : keepsB lS c.kept = true) :
    Common c img m m' ∧ (Items m m' fun e o =>
      if e = e₁ then G e₂ o else if e = e₂ then G e₁ o else G e o) ∧
      (∀ j ∈ keep, m'.mem (frame c m + w j) = mh.mem (frame c m + w j)) := by
  have hfit := pre_hfit h
  have hf2 : mh.reg 2 = frame c m := hc.2.1
  have hpres := hc.2.2.2.2.2.1
  have hb0r := elem_base h h1' (by omega) hlo
  have hb1r := elem_base h h2' (by omega) hhi
  have hb0 : (envR c lo hi mh).base 0 = ptr m + w (24 * e₁) := hb0r
  have hb1 : (envR c lo hi mh).base 1 = ptr m + w (24 * e₂) := hb1r
  have hadd : ∀ e j, ptr m + w (24 * e) + w j = ptr m + w (24 * e + j) := fun _ _ => items_add
  simp only [swapB, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hsw
  have hw1 : ∀ j < 24, m'.mem (ptr m + w (24 * e₁ + j)) = some (G e₂ j) := by
    intro j hj
    have := mem_of_src hm (by omega) (by simp [envR, entryEnv, Env.size]; omega) (hsw j hj).1
    rw [hb0, hadd] at this; rw [this]
    simp only [Env.byte0]
    have hb1' : (envR c lo hi mh).mem0 1 j = (mh.mem (ptr m + w (24 * e₂ + j))).getD 0 := by
      rw [← hadd, ← hb1]; rfl
    rw [hb1', hs e₂ h2' j hj]; rfl
  have hw2 : ∀ j < 24, m'.mem (ptr m + w (24 * e₂ + j)) = some (G e₁ j) := by
    intro j hj
    have := mem_of_src hm (by omega) (by simp [envR, entryEnv, Env.size]; omega) (hsw j hj).2
    rw [hb1, hadd] at this; rw [this]
    simp only [Env.byte0]
    have hb0' : (envR c lo hi mh).mem0 0 j = (mh.mem (ptr m + w (24 * e₁ + j))).getD 0 := by
      rw [← hadd, ← hb0]; rfl
    rw [hb0', hs e₁ h1' j hj]; rfl
  have hkeepm : ∀ j ∈ keep, m'.mem (frame c m + w j) = mh.mem (frame c m + w j) := by
    have := keep_of (regs := [(mh.reg (Fin.ofNat 32 lo) - w 11, 24),
      (mh.reg (Fin.ofNat 32 hi) - w 12, 24), (mh.reg 2, c.fs)]) hm (by omega) hkp hkl
      (fun j hj => by simpa [hf2] using hpres j (hkl j hj))
    simpa [hf2] using this
  have hout : ∀ a, (∀ j < 24, a ≠ ptr m + w (24 * e₁ + j)) → (∀ j < 24, a ≠ ptr m + w (24 * e₂ + j)) →
      (∀ j < c.fs, a ≠ frame c m + w j) → m'.mem a = mh.mem a := by
    intro a ha1 ha2 haf; apply hso; intro hw
    rcases inW_R hw with ⟨j, hj, hq | hq⟩ | ⟨j, hj, hq⟩
    · apply ha1 j hj; rw [hq, hb0r, hadd]
    · apply ha2 j hj; rw [hq, hb1r, hadd]
    · apply haf j hj; rw [hq, hf2]
  refine ⟨common_step h hc (fun a ha hi => hout a (fun j hj hq => hi ⟨e₁, j, h1, h1', hj, hq⟩)
      (fun j hj hq => hi ⟨e₂, j, h2, h2', hj, hq⟩) ha)
    (fun s hs t ht => hkeepm _ (hsv s hs t ht))
    (fun j hj => by
      have := hm.mem 2 j (by omega) (by simpa [envR, entryEnv, Env.size] using hj)
      simp only [envR, entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero, hf2] at this
      rw [this]; rfl)
    (regs_frame (regs := [(mh.reg (Fin.ofNat 32 lo) - w 11, 24), (mh.reg (Fin.ofNat 32 hi) - w 12, 24),
      (mh.reg 2, c.fs)]) hc hm rfl hsp hs0 hkeep), ?_, hkeepm⟩
  intro e he o ho
  dsimp only
  by_cases c1 : e = e₁
  · subst c1; rw [if_pos rfl]; exact hw1 o ho
  · rw [if_neg c1]
    by_cases c2 : e = e₂
    · subst c2; rw [if_pos rfl]; exact hw2 o ho
    · rw [if_neg c2, hout _ (fun j hj => addr_ne hfit he h1' ho hj (by omega))
        (fun j hj => addr_ne hfit he h2' ho hj (by omega))
        (fun j hj => slice_ne_frame h he ho hj)]
      exact hs e he o ho

/-- `step_swap` on elements `lo + i` and `lo + (L-1-i)` of `revAt … i 0 F`. -/
theorem items_rev {m mh : Machine} {lo L i : Nat} {F : Nat → Nat → Byte} (hi : 2 * i + 2 ≤ L)
    (h : Items m mh fun e o => if e = lo + i then revAt lo L i 0 F (lo + (L - 1 - i)) o
      else if e = lo + (L - 1 - i) then revAt lo L i 0 F (lo + i) o else revAt lo L i 0 F e o) :
    Items m mh (revAt lo L (i + 1) 0 F) :=
  h.congr fun e _ o _ => (revAt_swap F hi e o).symm

/-! ## Region facts and cut facts -/

section
variable {c : Cfg} {m : Machine}

theorem frame_align (h : PreAt c img m) : (frame c m).toNat % 16 = 0 := by
  have := (pre_frame h).1
  have := (pre_frame h).2.2.2
  have := h.2.1.1
  have := c.fs_align
  omega

theorem frame_ok (h : PreAt c img m) : RegionOk ((frame c m, c.fs), frameR c.fs) := by
  obtain ⟨hf, hlo, hhi, hsp⟩ := pre_frame h
  refine ⟨by simp [frameR], frame_align h, ?_⟩
  simp [frameR, Machine.writable, Machine.inRange]; unfold Layout.ramLo Layout.ramHi at *; omega

theorem elem_addr (h : PreAt c img m) {e : Nat} (he : e < bE m) :
    (ptr m + w (24 * e)).toNat = (ptr m).toNat + 24 * e := by
  have := elem_lt (E := 24) he (show 0 < 24 by omega)
  exact toNat_add_ofNat (by have := pre_hfit h; omega)

theorem elem_ok (h : PreAt c img m) {e : Nat} (he : e < bE m) (R : Region) (hs : R.size = some 24)
    (ha : R.align = 1) : RegionOk ((ptr m + w (24 * e), 24), R) := by
  have hi := pre_items h
  have := elem_lt (E := 24) he (show 23 < 24 by omega)
  refine ⟨by simp [hs], by simp [ha, Nat.mod_one], ?_⟩
  rw [elem_addr h he]
  split <;> simp [Machine.writable, Machine.readable, Machine.inRange] <;>
    unfold Layout.ramLo Layout.ramHi at * <;> omega

end

theorem cut0_facts {c : Cfg} {m : Machine} (h : PreAt c img m) :
    Env.WF (env0 c m) (S0 c) ∧ Match (env0 c m) (S0 c) m := by
  have hh := h
  obtain ⟨-, hst, -, hr1, hp1, hr2, hp2, -, -, -, -, -, -, hd12, hd1f, hd2f, -⟩ := hh
  refine ⟨entry_wf (m := m) [((m.reg 11, 16), rangeR), ((m.reg 12, 16), rangeR),
      ((m.reg 2 - w c.fs, c.fs), frameR c.fs)] ?_ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl)
    · exact ⟨by simp [rangeR], by simp [rangeR, Nat.mod_one], by simpa [rangeR] using hr1⟩
    · exact ⟨by simp [rangeR], by simp [rangeR, Nat.mod_one], by simpa [rangeR] using hr2⟩
    · exact frame_ok h
  · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    exact ⟨⟨hd12, hd1f⟩, hd2f, fun _ h => h.elim⟩
  · refine match_ovL ?_ (fun r j hr hj => ?_) (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl) <;> simp [Sym.eval, entryEnv, Env.base]
      exact BitVec.sub_add_cancel _ _
    · simp at hr
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
      · simpa [entryEnv, Env.base] using hp1 j (by simpa [entryEnv, Env.size] using hj)
      · simpa [entryEnv, Env.base] using hp2 j (by simpa [entryEnv, Env.size] using hj)
      · have hj' : j < c.fs := by simpa [entryEnv, Env.size] using hj
        have := hst.2.2.2 (cs + j) (by unfold stk; omega)
        simp only [entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
        rw [show m.reg 2 - w c.fs = frame c m from rfl, frame_eq_low]; exact this

/-- An `SP` cut: the frame at `sp` (`s0 = sp + fs`) and the element `e` at register `r`. -/
theorem cutP_facts {c : Cfg} {m mh : Machine} {G : Nat → Nat → Byte} {r e : Nat}
    (h : PreAt c img m) (hc : Common c img m mh) (hs : Items m mh G)
    (he : e < bE m) (hr : mh.reg (Fin.ofNat 32 r) = ptr m + w (24 * e)) :
    Env.WF (envP c r mh) (SP c r) ∧ Match (envP c r mh) (SP c r) mh := by
  obtain ⟨-, h2, h8, -, -, hpres, -⟩ := hc
  have hfit := pre_hfit h
  have hd := pre_disj h
  refine ⟨?_, ?_⟩
  · have := entry_wf (m := mh) (ov := ovL [(2, .ptr 0 0), (8, .ptr 0 c.fs), (r, .ptr 1 0)])
      (ks := []) [((mh.reg 2, c.fs), frameR c.fs), ((mh.reg (Fin.ofNat 32 r), 24), elemR)] ?_ ?_
    · exact this
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl)
      · rw [h2]; exact frame_ok h
      · rw [hr]; exact elem_ok h he _ rfl rfl
    · rw [List.map_cons, List.map_cons, List.map_nil, List.pairwise_pair, h2, hr]
      unfold Disjoint at hd ⊢
      rw [elem_addr h he]
      have := elem_lt (E := 24) he (show 23 < 24 by omega)
      simp only at hd ⊢
      omega
  · refine match_ovL ?_ (fun k j hk hj => ?_) (by simp)
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · simp [Sym.eval, entryEnv, Env.base]
      · simp only [Sym.eval, entryEnv, Env.base, List.getD_cons_zero, Fin.reduceOfNat]
        rw [h8, h2]; exact s0_eval c _
      · simp [Sym.eval, entryEnv, Env.base]
    · simp at hk
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · simp only [entryEnv, Env.base, Env.size, List.getD_cons_zero] at hj ⊢
        rw [h2]; exact hpres j hj
      · simp only [entryEnv, Env.base, Env.size, List.getD_cons_succ, List.getD_cons_zero] at hj ⊢
        rw [hr, items_add, hs e he j hj]; rfl

theorem cutF_facts {c : Cfg} {m mh : Machine} (h : PreAt c img m) (hc : Common c img m mh) :
    Env.WF (envF c mh) (SF c) ∧ Match (envF c mh) (SF c) mh := by
  obtain ⟨-, h2, h8, -, -, hpres, -⟩ := hc
  refine ⟨?_, ?_⟩
  · have := entry_wf (m := mh) (ov := ovL [(2, .ptr 0 0), (8, .ptr 0 c.fs)]) (ks := [])
      [((mh.reg 2, c.fs), frameR c.fs)] ?_ (by simp)
    · exact this
    · simp only [List.mem_singleton]
      rintro p rfl; rw [h2]; exact frame_ok h
  · refine match_ovL ?_ (fun k j hk hj => ?_) (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl)
      · simp [Sym.eval, entryEnv, Env.base]
      · simp only [Sym.eval, entryEnv, Env.base, List.getD_cons_zero, Fin.reduceOfNat]
        rw [h8, h2]; exact s0_eval c _
    · simp at hk; subst hk
      simp only [entryEnv, Env.base, Env.size, List.getD_cons_zero] at hj ⊢
      rw [h2]; exact hpres j hj

/-- An `SR` cut: elements `e₁ ≠ e₂` at `lo - 11`, `hi - 12`, and the frame. -/
theorem cutR_facts {c : Cfg} {m mh : Machine} {G : Nat → Nat → Byte} {lo hi e₁ e₂ : Nat}
    (h : PreAt c img m) (hc : Common c img m mh) (hs : Items m mh G) (h1 : e₁ < bE m) (h2' : e₂ < bE m)
    (hne : e₁ ≠ e₂)
    (hlo : mh.reg (Fin.ofNat 32 lo) = ptr m + w (24 * e₁ + 11))
    (hhi : mh.reg (Fin.ofNat 32 hi) = ptr m + w (24 * e₂ + 12)) :
    Env.WF (envR c lo hi mh) (SR c lo hi) ∧ Match (envR c lo hi mh) (SR c lo hi) mh := by
  obtain ⟨-, h2, h8, -, -, hpres, -⟩ := hc
  have hd := pre_disj h
  have b1 := elem_base h h1 (by omega) hlo
  have b2 := elem_base h h2' (by omega) hhi
  refine ⟨?_, ?_⟩
  · have := entry_wf (m := mh)
      (ov := ovL [(lo, .ptr 0 11), (hi, .ptr 1 12), (2, .ptr 2 0), (8, .ptr 2 c.fs)]) (ks := [])
      [((mh.reg (Fin.ofNat 32 lo) - w 11, 24), elemW), ((mh.reg (Fin.ofNat 32 hi) - w 12, 24), elemW),
        ((mh.reg 2, c.fs), frameR c.fs)] ?_ ?_
    · exact this
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl)
      · rw [b1]; exact elem_ok h h1 _ rfl rfl
      · rw [b2]; exact elem_ok h h2' _ rfl rfl
      · rw [h2]; exact frame_ok h
    · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
      rw [b1, b2, h2]
      unfold Disjoint at hd ⊢
      simp only at hd ⊢
      rw [elem_addr h h1, elem_addr h h2']
      have := Nat.mul_le_mul_left 24 (show e₁ + 1 ≤ bE m by omega)
      have := Nat.mul_le_mul_left 24 (show e₂ + 1 ≤ bE m by omega)
      refine ⟨⟨?_, by omega⟩, by omega, fun _ h => h.elim⟩
      rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · left; have := Nat.mul_le_mul_left 24 hl; omega
      · right; have := Nat.mul_le_mul_left 24 hl; omega
  · refine match_ovL ?_ (fun k j hk hj => ?_) (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl | rfl)
      · simp only [Sym.eval, entryEnv, Env.base, List.getD_cons_zero]
        rw [show BitVec.ofInt 64 11 = w 11 from rfl]; exact BitVec.sub_add_cancel _ _
      · simp only [Sym.eval, entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
        rw [show BitVec.ofInt 64 12 = w 12 from rfl]; exact BitVec.sub_add_cancel _ _
      · simp [Sym.eval, entryEnv, Env.base]
      · simp only [Sym.eval, entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero,
          Fin.reduceOfNat]
        rw [h8, h2]; exact s0_eval c _
    · simp at hk
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · simp only [entryEnv, Env.base, Env.size, List.getD_cons_zero] at hj ⊢
        rw [b1, items_add, hs e₁ h1 j hj]; rfl
      · simp only [entryEnv, Env.base, Env.size, List.getD_cons_succ, List.getD_cons_zero] at hj ⊢
        rw [b2, items_add, hs e₂ h2' j hj]; rfl
      · simp only [entryEnv, Env.base, Env.size, List.getD_cons_succ, List.getD_cons_zero] at hj ⊢
        rw [h2]; exact hpres j hj

theorem cutE_facts {c : Cfg} {m mh : Machine} (h : PreAt c img m) (hc : Common c img m mh) :
    Env.WF (envE c m mh) (SE c) ∧ Match (envE c m mh) (SE c) mh := by
  obtain ⟨-, h2, -, -, hsv, hpres, -⟩ := hc
  have hwf := entry_wf (m := mh) (ov := ovL [(2, .ptr 0 0)]) (ks := knownE c)
    [((frame c m, c.fs), frameR c.fs)] (by simp only [List.mem_singleton]; rintro p rfl; exact frame_ok h)
    (by simp)
  refine ⟨⟨hwf.len, hwf.disjoint, hwf.size, hwf.align, hwf.range⟩, ⟨by simp [SE, entryState],
    fun i => ?_, fun r j hr hj => ?_, fun k hk t ht => ?_⟩⟩
  · rw [show (SE c).reg i.val = if i.val = 0 then .lit 0 else
        ((ovL [(2, Sym.ptr 0 0)]) i.val).getD (.var i.val) from entryState_reg _ _ _ i]
    by_cases h0 : i.val = 0
    · simp [h0, Sym.eval, Machine.reg]
    · by_cases e2 : i.val = 2
      · have : i = 2 := Fin.ext e2
        subst this
        simp [ovL, Sym.eval, envE, Env.setVars, entryEnv, Env.base, h2]
      · have : ovL [(2, Sym.ptr 0 0)] i.val = none := by
          have : ((2 : Nat) == i.val) = false := by simpa using Ne.symm e2
          simp [ovL, List.find?, this]
        simp only [h0, this, if_false, Option.getD_none, Sym.eval_var]
        rw [envE_vars c m mh _ i.isLt]
        simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]
  · simp [SE, entryState] at hr; subst hr
    have hj' : j < c.fs := by simpa [envE, Env.setVars, entryEnv, Env.size] using hj
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hpres j hj')
    simp [envE, Env.setVars, entryEnv, Env.base, memByte, SE, entryState, Env.byte0, hb]
  · simp only [SE, entryState, knownE, List.mem_map] at hk
    obtain ⟨s, hs, rfl⟩ := hk
    have := hsv s hs t ht
    simp [envE, Env.setVars, entryEnv, Env.byte0, Sym.eval, this]

/-! ## The prologue and the epilogue -/

/-- The entry run: the prologue stores the saved registers in the frame (region 2), after them
the frame writes `ex` (which miss the saved slots); the items are the entry's. -/
theorem entry_step_ex {c : Cfg} {m m' : Machine} {lS : SState} {ex : List Write} (h : PreAt c img m)
    (hae : AeLessThan.Contract img) (hro : img.RoRange)
    (hm : Match (env0 c m) lS m') (hso : SameOutside (InWritable (env0 c m) (S0 c)) m m')
    (hw : lS.mem = ex ++ c.saved.map fun s => (⟨2, s.1, 8, .var s.2⟩ : Write))
    (hex : (ex.all fun x => c.saved.all fun s => (List.range 8).all fun t => !x.covers 2 (s.1 + t)) = true)
    (hr : lS.regions.length = 3) (hsp : lS.reg 2 = .ptr 2 0) (hs0 : lS.reg 8 = .ptr 2 c.fs)
    (hkeep : keepsB lS c.kept = true) :
    Common c img m m' ∧ Items m m' (items m (ptr m)) := by
  have hk := keeps_of hm (entryEnv_vars_lt _ _) hkeep
  have hb2 : (env0 c m).base 2 = frame c m := by simp [env0, entryEnv, Env.base, frame]
  have hmem : ∀ j < c.fs, m'.mem (frame c m + w j) = some (memByte (env0 c m) lS.mem 2 j) := by
    intro j hj
    rw [← hb2]; exact hm.mem 2 j (by omega) (by simpa [env0, entryEnv, Env.size] using hj)
  refine ⟨⟨fun a b hb => ?_, ?_, ?_, fun i hi => ?_, fun s hs t ht => ?_, fun j hj => ?_,
    fun a ha => ?_, fun j hj => ?_, hae, hro⟩, ?_⟩
  · rw [hso _ (fun hw => by obtain ⟨j, hj, he⟩ := inW_0 hw; exact rodata_ne_frame h hb hj he)]
    exact h.1 a b hb
  · rw [← hm.regs 2]; show Sym.eval _ (lS.reg 2) = _
    rw [hsp]; simp [Sym.eval, env0, entryEnv, Env.base, frame]
  · rw [← hm.regs 8]; show Sym.eval _ (lS.reg 8) = _
    rw [hs0]
    simp only [Sym.eval_ptr, env0, entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
    exact s0_eval c _
  · exact hk i hi
  · have hle := c.saved_le s hs
    have hnone : ex.find? (·.covers 2 (s.1 + t)) = none := by
      rw [List.find?_eq_none]
      intro x hx
      have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hex x hx) s hs) t
        (List.mem_range.mpr ht)
      simpa using this
    rw [hmem _ (by omega), hw]
    have e : memByte (env0 c m) (ex ++ c.saved.map fun s => (⟨2, s.1, 8, .var s.2⟩ : Write)) 2 (s.1 + t) =
        memByte (env0 c m) (c.saved.map fun s => (⟨2, s.1, 8, .var s.2⟩ : Write)) 2 (s.1 + t) := by
      unfold memByte; rw [List.find?_append, hnone, Option.none_or]
    rw [e, memByte_slot _ _ _ _ c.saved_disj hs ht]
    rfl
  · rw [hmem j hj]; rfl
  · apply hso
    intro hw'
    obtain ⟨j, hj, rfl⟩ := inW_0 hw'
    exact ha (in_frame h hj)
  · rw [hso _ (fun hw' => by
      obtain ⟨j', hj', he⟩ := inW_0 hw'
      exact low_ne_frame h hj hj' he)]
    have := h.2.1.2.2.2 j (by unfold stk; omega)
    exact this
  · refine (slice_bytesOf h.2.2.2.2.2.2.2.2.2.2.2.1).keep fun e he o ho => hso _ fun hw' => ?_
    obtain ⟨j, hj, he'⟩ := inW_0 hw'
    exact slice_ne_frame h he ho hj he'

/-- The items of `m'` are `G` on `[0, bE)`: their window. -/
theorem win_items {m m' : Machine} {G : Nat → Nat → Byte} (hs : Items m m' G) {lo : Nat} :
    win (items m' (ptr m)) lo (bE m) = win G lo (bE m) :=
  win_congr fun e _ he => el_congr fun o ho => by
    simp only [items, bytesOf]; rw [hs e he o ho]; rfl

theorem pre_sorted {c : Cfg} {m : Machine} (h : PreAt c img m) :
    Sorted (c.key m) (X m) ∧ Sorted (c.key m) (Y m) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hx, hy, -⟩ := h
  exact ⟨hx, hy⟩

theorem xy_win {c : Cfg} {m : Machine} (h : PreAt c img m) :
    win (items m (ptr m)) (aS m) (bE m) = X m ++ Y m := by
  obtain ⟨h1, h2, h3⟩ := pre_runs h
  rw [win_split h1 (by omega)]; unfold X Y; rw [h2]

/-- The epilogue's return is `Post`. -/
theorem epi_post {c : Cfg} {m mh m' : Machine} {lS : SState} {G : Nat → Nat → Byte}
    (h : PreAt c img m) (hc : Common c img m mh) (hs : Items m mh G)
    (hmg : MergeOf (c.key m) (X m) (Y m) (win G (aS m) (bE m)))
    (hm : Match (envE c m mh) lS m') (hso : SameOutside (InWritable (envE c m mh) (SE c)) mh m')
    (hpc : m'.pc = (Sym.bin .and (.var 33) (.lit 18446744073709551614)).eval (envE c m mh))
    (hregs : retRegsB c lS = true) : Post c m m' := by
  obtain ⟨-, h2, -, hkept, -, -, hout, -⟩ := hc
  have hv : ∀ i, 32 ≤ i → (envE c m mh).vars i = m.reg (Fin.ofNat 32 (i - 32)) := by
    intro i hi; simp [envE, Env.setVars, hi]
  simp only [retRegsB, Bool.and_eq_true, beq_iff_eq] at hregs
  obtain ⟨hsp, hcs⟩ := hregs
  have hs' : Items m m' G := hs.keep fun e he o ho => hso _ fun hw => by
    obtain ⟨j, hj, he'⟩ := inW_E hw
    exact slice_ne_frame h he ho hj he'
  refine ⟨⟨?_, fun i hi => ?_⟩, fun a ha => ?_, ?_⟩
  · rw [hpc]; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval]
    rw [hv 33 (by omega)]; rfl
  · have := List.all_eq_true.mp hcs i hi
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
      List.contains_iff_mem] at this
    rw [← hm.regs i]
    have e : Fin.ofNat 32 i.val = i := Fin.ext (by simp [Fin.ofNat])
    rcases this with (h2' | ⟨-, he⟩) | ⟨hk, he⟩
    · have : i = 2 := Fin.ext h2'
      subst this
      show Sym.eval _ (lS.reg 2) = _
      rw [hsp]
      simp only [Sym.eval_ptr, envE, Env.setVars, entryEnv, Env.base, List.getD_cons_zero]
      unfold frame; rw [BitVec.ofInt_natCast]; exact BitVec.sub_add_cancel _ _
    · rw [he, Sym.eval_var, hv _ (by omega), show 32 + i.val - 32 = i.val by omega, e]
    · rw [he, Sym.eval_var, envE_vars c m mh _ i.isLt, e]
      have := hkept _ hk
      rw [e] at this
      exact this
  · rw [hso a fun hw => by
      obtain ⟨j, hj, rfl⟩ := inW_E hw
      exact ha (in_frame h hj)]
    exact hout a ha
  · rw [win_items hs']; exact hmg

/-! ## The rounds -/

section
variable {c : Cfg} {m : Machine} {G : Nat → Nat → Byte}

theorem round_init (h : PreAt c img m) : Round c m (items m (ptr m)) (aS m) (aE m) := by
  obtain ⟨h1, h2, h3⟩ := pre_runs h
  have hs := pre_sorted h
  refine ⟨Nat.le_refl _, h1, by omega, ?_⟩
  rw [win_nil (Nat.le_refl _), show win (items m (ptr m)) (aE m) (bE m) = Y m by unfold Y; rw [h2]]
  exact inv_init hs.1 hs.2

theorem round_sortedA {as ae : Nat} (hR : Round c m G as ae) : Sorted (c.key m) (win G as ae) :=
  hR.2.2.2.2.2.1

theorem round_sortedB {as ae : Nat} (hR : Round c m G as ae) : Sorted (c.key m) (win G ae (bE m)) :=
  hR.2.2.2.2.2.2.1

theorem round_done {as ae : Nat} (hR : Round c m G as ae) (h : as = ae ∨ ae = bE m) :
    MergeOf (c.key m) (X m) (Y m) (win G (aS m) (bE m)) := by
  obtain ⟨h1, h2, h3, hinv⟩ := hR
  have := inv_done hinv (by
    rcases h with e | e
    · left; exact win_nil (by omega)
    · right; exact win_nil (by omega))
  rwa [← win_split h1 h2, ← win_split (by omega) h3] at this

theorem first_empty {key : List Byte → List Byte} {v : List Byte} {lo hi : Nat} (h : lo = hi) :
    First key G v lo hi hi 0 := by
  subst h; simpa using first_init (key := key) (G := G) (v := v) (Nat.le_refl lo)

theorem join_of_mid {as ae mid : Nat} (hM : MidR c m G as ae mid) :
    JoinR c m (R3 G as ae mid) (as + (mid - ae)) mid := by
  obtain ⟨⟨h1, h2, h3, hinv⟩, has, hf1, hf2, hf3, hf4⟩ := hM
  simp only [Nat.add_zero] at hf2 hf4
  rw [R3_rot h2 hf1]
  have hwr := win_rot (lo := as) (a := ae - as) (n := mid - as) G (by omega)
  rw [show as + (mid - as) = mid by omega, show as + (ae - as) = ae by omega] at hwr
  rw [win_split (show as ≤ as + (mid - ae) by omega) (show as + (mid - ae) ≤ mid by omega)] at hwr
  obtain ⟨hw1, hw2⟩ := List.append_inj hwr (by simp only [length_win]; omega)
  have hout1 : win (rot as (ae - as) (mid - as) G) (aS m) as = win G (aS m) as :=
    win_congr fun e _ he => el_rot_out G (by omega)
  have hout2 : win (rot as (ae - as) (mid - as) G) mid (bE m) = win G mid (bE m) :=
    win_congr fun e he _ => el_rot_out G (by omega)
  have ha0 : el (rot as (ae - as) (mid - as) G) (as + (mid - ae)) = el G as := el_eq fun o _ => by
    simp only [rot]; rw [if_pos (by omega)]
    congr 1
    rw [show as + (mid - ae) - as + (ae - as) = mid - as by omega, Nat.mod_self]; rfl
  rw [win_cons has, win_split hf1 hf2] at hinv
  have hB : ∀ b ∈ win G ae mid, ltBy (c.key m) b (el G as) = true := by
    intro b hb; obtain ⟨e, he1, he2, rfl⟩ := mem_win.mp hb; exact hf3 e he1 he2
  have hinv' := inv_first hinv hB
  rw [← win_cons has] at hinv'
  refine ⟨⟨by omega, by omega, hf2, ?_⟩, by omega, fun i hi1 hi2 => ?_⟩
  · rw [win_split (show aS m ≤ as by omega) (show as ≤ as + (mid - ae) by omega), hout1, hw1, hw2,
      hout2]
    exact hinv'
  · rw [ha0, el_rot_out G (by omega)]; exact hf4 i hi1 hi2

theorem last_curr {as ae curr : Nat} (hl : Last (c.key m) G (el G as) as ae curr 0) (has : as < ae) :
    as + 1 ≤ curr := by
  obtain ⟨h1, h2, -, h4⟩ := hl
  rcases Nat.lt_or_ge as curr with h | h
  · omega
  · have := h4 as (by omega) has
    rw [show ltBy (c.key m) (el G as) (el G as) = false from leBy_refl _] at this
    exact absurd this (by simp)

theorem round_of_last {as ae curr : Nat} (hJ : JoinR c m G as ae)
    (hl : Last (c.key m) G (el G as) as ae curr 0) (hlt : ae < bE m) : Round c m G curr ae := by
  have hc := last_curr hl hJ.2.1
  obtain ⟨⟨h1, h2, h3, hinv⟩, has, hb⟩ := hJ
  obtain ⟨-, hl2, hl3, -⟩ := hl
  simp only [Nat.add_zero] at hl2
  rw [win_cons has, win_split (show as + 1 ≤ curr by omega) hl2, win_cons hlt] at hinv
  have := inv_last (A₁ := win G (as + 1) curr) hinv (fun a ha => by
    obtain ⟨e, he1, he2, rfl⟩ := mem_win.mp ha; exact hl3 e (by omega) he2) (hb ae (Nat.le_refl _) hlt)
  rw [← win_cons hlt, ← win_cons (show as < curr by omega), ← win_split (by omega) (by omega)] at this
  exact ⟨by omega, hl2, h3, this⟩

end

/-! ## The comparator call -/

/-- The comparator's key of element `e` (its bytes `4 … 23`). -/
theorem key_el (G : Nat → Nat → Byte) (e : Nat) :
    AeLessThan.key (el G e) = (List.range 20).map fun j => G e (4 + j) := by
  apply List.ext_getElem
  · simp [AeLessThan.key, el, AeLessThan.off, AeLessThan.klen]
  · intro j h1 h2
    simp [AeLessThan.key, el, AeLessThan.off, AeLessThan.klen, Nat.add_comm]

theorem keyAt_eq {mh : Machine} {p : Word} {g : Nat → Byte}
    (h : ∀ j < 20, mh.mem (p + w (4 + j)) = some (g j)) :
    AeLessThan.keyAt mh p = (List.range 20).map g := by
  unfold AeLessThan.keyAt
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  simp only [AeLessThan.off, AeLessThan.w]
  rw [h j hj]; rfl

theorem keyAt_items {m mh : Machine} {G : Nat → Nat → Byte} {e : Nat} (hs : Items m mh G)
    (he : e < bE m) : AeLessThan.keyAt mh (ptr m + w (24 * e)) = AeLessThan.key (el G e) := by
  rw [key_el]; apply keyAt_eq; intro j hj
  rw [items_add]; exact hs e he (4 + j) (by omega)

theorem keyAt_copy {mh : Machine} {f : Word} {G : Nat → Nat → Byte} {e d : Nat}
    (hc : ∀ j < 24, mh.mem (f + w (d + j)) = some (G e j)) :
    AeLessThan.keyAt mh (f + w d) = AeLessThan.key (el G e) := by
  rw [key_el]; apply keyAt_eq; intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc (4 + j) (by omega)

section
variable {c : Cfg} {m mh : Machine}

theorem fieldOk_item (h : PreAt c img m) {G : Nat → Nat → Byte} (hs : Items m mh G) {e : Nat}
    (he : e < bE m) : AeLessThan.FieldOk mh (ptr m + w (24 * e)) := by
  have hfit := pre_hfit h
  have hi := pre_items h
  have := elem_lt (E := 24) he (show 23 < 24 by omega)
  refine ⟨?_, fun j hj => ?_⟩
  · rw [show ptr m + w (24 * e) + AeLessThan.w AeLessThan.off = ptr m + w (24 * e + 4) from items_add,
      slice_addr24 hfit he (by omega)]
    simp [Machine.readable, Machine.inRange, AeLessThan.klen]; unfold Layout.ramLo Layout.ramHi at *
    omega
  · rw [show ptr m + w (24 * e) + AeLessThan.w AeLessThan.off + AeLessThan.w j =
      ptr m + w (24 * e + (4 + j)) by simp only [AeLessThan.w, AeLessThan.off]; rw [items_add,
        BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]]
    rw [hs e he (4 + j) (by simp [AeLessThan.klen] at hj; omega)]; rfl

theorem fieldOk_copy (h : PreAt c img m) (hc : Common c img m mh) {d : Nat} (hd : d + 24 ≤ c.fs) :
    AeLessThan.FieldOk mh (frame c m + w d) := by
  obtain ⟨hf, hlo, hhi, hsp⟩ := pre_frame h
  refine ⟨?_, fun j hj => ?_⟩
  · rw [show frame c m + w d + AeLessThan.w AeLessThan.off = frame c m + w (d + 4) by
      simp only [AeLessThan.w, AeLessThan.off]; rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      frame_addr h (by omega)]
    simp [Machine.readable, Machine.inRange, AeLessThan.klen]; unfold Layout.ramLo Layout.ramHi at *
    omega
  · rw [show frame c m + w d + AeLessThan.w AeLessThan.off + AeLessThan.w j =
      frame c m + w (d + 4 + j) by simp only [AeLessThan.w, AeLessThan.off]; rw [BitVec.add_assoc,
        BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]]
    exact hc.2.2.2.2.2.1 _ (by simp [AeLessThan.klen] at hj; omega)

theorem item_field (h : PreAt c img m) {e : Nat} (he : e < bE m) :
    (ptr m + w (24 * e) + AeLessThan.w AeLessThan.off).toNat = (ptr m).toNat + 24 * e + 4 := by
  rw [show ptr m + w (24 * e) + AeLessThan.w AeLessThan.off = ptr m + w (24 * e + 4) from items_add,
    slice_addr24 (pre_hfit h) he (by omega)]; omega

theorem copy_field (h : PreAt c img m) {d : Nat} (hd : d + 24 ≤ c.fs) :
    (frame c m + w d + AeLessThan.w AeLessThan.off).toNat = (frame c m).toNat + d + 4 := by
  rw [show frame c m + w d + AeLessThan.w AeLessThan.off = frame c m + w (d + 4) by
    simp only [AeLessThan.w, AeLessThan.off]; rw [BitVec.add_assoc, ← BitVec.ofNat_add],
    frame_addr h (by omega)]; omega

theorem callee_stack (h : PreAt c img m) (hc : Common c img m mh) : StackOk mh AeLessThan.fs := by
  have h2 : mh.reg 2 = frame c m := hc.2.1
  obtain ⟨hl, hlo, hfl⟩ := pre_low h
  obtain ⟨hf, hflo, hhi, hsp⟩ := pre_frame h
  refine ⟨by rw [h2]; exact frame_align h, by rw [h2]; simp only [AeLessThan.fs, cs] at *; omega,
    by rw [h2]; unfold Layout.ramHi at *; omega, fun j hj => ?_⟩
  rw [h2, show BitVec.ofNat 64 AeLessThan.fs = w cs from rfl, low_frame]
  exact hc.2.2.2.2.2.2.2.1 j hj

theorem callee_frame (hc : Common c img m mh) : AeLessThan.frame mh = low c m := by
  unfold AeLessThan.frame; rw [hc.2.1]; exact low_frame c m

/-- The comparator's `Pre` at a `binaryFirst` call: `a0` = item `e`, `a1` = the copy at `d`. -/
theorem callee_preF (h : PreAt c img m) (hc : Common c img m mh) {G : Nat → Nat → Byte} (hs : Items m mh G)
    {e d : Nat} (he : e < bE m) (hd : d + 24 ≤ c.fs) (hra : RetAligned mh)
    (h10 : mh.reg 10 = ptr m + w (24 * e)) (h11 : mh.reg 11 = frame c m + w d) :
    AeLessThan.PreAt img mh ∧ AeLessThan.Contract img := by
  have hdj := pre_disj h
  have hdl := pre_disjL h
  have hl := pre_low h
  have := elem_lt (E := 24) he (show 23 < 24 by omega)
  refine ⟨⟨hc.1, callee_stack h hc, hra, by rw [h10]; exact fieldOk_item h hs he,
    by rw [h11]; exact fieldOk_copy h hc hd, ?_, ?_, ?_⟩, hc.2.2.2.2.2.2.2.2.1⟩ <;>
    unfold Disjoint at * <;> simp only at * <;>
    simp only [h10, h11, callee_frame hc, item_field h he, copy_field h hd, AeLessThan.klen,
      AeLessThan.fs, stk, cs] at * <;> omega

/-- The comparator's `Pre` at a `binaryLast` call: `a0` = the copy at `d`, `a1` = item `e`. -/
theorem callee_preL (h : PreAt c img m) (hc : Common c img m mh) {G : Nat → Nat → Byte} (hs : Items m mh G)
    {e d : Nat} (he : e < bE m) (hd : d + 24 ≤ c.fs) (hra : RetAligned mh)
    (h10 : mh.reg 10 = frame c m + w d) (h11 : mh.reg 11 = ptr m + w (24 * e)) :
    AeLessThan.PreAt img mh ∧ AeLessThan.Contract img := by
  have hdj := pre_disj h
  have hdl := pre_disjL h
  have hl := pre_low h
  have := elem_lt (E := 24) he (show 23 < 24 by omega)
  refine ⟨⟨hc.1, callee_stack h hc, hra, by rw [h10]; exact fieldOk_copy h hc hd,
    by rw [h11]; exact fieldOk_item h hs he, ?_, ?_, ?_⟩, hc.2.2.2.2.2.2.2.2.1⟩ <;>
    unfold Disjoint at * <;> simp only at * <;>
    simp only [h10, h11, callee_frame hc, item_field h he, copy_field h hd, AeLessThan.klen,
      AeLessThan.fs, stk, cs] at * <;> omega

/-- Across the comparator: `Common` again, memory outside its frame unchanged. -/
theorem common_call {m'' : Machine} (h : PreAt c img m) (hc : Common c img m mh)
    (hkept : ∀ i ∈ c.kept, Fin.ofNat 32 i ∈ calleeSaved)
    (hpost : AeLessThan.Post mh m'' ∧ Fn.Preserved mh m'') :
    Common c img m m'' ∧ ∀ a, ¬ InRange (low c m) cs a → m''.mem a = mh.mem a := by
  obtain ⟨⟨⟨-, hregs⟩, hso, -⟩, hpres, hlow⟩ := hpost
  have hout : ∀ a, ¬ InRange (low c m) cs a → m''.mem a = mh.mem a := fun a ha =>
    hso a (by rw [callee_frame hc]; exact ha)
  obtain ⟨hl, hlo, hfl⟩ := pre_low h
  have hnf : ∀ j < c.fs, ¬ InRange (low c m) cs (frame c m + w j) := fun j hj hin => by
    unfold InRange at hin; rw [frame_addr h hj] at hin; omega
  obtain ⟨hro, h2, h8, hk, hsv, hfp, hw, hcp, hae, hri⟩ := hc
  refine ⟨⟨fun a b hb => ?_, ?_, ?_, fun i hi => ?_, fun s hs t ht => ?_, fun j hj => ?_,
    fun a ha => ?_, fun j hj => hpres _ (hcp j hj), hae, hri⟩, hout⟩
  · have := Image.RoRange.range hb
    rw [hlow _ (by
      rw [BitVec.toNat_ofNat]; unfold Layout.rodataHi at this; unfold Layout.ramLo; omega)]
    exact hro a b hb
  · rw [hregs 2 (by decide)]; exact h2
  · rw [hregs 8 (by decide)]; exact h8
  · rw [hregs _ (hkept i hi)]; exact hk i hi
  · rw [hout _ (hnf _ (by have := c.saved_le s hs; omega))]; exact hsv s hs t ht
  · rw [hout _ (hnf j hj)]; exact hfp j hj
  · rw [hout a fun hin => ha (Or.inr (by unfold InRange at hin ⊢; unfold stk; omega))]; exact hw a ha

theorem items_call {m'' : Machine} (h : PreAt c img m) {G : Nat → Nat → Byte} (hs : Items m mh G)
    (hout : ∀ a, ¬ InRange (low c m) cs a → m''.mem a = mh.mem a) : Items m m'' G :=
  hs.keep fun e he o ho => hout _ fun hin => by
    have hdl := pre_disjL h
    have := elem_lt (E := 24) he ho
    unfold InRange at hin; unfold Disjoint at hdl; simp only [stk] at hdl
    rw [slice_addr24 (pre_hfit h) he ho] at hin; omega

theorem frame_call {m'' : Machine} (h : PreAt c img m)
    (hout : ∀ a, ¬ InRange (low c m) cs a → m''.mem a = mh.mem a) {j : Nat} (hj : j < c.fs) :
    m''.mem (frame c m + w j) = mh.mem (frame c m + w j) :=
  hout _ fun hin => by
    have := (pre_low h).2.2
    unfold InRange at hin; rw [frame_addr h hj] at hin; omega

end

/-! ## Loads of the copy's environments -/

theorem init_P {c : Cfg} {r : Nat} {mh : Machine} {f : Word} {off : Nat} {v : Word}
    (h2 : mh.reg 2 = f) (hv : FrameU64 mh f off v) : (Sym.init 0 off 8).eval (envP c r mh) = v :=
  init_entry (by show FrameU64 mh (mh.reg 2) off v; rw [h2]; exact hv)

theorem init_R {c : Cfg} {lo hi : Nat} {mh : Machine} {f : Word} {off : Nat} {v : Word}
    (h2 : mh.reg 2 = f) (hv : FrameU64 mh f off v) : (Sym.init 2 off 8).eval (envR c lo hi mh) = v :=
  init_entry (by show FrameU64 mh (mh.reg 2) off v; rw [h2]; exact hv)

end ZesuExec.Fn.MergeInPlace.C9098
