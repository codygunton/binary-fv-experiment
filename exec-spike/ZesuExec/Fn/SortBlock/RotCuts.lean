import ZesuExec.Fn.Rotate.Spec
import ZesuExec.Vc.Form
import ZesuExec.Vc.Facts
import ZesuExec.Fn.Stage
import ZesuExec.Vc.Goals

/-!
# `std.sort.block.block` copies: the cut states and leaf lemmas they share with `mem.rotate`

The copy-independent part of `Fn/Rotate/Cuts.lean` (the states `SO` and `SI lo hi`, their
environments, the register lemmas `reg_at`, `keeps_of`, the slot lemmas `find_slot`,
`memByte_slot`, the word rewrites), with the same names under `SortBlock.Rotate`, so that the
copies' `Rotate.reg_at`, `Rotate.SO`, … resolve here and the copies import no module of another
function but its `Spec.lean` (programme plan S38.5).
-/

namespace ZesuExec.Fn.SortBlock.Rotate
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Machine
open ZesuExec.Fn.Rotate (SliceIs revAt rev revAt_next revAt_full elem_lt)

/-- `n` as a word. -/
abbrev w (n : Nat) : Word := BitVec.ofNat 64 n

/-- Register `r` holds `v`, for every pair `(r, v)`. -/
def RegsAre (mh : Machine) : List (Nat × Word) → Prop
  | [] => True
  | (r, v) :: rest => mh.reg (Fin.ofNat 32 r) = v ∧ RegsAre mh rest

/-! ## Cut states and environments -/

def frameR (fs : Nat) : Region := ⟨some fs, 16, true⟩
def byteR : Region := ⟨some 1, 1, true⟩

def SO : SState := entryState (fun _ => none) [] []
def ovI (lo hi : Nat) (i : Nat) : Option Sym :=
  if i = lo then some (.ptr 0 0) else if i = hi then some (.ptr 1 0) else none
def SI (lo hi : Nat) : SState := entryState (ovI lo hi) [byteR, byteR] []

def envO (mh : Machine) : Env := entryEnv mh []
def envI (lo hi : Nat) (mh : Machine) : Env :=
  entryEnv mh [(mh.reg (Fin.ofNat 32 lo), 1), (mh.reg (Fin.ofNat 32 hi), 1)]

theorem slice_addr {E n e o : Nat} {p : Word} (hfit : p.toNat + E * n < 2 ^ 64) (he : e < n)
    (ho : o < E) : (p + w (E * e + o)).toNat = p.toNat + (E * e + o) := by
  have := elem_lt he ho
  exact toNat_add_ofNat (by omega)

/-! ## Registers a leaf leaves as they were -/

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

theorem entryEnv_vars_lt (mh : Machine) (rs : List (Word × Nat)) :
    ∀ i < 32, (entryEnv mh rs).vars i = mh.reg (Fin.ofNat 32 i) := fun _ _ => rfl

/-! ## Writable addresses of the cut states -/

theorem size_one_entry {mh : Machine} {rs : List (Word × Nat)} {r j : Nat}
    (hj : j < (entryEnv mh rs).size r) (h1 : ∀ p ∈ rs, p.2 = 1) : j = 0 := by
  simp only [Env.size, entryEnv, List.getD_eq_getElem?_getD] at hj
  cases hr : rs[r]? with
  | none => rw [hr] at hj; simp at hj
  | some p =>
    rw [hr] at hj
    have := h1 p (List.mem_of_getElem? hr)
    simp at hj; omega

theorem inW_I {lo hi : Nat} {mh : Machine} {a : Word} (h : InWritable (envI lo hi mh) (SI lo hi) a) :
    a = mh.reg (Fin.ofNat 32 lo) ∨ a = mh.reg (Fin.ofNat 32 hi) := by
  obtain ⟨r, R, j, hR, -, hj, rfl⟩ := h
  have hj0 : j = 0 := size_one_entry hj (by simp)
  subst hj0
  have hr : r < 2 := by
    rcases Nat.lt_or_ge r 2 with hc | hc
    · exact hc
    · simp [SI, entryState, List.getElem?_eq_none (show [byteR, byteR].length ≤ r by simp; omega)] at hR
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · left; simp [envI, entryEnv, Env.base]
  · right; simp [envI, entryEnv, Env.base]

theorem not_inW_O {mh : Machine} {a : Word} : ¬ InWritable (envO mh) SO a := by
  rintro ⟨r, R, j, hR, -⟩
  simp [SO, entryState] at hR

/-! ## The byte swap of an inner loop -/

/-- The swap's two stores: the byte at `lo` gets the byte at `hi` and back. -/
def swapW : List Write := [⟨1, 0, 1, .init 0 0 1⟩, ⟨0, 0, 1, .init 1 0 1⟩]

theorem swap_mem {lo hi : Nat} {mh m' : Machine} {lS : SState} (hm : Match (envI lo hi mh) lS m')
    (hr : lS.regions.length = 2) (hw : lS.mem = swapW) :
    m'.mem (mh.reg (Fin.ofNat 32 lo)) = some ((mh.mem (mh.reg (Fin.ofNat 32 hi))).getD 0) ∧
    m'.mem (mh.reg (Fin.ofNat 32 hi)) = some ((mh.mem (mh.reg (Fin.ofNat 32 lo))).getD 0) := by
  have h0 := hm.mem 0 0 (by omega) (by simp [envI, entryEnv, Env.size])
  have h1 := hm.mem 1 0 (by omega) (by simp [envI, entryEnv, Env.size])
  rw [hw] at h0 h1
  have hb : ∀ b : Byte, byteOf (ofBytesLE [b]) 0 = b := fun b => byteOf_ofBytesLE [b] (by simp) 0 (by simp)
  simp [memByte, swapW, Write.covers, Sym.eval, byteList, hb, envI, entryEnv, Env.base, Env.byte0] at h0 h1
  exact ⟨h0, h1⟩

/-! ## Reversal ends -/

theorem slice_next {E n lo L i : Nat} {p : Word} {mh : Machine} {G : Nat → Nat → Byte}
    (hs : SliceIs E n p mh (revAt lo L i E G)) (hi : 2 * i + 2 ≤ L) :
    SliceIs E n p mh (revAt lo L (i + 1) 0 G) :=
  hs.congr fun _ _ _ ho => revAt_next G hi ho

theorem slice_end {E n lo L i : Nat} {p : Word} {mh : Machine} {G : Nat → Nat → Byte}
    (hs : SliceIs E n p mh (revAt lo L i E G)) (hi : 2 * i + 2 ≤ L) (he : i + 1 = L / 2) :
    SliceIs E n p mh (rev lo L G) := by
  have := slice_next hs hi
  rw [he, revAt_full] at this; exact this

/-! ## The prologue's saved slots -/

theorem find_slot (v : Nat × Nat → Sym) :
    ∀ (L : List (Nat × Nat)), L.Pairwise (fun x y => x.1 + 8 ≤ y.1 ∨ y.1 + 8 ≤ x.1) →
    ∀ s ∈ L, ∀ t < 8, (L.map fun s => (⟨0, s.1, 8, v s⟩ : Write)).find? (·.covers 0 (s.1 + t)) =
      some ⟨0, s.1, 8, v s⟩
  | [], _, s, hs, _, _ => absurd hs List.not_mem_nil
  | s' :: L, hd, s, hs, t, ht => by
    rw [List.map_cons, List.find?_cons]
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hd
    rcases List.mem_cons.mp hs with rfl | hs
    · have : (⟨0, s.1, 8, v s⟩ : Write).covers 0 (s.1 + t) = true := by
        simp [Write.covers]; omega
      rw [this]
    · have hc : (⟨0, s'.1, 8, v s'⟩ : Write).covers 0 (s.1 + t) = false := by
        have := h1 s hs; simp [Write.covers]; omega
      rw [hc]; exact find_slot v L h2 s hs t ht

theorem memByte_slot (env : Env) (v : Nat × Nat → Sym) (L : List (Nat × Nat))
    (hd : L.Pairwise (fun x y => x.1 + 8 ≤ y.1 ∨ y.1 + 8 ≤ x.1)) {s : Nat × Nat} (hs : s ∈ L)
    {t : Nat} (ht : t < 8) :
    memByte env (L.map fun s => (⟨0, s.1, 8, v s⟩ : Write)) 0 (s.1 + t) = byteOf ((v s).eval env) t := by
  unfold memByte; rw [find_slot v L hd s hs t ht]; simp

/-! ## Cut points -/

theorem cutO_facts {mh : Machine} : Env.WF (envO mh) SO ∧ Match (envO mh) SO mh :=
  ⟨entry_wf (m := mh) [] (by simp) (by simp),
    entry_match (fun _ _ s hs => by simp at hs) (fun r j hr _ => by simp at hr) (by simp)⟩

/-- A register of a leaf's machine as its symbolic value, with a literal index. -/
theorem reg_at {env : Env} {S : SState} {m' : Machine} (hm : Match env S m') (r : Nat)
    (hr : r < 32 := by decide) : m'.reg (Fin.ofNat 32 r) = (S.reg r).eval env := by
  rw [← hm.regs (Fin.ofNat 32 r)]; simp [Fin.ofNat, Nat.mod_eq_of_lt hr]

/-! ## Budgets read off the machine -/

/-- The loop counter in register `r`. -/
def ix (mh : Machine) (r : Nat) : Nat := (mh.reg (Fin.ofNat 32 r)).toNat
/-- The byte index: register `lo` minus the element base in register `base`. -/
def kx (mh : Machine) (lo base : Nat) : Nat :=
  (mh.reg (Fin.ofNat 32 lo) - mh.reg (Fin.ofNat 32 base)).toNat

theorem RegsAre.get {mh : Machine} : ∀ {L : List (Nat × Word)}, RegsAre mh L →
    ∀ {r : Nat} {v : Word}, (r, v) ∈ L → mh.reg (Fin.ofNat 32 r) = v
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (r', v') :: L, ⟨h1, h2⟩, r, v, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; exact h1
    · exact RegsAre.get h2 h

theorem ix_eq {mh : Machine} {r i : Nat} (h : mh.reg (Fin.ofNat 32 r) = w i) (hi : i < 2 ^ 64) :
    ix mh r = i := by
  unfold ix; rw [h]; simp [Nat.mod_eq_of_lt hi]

theorem kx_eq {mh : Machine} {lo base : Nat} {p : Word} {a b : Nat}
    (hl : mh.reg (Fin.ofNat 32 lo) = p + w a) (hb : mh.reg (Fin.ofNat 32 base) = p + w b)
    (hab : b ≤ a) (ha : p.toNat + a < 2 ^ 64) : kx mh lo base = a - b := by
  unfold kx; rw [hl, hb]
  rw [BitVec.toNat_sub, toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]
  omega

theorem toNat_sub_ptr {p : Word} {a b : Nat} (hab : b ≤ a) (ha : p.toNat + a < 2 ^ 64) :
    (p + w a - (p + w b)).toNat = a - b := by
  have h1 : (p + w a).toNat = p.toNat + a := toNat_add_ofNat ha
  have h2 : (p + w b).toNat = p.toNat + b := toNat_add_ofNat (by omega)
  rw [BitVec.toNat_sub, h1, h2]; omega

/-- `reg_at` with the bound as a hypothesis (for `simp` with a discharger). -/
theorem reg_of_lt {env : Env} {S : SState} {m' : Machine} (hm : Match env S m') (r : Nat)
    (hr : r < 32) : m'.reg (Fin.ofNat 32 r) = (S.reg r).eval env := reg_at hm r hr

/-- Adding a literal at or above `2^63` is subtracting its negation (`simp` would otherwise
rewrite the 64-bit literal itself). -/
theorem add_big {x : Word} {n : Nat} (h1 : n < 2 ^ 64) (h2 : 2 ^ 63 ≤ n) :
    x + BitVec.ofNat 64 n = x - BitVec.ofNat 64 (2 ^ 64 - n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Multiplying by a literal at or above `2^63` is multiplying by its negation. -/
theorem mul_big {x : Word} {n : Nat} (h1 : n < 2 ^ 64) (h2 : 2 ^ 63 ≤ n) :
    x * BitVec.ofNat 64 n = - (x * BitVec.ofNat 64 (2 ^ 64 - n)) := by
  rw [← BitVec.mul_neg]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem add_neg' (y z : Word) : y + -z = y - z := (BitVec.sub_eq_add_neg y z).symm

/-- A word difference `n - a` without wrap, as `BitVec.toNat_sub` leaves it. -/
theorem wsub_mod {a n : Nat} (h : a ≤ n) (hn : n < 18446744073709551616) :
    (18446744073709551616 - a + n) % 18446744073709551616 = n - a := by
  omega

/-! ## The `@[zesu_fact]` of `Fn/Rotate/Cuts.lean`

`zesu_facts` sees the same fact set as before the conversion, when the copies imported
`Rotate/Cuts.lean` (`leaf_diag`'s first stage depends on it). -/

section
open ZesuExec.Fn.Rotate (Cfg PreAt ptr len)
variable {c : Cfg} {img : Image} {m : Machine}

theorem pre_ram (h : PreAt c img m) : Layout.ramLo ≤ (ptr m).toNat ∧
    (ptr m).toNat + c.E * len m ≤ Layout.ramHi := by
  have := h.2.2.2.2.1
  simp [Machine.writable, Machine.inRange] at this; exact ⟨this.1, this.2⟩

@[zesu_fact] theorem pre_hfit (h : PreAt c img m) : (ptr m).toNat + c.E * len m < 2 ^ 64 := by
  have := (pre_ram h).2; unfold Layout.ramHi at this; omega

end

end ZesuExec.Fn.SortBlock.Rotate
