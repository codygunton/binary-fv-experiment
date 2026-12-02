import ZesuExec.Fn.SortBlock.C9057.Lemmas
import ZesuExec.Fn.SortBlock.NetCuts

/-!
# `sort.block.block__anon_9057`: the sorting-network loop in the assertion form (programme plan S28)

A copy of `C10553/NetForms.lean` for the second copy (copied, not parameterised: 10553's form is
stated over its `cfg`, its table `B10553.jt0+0x0`, `BaLessThan.res` and a byte-loop swap phase, and
its 20k lines of generated leaves rest on that; a shared generic form would rebuild and re-check
all of them for no gain). Differences: a network swap is a call of `mem.swap` (no byte loop and
no `x 2` byte variable), the table is at `B9057.jt0+0x0`, the comparator's result is
`AeLessThan.res`, and the five networks share their last pair's second comparison, its swap call
and the range's end (cuts `B9057+0x18ec`, `B9057+0x18fc`, `B9057+0x1fc`, `B9057+0x204`): a form with
`n = 0` and a non-`inv` phase has the range length existential (`x 2`, fixed by `RangeN`), its
phase naming the last pair (`J.last`).

The loop at `B9057+0x24c` takes the ranges `[decAt k, decAt (k+1))` of `Iterator.init(len, 4)`
(`Fn/SortBlock/Iter.lean`) and sorts each with the network of its length (`network n`,
`Fn/SortBlock/Net.lean`) through the jump table `B9057.jt0+0x0`; the compiler keeps the order
(`ord p`) in registers and frame slots and drops the second comparison of a swap where it knows
the order bytes.

Phases: `inv done` (head, table, range end), `net j` (range `k` after `j` swaps), `ret1 j`/`ret2 j`
(after the first `lt(items[y], items[x])` / second `lt(items[x], items[y])` comparison of pair
`j`, `a0` its answer), `pre2 j` (the second comparison follows), `presw j` (the swap call of
pair `j` follows: its test is true), `swd j` (the swap call of pair `j` returned: `net (j+1)` and
its test true, so the order bytes the code sets after it are known).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy lexLt)
open ZesuExec.Fn.SortBlock.MergeInPlace (FrameU64 SlotsAre)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

/-! ## The loop's values -/

abbrev sS (m : Machine) (D : Nat) : Nat := len m / D
abbrev sR (m : Machine) (D : Nat) : Nat := len m % D
abbrev dec (m : Machine) (D k : Nat) : Nat := decAt (sS m D) (sR m D) D k
abbrev num (m : Machine) (D k : Nat) : Nat := numAt (sR m D) D k
abbrev nc (m : Machine) (D k : Nat) : Bool := decide (num m D k + sR m D < D)
abbrev sg (m : Machine) (D k n j : Nat) : Nat → Nat := sig cfg (G0 cfg m) (dec m D k) n j

/-- The table base. -/
def tblA : Nat := sym% B9057.jt0

/-- A pair index: a number or the network's last pair. -/
inductive J
  | abs (j : Nat)
  | last
  deriving DecidableEq, Repr

instance : OfNat J j := ⟨.abs j⟩

def J.val (n : Nat) : J → Nat
  | .abs j => j
  | .last => (network n).length - 1

inductive NT
  | c (v : Nat)
  | ln | dD | dS | dR
  | dc | nm | numR | flag | carry | dE
  | ptrc (off : Nat)
  | item (i off : Nat)
  | ord (p : Nat)
  /-- the elements of pair `j` (`x`, `y`) -/
  | px | py
  /-- the jump-table word of range `k`'s length `S + carry` -/
  | tbl
  deriving DecidableEq, Repr

def NT.eval (m : Machine) (k D n j : Nat) : NT → Word
  | .c v => w v
  | .ln => w (len m)
  | .dD => w D
  | .dS => w (sS m D)
  | .dR => w (sR m D)
  | .dc => w (dec m D k)
  | .nm => w (num m D k)
  | .numR => w (num m D k + sR m D)
  | .flag => w (if nc m D k then 1 else 0)
  | .carry => w (if nc m D k then 0 else 1)
  | .dE => w (cfg.E * dec m D k)
  | .ptrc off => ptr m + w off
  | .item i off => ptr m + w (cfg.E * (dec m D k + i) + off)
  | .ord p => w (sg m D k n j p)
  | .px => ptr m + w (cfg.E * (dec m D k + ((network n)[j]!).1))
  | .py => ptr m + w (cfg.E * (dec m D k + ((network n)[j]!).2))
  | .tbl => w (tblA + 8 * (sS m D + (if nc m D k then 0 else 1) - 4))

/-! ## Facts -/

def LoopOk (m : Machine) (k D : Nat) : Prop :=
  0 < D ∧ 4 * D ≤ len m ∧ len m < 8 * D ∧ k < D ∧ D = 2 ^ Nat.log2 D

def RangeN (m : Machine) (k D n : Nat) : Prop := dec m D (k + 1) = dec m D k + n

def SlotsOk (m mh : Machine) (k D n j : Nat) (ss : List (Nat × NT)) : Prop :=
  SlotsAre mh (frame cfg m) (ss.map fun p => (p.1, p.2.eval m k D n j))

def InvItems (m mh : Machine) (k D : Nat) (done : Bool) : Prop :=
  ∃ Gc, LoopInv cfg (G0 cfg m) (sS m D) (sR m D) D (if done then k + 1 else k) Gc ∧
    SliceIs cfg.E (len m) (ptr m) mh Gc

/-- The items in range `k` after `j` swaps of its network. -/
def NetItems (m mh : Machine) (k D n j : Nat) : Prop :=
  ∃ Gc, LoopInv cfg (G0 cfg m) (sS m D) (sR m D) D k Gc ∧
    SliceIs cfg.E (len m) (ptr m) mh (netG (dec m D k) n (sg m D k n j) Gc)

def Cond (m : Machine) (k D n j : Nat) : Bool :=
  ltc (keysAt cfg (G0 cfg m) (dec m D k)) (sg m D k n j ((network n)[j]!).2)
    (sg m D k n j ((network n)[j]!).1)

def ltAt (m : Machine) (k D n j x y : Nat) : Bool :=
  ltBy cfg.key (row cfg.E (G0 cfg m) (dec m D k + sg m D k n j y))
    (row cfg.E (G0 cfg m) (dec m D k + sg m D k n j x))

/-! ## Phases -/

inductive Ph
  | inv (done : Bool)
  | net (j : Nat)
  | ret1 (j : J)
  | ret2 (j : J)
  | pre2 (j : J)
  | presw (j : J)
  | swd (j : Nat)
  deriving DecidableEq, Repr

def Ph.j (n : Nat) : Ph → Nat
  | .inv _ => 0 | .net j => j | .ret1 j => j.val n | .ret2 j => j.val n | .pre2 j => j.val n
  | .presw j => j.val n | .swd j => j + 1

def Ph.isInv : Ph → Bool
  | .inv _ => true
  | _ => false

def Ph.regs (m : Machine) (k D n : Nat) : Ph → List (Nat × Word)
  | .ret1 j => [(10, AeLessThan.res (ltAt m k D n (j.val n) ((network n)[j.val n]!).1
      ((network n)[j.val n]!).2))]
  | .ret2 j => [(10, AeLessThan.res (ltAt m k D n (j.val n) ((network n)[j.val n]!).2
      ((network n)[j.val n]!).1))]
  | _ => []

/-- After the first comparison of pair `j` answered `false` with the order still to decide. -/
def Second (m mh : Machine) (k D n j : Nat) : Prop :=
  NetItems m mh k D n j ∧ j < (network n).length ∧
    ltAt m k D n j ((network n)[j]!).1 ((network n)[j]!).2 = false ∧
    sg m D k n j ((network n)[j]!).2 < sg m D k n j ((network n)[j]!).1

def Ph.P (m mh : Machine) (k D n : Nat) : Ph → Prop
  | .inv done => InvItems m mh k D done
  | .net j => NetItems m mh k D n j ∧ j ≤ (network n).length
  | .ret1 j => NetItems m mh k D n (j.val n) ∧ j.val n < (network n).length
  | .ret2 j => Second m mh k D n (j.val n)
  | .pre2 j => Second m mh k D n (j.val n)
  | .presw j => NetItems m mh k D n (j.val n) ∧ j.val n < (network n).length ∧
      Cond m k D n (j.val n) = true
  | .swd j => NetItems m mh k D n (j + 1) ∧ j < (network n).length ∧ Cond m k D n j = true

/-! ## The form -/

/-- The range length: `n`, or the form's variable `x 2` when `n = 0`. -/
def nn (n x2 : Nat) : Nat := if n = 0 then x2 else n

def netF (pc n : Nat) (ph : Ph) (rs ss : List (Nat × NT)) : Form Machine where
  pc := pc
  nv := 3
  regs := fun m x => ph.regs m (x 0) (x 1) (nn n (x 2)) ++
    rs.map fun p => (p.1, p.2.eval m (x 0) (x 1) (nn n (x 2)) (ph.j (nn n (x 2))))
  facts := [preF, commonF,
    ⟨.lin, "loop", fun m x _ => LoopOk m (x 0) (x 1) ∧
      (ph.isInv = true ∨ RangeN m (x 0) (x 1) (nn n (x 2))), none⟩,
    ⟨.mem, "slots", fun m x mh => SlotsOk m mh (x 0) (x 1) (nn n (x 2)) (ph.j (nn n (x 2))) ss, none⟩,
    ⟨.atom, "items", fun m x mh => ph.P m mh (x 0) (x 1) (nn n (x 2)), none⟩]

def NetA (pc n : Nat) (ph : Ph) (rs ss : List (Nat × NT)) (m mh : Machine) : Prop :=
  ∃ k D x2, Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧ LoopOk m k D ∧
    (ph.isInv = true ∨ RangeN m k D (nn n x2)) ∧ SlotsOk m mh k D (nn n x2) (ph.j (nn n x2)) ss ∧
    ph.P m mh k D (nn n x2) ∧ RegsAre mh (ph.regs m k D (nn n x2)) ∧
    RegsAre mh (rs.map fun p => (p.1, p.2.eval m k D (nn n x2) (ph.j (nn n x2))))

theorem regsAre_append {mh : Machine} : ∀ {l l' : List (Nat × Word)},
    RegsAre mh (l ++ l') ↔ RegsAre mh l ∧ RegsAre mh l'
  | [], _ => by simp [RegsAre]
  | (_, _) :: _, _ => by simp only [List.cons_append, RegsAre, regsAre_append, and_assoc]

theorem netF_iff {pc n : Nat} {ph : Ph} {rs ss : List (Nat × NT)} {m mh : Machine} :
    (netF pc n ph rs ss).A m mh ↔ NetA pc n ph rs ss m mh := by
  simp only [Form.A, netF, Exs, Form.body, Facts, Slots, NetA, ← regsAre_iff, regsAre_append]
  constructor
  · rintro ⟨hpc, k, D, x2, ⟨hr1, hr2⟩, -, hp, hc, hl, hs, hi, -⟩
    exact ⟨k, D, x2, hp, hpc, hc, hl.1, hl.2, hs, hi, hr1, hr2⟩
  · rintro ⟨k, D, x2, hp, hpc, hc, hl1, hl2, hs, hi, hr1, hr2⟩
    exact ⟨hpc, k, D, x2, ⟨hr1, hr2⟩, trivial, hp, hc, ⟨hl1, hl2⟩, hs, hi, trivial⟩

theorem nn_self (n : Nat) : nn n n = n := by unfold nn; split <;> simp_all

/-- `netF` from its parts (range length `n`; for `n = 0` the variable is `0`). -/
theorem netF_mk {pc n : Nat} {ph : Ph} {rs ss : List (Nat × NT)} {m mh : Machine} {k D : Nat}
    (hp : Pre cfg m) (hpc : mh.pc.toNat = pc) (hc : Common cfg m mh)
    (hl : LoopOk m k D) (hn : ph.isInv = true ∨ RangeN m k D n)
    (hs : SlotsOk m mh k D n (ph.j n) ss) (hi : ph.P m mh k D n) (hr1 : RegsAre mh (ph.regs m k D n))
    (hr2 : RegsAre mh (rs.map fun p => (p.1, p.2.eval m k D n (ph.j n)))) :
    (netF pc n ph rs ss).A m mh := by
  rw [netF_iff]; refine ⟨k, D, n, ?_⟩; rw [nn_self]
  exact ⟨hp, hpc, hc, hl, hn, hs, hi, hr1, hr2⟩

/-- `netF` with `n = 0` from its parts at range length `n'`. -/
theorem netF_mk0 {pc n' : Nat} {ph : Ph} {rs ss : List (Nat × NT)} {m mh : Machine} {k D : Nat}
    (hp : Pre cfg m) (hpc : mh.pc.toNat = pc) (hc : Common cfg m mh)
    (hl : LoopOk m k D) (hn : ph.isInv = true ∨ RangeN m k D n')
    (hs : SlotsOk m mh k D n' (ph.j n') ss) (hi : ph.P m mh k D n') (hr1 : RegsAre mh (ph.regs m k D n'))
    (hr2 : RegsAre mh (rs.map fun p => (p.1, p.2.eval m k D n' (ph.j n')))) :
    (netF pc 0 ph rs ss).A m mh :=
  netF_iff.mpr ⟨k, D, n', hp, hpc, hc, hl, hn, hs, hi, hr1, hr2⟩

/-! ## Budgets -/

/-- The network loop's budget after its start `d`: room for the merge levels (`2^62`), then
`2^20` per item left. -/
def netB (l d : Nat) : Nat := 2 ^ 62 + 2 ^ 20 * (l - d)

/-- A network cut's budget: `d` read off register `rd`, `L` more. -/
def bN (rd L : Nat) (m mh : Machine) : Nat := netB (len m) (mh.reg (Fin.ofNat 32 rd)).toNat + L

/-- `bN` with `d` read off frame slot `sl`. -/
def bNs (sl L : Nat) (m mh : Machine) : Nat := netB (len m) (MergeInPlace.u64 mh (frame cfg m) sl) + L

end ZesuExec.Fn.SortBlock.C9057
