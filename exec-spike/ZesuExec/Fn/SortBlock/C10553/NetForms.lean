import ZesuExec.Fn.SortBlock.C10553.Lemmas
import ZesuExec.Fn.SortBlock.NetCuts

/-!
# `sort.block.block__anon_10553`: the sorting-network loop in the assertion form (programme plan S28)

The loop at `B10553+0x2c8` takes the ranges `[decAt k, decAt (k+1))` of `Iterator.init(len, 4)`
(`D = floorPowerOfTwo(len) / 4`, `S = len / D`, `R = len % D`; `Fn/SortBlock/Iter.lean`) and
sorts each with the network of its length (`network n`, 4 ≤ n ≤ 8, `Fn/SortBlock/Net.lean`)
through the jump table `B10553.jt0+0x0`. The compiler keeps `order` (the original index of the
element at each position) in registers and frame slots and drops the second comparison of a
`swap` where it knows the order bytes.

A network cut's form has three logical variables: `x 0 = k` (the range), `x 1 = D`, `x 2` the
byte of a swap loop. Its registers and frame slots are lists of `(register or slot, NT)`, an `NT`
being one of the loop's values (`NT.eval`): constants, `len`, `D`, `S`, `R`, `decimal`, the
`numerator` tests, item addresses of the range, and `ord p` = the original index at position
`p` after the first `j` swaps (`sig`). The items:

* `inv done` (loop head, jump table, range end): `LoopInv` after `k` (or `k + 1`) ranges;
* `net j`: range `k` after `j` swaps of its network (`netG d n (sig … j) Gc`), `ret1 j`/`ret2 j`
  the same with `a0` the first/second comparison of swap `j`;
* `swp j lo off`: swap `j` exchanging its elements, its test true, byte `x 2` next, register
  `lo` at that byte of the first element plus `off`.

Budgets: `netB len d + L` (`d` the range's start read off a register `rd`; `L` the cut's
remaining work in the range; a swap loop adds 6 per byte left, read off its two registers).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy lexLt)
open ZesuExec.Fn.SortBlock.MergeInPlace (FrameU64 SlotsAre)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

/-! ## The loop's values -/

/-- `S`, `R` of `len` and `D`. -/
abbrev sS (m : Machine) (D : Nat) : Nat := len m / D
abbrev sR (m : Machine) (D : Nat) : Nat := len m % D

/-- `decimal` after `k` ranges. -/
abbrev dec (m : Machine) (D k : Nat) : Nat := decAt (sS m D) (sR m D) D k
/-- `numerator` after `k` ranges. -/
abbrev num (m : Machine) (D k : Nat) : Nat := numAt (sR m D) D k
/-- `numerator + R < D`: the range has `S` items (no carry). -/
abbrev nc (m : Machine) (D k : Nat) : Bool := decide (num m D k + sR m D < D)
/-- The order after `j` swaps of range `k`'s network of `n`. -/
abbrev sg (m : Machine) (D k n j : Nat) : Nat → Nat := sig cfg (G0 cfg m) (dec m D k) n j

inductive NT
  | c (v : Nat)
  | ln | dD | dS | dR
  | dc | nm | numR | flag | carry | d104
  | ptrc (off : Nat)
  | item (i off : Nat)
  | ord (p : Nat)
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
  | .d104 => w (104 * dec m D k)
  | .ptrc off => ptr m + w off
  | .item i off => ptr m + w (cfg.E * (dec m D k + i) + off)
  | .ord p => w (sg m D k n j p)
  | .tbl => w (sym% B10553.jt0 + 0x0 + 8 * (sS m D + (if nc m D k then 0 else 1) - 4))

/-! ## Facts -/

/-- `D` and the range: `4·D ≤ len < 8·D`, range `k` exists, `D` a power of two (the merge
levels pair the ranges). -/
def LoopOk (m : Machine) (k D : Nat) : Prop :=
  0 < D ∧ 4 * D ≤ len m ∧ len m < 8 * D ∧ k < D ∧ D = 2 ^ Nat.log2 D

/-- Range `k` has `n` items. -/
def RangeN (m : Machine) (k D n : Nat) : Prop := dec m D (k + 1) = dec m D k + n

/-- The frame slots (offsets from the final `sp`). -/
def SlotsOk (m mh : Machine) (k D n j : Nat) (ss : List (Nat × NT)) : Prop :=
  SlotsAre mh (frame cfg m) (ss.map fun p => (p.1, p.2.eval m k D n j))

/-- The items after `k` (`done`: `k + 1`) ranges. -/
def InvItems (m mh : Machine) (k D : Nat) (done : Bool) : Prop :=
  ∃ Gc, LoopInv cfg (G0 cfg m) (sS m D) (sR m D) D (if done then k + 1 else k) Gc ∧
    SliceIs cfg.E (len m) (ptr m) mh Gc

/-- The items in range `k` after `j` swaps of its network, exchanged elements `a`, `b` through
byte `kb` (`a = b`: none). -/
def NetItems (m mh : Machine) (k D n j a b kb : Nat) : Prop :=
  ∃ Gc, LoopInv cfg (G0 cfg m) (sS m D) (sR m D) D k Gc ∧
    SliceIs cfg.E (len m) (ptr m) mh (xchB a b kb (netG (dec m D k) n (sg m D k n j) Gc))

/-- Swap `j`'s test (`swap` of block.zig): the elements get exchanged. -/
def Cond (m : Machine) (k D n j : Nat) : Bool :=
  ltc (keysAt cfg (G0 cfg m) (dec m D k)) (sg m D k n j ((network n)[j]!).2)
    (sg m D k n j ((network n)[j]!).1)

/-- The comparator's answer on the elements now at positions `y` and `x` of range `k`. -/
def ltAt (m : Machine) (k D n j x y : Nat) : Bool :=
  ltBy cfg.key (row cfg.E (G0 cfg m) (dec m D k + sg m D k n j y))
    (row cfg.E (G0 cfg m) (dec m D k + sg m D k n j x))

/-! ## Phases -/

inductive Ph
  /-- after `k` ranges (`done`: `k + 1`) -/
  | inv (done : Bool)
  /-- range `k` after `j` swaps -/
  | net (j : Nat)
  /-- after the first comparison `lt(items[y], items[x])` of swap `j` -/
  | ret1 (j : Nat)
  /-- after the second comparison `lt(items[x], items[y])` of swap `j` -/
  | ret2 (j : Nat)
  /-- swap `j`'s byte loop, register `lo` at byte `x 2` of the first element plus `off` -/
  | swp (j lo off : Nat)
  deriving DecidableEq, Repr

/-- The swaps done (the order `sg … j`) at a phase. -/
def Ph.j : Ph → Nat
  | .inv _ => 0 | .net j => j | .ret1 j => j | .ret2 j => j | .swp j _ _ => j

/-- The phase's extra registers. -/
def Ph.regs (m : Machine) (k D n : Nat) (kb : Nat) : Ph → List (Nat × Word)
  | .ret1 j => [(10, BaLessThan.res (ltAt m k D n j ((network n)[j]!).1 ((network n)[j]!).2))]
  | .ret2 j => [(10, BaLessThan.res (ltAt m k D n j ((network n)[j]!).2 ((network n)[j]!).1))]
  | .swp j lo off => [(lo, ptr m + w (cfg.E * (dec m D k + ((network n)[j]!).1) + off + kb))]
  | _ => []

/-- The phase's items and model facts. -/
def Ph.P (m mh : Machine) (k D n kb : Nat) : Ph → Prop
  | .inv done => InvItems m mh k D done
  | .net j => NetItems m mh k D n j 0 0 0 ∧ j ≤ (network n).length
  | .ret1 j => NetItems m mh k D n j 0 0 0 ∧ j < (network n).length
  | .ret2 j => NetItems m mh k D n j 0 0 0 ∧ j < (network n).length ∧
      ltAt m k D n j ((network n)[j]!).1 ((network n)[j]!).2 = false ∧
      sg m D k n j ((network n)[j]!).2 < sg m D k n j ((network n)[j]!).1
  | .swp j _ _ => j < (network n).length ∧ Cond m k D n j = true ∧ kb < cfg.E ∧
      NetItems m mh k D n j (dec m D k + ((network n)[j]!).1) (dec m D k + ((network n)[j]!).2) kb

/-! ## The form -/

/-- A network-loop cut: range of `n` items (`n = 0`: not known at this pc), phase `ph`, registers
`rs` and frame slots `ss`. -/
def netF (pc n : Nat) (ph : Ph) (rs ss : List (Nat × NT)) : Form Machine where
  pc := pc
  nv := 3
  regs := fun m x => ph.regs m (x 0) (x 1) n (x 2) ++
    rs.map fun p => (p.1, p.2.eval m (x 0) (x 1) n ph.j)
  facts := [preF, commonF,
    ⟨.lin, "loop", fun m x _ => LoopOk m (x 0) (x 1) ∧ (n = 0 ∨ RangeN m (x 0) (x 1) n), none⟩,
    ⟨.mem, "slots", fun m x mh => SlotsOk m mh (x 0) (x 1) n ph.j ss, none⟩,
    ⟨.atom, "items", fun m x mh => ph.P m mh (x 0) (x 1) n (x 2), none⟩]

/-- What `netF` says, as a proposition. -/
def NetA (pc n : Nat) (ph : Ph) (rs ss : List (Nat × NT)) (m mh : Machine) : Prop :=
  ∃ k D kb, Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧ LoopOk m k D ∧
    (n = 0 ∨ RangeN m k D n) ∧ SlotsOk m mh k D n ph.j ss ∧ ph.P m mh k D n kb ∧
    RegsAre mh (ph.regs m k D n kb) ∧ RegsAre mh (rs.map fun p => (p.1, p.2.eval m k D n ph.j))

theorem regsAre_append {mh : Machine} : ∀ {l l' : List (Nat × Word)},
    RegsAre mh (l ++ l') ↔ RegsAre mh l ∧ RegsAre mh l'
  | [], _ => by simp [RegsAre]
  | (_, _) :: _, _ => by simp only [List.cons_append, RegsAre, regsAre_append, and_assoc]

theorem netF_iff {pc n : Nat} {ph : Ph} {rs ss : List (Nat × NT)} {m mh : Machine} :
    (netF pc n ph rs ss).A m mh ↔ NetA pc n ph rs ss m mh := by
  simp only [Form.A, netF, Exs, Form.body, Facts, Slots, NetA, ← regsAre_iff, regsAre_append]
  constructor
  · rintro ⟨hpc, k, D, kb, ⟨hr1, hr2⟩, -, hp, hc, hl, hs, hi, -⟩
    exact ⟨k, D, kb, hp, hpc, hc, hl.1, hl.2, hs, hi, hr1, hr2⟩
  · rintro ⟨k, D, kb, hp, hpc, hc, hl1, hl2, hs, hi, hr1, hr2⟩
    exact ⟨hpc, k, D, kb, ⟨hr1, hr2⟩, trivial, hp, hc, ⟨hl1, hl2⟩, hs, hi, trivial⟩

/-! ## Budgets -/

/-- The network loop's budget after its start `d`: room for the merge levels (`2^62`), then
`2^20` per item left. -/
def netB (l d : Nat) : Nat := 2 ^ 62 + 2 ^ 20 * (l - d)

/-- A network cut's budget: `d` read off register `rd`, `L` more. -/
def bN (rd L : Nat) (m mh : Machine) : Nat := netB (len m) (mh.reg (Fin.ofNat 32 rd)).toNat + L

/-- A swap loop's budget: 6 per byte left between registers `lo` and `hi` (the loop's end). -/
def bS (rd lo hi L : Nat) (m mh : Machine) : Nat :=
  netB (len m) (mh.reg (Fin.ofNat 32 rd)).toNat + L +
    6 * (mh.reg (Fin.ofNat 32 hi) - mh.reg (Fin.ofNat 32 lo)).toNat

/-- `bN` with `d` read off frame slot `sl` (no register holds it at the cut). -/
def bNs (sl L : Nat) (m mh : Machine) : Nat := netB (len m) (MergeInPlace.u64 mh (frame cfg m) sl) + L

/-- `bS` with `d` read off frame slot `sl`. -/
def bSs (sl lo hi L : Nat) (m mh : Machine) : Nat :=
  netB (len m) (MergeInPlace.u64 mh (frame cfg m) sl) + L +
    6 * (mh.reg (Fin.ofNat 32 hi) - mh.reg (Fin.ofNat 32 lo)).toNat

end ZesuExec.Fn.SortBlock.C10553
