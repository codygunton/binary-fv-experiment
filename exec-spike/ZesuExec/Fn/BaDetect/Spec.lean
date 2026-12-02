import ZesuExec.Fn.BaDetect.Contracts
import ZesuExec.Fn.Memset.Spec
import ZesuExec.Fn.Preserve

/-!
# `transition.BaTracker.detectAndRecord__anon_2554` (`BAD`): draft contract

Draft, unreviewed (`STATEMENTS.md` S34, `map/reviews.json`); level `machine-only`: what the
function may write, that it returns, and that the allocator state stays valid. The values it
records are not specified.

`detectAndRecord(self = a0, bai = a1, ctx = a2, from_tx_id = a3)` (`transition.zig:145`): `σ` is
the allocator contract `A` the caller works against and the entry machine `m`. `fp` is the entry
`sp`; the frame is `[fp - 0x820, fp)`, and callees use up to `hmStk` bytes below it (`stackN`).
Over any image `img` (programme plan S38.5): `σ : Sig img` also carries the callees' contracts at
`img` and `img`'s read-only bounds; `Pre σ` asks the rodata of `img`.

* `E σ`: the memory of `evm_state` the function reads (`ctx.journaled_state.inner.evm_state` at
  `ctx + 0x328`): its header, its block, and the block of every account's `storage` map
  (header at account `+ 0x98`).
* `Fp σ`: where the function may write: the stack, the tracker `self` (0x88 bytes), and the
  allocator's arena outside `E σ`.
* `TrackOkX σ L m exA exW`: the tracker maps the region touches, `committed` (`self + 0x10`) and
  `committed_storage` (`self + 0x20`) with each inner `SlotMapUnmanaged(u256)`: well formed, their
  blocks live in `L`, pairwise disjoint, and with the allocator's private memory apart from
  `E σ`. Inner slots in `exA` are not maps (a fresh `getOrPut` slot); those in `exW` have their
  counts stale (between `clearRetainingCapacity`'s `memset` and its count stores).

`Pre`: entry `pc`, rodata, stack, `self` readable and outside the stack and the arena, the
allocator object at `self` (`AllocObj`), `evm_state` and every account's storage map well formed,
the stack and `self` apart from `E σ`, and a live list `L` with `Heap L` and `TrackOk`.
`Post`: `Returns`, memory unchanged outside `Fp σ`, and some live list with `Heap`.

Obligations on the caller (`transitionWithContext`, `f_8001e8fc`), recorded in `reviews.json`:
`self.alloc` is `alt_fl_alloc`'s allocator; `evm_state` and the tracker's maps are well formed
and disjoint; `stackN` bytes of stack.
-/

namespace ZesuExec.Fn.BaDetect
open ZesuExec ZesuExec.Machine ZesuExec.Fn.HashMap

def frameN : Nat := 0x820

def entry : Nat := addr% BAD

/-- The allocator contract, the entry machine, the four draft hash-map contracts and `memset`'s
contract at `img` this proof assumes (programme plan rule 11: an end theorem over `σ` is
`closed-on-assumptions` on the hash-map contracts), and `img`'s read-only bounds. -/
structure Sig (img : Image) where
  A : AllocContract img
  m : Machine
  hput : PutKASpec A
  hgcs : GopCSSpec A
  hgu : GopUSpec A
  hidx : IdxASpec img
  hms : Memset.Contract img
  ro : img.RoRange

variable {img : Image}

namespace Sig
variable (σ : Sig img)
abbrev fp : Word := σ.m.reg 2
abbrev self : Word := σ.m.reg 10
abbrev ctx : Word := σ.m.reg 12
/-- `evm_state`'s header. -/
abbrev H : Word := σ.ctx + w 0x328
/-- The frame base: `sp` in the body. -/
abbrev fb : Word := σ.fp - w frameN
abbrev hK : Word := σ.self + w 0x10
abbrev hC : Word := σ.self + w 0x20
/-- `evm_state`'s metadata and capacity. -/
abbrev emd : Word := mdp σ.m σ.H
abbrev ecap : Nat := cap σ.m σ.H
/-- Account `j` and its storage map's header. -/
abbrev acct (j : Nat) : Word := valAt acctLay σ.m σ.H j
abbrev sh (j : Nat) : Word := σ.acct j + w 0x98
end Sig

def stackN : Nat := frameN + hmStk

def StackR (σ : Sig img) (a : Word) : Prop := InRange (σ.fp - w stackN) stackN a

def E (σ : Sig img) (a : Word) : Prop :=
  InRange σ.H 16 a ∨ InBlock acctLay σ.m σ.H a ∨
    (σ.emd ≠ 0 ∧ ∃ j < σ.ecap, Used σ.m σ.H j ∧ InBlock storLay σ.m (σ.sh j) a)

def Fp (σ : Sig img) (a : Word) : Prop :=
  StackR σ a ∨ InRange σ.self 0x88 a ∨ (σ.A.Arena a ∧ ¬ E σ a)

/-- The inner map of `committed_storage` slot `i`. -/
abbrev inner (σ : Sig img) (m : Machine) (i : Nat) : Word := valAt csLay m σ.hC i

/-- Slot `i` of `committed_storage` holds a map. -/
def Live (σ : Sig img) (m : Machine) (exA : Nat → Prop) (i : Nat) : Prop :=
  mdp m σ.hC ≠ 0 ∧ i < cap m σ.hC ∧ Used m σ.hC i ∧ ¬ exA i
/-- An address in a block of the tracker maps. -/
def TBlk (σ : Sig img) (m : Machine) (exA : Nat → Prop) (a : Word) : Prop :=
  InBlock knownLay m σ.hK a ∨ InBlock csLay m σ.hC a ∨
    ∃ i, Live σ m exA i ∧ InBlock slotLay m (inner σ m i) a

def TrackOkX (σ : Sig img) (L : List (Word × Nat)) (m : Machine) (exA exW : Nat → Prop) : Prop :=
  Wf knownLay m σ.hK ∧ (mdp m σ.hK ≠ 0 → block knownLay m σ.hK ∈ L) ∧
  Wf csLay m σ.hC ∧ (mdp m σ.hC ≠ 0 → block csLay m σ.hC ∈ L) ∧
  (∀ i, Live σ m exA i → WfB slotLay m (inner σ m i) ∧ (¬ exW i → Counts m (inner σ m i)) ∧
      (mdp m (inner σ m i) ≠ 0 → block slotLay m (inner σ m i) ∈ L)) ∧
  (∀ a, InBlock knownLay m σ.hK a → ¬ InBlock csLay m σ.hC a) ∧
  (∀ i, Live σ m exA i → ∀ a, InBlock slotLay m (inner σ m i) a →
      ¬ InBlock knownLay m σ.hK a ∧ ¬ InBlock csLay m σ.hC a) ∧
  (∀ i j, Live σ m exA i → Live σ m exA j → i ≠ j → ∀ a,
      InBlock slotLay m (inner σ m i) a → ¬ InBlock slotLay m (inner σ m j) a) ∧
  (∀ a, σ.A.Priv L a ∨ TBlk σ m exA a → ¬ E σ a)

abbrev TrackOk (σ : Sig img) (L : List (Word × Nat)) (m : Machine) : Prop :=
  TrackOkX σ L m (fun _ => False) (fun _ => False)

def Pre (σ : Sig img) : Prop :=
  σ.m.pc.toNat = entry ∧ RodataLoaded img σ.m ∧ StackOk σ.m stackN ∧ RetAligned σ.m ∧
  RamRange σ.self 0x88 ∧ Present σ.m σ.self 0x88 ∧ σ.self.toNat % 8 = 0 ∧ AllocObj σ.m σ.self ∧
  (∀ a, InRange σ.self 0x88 a → ¬ StackR σ a ∧ ¬ σ.A.Arena a ∧ ¬ E σ a) ∧
  (∀ a, StackR σ a → ¬ σ.A.Arena a ∧ ¬ E σ a) ∧
  Wf acctLay σ.m σ.H ∧
  (σ.emd ≠ 0 → ∀ j < σ.ecap, Used σ.m σ.H j → Wf storLay σ.m (σ.sh j)) ∧
  ∃ L, σ.A.Heap L σ.m ∧ TrackOk σ L σ.m

def Post (σ : Sig img) (m' : Machine) : Prop :=
  Returns σ.m m' ∧ SameOutside (Fp σ) σ.m m' ∧ ∃ L, σ.A.Heap L m'

end ZesuExec.Fn.BaDetect
