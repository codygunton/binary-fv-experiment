import ZesuExec.Fn.Alloc.Inv
import ZesuExec.Fn.Alloc.FreeF.Addr

/-!
# Contracts of `alt_fl_alloc.alloc` and `alt_fl_alloc.free` over the free-list invariant

Draft, unreviewed (programme plan S13, contract rule). The interface is the one zesislar's
`altFlAllocCallSpec` / `altFlFreeCallSpec` (`ZesuSsz/Contracts/AltFlAllocPremises.v`) give,
without separation logic, now over the concrete invariant `Alloc.Heap` and private memory
`Alloc.Priv` of `Fn/Alloc/Inv.lean` instead of abstract ones.

`alloc(ctx = a0, len = a1, log2 alignment = a2, ret_addr = a3)` returns in `a0` either null (the
heap is unchanged) or a new block carved from `Priv L`; `free(ctx, ptr = a1, len = a2,
log2 alignment = a3, ret_addr)` takes a live block back. Both use at most 16 bytes of stack below
`sp` and return like any function (`Returns`). `remap` is F0 (`f0_spec`).

Requests carry log2 alignment at most 4 (the S7 trust-base change of commit `9285684f`: DTF's
authorization list allocates 16-byte aligned tuples). `alloc` and `free` round the size class up
to the alignment, `sizeClass = max(sizeClassOfBytes len, log2_align - 3)`; a block of `len ≤ 8`
bytes allocated with alignment below 16 is 8 bytes long, so `free` of it must not claim
alignment 16: `free`'s precondition asks `log2_align ≤ 3 ∨ 8 < len` (a strengthening recorded in
`STATEMENTS.md`; every caller frees with the alignment it allocated with, and no caller frees a
block of at most 8 bytes at alignment 16). `free` writes the freed block's first word while its
16-byte frame holds the saved `ra` and `s0`, so its precondition also asks the frame to avoid the
freed block (a second strengthening, also in `STATEMENTS.md`).
-/

namespace ZesuExec.Fn
open ZesuExec

def allocEntry : Nat := addr% AllocF
def freeEntry : Nat := addr% FreeF

/-- The allocator contract callers work against (`Fn/Alloc/Contract.lean`: its description and
the proved instance `Alloc.contract`). -/
structure AllocContract (img : Image) where
  Heap : List (Word × Nat) → Machine → Prop
  Priv : List (Word × Nat) → Word → Prop
  priv_not_live : ∀ L a, Priv L a → ¬ InLive L a
  /-- `Heap L` depends only on `Priv L` and on the live blocks staying present. -/
  heap_frame : ∀ L m m', Heap L m → (∀ a, Priv L a → m'.mem a = m.mem a) →
    (∀ b ∈ L, Present m' b.1 b.2) → Heap L m'
  live_ok : ∀ L m, Heap L m →
    L.Pairwise (fun b c => b.1.toNat + b.2 ≤ c.1.toNat ∨ c.1.toNat + c.2 ≤ b.1.toNat) ∧
    ∀ b ∈ L, RamRange b.1 b.2 ∧ Present m b.1 b.2
  /-- `alloc` returns null and keeps the heap, or a fresh block from `Priv L`. -/
  alloc_spec : ∀ L, Spec img allocEntry 53
    (fun m => Heap L m ∧ 0 < (m.reg 11).toNat ∧ (m.reg 11).toNat < 2 ^ 63 ∧
      (m.reg 12).toNat ≤ 4 ∧ StackOk m 16 ∧ RetAligned m ∧ CalleeFrameFree (Priv L) m)
    (fun m m' => Returns m m' ∧
      SameOutside (fun a => Priv L a ∨ InRange (m.reg 2 - 16) 16 a) m m' ∧
      ((m'.reg 10 = 0 ∧ Heap L m') ∨
       (m'.reg 10 ≠ 0 ∧ Heap (L ++ [(m'.reg 10, (m.reg 11).toNat)]) m' ∧
        RamRange (m'.reg 10) (m.reg 11).toNat ∧ Present m' (m'.reg 10) (m.reg 11).toNat ∧
        (∀ a, InRange (m'.reg 10) (m.reg 11).toNat a → Priv L a) ∧
        (∀ a, Priv (L ++ [(m'.reg 10, (m.reg 11).toNat)]) a → Priv L a))))
  /-- `free` takes a live block back into `Priv`. -/
  free_spec : ∀ L, Spec img freeEntry 42
    (fun m => Heap L m ∧ (m.reg 11, (m.reg 12).toNat) ∈ L ∧ 0 < (m.reg 12).toNat ∧
      (m.reg 12).toNat < 2 ^ 63 ∧ (m.reg 13).toNat ≤ 4 ∧
      ((m.reg 13).toNat ≤ 3 ∨ 8 < (m.reg 12).toNat) ∧ StackOk m 16 ∧ RetAligned m ∧
      CalleeFrameFree (Priv L) m ∧
      ∀ a, InRange (m.reg 2 - 16) 16 a → ¬ InRange (m.reg 11) (m.reg 12).toNat a)
    (fun m m' => Returns m m' ∧
      SameOutside (fun a => Priv L a ∨ InRange (m.reg 11) (m.reg 12).toNat a ∨
        InRange (m.reg 2 - 16) 16 a) m m' ∧
      Heap (L.erase (m.reg 11, (m.reg 12).toNat)) m' ∧
      (∀ a, Priv (L.erase (m.reg 11, (m.reg 12).toNat)) a →
        Priv L a ∨ InRange (m.reg 11) (m.reg 12).toNat a))
  /-- The allocator's arena (state object and heap area, fixed): under any `Heap L`, it is
  exactly `Priv L` and the live blocks of `L` (programme plan S6, TX). -/
  Arena : Word → Prop
  arena_split : ∀ L m a, Heap L m → (Arena a ↔ Priv L a ∨ InLive L a)

/-- `heap_frame` for a step that keeps present bytes present (every run does, `Preserved`). -/
theorem AllocContract.heap_frame' {img : Image} (A : AllocContract img)
    (L : List (Word × Nat)) (m m' : Machine) (h : A.Heap L m)
    (hpriv : ∀ a, A.Priv L a → m'.mem a = m.mem a) (hp : Preserved m m') : A.Heap L m' :=
  A.heap_frame L m m' h hpriv fun b hb j hj => hp.1 _ (((A.live_ok L m h).2 b hb).2 j hj)

namespace Alloc

/-- The arena (`Arena`: free-list heads, bump words and heap) by bytes, for callers' snapshot
checks (in this `Spec.lean` since programme plan S38.4, which a converted caller may import). -/
def arenaB (a : Nat) : Bool :=
  (flBase ≤ a && a < flBase + 176) || (posAddr ≤ a && a < heapTop)

def AllocPre (L : List (Word × Nat)) (m : Machine) : Prop :=
  Heap L m ∧ 0 < (m.reg 11).toNat ∧ (m.reg 11).toNat < 2 ^ 63 ∧ (m.reg 12).toNat ≤ 4 ∧
    StackOk m 16 ∧ RetAligned m ∧ CalleeFrameFree (Priv L) m

/-- `alloc` returns null and keeps the heap, or a fresh block from `Priv L`. -/
def AllocPost (L : List (Word × Nat)) (m m' : Machine) : Prop :=
  Returns m m' ∧ SameOutside (fun a => Priv L a ∨ InRange (m.reg 2 - 16) 16 a) m m' ∧
    ((m'.reg 10 = 0 ∧ Heap L m') ∨
     (m'.reg 10 ≠ 0 ∧ Heap (L ++ [(m'.reg 10, (m.reg 11).toNat)]) m' ∧
      RamRange (m'.reg 10) (m.reg 11).toNat ∧ Present m' (m'.reg 10) (m.reg 11).toNat ∧
      (∀ a, InRange (m'.reg 10) (m.reg 11).toNat a → Priv L a) ∧
      (∀ a, Priv (L ++ [(m'.reg 10, (m.reg 11).toNat)]) a → Priv L a)))

/-- `alloc`'s contract over the image `img` (programme plan S38.4): `Spec` from `AllocPre L` to
`AllocPost L` for every live list `L`. `Final.lean` states it at `zesuImage`. -/
def AllocF.Contract (img : Image) : Prop :=
  ∀ L, Spec img allocEntry 53 (AllocPre L) (AllocPost L)

def FreePre (L : List (Word × Nat)) (m : Machine) : Prop :=
  Heap L m ∧ (m.reg 11, (m.reg 12).toNat) ∈ L ∧ 0 < (m.reg 12).toNat ∧
    (m.reg 12).toNat < 2 ^ 63 ∧ (m.reg 13).toNat ≤ 4 ∧
    ((m.reg 13).toNat ≤ 3 ∨ 8 < (m.reg 12).toNat) ∧ StackOk m 16 ∧ RetAligned m ∧
    CalleeFrameFree (Priv L) m ∧
    ∀ a, InRange (m.reg 2 - 16) 16 a → ¬ InRange (m.reg 11) (m.reg 12).toNat a

/-- `free` takes a live block back into `Priv`. -/
def FreePost (L : List (Word × Nat)) (m m' : Machine) : Prop :=
  Returns m m' ∧
    SameOutside (fun a => Priv L a ∨ InRange (m.reg 11) (m.reg 12).toNat a ∨
      InRange (m.reg 2 - 16) 16 a) m m' ∧
    Heap (L.erase (m.reg 11, (m.reg 12).toNat)) m' ∧
    (∀ a, Priv (L.erase (m.reg 11, (m.reg 12).toNat)) a →
      Priv L a ∨ InRange (m.reg 11) (m.reg 12).toNat a)

end Alloc
end ZesuExec.Fn
