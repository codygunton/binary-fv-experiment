import ZesuExec.Fn.BaDetect.HashMap
import ZesuExec.Fn.BaDetect.Addr
import ZesuExec.Fn.BaDetect.HmPutKA.Addr
import ZesuExec.Fn.BaDetect.HmGopCS.Addr
import ZesuExec.Fn.BaDetect.HmGopU.Addr
import ZesuExec.Fn.BaDetect.HmIdxA.Addr

/-!
# Draft contracts of the hash-map callees of `detectAndRecord`'s multi-entry region

Draft, unreviewed (`map/reviews.json`, `STATEMENTS.md` S34). Each is a `Prop` that `BAD`'s
region proofs take as a hypothesis (programme plan rule 11: `closed-on-assumptions`); none is
proved here. Drafted from the pinned `std/hash_map.zig` and the callees' code:

* `HmPutKA` `committed.put(a0 = map, a1 = &allocator, a2 = &key[20], a3 = &value)`;
* `HmGopCS` `committed_storage.getOrPut(a0 = &result, a1 = map, a2 = &allocator, a3 = &key[20])`;
* `HmGopU` `SlotMapUnmanaged(u256).getOrPutContext(a0 = &result, a1 = map, a2 = &allocator,
  a3..a6 = key)`;
* `HmIdxA` `getIndex(a0 = &result, a1 = &header copy, a2 = &key[20])` on any `[20]u8`-keyed map
  (the code reads only the metadata and the keys).

A result `GetOrPutResult` is `{key_ptr, value_ptr, found_existing: u8}` with the error code
(`u16`, `0` on success) at `+0x18`; `getIndex`'s `?usize` is `{index, is_some: u8}`.

Common to the three that may allocate (`MapPre`, `MapFoot`, `HeapStep`): the allocator object is
`alt_fl_alloc`'s (`vtable`), its state `Heap L`; the map is `Wf`, its block live in `L`; `512`
bytes of stack below `sp` (the deepest call chain: `HmPutKA`'s 464) outside the allocator's
arena. Memory changes only in the allocator's private memory, the stack, the header, the result
and the map's old block; the new live list replaces at most the map's block, a new block coming
from `Priv L`; `Priv` only shrinks, except by the freed old block. The bound `hmBound = 2^80`
covers a grow of a `2^31`-slot map (every probe loop is bounded by the capacity). Each contract
is over any image `img` (programme plan S38.5): `BAD`'s plan takes them as hypotheses at `img`.
-/

namespace ZesuExec.Fn.BaDetect
open ZesuExec ZesuExec.Machine ZesuExec.Fn.HashMap

/-- Stack a hash-map callee uses below `sp`. -/
def hmStk : Nat := 512
/-- Instruction bound of every hash-map callee. -/
def hmBound : Nat := 2 ^ 80

/-- `alt_fl_alloc`'s allocator vtable. -/
def vtable : Nat := sym% alt_fl_alloc.vtable

/-- The 16-byte allocator object `{ctx, vtable}` at `p` is `alt_fl_alloc`'s. -/
def AllocObj (m : Machine) (p : Word) : Prop := Present m p 16 ∧ rd m p 8 8 = w vtable

variable {img : Image} (A : AllocContract img)

def StackFree (m : Machine) : Prop :=
  StackOk m hmStk ∧ RetAligned m ∧ ∀ a, InRange (m.reg 2 - w hmStk) hmStk a → ¬ A.Arena a

/-- What a map operation on the map `h` (layout `l`) with allocator object `p` assumes. -/
def MapPre (l : Lay) (L : List (Word × Nat)) (h p : Word) (m : Machine) : Prop :=
  A.Heap L m ∧ Wf l m h ∧ (mdp m h ≠ 0 → block l m h ∈ L) ∧ StackFree A m ∧ AllocObj m p ∧
  (∀ a, InRange h 16 a ∨ InRange p 16 a → ¬ A.Priv L a ∧ ¬ InRange (m.reg 2 - w hmStk) hmStk a)

/-- Where a map operation may write: the allocator's private memory, the stack, the header, the
result (`nres` bytes at `res`) and the map's block. -/
def MapFoot (l : Lay) (L : List (Word × Nat)) (h res : Word) (nres : Nat) (m : Machine)
    (a : Word) : Prop :=
  A.Priv L a ∨ InRange (m.reg 2 - w hmStk) hmStk a ∨ InRange h 16 a ∨ InRange res nres a ∨
    InBlock l m h a

/-- The allocator after a map operation: the live list with at most the map's block replaced by
one taken from `Priv L`. -/
def HeapStep (l : Lay) (L : List (Word × Nat)) (h : Word) (m m' : Machine) : Prop :=
  ∃ L', A.Heap L' m' ∧
    (∀ b ∈ L, b ∈ L' ∨ (mdp m h ≠ 0 ∧ b = block l m h)) ∧
    (∀ b ∈ L', b ∈ L ∨ (mdp m' h ≠ 0 ∧ b = block l m' h ∧ ∀ a, InRange b.1 b.2 a → A.Priv L a)) ∧
    (∀ a, A.Priv L' a → A.Priv L a ∨ InBlock l m h a) ∧
    (mdp m' h ≠ 0 → block l m' h ∈ L' ∧
      ((mdp m h ≠ 0 ∧ block l m' h = block l m h) ∨ ∀ a, InBlock l m' h a → A.Priv L a))

/-- `GetOrPutResult` at `res` names slot `i` of the map at `h` after the call. -/
def GopRes (l : Lay) (m' : Machine) (h res : Word) (i : Nat) : Prop :=
  mdp m' h ≠ 0 ∧ i < cap m' h ∧ Used m' h i ∧ rd m' res 0 8 = keyAt l m' h i ∧
    rd m' res 8 8 = valAt l m' h i

/-- Every used slot `j` of the map at `h` after the call that is not `fresh` holds, byte for
byte, the value of a distinct used slot `src j` before it (a rehash or an in-place insert). -/
def ValsFrom (l : Lay) (m m' : Machine) (h : Word) (fresh : Nat → Prop) : Prop :=
  mdp m' h ≠ 0 → ∃ src : Nat → Nat, ∀ j < cap m' h, Used m' h j → ¬ fresh j →
    mdp m h ≠ 0 ∧ src j < cap m h ∧ Used m h (src j) ∧
    (∀ t < l.vsz, m'.mem (valAt l m' h j + w t) = m.mem (valAt l m h (src j) + w t)) ∧
    ∀ j' < cap m' h, Used m' h j' → ¬ fresh j' → src j' = src j → j' = j

/-- `committed.put` (`[20]u8 → KnownAcct`). -/
def PutKASpec : Prop :=
  ∀ L, Spec img addr% HmPutKA hmBound
    (fun m => MapPre A knownLay L (m.reg 10) (m.reg 11) m ∧ Present m (m.reg 12) 20 ∧
      Present m (m.reg 13) 0x50 ∧ m.reg 10 ≠ 0)
    (fun m m' => Returns m m' ∧ SameOutside (MapFoot A knownLay L (m.reg 10) 0 0 m) m m' ∧
      HeapStep A knownLay L (m.reg 10) m m' ∧ Wf knownLay m' (m.reg 10))

/-- `committed_storage.getOrPut` (`[20]u8 → SlotMapUnmanaged(u256)`): besides the slot, the used
values of the new map are the old used values (byte for byte), except a fresh slot. -/
def GopCSSpec : Prop :=
  ∀ L, Spec img addr% HmGopCS hmBound
    (fun m => MapPre A csLay L (m.reg 11) (m.reg 12) m ∧ Present m (m.reg 13) 20 ∧
      Present m (m.reg 10) 32 ∧ RamRange (m.reg 10) 32 ∧
      (∀ a, InRange (m.reg 10) 32 a → ¬ A.Arena a ∧ ¬ InRange (m.reg 2 - w hmStk) hmStk a ∧
        ¬ InRange (m.reg 11) 16 a))
    (fun m m' => Returns m m' ∧
      SameOutside (MapFoot A csLay L (m.reg 11) (m.reg 10) 32 m) m m' ∧
      HeapStep A csLay L (m.reg 11) m m' ∧ Wf csLay m' (m.reg 11) ∧
      (rd m' (m.reg 10) 24 2 = 0 → ∃ i, GopRes csLay m' (m.reg 11) (m.reg 10) i ∧
        ValsFrom csLay m m' (m.reg 11) (fun j => j = i ∧ rd m' (m.reg 10) 16 1 = 0)) ∧
      (rd m' (m.reg 10) 24 2 ≠ 0 → ValsFrom csLay m m' (m.reg 11) (fun _ => False)))

/-- `SlotMapUnmanaged(u256).getOrPutContext` (`u256 → u256`, the key in `a3..a6`). -/
def GopUSpec : Prop :=
  ∀ L, Spec img addr% HmGopU hmBound
    (fun m => MapPre A slotLay L (m.reg 11) (m.reg 12) m ∧
      Present m (m.reg 10) 32 ∧ RamRange (m.reg 10) 32 ∧
      (∀ a, InRange (m.reg 10) 32 a → ¬ A.Arena a ∧ ¬ InRange (m.reg 2 - w hmStk) hmStk a ∧
        ¬ InRange (m.reg 11) 16 a))
    (fun m m' => Returns m m' ∧
      SameOutside (MapFoot A slotLay L (m.reg 11) (m.reg 10) 32 m) m m' ∧
      HeapStep A slotLay L (m.reg 11) m m' ∧ Wf slotLay m' (m.reg 11) ∧
      (rd m' (m.reg 10) 24 2 = 0 → ∃ i, GopRes slotLay m' (m.reg 11) (m.reg 10) i))

/-- `getIndex` on a `[20]u8`-keyed map whose header (a copy) is at `a1`: reads only. -/
def IdxASpec (img : Image) : Prop :=
  ∀ l : Lay, l.ksz = 20 → l.kal = 1 → Spec img addr% HmIdxA hmBound
    (fun m => Wf l m (m.reg 11) ∧ StackOk m hmStk ∧ RetAligned m ∧ Present m (m.reg 12) 20 ∧
      Present m (m.reg 10) 16 ∧ RamRange (m.reg 10) 16 ∧
      ∀ a, InRange (m.reg 10) 16 a → ¬ InRange (m.reg 2 - w hmStk) hmStk a)
    (fun m m' => Returns m m' ∧
      SameOutside (fun a => InRange (m.reg 2 - w hmStk) hmStk a ∨ InRange (m.reg 10) 16 a) m m' ∧
      (rd m' (m.reg 10) 8 1 ≠ 0 → mdp m (m.reg 11) ≠ 0 ∧
        (rd m' (m.reg 10) 0 8).toNat < cap m (m.reg 11) ∧ Used m (m.reg 11) (rd m' (m.reg 10) 0 8).toNat))

end ZesuExec.Fn.BaDetect
