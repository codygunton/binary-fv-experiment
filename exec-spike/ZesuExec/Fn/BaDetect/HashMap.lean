import ZesuExec.Fn.TX.Spec
import ZesuExec.Fn.Alloc.Contract
import ZesuExec.Image.Names

/-!
# Zig 0.16 `std.HashMapUnmanaged(K, V, _, 80)` in memory (programme plan S34 step 2)

Transcribed from the pinned toolchain's `lib/std/hash_map.zig` (Zig 0.16.0, the `build-recipe.json`
compiler) and checked against the ELF (`BAD+0x259c`..`BAD+0x2630`: the inlined iterator of
`evm_state`; `HmPutKA+0x1a8`..`HmPutKA+0x1ac`: the 0x50-byte `KnownAcct` stride).

A map is a 16-byte header `{metadata, size: u32, available: u32}` (`pointer_stability` is
zero-sized in a release build). A map with `metadata ≠ 0` owns one allocator block (`allocate`):
`{values, keys, capacity: u32}` (24 bytes), then `capacity` metadata bytes (bit 7: used; `0`:
free; `1`: tombstone), then the keys, then the values, each aligned to its type; the header's
`metadata` points 24 bytes into the block. `Lay` gives key and value size and alignment.

`Wf l m h`: the header at `h` and, with metadata, its block: present RAM, the capacity a power of
two from 8 to `2^31`, the `values`/`keys` words where `allocate` puts them, the number of used
metadata bytes equal to `size`, and `size + available` within the 80% load bound. `block l m h`
is the block as the allocator's live list records it, `(start, bytes)`.
-/

namespace ZesuExec.Fn.HashMap
open ZesuExec ZesuExec.Machine ZesuExec.Sym

abbrev w (n : Nat) : Word := BitVec.ofNat 64 n

/-- `n` bytes at `base + off`, little-endian; an absent byte reads `0` (the executor's `init`). -/
def rd (m : Machine) (base : Word) (off n : Nat) : Word :=
  ofBytesLE (byteList (fun j => (m.mem (base + w j)).getD 0) off n)

def alignUp (x a : Nat) : Nat := (x + a - 1) / a * a

/-- Key and value size and alignment of one map type. -/
structure Lay where
  ksz : Nat
  kal : Nat
  vsz : Nat
  val : Nat

def Lay.keysOff (l : Lay) (c : Nat) : Nat := alignUp (24 + c) l.kal
def Lay.valsOff (l : Lay) (c : Nat) : Nat := alignUp (l.keysOff c + c * l.ksz) l.val
def Lay.maxAl (l : Lay) : Nat := max 8 (max l.kal l.val)
/-- `allocate`'s `total_size`. -/
def Lay.total (l : Lay) (c : Nat) : Nat := alignUp (l.valsOff c + c * l.vsz) l.maxAl

/-! ## The header and the block -/

def mdp (m : Machine) (h : Word) : Word := rd m h 0 8
def size (m : Machine) (h : Word) : Nat := (rd m h 8 4).toNat
def avail (m : Machine) (h : Word) : Nat := (rd m h 12 4).toNat
def blk (m : Machine) (h : Word) : Word := mdp m h - w 24
def cap (m : Machine) (h : Word) : Nat := (rd m (blk m h) 16 4).toNat
def valsP (m : Machine) (h : Word) : Word := rd m (blk m h) 0 8
def keysP (m : Machine) (h : Word) : Word := rd m (blk m h) 8 8
/-- Metadata byte `i`. -/
def mb (m : Machine) (h : Word) (i : Nat) : Nat := (rd m (blk m h) (24 + i) 1).toNat
def Used (m : Machine) (h : Word) (i : Nat) : Prop := 128 ≤ mb m h i
def nUsed (m : Machine) (h : Word) : Nat := (List.range (cap m h)).countP fun i => 128 ≤ mb m h i
def keyAt (l : Lay) (m : Machine) (h : Word) (i : Nat) : Word := keysP m h + w (i * l.ksz)
def valAt (l : Lay) (m : Machine) (h : Word) (i : Nat) : Word := valsP m h + w (i * l.vsz)

/-- The map's block as the allocator's live list records it. -/
def block (l : Lay) (m : Machine) (h : Word) : Word × Nat := (blk m h, l.total (cap m h))

/-- An address in the block of the map at `h` (none without metadata). -/
def InBlock (l : Lay) (m : Machine) (h a : Word) : Prop :=
  mdp m h ≠ 0 ∧ InRange (blk m h) (l.total (cap m h)) a

/-- The header and the block are in place (no claim on the counts). -/
def WfB (l : Lay) (m : Machine) (h : Word) : Prop :=
  RamRange h 16 ∧ Present m h 16 ∧
  (mdp m h ≠ 0 →
    (∃ k, 3 ≤ k ∧ k ≤ 31 ∧ cap m h = 2 ^ k) ∧
    (blk m h).toNat % l.maxAl = 0 ∧ RamRange (blk m h) (l.total (cap m h)) ∧
    Present m (blk m h) (l.total (cap m h)) ∧ Disjoint (h, 16) (block l m h) ∧
    valsP m h = blk m h + w (l.valsOff (cap m h)) ∧ keysP m h = blk m h + w (l.keysOff (cap m h)))

/-- The counts: `size` is the number of used slots, `size + available` within the load bound. -/
def Counts (m : Machine) (h : Word) : Prop :=
  (mdp m h = 0 → size m h = 0 ∧ avail m h = 0) ∧
  (mdp m h ≠ 0 → nUsed m h = size m h ∧ size m h + avail m h ≤ cap m h * 80 / 100)

def Wf (l : Lay) (m : Machine) (h : Word) : Prop := WfB l m h ∧ Counts m h

/-! ## The map types `detectAndRecord` touches -/

/-- `evm_state`: `[20]u8 → state.Account` (0xc0 bytes, `u256` alignment 16). -/
def acctLay : Lay := ⟨20, 1, 0xc0, 16⟩
/-- An account's `storage`: `u256 → EvmStorageSlot` (0x70 bytes). -/
def storLay : Lay := ⟨32, 16, 0x70, 16⟩
/-- `committed`: `[20]u8 → KnownAcct` (0x50 bytes). -/
def knownLay : Lay := ⟨20, 1, 0x50, 16⟩
/-- `committed_storage`: `[20]u8 → SlotMapUnmanaged(u256)` (a 16-byte header). -/
def csLay : Lay := ⟨20, 1, 16, 8⟩
/-- `SlotMapUnmanaged(u256)`: `u256 → u256`. -/
def slotLay : Lay := ⟨32, 16, 32, 16⟩

end ZesuExec.Fn.HashMap
