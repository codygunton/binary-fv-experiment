import ZesuExec.Fn.DTF.Spec
import ZesuExec.Fn.Alloc.Snap

/-!
# DTF `decodeTxFields`: `Post` on Unicorn snapshots (contract rule (b))

A `Snap` holds what `tools/snap_post.py --kind dtf` reads from a `zesu-snap/1` snapshot: the
registers at entry and exit, the exit `pc`, the payload bytes (`a4` bytes at `a3`) at entry, the
exit bytes of the result and of every buffer its slices point to (`segs`), and the address of
every changed byte. `dtfOk` is `Pre`'s `tx_type ≤ 4` and `Post` on these values: the return
(`Returns`); only bytes of the result, of the stack below `sp`, of the scratch word and of the
allocator's arena changed (`SameOutside`, the arena being `Priv []` of the proved allocator); and
the error halfword 3, or 0 with `decode` of the payload succeeding and the result holding the
transaction (`TxAt`: every scalar field's bytes, each slice's pointer and length and the bytes it
points to, the access list's entry images, the authorization tuples). The allocator state
(`Heap`) is not tested here (the allocator's own snapshots test it).
-/

namespace ZesuExec.Fn.DTF

structure Snap where
  /-- `x1 … x31` at entry and at the return -/
  regs0 : List Nat
  regs1 : List Nat
  pc1 : Nat
  /-- the payload bytes at entry -/
  payload : List Nat
  /-- `(base, bytes)` runs of the exit memory -/
  segs : List (Nat × List Nat)
  /-- every byte address whose value changed -/
  changed : List Nat

def Snap.r0 (s : Snap) (i : Nat) : Nat := s.regs0.getD (i - 1) 0
def Snap.r1 (s : Snap) (i : Nat) : Nat := s.regs1.getD (i - 1) 0

/-- `n` exit bytes at `a`, from one run. -/
def readB (segs : List (Nat × List Nat)) (a n : Nat) : Option (List Nat) :=
  segs.findSome? fun (b, bs) =>
    if b ≤ a ∧ a + n ≤ b + bs.length then some ((bs.drop (a - b)).take n) else none

/-- The little-endian word at `a`. -/
def wordB (segs : List (Nat × List Nat)) (a : Nat) : Option Nat :=
  (readB segs a 8).map fun bs => bs.foldr (fun x acc => x + 256 * acc) 0

/-- `leBytes n v` as numbers. -/
def leN (n v : Nat) : List Nat := (List.range n).map fun j => v / 256 ^ j % 256

def bytesB (segs : List (Nat × List Nat)) (a : Nat) (bs : List Nat) : Bool :=
  readB segs a bs.length == some bs

def ramB (p n : Nat) : Bool := Layout.ramLo ≤ p && p + n ≤ Layout.ramHi

/-- `SliceAt`. -/
def sliceB (segs : List (Nat × List Nat)) (a len : Nat) (bs : List Nat) : Bool :=
  match wordB segs a, wordB segs (a + 8) with
  | some p, some n => n == len && (bs.isEmpty || (ramB p bs.length && bytesB segs p bs))
  | _, _ => false

/-- One access list entry at `q` (`entryBytes` with the image read off the memory: the keys
pointer, 4 padding bytes after a 20-byte address) and its keys. -/
def entryB (segs : List (Nat × List Nat)) (q : Nat) (e : TX.EntryValue) : Bool :=
  e.address.length == 20 &&
  bytesB segs (q + 8) (leN 8 e.keys.length ++ e.address.map BitVec.toNat) &&
  (readB segs (q + 36) 4).isSome &&
  match wordB segs q with
  | some kp => e.keys.isEmpty ||
      (ramB kp (TX.keySize * e.keys.length) && bytesB segs kp (e.keys.flatten.map BitVec.toNat))
  | none => false

/-- The access list slice at `a`. -/
def alB (segs : List (Nat × List Nat)) (a : Nat) (es : List TX.EntryValue) : Bool :=
  match wordB segs a, wordB segs (a + 8) with
  | some p, some n => n == es.length &&
      (es.isEmpty || ramB p (TX.entrySize * es.length)) &&
      (List.range es.length).all fun i => entryB segs (p + TX.entrySize * i) (es.getD i ⟨[], []⟩)
  | _, _ => false

/-- `AuthAt`. -/
def authB (segs : List (Nat × List Nat)) (q : Nat) (t : Auth) : Bool :=
  bytesB segs q (leN 32 t.chainId) && bytesB segs (q + 0x20) (leN 32 t.r) &&
  bytesB segs (q + 0x40) (leN 32 t.s) && bytesB segs (q + 0x60) (leN 8 t.nonce) &&
  bytesB segs (q + 0x68) (leN 8 t.v) && bytesB segs (q + 0x70) (t.address.map BitVec.toNat)

/-- The authorization slice at `a`. -/
def authsB (segs : List (Nat × List Nat)) (a : Nat) (ts : List Auth) : Bool :=
  match wordB segs a, wordB segs (a + 8) with
  | some p, some n => n == ts.length && (ts.isEmpty || ramB p (0x90 * ts.length)) &&
      (List.range ts.length).all fun i =>
        authB segs (p + 0x90 * i) (ts.getD i ⟨0, [], 0, 0, 0, 0⟩)
  | _, _ => false

/-- An optional field with its tag byte. -/
def optB (segs : List (Nat × List Nat)) (a tag : Nat) : Option (List Nat) → Bool
  | some bs => bytesB segs a bs && bytesB segs tag [1]
  | none => bytesB segs tag [0]

/-- `TxAt`. -/
def txAtB (segs : List (Nat × List Nat)) (res : Nat) (tx : Tx) : Bool :=
  bytesB segs res (leN 16 tx.gasPrice) &&
  optB segs (res + 0x10) (res + 0x20) (tx.gasPriorityFee.map (leN 16)) &&
  bytesB segs (res + 0x30) (leN 32 tx.value) &&
  bytesB segs (res + 0x50) (leN 16 tx.maxFeePerBlobGas) &&
  bytesB segs (res + 0x60) (leN 32 tx.r) && bytesB segs (res + 0x80) (leN 32 tx.s) &&
  optB segs (res + 0xa0) (res + 0xa8) (tx.chainId.map (leN 8)) &&
  bytesB segs (res + 0xb0) (leN 8 tx.nonce) && bytesB segs (res + 0xb8) (leN 8 tx.gasLimit) &&
  sliceB segs (res + 0xc0) tx.data.length (tx.data.map BitVec.toNat) &&
  alB segs (res + 0xd0) tx.accessList &&
  sliceB segs (res + 0xe0) tx.blobHashes.length (tx.blobHashes.flatten.map BitVec.toNat) &&
  authsB segs (res + 0xf0) tx.authorizationList &&
  bytesB segs (res + 0x100) (leN 8 tx.v) && bytesB segs (res + 0x108) [tx.txType % 256] &&
  optB segs (res + 0x109) (res + 0x11d) (tx.to.map (·.map BitVec.toNat))

/-- `Returns`: `pc` is `ra` with bit 0 clear, `sp`, `s0`–`s11` kept. -/
def returnsB (s : Snap) : Bool :=
  s.pc1 == s.r0 1 - s.r0 1 % 2 &&
    [2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all fun i => s.r1 i == s.r0 i

def inSpan (lo n a : Nat) : Bool := lo ≤ a && a < lo + n

/-- `tx_type ≤ 4` and `Post` on a snapshot of `decodeTxFields`. -/
def dtfOk (s : Snap) : Bool :=
  let res := s.r0 10; let t := s.r0 12; let sp := s.r0 2
  t ≤ 4 && returnsB s &&
  s.changed.all (fun a => inSpan res resultBytes a || inSpan (sp - stackBytes) stackBytes a ||
    inSpan Layout.extraParams 8 a || Alloc.arenaB a) &&
  (bytesB s.segs (res + errOff) [3, 0] ||
   (bytesB s.segs (res + errOff) [0, 0] &&
    match decode t (s.payload.map (BitVec.ofNat 8)) with
    | some tx => txAtB s.segs res tx
    | none => false))

end ZesuExec.Fn.DTF
