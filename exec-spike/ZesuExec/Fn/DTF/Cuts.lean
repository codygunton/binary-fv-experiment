import ZesuExec.Fn.DTF.Runs
import ZesuExec.Fn.DTF.Rows
import ZesuExec.Fn.DTF.BufRows
import ZesuExec.Fn.F0.Proof
import ZesuExec.Fn.F1.Proof
import ZesuExec.Fn.F2.Proof
import ZesuExec.Fn.F4.Proof
import ZesuExec.Fn.TX.Proof
import ZesuExec.Fn.Preserve
import ZesuExec.Vc.Tactics

/-!
# DTF cut assertions, callees, budgets and plan (programme plan S7 step 3)

`σ` = `Sig`: the allocator assumptions, the parameters (`payload`, `L`) and the entry machine.
`txAccessList`'s callee is `TX.tx_spec` (bound `TX.bound = 32 · 2^30 + 424`, TX's budget for the
largest input an input area can hold).

Assertions (one generic form per kind, instantiated by the cut table of `Regions.lean`):

* the entry: `σ.m` itself with `Pre`;
* a cut reached by a jump or a branch (`PlainA`): `pc`; `Common` (the frame, saved registers,
  `SameOutside` from the entry, presence); `ShapeOk` (the registers and frame
  slots of the cut's shape hold the frame, result and allocator pointers and the vtable word);
  `ArmOk` (`tx_type` is one of the arms that reach the cut); `RestOk` (every location of the
  `rest` slice after `k` top-level items holds `inp + c` / `len - c`, `c` the bytes of the first
  `k` items of the payload, each an `rlp.decodeItem` success, `skip k`); `HeapA`: one live list
  `L` with DTF's blocks `Xo ++ Xl` (`Live`), the loop state `Extra` over the loop's blocks `Xl`
  (the jump-table word address at `0x80000574`, the store slot of a list buffer at `0x80002138`
  and `0x80002434`, the written result at `0x800011f8`, the list loops' headers and buffers), and
  the result buffers' rows `BufsOk` over `Xo` (`cutBufs`); `CurOk` at a byte-loop head (the
  cursor and end registers point into the payload, `cur < end ≤ len`, `end - cur ≤ 32`);
  `ChecksOk` (the items before `rest` pass their checks); `FieldsOk` (the item values the cut's
  `cutFields` row places in registers and frame words: limbs of numbers, payload pointers and
  lengths, a byte loop's accumulator);
* a call return site (`RetA`, TX's `ARet`): the call-site predicate (`Common`, the shape, arms
  and `rest` at the call instruction, the return address and the callee's index) at the machine of
  the call, and the callee's `Post` from it; a return site also reached by a jump
  (`0x80002a6c`) has the disjunction.

Not yet stated (open assertion items, `OPEN/DTF/CUTS.md`): the `cutBufs`/`siteBufs` rows (the
tables are empty; `Xo` survives every callee, `RetHeap`). The success write at `0x80002dc4`
stays open until those rows are added.

Budgets: `K + 256 · (rest length) + inner`, `K` the longest path to the return over the cut graph
(back edges of the two list loops and the byte loops' self edges removed, callee bounds added,
640 for every entry into a byte loop, 704 into one of the five inside the authorization list),
`inner` = `20 · (end - cursor)` at a byte-loop head (`22 ·` inside the authorization list: the
chainId and r loops take 22 instructions a byte) and `256 · (list bytes left)` inside the hash
and authorization list loops.
-/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

abbrev w (n : Nat) : Word := BitVec.ofNat 64 n

structure Sig where
  A : AllocContract zesuImage
  g : Params
  m : Machine

namespace Sig
variable (σ : Sig)
abbrev S : Word := σ.m.reg 2
abbrev res : Word := σ.m.reg 10
abbrev ao : Word := σ.m.reg 11
abbrev t : Nat := (σ.m.reg 12).toNat
abbrev inp : Word := σ.m.reg 13
abbrev len : Nat := (σ.m.reg 14).toNat
/-- The frame base `S - 0x370`. -/
abbrev fr : Word := σ.S - w frameBytes
abbrev payload : List Byte := σ.g.payload
end Sig

/-! ## Region bases, environments -/

/-- Region bases and sizes, indices as in `Regions.lean`; region 4 is `a0` at the cut. -/
def regionsOf (sh : Shape) (σ : Sig) (m : Machine) : List (Word × Nat) :=
  [(σ.fr, frameBytes), (σ.res, resultBytes), (σ.ao, 16), (σ.inp, σ.len)] ++
    sh.extra.map fun R => (m.reg 10, R.size.getD 0)

/-- `entryEnv` with the payload-pointer variables: `var (32 + i)` = register `i` minus the payload
base, `var (64 + j)` = the frame word at `8 j` minus the payload base. -/
def envOf (sh : Shape) (σ : Sig) (m : Machine) : Env :=
  { entryEnv m (regionsOf sh σ m) with
    vars := fun i => if i < 32 then m.reg (Fin.ofNat 32 i)
      else if i < 64 then m.reg (Fin.ofNat 32 (i - 32)) - σ.inp
      else TX.wordAt m (σ.fr + w (8 * (i - 64))) - σ.inp }

/-! ## Common facts -/

/-- Register `k` of the save area `S - 8(k+1)`: `ra`, `s0`, `s1`, `s2`, …, `s11`. -/
def savedReg (k : Nat) : Fin 32 :=
  if k = 0 then 1 else if k = 1 then 8 else if k = 2 then 9 else Fin.ofNat 32 (k + 15)

/-- The caller's memory DTF owns or may change: the result, its stack, the scratch word. -/
def Owned (σ : Sig) (a : Word) : Prop :=
  InRange σ.res resultBytes a ∨ InRange (σ.S - w stackBytes) stackBytes a ∨ InRange TX.scratch 8 a

/-- The live list `L` is the caller's `g.L` and DTF's blocks `X`, each carved from `Priv g.L`. -/
def Live (σ : Sig) (m : Machine) (L X : List (Word × Nat)) : Prop :=
  σ.A.Heap L m ∧ L.Perm (σ.g.L ++ X) ∧
  ∀ b ∈ X, 0 < b.2 ∧ RamRange b.1 b.2 ∧ ∀ a, InRange b.1 b.2 a → σ.A.Priv σ.g.L a

/-- After the prologue. The live list is stated once per cut beside the facts that name its blocks
(`HeapA`, `IdxOk`). -/
def Common (σ : Sig) (m : Machine) : Prop :=
  σ.m.pc.toNat = entry ∧ Pre σ.A σ.g σ.m ∧ RodataLoaded zesuImage m ∧
  (∀ k < 13, m.load (σ.S - w (8 * (k + 1))) 8 = some (σ.m.reg (savedReg k))) ∧
  Present m (σ.S - w stackBytes) stackBytes ∧ Present m σ.res resultBytes ∧
  Present m TX.scratch 8 ∧
  SameOutside (fun a => Owned σ a ∨ σ.A.Priv σ.g.L a) σ.m m

/-- The word a shape value stands for (`none`: a payload pointer or a slot base, which carry no
fact). -/
def Val.word (σ : Sig) : Val → Option Word
  | .fr k => some (σ.fr + w k)
  | .res k => some (σ.res + w k)
  | .ao k => some (σ.ao + w k)
  | .vt => some (w TX.vtable)
  | .inp => none
  | .slot => none

def ShapeOk (σ : Sig) (sh : Shape) (m : Machine) : Prop :=
  (∀ p ∈ sh.regs, ∀ v, p.2.word σ = some v → m.reg (Fin.ofNat 32 p.1) = v) ∧
  (∀ p ∈ sh.slots, ∀ v, p.2.word σ = some v → m.load (σ.fr + w p.1) 8 = some v)

/-- No arm before the dispatch. -/
def ArmOk (σ : Sig) (arms : List Nat) : Prop := arms = [] ∨ σ.t ∈ arms

/-- Bytes of the first `k` items of `b`, each a `decodeItem` success; an item consumes
`(h + p) mod 2^64` bytes (`TX.itemConsumed`), as the binary adds it to `rest` and as the reference
decoder's `item` drops it. -/
def skip : Nat → List Byte → Option Nat
  | 0, _ => some 0
  | k + 1, b =>
    match F2.decode b with
    | .success _ h p => (skip k (b.drop (TX.itemConsumed h p))).map (TX.itemConsumed h p + ·)
    | .error => none

def Loc.word (σ : Sig) (m : Machine) : Loc → Word
  | .reg i => m.reg (Fin.ofNat 32 i)
  | .slot o => TX.wordAt m (σ.fr + w o)

def RestOk (σ : Sig) (m : Machine) (rs : List RestLoc) : Prop :=
  ∀ r ∈ rs, ∃ c, skip r.k σ.payload = some c ∧
    r.loc.word σ m = if r.len then w σ.len - w c else σ.inp + w c

/-- Limb `i` (64 bits, least significant first) of the number `x`. -/
def limb (x i : Nat) : Word := w (x / 2 ^ (64 * i))

/-- An item's value as a number of at most `n` bytes from its payload length `p` and bytes `b`:
`be b`, or `2^(8n) - 1` when the payload is longer (the clamping helpers `txNonce`, `txU128`;
`txU64`/`txU256` fail instead, and `ChecksOk` excludes the longer payload). -/
def numVal (n p : Nat) (b : List Byte) : Nat := if n < p then 2 ^ (8 * n) - 1 else be b

/-- `x` is `v` of item `v.k` (payload offset `c`, header `h`, payload length `p`) at machine `m`;
`decodeItem`'s `result40` reports pointer 1 for the empty string `0x80`. -/
def FieldVal.At (σ : Sig) (m : Machine) (c h p : Nat) (x : Word) : FieldVal → Prop
  | .ptr _ => x = if (σ.payload.drop c).head? = some 128 then 1 else σ.inp + w (c + h)
  | .len _ => x = w p
  | .num _ n i => x = limb (numVal n p (TX.itemPayload (σ.payload.drop c) h p)) i
  | .nz _ => x = if p = 0 then 0 else 1
  | .raw _ o n => ∀ j < n, byteOf x j = (TX.itemPayload (σ.payload.drop c) h p).getD (o + j) 0
  | .acc _ n i cur fin => p ≤ n ∧ c + h + p ≤ σ.len ∧ ∃ j < p,
      m.reg (Fin.ofNat 32 cur) = σ.inp + w (c + h + j) ∧
      m.reg (Fin.ofNat 32 fin) = σ.inp + w (c + h + p) ∧
      x = limb (be ((TX.itemPayload (σ.payload.drop c) h p).take j)) i
  | .lc _ => 35 ≤ numVal 32 p (TX.itemPayload (σ.payload.drop c) h p) →
      x = w ((numVal 32 p (TX.itemPayload (σ.payload.drop c) h p) - 35) / 2)
  | .lt _ => x = if 35 ≤ numVal 32 p (TX.itemPayload (σ.payload.drop c) h p) then 1 else 0
  | .lv _ => x = w (legacyV (numVal 32 p (TX.itemPayload (σ.payload.drop c) h p))).2
  | .ty => x = σ.m.reg 12
  | .cst v => x = w v
  | .hwalk _ => ∃ hs, walkList hash (TX.itemPayload (σ.payload.drop c) h p).length
      (TX.itemPayload (σ.payload.drop c) h p) = some hs
  | .awalk _ => ∃ ts, walkList auth (TX.itemPayload (σ.payload.drop c) h p).length
      (TX.itemPayload (σ.payload.drop c) h p) = some ts

/-- `x` is `v` of item `v.k` when that item decodes; nothing is said otherwise. -/
def FieldVal.Holds (σ : Sig) (m : Machine) (v : FieldVal) (x : Word) : Prop :=
  ∀ c, skip v.k σ.payload = some c → ∀ l h p, F2.decode (σ.payload.drop c) = .success l h p →
    v.At σ m c h p x

def FieldsOk (σ : Sig) (m : Machine) (fs : List Field) : Prop :=
  ∀ f ∈ fs, ArmOk σ f.arms → f.v.Holds σ m (f.loc.word σ m)

theorem fieldsOk_nil {σ : Sig} {m : Machine} {fs : List Field} (h : fs = []) :
    FieldsOk σ m fs := fun f hf => by rw [h] at hf; cases hf

/-- Item values a call site holds, by return address (`siteFieldsTable`, `Rows.lean`). -/
def siteFields (r : Nat) : List Field := (siteFieldsTable.lookup r).getD []

/-- Item values a cut reached by jumps and branches holds (`PlainA`), by pc (`cutFieldsTable`,
`Rows.lean`, generated by `OPEN/DTF/shape.py --fields`). -/
def cutFields (pc : Nat) : List Field := (cutFieldsTable.lookup pc).getD []

/-- `[x, x + n)` lies in one of the blocks `X`. -/
def InBlocks (X : List (Word × Nat)) (x : Word) (n : Nat) : Prop :=
  ∃ b ∈ X, ∀ j < n, InRange b.1 b.2 (x + BitVec.ofNat 64 j)

/-- The bytes `bs` at `x`, inside one of the blocks `Xo`. -/
def BytesIn (Xo : List (Word × Nat)) (m : Machine) (x : Word) (bs : List Byte) : Prop :=
  InBlocks Xo x bs.length ∧ BytesAt m x bs

/-- One authorization tuple at `a` (`AuthAt`), its `0x90` bytes inside one of the blocks `Xo` (its
address has at most 20 bytes, so every field lies inside). -/
def AuthIn (Xo : List (Word × Nat)) (m : Machine) (a : Word) (t : Auth) : Prop :=
  AuthAt m a t ∧ InBlocks Xo a 0x90 ∧ t.address.length ≤ 20

/-- `x` points to the buffer `v` in DTF's blocks `Xo` and `n` is its length (in elements), when
its item decodes and passes the check the buffer needs: the payload copy of a nonempty string,
`txAccessList`'s image of the entries (the entries buffer and each keys buffer), the versioned
hashes, the authorization tuples (an empty list's pointer is any word); `cp` (at a `memcpy`
call) the copy's destination and length are `a0` and `a2`, `a2` and `a1` item `k`'s length and
payload pointer. -/
def BufVal.At (σ : Sig) (m : Machine) (Xo : List (Word × Nat)) (x n : Word) : BufVal → Prop
  | .data k => ∀ c, skip k σ.payload = some c → TX.HeaderFits (σ.payload.drop c) → ∀ l h p,
      F2.decode (σ.payload.drop c) = .success l h p → 0 < p →
      n = w p ∧ BytesIn Xo m x (TX.itemPayload (σ.payload.drop c) h p)
  | .al k => ∀ c, skip k σ.payload = some c → ∀ es n',
      TX.candidate (σ.payload.drop c) = .accepted es n' →
      n = w es.length ∧ ∃ is : List TX.EntryImage, is.length = es.length ∧
        (es ≠ [] → BytesIn Xo m x (TX.entriesBytes es is)) ∧
        ∀ y ∈ List.zip es is, y.2.padding.length = 4 ∧
          (y.1.keys ≠ [] → InBlocks Xo y.2.keysPtr (TX.keySize * y.1.keys.length) ∧
            BytesIn Xo m y.2.keysPtr y.1.keys.flatten)
  | .hashes k => ∀ c, skip k σ.payload = some c → ∀ h p,
      F2.decode (σ.payload.drop c) = .success true h p → ∀ hs,
      walkList hash (TX.itemPayload (σ.payload.drop c) h p).length
        (TX.itemPayload (σ.payload.drop c) h p) = some hs →
      n = w hs.length ∧ (hs ≠ [] → BytesIn Xo m x hs.flatten)
  | .auths k => ∀ c, skip k σ.payload = some c → ∀ h p,
      F2.decode (σ.payload.drop c) = .success true h p → ∀ ts,
      walkList auth (TX.itemPayload (σ.payload.drop c) h p).length
        (TX.itemPayload (σ.payload.drop c) h p) = some ts →
      n = w ts.length ∧ (ts ≠ [] → InBlocks Xo x (0x90 * ts.length)) ∧
      ∀ i (hi : i < ts.length), AuthIn Xo m (x + BitVec.ofNat 64 (0x90 * i)) ts[i]
  | .cp k => x = m.reg 10 ∧ n = m.reg 12 ∧ (FieldVal.len k).Holds σ m (m.reg 12) ∧
      (FieldVal.ptr k).Holds σ m (m.reg 11)

def BufsOk (σ : Sig) (m : Machine) (Xo : List (Word × Nat)) (bs : List BufRow) : Prop :=
  ∀ b ∈ bs, ArmOk σ b.arms → b.v.At σ m Xo (b.loc.word σ m) (b.len.word σ m)

theorem bufsOk_nil {σ : Sig} {m : Machine} {Xo : List (Word × Nat)} {bs : List BufRow}
    (h : bs = []) : BufsOk σ m Xo bs := fun b hb => by rw [h] at hb; cases hb

/-- The buffers a call site (by return address) and a cut reached by jumps and branches hold
(`siteBufsTable`, `cutBufsTable`: `BufRows.lean`, generated by `OPEN/DTF/gen_bufs.py`). -/
def siteBufs (r : Nat) : List BufRow := (siteBufsTable.lookup r).getD []
def cutBufs (pc : Nat) : List BufRow := (cutBufsTable.lookup pc).getD []

/-- How the reference decoder checks one top-level item, by its field helper (open assertion
item 2): a string (`txNonce`, `txU128`, `txBytesView`), a string of at most `n` bytes (`txU64`,
`txU256`), a string of 0 or 20 bytes (`txAddr`), the access list (`TX.candidate` accepts), a list
(`txHashList`, `txAuthList`; their elements are checked inside the list loops). -/
inductive Chk
  | str
  | le (n : Nat)
  | addr
  | al
  | list
  deriving DecidableEq, Repr

/-- The checks of `body t`'s top-level items, in order (`fieldCount t` of them). -/
def armChecks : Nat → List Chk
  | 0 => [.str, .str, .le 8, .addr, .le 32, .str, .le 32, .le 32, .le 32]
  | 1 => [.le 8, .str, .str, .le 8, .addr, .le 32, .str, .al, .le 8, .le 32, .le 32]
  | 2 => [.le 8, .str, .str, .str, .le 8, .addr, .le 32, .str, .al, .le 8, .le 32, .le 32]
  | 3 => [.le 8, .str, .str, .str, .le 8, .addr, .le 32, .str, .al, .str, .list, .le 8, .le 32,
    .le 32]
  | _ => [.le 8, .str, .str, .str, .le 8, .addr, .le 32, .str, .al, .list, .le 8, .le 32, .le 32]

/-- The item at the head of `b` passes the check. -/
def Chk.Ok : Chk → List Byte → Prop
  | .str, b => ∃ h p, F2.decode b = .success false h p
  | .le n, b => ∃ h p, F2.decode b = .success false h p ∧ p ≤ n
  | .addr, b => ∃ h p, F2.decode b = .success false h p ∧ (p = 0 ∨ p = 20)
  | .al, b => ∃ es n, TX.candidate b = .accepted es n
  | .list, b => ∃ h p, F2.decode b = .success true h p

/-- The first `k` top-level items pass their checks. -/
def ChecksOk (σ : Sig) (k : Nat) : Prop :=
  ∀ i < k, ∀ c, skip i σ.payload = some c → ∀ ch, (armChecks σ.t)[i]? = some ch →
    ch.Ok (σ.payload.drop c)

/-- The items a cut or call site has checked: as many as its `rest` slice is past. -/
def chkCount (rs : List RestLoc) : Nat := rs.foldl (fun a r => max a r.k) 0

/-- A buffer slot of `n` bytes at `a0`, carved from the allocator's private memory. -/
def SlotOk (σ : Sig) (m : Machine) (n : Nat) : Prop :=
  RamRange (m.reg 10) n ∧ Present m (m.reg 10) n ∧ ∀ a, InRange (m.reg 10) n a → σ.A.Priv σ.g.L a

/-- The result is written: error code 3, or code 0 and the decoded transaction. -/
def Done (σ : Sig) (m : Machine) : Prop :=
  m.load (σ.res + w errOff) 2 = some 3 ∨
  ∃ tx, decode σ.t σ.payload = some tx ∧ m.load (σ.res + w errOff) 2 = some 0 ∧ TxAt m σ.res tx

/-- An array list's header `{p, n, cap}` at frame offset `o`: `n + r ≤ cap` (room for `r` more),
`p ≠ 0`, the buffer of `cap` 32-byte elements one of the loop's blocks `Xl` (when it has one),
holding the `32 n` bytes `bs` from `p`. -/
def ListHdr (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) (o n r : Nat) (bs : List Byte) :
    Prop :=
  ∃ p cap : Word, m.load (σ.fr + w o) 8 = some p ∧ m.load (σ.fr + w (o + 8)) 8 = some (w n) ∧
    m.load (σ.fr + w (o + 16)) 8 = some cap ∧ n + r ≤ cap.toNat ∧ 0 < p.toNat ∧
    (0 < cap.toNat → (p, cap.toNat * 32) ∈ Xl) ∧ bs.length = n * 32 ∧ BytesAt m p bs

/-- The payloads of the first `n` items of `b`. -/
def itemsBytes : Nat → List Byte → List Byte
  | 0, _ => []
  | n + 1, b =>
    match F2.decode b with
    | .success _ h p => TX.itemPayload b h p ++ itemsBytes n (TX.itemRest b h p)
    | .error => []

/-- Top-level item 10 (arm 3's `blobVersionedHashes`) is a list of payload length `p` at `c + h`. -/
def HashList (σ : Sig) (c h p : Nat) : Prop :=
  skip 10 σ.payload = some c ∧ F2.decode (σ.payload.drop c) = .success true h p

/-- The first `n` items of the list payload `pl` are strings of 32 bytes (`hash` accepts each). -/
def HashesOk (pl : List Byte) (n : Nat) : Prop :=
  ∀ i < n, ∀ c, skip i pl = some c → ∃ h, F2.decode (pl.drop c) = .success false h 32

/-- The `txHashList` loop (open assertion item 3) after `n` versioned hashes, `j` bytes of the
list payload: the cursor `s7 = inp + c + h + j`, the bytes left `s6 = p - j`, the count
`s9 = n`, the list header at `S-0x118` with `n` elements holding their payloads; the `n` items
were 32-byte strings. -/
def HashLoop (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) : Prop :=
  ∃ c h p n j, HashList σ c h p ∧ skip n (TX.itemPayload (σ.payload.drop c) h p) = some j ∧
    n ≤ j ∧ m.reg 23 = σ.inp + w (c + h + j) ∧ m.reg 22 = w (p - j) ∧ m.reg 25 = w n ∧
    ListHdr σ m Xl 0x258 n 0 (itemsBytes n (TX.itemPayload (σ.payload.drop c) h p)) ∧
    HashesOk (TX.itemPayload (σ.payload.drop c) h p) n

/-- The loop after the `n + 1`-th hash's item (`k` bytes, in `s4`) decoded, the cursor still at it;
the header has room for `r` more and holds the first `n` payloads; the `n + 1` items were 32-byte
strings, the last one's payload copied to `S-0xe0`. -/
def HashItem (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) (r : Nat) : Prop :=
  ∃ c h p n j k, HashList σ c h p ∧ skip n (TX.itemPayload (σ.payload.drop c) h p) = some j ∧
    skip (n + 1) (TX.itemPayload (σ.payload.drop c) h p) = some (j + k) ∧ n + 1 ≤ j + k ∧
    32 ≤ k ∧ m.reg 23 = σ.inp + w (c + h + j) ∧ m.reg 22 = w (p - j) ∧ m.reg 25 = w n ∧
    m.reg 20 = w k ∧
    ListHdr σ m Xl 0x258 n r (itemsBytes n (TX.itemPayload (σ.payload.drop c) h p)) ∧
    HashesOk (TX.itemPayload (σ.payload.drop c) h p) (n + 1) ∧
    BytesAt m (σ.fr + w 656) (itemsBytes (n + 1) (TX.itemPayload (σ.payload.drop c) h p) |>.drop
      (itemsBytes n (TX.itemPayload (σ.payload.drop c) h p)).length)

/-- At `toOwnedSlice`'s call (`0x80002180`): the list's `N` items, all 32-byte strings, fill its
payload, and the header holds their payloads. -/
def HashDone (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) : Prop :=
  ∃ c h p N, HashList σ c h p ∧ skip N (TX.itemPayload (σ.payload.drop c) h p) = some p ∧
    HashesOk (TX.itemPayload (σ.payload.drop c) h p) N ∧
    ListHdr σ m Xl 0x258 N 0 (itemsBytes N (TX.itemPayload (σ.payload.drop c) h p))

/-- The slot `a0` of the store cut `0x80002138`: `p + 32 n`, `p` the header's buffer, `n = s9`. -/
def HashSlot (σ : Sig) (m : Machine) : Prop :=
  ∃ p, m.load (σ.fr + w 0x258) 8 = some p ∧ m.reg 10 = p + 32 * m.reg 25

/-! ### The `txAuthList` loop (arm 4's item 9; tuple parsing, `OPEN/DTF/CUTS.md`) -/

/-- Top-level item 9 (arm 4's `authorizationList`) is a list of payload length `p` at `c + h`. -/
def AuthList (σ : Sig) (c h p : Nat) : Prop :=
  skip 9 σ.payload = some c ∧ F2.decode (σ.payload.drop c) = .success true h p

/-- Field `i` of the tuple payload `tp`: the offset of its payload in `tp` and the payload
(`(0, [])` when it does not decode). -/
def tupFld (tp : List Byte) (i : Nat) : Nat × List Byte :=
  match skip i tp with
  | some q => match F2.decode (tp.drop q) with
    | .success _ h p => (q + h, TX.itemPayload (tp.drop q) h p)
    | .error => (0, [])
  | none => (0, [])

/-- The tuple `auth` reads from the tuple payload `tp`. -/
def tupVal (tp : List Byte) : Auth :=
  ⟨be (tupFld tp 0).2, (tupFld tp 1).2, be (tupFld tp 2).2, be (tupFld tp 3).2,
    be (tupFld tp 4).2, be (tupFld tp 5).2⟩

/-- The `i`-th tuple of the list payload `pl` (a zero tuple when it does not decode). -/
def tupAt (pl : List Byte) (i : Nat) : Auth :=
  match skip i pl with
  | some j => match F2.decode (pl.drop j) with
    | .success _ ht pt => tupVal (TX.itemPayload (pl.drop j) ht pt)
    | .error => ⟨0, [], 0, 0, 0, 0⟩
  | none => ⟨0, [], 0, 0, 0, 0⟩

/-- Arm 4's authorization list payload (`[]` when item 9 does not decode). -/
def authPl (σ : Sig) : List Byte :=
  match skip 9 σ.payload with
  | some c => match F2.decode (σ.payload.drop c) with
    | .success _ h p => TX.itemPayload (σ.payload.drop c) h p
    | .error => []
  | none => []

/-- Limb `i` of `x` at the `i`-th location of `ls`. -/
def LimbsAt (σ : Sig) (m : Machine) (ls : List Loc) (x : Nat) : Prop :=
  ∀ i (hi : i < ls.length), ls[i].word σ m = limb x i

/-- Where field `f`'s byte loop keeps its value's limbs at its head: chainId (`f = 0`), nonce,
yParity, r, s (limbs 1 and 2 of the 256-bit ones travel in `a3`, `a2`). -/
def accLocs : Nat → List Loc
  | 0 => [.slot 216, .reg 13, .reg 12, .slot 224]
  | 2 => [.slot 208]
  | 3 => [.slot 200]
  | 4 => [.slot 184, .reg 13, .reg 12, .slot 192]
  | _ => [.reg 23, .reg 13, .reg 12, .slot 176]

/-- Field `f`'s byte loop at its head (the tuple payload `tp` at payload offset `base`): the
cursor `a0` after `jj` bytes of the field's payload, the end `a1`, the value of those bytes at
`accLocs f`. -/
def AccAt (σ : Sig) (m : Machine) (tp : List Byte) (base f : Nat) : Prop :=
  ∃ jj < (tupFld tp f).2.length, m.reg 10 = σ.inp + w (base + (tupFld tp f).1 + jj) ∧
    m.reg 11 = σ.inp + w (base + (tupFld tp f).1 + (tupFld tp f).2.length) ∧
    LimbsAt σ m (accLocs f) (be ((tupFld tp f).2.take jj))

/-- The values of the tuple's fields before `f` (tuple payload `tp` at payload offset `base`) where
the code keeps them: chainId at `S-0x298`/`S-0x2c8`/`S-0x2d0`/`S-0x290`, the address's payload
pointer at `S-0x2f8`, nonce at `S-0x2a0`, yParity at `S-0x2a8`, r at
`S-0x2b8`/`S-0x2e8`/`S-0x2f0`/`S-0x2b0`; with `acc` field `f`'s byte loop (`AccAt`). -/
def TupV (σ : Sig) (m : Machine) (tp : List Byte) (base f : Nat) (acc : Bool) : Prop :=
  (1 ≤ f → LimbsAt σ m [.slot 216, .slot 168, .slot 160, .slot 224] (be (tupFld tp 0).2)) ∧
  (2 ≤ f → ∃ a, m.load (σ.fr + w 0x78) 8 = some (σ.inp + w a) ∧
    (σ.payload.drop a).take 20 = (tupFld tp 1).2) ∧
  (3 ≤ f → LimbsAt σ m [.slot 208] (be (tupFld tp 2).2)) ∧
  (4 ≤ f → LimbsAt σ m [.slot 200] (be (tupFld tp 3).2)) ∧
  (5 ≤ f → LimbsAt σ m [.slot 184, .slot 136, .slot 128, .slot 192] (be (tupFld tp 4).2)) ∧
  (acc = true → AccAt σ m tp base f)

/-- The tuple `t` where the store `0x80002434` reads it: chainId, r and nonce, yParity as in
`TupV`, s in `s7`/`s9`/`s6`/`S-0x2c0`, the 20-byte address at `S-0x100`. -/
def CurV (σ : Sig) (m : Machine) (t : Auth) : Prop :=
  LimbsAt σ m [.slot 216, .slot 168, .slot 160, .slot 224] t.chainId ∧
  LimbsAt σ m [.slot 184, .slot 136, .slot 128, .slot 192] t.r ∧
  LimbsAt σ m [.reg 23, .reg 25, .reg 22, .slot 176] t.s ∧
  LimbsAt σ m [.slot 208] t.nonce ∧ LimbsAt σ m [.slot 200] t.v ∧ t.address.length = 20 ∧
  ∀ j < 20, byteOf (TX.wordAt m (σ.fr + w (624 + 8 * (j / 8)))) (j % 8) = t.address.getD j 0

/-- The list's first `n` tuples stored at `bp`, `0x90` bytes apart. -/
def Stored (σ : Sig) (m : Machine) (bp : Word) (n : Nat) : Prop :=
  ∀ i < n, (tupAt (authPl σ) i).address.length ≤ 20 ∧
    AuthAt m (bp + w (0x90 * i)) (tupAt (authPl σ) i)

/-- `[a, a + n)` and `[b, b + k)` do not overlap. -/
def Apart (a : Word) (n : Nat) (b : Word) (k : Nat) : Prop :=
  a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat

/-- `auth`'s check of a tuple's field `i` of payload length `p`: the address (field 1) has 20
bytes, `nonce`/`yParity` (`u64`) at most 8, `chainId`/`r`/`s` (`u256`) at most 32. -/
def tupLen (i p : Nat) : Prop := if i = 1 then p = 20 else if i = 2 ∨ i = 3 then p ≤ 8 else p ≤ 32

/-- The first `f` fields of the tuple payload `tp` are strings passing `tupLen`. -/
def TupOk (tp : List Byte) (f : Nat) : Prop :=
  ∀ i < f, ∀ c, skip i tp = some c → ∃ h p, F2.decode (tp.drop c) = .success false h p ∧ tupLen i p

/-- The item at the head of `b` is a tuple `auth` accepts: a list whose six fields pass. -/
def TupleOk (b : List Byte) : Prop :=
  ∃ ht pt, F2.decode b = .success true ht pt ∧ 6 ≤ pt ∧ TupOk (TX.itemPayload b ht pt) 6

/-- The first `n` items of the list payload `pl` are tuples `auth` accepts. -/
def AuthsOk (pl : List Byte) (n : Nat) : Prop :=
  ∀ i < n, ∀ c, skip i pl = some c → TupleOk (pl.drop c)

/-- The list cursor after `n` tuples, `j` bytes of the list payload: `S-0x300 = inp + c + h + j`,
`S-0x308 = p - j` (the budget's list term); the payload length `p` at `S-0x340`; the `n` tuples
passed `auth`'s checks. -/
def AuthOut (σ : Sig) (m : Machine) (n j c h p : Nat) : Prop :=
  AuthList σ c h p ∧ skip n (TX.itemPayload (σ.payload.drop c) h p) = some j ∧ n ≤ j ∧
    m.load (σ.fr + w 0x70) 8 = some (σ.inp + w (c + h + j)) ∧
    m.load (σ.fr + w 0x68) 8 = some (w (p - j)) ∧ m.load (σ.fr + w 0x30) 8 = some (w p) ∧
    AuthsOk (TX.itemPayload (σ.payload.drop c) h p) n

/-- The payload of the `n + 1`-th tuple (header `ht`, payload length `pt`) at list offset `j`. -/
def tupPay (σ : Sig) (c h p j ht pt : Nat) : List Byte :=
  TX.itemPayload ((σ.payload.drop (c + h + j)).take (p - j)) ht pt

/-- A tuple buffer `{bp, cap}` with room for `n + r` tuples of `0x90` bytes and at most
`2 (n + r) + 1` (the growth rule keeps it so), one of the loop's blocks `Xl` when it has one. -/
def BufIs (n r : Nat) (Xl : List (Word × Nat)) (bp cap : Word) : Prop :=
  n + r ≤ cap.toNat ∧ cap.toNat ≤ 2 * (n + r) + 1 ∧ (0 < cap.toNat → (bp, cap.toNat * 0x90) ∈ Xl)

/-- The tuple buffer `{S-0x318 = bp, S-0x310 = cap}` (`BufIs`) holding the first `n` tuples. -/
def AuthBuf (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) (n r : Nat) : Prop :=
  ∃ bp cap : Word, m.load (σ.fr + w 0x58) 8 = some bp ∧ m.load (σ.fr + w 0x60) 8 = some cap ∧
    BufIs n r Xl bp cap ∧ Stored σ m bp n

/-- The loop head `0x800024d0`: `n` tuples, the count at `S-0x2f8`. -/
def AuthLoop (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) : Prop :=
  ∃ c h p n j, AuthOut σ m n j c h p ∧ m.load (σ.fr + w 0x78) 8 = some (w n) ∧
    AuthBuf σ m Xl n 0

/-- The tuple's `decodeItem` (`0x800024ec`): the count at `S-0x320`, `a1`/`a2` the list cursor. -/
def AuthPre (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) : Prop :=
  ∃ c h p n j, AuthOut σ m n j c h p ∧ m.load (σ.fr + w 0x50) 8 = some (w n) ∧
    AuthBuf σ m Xl n 0 ∧ m.reg 11 = σ.inp + w (c + h + j) ∧ m.reg 12 = w (p - j)

/-- Inside the `n + 1`-th tuple (a list, `ht + pt` bytes, consumed length at `S-0x328`): the
field cursor `s6 = inp + … + q`, `s7 = pt - q`, `b ≤ q`, at field `f` of the tuple payload whose
first `f` fields passed their checks; with `nx` field `f` also passed and its consumed length `k`
(outcome at `S-0x90`, `S-0x78`) fits after `q`; the first `f` fields' values (`TupV`, with `nx`
field `f`'s byte loop). -/
def AuthTup (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) (b f : Nat) (nx : Bool) : Prop :=
  ∃ c h p n j ht pt q, AuthOut σ m n j c h p ∧ m.load (σ.fr + w 0x50) 8 = some (w n) ∧
    AuthBuf σ m Xl n 0 ∧
    F2.decode ((σ.payload.drop (c + h + j)).take (p - j)) = .success true ht pt ∧
    ht + pt ≤ p - j ∧ m.load (σ.fr + w 0x48) 8 = some (w (ht + pt)) ∧ b ≤ q ∧ f ≤ q ∧ q ≤ pt ∧
    m.reg 22 = σ.inp + w (c + h + j + ht + q) ∧ m.reg 23 = w (pt - q) ∧
    skip f (tupPay σ c h p j ht pt) = some q ∧ TupOk (tupPay σ c h p j ht pt) f ∧
    (nx = true → TupOk (tupPay σ c h p j ht pt) (f + 1) ∧
      ∃ k, m.load (σ.fr + w 0x2f8) 8 = some (w k) ∧ 1 ≤ k ∧ q + k ≤ pt ∧
        skip (f + 1) (tupPay σ c h p j ht pt) = some (q + k)) ∧
    TupV σ m (tupPay σ c h p j ht pt) (c + h + j + ht) f nx

/-- The tuple field a field cut or return site is at. -/
def tupF (pc : Nat) : Nat :=
  if pc = 0x80002574 ∨ pc = 0x8000252c then 0 else if pc = 0x80002600 then 1
  else if pc = 0x80002690 ∨ pc = 0x80002654 then 2
  else if pc = 0x80002710 ∨ pc = 0x800026d4 then 3 else 4

/-- The tuple's address payload pointer at `S-0x2f8`, its 20 bytes in the payload. -/
def AddrOk (σ : Sig) (m : Machine) : Prop :=
  ∃ a, m.load (σ.fr + w 0x78) 8 = some (σ.inp + w a) ∧ a + 20 ≤ σ.len

/-- After the tuple's fifth field, the `n + 1`-th tuple (header `ht`, payload length `pt`) at list
offset `j`: it consumed `ht + pt ≥ 22` bytes (`S-0x328`), its first `f` fields passed their checks,
field 5 (`s`) is at `q`; the first five fields' values (`TupV`, with `sl` the s loop's). -/
def EndAt (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) (f : Nat) (sl : Bool)
    (c h p n j ht pt q : Nat) : Prop :=
  AuthOut σ m n j c h p ∧ m.load (σ.fr + w 0x50) 8 = some (w n) ∧ AuthBuf σ m Xl n 0 ∧
    skip (n + 1) (TX.itemPayload (σ.payload.drop c) h p) = some (j + (ht + pt)) ∧
    22 ≤ ht + pt ∧ m.load (σ.fr + w 0x48) 8 = some (w (ht + pt)) ∧ AddrOk σ m ∧
    F2.decode ((σ.payload.drop (c + h + j)).take (p - j)) = .success true ht pt ∧
    ht + pt ≤ p - j ∧ 5 ≤ q ∧ q ≤ pt ∧ skip 5 (tupPay σ c h p j ht pt) = some q ∧
    TupOk (tupPay σ c h p j ht pt) f ∧ TupV σ m (tupPay σ c h p j ht pt) (c + h + j + ht) 5 sl

/-- `EndAt` for some tuple; with `cur` `a1`/`a2` the slice from field 5 (`s`'s `decodeItem`
call). -/
def AuthEnd (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) (f : Nat) (cur sl : Bool) : Prop :=
  ∃ c h p n j ht pt q, EndAt σ m Xl f sl c h p n j ht pt q ∧
    (cur = true → m.reg 11 = σ.inp + w (c + h + j + ht + q) ∧ m.reg 12 = w (pt - q))

/-- The `n + 1`-th tuple consumed `k ≥ 22` bytes from the list cursor (`S-0x328`) and passed
`auth`'s checks; its values where the store reads them (`CurV`). -/
def AuthCur (σ : Sig) (m : Machine) (n : Nat) : Prop :=
  ∃ c h p j k, AuthOut σ m n j c h p ∧
    skip (n + 1) (TX.itemPayload (σ.payload.drop c) h p) = some (j + k) ∧ 22 ≤ k ∧
    m.load (σ.fr + w 0x48) 8 = some (w k) ∧
    AuthsOk (TX.itemPayload (σ.payload.drop c) h p) (n + 1) ∧ CurV σ m (tupAt (authPl σ) n)

/-- Appending the `n + 1`-th tuple (from `0x800028c0`): `S-0x2f8 = n + 1`, `S-0x330 = 16 n`,
`S-0x338 = 128 n`. -/
def AuthApp (σ : Sig) (m : Machine) (n : Nat) : Prop :=
  AuthCur σ m n ∧ m.load (σ.fr + w 0x78) 8 = some (w (n + 1)) ∧
    m.load (σ.fr + w 0x40) 8 = some (w (16 * n)) ∧ m.load (σ.fr + w 0x38) 8 = some (w (128 * n))

/-- The growth rule's capacity for a full buffer of `n` tuples: `(n + 1) + (n + 1) / 2 + 1`. -/
def newCap (n : Nat) : Nat := n + 2 + (n + 1) / 2

/-- Growing the full buffer (`cap = n`, `0x80002900` on): the new capacity at `S-0x368`, its
`128`/`16` multiples at `S-0x360`/`S-0x358`, no overflow (`S-0x320 = 0`). -/
def AuthGrow (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) (n : Nat) : Prop :=
  AuthApp σ m n ∧ AuthBuf σ m Xl n 0 ∧ m.load (σ.fr + w 0x60) 8 = some (w n) ∧
    m.load (σ.fr + w 0x08) 8 = some (w (newCap n)) ∧
    m.load (σ.fr + w 0x10) 8 = some (w (128 * newCap n)) ∧
    m.load (σ.fr + w 0x18) 8 = some (w (16 * newCap n)) ∧ m.load (σ.fr + w 0x50) 8 = some (w 0)

/-- The new block `newp` (`S-0x320`) of `newCap n · 0x90` bytes beside (and apart from) the old
one `bp`, which holds the `n` tuples. -/
def AuthNew (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) (n : Nat) : Prop :=
  AuthApp σ m n ∧ ∃ bp newp : Word, m.load (σ.fr + w 0x58) 8 = some bp ∧
    m.load (σ.fr + w 0x60) 8 = some (w n) ∧ m.load (σ.fr + w 0x08) 8 = some (w (newCap n)) ∧
    m.load (σ.fr + w 0x50) 8 = some newp ∧
    (newp, newCap n * 0x90) ∈ Xl ∧ (0 < n → (bp, n * 0x90) ∈ Xl) ∧ Stored σ m bp n ∧
    (0 < n → Apart newp (newCap n * 0x90) bp (n * 0x90))

/-- The new block, holding the `n` tuples, after the old one went back to the allocator (or there
was none). -/
def AuthNewF (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) (n : Nat) : Prop :=
  AuthApp σ m n ∧ ∃ newp : Word, m.load (σ.fr + w 0x08) 8 = some (w (newCap n)) ∧
    m.load (σ.fr + w 0x50) 8 = some newp ∧ (newp, newCap n * 0x90) ∈ Xl ∧ Stored σ m newp n

/-- The store slot `a0 = bp + 0x90 n` of `0x80002434`. -/
def AuthSlot (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) : Prop :=
  ∃ n, AuthApp σ m n ∧ AuthBuf σ m Xl n 1 ∧
    ∃ bp, m.load (σ.fr + w 0x58) 8 = some bp ∧ m.reg 10 = bp + w (n * 0x90)

/-- The list used up after `n` tuples (`toOwnedSlice`): the count at `S-0x2f8`, the payload
length at `S-0x340` (nonzero: some tuple), the buffer; the `n` tuples passed `auth`'s checks. -/
def AuthDone (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) (n : Nat) : Prop :=
  ∃ c h p, AuthList σ c h p ∧ skip n (TX.itemPayload (σ.payload.drop c) h p) = some p ∧
    n ≤ p ∧ m.load (σ.fr + w 0x78) 8 = some (w n) ∧ m.load (σ.fr + w 0x30) 8 = some (w p) ∧
    (p ≠ 0 → 0 < n) ∧ AuthBuf σ m Xl n 0 ∧ AuthsOk (TX.itemPayload (σ.payload.drop c) h p) n

/-- `toOwnedSlice`'s copy of `0x90 n` bytes (`s9`) into the new block `S-0x2a8` (apart from the
buffer), if any. -/
def AuthOwn (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) (n : Nat) : Prop :=
  AuthDone σ m Xl n ∧ m.reg 25 = w (n * 0x90) ∧
    (n = 0 ∨ ∃ bp cap newp : Word, m.load (σ.fr + w 0x58) 8 = some bp ∧
      m.load (σ.fr + w 0x60) 8 = some cap ∧ m.load (σ.fr + w 0xc8) 8 = some newp ∧
      (newp, n * 0x90) ∈ Xl ∧ (0 < cap.toNat → (bp, cap.toNat * 0x90) ∈ Xl) ∧
      (0 < cap.toNat → Apart newp (n * 0x90) bp (cap.toNat * 0x90)))

/-- The tuple buffer `{bp, cap}` one of the loop's blocks (across `alloc`). -/
def BufL (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) : Prop :=
  ∃ bp cap : Word, m.load (σ.fr + w 0x58) 8 = some bp ∧
    m.load (σ.fr + w 0x60) 8 = some cap ∧ (0 < cap.toNat → (bp, cap.toNat * 0x90) ∈ Xl)

/-- The new block, holding the `n` tuples, one of the loop's blocks (across `free` of the old
block). -/
def NewL (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) (n : Nat) : Prop :=
  ∃ newp : Word, m.load (σ.fr + w 0x50) 8 = some newp ∧ (newp, newCap n * 0x90) ∈ Xl ∧
    Stored σ m newp n

/-- The cuts of the tuple loop with an `Extra` conjunct, and the error write `0x80001400`. -/
def authExtraPcs : List Nat :=
  [0x800024d0, 0x80002574, 0x80002690, 0x80002710, 0x8000279c, 0x80002868, 0x80002420,
    0x8000241c, 0x800029c4, 0x800029c8, 0x80002a1c, 0x80002a6c, 0x800022e4, 0x80002ecc,
    0x80001400]

def AuthExtra (pc : Nat) (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) : Prop :=
  if pc = 0x800024d0 then AuthLoop σ m Xl
  else if pc = 0x80002574 then AuthTup σ m Xl 0 0 true
  else if pc = 0x80002868 then AuthEnd σ m Xl 6 false true
  else if pc = 0x80002690 ∨ pc = 0x80002710 ∨ pc = 0x8000279c then
    AuthTup σ m Xl 21 (tupF pc) true ∧ AddrOk σ m
  else if pc = 0x80002420 then ∃ n, AuthApp σ m n ∧ AuthBuf σ m Xl n 1
  else if pc = 0x8000241c then
    ∃ n, AuthApp σ m n ∧ ∃ cap, m.load (σ.fr + w 0x60) 8 = some cap ∧
      BufIs n 1 Xl (m.reg 10) cap ∧ Stored σ m (m.reg 10) n
  else if pc = 0x800029c4 then (∃ n, AuthGrow σ m Xl n) ∧ m.reg 10 = 0
  else if pc = 0x800029c8 then (∃ n, AuthGrow σ m Xl n) ∧ m.reg 10 = 0
  else if pc = 0x80002a1c then ∃ n, AuthNew σ m Xl n
  else if pc = 0x80002a6c then ∃ n, AuthNewF σ m Xl n
  else if pc = 0x800022e4 then
    ∃ n, AuthDone σ m Xl n ∧ (TX.wordAt m (σ.fr + w 0xc8) ≠ 0 → n = 0 ∧ m.reg 10 = 0)
  else if pc = 0x80002ecc then ∃ n, AuthOwn σ m Xl n
  else if pc = 0x80001400 then m.reg 10 = w 3
  else True

/-- The return sites of the tuple loop's calls with a `SiteX` conjunct. -/
def authSitePcs : List Nat :=
  [0x800024ec, 0x8000252c, 0x80002600, 0x80002654, 0x800026d4, 0x80002754, 0x80002820,
    0x800029a8, 0x80002a08, 0x80002a38, 0x80002a6c, 0x80002f54, 0x80002c68, 0x80002ee0]

/-- The index of every callee: the live list, the list bytes (F1, F4), TX's parameters. -/
abbrev Idx := List (Word × Nat) × List Byte × TX.Params

def AuthSite (r : Nat) (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) : Prop :=
  if r = 0x800024ec then AuthPre σ m Xl
  else if r = 0x8000252c ∨ r = 0x80002600 then
    AuthTup σ m Xl 0 (tupF r) false ∧ m.reg 11 = m.reg 22 ∧ m.reg 12 = m.reg 23
  else if r = 0x80002654 ∨ r = 0x800026d4 ∨ r = 0x80002754 then
    AuthTup σ m Xl 21 (tupF r) false ∧ AddrOk σ m ∧ m.reg 11 = m.reg 22 ∧ m.reg 12 = m.reg 23
  else if r = 0x80002820 then AuthEnd σ m Xl 5 true false
  else if r = 0x800029a8 then ∃ n, AuthGrow σ m Xl n
  else if r = 0x80002a08 then
    ∃ n, AuthGrow σ m Xl n ∧ m.reg 11 = w (newCap n * 0x90) ∧ BufL σ m Xl
  else if r = 0x80002a38 then
    ∃ n, AuthNew σ m Xl n ∧ m.load (σ.fr + w 0x50) 8 = some (m.reg 10) ∧
      m.load (σ.fr + w 0x58) 8 = some (m.reg 11) ∧ m.reg 12 = w (n * 0x90)
  else if r = 0x80002a6c then
    ∃ n, AuthNew σ m Xl n ∧ m.load (σ.fr + w 0x58) 8 = some (m.reg 11) ∧
      m.reg 12 = w (n * 0x90) ∧ NewL σ m Xl n
  else if r = 0x80002f54 then ∃ n, AuthDone σ m Xl n
  else if r = 0x80002c68 then
    ∃ n, AuthDone σ m Xl n ∧ m.reg 11 = w (n * 0x90) ∧ m.reg 25 = w (n * 0x90) ∧ BufL σ m Xl
  else if r = 0x80002ee0 then
    ∃ n, AuthOwn σ m Xl n ∧ m.reg 12 = w (n * 0x90) ∧
      (n = 0 ∨ m.load (σ.fr + w 0xc8) 8 = some (m.reg 10) ∧
        m.load (σ.fr + w 0x58) 8 = some (m.reg 11))
  else True

theorem authExtra_none {pc : Nat} (h : authExtraPcs.contains pc = false) (σ : Sig)
    (m : Machine) (Xl : List (Word × Nat)) : AuthExtra pc σ m Xl := by
  simp only [authExtraPcs, List.contains_cons, List.contains_nil, Bool.or_false,
    Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  unfold AuthExtra
  repeat rw [if_neg (by omega)]
  trivial

theorem authSite_none {r : Nat} (h : authSitePcs.contains r = false) (σ : Sig)
    (m : Machine) (Xl : List (Word × Nat)) : AuthSite r σ m Xl := by
  simp only [authSitePcs, List.contains_cons, List.contains_nil, Bool.or_false,
    Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  unfold AuthSite
  repeat rw [if_neg (by omega)]
  trivial

/-- Beyond `PlainA`, by cut: the jump-table word; the store slots and loop states of the hash and
tuple loops; the result written (`0x800011f8`); at the success write `0x80002dc4` and the two
cuts before it (`0x80002db8`, `0x80002dbc`, empty `rest`) every top-level item checked. -/
def Extra (pc : Nat) (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) : Prop :=
  if pc = 0x80000574 then m.reg 10 = w (0x80110050 + 8 * σ.t)
  else if pc = 0x80002138 then SlotOk σ m 32 ∧ HashItem σ m Xl 1 ∧ HashSlot σ m
  else if pc = 0x80002434 then SlotOk σ m 0x90 ∧ AuthSlot σ m Xl
  else if pc = 0x800011f8 then Done σ m
  else if pc = 0x800020ac then HashLoop σ m Xl
  else if pc = 0x80002db8 ∨ pc = 0x80002dbc ∨ pc = 0x80002dc4 then ChecksOk σ (fieldCount σ.t)
  else AuthExtra pc σ m Xl

/-- What a call site states beyond its kind's: the hash loop's state across the item's
`decodeItem` (`0x800020c0`, its input `a1`/`a2` the cursor `s7`/`s6`), the list's
`ensureTotalCapacity` (`0x8000211c`, the request `a2 = s9 + 1`) and `toOwnedSlice`
(`0x80002180`, `HashDone`); the tuple loop's (`AuthSite`). -/
def SiteX (r : Nat) (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) : Prop :=
  if r = 0x800020c0 then HashLoop σ m Xl ∧ m.reg 11 = m.reg 23 ∧ m.reg 12 = m.reg 22
  else if r = 0x8000211c then HashItem σ m Xl 0 ∧ m.reg 12 = m.reg 25 + 1
  else if r = 0x80002180 then HashDone σ m Xl
  else AuthSite r σ m Xl

/-! ## Callees -/

def famCallee (entry bound : Nat) (P : Sig → Idx → Machine → Prop)
    (Q : Sig → Idx → Machine → Machine → Prop)
    (h : ∀ σ x, Spec zesuImage entry bound (P σ x) (Q σ x)) : Callee Sig zesuImage where
  X := Idx
  entry := entry
  bound := bound
  Pre := P
  Post := fun σ x m m' => Q σ x m m' ∧ Preserved m m'
  spec := fun σ x m hpc hx => Reaches.preserve (h σ x m hpc hx)

def allocPre (A : AllocContract zesuImage) (L : List (Word × Nat)) (m : Machine) : Prop :=
  A.Heap L m ∧ 0 < (m.reg 11).toNat ∧ (m.reg 11).toNat < 2 ^ 63 ∧ (m.reg 12).toNat ≤ 4 ∧
    StackOk m 16 ∧ RetAligned m ∧ CalleeFrameFree (A.Priv L) m

def allocPost (A : AllocContract zesuImage) (L : List (Word × Nat)) (m m' : Machine) : Prop :=
  Returns m m' ∧ SameOutside (fun a => A.Priv L a ∨ InRange (m.reg 2 - 16) 16 a) m m' ∧
  ((m'.reg 10 = 0 ∧ A.Heap L m') ∨
   (m'.reg 10 ≠ 0 ∧ A.Heap (L ++ [(m'.reg 10, (m.reg 11).toNat)]) m' ∧
    RamRange (m'.reg 10) (m.reg 11).toNat ∧ Present m' (m'.reg 10) (m.reg 11).toNat ∧
    (∀ a, InRange (m'.reg 10) (m.reg 11).toNat a → A.Priv L a) ∧
    (∀ a, A.Priv (L ++ [(m'.reg 10, (m.reg 11).toNat)]) a → A.Priv L a)))

def freePre (A : AllocContract zesuImage) (L : List (Word × Nat)) (m : Machine) : Prop :=
  A.Heap L m ∧ (m.reg 11, (m.reg 12).toNat) ∈ L ∧ 0 < (m.reg 12).toNat ∧
    (m.reg 12).toNat < 2 ^ 63 ∧ (m.reg 13).toNat ≤ 4 ∧
    ((m.reg 13).toNat ≤ 3 ∨ 8 < (m.reg 12).toNat) ∧ StackOk m 16 ∧ RetAligned m ∧
    CalleeFrameFree (A.Priv L) m ∧
    ∀ a, InRange (m.reg 2 - 16) 16 a → ¬ InRange (m.reg 11) (m.reg 12).toNat a

def freePost (A : AllocContract zesuImage) (L : List (Word × Nat)) (m m' : Machine) : Prop :=
  Returns m m' ∧
  SameOutside (fun a => A.Priv L a ∨ InRange (m.reg 11) (m.reg 12).toNat a ∨
    InRange (m.reg 2 - 16) 16 a) m m' ∧
  A.Heap (L.erase (m.reg 11, (m.reg 12).toNat)) m' ∧
  (∀ a, A.Priv (L.erase (m.reg 11, (m.reg 12).toNat)) a →
    A.Priv L a ∨ InRange (m.reg 11) (m.reg 12).toNat a)

def Kind.entry : Kind → Nat
  | .f2 => F2.entry | .f1 => F1.entry | .f4 => F4.entry | .memcpy => Layout.memcpyEntry
  | .tx => TX.entry | .alloc => allocEntry | .remap => F0.entry | .free => freeEntry

def Kind.bound : Kind → Nat
  | .f2 => F2.bound | .f1 => F1.bound | .f4 => F4.bound | .memcpy => 3
  | .tx => TX.bound | .alloc => 53 | .remap => F0.bound | .free => 42

def Kind.Pre : Kind → Sig → Idx → Machine → Prop
  | .f2, _, _ => F2.Pre
  | .f1, σ, x => F1.Pre σ.A x.1 x.2.1
  | .f4, σ, x => F4.Pre σ.A x.1 x.2.1
  | .memcpy, _, _ => MemcpyPre
  | .tx, σ, x => TX.Pre σ.A x.2.2
  | .alloc, σ, x => allocPre σ.A x.1
  | .remap, _, _ => F0.Pre
  | .free, σ, x => freePre σ.A x.1

def Kind.Post : Kind → Sig → Idx → Machine → Machine → Prop
  | .f2, _, _ => F2.Post
  | .f1, σ, x => F1.PostKeep σ.A x.1 x.2.1
  | .f4, σ, x => F4.Post σ.A x.1 x.2.1
  | .memcpy, _, _ => MemcpyPost
  | .tx, σ, x => TX.Post σ.A x.2.2
  | .alloc, σ, x => allocPost σ.A x.1
  | .remap, _, _ => F0.Post
  | .free, σ, x => freePost σ.A x.1

theorem Kind.spec : ∀ (k : Kind) (σ : Sig) (x : Idx),
    Spec zesuImage k.entry k.bound (k.Pre σ x) (k.Post σ x)
  | .f2, _, _ => F2.f2_spec
  | .f1, σ, x => F1.f1_spec_keep σ.A x.1 x.2.1
  | .f4, σ, x => F4.f4_spec_of σ.A x.1 x.2.1
  | .memcpy, _, _ => memcpy_spec zesuImage
  | .tx, σ, x => TX.tx_spec_of σ.A x.2.2
  | .alloc, σ, x => σ.A.alloc_spec x.1
  | .remap, _, _ => F0.f0_spec
  | .free, σ, x => σ.A.free_spec x.1

/-- Every callee has the index `Idx`, whatever its kind. -/
def calleeOf (k : Kind) : Callee Sig zesuImage :=
  famCallee k.entry k.bound k.Pre k.Post k.spec

/-- A `memcpy` destination: nothing, or bytes of one of the loop's blocks `Xl`. -/
def MemDst (m : Machine) (Xl : List (Word × Nat)) : Prop :=
  (m.reg 12).toNat = 0 ∨
    ∃ b ∈ Xl, ∀ j < (m.reg 12).toNat, InRange b.1 b.2 (m.reg 10 + BitVec.ofNat 64 j)

/-- A list buffer `{p, cap}` of 32-byte elements is one of DTF's blocks (when it has one). -/
def BufOwn (X : List (Word × Nat)) (p c : Word) : Prop := 0 < c.toNat → (p, c.toNat * 32) ∈ X

/-- What the call site says about the callee's index, given the cut's live list `L` and DTF's
blocks `Xo ++ Xl`: the live list is `L` (allocator calls, F1, F4, TX; TX's parameters carry it
too); a `memcpy` writes into a block of `Xl`; the list buffer F1 or F4 is handed is a block of
`Xl`; the block `free` takes back is one of `Xl`. The blocks of `Xo` (the result's buffers,
`BufsOk`) survive every call (`RetOut`). -/
def IdxX (k : Kind) (x : Idx) (m : Machine) (L Xl : List (Word × Nat)) : Prop :=
  match k with
  | .f2 | .remap => True
  | .memcpy => MemDst m Xl
  | .tx => x.2.2.L = x.1 ∧ x.1 = L
  | .f1 => x.1 = L ∧ BufOwn Xl (F1.wordAt m (m.reg 10)) (F1.wordAt m (m.reg 10 + 16))
  | .f4 => x.1 = L ∧ BufOwn Xl (ToOwned.listPtr m) (ToOwned.listCap m)
  | .free => x.1 = L ∧ (m.reg 11, (m.reg 12).toNat) ∈ Xl
  | .alloc => x.1 = L

/-- The callee's precondition, and one live list `L` with DTF's blocks `Xo ++ Xl` for the index,
the site's loop state (`SiteX`) and its buffers (`siteBufs`). -/
def IdxOk (k : Kind) (r : Nat) (σ : Sig) (x : Idx) (m : Machine) : Prop :=
  k.Pre σ x m ∧ ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ IdxX k x m L Xl ∧ SiteX r σ m Xl ∧
    BufsOk σ m Xo (siteBufs r)

/-! ## Budgets -/

/-- The variable part of a budget beyond the rest length. -/
inductive Inner
  | none
  /-- a byte loop: cursor and end registers -/
  | be (cur fin : Nat)
  /-- a list loop: the location of the list bytes left -/
  | list (l : Loc)
  /-- a byte loop inside a list loop: cursor and end registers, the list bytes left -/
  | beL (cur fin : Nat) (l : Loc)
  deriving Inhabited

/-- `(pc, K, inner)` per cut point (generated from the leaves, `OPEN/DTF/CUTS.md`). -/
def budgetTable : List (Nat × Nat × Inner) := [
  (0x8000050c, 34359750741, .none),
  (0x80000574, 34359750715, .none),
  (0x80000588, 5649, .none),
  (0x8000059c, 5569, .none),
  (0x800005dc, 34359750710, .none),
  (0x800005f0, 34359750630, .none),
  (0x80000634, 34359749973, .be 10 11),
  (0x8000065c, 34359749888, .none),
  (0x8000069c, 34359745912, .none),
  (0x800006b0, 34359745832, .none),
  (0x800006f4, 34359745175, .be 10 11),
  (0x8000071c, 34359745090, .none),
  (0x8000075c, 34359747290, .none),
  (0x80000770, 34359747210, .none),
  (0x800007b4, 34359746553, .be 10 11),
  (0x800007dc, 34359746468, .none),
  (0x8000081c, 34359745161, .none),
  (0x80000830, 34359745081, .none),
  (0x80000874, 34359744424, .be 10 11),
  (0x8000089c, 34359744339, .none),
  (0x800008e8, 4912, .be 10 11),
  (0x80000910, 4827, .none),
  (0x80000960, 4167, .be 10 11),
  (0x80000994, 4079, .none),
  (0x800009d8, 3422, .be 10 11),
  (0x80000a00, 3337, .none),
  (0x80000a48, 34359749231, .be 10 11),
  (0x80000a70, 34359749146, .none),
  (0x80000ac4, 34359748485, .be 10 11),
  (0x80000af8, 34359748397, .none),
  (0x80000b4c, 34359747736, .be 10 11),
  (0x80000b80, 34359747648, .none),
  (0x80000bc4, 34359746991, .be 10 11),
  (0x80000bec, 34359746906, .none),
  (0x80000c34, 34359744433, .be 10 11),
  (0x80000c5c, 34359744348, .none),
  (0x80000cb0, 34359743687, .be 10 11),
  (0x80000ce4, 34359743599, .none),
  (0x80000d38, 34359742938, .be 10 11),
  (0x80000d6c, 34359742850, .none),
  (0x80000db0, 34359742193, .be 10 11),
  (0x80000dd8, 34359742108, .none),
  (0x80000e20, 34359745811, .be 10 11),
  (0x80000e48, 34359745726, .none),
  (0x80000e9c, 34359745065, .be 10 11),
  (0x80000ed0, 34359744977, .none),
  (0x80000f24, 34359744316, .be 10 11),
  (0x80000f58, 34359744228, .none),
  (0x80000f9c, 34359743571, .be 10 11),
  (0x80000fc4, 34359743486, .none),
  (0x8000100c, 34359743682, .be 10 11),
  (0x80001034, 34359743597, .none),
  (0x80001084, 34359742937, .be 10 11),
  (0x800010b8, 34359742849, .none),
  (0x800010fc, 34359742192, .be 10 11),
  (0x80001124, 34359742107, .none),
  (0x800011b4, 3232, .none),
  (0x800011f0, 17, .none),
  (0x800011f8, 15, .none),
  (0x80001254, 2569, .be 10 11),
  (0x800012f0, 34359742001, .none),
  (0x8000134c, 34359741338, .be 10 11),
  (0x800013c8, 2466, .none),
  (0x800013fc, 19, .none),
  (0x80001400, 18, .none),
  (0x80001468, 34359746799, .none),
  (0x800014bc, 34359746138, .be 10 11),
  (0x8000155c, 34359742001, .none),
  (0x800015b0, 34359741340, .be 10 11),
  (0x80001650, 34359743379, .none),
  (0x800016a4, 34359742718, .be 10 11),
  (0x80001708, 2392, .none),
  (0x80001748, 34359741236, .none),
  (0x800017a0, 34359741161, .none),
  (0x800017c4, 2382, .none),
  (0x800017d8, 2302, .none),
  (0x80001828, 1642, .be 10 11),
  (0x800018a4, 34359746035, .none),
  (0x800018fc, 34359745960, .none),
  (0x80001940, 34359741237, .none),
  (0x80001998, 34359741162, .none),
  (0x800019dc, 34359742615, .none),
  (0x80001a34, 34359742540, .none),
  (0x80001a5c, 34359741151, .none),
  (0x80001a70, 2354, .none),
  (0x80001aa4, 2266, .none),
  (0x80001ae8, 1609, .be 10 11),
  (0x80001b10, 1524, .none),
  (0x80001b60, 864, .be 10 11),
  (0x80001bcc, 1545, .none),
  (0x80001c24, 883, .be 10 11),
  (0x80001c84, 34359745950, .none),
  (0x80001c98, 7153, .none),
  (0x80001ccc, 7065, .none),
  (0x80001d40, 34359741152, .none),
  (0x80001d54, 2355, .none),
  (0x80001d88, 2267, .none),
  (0x80001dcc, 1610, .be 10 11),
  (0x80001df4, 1525, .none),
  (0x80001e48, 864, .be 10 11),
  (0x80001eb0, 34359742530, .none),
  (0x80001ec4, 3733, .none),
  (0x80001ef8, 3645, .none),
  (0x80001f54, 2982, .be 10 11),
  (0x80001fac, 785, .none),
  (0x80002004, 123, .be 14 15),
  (0x80002064, 2889, .none),
  (0x800020ac, 2871, .list (.reg 22)),
  (0x800020c0, 2791, .list (.reg 22)),
  (0x8000211c, 2571, .list (.reg 22)),
  (0x80002138, 2564, .list (.reg 22)),
  (0x80002180, 2352, .none),
  (0x800021b0, 2265, .none),
  (0x800021f4, 1608, .be 10 11),
  (0x8000221c, 1523, .none),
  (0x80002274, 861, .be 10 11),
  (0x800022e4, 2484, .none),
  (0x800022f0, 2346, .none),
  (0x8000230c, 2264, .none),
  (0x80002350, 1607, .be 10 11),
  (0x80002378, 1522, .none),
  (0x800023cc, 861, .be 10 11),
  (0x8000241c, 2568, .list (.slot 0x68)),
  (0x80002420, 2567, .list (.slot 0x68)),
  (0x80002434, 2562, .list (.slot 0x68)),
  (0x800024d0, 7043, .list (.slot 0x68)),
  (0x800024ec, 6961, .list (.slot 0x68)),
  (0x8000252c, 6872, .list (.slot 0x68)),
  (0x80002574, 6153, .beL 10 11 (.slot 0x68)),
  (0x80002600, 6047, .list (.slot 0x68)),
  (0x80002654, 5954, .list (.slot 0x68)),
  (0x80002690, 5238, .beL 10 11 (.slot 0x68)),
  (0x800026d4, 5147, .list (.slot 0x68)),
  (0x80002710, 4431, .beL 10 11 (.slot 0x68)),
  (0x80002754, 4340, .list (.slot 0x68)),
  (0x8000279c, 3621, .beL 10 11 (.slot 0x68)),
  (0x80002820, 3517, .list (.slot 0x68)),
  (0x80002868, 2798, .beL 10 11 (.slot 0x68)),
  (0x800029a8, 2714, .list (.slot 0x68)),
  (0x800029c4, 2708, .list (.slot 0x68)),
  (0x800029c8, 2707, .list (.slot 0x68)),
  (0x80002a08, 2639, .list (.slot 0x68)),
  (0x80002a1c, 2637, .list (.slot 0x68)),
  (0x80002a38, 2627, .list (.slot 0x68)),
  (0x80002a6c, 2572, .list (.slot 0x68)),
  (0x80002b50, 765, .none),
  (0x80002bb4, 103, .be 14 15),
  (0x80002c68, 2412, .none),
  (0x80002c94, 765, .none),
  (0x80002cfc, 102, .be 14 15),
  (0x80002db8, 82, .none),
  (0x80002dbc, 81, .none),
  (0x80002dc4, 79, .none),
  (0x80002ecc, 2410, .none),
  (0x80002ee0, 2402, .none),
  (0x80002f14, 2347, .none),
  (0x80002f54, 2491, .none),
  (0x80002f90, 762, .none),
  (0x80002ff0, 101, .be 15 16),
  (0x80003064, 762, .none),
  (0x800030d4, 97, .be 15 16)
]

def budgetAt (pc : Nat) : Nat × Inner := (budgetTable.lookup pc).getD (0, .none)

/-! ## Assertions -/

def AEntry (σ : Sig) (m : Machine) : Prop := m = σ.m ∧ m.pc.toNat = entry ∧ Pre σ.A σ.g m

/-- At a byte-loop head (`Inner.be cur fin`): the cursor and end registers point into the
payload, `cur < end ≤ len`, at most 32 bytes apart (the loop reads `cur` and stops at `end`). -/
def CurOk (σ : Sig) (m : Machine) : Inner → Prop
  | .be cur fin | .beL cur fin _ => ∃ c e, m.reg (Fin.ofNat 32 cur) = σ.inp + w c ∧
      m.reg (Fin.ofNat 32 fin) = σ.inp + w e ∧ c < e ∧ e ≤ σ.len ∧ e ≤ c + 32
  | _ => True

/-- The live list `L` with DTF's blocks split in two: `Xo` holds the buffers the result returns
(`BufsOk`, kept by every callee), `Xl` the list loops' working blocks (`Extra`; the blocks `free`,
F1, F4 and `memcpy` may write). -/
def HeapA (pc : Nat) (σ : Sig) (m : Machine) : Prop :=
  ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ Extra pc σ m Xl ∧ BufsOk σ m Xo (cutBufs pc)

def PlainA (d : CutData) (σ : Sig) (m : Machine) : Prop :=
  m.pc.toNat = d.pc ∧ Common σ m ∧ ShapeOk σ d.shape m ∧ ArmOk σ d.arms ∧ RestOk σ m d.rest ∧
    HeapA d.pc σ m ∧ CurOk σ m (budgetAt d.pc).2 ∧ ChecksOk σ (chkCount d.rest) ∧
    FieldsOk σ m (cutFields d.pc)

/-- The call-site predicate of the call returning to `r`. -/
def SiteA (s : Site) (r : Nat) (σ : Sig) (x : Idx) (m : Machine) : Prop :=
  m.reg 1 = w r ∧ Common σ m ∧ ShapeOk σ s.shape m ∧ ArmOk σ s.arms ∧ RestOk σ m s.rest ∧
    IdxOk s.kind r σ x m ∧ FieldsOk σ m (siteFields r) ∧ ChecksOk σ (chkCount s.rest)

def RetA (s : Site) (r : Nat) (σ : Sig) (m : Machine) : Prop :=
  ∃ mc x, SiteA s r σ x mc ∧ (calleeOf s.kind).Post σ x mc m

def ACut (d : CutData) (σ : Sig) (m : Machine) : Prop :=
  (d.plain = true ∧ PlainA d σ m) ∨ ∃ s, d.site = some s ∧ RetA s d.pc σ m

/-- The length of the `rest` slice at the cut (0 when no location holds it). -/
def restLen (d : CutData) (σ : Sig) (m : Machine) : Nat :=
  match d.rest.find? (·.len) with
  | some r => (r.loc.word σ m).toNat
  | none => 0

def innerOf (σ : Sig) (m : Machine) : Inner → Nat
  | .none => 0
  | .be cur fin => 20 * (m.reg (Fin.ofNat 32 fin) - m.reg (Fin.ofNat 32 cur)).toNat
  | .list l => 256 * (l.word σ m).toNat
  | .beL cur fin l => 22 * (m.reg (Fin.ofNat 32 fin) - m.reg (Fin.ofNat 32 cur)).toNat +
      256 * (l.word σ m).toNat

/-- The budget at a cut. Deliberately not unfolded by `zesu_simp`: with `budgetAt` rows as
`zesu_simp` lemmas `budget_auto` passes on every leaf and `leaf_auto`'s exit stage (two rules and
`leaf_diag`) then runs and fails on all 486 leaves, `Vc.lean` 274 s → 897 s (LOG.md, S7). -/
def budgetOf (d : CutData) (σ : Sig) (m : Machine) : Nat :=
  (budgetAt d.pc).1 + 256 * restLen d σ m + innerOf σ m (budgetAt d.pc).2

/-! ## The plan -/

def mkCut (d : CutData) : Cut Sig where
  pc := d.pc
  S := d.shape.S
  A := if d.pc = entry then AEntry else ACut d
  env := envOf d.shape
  budget := budgetOf d

/-- The entry as a literal, so `if pc = entry` in a cut's assertion reduces (`leaf_auto`). -/
@[zesu_simp] theorem entry_eq : entry = 0x8000050c := rfl

def leavesTable : List (Nat × List Leaf) := [
  (0x8000050c, run_8000050c_leaves),
  (0x80000574, run_80000574_leaves),
  (0x80000588, run_80000588_leaves),
  (0x8000059c, run_8000059c_leaves),
  (0x800005dc, run_800005dc_leaves),
  (0x800005f0, run_800005f0_leaves),
  (0x80000634, run_80000634_leaves),
  (0x8000065c, run_8000065c_leaves),
  (0x8000069c, run_8000069c_leaves),
  (0x800006b0, run_800006b0_leaves),
  (0x800006f4, run_800006f4_leaves),
  (0x8000071c, run_8000071c_leaves),
  (0x8000075c, run_8000075c_leaves),
  (0x80000770, run_80000770_leaves),
  (0x800007b4, run_800007b4_leaves),
  (0x800007dc, run_800007dc_leaves),
  (0x8000081c, run_8000081c_leaves),
  (0x80000830, run_80000830_leaves),
  (0x80000874, run_80000874_leaves),
  (0x8000089c, run_8000089c_leaves),
  (0x800008e8, run_800008e8_leaves),
  (0x80000910, run_80000910_leaves),
  (0x80000960, run_80000960_leaves),
  (0x80000994, run_80000994_leaves),
  (0x800009d8, run_800009d8_leaves),
  (0x80000a00, run_80000a00_leaves),
  (0x80000a48, run_80000a48_leaves),
  (0x80000a70, run_80000a70_leaves),
  (0x80000ac4, run_80000ac4_leaves),
  (0x80000af8, run_80000af8_leaves),
  (0x80000b4c, run_80000b4c_leaves),
  (0x80000b80, run_80000b80_leaves),
  (0x80000bc4, run_80000bc4_leaves),
  (0x80000bec, run_80000bec_leaves),
  (0x80000c34, run_80000c34_leaves),
  (0x80000c5c, run_80000c5c_leaves),
  (0x80000cb0, run_80000cb0_leaves),
  (0x80000ce4, run_80000ce4_leaves),
  (0x80000d38, run_80000d38_leaves),
  (0x80000d6c, run_80000d6c_leaves),
  (0x80000db0, run_80000db0_leaves),
  (0x80000dd8, run_80000dd8_leaves),
  (0x80000e20, run_80000e20_leaves),
  (0x80000e48, run_80000e48_leaves),
  (0x80000e9c, run_80000e9c_leaves),
  (0x80000ed0, run_80000ed0_leaves),
  (0x80000f24, run_80000f24_leaves),
  (0x80000f58, run_80000f58_leaves),
  (0x80000f9c, run_80000f9c_leaves),
  (0x80000fc4, run_80000fc4_leaves),
  (0x8000100c, run_8000100c_leaves),
  (0x80001034, run_80001034_leaves),
  (0x80001084, run_80001084_leaves),
  (0x800010b8, run_800010b8_leaves),
  (0x800010fc, run_800010fc_leaves),
  (0x80001124, run_80001124_leaves),
  (0x800011b4, run_800011b4_leaves),
  (0x800011f0, run_800011f0_leaves),
  (0x800011f8, run_800011f8_leaves),
  (0x80001254, run_80001254_leaves),
  (0x800012f0, run_800012f0_leaves),
  (0x8000134c, run_8000134c_leaves),
  (0x800013c8, run_800013c8_leaves),
  (0x800013fc, run_800013fc_leaves),
  (0x80001400, run_80001400_leaves),
  (0x80001468, run_80001468_leaves),
  (0x800014bc, run_800014bc_leaves),
  (0x8000155c, run_8000155c_leaves),
  (0x800015b0, run_800015b0_leaves),
  (0x80001650, run_80001650_leaves),
  (0x800016a4, run_800016a4_leaves),
  (0x80001708, run_80001708_leaves),
  (0x80001748, run_80001748_leaves),
  (0x800017a0, run_800017a0_leaves),
  (0x800017c4, run_800017c4_leaves),
  (0x800017d8, run_800017d8_leaves),
  (0x80001828, run_80001828_leaves),
  (0x800018a4, run_800018a4_leaves),
  (0x800018fc, run_800018fc_leaves),
  (0x80001940, run_80001940_leaves),
  (0x80001998, run_80001998_leaves),
  (0x800019dc, run_800019dc_leaves),
  (0x80001a34, run_80001a34_leaves),
  (0x80001a5c, run_80001a5c_leaves),
  (0x80001a70, run_80001a70_leaves),
  (0x80001aa4, run_80001aa4_leaves),
  (0x80001ae8, run_80001ae8_leaves),
  (0x80001b10, run_80001b10_leaves),
  (0x80001b60, run_80001b60_leaves),
  (0x80001bcc, run_80001bcc_leaves),
  (0x80001c24, run_80001c24_leaves),
  (0x80001c84, run_80001c84_leaves),
  (0x80001c98, run_80001c98_leaves),
  (0x80001ccc, run_80001ccc_leaves),
  (0x80001d40, run_80001d40_leaves),
  (0x80001d54, run_80001d54_leaves),
  (0x80001d88, run_80001d88_leaves),
  (0x80001dcc, run_80001dcc_leaves),
  (0x80001df4, run_80001df4_leaves),
  (0x80001e48, run_80001e48_leaves),
  (0x80001eb0, run_80001eb0_leaves),
  (0x80001ec4, run_80001ec4_leaves),
  (0x80001ef8, run_80001ef8_leaves),
  (0x80001f54, run_80001f54_leaves),
  (0x80001fac, run_80001fac_leaves),
  (0x80002004, run_80002004_leaves),
  (0x80002064, run_80002064_leaves),
  (0x800020ac, run_800020ac_leaves),
  (0x800020c0, run_800020c0_leaves),
  (0x8000211c, run_8000211c_leaves),
  (0x80002138, run_80002138_leaves),
  (0x80002180, run_80002180_leaves),
  (0x800021b0, run_800021b0_leaves),
  (0x800021f4, run_800021f4_leaves),
  (0x8000221c, run_8000221c_leaves),
  (0x80002274, run_80002274_leaves),
  (0x800022e4, run_800022e4_leaves),
  (0x800022f0, run_800022f0_leaves),
  (0x8000230c, run_8000230c_leaves),
  (0x80002350, run_80002350_leaves),
  (0x80002378, run_80002378_leaves),
  (0x800023cc, run_800023cc_leaves),
  (0x8000241c, run_8000241c_leaves),
  (0x80002420, run_80002420_leaves),
  (0x80002434, run_80002434_leaves),
  (0x800024d0, run_800024d0_leaves),
  (0x800024ec, run_800024ec_leaves),
  (0x8000252c, run_8000252c_leaves),
  (0x80002574, run_80002574_leaves),
  (0x80002600, run_80002600_leaves),
  (0x80002654, run_80002654_leaves),
  (0x80002690, run_80002690_leaves),
  (0x800026d4, run_800026d4_leaves),
  (0x80002710, run_80002710_leaves),
  (0x80002754, run_80002754_leaves),
  (0x8000279c, run_8000279c_leaves),
  (0x80002820, run_80002820_leaves),
  (0x80002868, run_80002868_leaves),
  (0x800029a8, run_800029a8_leaves),
  (0x800029c4, run_800029c4_leaves),
  (0x800029c8, run_800029c8_leaves),
  (0x80002a08, run_80002a08_leaves),
  (0x80002a1c, run_80002a1c_leaves),
  (0x80002a38, run_80002a38_leaves),
  (0x80002a6c, run_80002a6c_leaves),
  (0x80002b50, run_80002b50_leaves),
  (0x80002bb4, run_80002bb4_leaves),
  (0x80002c68, run_80002c68_leaves),
  (0x80002c94, run_80002c94_leaves),
  (0x80002cfc, run_80002cfc_leaves),
  (0x80002db8, run_80002db8_leaves),
  (0x80002dbc, run_80002dbc_leaves),
  (0x80002dc4, run_80002dc4_leaves),
  (0x80002ecc, run_80002ecc_leaves),
  (0x80002ee0, run_80002ee0_leaves),
  (0x80002f14, run_80002f14_leaves),
  (0x80002f54, run_80002f54_leaves),
  (0x80002f90, run_80002f90_leaves),
  (0x80002ff0, run_80002ff0_leaves),
  (0x80003064, run_80003064_leaves),
  (0x800030d4, run_800030d4_leaves)
]

def leavesAt (pc : Nat) : List Leaf := (leavesTable.lookup pc).getD []

def calleeAt (r : Nat) : Option (Callee Sig zesuImage) :=
  ((table.find? (·.pc = r)).bind (·.site)).map (calleeOf ·.kind)

def vcPlan : Plan Sig zesuImage where
  cuts := table.map mkCut
  fuel := 300
  leaves := leavesAt
  callee := calleeAt
  Post := fun σ => Post σ.A σ.g σ.m

end ZesuExec.Fn.DTF
