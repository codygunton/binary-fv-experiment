import ZesuExec.Fn.DTF.Runs
import ZesuExec.Fn.DTF.Rows
import ZesuExec.Fn.DTF.BufRows
import ZesuExec.Fn.DTF.Image
import ZesuExec.Fn.F0.Spec
import ZesuExec.Fn.F1.Spec
import ZesuExec.Fn.F4.Spec
import ZesuExec.Fn.Preserve
import ZesuExec.Vc.Tactics

/-!
# DTF cut assertions, callees, budgets and plan (programme plan S7 step 3)

`σ` = `Sig img`: the allocator assumptions, the parameters (`payload`, `L`), the entry machine,
the callees' contracts over the image `img`, `Image.RoRange img` and `image.Sub img` (the jump
table's words). In the modules of this plan, `Sig` stands for `Sig img` of the section's `img`
(the notation after `namespace Sig`). `txAccessList`'s callee is TX's contract (bound
`TX.bound = 32 · 2^30 + 424`, TX's budget for the largest input an input area can hold).

Assertions (one generic form per kind, instantiated by the cut table of `Regions.lean`):

* the entry: `σ.m` itself with `Pre`;
* a cut reached by a jump or a branch (`PlainA`): `pc`; `Common` (the frame, saved registers,
  `SameOutside` from the entry, presence); `ShapeOk` (the registers and frame
  slots of the cut's shape hold the frame, result and allocator pointers and the vtable word);
  `ArmOk` (`tx_type` is one of the arms that reach the cut); `RestOk` (every location of the
  `rest` slice after `k` top-level items holds `inp + c` / `len - c`, `c` the bytes of the first
  `k` items of the payload, each an `rlp.decodeItem` success, `skip k`); `HeapA`: one live list
  `L` with DTF's blocks `Xo ++ Xl` (`Live`), the loop state `Extra` over the loop's blocks `Xl`
  (the jump-table word address at `DTF+0x68`, the store slot of a list buffer at `DTF+0x1c2c`
  and `DTF+0x1f28`, the written result at `DTF+0xcec`, the list loops' headers and buffers), and
  the result buffers' rows `BufsOk` over `Xo` (`cutBufs`); `CurOk` at a byte-loop head (the
  cursor and end registers point into the payload, `cur < end ≤ len`, `end - cur ≤ 32`);
  `ChecksOk` (the items before `rest` pass their checks); `FieldsOk` (the item values the cut's
  `cutFields` row places in registers and frame words: limbs of numbers, payload pointers and
  lengths, a byte loop's accumulator);
* a call return site (`RetA`, TX's `ARet`): the call-site predicate (`Common`, the shape, arms
  and `rest` at the call instruction, the return address and the callee's index) at the machine of
  the call, and the callee's `Post` from it; a return site also reached by a jump
  (`DTF+0x2560`) has the disjunction.

Not yet stated (open assertion items, `OPEN/DTF/CUTS.md`): the `cutBufs`/`siteBufs` rows (the
tables are empty; `Xo` survives every callee, `RetHeap`). The success write at `DTF+0x28b8`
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

variable {img : Image}

abbrev w (n : Nat) : Word := BitVec.ofNat 64 n

structure Sig (img : Image) where
  A : AllocContract img
  g : Params
  m : Machine
  c0 : F0.Contract img
  c1 : F1.Contract img
  c2 : F2.Contract img
  c4 : F4.Contract img
  cTX : TX.Contract img
  ro : img.RoRange
  sub : image.Sub img

namespace Sig
variable (σ : Sig img)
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

set_option hygiene false in
/-- `Sig` is `Sig img` for the `img` in scope (a section variable `{img : Image}`, or the image an
item's statement quantifies). -/
scoped notation "Sig" => ZesuExec.Fn.DTF.Sig img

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
  σ.m.pc.toNat = entry ∧ PreAt img σ.A σ.g σ.m ∧ RodataLoaded img m ∧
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

/-- At `toOwnedSlice`'s call (`DTF+0x1c74`): the list's `N` items, all 32-byte strings, fill its
payload, and the header holds their payloads. -/
def HashDone (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) : Prop :=
  ∃ c h p N, HashList σ c h p ∧ skip N (TX.itemPayload (σ.payload.drop c) h p) = some p ∧
    HashesOk (TX.itemPayload (σ.payload.drop c) h p) N ∧
    ListHdr σ m Xl 0x258 N 0 (itemsBytes N (TX.itemPayload (σ.payload.drop c) h p))

/-- The slot `a0` of the store cut `DTF+0x1c2c`: `p + 32 n`, `p` the header's buffer, `n = s9`. -/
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

/-- The tuple `t` where the store `DTF+0x1f28` reads it: chainId, r and nonce, yParity as in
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

/-- The loop head `DTF+0x1fc4`: `n` tuples, the count at `S-0x2f8`. -/
def AuthLoop (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) : Prop :=
  ∃ c h p n j, AuthOut σ m n j c h p ∧ m.load (σ.fr + w 0x78) 8 = some (w n) ∧
    AuthBuf σ m Xl n 0

/-- The tuple's `decodeItem` (`DTF+0x1fe0`): the count at `S-0x320`, `a1`/`a2` the list cursor. -/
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
  if pc = addr% DTF + 0x2068 ∨ pc = addr% DTF + 0x2020 then 0 else if pc = addr% DTF + 0x20f4 then 1
  else if pc = addr% DTF + 0x2184 ∨ pc = addr% DTF + 0x2148 then 2
  else if pc = addr% DTF + 0x2204 ∨ pc = addr% DTF + 0x21c8 then 3 else 4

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

/-- Appending the `n + 1`-th tuple (from `DTF+0x23b4`): `S-0x2f8 = n + 1`, `S-0x330 = 16 n`,
`S-0x338 = 128 n`. -/
def AuthApp (σ : Sig) (m : Machine) (n : Nat) : Prop :=
  AuthCur σ m n ∧ m.load (σ.fr + w 0x78) 8 = some (w (n + 1)) ∧
    m.load (σ.fr + w 0x40) 8 = some (w (16 * n)) ∧ m.load (σ.fr + w 0x38) 8 = some (w (128 * n))

/-- The growth rule's capacity for a full buffer of `n` tuples: `(n + 1) + (n + 1) / 2 + 1`. -/
def newCap (n : Nat) : Nat := n + 2 + (n + 1) / 2

/-- Growing the full buffer (`cap = n`, `DTF+0x23f4` on): the new capacity at `S-0x368`, its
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

/-- The store slot `a0 = bp + 0x90 n` of `DTF+0x1f28`. -/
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

/-- The cuts of the tuple loop with an `Extra` conjunct, and the error write `DTF+0xef4`. -/
def authExtraPcs : List Nat :=
  [addr% DTF + 0x1fc4, addr% DTF + 0x2068, addr% DTF + 0x2184, addr% DTF + 0x2204, addr% DTF + 0x2290, addr% DTF + 0x235c, addr% DTF + 0x1f14,
    addr% DTF + 0x1f10, addr% DTF + 0x24b8, addr% DTF + 0x24bc, addr% DTF + 0x2510, addr% DTF + 0x2560, addr% DTF + 0x1dd8, addr% DTF + 0x29c0,
    addr% DTF + 0xef4]

def AuthExtra (pc : Nat) (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) : Prop :=
  if pc = addr% DTF + 0x1fc4 then AuthLoop σ m Xl
  else if pc = addr% DTF + 0x2068 then AuthTup σ m Xl 0 0 true
  else if pc = addr% DTF + 0x235c then AuthEnd σ m Xl 6 false true
  else if pc = addr% DTF + 0x2184 ∨ pc = addr% DTF + 0x2204 ∨ pc = addr% DTF + 0x2290 then
    AuthTup σ m Xl 21 (tupF pc) true ∧ AddrOk σ m
  else if pc = addr% DTF + 0x1f14 then ∃ n, AuthApp σ m n ∧ AuthBuf σ m Xl n 1
  else if pc = addr% DTF + 0x1f10 then
    ∃ n, AuthApp σ m n ∧ ∃ cap, m.load (σ.fr + w 0x60) 8 = some cap ∧
      BufIs n 1 Xl (m.reg 10) cap ∧ Stored σ m (m.reg 10) n
  else if pc = addr% DTF + 0x24b8 then (∃ n, AuthGrow σ m Xl n) ∧ m.reg 10 = 0
  else if pc = addr% DTF + 0x24bc then (∃ n, AuthGrow σ m Xl n) ∧ m.reg 10 = 0
  else if pc = addr% DTF + 0x2510 then ∃ n, AuthNew σ m Xl n
  else if pc = addr% DTF + 0x2560 then ∃ n, AuthNewF σ m Xl n
  else if pc = addr% DTF + 0x1dd8 then
    ∃ n, AuthDone σ m Xl n ∧ (TX.wordAt m (σ.fr + w 0xc8) ≠ 0 → n = 0 ∧ m.reg 10 = 0)
  else if pc = addr% DTF + 0x29c0 then ∃ n, AuthOwn σ m Xl n
  else if pc = addr% DTF + 0xef4 then m.reg 10 = w 3
  else True

/-- The return sites of the tuple loop's calls with a `SiteX` conjunct. -/
def authSitePcs : List Nat :=
  [addr% DTF + 0x1fe0, addr% DTF + 0x2020, addr% DTF + 0x20f4, addr% DTF + 0x2148, addr% DTF + 0x21c8, addr% DTF + 0x2248, addr% DTF + 0x2314,
    addr% DTF + 0x249c, addr% DTF + 0x24fc, addr% DTF + 0x252c, addr% DTF + 0x2560, addr% DTF + 0x2a48, addr% DTF + 0x275c, addr% DTF + 0x29d4]

/-- The index of every callee: the live list, the list bytes (F1, F4), TX's parameters. -/
abbrev Idx := List (Word × Nat) × List Byte × TX.Params

def AuthSite (r : Nat) (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) : Prop :=
  if r = addr% DTF + 0x1fe0 then AuthPre σ m Xl
  else if r = addr% DTF + 0x2020 ∨ r = addr% DTF + 0x20f4 then
    AuthTup σ m Xl 0 (tupF r) false ∧ m.reg 11 = m.reg 22 ∧ m.reg 12 = m.reg 23
  else if r = addr% DTF + 0x2148 ∨ r = addr% DTF + 0x21c8 ∨ r = addr% DTF + 0x2248 then
    AuthTup σ m Xl 21 (tupF r) false ∧ AddrOk σ m ∧ m.reg 11 = m.reg 22 ∧ m.reg 12 = m.reg 23
  else if r = addr% DTF + 0x2314 then AuthEnd σ m Xl 5 true false
  else if r = addr% DTF + 0x249c then ∃ n, AuthGrow σ m Xl n
  else if r = addr% DTF + 0x24fc then
    ∃ n, AuthGrow σ m Xl n ∧ m.reg 11 = w (newCap n * 0x90) ∧ BufL σ m Xl
  else if r = addr% DTF + 0x252c then
    ∃ n, AuthNew σ m Xl n ∧ m.load (σ.fr + w 0x50) 8 = some (m.reg 10) ∧
      m.load (σ.fr + w 0x58) 8 = some (m.reg 11) ∧ m.reg 12 = w (n * 0x90)
  else if r = addr% DTF + 0x2560 then
    ∃ n, AuthNew σ m Xl n ∧ m.load (σ.fr + w 0x58) 8 = some (m.reg 11) ∧
      m.reg 12 = w (n * 0x90) ∧ NewL σ m Xl n
  else if r = addr% DTF + 0x2a48 then ∃ n, AuthDone σ m Xl n
  else if r = addr% DTF + 0x275c then
    ∃ n, AuthDone σ m Xl n ∧ m.reg 11 = w (n * 0x90) ∧ m.reg 25 = w (n * 0x90) ∧ BufL σ m Xl
  else if r = addr% DTF + 0x29d4 then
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
tuple loops; the result written (`DTF+0xcec`); at the success write `DTF+0x28b8` and the two
cuts before it (`DTF+0x28ac`, `DTF+0x28b0`, empty `rest`) every top-level item checked. -/
def Extra (pc : Nat) (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) : Prop :=
  if pc = addr% DTF + 0x68 then m.reg 10 = w (sym% DTF.jt0 + 0x0 + 8 * σ.t)
  else if pc = addr% DTF + 0x1c2c then SlotOk σ m 32 ∧ HashItem σ m Xl 1 ∧ HashSlot σ m
  else if pc = addr% DTF + 0x1f28 then SlotOk σ m 0x90 ∧ AuthSlot σ m Xl
  else if pc = addr% DTF + 0xcec then Done σ m
  else if pc = addr% DTF + 0x1ba0 then HashLoop σ m Xl
  else if pc = addr% DTF + 0x28ac ∨ pc = addr% DTF + 0x28b0 ∨ pc = addr% DTF + 0x28b8 then ChecksOk σ (fieldCount σ.t)
  else AuthExtra pc σ m Xl

/-- What a call site states beyond its kind's: the hash loop's state across the item's
`decodeItem` (`DTF+0x1bb4`, its input `a1`/`a2` the cursor `s7`/`s6`), the list's
`ensureTotalCapacity` (`DTF+0x1c10`, the request `a2 = s9 + 1`) and `toOwnedSlice`
(`DTF+0x1c74`, `HashDone`); the tuple loop's (`AuthSite`). -/
def SiteX (r : Nat) (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) : Prop :=
  if r = addr% DTF + 0x1bb4 then HashLoop σ m Xl ∧ m.reg 11 = m.reg 23 ∧ m.reg 12 = m.reg 22
  else if r = addr% DTF + 0x1c10 then HashItem σ m Xl 0 ∧ m.reg 12 = m.reg 25 + 1
  else if r = addr% DTF + 0x1c74 then HashDone σ m Xl
  else AuthSite r σ m Xl

/-! ## Callees -/

def famCallee (entry bound : Nat) (P : Sig → Idx → Machine → Prop)
    (Q : Sig → Idx → Machine → Machine → Prop)
    (h : ∀ σ x, Spec img entry bound (P σ x) (Q σ x)) : Callee Sig img where
  X := Idx
  entry := entry
  bound := bound
  Pre := P
  Post := fun σ x m m' => Q σ x m m' ∧ Preserved m m'
  spec := fun σ x m hpc hx => Reaches.preserve (h σ x m hpc hx)

def allocPre (A : AllocContract img) (L : List (Word × Nat)) (m : Machine) : Prop :=
  A.Heap L m ∧ 0 < (m.reg 11).toNat ∧ (m.reg 11).toNat < 2 ^ 63 ∧ (m.reg 12).toNat ≤ 4 ∧
    StackOk m 16 ∧ RetAligned m ∧ CalleeFrameFree (A.Priv L) m

def allocPost (A : AllocContract img) (L : List (Word × Nat)) (m m' : Machine) : Prop :=
  Returns m m' ∧ SameOutside (fun a => A.Priv L a ∨ InRange (m.reg 2 - 16) 16 a) m m' ∧
  ((m'.reg 10 = 0 ∧ A.Heap L m') ∨
   (m'.reg 10 ≠ 0 ∧ A.Heap (L ++ [(m'.reg 10, (m.reg 11).toNat)]) m' ∧
    RamRange (m'.reg 10) (m.reg 11).toNat ∧ Present m' (m'.reg 10) (m.reg 11).toNat ∧
    (∀ a, InRange (m'.reg 10) (m.reg 11).toNat a → A.Priv L a) ∧
    (∀ a, A.Priv (L ++ [(m'.reg 10, (m.reg 11).toNat)]) a → A.Priv L a)))

def freePre (A : AllocContract img) (L : List (Word × Nat)) (m : Machine) : Prop :=
  A.Heap L m ∧ (m.reg 11, (m.reg 12).toNat) ∈ L ∧ 0 < (m.reg 12).toNat ∧
    (m.reg 12).toNat < 2 ^ 63 ∧ (m.reg 13).toNat ≤ 4 ∧
    ((m.reg 13).toNat ≤ 3 ∨ 8 < (m.reg 12).toNat) ∧ StackOk m 16 ∧ RetAligned m ∧
    CalleeFrameFree (A.Priv L) m ∧
    ∀ a, InRange (m.reg 2 - 16) 16 a → ¬ InRange (m.reg 11) (m.reg 12).toNat a

def freePost (A : AllocContract img) (L : List (Word × Nat)) (m m' : Machine) : Prop :=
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
  | .f2, _, _ => F2.PreAt img
  | .f1, σ, x => F1.PreAt img σ.A x.1 x.2.1
  | .f4, σ, x => ToOwned.PreAt img F4.elemBytes σ.A x.1 x.2.1
  | .memcpy, _, _ => MemcpyPre
  | .tx, σ, x => TX.PreAt img σ.A x.2.2
  | .alloc, σ, x => allocPre σ.A x.1
  | .remap, _, _ => F0.PreAt img
  | .free, σ, x => freePre σ.A x.1

def Kind.Post : Kind → Sig → Idx → Machine → Machine → Prop
  | .f2, _, _ => F2.Post
  | .f1, σ, x => F1.PostKeepAt img σ.A x.1 x.2.1
  | .f4, σ, x => ToOwned.PostAt img F4.elemBytes σ.A x.1 x.2.1 F4.emptyPtr
  | .memcpy, _, _ => MemcpyPost
  | .tx, σ, x => TX.PostAt img σ.A x.2.2
  | .alloc, σ, x => allocPost σ.A x.1
  | .remap, _, _ => F0.Post
  | .free, σ, x => freePost σ.A x.1

theorem Kind.spec : ∀ (k : Kind) (σ : Sig) (x : Idx),
    Spec img k.entry k.bound (k.Pre σ x) (k.Post σ x)
  | .f2, σ, _ => σ.c2
  | .f1, σ, x => σ.c1 σ.A x.1 x.2.1
  | .f4, σ, x => σ.c4 σ.A x.1 x.2.1
  | .memcpy, _, _ => memcpy_spec img
  | .tx, σ, x => σ.cTX σ.A x.2.2
  | .alloc, σ, x => σ.A.alloc_spec x.1
  | .remap, σ, _ => σ.c0
  | .free, σ, x => σ.A.free_spec x.1

/-- Every callee has the index `Idx`, whatever its kind. -/
def calleeOf (k : Kind) : Callee Sig img :=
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
  (addr% DTF, 34359750741, .none),
  (addr% DTF + 0x68, 34359750715, .none),
  (addr% DTF + 0x7c, 5649, .none),
  (addr% DTF + 0x90, 5569, .none),
  (addr% DTF + 0xd0, 34359750710, .none),
  (addr% DTF + 0xe4, 34359750630, .none),
  (addr% DTF + 0x128, 34359749973, .be 10 11),
  (addr% DTF + 0x150, 34359749888, .none),
  (addr% DTF + 0x190, 34359745912, .none),
  (addr% DTF + 0x1a4, 34359745832, .none),
  (addr% DTF + 0x1e8, 34359745175, .be 10 11),
  (addr% DTF + 0x210, 34359745090, .none),
  (addr% DTF + 0x250, 34359747290, .none),
  (addr% DTF + 0x264, 34359747210, .none),
  (addr% DTF + 0x2a8, 34359746553, .be 10 11),
  (addr% DTF + 0x2d0, 34359746468, .none),
  (addr% DTF + 0x310, 34359745161, .none),
  (addr% DTF + 0x324, 34359745081, .none),
  (addr% DTF + 0x368, 34359744424, .be 10 11),
  (addr% DTF + 0x390, 34359744339, .none),
  (addr% DTF + 0x3dc, 4912, .be 10 11),
  (addr% DTF + 0x404, 4827, .none),
  (addr% DTF + 0x454, 4167, .be 10 11),
  (addr% DTF + 0x488, 4079, .none),
  (addr% DTF + 0x4cc, 3422, .be 10 11),
  (addr% DTF + 0x4f4, 3337, .none),
  (addr% DTF + 0x53c, 34359749231, .be 10 11),
  (addr% DTF + 0x564, 34359749146, .none),
  (addr% DTF + 0x5b8, 34359748485, .be 10 11),
  (addr% DTF + 0x5ec, 34359748397, .none),
  (addr% DTF + 0x640, 34359747736, .be 10 11),
  (addr% DTF + 0x674, 34359747648, .none),
  (addr% DTF + 0x6b8, 34359746991, .be 10 11),
  (addr% DTF + 0x6e0, 34359746906, .none),
  (addr% DTF + 0x728, 34359744433, .be 10 11),
  (addr% DTF + 0x750, 34359744348, .none),
  (addr% DTF + 0x7a4, 34359743687, .be 10 11),
  (addr% DTF + 0x7d8, 34359743599, .none),
  (addr% DTF + 0x82c, 34359742938, .be 10 11),
  (addr% DTF + 0x860, 34359742850, .none),
  (addr% DTF + 0x8a4, 34359742193, .be 10 11),
  (addr% DTF + 0x8cc, 34359742108, .none),
  (addr% DTF + 0x914, 34359745811, .be 10 11),
  (addr% DTF + 0x93c, 34359745726, .none),
  (addr% DTF + 0x990, 34359745065, .be 10 11),
  (addr% DTF + 0x9c4, 34359744977, .none),
  (addr% DTF + 0xa18, 34359744316, .be 10 11),
  (addr% DTF + 0xa4c, 34359744228, .none),
  (addr% DTF + 0xa90, 34359743571, .be 10 11),
  (addr% DTF + 0xab8, 34359743486, .none),
  (addr% DTF + 0xb00, 34359743682, .be 10 11),
  (addr% DTF + 0xb28, 34359743597, .none),
  (addr% DTF + 0xb78, 34359742937, .be 10 11),
  (addr% DTF + 0xbac, 34359742849, .none),
  (addr% DTF + 0xbf0, 34359742192, .be 10 11),
  (addr% DTF + 0xc18, 34359742107, .none),
  (addr% DTF + 0xca8, 3232, .none),
  (addr% DTF + 0xce4, 17, .none),
  (addr% DTF + 0xcec, 15, .none),
  (addr% DTF + 0xd48, 2569, .be 10 11),
  (addr% DTF + 0xde4, 34359742001, .none),
  (addr% DTF + 0xe40, 34359741338, .be 10 11),
  (addr% DTF + 0xebc, 2466, .none),
  (addr% DTF + 0xef0, 19, .none),
  (addr% DTF + 0xef4, 18, .none),
  (addr% DTF + 0xf5c, 34359746799, .none),
  (addr% DTF + 0xfb0, 34359746138, .be 10 11),
  (addr% DTF + 0x1050, 34359742001, .none),
  (addr% DTF + 0x10a4, 34359741340, .be 10 11),
  (addr% DTF + 0x1144, 34359743379, .none),
  (addr% DTF + 0x1198, 34359742718, .be 10 11),
  (addr% DTF + 0x11fc, 2392, .none),
  (addr% DTF + 0x123c, 34359741236, .none),
  (addr% DTF + 0x1294, 34359741161, .none),
  (addr% DTF + 0x12b8, 2382, .none),
  (addr% DTF + 0x12cc, 2302, .none),
  (addr% DTF + 0x131c, 1642, .be 10 11),
  (addr% DTF + 0x1398, 34359746035, .none),
  (addr% DTF + 0x13f0, 34359745960, .none),
  (addr% DTF + 0x1434, 34359741237, .none),
  (addr% DTF + 0x148c, 34359741162, .none),
  (addr% DTF + 0x14d0, 34359742615, .none),
  (addr% DTF + 0x1528, 34359742540, .none),
  (addr% DTF + 0x1550, 34359741151, .none),
  (addr% DTF + 0x1564, 2354, .none),
  (addr% DTF + 0x1598, 2266, .none),
  (addr% DTF + 0x15dc, 1609, .be 10 11),
  (addr% DTF + 0x1604, 1524, .none),
  (addr% DTF + 0x1654, 864, .be 10 11),
  (addr% DTF + 0x16c0, 1545, .none),
  (addr% DTF + 0x1718, 883, .be 10 11),
  (addr% DTF + 0x1778, 34359745950, .none),
  (addr% DTF + 0x178c, 7153, .none),
  (addr% DTF + 0x17c0, 7065, .none),
  (addr% DTF + 0x1834, 34359741152, .none),
  (addr% DTF + 0x1848, 2355, .none),
  (addr% DTF + 0x187c, 2267, .none),
  (addr% DTF + 0x18c0, 1610, .be 10 11),
  (addr% DTF + 0x18e8, 1525, .none),
  (addr% DTF + 0x193c, 864, .be 10 11),
  (addr% DTF + 0x19a4, 34359742530, .none),
  (addr% DTF + 0x19b8, 3733, .none),
  (addr% DTF + 0x19ec, 3645, .none),
  (addr% DTF + 0x1a48, 2982, .be 10 11),
  (addr% DTF + 0x1aa0, 785, .none),
  (addr% DTF + 0x1af8, 123, .be 14 15),
  (addr% DTF + 0x1b58, 2889, .none),
  (addr% DTF + 0x1ba0, 2871, .list (.reg 22)),
  (addr% DTF + 0x1bb4, 2791, .list (.reg 22)),
  (addr% DTF + 0x1c10, 2571, .list (.reg 22)),
  (addr% DTF + 0x1c2c, 2564, .list (.reg 22)),
  (addr% DTF + 0x1c74, 2352, .none),
  (addr% DTF + 0x1ca4, 2265, .none),
  (addr% DTF + 0x1ce8, 1608, .be 10 11),
  (addr% DTF + 0x1d10, 1523, .none),
  (addr% DTF + 0x1d68, 861, .be 10 11),
  (addr% DTF + 0x1dd8, 2484, .none),
  (addr% DTF + 0x1de4, 2346, .none),
  (addr% DTF + 0x1e00, 2264, .none),
  (addr% DTF + 0x1e44, 1607, .be 10 11),
  (addr% DTF + 0x1e6c, 1522, .none),
  (addr% DTF + 0x1ec0, 861, .be 10 11),
  (addr% DTF + 0x1f10, 2568, .list (.slot 0x68)),
  (addr% DTF + 0x1f14, 2567, .list (.slot 0x68)),
  (addr% DTF + 0x1f28, 2562, .list (.slot 0x68)),
  (addr% DTF + 0x1fc4, 7043, .list (.slot 0x68)),
  (addr% DTF + 0x1fe0, 6961, .list (.slot 0x68)),
  (addr% DTF + 0x2020, 6872, .list (.slot 0x68)),
  (addr% DTF + 0x2068, 6153, .beL 10 11 (.slot 0x68)),
  (addr% DTF + 0x20f4, 6047, .list (.slot 0x68)),
  (addr% DTF + 0x2148, 5954, .list (.slot 0x68)),
  (addr% DTF + 0x2184, 5238, .beL 10 11 (.slot 0x68)),
  (addr% DTF + 0x21c8, 5147, .list (.slot 0x68)),
  (addr% DTF + 0x2204, 4431, .beL 10 11 (.slot 0x68)),
  (addr% DTF + 0x2248, 4340, .list (.slot 0x68)),
  (addr% DTF + 0x2290, 3621, .beL 10 11 (.slot 0x68)),
  (addr% DTF + 0x2314, 3517, .list (.slot 0x68)),
  (addr% DTF + 0x235c, 2798, .beL 10 11 (.slot 0x68)),
  (addr% DTF + 0x249c, 2714, .list (.slot 0x68)),
  (addr% DTF + 0x24b8, 2708, .list (.slot 0x68)),
  (addr% DTF + 0x24bc, 2707, .list (.slot 0x68)),
  (addr% DTF + 0x24fc, 2639, .list (.slot 0x68)),
  (addr% DTF + 0x2510, 2637, .list (.slot 0x68)),
  (addr% DTF + 0x252c, 2627, .list (.slot 0x68)),
  (addr% DTF + 0x2560, 2572, .list (.slot 0x68)),
  (addr% DTF + 0x2644, 765, .none),
  (addr% DTF + 0x26a8, 103, .be 14 15),
  (addr% DTF + 0x275c, 2412, .none),
  (addr% DTF + 0x2788, 765, .none),
  (addr% DTF + 0x27f0, 102, .be 14 15),
  (addr% DTF + 0x28ac, 82, .none),
  (addr% DTF + 0x28b0, 81, .none),
  (addr% DTF + 0x28b8, 79, .none),
  (addr% DTF + 0x29c0, 2410, .none),
  (addr% DTF + 0x29d4, 2402, .none),
  (addr% DTF + 0x2a08, 2347, .none),
  (addr% DTF + 0x2a48, 2491, .none),
  (addr% DTF + 0x2a84, 762, .none),
  (addr% DTF + 0x2ae4, 101, .be 15 16),
  (addr% DTF + 0x2b58, 762, .none),
  (addr% DTF + 0x2bc8, 97, .be 15 16)
]

def budgetAt (pc : Nat) : Nat × Inner := (budgetTable.lookup pc).getD (0, .none)

/-! ## Assertions -/

def AEntry (σ : Sig) (m : Machine) : Prop := m = σ.m ∧ m.pc.toNat = entry ∧ PreAt img σ.A σ.g m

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
@[zesu_simp] theorem entry_eq : entry = addr% DTF := rfl

def leavesTable : List (Nat × List Leaf) := [
  (addr% DTF, run_0_leaves),
  (addr% DTF + 0x68, run_68_leaves),
  (addr% DTF + 0x7c, run_7c_leaves),
  (addr% DTF + 0x90, run_90_leaves),
  (addr% DTF + 0xd0, run_d0_leaves),
  (addr% DTF + 0xe4, run_e4_leaves),
  (addr% DTF + 0x128, run_128_leaves),
  (addr% DTF + 0x150, run_150_leaves),
  (addr% DTF + 0x190, run_190_leaves),
  (addr% DTF + 0x1a4, run_1a4_leaves),
  (addr% DTF + 0x1e8, run_1e8_leaves),
  (addr% DTF + 0x210, run_210_leaves),
  (addr% DTF + 0x250, run_250_leaves),
  (addr% DTF + 0x264, run_264_leaves),
  (addr% DTF + 0x2a8, run_2a8_leaves),
  (addr% DTF + 0x2d0, run_2d0_leaves),
  (addr% DTF + 0x310, run_310_leaves),
  (addr% DTF + 0x324, run_324_leaves),
  (addr% DTF + 0x368, run_368_leaves),
  (addr% DTF + 0x390, run_390_leaves),
  (addr% DTF + 0x3dc, run_3dc_leaves),
  (addr% DTF + 0x404, run_404_leaves),
  (addr% DTF + 0x454, run_454_leaves),
  (addr% DTF + 0x488, run_488_leaves),
  (addr% DTF + 0x4cc, run_4cc_leaves),
  (addr% DTF + 0x4f4, run_4f4_leaves),
  (addr% DTF + 0x53c, run_53c_leaves),
  (addr% DTF + 0x564, run_564_leaves),
  (addr% DTF + 0x5b8, run_5b8_leaves),
  (addr% DTF + 0x5ec, run_5ec_leaves),
  (addr% DTF + 0x640, run_640_leaves),
  (addr% DTF + 0x674, run_674_leaves),
  (addr% DTF + 0x6b8, run_6b8_leaves),
  (addr% DTF + 0x6e0, run_6e0_leaves),
  (addr% DTF + 0x728, run_728_leaves),
  (addr% DTF + 0x750, run_750_leaves),
  (addr% DTF + 0x7a4, run_7a4_leaves),
  (addr% DTF + 0x7d8, run_7d8_leaves),
  (addr% DTF + 0x82c, run_82c_leaves),
  (addr% DTF + 0x860, run_860_leaves),
  (addr% DTF + 0x8a4, run_8a4_leaves),
  (addr% DTF + 0x8cc, run_8cc_leaves),
  (addr% DTF + 0x914, run_914_leaves),
  (addr% DTF + 0x93c, run_93c_leaves),
  (addr% DTF + 0x990, run_990_leaves),
  (addr% DTF + 0x9c4, run_9c4_leaves),
  (addr% DTF + 0xa18, run_a18_leaves),
  (addr% DTF + 0xa4c, run_a4c_leaves),
  (addr% DTF + 0xa90, run_a90_leaves),
  (addr% DTF + 0xab8, run_ab8_leaves),
  (addr% DTF + 0xb00, run_b00_leaves),
  (addr% DTF + 0xb28, run_b28_leaves),
  (addr% DTF + 0xb78, run_b78_leaves),
  (addr% DTF + 0xbac, run_bac_leaves),
  (addr% DTF + 0xbf0, run_bf0_leaves),
  (addr% DTF + 0xc18, run_c18_leaves),
  (addr% DTF + 0xca8, run_ca8_leaves),
  (addr% DTF + 0xce4, run_ce4_leaves),
  (addr% DTF + 0xcec, run_cec_leaves),
  (addr% DTF + 0xd48, run_d48_leaves),
  (addr% DTF + 0xde4, run_de4_leaves),
  (addr% DTF + 0xe40, run_e40_leaves),
  (addr% DTF + 0xebc, run_ebc_leaves),
  (addr% DTF + 0xef0, run_ef0_leaves),
  (addr% DTF + 0xef4, run_ef4_leaves),
  (addr% DTF + 0xf5c, run_f5c_leaves),
  (addr% DTF + 0xfb0, run_fb0_leaves),
  (addr% DTF + 0x1050, run_1050_leaves),
  (addr% DTF + 0x10a4, run_10a4_leaves),
  (addr% DTF + 0x1144, run_1144_leaves),
  (addr% DTF + 0x1198, run_1198_leaves),
  (addr% DTF + 0x11fc, run_11fc_leaves),
  (addr% DTF + 0x123c, run_123c_leaves),
  (addr% DTF + 0x1294, run_1294_leaves),
  (addr% DTF + 0x12b8, run_12b8_leaves),
  (addr% DTF + 0x12cc, run_12cc_leaves),
  (addr% DTF + 0x131c, run_131c_leaves),
  (addr% DTF + 0x1398, run_1398_leaves),
  (addr% DTF + 0x13f0, run_13f0_leaves),
  (addr% DTF + 0x1434, run_1434_leaves),
  (addr% DTF + 0x148c, run_148c_leaves),
  (addr% DTF + 0x14d0, run_14d0_leaves),
  (addr% DTF + 0x1528, run_1528_leaves),
  (addr% DTF + 0x1550, run_1550_leaves),
  (addr% DTF + 0x1564, run_1564_leaves),
  (addr% DTF + 0x1598, run_1598_leaves),
  (addr% DTF + 0x15dc, run_15dc_leaves),
  (addr% DTF + 0x1604, run_1604_leaves),
  (addr% DTF + 0x1654, run_1654_leaves),
  (addr% DTF + 0x16c0, run_16c0_leaves),
  (addr% DTF + 0x1718, run_1718_leaves),
  (addr% DTF + 0x1778, run_1778_leaves),
  (addr% DTF + 0x178c, run_178c_leaves),
  (addr% DTF + 0x17c0, run_17c0_leaves),
  (addr% DTF + 0x1834, run_1834_leaves),
  (addr% DTF + 0x1848, run_1848_leaves),
  (addr% DTF + 0x187c, run_187c_leaves),
  (addr% DTF + 0x18c0, run_18c0_leaves),
  (addr% DTF + 0x18e8, run_18e8_leaves),
  (addr% DTF + 0x193c, run_193c_leaves),
  (addr% DTF + 0x19a4, run_19a4_leaves),
  (addr% DTF + 0x19b8, run_19b8_leaves),
  (addr% DTF + 0x19ec, run_19ec_leaves),
  (addr% DTF + 0x1a48, run_1a48_leaves),
  (addr% DTF + 0x1aa0, run_1aa0_leaves),
  (addr% DTF + 0x1af8, run_1af8_leaves),
  (addr% DTF + 0x1b58, run_1b58_leaves),
  (addr% DTF + 0x1ba0, run_1ba0_leaves),
  (addr% DTF + 0x1bb4, run_1bb4_leaves),
  (addr% DTF + 0x1c10, run_1c10_leaves),
  (addr% DTF + 0x1c2c, run_1c2c_leaves),
  (addr% DTF + 0x1c74, run_1c74_leaves),
  (addr% DTF + 0x1ca4, run_1ca4_leaves),
  (addr% DTF + 0x1ce8, run_1ce8_leaves),
  (addr% DTF + 0x1d10, run_1d10_leaves),
  (addr% DTF + 0x1d68, run_1d68_leaves),
  (addr% DTF + 0x1dd8, run_1dd8_leaves),
  (addr% DTF + 0x1de4, run_1de4_leaves),
  (addr% DTF + 0x1e00, run_1e00_leaves),
  (addr% DTF + 0x1e44, run_1e44_leaves),
  (addr% DTF + 0x1e6c, run_1e6c_leaves),
  (addr% DTF + 0x1ec0, run_1ec0_leaves),
  (addr% DTF + 0x1f10, run_1f10_leaves),
  (addr% DTF + 0x1f14, run_1f14_leaves),
  (addr% DTF + 0x1f28, run_1f28_leaves),
  (addr% DTF + 0x1fc4, run_1fc4_leaves),
  (addr% DTF + 0x1fe0, run_1fe0_leaves),
  (addr% DTF + 0x2020, run_2020_leaves),
  (addr% DTF + 0x2068, run_2068_leaves),
  (addr% DTF + 0x20f4, run_20f4_leaves),
  (addr% DTF + 0x2148, run_2148_leaves),
  (addr% DTF + 0x2184, run_2184_leaves),
  (addr% DTF + 0x21c8, run_21c8_leaves),
  (addr% DTF + 0x2204, run_2204_leaves),
  (addr% DTF + 0x2248, run_2248_leaves),
  (addr% DTF + 0x2290, run_2290_leaves),
  (addr% DTF + 0x2314, run_2314_leaves),
  (addr% DTF + 0x235c, run_235c_leaves),
  (addr% DTF + 0x249c, run_249c_leaves),
  (addr% DTF + 0x24b8, run_24b8_leaves),
  (addr% DTF + 0x24bc, run_24bc_leaves),
  (addr% DTF + 0x24fc, run_24fc_leaves),
  (addr% DTF + 0x2510, run_2510_leaves),
  (addr% DTF + 0x252c, run_252c_leaves),
  (addr% DTF + 0x2560, run_2560_leaves),
  (addr% DTF + 0x2644, run_2644_leaves),
  (addr% DTF + 0x26a8, run_26a8_leaves),
  (addr% DTF + 0x275c, run_275c_leaves),
  (addr% DTF + 0x2788, run_2788_leaves),
  (addr% DTF + 0x27f0, run_27f0_leaves),
  (addr% DTF + 0x28ac, run_28ac_leaves),
  (addr% DTF + 0x28b0, run_28b0_leaves),
  (addr% DTF + 0x28b8, run_28b8_leaves),
  (addr% DTF + 0x29c0, run_29c0_leaves),
  (addr% DTF + 0x29d4, run_29d4_leaves),
  (addr% DTF + 0x2a08, run_2a08_leaves),
  (addr% DTF + 0x2a48, run_2a48_leaves),
  (addr% DTF + 0x2a84, run_2a84_leaves),
  (addr% DTF + 0x2ae4, run_2ae4_leaves),
  (addr% DTF + 0x2b58, run_2b58_leaves),
  (addr% DTF + 0x2bc8, run_2bc8_leaves)
]

def leavesAt (pc : Nat) : List Leaf := (leavesTable.lookup pc).getD []

def calleeAt (r : Nat) : Option (Callee Sig img) :=
  ((table.find? (·.pc = r)).bind (·.site)).map (calleeOf ·.kind)

/-- The plan over `img`: the callees' contracts over `img` come from `σ`. -/
def vcPlan (img : Image) : Plan Sig img where
  cuts := table.map mkCut
  fuel := 300
  leaves := leavesAt
  callee := calleeAt
  Post := fun σ => PostAt img σ.A σ.g σ.m

end ZesuExec.Fn.DTF
