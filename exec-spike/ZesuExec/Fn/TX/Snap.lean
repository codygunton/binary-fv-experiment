import ZesuExec.Fn.TX.Spec
import ZesuExec.Fn.TX.Snaps
import ZesuExec.Fn.WinSnap

/-!
# TX `rlp_decode.txAccessList`: `Pre` and `Post` on Unicorn snapshots (contract rule (b))

`snapOk` on a window snapshot (`Fn/WinSnap.lean`; `tools/snap.py --fn TX`, rendered by
`tools/snap_post.py --kind win`). `Pre`'s numeric conditions: `StackOk stackBytes` without
presence, `RetAligned`, result, allocator object and `rest` in RAM and 8-aligned, the allocator's
vtable, `InputArea`, `Domain` of the input bytes (`domainB`), and the ranges apart. `Post`:
`Returns`; every changed byte in the result, `rest`, the stack, the scratch word or the allocator's
arena (`Alloc.arenaB`, standing for `A.Priv g.L`); the scratch word present; and an allowed
outcome class with its consumed length (`outcomeB`): `ok entries` when `candidate` accepts, its
result image read by `alB` (the entries' 40-byte images and their keys) with error code 0;
`invalidInput` when it rejects, the error image; or `allocationFailure` after an outer list with a
non-empty payload, the error image; each with `rest` advanced by the consumed length. The
allocator's state (`Heap`, the returned and leaked blocks) is not tested here (the allocator's own
snapshots test `Heap`).
-/

namespace ZesuExec.Fn.TX
open ZesuExec.Fn.Emu

/-- `HeaderFits` as a test. -/
def headerFitsB : List Byte → Bool
  | [] => true
  | pre :: rest =>
    longLengthWidth pre.toNat == 0 || rest.length < longLengthWidth pre.toNat ||
      1 + longLengthWidth pre.toNat + F2.bigEndian (rest.take (longLengthWidth pre.toNat)) < 2 ^ 64

theorem headerFitsB_iff (l : List Byte) : headerFitsB l = true ↔ HeaderFits l := by
  cases l <;> simp [headerFitsB, HeaderFits, or_assoc]

/-- `Domain` as a test. -/
def domainB (input : List Byte) : Bool :=
  (calls input).all (fun c => headerFitsB c.2) &&
  match F2.decode input with
  | .success _ h p => h + p ≤ 2 ^ 30
  | .error => true

/-- `InputArea`. -/
def inputAreaB (a n : Nat) : Bool := (Layout.inputLo ≤ a && a + n ≤ Layout.inputHi) || ramB a n

/-- `rest` after the return: `{inp + c, len - c}`. -/
def restB (s : ESnap) (rest inp len c : Nat) : Bool :=
  s.word true rest == some ((inp + c) % 2 ^ 64) &&
    s.word true (rest + 8) == some ((len + 2 ^ 64 - c % 2 ^ 64) % 2 ^ 64)

/-- The error image `{0, 0, 3}`. -/
def errB (s : ESnap) (res : Nat) : Bool :=
  s.word true res == some 0 && s.word true (res + 8) == some 0 && s.word true (res + 16) == some 3

/-! The access list slice in exit memory runs (`segs`), as `DTF.alB` reads it (copied from
`Fn/DTF/Snap.lean`, programme plan S38.5). -/

/-- `n` exit bytes at `a`, from one run. -/
def segReadB (segs : List (Nat × List Nat)) (a n : Nat) : Option (List Nat) :=
  segs.findSome? fun (b, bs) =>
    if b ≤ a ∧ a + n ≤ b + bs.length then some ((bs.drop (a - b)).take n) else none

/-- The little-endian word at `a`. -/
def segWordB (segs : List (Nat × List Nat)) (a : Nat) : Option Nat :=
  (segReadB segs a 8).map fun bs => bs.foldr (fun x acc => x + 256 * acc) 0

/-- `leBytes n v` as numbers. -/
def segLeN (n v : Nat) : List Nat := (List.range n).map fun j => v / 256 ^ j % 256

def segBytesB (segs : List (Nat × List Nat)) (a : Nat) (bs : List Nat) : Bool :=
  segReadB segs a bs.length == some bs

/-- One access list entry at `q` (`entryBytes` with the image read off the memory: the keys
pointer, 4 padding bytes after a 20-byte address) and its keys. -/
def entryB (segs : List (Nat × List Nat)) (q : Nat) (e : EntryValue) : Bool :=
  e.address.length == 20 &&
  segBytesB segs (q + 8) (segLeN 8 e.keys.length ++ e.address.map BitVec.toNat) &&
  (segReadB segs (q + 36) 4).isSome &&
  match segWordB segs q with
  | some kp => e.keys.isEmpty ||
      (ramB kp (keySize * e.keys.length) && segBytesB segs kp (e.keys.flatten.map BitVec.toNat))
  | none => false

/-- The access list slice at `a`. -/
def alB (segs : List (Nat × List Nat)) (a : Nat) (es : List EntryValue) : Bool :=
  match segWordB segs a, segWordB segs (a + 8) with
  | some p, some n => n == es.length &&
      (es.isEmpty || ramB p (entrySize * es.length)) &&
      (List.range es.length).all fun i => entryB segs (p + entrySize * i) (es.getD i ⟨[], []⟩)
  | _, _ => false

/-- The result image of `ok entries`: the slice and its entries (`alB` on the bytes after the
return), error code 0. -/
def okB (s : ESnap) (res : Nat) (es : List EntryValue) : Bool :=
  alB (s.wins.map fun w => (w.1, w.2.2)) res es && bytesAtB s (res + 16) [0, 0]

/-- `∃ cls consumed, OutcomeAllowed input cls consumed ∧ rest advanced ∧ OutcomeImage`, without
the heap. -/
def outcomeB (s : ESnap) (res rest inp len : Nat) (input : List Byte) : Bool :=
  (errB s res &&
    match F2.decode input with
    | .success true h p => 0 < p && restB s rest inp len (itemConsumed h p)
    | _ => false) ||
  match candidate input with
  | .accepted es c => okB s res es && restB s rest inp len c
  | .rejected r => errB s res && restB s rest inp len (candidateConsumed (.rejected r))

def snapOk (s : ESnap) : Bool :=
  let res := s.r0 10; let ao := s.r0 11; let rest := s.r0 12; let fr := s.r0 2 - stackBytes
  let ep := Layout.extraParams
  match s.word false rest, s.word false (rest + 8) with
  | some inp, some len =>
    -- Pre
    stackB s stackBytes && retAlignedB s && ramB res 24 && res % 8 == 0 && ramB ao 16 &&
    ao % 8 == 0 && s.word false (ao + 8) == some vtable && ramB rest 16 && rest % 8 == 0 &&
    inputAreaB inp len &&
    apartB res 24 ao 16 && apartB res 24 rest 16 && apartB ao 16 rest 16 &&
    apartB inp len res 24 && apartB inp len ao 16 && apartB inp len rest 16 &&
    apartB fr stackBytes res 24 && apartB fr stackBytes ao 16 && apartB fr stackBytes rest 16 &&
    apartB fr stackBytes inp len &&
    apartB ep 8 res 24 && apartB ep 8 ao 16 && apartB ep 8 rest 16 && apartB ep 8 inp len &&
    apartB ep 8 fr stackBytes &&
    -- Post
    returnsB s &&
    keepsB s (fun a => inR res 24 a || inR rest 16 a || inR fr stackBytes a || inR ep 8 a ||
      Alloc.arenaB a) &&
    (s.read true ep 8).isSome &&
    match s.read false inp len with
    | some input =>
      let i := toBytes input
      domainB i && outcomeB s res rest inp len i
    | none => false
  | _, _ => false

/-- Contract rule (b): `Pre` and `Post` hold on the Unicorn snapshots `test/snapshots/TX`,
evaluated by `decide`. -/
theorem post_snapshot : snaps.all snapOk = true := by decide +kernel

end ZesuExec.Fn.TX
