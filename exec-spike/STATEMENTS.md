# Statements beside the Rocq contracts

Rocq paths are on zesislar `origin/main`, under `ZesuSsz/Contracts/`.

## F2

`rlp.decodeItem`, entry `0x800d6960`. Lean: `ZesuExec/Fn/F2/Spec.lean`.

End theorem (`ZesuExec/Fn/F2/Proof.lean`):

```lean
theorem f2_spec : Spec zesuImage entry bound Pre Post   -- entry = 0x800d6960, bound = 75
```

Axioms: `propext`, `Classical.choice`, `Quot.sound` (`#guard_msgs` at the end of `Proof.lean`).
It transcribes `decodeItemCallSpecDefinition` (`DecodeItemCallSpec2.v:22-40`) restricted to its
C1-B part, and the compositional register frame (`DecodeItemCompositional.v:17-76`).

| Lean | Rocq | Note |
|---|---|---|
| `Item`, `decode` (`Spec.lean`) | `candidateItem`, `candidateDecodeItem` (`RlpDecodeItem.v:110-146`) | same branches on `Nat` instead of `Z` |
| `bigEndian` | `bigEndian` (`RlpDecodeItem.v:54-55`) | same fold |
| `checkedPayload` | `checkedPayload` (`RlpDecodeItem.v:114-118`) | same |
| `successByte` | `successResult40` (`RlpDecodeItem.v:33-42`) | as a byte function; see difference 6 |
| `errorByte` | `errorResult40` (`RlpDecodeItem.v:44-46`) | same |
| `resultByte`, `result40` | `candidateResult40` (`RlpDecodeItem.v:148-161`) | same; pointer 1 for the `0x80` input |
| `Pre` | `decodeItemC1BDomain` = `decodeItemArgsWellFormed` (`RlpDecodeItemContract.v:44-53`) with `decodeItemEntryLayout` (`RlpDecodeItem.v:76-98`), plus the owned resources of `decodeItemEntryResources` (`RlpDecodeItemContract.v:124-141`) | see differences 1-4 |
| `Post` | `decodeItemExitResources` (`RlpDecodeItemContract.v:143-152`), `decodeItemExitResourcesCompositional` (`DecodeItemCompositional.v:73-76`), `decodeItemAllowsC1B` = `C1BResult` (`RlpDecodeItemContract.v:65-66`, `RlpDecodeItem.v:165-174`) | see differences 5-8 |
| `bound = 75` | none | the longest path: long list with 8 length bytes |

`Pre m`: `RodataLoaded zesuImage m`; `StackOk m 16`; `RetAligned m`; the input
`[a1, a1 + a2)` is `readable` and all its bytes are present; the 40-byte outcome at `a0` is
`writable` (RAM), `a0 % 8 = 0`, all 40 bytes present; input, outcome and the frame
`[sp - 16, sp)` are pairwise `Disjoint` (`separateRanges`, `RlpDecodeItem.v:71-72, 84-88`).

`Post m m'`: `Returns m m'` (pc = `ra` with bit 0 clear; `sp`, `s0`-`s11` restored);
`SameOutside` of the outcome struct and the frame; and for every `input`, `before` with
`BytesAt m a1 input`, `input.length = a2`, `BytesAt m a0 before`, `before.length = 40`:
`BytesAt m' a0 (result40 a1 input before)`.

Deliberate differences:

1. `zisk_input_end` and `zisk_free_input` (`DecodeItemCallSpec2.v:26-27`,
   `decodeItemInputEnd`, `RlpDecodeItem.v:97-98`) are dropped: the input slice is present,
   readable memory (plan S5 step 1). `readable` accepts rodata, input or RAM; Rocq accepts the
   input buffer or RAM (`RlpDecodeItem.v:90-94`). This weakens `Pre`.
2. `a0 % 8 = 0` is added: the outcome is written with `sd`, and the machine faults on
   unaligned accesses. Rocq does not constrain the alignment of `resultPointer`.
3. `StackOk m 16` adds `sp % 16 = 0`, which `decodeItemEntryLayout` does not require (it
   requires `ramBase + 16 ≤ sp ≤ ramEnd`, as `StackOk` does). The frame's 16 bytes must be
   present; Rocq owns them as `↦ₘ?` (any value), the same requirement.
4. `RetAligned m` asks `(ra & ~1) % 4 = 0`; Rocq asks `returnAddress mod 4 = 0`
   (`RlpDecodeItem.v:89`), and pins it through `decodeItemDomainAt`. This weakens `Pre`.
5. Registers: `Returns` gives `pc`, `sp`, `x8`, `x9`, `x18`-`x27`. Rocq also returns `x1`
   unchanged and leaves `x5`-`x7`, `x17`, `x28`-`x31` untouched
   (`DecodeItemCompositional.v:17-54`); `Post` does not state those.
6. The result: `successResult40` states the pointer word as the integer
   `inputPointer + headerLength`; `successByte` stores it modulo `2^64`. They agree because
   `Pre` keeps the input inside a readable interval and `headerLength ≤ length` on success.
   The payload length is below `2^64` (at most 8 big-endian bytes), so `BitVec.ofNat` loses
   nothing; the consumed word is `(header + payload) mod 2^64` in both.
7. `C1BResult`'s other conjuncts are not restated: `inputAddressFits` follows from `Pre`, and
   the `noWrapConsumed ∨ binaryWrapCase` disjunction holds for any natural header and payload.
   The Sail half of `DecodeMeaningModuloKnownBugs` (`RlpDecodeItemContract.v:105-109`) is
   S6 (`ZesuExec/Compliance/F2.lean`), not part of `Post`.
8. Ownership: separation logic becomes `SameOutside` of outcome ∪ frame, so the input and all
   other memory are unchanged; `before`/`input` are universally quantified in `Post` instead of
   being existentials of the precondition.

## Shared machine-level definitions

- `memcpy`: `ziskMemcpy` (`ZesuExec/Service.lean`) transcribes `ziskMemcpyMemory`
  (`ZiskRuntime.v:85`, staged count store, then copy from the staged memory) and
  `ziskMemcpyCallDomain` (`ZiskMemcpyPremise.v`). Difference: the source range must be present
  *readable* memory (rodata, input or RAM), as the plan states, where `ziskMemcpyCallDomain`
  requires writable RAM for the source; the destination must be present RAM. `memcpy_spec`
  (`Logic.lean`): `Spec img 0x800e06c0 3 MemcpyPre MemcpyPost` with `MemcpyPost m m' :=
  ziskMemcpy m = some m'`.
- `AllocContract` (`Fn/Alloc/Contract.lean`; until S13 `AllocAssumptions` in `Fn/Assumed.lean`, an
  assumed hypothesis; since S13 a proved instance, § S13) transcribes `altFlAllocCallSpec` (`AltFlAllocPremises.v:230`)
  and `altFlFreeCallSpec` (`:263`) without separation logic. `altFlHeap` (`:115`) becomes the
  abstract `Heap L m` over live blocks `L`; the memory it owns (state object, heap words, free
  lists, bump region) becomes the abstract `Priv L`, disjoint from live blocks (`priv_not_live`),
  and `Heap L` survives any change outside `Priv L` that keeps the live blocks present
  (`heap_frame`; every run keeps present bytes present, `heap_frame'`). Until S5-fix the presence
  premise was missing, which made the structure force every live block to be empty
  (S1StaticMap's `heap_blocks_empty`): `alloc`'s non-null answer was unsatisfiable and F1/F4/F5
  were vacuous for a real allocator. `Test/AllocModel.lean` now builds an instance with a
  non-empty live block (`heap_nonempty`). Each caller states that its
  own regions avoid `Priv L` (the separation the Rocq `∗` gave). `alloc`: null keeps `Heap L`; a
  block `p` gives `Heap (L ++ [(p, bytes)])`, the block present, in RAM, carved from `Priv L`, and
  `Priv` shrinks. `free`: `Heap (L.erase (p, bytes))`, `Priv` grows by at most the block.
  Differences: the block-alignment fact (`altFlBlockAlignment`) and the slack token are not
  stated (no proof needs them); `alloc` and `free` are bounded by 53 and 42 instructions (the
  plan's figures); requests are `0 < bytes < 2^63` as in `altFlAllocDomain` (`:227`) and
  `altFlFreeDomain` (`:260`), and `log2Align ≤ 4` (S7 trust-base change below; zesislar has 3).
  `remap` is not assumed: it is F0.
  **Trust-base change (S7, approved by the user via the coordinator): `log2Align ≤ 3` → `≤ 4`**
  in `alloc_spec` (`a2`) and `free_spec` (`a3`). It diverges from zesislar's
  `altFlMaxLog2Alignment := 3` (`AltFlAllocPremises.v:35`), which the Rocq premises keep. Reason:
  DTF's `txAuthList` buffer of 16-byte aligned `AuthorizationTuple`s calls `alloc`/`free` with 4
  (§ DTF point 7). Evidence that `alt_fl_alloc` handles alignment 16: the source
  (zesislar's `_build/p0c-zesu-source/src/zkvm/alt_fl_alloc.zig`, the linked `zesu.o`) takes the size class
  `max(sizeClassOfBytes len, log2_align - 3)` in both `alloc` and `free` (so `free` recomputes
  `alloc`'s class), a fresh block of class `k` is bump-allocated at alignment
  `max(2^log2_align, 2^(k+3))`, and an oversized request is bump-allocated at `2^log2_align`; the
  ELF agrees (`llvm-objdump -d -M no-aliases`, `build/stock-zisk/zesu-zisk.elf`):
  `alt_fl_alloc.alloc` `0x80042494` masks `a2 & 0x3f`, computes the byte class, then
  `a4 = a2 - 3`, `class = a4` when `a4 ≥ class` (`0x800424bc..0x8004267c`), takes the
  alignment-free path only when `a2 ≤ 3` (`0x80042684`), and the fresh path
  (`0x80042724..0x8004275c`) aligns the heap position to `max(8 << class, 1 << a2)`;
  `alt_fl_alloc.free` `0x80041f38` computes the same class from `a3` (`0x80041f50..0x80042130`)
  before pushing onto `free_lists[class]`. The path with `log2Align = 4` is no longer than with
  `≤ 3` (two instructions instead of three after the class), so the bounds 53 and 42 stand. No
  proof used the old bound beyond restating it: F1, F4, F5 and TX pass 0 or 3, DTF's generated
  `allocArgs` check now admits a literal `≤ 4`; `Test/AllocModel.lean` is unchanged (its
  `alloc_spec`/`free_spec` hold vacuously) and still builds a non-empty instance.
  Assumption-interface change (S6, TX): a fixed set `Arena` (the allocator's state object and
  heap area) with `arena_split`: under any `Heap L m`, `Arena a ↔ Priv L a ∨ InLive L a`. For
  `alt_fl_alloc` this is what `Priv` means (the allocator's memory not handed out as a live
  block of `L`: state object, heap words, free lists, bump region), and `alloc_spec`/`free_spec`
  move bytes between the two halves only. TX needs it because F1, F4 and F5 name only the new
  list in their `Post` (`Heap (L.erase old ++ [new])`): with `arena_split` a block live after
  the call lies in `Priv g.L` or is a block of `g.L`, so `Priv` of the new list stays inside
  `Priv g.L`, the caller's ranges (outside `Priv g.L`) stay apart from new blocks, and TX's
  writes into its blocks fall inside the `Post` frame `Priv g.L`. Without it these facts are
  not derivable. Since S13 `Alloc.contract` constructs the structure (§ S13).
  Fixed arena (evidence): `alt_fl_alloc.zig` (zesislar `_build/p0c-zesu-source/src/zkvm/`) has
  no refill path: `sysAllocAligned` bumps `ZKVM_HEAP_POS` up to `ZKVM_HEAP_TOP` and returns null
  beyond it, `free` pushes blocks on `free_lists` (oversized blocks are leaked, not returned), and
  nothing writes `ZKVM_HEAP_TOP`. A scan of every `auipc`-relative access in
  `zesu-zisk.elf` finds 24 sites addressing `ZKVM_HEAP_TOP` (`0xa0d34528`), all loads; the
  stores go to `ZKVM_HEAP_POS` only. So `Arena` = `alt_fl_alloc.state`/`free_lists`
  (`0xa0534000..`), the two heap words and `[heap base, ZKVM_HEAP_TOP)` is the same set in every
  state; blocks on the free lists and live blocks lie in it. (Other functions inline the same
  bump path on `ZKVM_HEAP_POS`; they stay inside the same arena.)
  Consistency (model sketch): `Arena` as above; `Priv L a := Arena a ∧ ¬ InLive L a`;
  `Heap L m` := the blocks of `L` are pairwise disjoint, inside `Arena` and RAM and present, and
  `m` holds a well-formed `altFlHeapAt` state whose words, free chains and bump region lie in
  `Priv L`. Then `priv_not_live` and `arena_split` hold by definition and `alloc`/`free` keep
  the model. Caveat found while checking this (not caused by the new field): `heap_frame`
  (any `m'` agreeing with `m` on `Priv L` keeps `Heap L`) together with `live_ok`'s
  `Present m' b` forces every live block to be empty (`m'` := `m` with a live byte made absent;
  proved in Lean, scratch `heap_blocks_empty`), so `alloc_spec`'s non-null branch is
  unsatisfiable and the sketch above does not satisfy `heap_frame` as stated; reported to Main.
- Every `Pre` adds `RodataLoaded zesuImage m`, `StackOk m n` (16-aligned `sp`, `n` present RAM
  bytes below it) and `RetAligned m` (`x1 & ~1` is a multiple of 4: the machine faults on a
  misaligned `jalr` target). Every `Post` has `Returns m m'` (pc = `x1 & ~1`, `sp`, `s0`–`s11`
  restored) and a `SameOutside` frame. `zisk_input_end`/`zisk_free_input` are not modelled (the
  plan's machine has no such registers).
- Memory accesses (S5 probe 3): `Machine.load`/`Machine.store` accept any address whose `n` bytes
  lie in one permitted interval (rodata, input or RAM for loads, RAM for stores) and are present;
  natural alignment is no longer required. This matches the profile's Sail model
  (`plat_misaligned_access.load_store = none`: `vmem_read_addr`/`vmem_write_addr` split a
  misaligned access into aligned pieces) and ZisK. Every `Pre`/`Post` above that mentions
  `Machine.load` reads it with this meaning; their text is unchanged. The `Pre` alignment
  conjuncts that only served the old `load` (F2's `out % 8`, TX difference 1) remain and are now
  stronger than needed.

## F0 `alt_fl_alloc.remap` (`Fn/F0/Spec.lean`)

Not in zesislar (warm-up; replaces `altFlRemapCallSpec`, `AltFlAllocPremises.v:251`).
- `Pre m := RodataLoaded ∧ StackOk m 16 ∧ RetAligned m`.
- `Post m m' := Returns m m' ∧ m'.reg 10 = 0 ∧ SameOutside (InRange (sp - 16) 16) m m'`.
- `f0_spec : Spec zesuImage 0x8004218c 9 Pre Post`. Stronger than `altFlRemapCallSpec`, which
  only states the null result: F0 also bounds the frame.
- Non-vacuity: concrete `witness` machine.

## F1 `ensureTotalCapacity` (`Fn/F1/Spec.lean`)

- `Pre A L items m` transcribes `keysEnsureCapacityDomain` (`KeysEnsureCapacityContract.v:53`)
  with the owned resources of `keysEnsureCapacityEntry` (`:99`): header at `a0` read through
  three 8-byte loads (`arrayListHeaderBytes`, `ArrayListContract.v:47`); `arrayListWellFormed`
  (`:56`) with element 32 bytes; the items `BytesAt m p items` and, for capacity > 0, the buffer
  as a live block `(p, capacity·32) ∈ L` (`arrayListBuffer`, `:66`); the allocator object
  `{ctx, alt_fl_alloc.vtable}` (`altFlAllocatorObject`); request `< 2^32`
  (`keysEnsureCapacityMaxRequest`, `:28`); the 8 scratch bytes present; `A.Heap L m`; 128 stack
  bytes (`keysEnsureCapacityStackBytes`, `:25`). The `∗` separations become explicit `Apart`
  facts and "avoids `Priv L`".
- `Post A L items m m'` transcribes `keysEnsureCapacityAllows` (`:69`) and
  `keysEnsureCapacityScratchAfter` (`:88`): request ≤ capacity → code 0, header unchanged, heap
  unchanged, scratch unchanged; else code 0 with header `{p', length, grown(req)}`
  (`arrayListGrownCapacity`, `:32`), the items at `p'`, heap
  `(L minus the old buffer) ++ [(p', grown·32)]`, scratch = the copied byte count; or code 2 with
  everything unchanged. Frame: header, 128 stack bytes, scratch, `Priv L`, old buffer.
- `f1_spec (A) (L) (items) : Spec zesuImage 0x800cb40c 197 (Pre A L items) (Post A L items)`.
- `f1_spec_keep (A) (L) (items) : Spec zesuImage 0x800cb40c 197 (Pre A L items) (PostKeep A L items)`
  (new, S6 TX; `Fn/F1/Proof.lean`, `PostKeep` in `Fn/F1/Vc.lean`): `PostKeep := Post ∧ (req ≤
  capacity → BytesAt m' p items)` — on the no-growth branch the items stay at `p` (the early
  return writes only F1's frame and the header). It is `F1.reach` at the entry cut; `f1_spec` is
  derived from it by dropping the conjunct, its statement unchanged. TX's callee family for F1
  (`f1C`) uses `f1_spec_keep`, since the keys stored so far must survive a call that does not grow
  the keys list.
- Differences: the list state is read from memory (no ghost `ArrayListState`); the Rocq
  `arrayListWellFormed` after the call is implied by the stated header and range facts but not
  restated as one predicate; `zisk_input_end` not modelled.
- Non-vacuity: `pre_nonvacuous` — for any `A`, any machine `m0` with `A.Heap [] m0` and an
  allocator memory `Priv []` above `0xa0003000` and away from the scratch word, a machine with
  `Pre A [] [] m` exists (built from `m0` by overriding bytes outside `Priv []`).

## F4 `array_list.Aligned([32]u8,null).toOwnedSlice` (`Fn/F4/Spec.lean`)

Shared statement `ToOwned.Pre eb A L items` / `ToOwned.Post eb A L items empty` in
`Fn/F4/Spec.lean`; F4 instantiates `eb = 32` (`keysElementBytes`, `ArrayListContract.v:21`) and
`empty = 1` (`keysEmptyPointer`, `:23`); allocator calls pass log2 alignment 0 (`:22`). Call shape
as `KeysToOwnedSliceCallSpec2.v` (`keysToOwnedSliceCallArgs` `:17`, `BoundaryDomain` `:34`,
`BoundaryAllows` `:49`, `CallSpecDefinition` `:68`).

- `Pre` transcribes `toOwnedSliceDomain` (`ArrayListContract.v:156`) with the resources of
  `toOwnedSliceEntry` (`:222`): `a0` = 24-byte result, present, 8-aligned, in RAM
  (`toOwnedResultBefore` = its entry bytes); `a1` = header read through three 8-byte loads
  (`arrayListHeaderBytes`, `:47`) with `arrayListWellFormed eb` (`:56`): `n ≤ c`,
  `|items| = n·eb`, `0 < p`, capacity > 0 → buffer in RAM and live block `(p, c·eb) ∈ L`
  (`arrayListBuffer`, `:66`), `BytesAt m p items`; `a2` = allocator object `{ctx,
  alt_fl_alloc.vtable}` (`altFlAllocatorObject`); scratch word present; `A.Heap L m`; 112 stack
  bytes, `sp` 16-aligned (`arrayListStackLayout` `:114`, `arrayListToOwnedSliceStackBytes` `:34`);
  return address valid. The `∗` separations become explicit `Apart` facts (result, header,
  allocator object, stack, scratch, buffer) and "avoids `Priv L`".
- `Post` transcribes `toOwnedSliceAllows` (`:179`), `toOwnedSliceScratchAfter` (`:212`) and
  `toOwnedSliceExit` (`:253`): `Returns`; `SameOutside` of result, header, 112 stack bytes,
  scratch, `Priv L`, old buffer; then
  - length 0: header `{empty, 0, 0}` (`arrayListEmpty emptyPointer`), result
    `ResultImage p 0` (`arrayListResultImage before p 0`, `:122`), heap `L` minus the buffer if
    capacity > 0, scratch unchanged;
  - length > 0, success: `∃ p'`, `0 < p'`, `[p', p' + n·eb)` in RAM holding `items`, header
    `{p, 0, 0}`, result `ResultImage p' n`, heap `(L.erase (p, c·eb)) ++ [(p', n·eb)]`, scratch =
    `word64Bytes (n·eb)`;
  - length > 0, OutOfMemory: header unchanged, result `ErrorImage 2`
    (`arrayListErrorImage before 2`, `:126`), heap `L`, scratch unchanged.
- `f4_spec (A) (L) (items) : Spec zesuImage 0x800d677c 194 (Pre A L items) (Post A L items)`.
  Bound 194 = own 87 + remap (F0) 9 + alloc 53 + memcpy 3 + free 42 (the expected value).
- Differences: the list state is read from memory (no ghost `ArrayListState`/`Outcome`); the
  outcome kind is the disjunct taken, not a field; the two `arrayListWellFormed` of the outcome
  and `capacity = length` of the slice are implied by the stated header/range facts, not restated;
  `ResultImage`/`ErrorImage` state the result through loads (8, 8, 2 bytes) plus "bytes
  `[18,24)` (and `[0,16)` on error) unchanged" instead of a byte list; the allocator context
  bound `0 ≤ ctx < 2^64` is the 8-byte load being present; `zisk_input_end` is not modelled.
- Non-vacuity: `example` in `F4/Proof.lean` from `ToOwned.pre_satisfiable` (`F4/Witness.lean`):
  for any `A`, any `m0` with `A.Heap [] m0` and the image's rodata loaded, and a RAM window
  `[0xa0000000, 0xa0001000)` (containing the scratch word) outside `A.Priv []`, overriding the
  window gives a machine with `Pre A [] [] m` (empty list `{1, 0, 0}`).

## F5 `array_list.Aligned(input.AccessListEntry,null).toOwnedSlice` (`Fn/F5/Spec.lean`)

- `Pre`/`Post` = `ToOwned.Pre 40` / `ToOwned.Post 40 … 8` (`entriesElementBytes` `:24`,
  `entriesEmptyPointer` `:26`; allocator calls pass log2 alignment 3, `:25`), the same
  transcription and differences as F4. Call shape `EntriesToOwnedSliceCallSpec2.v` (`:17`, `:34`,
  `:49`, `:68`); contract model `EntriesToOwnedSliceContract.v:23`.
- `f5_spec (A) (L) (items) : Spec zesuImage 0x800d6554 204 (Pre A L items) (Post A L items)`.
  Bound 204 = own 97 + 9 + 53 + 3 + 42 (the expected value).
- Non-vacuity: `example` in `F5/Proof.lean`, same witness as F4.

## S6 compliance

### F2 (`ZesuExec/Compliance/F2.lean`)

Rocq: `DecodeMeaningModuloKnownBugs` (`RlpDecodeItemContract.v:105-109`), `decodeItemBugApplies`
(`:79-102`), `decodeItemSailResult` (`:72-77`), `relateItem` (`RlpDecodeItemSchema.v:51-62`),
`runRlpDecodeItem` (`ZesuSsz/Compliance/SailRun.v:113-115`), `KnownBug`/`knownBugs`
(`ZesuSsz/Compliance/KnownBugs.v`). Sail function: `Evm.Functions.rlp_decode_item`
(`vendor/evm-sail-lean/Evm/Lib/Rlp/Decoding.lean:171`, EVM-Sail d0e4aabd).

```lean
def sailRun (input : List Byte) (σ : SailRegs) : SailItemResult :=
  ((Evm.Functions.rlp_decode_item (k_source_off := 0) (k_source_len := input.length) {}).run
    (hostOf input)).run σ
theorem sailRun_eq : sailRun input σ = match sailItem input with
  | some (l, off, len) => .ok (⟨len, ⟨off + len, ⟨{}, l⟩⟩⟩, hostOf input) σ
  | none => .error .Exit σ
theorem f2_candidate_agrees (input : List Byte) (σ : SailRegs) :
    SailRelates (sailRun input σ) (decode input) ∨ ∃ bug ∈ knownBugs, bugApplies bug input σ
theorem f2_compliance (m : Machine) (hpc : m.pc.toNat = entry) (hpre : Pre m) :
    Reaches zesuImage bound (Compliant m) m
theorem f2_compliance_sail (h : SailLink.Rel zesuImage m s) (hpc) (hpre : Pre m) :
    SailLink.SailReaches zesuImage bound
      (fun s' => ∃ m', SailLink.Rel zesuImage m' s' ∧ Compliant m m') s
```

Axioms of all three: `propext`, `Classical.choice`, `Quot.sound` (`#guard_msgs` in the file).

| Lean | Rocq | Note |
|---|---|---|
| `hostOf input`, cursor `{} : StatelessInputSliceFields 0 input.length` | `initializedInput bytes`, `decodeItemSailCursor` | Lean's host holds the input as `inputBytes`; any Sail register state `σ` |
| `sailRun` | `runRlpDecodeItem` | no `validInputSlice` bound: the Lean host reads `inputBytes.getD` |
| `SailRelates` | `relateItem` on items | field → `.success is_list (full - content) content`; `Error.Exit` → `.error`; other failures → `False` |
| `sailItem`, `sailHeader` | `rlp_decode_item`, `rlp_ref_hdr` | closed forms, proved equal to the Sail run (`decode_item_eval`, `ref_hdr_eval`) |
| `bugApplies .rlpLongLengthWrap` | `decodeItemBugApplies RlpLongLengthWrap` | candidate success with `2^64 ≤ header + payload` (`binaryWrapCase`) and Sail exits; other classes `False` |
| `encode40` | `encodeResult` | `result40 = encode40 · · · (decode input)` (`result40_eq`) |
| `DecodeMeaningModuloKnownBugs` | same name | `after = result40 …` (`decodeItemAllowsC1B`) and, for every `σ`, `after = encode40 … it` with `SailRelates (sailRun input σ) it`, or a listed bug applies |
| `Compliant m m'` | `decodeItemExitResources` + `DecodeMeaningModuloKnownBugs` | `Post m m'` and, for every `input`/`before` as in `Post`, the outcome bytes satisfy the meaning |

Differences: the meaning is stated over items and the 40 outcome bytes, not over Iris resources;
the wrap clause states the candidate success instead of `candidateResult40 … after` (the first
conjunct of `DecodeMeaningModuloKnownBugs` already fixes `after = result40`). Witnesses:
`wrapWitness` (`decodeItemWrapWitnessInput`) inhabits the wrap class; Sail and the candidate agree
on `[0]`.

## F3

`rlp_decode.nextUint64`, entry `0x800d6274`. Lean: `ZesuExec/Fn/F3/Spec.lean`.

End theorem (`ZesuExec/Fn/F3/Proof.lean`, axioms `propext`, `Classical.choice`, `Quot.sound`,
`#guard_msgs` at the end of the file):

```lean
theorem f3_spec : Spec zesuImage entry bound Pre Post   -- entry = 0x800d6274, bound = 160
```

It uses `F2.f2_spec` for the call to `rlp.decodeItem` (proved, not assumed) and transcribes
`nextUint64CallSpecDefinition` (`NextUint64CallSpec2.v:23-48`), i.e. `nextUint64ContractEntry` /
`nextUint64ContractExit` / `nextUint64ContractAllows` (`NextUint64Contract.v:13-48`).

| Lean | Rocq | Note |
|---|---|---|
| `nextUint64` | `nextUint64RootResult`'s case split (`ParentHeaderRootFacts.v:112-133`) | `none` = the error branches (decode error, list, more than 8 payload bytes); `some (value, consumed)` otherwise |
| `resultByte` | `nextUint64Success16`, `nextUint64Error16` (`ParentHeader.v:73-81`), `nextUint64ByteFold` (`ParentHeader.v:68-71`) | value word = big-endian payload; error = words 0 and 3; see difference 7 |
| `sliceByte` | `nextUint64SliceImage` (`NextUint64BlockEntries.v:67-68`) with `nextRestPointer`/`nextRestLength` | `inputPointer + consumed`, `length - consumed` on success, unchanged on error |
| `Pre` | `nextUint64BoundaryDomain` (`NextUint64BlockEntries.v:28-48`) with `nextUint64EntryLayout` (`ParentHeaderRootFacts.v:59-74`), the owned resources of `nextUint64CallSpecDefinition` (slice words, input bytes, 16 result bytes, 96 + 16 stack bytes) | see differences 1-5 |
| `Post` | `nextUint64ContractExit` (`NextUint64Contract.v:20-40`), `nextUint64RootResult` | see differences 6-9 |
| `bound = 160` | none | 17 + 75 (decodeItem) + 13 + 8 * 5 + 15 |

`Pre m`: `RodataLoaded zesuImage m`; `StackOk m 112` (the 96-byte frame and decodeItem's 16 bytes,
`nextUint64CallStackBytes`, `NextUint64CallData.v:13`); `RetAligned m`; result `a0` and slice
`a1`: 16 bytes each, `writable` (RAM), 8-aligned, present; the input `[inp, inp + len)` with
`inp`, `len` the slice's two words (`wordAt`) is `readable` and present; input, result, slice and
`[sp - 112, sp)` pairwise `Disjoint`.

`Post m m'`: `Returns m m'`; `SameOutside` of result ∪ slice ∪ `[sp - 112, sp)`; for every
`input` with `BytesAt m inp input` and `input.length = len`: each result byte `j < 16` is
`resultByte input old j` and each slice byte is `sliceByte inp len input old j`, `old` the byte
on entry.

Deliberate differences:

1. `zisk_input_end`, `zisk_free_input` and `nextUint64InputEnd` are dropped (plan S5 step 1):
   the input is present, readable memory. `readable` (rodata, input or RAM) is weaker than the
   input-buffer-or-RAM condition the domain inherits from `decodeItemEntryLayout`.
2. The input must be disjoint from the slice; `nextUint64EntryLayout` does not require it. Each
   symbolic region is disjoint from the others.
3. Result and slice are 8-aligned (word accesses fault unaligned in this machine); Rocq asks only
   that they lie in RAM.
4. `RetAligned` (`(ra & ~1) % 4 = 0`) is weaker than `returnAddress mod 4 = 0`.
5. The stack: `StackOk m 112` asks `ramBase + 112 ≤ sp ≤ ramEnd`, `16 ∣ sp` and the 112 bytes
   present; Rocq asks `112 ≤ sp < ramEnd` and `16 ∣ sp`, and owns the bytes (`↦ₘ?`).
6. Registers: `Returns` gives `pc`, `sp`, `s0`-`s11`; Rocq also returns `x1` unchanged.
7. Result padding (bytes 10..15 on success) is unchanged; Rocq leaves it unconstrained (stronger
   `Post`). Bytes 0..15 on error are exactly words 0 and 3, as `nextUint64Error16`.
8. The slice words are stated modulo `2^64`; on success `consumed ≤ length` (header ≤ 9 bytes,
   payload ≤ 8 bytes, `checkedPayload`), so there is no wrap and they equal Rocq's integers.
9. `inputAddressFits` follows from `Pre`; the decodeItem meaning modulo known bugs is used only
   through `F2.decode` (= `candidateDecodeItem`); the Sail half belongs to S6.

### F3 (`ZesuExec/Compliance/F3.lean`)

Rocq has no stand-alone Sail statement for `nextUint64`; `NextUint64Meaning.v` (header comment)
records that `rlp_decode_uint64` agrees one way and that the binary's acceptance of non-canonical
integers is the known bug `RlpUintNonCanonical` (`KnownBugs.v`), whose trigger
(`ParentHeaderBugTriggers.v:148-162`) tests `sailShortUintCanonical`
(`ParentHeaderSailItems.v:49-60`). Sail functions: `rlp_decode_item`, then `rlp_decode_uint64`
(`Decoding.lean:625`) on its field, the cursor advancing by the field's full length, as in
`_rec_decode_parent_header_fields` at fields 17 and 18 (`StatelessInput.lean:893-950`).

```lean
def sailNext (input : List Byte) : Evm.SailM (Nat × Nat)       -- (value, full length)
def sailRun (input : List Byte) (σ : SailRegs) := ((sailNext input).run (hostOf input)).run σ
theorem sailRun_eq : sailRun input σ = match sailItem input with
  | none => .error .Exit σ
  | some (l, off, len) => if l = false ∧ len ≤ 8 ∧ uintCanon input off len = true
      then .ok ((bigEndian ((input.drop off).take len), off + len), hostOf input) σ
      else .error .Exit σ
theorem f3_candidate_agrees (input : List Byte) (σ : SailRegs) :
    SailRelates (sailRun input σ) (nextUint64 input) ∨ ∃ bug ∈ knownBugs, bugApplies bug input σ
theorem f3_compliance (m) (hpc : m.pc.toNat = entry) (hpre : Pre m) :
    Reaches zesuImage bound (Compliant m) m
theorem f3_compliance_sail (h : SailLink.Rel zesuImage m s) (hpc) (hpre : Pre m) :
    SailLink.SailReaches zesuImage bound
      (fun s' => ∃ m', SailLink.Rel zesuImage m' s' ∧ Compliant m m') s
```

Axioms of all three: `propext`, `Classical.choice`, `Quot.sound`.

| Lean | Rocq | Note |
|---|---|---|
| `nextUint64` (`Fn/F3/Spec.lean`) | `nextUint64RootResult` | candidate, reused |
| `SailRelates` | (none) | Sail `(v, c)` with `v < 2^64` ↔ `some (ofNat v, c)`; `Error.Exit` ↔ `none`; other failures `False` |
| `uintCanon xs off len` | `sailShortUintCanonical` | `rlp_item_uint_canonical` for `len ≤ 55`, proved equal (`uint_canonical_short`) |
| `bugApplies .rlpUintNonCanonical` | `uintNonCanonicalb` at one item | `decode = success false h p`, `p ≤ 8`, `uintCanon … h p = false`, Sail exits; other classes `False` |
| `NextUint64MeaningModuloKnownBugs input` | part of `ParentHeaderMeaningModuloKnownBugs` | `∀ σ`, agreement or a listed bug |
| `Compliant m m'` | `nextUint64ContractExit` + meaning | `Post m m'` and the meaning for every `input` read through the slice as in `Post` |

`rlpLongLengthWrap` never excuses an F3 result (`decode_header_le`: a success has header ≤ 9, and
the candidate accepts only payload ≤ 8). `ParentHeaderUintOver8` concerns base fee, which Sail
decodes with `rlp_decode_u256`, not `rlp_decode_uint64`; it is not part of this comparison.

## F6

`rlp_decode.decodeParentHeader`, entry `0x800d5cb8`. Lean: `ZesuExec/Fn/F6/Spec.lean`.

End theorem (`ZesuExec/Fn/F6/Proof.lean`, axioms `propext`, `Classical.choice`, `Quot.sound`,
`#guard_msgs` at the end of the file):

```lean
theorem f6_spec : Spec zesuImage entry 2178 Pre Post   -- entry = 0x800d5cb8
```

It uses `F2.f2_spec` for the 17 calls of `rlp.decodeItem`, `F3.f3_spec` for the 3 calls of
`rlp_decode.nextUint64` (both proved, not assumed) and `memcpy_spec` for the tail call. It
transcribes `parentHeaderContractResources` / `parentHeaderContractModel`
(`ParentHeaderContract.v`): `parentHeaderArgsWellFormed` (`:108-143`), the entry and exit resources
(`:171-260`) and `parentHeaderAllows` (`:52-60`) with the candidate of
`Candidates/ParentHeaderCandidate.v`.

| Lean | Rocq | Note |
|---|---|---|
| `Kind`, `schedule` | `ParentHeaderFieldKind`, `parentHeaderFieldSchedule` (`Candidates/ParentHeaderDomain.v`) | call PCs dropped |
| `fieldWalk` | `parentHeaderFieldWalk` (`ParentHeaderCandidate.v:76-109`) | final outcome only: `none` = `walkMissingField`/`walkRejectField`, `some vals` = `walkAccept vals`; item decoder `F2.decode` (`candidateDecodeItem`) |
| `walk` | `parentHeaderWalk`/`parentHeaderWalkEnd` (`:112-130`) | `none` also for `walkRejectOuter` |
| `headerFits`, `longWidth` | `headerFits`, `longLengthWidth` (`RlpDecodeItem.v:49-65`) | |
| `ResultOK m' res vals` | `parentHeaderResult80` (`ParentHeaderRootFacts.v:20-24`) with `parentHeaderResult72` (`ParentHeader.v:51-62`) of `candidateHeaderOfValues vals` | words at 0, 8, 16; `OptIs` = `optionalWordAt` (tag byte, value word if present) at 24/32, 40/48, 56/64; bytes 72, 73 zero |
| `ErrorOK m' res` | `parentHeaderError80` (`ParentHeaderRootFacts.v:28-30`) | byte 72 = 3, byte 73 = 0 |
| `Pre` | `parentHeaderArgsWellFormed`, `parentHeaderEntryResources` | see differences 1-5 |
| `Post` | `parentHeaderExitResources`, `parentHeaderAllows` (candidate conjunct of `ParentHeaderMeaningModuloKnownBugs`, `ParentHeaderRung2.v:32`) | see differences 6-9 |
| `bound = 2178` | none | longest path, all 19 fields present with 8-byte integers: 423 own steps + 17 · 75 + 3 · 160 |

`Pre m`: `RodataLoaded zesuImage m`; `StackOk m 512` (the 400-byte frame and the 112 callee
bytes); `RetAligned m`; the input `[a1, a1 + a2)` inside `[inputLo, inputHi]` and present; the
result `a0`: 80 bytes, `writable` (RAM), 8-aligned, present; the scratch word at
`Layout.extraParams` present; `Disjoint` result / `[sp - 512, sp)`, scratch / result, scratch /
`[sp - 512, sp)`; `headerFits input` for the input bytes.

`Post m m'`: `Returns m m'`; `SameOutside` of result ∪ `[sp - 512, sp)` ∪ scratch; for the input
bytes, `walk input = none → ErrorOK`, `walk input = some vals → ResultOK vals`.

Differences:

1. `inputPointer + inputLength ≤ zisk_input_end` is not stated: the Lean machine has no
   `zisk_input_end` register.
2. The result is 8-aligned (the Lean machine's stores are naturally aligned); Rocq states none.
3. `returnAddress mod 4 = 0` is `RetAligned` (`(ra & ~1) mod 4 = 0`, weaker); `sp < ramHigh` is
   `sp ≤ ramHi`.
4. The two read-only constants (`0x80114fb8`, `0x801152b0`) are owned through
   `RodataLoaded zesuImage m` (all of the image's rodata) instead of `↦ₘ∗`; every run keeps them
   (`Preserved`).
5. `↦ₘ?` (owned, any value) becomes "present"; the `∗` separations become `Disjoint` facts; the
   input lies below RAM, so it is apart from the stack, the result and the scratch word.
6. `parentHeaderScratchAfter` (unchanged on the direct path, `word64Bytes 80` on the memcpy
   tail) is weakened to "the 8 scratch bytes are in `SameOutside`'s set".
7. On the memcpy tail Rocq also states that the result is the memcpy source; Lean states
   `parentHeaderError80` for both error paths (the direct path writes only the tag at 72).
8. `headerAfterFrame` (400 bytes) and the callee area: in `SameOutside`'s set, any values.
9. `ParentHeaderMeaningModuloKnownBugs`: its domain conjunct is `Pre`, its candidate conjunct is
   `Post`'s result clause; its Sail conjunct belongs to S6 and is not part of `f6_spec`.

Non-vacuity: `example : ∃ m, Pre m` in `Spec.lean` (empty input at `0x40000000`, result at
`0xa0002000`, `sp = 0xa0001800`).

### F6 (`ZesuExec/Compliance/F6.lean`)

Rocq: `ParentHeaderMeaningModuloKnownBugs` (`ParentHeaderRung2.v:32`), `parentHeaderSailAgrees`,
`sailParentHeaderRun`, `ParentHeaderSharedFields` (`ProjectionParentHeader.v`),
`parentHeaderBugTrigger` (`ParentHeaderBugTriggers.v`). Sail: `rlp_node_cursor`, then
`decode_parent_header_fields cursor 0 EMPTY_PARENT_HEADER_FIELDS` (`StatelessInput.lean:968`), as
`_rec_index_witness_header_cursor` decodes a header.

```lean
def sailRun (input : List Byte) (σ : SailRegs) := ((parentAction input).run (hostOf input)).run σ
theorem parent_eval (hσ : σ.regs.get? .k_execution_profile = some prof) :
    RunRel (hostOf input) σ (sailRun input σ) (sailParent (profMax prof) (profLimit prof) input)
theorem f6_candidate_agrees (input) (σ) (prof) (hσ : σ.regs.get? .k_execution_profile = some prof) :
    SailRelates (sailRun input σ) (walk input) ∨
      ∃ bug ∈ knownBugs, trig (profMax prof) (profLimit prof) bug input
theorem f6_compliance (m) (hpc) (hpre : Pre m) : Reaches zesuImage 2178 (Compliant m) m
theorem f6_compliance_sail (h : SailLink.Rel zesuImage m s) (hpc) (hpre : Pre m) :
    SailLink.SailReaches zesuImage 2178
      (fun s' => ∃ m', SailLink.Rel zesuImage m' s' ∧ Compliant m m') s
```

Axioms of all three: `propext`, `Classical.choice`, `Quot.sound`.

| Lean | Rocq | Note |
|---|---|---|
| `walk` (`Fn/F6/Spec.lean`) | `candidateParentHeader` | candidate, reused |
| `sailRun`, `parentAction` | `sailParentHeaderRun` | Sail run on the whole input, any `σ` whose `k_execution_profile` is `prof` (Rocq: the default profile) |
| `SailRelates` | `parentHeaderSailAgrees` + `ParentHeaderSharedFields` | both reject (`Error.Exit`), or Sail's base fee / blob gas / excess blob gas (with `have_` flags) = candidate values 3/4/5, all `< 2^64`; other failures `False` |
| `sailParent`, `fieldsSpec`, `stepSpec`, `sailNode` | — | closed forms, proved equal to the Sail run (`parent_eval`) |
| `trig maxB limit` | `parentHeaderBugTrigger` | per class, below |
| `ParentHeaderMeaningModuloKnownBugs input` | Sail conjunct of the same | `∀ σ prof`, agreement or a trigger; domain/result conjuncts are `Pre`/`Post` |

Triggers (`ParentHeaderAgree.lean`); "reached" = a field `(i, bytes left)` the candidate walk
`scan` reaches inside the outer payload:

- `rlpLongLengthWrap`: a reached item's header + payload ≥ `2^64`.
- `parentHeaderMissingRequiredField`: the walk runs out before field 12 (includes `c0`).
- `parentHeaderTrailingBytes`: outer header + payload < input length (as Rocq).
- `parentHeaderSkippedFieldShape`: field 0 or 3 is a list or > 32 bytes.
- `parentHeaderBlobGasUnaligned`: field 17 canonical ≤ 8 bytes, value not a whole number of
  `2^17` blobs or more blobs than `prof`'s maximum.
- `rlpUintNonCanonical`: field 15/17/18 a string ≤ 8 bytes with `uintCanon = false`.
- `parentHeaderUintOver8`: field 15 canonical string of 9..32 bytes.
- `parentHeaderUndecodedFieldRejected`: field 9/10/11, no wrap, list or > 8 bytes.
- `parentHeaderExcessBlobGasAboveLimit`: field 18 canonical ≤ 8 bytes above `prof`'s limit.
- `parentHeaderTrailingItemMalformed`: the walk passes field 18 and the rest is not a sequence of
  items `rlp_decode_item` accepts (`ItemsOK`).

Differences from Rocq: blob and excess triggers are per reached field rather than conditioned on
the candidate's overall success (so they also fire where both reject later); the profile limits
come from `σ` instead of the fixed default; no `2^31` input bound is needed (the Lean host reads
`inputBytes.getD`); `headerFits` is not needed by the agreement.

## TX `rlp_decode.txAccessList` (`Fn/TX/Spec.lean`)

Rocq: `TxAccessListContract.v` (`txAccessListArgsWellFormed`, `txAccessListEntryResources`,
`txAccessListExitResources`, `txAccessListResultImage`, `txAccessListHeapImage`,
`txAccessListReturnedHeap`, `txAccessListAllows`), the reference decoder
`Candidates/AccessListCandidate.v` and the domain of `TxAccessListMeaning.v`.

| Lean | Rocq | note |
|---|---|---|
| `EntryValue`, `Candidate`, `keysWalk`, `entryWalk`, `entriesWalk`, `walk`, `candidate`, `calls` | `AccessListEntryValue`, `AccessListCandidate`, `accessListKeysWalk`, `accessListEntry`, `accessListEntriesWalk`, `accessListWalk`, `candidateAccessList`, `accessListCalls` | same recursion and fuel over `F2.decode` (`candidateDecodeItem`); lengths in `Nat` |
| `HeaderFits`, `Domain` | `headerFits` (`RlpDecodeItem.v:58`), `txAccessListDomain` (`accessListHeadersFit` and the `2^30` Sail source limit) | same |
| `OutcomeClass`, `OutcomeAllowed`, `candidateConsumed` | `TxAccessListOutcomeClass`, `txAccessListOutcomeAllowed`, `accessListCandidateConsumed` | same |
| `EntryImage`, `entryBytes`, `entriesBytes` | `TxAccessListEntryImage`, `txAccessListEntryBytes`, `txAccessListEntriesBytes` | keys pointer as a `Word` |
| `Params` | the logical part of `TxAccessListArgs` | input bytes and the allocator's live blocks `L`; the register and saved values are read from the entry machine |
| `Pre A g` | `txAccessListArgsWellFormed` with the owned resources of `txAccessListEntryResources` | see differences 1-4 |
| `OutcomeImage A g`, `Post A g` | `txAccessListResultImage`, `txAccessListHeapImage`, `txAccessListReturnedHeap`, `txAccessListExitResources`, `txAccessListAllows` | see differences 5-8 |

Differences:
1. `res` and `rest` are 8-aligned (`res.toNat % 8 = 0`, `rest.toNat % 8 = 0`): the machine's
   loads and stores are naturally aligned (as F2's outcome pointer). This strengthens `Pre`.
2. `zisk_input_end` (`txInputEnd`, `txAccessListSysRegs`) is dropped: the machine has no such
   register (as F2). The input lies in the input buffer `[2^30, 2^31)` or in RAM (`InputArea`).
3. Ownership `∗` becomes explicit `Apart` facts (the Rocq `separateRanges` list plus the scratch
   word against every other range) and "avoids `Priv L`" for every owned range (as F1).
4. The vtable cells (`altFlVtable`) are rodata (`RodataLoaded`); the allocator object holds
   `{ctx, 0x801136d8}`; `altFlHeap` is `A.Heap g.L`. Allocation alignment (`log2Align` 0 for keys,
   3 for entries) is not stated: `AllocContract` blocks carry no alignment.
5. The Sail half of `TxAccessListMeaningModuloKnownBugs` (`txAccessListSailAgrees` or a known-bug
   trigger) is not in `Post`; it is the compliance statement's (S6 step 8), as for F2. `Domain`
   (which includes the Sail source limit) stays in `Pre`, as in `txAccessListArgsWellFormed`.
6. The returned heap (`txOwnedSlice`, `altFlBlock`) is `A.Heap L'` with `L'` a permutation of
   `g.L ++ returnedBlocks p entries images` on success, `g.L ++ leaked` on error; slice bytes are
   `BytesAt` facts. The success result's bytes 18..23 are unconstrained (as in Rocq).
7. The frame `txAccessListFrameBase ↦ₘ∗ txAfterFrame` and the callee area are the
   `SameOutside` range `[sp - 704, sp)`; the scratch word is `Present` with any value.
8. Registers: `Returns` (pc = `ra`, `sp` and `s0`–`s11` restored); the caller-saved registers
   are unconstrained, as in `txAccessListExitResources`.
- Non-vacuity: `pre_nonvacuous` — for any `A`, any machine `m0` with `A.Heap [] m0` and an
  allocator memory `Priv []` above `0xa0003000` and away from the scratch word, a machine with
  `Pre A ⟨[0xc0], []⟩ m` exists. The decoder is checked by `decide` on four inputs (empty list,
  byte string, one entry with one key, a 19-byte address).
- `bound := 32 · 2^30 + 424` (new def): the entry cut's budget `32 · len + 424` for an input of at
  most `2^30` bytes (input buffer or RAM, `len_le`).
- `tx_spec (A) (g) : Spec zesuImage 0x80000000 bound (Pre A g) (Post A g)` (`Fn/TX/Proof.lean`,
  from `TX.reach`); `tx_sail` by `sail_reaches` (`Fn/TX/Sail.lean`). Cut design: `OPEN/TX/CUTS.md`.
- Compliance (`ZesuExec/Compliance/TX.lean`): `tx_compliance (A) (g) (m) (hpc) (hpre) :
  Reaches zesuImage bound (Compliant A g m) m` and `tx_compliance_sail`, the `_of` forms
  specialised to `tx_spec`; `Compliant := Post ∧ TxAccessListMeaningModuloKnownBugs g.input`.

## DTF `rlp_decode.decodeTxFields` (`Fn/DTF/Spec.lean`) — draft

No zesislar contract exists. Drafted from zesu `b5483dda` `src/stateless/rlp_decode.zig:308-418`
(`decodeTxFields`) and `:420-588` (`txBytesView`, `txU64`, `txNonce`, `txU128`, `txU256`,
`txAddr`, `txAccessList`, `txHashList`, `txAuthList`), the binary (`OPEN/DTF/BLOCKERS.md`) and the
debug object's layout of `input.Transaction` (0x120 bytes; error code at `+0x120`).
`contract: draft`, `review: unreviewed`.

- Decoder: `body t` / `decode t payload` (one parser per field helper over `F2.decode`; the access
  list is TX's reference decoder `TX.candidate`); the bytes after the last field are not read, as in
  the source. Legacy `v`: EIP-155 / pre-155 split of `v_raw` with the `@intCast`s truncated to 64
  bits.
- `Pre A g`: result 0x128 bytes in RAM; allocator object `{ctx, alt_fl_alloc.vtable}`;
  **`tx_type ≤ 4`** (the binary's jump table has no range check; both callers ensure it); payload in
  the input buffer or RAM with `Domain` (TX's domain on the access list's input, when reached, and
  `Fits`: every item header the decoder can reach fits in 64 bits — point 6);
  scratch word, `A.Heap g.L`, separation and "avoids `Priv`" as for TX. Stack: frame 0x370 plus
  TX's 704.
- `Post A g`: `Returns`; frame (result, stack, scratch, `Priv`); the heap gains `fresh` blocks; and
  either error code 0 with `TxAt` of the decoded transaction (every scalar field, optional tags,
  the `data`, `access_list` (TX's `entriesBytes`), `blob_hashes` and `authorization_list` slices),
  or error code 3.

Open (to settle before review):
1. The error disjunct is allowed on every input: allocation failure (mapped to
   `error.InvalidBlock` by every `catch`) is not narrowed to inputs that reach a non-empty
   allocation, and an error is not tied to `decode = none`. A reviewed `Post` should state
   `decode = none → code 3` and restrict allocation failure (as TX's `OutcomeAllowed`).
2. Bytes of the result not written by the decoded variant (the `gas_priority_fee` / `chain_id` /
   `to` payloads when `null`, padding) are unconstrained.
3. (Settled.) Legacy `v`, checked against the disassembly (`0x80002a88..0x80002b28`): `v_raw`
   is a 4-limb u256 (`s10` low limb); `v_raw < 35` iff the high limbs are zero and the low limb is
   below 35. Otherwise `chain_id = ((v_raw - 35) >> 1) mod 2^64` (bits 1..64 of the difference,
   the borrow into limb 1 included: `srli`/`slli 0x3f`/`or`) and `v = (v_raw - 35) & 1`; below
   35 and from 27, `v = v_raw - 27` with `chain_id = null`; below 27, `v = 0`. This is `legacyV`.
   Snapshot `legacy_v_huge` (`v_raw = 2^70 + 36`) gives `chain_id = 0` (2^69 truncated) and
   `v = 1` on all three engines.
4. Heap shape: the returned slices are not tied to the `fresh` blocks (TX's `returnedBlocks`
   form), and leaked blocks on error are not separated from returned ones.
5. (Settled in S20.) Sail agreement (EVM-Sail `decode_legacy_tx`, `decode_access_list_tx`,
   `decode_fee_market_tx`, `decode_blob_tx`, `decode_set_code_tx` in
   `vendor/evm-sail-lean/Evm/Lib/Rlp/Codecs/Transactions.lean`) and the divergence classes are
   the compliance statement's: § "DTF compliance" below.
6. (Settled; found in S7 step 4 by DTFCursor, change approved by the coordinator.) `Pre` had no
   header-fit domain for the items DTF itself decodes. `decodeItem` accepts an item whose `h + p`
   wraps (`(h + p) mod 2^64 ≤ len`, e.g. a long string header `0xbf` with `p = 2^64 - 1`), and the
   `data` field then calls the allocator with `n = p` (`0x800016e8`: only `n = 0` is tested) and
   `memcpy(block, ptr, p)`; the assumed allocator contract needs `n < 2^63` (`allocPre`), so the 5
   `data` `alloc` call leaves (from `0x800013c8`, `0x80001748`, `0x800018a4`, `0x80001940`,
   `0x800019dc`) could not be proved on such inputs. Likewise a wrapped list item (hash list,
   authorization list, a tuple) would hand `decodeItem` a slice longer than the input.
   **Change:** `Domain t payload` gains the conjunct `Fits t payload` (`Fn/DTF/Spec.lean`), modelled on
   TX's `Domain` and reusing `TX.HeaderFits`: `ItemsFit` — `HeaderFits` of the first
   `fieldCount t` top-level items (9/11/12/14/13 for `t` = 0..4), each reached while the items before
   it decode (`rest` advancing by `TX.itemRest`, as `skip`), and recursively of the items of every
   list item's payload, two levels deep (access-list entries, versioned hashes, authorization tuples,
   a tuple's fields). It over-approximates the calls the reference decoder reaches (it does not stop
   at a failing field check and descends into a list item at any position); `Domain` stays a single
   `Pre` conjunct, so no proof reading `Pre` by index changed. Checked on the 19 DTF snapshots'
   inputs (`test/snapshots/DTF/*.json`, `tx_type` = `a2`, payload = the `a4` bytes at `a3`): a
   scratch file proves `Fits t payload` for all 19 by `decide +kernel` over a `Bool` mirror
   (`itemsB`, `itemsB_iff`); not committed.
7. (Settled; found in S7 step 4 by DTFAuth, trust-base change approved by the user.) The
   `txAuthList` growth and `toOwnedSlice` paths call the allocator with log2 alignment 4
   (`AuthorizationTuple`, 16-byte aligned): `alloc` at `0x800029f8`/`0x80002c54` (`a2 = 4`),
   `free` at `0x80002a58`/`0x80002f04` (`a3 = 4`). The trusted contract (`Fn/Assumed.lean`)
   mirrored `altFlMaxLog2Alignment := 3` and allowed at most 3, so leaves `800029c8_2`,
   `800022e4_1` (alloc) and `80002a38_1`, `80002ee0_1` (free) were false under it; every
   nonempty authorization list reaches them. **Change:** `alloc_spec`/`free_spec` allow
   `log2Align ≤ 4` (§ `AllocContract` above: evidence from the allocator's source and
   disassembly that alignment 16 is handled; diverges from zesislar).
- Non-vacuity: not yet stated; `decide` checks the decoder on four inputs.

### DTF compliance (`ZesuExec/Compliance/DTF*.lean`, S20)

No zesislar meaning or bug list exists for this function; the meaning, the comparison and the
divergence classes below are new and unreviewed. `KnownBugs.lean` is unchanged: the classes are a
separate type `DtfBug` (`DTFAgree.lean`), with TX's three access-list classes as `.tx b`.

- Sail side (`DTFSail.lean`, `DTFEval.lean`): `sailDecode t limit payload` is a closed form of
  `decode_*_tx` on a cursor over the whole stateless input; `legacy_eval` … `set_code_eval` prove
  each Sail run relates to it (`SailRelates`) for every `raw`, `pk`, `sender`, `σ` when
  `payload.length ≤ 2^30`. The signing hash (`tx_signing_hash`) is not evaluated: it keeps the
  input and never exits with `Exit` (`tame_signing`); its other failures (unset scratch register,
  failed encoder assertion) relate to any candidate outcome.
- Compared fields (`Agree`): type, nonce, gas limit, `to` (`null` iff Sail's `is_create`; a
  20-byte address is Sail's recipient word), value, the calldata bytes, the access list's address
  and slot counts, gas price (`max_fee`), priority fee (missing = gas price, as Sail stores it),
  blob fee, blob-hash count, authorization count, `r`, `s`; `v` and chain id: typed envelopes
  compare both directly, legacy compares `legacyV` of Sail's raw `v` with the binary's
  `(chain_id, v)`. Not compared: the hash values, the authorization tuples' contents, the access
  list's bytes (TX compares counts), Sail's `encoded`/signing-hash/sender fields.
- Meaning: `DtfMeaningModuloKnownBugs t payload := ∀ limit raw pk sender σ, TxRelates payload
  (sailRun t limit raw pk sender payload σ).2 (Fn.DTF.decode t payload) ∨ ∃ bug ∈ dtfBugs,
  bugTrigger t limit payload bug`. The blob limit is quantified: the binary has none.
- End theorems: `decode_rel` (pure agreement), `dtf_candidate_agrees`, `dtf_compliance_of`,
  `dtf_compliance_sail_of`, `dtf_compliance`, `dtf_compliance_sail` (`Compliant := Post ∧
  DtfMeaningModuloKnownBugs (a2) g.payload`), from `dtf_spec`; the `2^30` bound is `len_le`.

Divergence classes: each is a claim that the binary's decoder differs from EVM-Sail's on some
input; each has a witness in `DTF.lean` checked by `decide` (the binary's `decode`, Sail's
`sailDecode`, and exactly that class's trigger), item at the top level unless noted.

| class | binary | Sail | witness |
|---|---|---|---|
| `uintNonCanonical` | an integer field that is a non-canonical string of an accepted length (leading zero byte, or not the short canonical header) is folded | `rlp_decode_uint64`/`rlp_decode_u256` reject | `uintWitness`: nonce `81 00` |
| `nonceOver8` | a nonce longer than 8 bytes clamps to `2^64 - 1` | decodes the 256-bit value (EIP-7702: rejects) | `nonceWitness`: 9-byte nonce |
| `feeOver16` | a gas price or fee longer than 16 bytes clamps to `2^128 - 1` | decodes it (rejects above 32 bytes) | `feeWitness`: 17-byte gas price |
| `toLength` | rejects a recipient of 1–32 bytes other than 20 | decodes it as a word | `toWitness`: 19-byte `to` |
| `dataList` | rejects a list in the data field | `tx_input_span` takes its content | `dataWitness`: data `c0` |
| `vOver8` | rejects a typed `v` of 9–32 bytes | decodes it as a word | `vWitness`: type 1, 9-byte `v` |
| `blobHashHeader` | accepts a 32-byte blob hash whose header is not the single byte `a0` | rejects | `blobHeaderWitness`: header `b8 20` |
| `blobHashVersion` | accepts a blob hash whose version byte is not `01` | rejects | `blobVersionWitness`: version `02` |
| `blobCountAboveLimit` | no limit on blob hashes | rejects more than `blob_limit` | `blobCountWitness`: one hash, limit 0 |
| `authTupleFields` | rejects a tuple whose fields fail `txAuthList`'s checks | only checks each tuple is a list | `authWitness`: empty tuple `c0` |
| `trailingBytes` | never reads bytes after the last field | `rlp_cursor_expect_end` rejects | `trailingWitness`: a tenth item |
| `.tx accessListAddressLength` / `KeyLength` / `EntryTrailingBytes` | TX's classes inside the access list | — | `alAddressWitness`, `alKeyWitness`, `alTrailingWitness` (TX's witnesses in a type-1 envelope) |

## S13 allocator contracts (draft, unreviewed)

- `Alloc.AllocPre/AllocPost` (`Fn/Alloc/Spec.lean`): the former `AllocAssumptions.alloc_spec`,
  over the concrete free-list invariant `Alloc.Heap`/`Alloc.Priv` (`Fn/Alloc/Inv.lean`), proved:
  `Alloc.AllocF.allocf_spec` (bound 53) and `allocf_sail`.
- `Alloc.FreePre/FreePost`: the former `free_spec`, proved: `Alloc.FreeF.freef_spec` (bound 42),
  `freef_sail`. **Strengthening of `free`'s precondition** (the contract callers rely on):
  (a) `log2_align ≤ 3 ∨ 8 < len`: a block of at most 8 bytes allocated below alignment 16 is 8
  bytes long, and freeing it at alignment 16 would push it on class 1 (16 bytes); (b) the
  callee's 16-byte frame avoids the freed block (`free` writes the block's first word while the
  frame holds the saved `ra`/`s0`). Every caller discharges both at its free site: F1 (`a3 = 0`;
  the old buffer is apart from F1's stack, `Entry.dbuf`), F4/F5 (`a3 = 0`/`3`; `Entry.dbuf`), TX
  (`a3 = 3`; the entries block is in the entry `Priv`, the frame is TX's stack), DTF (`a3 = 4`
  with `0x90·n > 8` bytes; the block is one of DTF's, in the entry `Priv`).
- **Rename and re-point:** `AllocAssumptions` → `AllocContract` (fields unchanged but
  `free_spec`, whose `Pre` is `FreePre`'s shape). `Alloc.contract : AllocContract zesuImage` is
  proved: every field is a theorem of `Inv.lean` or an end theorem above. The end theorems drop
  the allocator binder `A` and use `Alloc.contract`: `F1.f1_spec`, `f1_sail`, `F4.f4_spec`,
  `f4_sail`, `F5.f5_spec`, `f5_sail`, `TX.tx_spec`, `tx_sail`, `Compliance.TX.tx_compliance`,
  `tx_compliance_sail` (their `Pre`/`Post` are the old ones at `A := Alloc.contract`; removing a
  hypothesis, programme rule 7). The proofs stay generic: `F1.f1_spec_keep`, `F4.f4_spec_of`,
  `F5.f5_spec_of`, `TX.tx_spec_of` take any `AllocContract` (TX and DTF call them with their
  `σ.A`). `pre_nonvacuous` of F1, F4, F5 and TX is now a concrete machine over the start-up
  state `Alloc.initM` (`initRoM` with rodata) for `Alloc.contract`; the generic forms are
  `F1.pre_of_heap`, `TX.pre_of_heap`, `ToOwned.pre_satisfiable`.
- Names: the end theorems of `alloc`, `free`, `scratch_arena.free`/`remap` sit in their plans'
  namespaces, named after the plan (`AllocF.allocf_spec`, `FreeF.freef_spec`, `FS.fs_spec`,
  `RS.rs_spec`), where `zesu-status` looks for the end theorem and its `pre_nonvacuous` /
  `post_snapshot`. Formerly `Alloc.alloc_spec`, `Alloc.free_spec`, `Scratch.free_spec`,
  `Scratch.remap_spec`; statements unchanged.
- Contract rule: `AllocF.pre_nonvacuous` (`initM` meets `AllocPre []`), `FreeF.pre_nonvacuous`
  (`freeM`: one live 24-byte block below a bumped `HEAP_POS`). `AllocF.post_snapshot`,
  `FreeF.post_snapshot`: `allocOk`/`freeOk` (`Fn/Alloc/Snap.lean`) by `decide` on 10 and 6
  Unicorn snapshots (`tools/snap.py --fn Alloc|Free`, inputs `tools/snap_inputs/alloc.json`,
  `free.json`; Lean data by `tools/snap_alloc.py`). The check is `Pre` and `Post` on the
  snapshot's values: numeric `Pre`, `Heap L` at entry (decoded from the head cells, the bump
  words and the chains), `Returns`, every changed byte in `Priv L` (or the freed block) or the
  frame, and `Heap` at exit with the new live list; `Present` is not tested (the snapshot lists
  only touched pages). `zesu-difftest --fn Alloc|Free` prints `agree` on all 16.
- `scratch_arena` (`Fn/Scratch/Spec.lean`, draft from `src/stateless/executor/scratch_arena.zig`):
  `FreePre/FreePost`, `RemapPre/RemapPost` act on the newest chunk's header only (`used` at 16,
  `cap` at 8 of the chunk `ctx.chunks`); proved `FS.fs_spec` (bound 16), `RS.rs_spec` (22).

## S16 rotate: `mem.rotate__anon_8330` (`0x8006464c`), `__anon_10572` (`0x8007cc68`), `__anon_12629` (`0x800a8f30`) — draft, unreviewed

New contract, no zesislar counterpart. Drafted from `std/mem.zig` (`rotate` = three `reverse`s;
`reverse` swaps `i` and `L-1-i` for `i < L/2`) and the binary. Stated once over the element size
(`ZesuExec/Fn/Rotate/Spec.lean`, `Rotate.Cfg`: entry, `E`, frame size, saved slots, kept
registers); copy 8330 is `C8330.cfg` (`E = 48`, 32-byte frame saving `s1`, `s0`, `ra`), copies
10572 and 12629 are `C10572.cfg` and `C12629.cfg` (`E = 104` and `E = 64`, 16-byte frame saving
`s0`, `ra`). Per copy `Cn`:

- `Pre cfg m`: rodata loaded; `StackOk` for the frame; `RetAligned`; `amount ≤ len` (Zig's slice
  bound `items[0..amount]`, a safety check the release build omits); the `E·len` slice bytes are
  writable RAM and present; slice and frame disjoint.
- `Post cfg m m'`: `Returns`; memory changed only in the slice and the frame; for `e < len`,
  `o < E`, byte `o` of element `e` at the return is byte `o` of entry element `(e + amount) % len`.
- End theorems `Cn.rn_spec : Spec zesuImage entry (2^32 + 40) (Pre cfg) (Post cfg)` and
  `rn_sail`. The bound is a constant over-approximation valid for `E·len ≤ 2^29` (RAM); the
  per-cut budgets are exact functions of `len` and `amount`.
- Non-vacuity: `Cn.pre_nonvacuous` (the machine `Rotate.witness cfg 2 1`).
- Snapshot: `Cn.post_snapshot` checks `Post` (`Rotate.SnapOk`) by kernel `decide` on the nine
  Unicorn snapshots `test/snapshots/Rn` (lengths 0–8, amounts 0..len), made by
  `tools/snap.py --fn Rn` from `tools/snap_inputs/rotate.json` and rendered by
  `tools/snap_post.py`.

## S16 merge: `sort.block.mergeInPlace__anon_7964` (`0x8004f388`), `__anon_11564` (`0x80098ddc`) — draft, unreviewed

New contract, no zesislar counterpart, level `model`. Drafted from `std/sort/block.zig`
(`mergeInPlace`: `binaryFirst` into B, `mem.rotate`, `binaryLast` into the new A, repeat; Zig
0.16) and the binary. Stated once (`ZesuExec/Fn/MergeInPlace/Spec.lean`, `MergeInPlace.Cfg`:
entry, frame, saved slots, kept registers, the element order as a key `key m x`, an extra
precondition `pre`). Elements are 32 bytes; copy 7964 orders them by `std.mem.lessThan(u8)` on
the element itself (`key = id`, `[32]u8`), copy 11564 by `std.mem.lessThan(u8)` on the byte
slice `(ptr, len)` in the element's first 16 bytes (`key m x` = the bytes it points to in the
entry machine; `pre`: those strings present, readable, disjoint from the items and the frame).

- **The model** (`Fn/MergeInPlace/Model.lean`): `lexLt` (Zig's byte-lexicographic order, a
  proper prefix is less), `Sorted key` (pairwise not-above), `MergeOf key xs ys zs` := `zs` is a
  permutation of `xs ++ ys` and `Sorted key zs`. `map/reviews.json` names
  `ZesuExec.Fn.MergeInPlace.MergeOf` as the model of both functions.
- `Pre cfg m`: rodata loaded; `StackOk`; `RetAligned`; the two `Range`s (`a1`, `a2`; `start`,
  `end` as little-endian `u64`) readable and present; `A.start ≤ A.end = B.start ≤ B.end`;
  `items[0..B.end]` (32-byte elements at `a0`) present writable RAM, disjoint from the frame; the
  ranges disjoint from each other and the frame; both runs `Sorted`; `cfg.pre m`.
- `Post cfg m m'`: `Returns`; memory changed only in `items[A.start..B.end]` and the frame;
  `MergeOf (cfg.key m) items[A] items[B] items'[A.start..B.end]`.
- Snapshot: `Cn.post_snapshot` (`C7964/SnapCheck.lean`, `C11564/SnapCheck.lean`) checks `Post`
  (`MergeInPlace.SnapOk`: return registers, changed bytes in range or frame, `isPerm` of the
  32-byte elements and `lexLt`-sortedness of the keys) by kernel `decide` on ten Unicorn
  snapshots each (`test/snapshots/M7964`, `M11564`; inputs `tools/snap_inputs/merge.json`,
  `merge_slices.json`).

## S14 (services)

- **`next` gains service steps** (`ZesuExec/Service.lean`): when `step` is `none` (a word the
  decoder does not know), `next` takes the registry's service step `svc` (CSR `0x813`, `0x816`,
  `0x805`, `0xf12`; `ZesuExec/Service/*.lean`). Before, such a machine was stuck. Every existing
  theorem still builds unchanged: a run that reached such a word was impossible before, so no
  existing `Reaches` changes meaning; theorems about paths through service sites become provable.
- **`SailReaches` gains a constructor `svc`**: at a service step the service acts on a related
  Sail state (`sailSvc`), like the existing `service` constructor for `memcpy`'s entry. The
  meaning of every `_sail` theorem now includes "with the registry's services", as it already
  included `ziskMemcpy`.
- **`memmove`** (`f_800e06d0`, draft, unreviewed): `memcpy`'s contract (`MemcpyPre`,
  `MemcpyPost`) — the code is `memcpy`'s three instructions, so it inherits its contract exactly.
  `memmove_spec`, `memmove_sail`, `pre_nonvacuous` (`Fn/Memmove/`).
- **`memset`** (`f_800e06f0`, draft, unreviewed, `Fn/Memset/Spec.lean`): `Pre` = return address
  4-aligned and destination empty or present RAM; `Post` = memory is `fillMem a0 a2 (a1 & 0xff)`,
  `pc` = return address, all registers except `t0`, `a1` unchanged. The indirect jump is resolved
  in the proof: target `0x800e0720 + 16 (a1 & 0xff)` (256-entry table, `Fn/Memset/Table.lean`).
  `memset_spec` (bound 10), `memset_sail`, `pre_nonvacuous`.
- **`zkvm_sha256`** (`f_800ea180`, draft, unreviewed, `Fn/Sha256/Spec.lean`; proved after S12b
  added `rev8`): `Pre`: rodata loaded, `0xe0` bytes of present 16-aligned RAM stack below `sp`,
  `ra` aligned, the input `[a0, a0 + a1)` empty or present readable memory, `out = a2` (32 bytes),
  the bump words (`0xa05340b8`, 16 bytes) and the staging word (`Layout.extraParams`, 8 bytes)
  present RAM; frame, `out`, bump words, staging word pairwise disjoint, and a nonempty input
  disjoint from frame, bump words and staging word. `Post`: `Returns`, `a0 = 0`, the 32 bytes at
  `a2` are `Sha256.hash` of the input, the bump words hold `0xa05340c8`, `0xa0d340c8`, memory
  changed only in the frame, `out`, the bump words and the staging word (the tail's register-count
  copy stages there). `sha256_spec n : Spec zesuImage entry (bound n) (Pre ∧ a1 = n) Post`, `bound n =
  200 + 10 ⌊n / 64⌋`; `sha256_sail`, `pre_nonvacuous`. `Sha256.hash` agrees with Python's
  `hashlib` on lengths 0, 3, 55, 56, 64, 200; `hash_eq` restates it in the code's shape (whole
  blocks, then one padding block when `n mod 64 ≤ 55`, else two).
- **Known divergence (closed by the correction below):** `Layout.extraParams` was `0xa0400f00`,
  ZisK stages at `0xa0000f00` (`OPEN/services/extra_params.md`).

## Correction: memcpy staging address

- **Trusted constant changed:** `Layout.extraParams := 0xa0000f00` (was `0xa0400f00`, copied
  from zesislar `ZiskRuntime.v:19`). ZisK `eed62f4d9` stages the count of the register form of
  CSR `0x813` at `EXTRA_PARAMS_ADDR = SYS_ADDR + 0xf00` (`core/src/mem.rs:113,147`); evidence in
  `OPEN/services/extra_params.md`. Every statement that names `Layout.extraParams`
  (`dmaMemcpyMem`, `ziskMemcpy`, `MemcpyPre`/`MemcpyPost`, the scratch clauses of F1, F4, F5, F6,
  TX, DTF, memmove) now means the 8 bytes at `0xa0000f00`; no statement text changed.
- **No Pre gained a hypothesis.** Every `Pre` that runs `memcpy` already states the staging word
  apart from its frame (`Apart (sp - k) k scratch 8` / `Disjoint (scratch, 8) (sp - 512, 512)`)
  and from its other owned ranges, so the new address (bottom of the stack range
  `0xa0000000..0xa0400000`) needs no bound on `sp`; proofs that used the numeric value rebuilt
  unchanged except `F6/Lemmas.lean` (the literal `0xa0000f00` in `hscr`).
- **Witnesses moved** (non-vacuity statements; the old witnesses put their stack or window over
  `0xa0000f00`, violating the stated apartness):
  - F4/F5 `ToOwned.pre_satisfiable`: window `[0xa0400000, 0xa0401000)` → `[0xa0000000,
    0xa0001000)` (it must contain the staging word; hypothesis `hwin` is about the new window),
    list at `0xa0000300`, allocator object `0xa0000400`, result `0xa0000200`, `sp = 0xa0000100`.
  - F6 `example : ∃ m, Pre m`: `sp = 0xa0001000` → `0xa0001800` (stack `[0xa0001600, 0xa0001800)`).
  - TX `pre_nonvacuous`: `sp = 0xa0001000` → `0xa0001800` (stack `[0xa0001540, 0xa0001800)`).
- **Snapshots:** `tools/snap.py` sets the runner's `ZISK_SCRATCH` to `0xa0000f00` after loading
  it; all F1, F2, TX, DTF snapshots re-taken (only the scratch page and the staged bytes moved).
- **Emulator:** `tools/svc_test.py --check 0x813-reg fn-memmove` compares the staging word at
  `0xa0000f00` and the untouched old cell `0xa0400f00` against `ziskemu`.

## Correction: regenerated Sail RISC-V model (S12b)

- **Trusted model changed** (`sail-riscv-lean/`, user-approved 2026-11-28). Old pin: Sail 0.20.1
  compiler unpatched, modules `main;I_insts;M_insts`. New pin (`sail/PROVENANCE.md`): the same
  Sail 0.20.1 with `sail/00-sail-lean-asr.patch` (sha256 `97476ae1…2eefd`, the upstream fix
  rems-project/sail `895028208155`, released in 0.20.2), modules `main;I_insts;M_insts;Zba;Zbb;
  Zbs;Zbkb`; profile config and patches `01`, `02` unchanged.
- **Changed hunks and why:** (1) arithmetic right shift. Sail 0.20.1's `lib/vector.sail` bound
  the builtin `sail_arith_shiftright` to `BitVec.rotateRight` for Lean, so the old model's
  `srai`/`sra`/`sraiw`/`sraw` rotated; the patch binds it to `BitVec.sshiftRight`. (2) The
  Zba/Zbb/Zbs/Zbkb decode and execute clauses, which the old build omitted (8 forms used by the
  binary decoded as illegal).
- **Test showing the bug:** under the old model `decide` proved `srai 1, 1 = 2^63`
  (`OPEN/forms/Srai.lean`, removed with the fix); the regression examples beside `shiftI_srai`
  in `ZesuExec/Sail/RegWrite.lean` now prove `= 0`. The regeneration check
  (`nix build .#zesuSailRiscvLeanRegenerationCheck`) reproduces the committed tree.
- **Definition changed:** `Configured.misa` / `configuredB` also require `misa.B = 1` (the model
  enables Zbb/Zbs only then); statement texts unchanged; the difftest's initial states all set it.
- **Impact:** no existing statement changed; `Sail/Decode.lean` needed `maxRecDepth 8192`; every
  `*_sail` and compliance theorem rebuilt; three-way difftest agrees on all snapshots.

## S15 (recursion)

- **Rule:** `ZesuExec.Vc.vc_sound_rec` (`Vc/SoundRec.lean`, guarded in `Axioms.lean`). `PlanR`
  extends `Plan`; its `leaves i` are the leaves of `cuts[i]` (by index, so several cuts may share
  a pc). Extra call exits: `SelfGoal` (the callee is the plan itself: some cut's assertion for
  parameters chosen by the leaf, its budget at most the remaining budget, and after any run of at
  most that budget ending in `Post`, a cut's assertion at the return address within the rest) and
  `DGoal` (a `CalleeD`, whose budget depends on the caller's parameters). Both give the caller the
  callee's run (`RunsIn`). Proof: the strong induction of `vc_sound`.
- **Model (meaning level `model`):** `Fn/SszRoot/Model.lean`: `zeroHash`, `sparseRoot`,
  `progressiveRootAt` over `List (List Byte)`, `sha2 a b = Sha256.hash (a ++ b)`, from
  `ssz_output.zig:41-166`. `zeroHash_eq_table`: the 26 rodata segments `0x80113728 + 32 i` are
  `zeroHash i` (`decide +kernel`: 25 hashes, ~61 s kernel time).
- **Contracts (draft, unreviewed):** `Fn/SszRoot/Spec.lean`.
  `sparseRoot` (`0x80042c0c`): `SparsePre`: `a3 ≤ 26` (index bound of `ZERO_HASHES`, unchecked
  by the code; `a3` arrives unmasked in recursive calls), `PreN (sparseStack a3)`: rodata loaded,
  `0x120 (a3 + 1) + 0xe0` bytes of present 16-aligned RAM stack below `sp`, `ra` aligned, the
  `32 a2` chunk bytes at `a1` readable and present, the 32 result bytes at `a0`, `zkvm_sha256`'s
  bump words and the staging word present RAM, stack/result/bump/staging/chunks pairwise
  disjoint (the chunk range even when empty). `SparsePost`: `Returns`, the 32 bytes at `a0` are
  `sparseRoot (chunksOf m a1 a2) a3`, memory changed only in stack, result, bump, staging.
  Budget `sparseCost a3 a2`. `progressiveRootAt` (`0x80042b2c`): `ProgPre`: `progFits a2 a3`
  (every `sparseRoot` depth it asks is ≤ 26) and `PreN (progStack a2 a3)`; `ProgPost` with
  `progressiveRootAt`; budget `progCost`. The `zkvm_sha256` calls use `ShaSpec` (`sha256_spec 64`
  of `Fn/Sha256/Proof.lean`), discharged as `Sparse.shaSpec`; no end theorem keeps a hypothesis.
- **State:** proved. `sparseRoot`: plan `Sparse.plan` (30 cuts: entry, after the left call,
  after the right call, after `zkvm_sha256`, 26 cuts at `0x80042cc4` one per `s4 = k`, since the
  executor reads rodata only at literal addresses), 34 leaves; `Sparse.sparseRoot_spec :
  SparseSpec` (`∀ d n`, budget `sparseCost d n`, `Pre` with `depthOf m = d`, `lenOf m = n`),
  `sparseRoot_sail`, `pre_nonvacuous`. `progressiveRootAt`: plan with 4 cuts (entry, after
  `sparseRoot`, after the self-call, after `zkvm_sha256`), 6 leaves; `sparseRoot` a `CalleeD`;
  `Prog.progressiveRootAt_spec : ProgSpec` (budget `progCost n d`), `progressiveRootAt_sail`,
  `pre_nonvacuous`.

## S28-engine-2 (framework: alt cuts)

- **Rule changed:** `ZesuExec.Vc.vc_sound` (`Vc/Sound.lean`, guarded in `Axioms.lean`: propext,
  Classical.choice, Quot.sound). `Cut` has `alt : CutAlt` (instance-implicit, `CutAlt.zero` = `0`
  when omitted; `alt := k` sets it), `Plan` has `leavesAlt : Nat → Nat → List Leaf` (default
  `[]`), and `Plan.leavesOf P c := if c.alt.idx = 0 then P.leaves c.pc else P.leavesAlt c.pc
  c.alt.idx`. `hruns`, `hpos`, `hleaf` state `P.leavesOf c` where they stated `P.leaves c.pc`;
  for a cut with alt `0` the two are definitionally equal, so every existing plan's hypotheses are
  unchanged. `CutOK`, `LeafGoal`, `ExitGoal` unchanged: an exit to a pc may enter any cut listed
  at it (the leaf picks one, as before). Several cuts at one pc, each with its own start state,
  assertion and leaves (e.g. a byte loop whose two pointers alias in one case and are disjoint in
  the other).
- **Items:** alt `k > 0`: `F.cut_<pc>_a<k> : CutOK F.plan F.plan.cuts[i]!`,
  `F.leaf_<pc>_a<k>_<j> : LeafGoal F.plan F.plan.cuts[i]! (F.plan.leavesAlt <pc> <k>)[j]!`, run
  theorem `F.run_<pc>_a<k>`; alt `0` keeps `F.cut_<pc>` / `F.leaf_<pc>_<j>` / `F.run_<pc>`.
  `zesu_plan` refuses two cuts with the same (pc, alt).
- **Not carried:** `vc_soundW` (`PlanW`) states `wleaves c.pc` for every cut, so an alt cut would
  need the alt-0 leaves (no gap, no use); `zesu_planw` refuses alt cuts. `vc_sound_rec` lists
  leaves by cut index already, so the alt plays no part there.

## S28: `transition.BaTracker.computeHash__anon_5051__struct_5392.lessThan` (`0x8007cdbc`) — draft, unreviewed

New contract, no zesislar counterpart, level `model`. Drafted from `transition.zig`
(`BaTracker.computeHash`: `std.mem.sort(bal.EncodeEntry, …, lessThan)` with
`lessThan(_, x, y) = std.mem.lessThan(u8, &x.address, &y.address)`) and the binary: the two
104-byte `bal.EncodeEntry` values are passed by reference (`a0`, `a1`); `address` is the 20 bytes
at offset 80. The comparator of `sort.block.block__anon_10553` (plan S28 step 1).

- `Pre m` (`ZesuExec/Fn/BaLessThan/Spec.lean`): rodata loaded; `StackOk m 208`; `RetAligned`;
  the 20 bytes at `a0 + 80` and at `a1 + 80` present and readable; those two fields disjoint
  from each other and from the 208-byte frame below `sp`. The disjointness of the two fields is
  a restriction: the executor's regions must be disjoint, so a call `lessThan(e, e)` with the same
  element is outside the contract; every caller must show its two arguments are different
  elements (elements are 104 bytes apart) or a frame copy and an element.
- `Post m m'`: `Returns`; memory changed only in the frame; `a0 = 1` if `lexLt` (the model of
  `Fn/MergeInPlace/Model.lean`) holds of the two address fields of the entry machine, else `0`.
  `map/reviews.json` names `ZesuExec.Fn.MergeInPlace.lexLt` as the model.
- **State:** proved. Plan `L5392` (20 cuts: the entry, the start of each byte comparison
  `k = 2 … 19`, the epilogue join `0x8007d15c`; a run from the entry alone does not end, since
  the executor does not know `sltu ∈ {0, 1}` and the paths double per byte), 81 leaves;
  `l5392_spec`, `l5392_sail`, `pre_nonvacuous`. No snapshot test (`post_snapshot`) yet.

## S28: `sort.block.block__anon_10553` (`0x80076ed0`) and its copies — draft, unreviewed

New contract, no zesislar counterpart, level `model` (`Fn/SortBlock/Spec.lean`, one statement over
the copy's `Cfg`: entry, element size `E`, frame size, stack use, saved slots, the order key).
`block(T, items, context, lessThan)` with `a0 = items.ptr`, `a1 = items.len`.

- `Pre m`: rodata loaded; `StackOk m stack`; `RetAligned`; `E · len < 2^32`; the `E · len` item
  bytes present writable RAM, disjoint from the stack; the 8-byte scratch word of the `memcpy`
  service (`Layout.extraParams`, `ScratchOk`) present and disjoint from the items and the stack.
- `Post m m'`: `Returns`; memory changed only in the items, the stack and the scratch word;
  the items a sorted permutation of the entry's (`SortedPerm`, key order `ltBy cfg.key`).
- **Stability** is left out: `block` is stable, but the zesu caller sorts `bal.EncodeEntry`
  values by their 20-byte address and needs only sortedness and the multiset.
- **Change in sitting 6 (S28SortBlockF):** the scratch word was added to `Pre` and to the writable
  set. The merge levels' cache branches copy elements with `memcpy`/`memmove`, and the service
  stages its length in that word (`ziskMemcpyMem`); without it no run through a cache branch can
  meet `Post`. `Common` (every cut) carries the word's presence. Same pattern as F1's contract.
- **Change in sitting 9 (S28SortBlockI, user ruling "Option A"): distinct keys, per copy.** `Cfg`
  gained the flag `keysDistinct` (default `false`); `Pre` gained `keysDistinct = true →
  KeysDistinct` (the entry elements' keys pairwise distinct, `List.Nodup` of the keys). With the
  flag off `Pre` is the contract above, unchanged. The flag is set per copy, in the copy's `Cfg`,
  from that copy's caller:
  - `__anon_10553` (`C10553/Runs.lean`, `keysDistinct := true`): the one caller
    `BaTracker.computeHash` builds `entries` one per key of the hash set `all_addrs`
    (`src/stateless/executor/transition.zig:399`, `var addr_it = all_addrs.keyIterator();`; the
    loop appends at most one entry per address) and sorts them by `address` (`:474`). So the keys
    are distinct by construction; this is an **open obligation on `computeHash`** (`f_80012b64`),
    to be proved from the hash map's key-uniqueness invariant when `computeHash` is proved
    (`map/reviews.json` `obligations`, a trust item of kind `obligation` in the map; metrics
    `trust.obligations_open`). Stability follows: a sorted permutation of distinct keys is unique.
  - **Not in the shared contract:** other `block` callers sort duplicates: the per-address
    `storage_reads` list is sorted and then deduplicated (`transition.zig:432`, "sorted and
    deduplicated"), and the two read sources may overlap and are deduplicated adjacently after the
    sort (`:319`). A copy reusing the flag must justify it from its own caller.
  - The in-place branch's "not enough unique values" fallbacks (the B-subarray buffer search,
    `find_separately`, the largest-buffer arm, `mergeInPlace` when `buffer2` is empty) are closed
    as **infeasible leaves** from `KeysDistinct`, not removed from the plan (GO.md S28 counts them).
  - `__anon_9057` (`0x8006b858`, `main.buildAccessedEntries`, `src/stateless/executor/main.zig`):
    keys `SortEntry.addr`; the entries come from the keys of the hash map `access_log.accounts`
    (`:152`, `std.HashMap(Address, …, AddressContext, 80)`, `evm/context/journal.zig:66`, whose
    `eql` is byte equality, `evm/primitives/main.zig:63`) and of `post_alloc` (`:259`,
    `AutoHashMapUnmanaged`) skipping keys already in `accounts` (`:262`,
    `if (access_log.accounts.contains(address)) continue;`); `sort_buf` has one element per entry
    (`:307`) sorted by `addr` (`:308`). Distinct by construction: the flag is justified for this
    copy too; the obligation falls on `buildAccessedEntries` (inlined in its caller
    `executeBlockStateless`, `:418`).
  - **Sitting 13 (S28Copy2): set for `__anon_9057`.** `C9057/Runs.lean` `cfg`: `E = 24`
    (`SortEntry`, `addr` at offset 4), `fs = 0x3330`, `stack = fs + 448` (the deepest callee:
    `mergeInPlace__anon_9098`'s `0xf0` frame with its comparator's 208 below), key
    `AeLessThan.key`, `keysDistinct := true`. The obligation is recorded on
    `executeBlockStateless` (`f_800308b0`, which inlines `buildAccessedEntries`):
    `map/reviews.json` `obligations`, trust kind `obligation`, open until that function is
    proved. Contract entry `f_8006b858` in `map/reviews.json` (draft, unreviewed, model
    `SortedPerm`).


## S19 entry chain: `_start` (`0x800f5b30`) → `_zisk_main` (`0x800f5b98`) → `root.main` (`0x80041ee0`) — draft, unreviewed

Fixed before the proof (plan S19, "the final theorem's statement, fixed early"); `Fn/Entry/Spec.lean`.

- **Top-level theorem** (`Fn/Entry/Proof.lean`), `root.guestMain` (`0x8003c8d8`, 5,506
  instructions) its one assumed callee:

      theorem Entry.start_spec {Pre : Machine → Prop} {Post : Machine → Machine → Prop} {B : Nat}
          (hG : Spec zesuImage guestMainEntry B Pre Post)
          (hPre : ∀ m0 m, StartPre m0 → GuestCall m0 m → Pre m) :
          Spec zesuImage entry (32 + B) StartPre (fun m0 m' => ∃ m, GuestCall m0 m ∧ Post m m')

  For any contract `hG` of `guestMain` whose precondition holds at the call, the run from ZisK's
  start state reaches a state `guestMain`'s `Post` relates to the call state (`guestMain`'s
  return into `root.main`; what follows is under "Not covered"). `hG` is the one
  assumption (map: `guestMain` `assumed`, `reviews.json`; the single exception to rule 11);
  `zesu-status` reports it as the end theorem's hypothesis with `spec_entries` `[0x8003c8d8]`.
  The chain itself: `Entry.start_call : Spec zesuImage entry 32 StartPre GuestCall` (32
  instructions to `guestMain`'s first instruction). Sail level: `start_sail`, `start_call_sail`.
- **`StartPre m`** = `ZiskBoot m ∧ ZiskRam m ∧ ElfLoaded m`.
  - `ZiskBoot` (S14, unchanged): `marchid` word, `a0 = INPUT_ADDR`, `a1 = OUTPUT_ADDR`.
  - `ZiskRam` (new trusted definition, `Service/Arch.lean`): every byte of
    `[0xa0000000, 0xc0000000)` present. ZisK `eed62f4d9`: the emulator's RAM is one zeroed write
    section (`emulator/src/emu_context.rs:53`, `core/src/mem.rs:279-310`).
  - `ElfLoaded` (new trusted definition, per ELF): on `[0xa0430000, 0xbfff0000)` the bytes are
    `.zesu_heap_vars` (`0xa0d34520`: `ZKVM_HEAP_POS = 0xa0d34530`, `ZKVM_HEAP_TOP = 0xbfff0000`)
    and zero elsewhere (`.bss`, then RAM above the last section). Source: section table and
    `.zesu_heap_vars` contents of the pinned ELF; ZisK copies `SHF_WRITE` sections in RAM,
    `NOBITS` as zeros (`elf_extraction.rs:73-111`, `elf2rom.rs:38-41`).
- **`GuestCall m0 m`:** `pc = 0x8003c8d8`, `ra = 0x80041ef8` (in `root.main`), `sp = 0xa03fffd0`,
  `gp = 0xa0430000`, `s0 = sp + 16`, `s1 = 0x80118678`, `s2`–`s11` of `m0`; `root.main`'s frame
  holds `0x80118678`, `0x800f5bf8`; `_zisk_main`'s frame holds `m0`'s `s2`, `s1`, `s0` and
  `0x800f5b48`; the bump words `ZISK_BUMP_HEAP_POS/TOP` (`0xa05340b8`) hold `0xa05340c8`,
  `0xa0d340c8`; memory differs from `m0` only in the two frames and the bump words; `ZiskRam`;
  and S13's allocator start-up state `Init`.
- **Allocator start-up state:** `Entry.alloc_initM`: under `StartPre m0` and `GuestCall m0 m`,
  every allocator byte (`Arena`) of `m` equals that of S13's non-vacuity machine `Alloc.initM`;
  so `alloc_free_alloc` runs from the state this chain establishes.
- **Image:** `_start`, `_zisk_main`, `root.main` added to `zesuImage` (`tools/gen_image.sh`).
  `Test/Decode.lean` accepts `ecall` and `unimp` as words that do not decode (as `csrrs`).
- **Not covered:** the return path (`root.main`'s tail and `zkvm_log`, blocked by 13 compressed
  instructions; `__cxa_finalize`; the empty `.fini_array` loop; `_start`'s `marchid` test and the
  exit `ecall`, `ziskExit`).

## S30.5: platform layout follows the pinned ZisK (S305Fix, S305Fin; 2026-11-30)

- **Trusted constants changed** (`ZesuExec/Platform.lean`, now the one home of the 12 platform
  constants; `Layout.*`/`Zisk.*` are defined from it). Reason for each: the model followed ZisK
  `eed62f4d9`; the ELF and the pin `fbbc69bc` say otherwise (D1; `REVIEW/platform-audit.md`).
  | Constant | old | new | pinned source |
  |---|---|---|---|
  | `Layout.extraParams` (`extraParamsAddr`) | `0xa0000f00` | `0xa0400f00` | `EXTRA_PARAMS_ADDR`, `mem.rs:161` |
  | `Zisk.sysAddr` (`sysAddr`) | `0xa0000000` | `0xa0400000` | `SYS_ADDR`, `mem.rs:121` |
  | `Zisk.csrAddr` (`csrAddr`) | `0xa0008000` | `0xa0408000` | `CSR_ADDR`, `mem.rs:165` |
  | `Zisk.outputAddr` (`outputAddr`) | `0xa0010000` | `0xa0410000` | `OUTPUT_ADDR`, `mem.rs:125` |
  `Zisk.marchidAddr = csrAddr + 8·0xf12` moves with `csrAddr` (`0xa000f890` → `0xa040f890`). The
  other eight constants (`romAddr`, `ramAddr`, `ramHi`, `inputAddr`, `inputHi`, `initStackTop`,
  `archIdZisk`, `causeExit`) keep their values. Service definitions are re-cited at the pin; none
  changes behaviour.
- **End theorems whose statement hash changed** (`zesu-status`, hashing fixed first, D45; old =
  HEAD `2db7ab71`, new = this commit). No statement text changed: each changed only because a
  constant above unfolds to the new value. The per-constant comparison of both builds (every
  package constant these statements reach, own type and value) finds exactly three changed
  constants, `Layout.extraParams`, `Zisk.csrAddr`, `Zisk.outputAddr`; the `addr% TX` → `plat%
  romAddr` edit (D43) changed none. Reason for every row: moved platform address (the staging
  word, through each contract's `scratch` clause or `ziskMemcpyDomain`; for `_start`, `ZiskBoot`'s
  `a1 = outputAddr` and `marchid` slot).
  | Function | theorem | changed hashes (old → new) | reached through |
  |---|---|---|---|
  | F1 | `F1.f1_spec` | spec `21b33a99…`→`155936b1…`, pre `d83f50b6…`→`a85db1da…`, post `0cae37c6…`→`a7713516…`, cuts `e864561d…`→`36e5f0f8…`, callees `ec30492d…`→`617d0558…` | `F1.Post` |
  | F4 | `F4.f4_spec` | spec `76050aa6…`→`2ed3b240…`, pre `6709fe0d…`→`602f59c9…`, post `a4ab504d…`→`a406777f…` | `ToOwned.scratch` |
  | F5 | `F5.f5_spec` | spec `8bd139be…`→`c91108af…`, pre `50090c71…`→`69c56960…`, post `08b34e84…`→`9f24e300…` | `ToOwned.scratch` |
  | F6 | `F6.f6_spec` | spec `fdfc3b55…`→`979a3302…`, pre `83563256…`→`77b704a5…`, post `d3b1344d…`→`9cbee0ec…`, cuts `603e057b…`→`35643e4a…`, callees `22855f28…`→`3c9f9bed…` | `F6.Pre`, `F6.Post` |
  | `txAccessList` | `TX.tx_spec` | spec `8dca004b…`→`aa175167…`, pre `4734a33d…`→`1965d0ad…`, post `98ca23f3…`→`2bdb97c7…`, cuts `d97ff41a…`→`57dcb37d…`, callees `efe3abd1…`→`89e8096e…` | `TX.scratch` |
  | `decodeTxFields` | `DTF.dtf_spec` | spec `f3e40d90…`→`d34a8caf…`, pre `195fb0ae…`→`64d2fc80…`, post `61c25357…`→`227f5e31…`, cuts `8baa8606…`→`7a61ef6e…`, callees `9a434218…`→`942ebd3b…` | `TX.scratch` |
  | `sort.block.block__anon_10553` | `C10553.b10553_spec` | spec `2a663b3a…`→`df9997e9…`, pre `fad28d0a…`→`df59dfdb…`, post `abddbe3b…`→`8d11026a…`, cuts `7ae143f9…`→`5f7dfcf7…`, callees `bef1c574…`→`a2b3eae2…` | `SortBlock.scratch` |
  | `sort.block.block__anon_9057` | (plan only, no end theorem) | cuts `98de07d5…`→`b505e236…`, callees `a713d6de…`→`0c42b922…` | `SortBlock.scratch` |
  | `memmove` | `Memmove.memmove_spec` | spec `b24a13e4…`→`5bae0c17…`, pre `786a1d09…`→`1671735c…`, post `032c6145…`→`8d8f6c40…` | `MemcpyPre` → `ziskMemcpyDomain` |
  | `zkvm_sha256` | `Sha256.sha256_spec` | spec `71093796…`→`1bf02ba4…`, pre `8d3420f8…`→`a6a97b86…`, post `39625d40…`→`eb82f78e…` | `Sha256.Pre` |
  | `sparseRoot` | `Sparse.sparseRoot_spec` | spec `5b117524…`→`2a256d8c…` | `SszRoot.PreN` |
  | `progressiveRootAt` | `Prog.progressiveRootAt_spec` | spec `aabadca0…`→`e2a738a2…` | `SszRoot.PreN` |
  | `_start` | `Entry.start_spec` | spec `b51a6dd3…`→`929f8fd2…`, pre `84c8409d…`→`df75808c…`, post `1b61acdc…`→`8b935aba…` | `ZiskBoot` (`outputAddr`, `marchidAddr`) |
  44 of the 133 hashes changed; the other 89 (including every hash of the other 19 plans) are
  equal. `#print axioms` of the 133 guarded theorems is byte-identical to HEAD's.
- **Restated (text changed; internal, not end theorems):**
  - `Fn/Sha256/Body.lean` `InNums.ds` and `Fn/Sha256/Tail.lean` `mid_frame_st` (hypothesis
    `hout`), `t_copy` (`have hout`): the staging word's upper bound `plat% ramAddr + 0xf08` (the
    old word's end written relative to RAM) → `plat% extraParamsAddr + 0x8`. Same meaning (the
    8 bytes of the staging word) at the new address.
- **Non-vacuity witnesses moved** (the theorems' statements are unchanged; their witnesses must put
  the staging word where ZisK writes it, D39, D44):
  - F4/F5 `ToOwned.pre_satisfiable`: the window `Win` is `[ramAddr, +0x1000) ∪ [extraParamsAddr,
    +8)` (was the first range only, which held the old word); hypothesis `hwin` (window outside
    `A.Priv []`) now also covers the staging word. New lemma `win_add_scratch`.
  - `SortBlock` `C10553`/`C9057` `pre_nonvacuous`: `wRam` adds `[extraParamsAddr, +8)`; new lemma
    `witness_scratch`.
  - 14 witnesses whose stack/window end `0xa0010000` S31 had named `plat% outputAddr` keep their
    value, now written `plat% ramAddr + 0x10000` (D39).
- **Snapshots:** all 21 Unicorn and 5 emulator sets re-taken with the pin's staging word; the
  re-rendered Lean data changed for DTF, B10553, B9057 and the emulator sets
  (`Memmove`/`Sha256` `SnapData`, `SszRoot` `ProgSnapData`/`SparseSnapData`); every
  `post_snapshot` rebuilt.

## S35: `root.guestMain` contract, the top statement, `_start`'s `hPre` (S35Top; 2026-11-30) — draft, unreviewed

New statements only; no existing statement changes (`start_spec`, `start_call`, `StartPre`,
`GuestCall` as in S19). Level per `OPEN/top/MEANING.md` (decisions D-S35.1 to D-S35.12 in
`DECISIONS.md`).

- **Relation** (`Fn/GuestMain/Model.lean`): `expected P inp` = `failedOutput` (43 zero bytes) when
  `P.decode inp = none`, else `resultBytes (P.requestRoot d.request) (verdict P d) d.chainId
  d.schemaId` (`root ‖ 0x01|0x00 ‖ chain_id u64 LE ‖ schema_id u16 LE`, `ssz_output.zig:471-498`);
  `verdict P d = sailAccepts d.sailInput && P.blockSizeOk d`; `sailAccepts bytes` = EVM-Sail's
  `sail_model_init` then `sail_main`'s body through `verify_stateless_payload` ends in `.ok`, on
  `hostOf bytes` and `main`'s register state (`Evm.lean`). New trusted text: M3 (`resultBytes`,
  `failedOutput`, `leBytes`), `sailVerify`/`sailAccepts` (5 lines over EVM-Sail), the elaborator
  `evm_native_oracle%` that names `Evm.Functions.nativeAccelerateBytes` (private), `Decoded`,
  `Params`.
- **`Params`** (fields, no `axiom`): `decode` (M1, v0.8.4 envelope; `sailInput` the same input in
  EVM-Sail's envelope), `requestRoot` (M2, progressive `hash_tree_root`), `blockSizeOk` (M12,
  EIP-7934), `fits` (M15, resources), `accel` (M4/M5/M6 and precompiles), and the hypothesis
  `oracle : ∀ sel inp a b c, nativeOracle sel inp a b c = accel sel inp a b c`.
  `params_nonempty : Nonempty Params`.
- **Contract** (`Fn/GuestMain/Spec.lean`): `Contract P inp B := Spec zesuImage guestMainEntry B
  (Pre inp) (Post P inp)`.
  - `Pre inp m`: `RodataLoaded`; `ZiskRam`; `marchid = ARCH_ID_ZISK`; `InputAt inp` (M14: length
    word at `INPUT_ADDR + 8`, bytes from `INPUT_ADDR + 16`, inside the input region); `gp`; `sp`
    16-aligned in `[RAM_ADDR, _init_stack_top]`; `RetAligned`; the writable sections as loaded
    (`rwByte`) on `[.bss, __zesu_heap_top)` outside the bump words; the bump words; `Alloc.Init`;
    `IoFresh` (`INPUT_READY`, `OUTPUT_WORD_SLOT`, `OUTPUT_PENDING_LEN` zero).
  - `Post P inp m m'`: `Returns m m' ∧ OkCode m' ∧ Published (expected P inp) m m'`, or
    `¬ P.fits inp` and (`Returns` with a nonzero error code, or `Aborted`: an exit `ecall` with
    `a0 = 1`). `Published out base m'`: the bytes at `OUTPUT_ADDR` are `out ++ [0]`, the rest of
    the 256 published bytes as in `base`.
- **Top statement** (`Top/Statement.lean`, no proof):

      def ZesuCorrect (P : Params) : Prop :=
        ∀ (inp : List Byte) (m : Machine) (s : BinaryFv.RiscV.State),
          Rel zesuImage m s → m.pc.toNat = entry → ZiskStart inp m →
          ∃ B, SailReaches zesuImage B (fun s' => ∃ m', Rel zesuImage m' s' ∧ Outcome P inp m m') s

  `ZiskStart inp m = StartPre m ∧ RodataLoaded zesuImage m ∧ InputAt inp m`; `Outcome` is `Post`
  with the return address fixed to `root.main+0x18` and `Published` relative to the start.
- **Proved** (`Fn/Entry/GuestPre.lean`, axioms `propext`, `Classical.choice`, `Quot.sound`):
  `guest_pre : ZiskStart inp m0 → GuestCall m0 m → GuestMain.Pre inp m` (`start_spec`'s `hPre`
  for the draft); `start_guestMain (hG : Contract P inp B) : Spec zesuImage entry (32 + B)
  (ZiskStart inp) (fun m0 m' => ∃ m, GuestCall m0 m ∧ Post P inp m m')`, its one hypothesis
  `guestMain`'s contract; `zesuCorrect_of_guestMain : (∀ inp, ∃ B, Contract P inp B) →
  ZesuCorrect P`; `ziskStart_nonvacuous` (for every input the region holds) and
  `guest_pre_nonvacuous` (contract rule (a) for the draft).
- **`zesu-status`:** `_start`'s end theorems are now `start_guestMain` and
  `start_guestMain_sail` (`SailReaches` form, via `sail_reaches`) instead of `start_spec` /
  `start_sail` (`Vc/Legacy.lean`; D-S35.12); its hypotheses are `hG` (the contract, written as
  `Spec zesuImage guestMainEntry B (Pre inp) (Post P inp)`) and `P`. `start_spec` and `start_sail`
  are unchanged and still guarded.

## S30.3: backfill (S303Backfill; 2026-11-30)

No statement changes. New theorems (contract rules (a) and (b)), each with a `#guard_msgs`
`#print axioms` entry in `ZesuExec/Axioms.lean`:

- **Non-vacuity** (`theorem pre_nonvacuous : ∃ m, Pre m`, the existing witness of each `Spec.lean`):
  `F0.pre_nonvacuous`, `F2.pre_nonvacuous`, `F3.pre_nonvacuous`, `F6.pre_nonvacuous` (they replace
  the anonymous `example`s of the same statement, D303.2).
- **Snapshot tests** (`post_snapshot : snaps.all snapOk = true`, `decide +kernel`, on
  `test/snapshots/<F>` rendered by `tools/snap_post.py --kind win`): `F0`, `F1`, `F2`, `F3`, `F4`,
  `F5` (`ToOwned.snapOk` with each copy's element size and empty pointer), `F6`, `TX`. Each
  `snapOk` evaluates `Pre`'s numeric clauses and `Post`'s clauses; `Heap`, `L` membership and
  presence are not tested (D303.5). `F6.headerFitsB_iff`, `TX.headerFitsB_iff` tie the tests to
  `headerFits` / `HeaderFits`.

## S34 step 3: `runDispatch` (draft, unreviewed; S34Interp, branch `s34c`)

New draft contract, no end theorem yet. `ZesuExec/Fn/Interp/Spec.lean`: `Pre σ` (frame, `Interpreter`, context, code, stack buffer of 1024 slots and memory buffer in RAM, present, pairwise disjoint; `ctx.interpreter = self`; union tag bit 0 set; `stack.length ≤ 1024`; memory length a multiple of 32 within capacity; allocator `Heap σ.L`); `Post σ m'`: `Returns`, memory changed only in frame ∪ `Interpreter` ∪ stack buffer ∪ memory buffer ∪ `Priv σ.L`, and `∃ F, Steps (absF entry) F ∧ Sim F (absF m')` with the frame halted or a sub-call pending. `Steps` is over `ZStep` (`Fn/Interp/Model.lean`: EVM-Sail's `ADD`, `PUSH1`, `MLOAD` plus Zesu's allocation-failure halt, D50). Draft gaps: the cold handlers' host footprint (M7) is not in `Writes`; other opcodes have no `ZStep` constructor yet.
`instruction_context.expandMemory` (compiled ABI: `a0` = `*Interpreter`, `a1` = new size) draft contract, not yet in Lean: `Pre`: `Heap L`, 256 bytes of stack, `memLen < n`, the buffer a live block of `L` or capacity 0; `Post`: `Returns`, writes only `Priv L` ∪ the stack below `sp` ∪ `gas.remaining` ∪ the `memory` fields ∪ the old buffer; `a0 = 1` → gas reduced by `mem_cost(⌈n/32⌉) − mem_cost(len/32)`, length `32⌈n/32⌉`, old bytes kept and the new ones zero, buffer a live block of the new `L'`; `a0 = 0` → cost above gas (gas unchanged) or allocation failure (gas reduced).

## S34.2: `detectAndRecord` (`BAD`) and four hash-map callees, drafts (S34Irreducible; 2026-11-30)

- New, draft, unreviewed (`map/reviews.json`): `BAD`'s `Pre`/`Post` (`Fn/BaDetect/Spec.lean`,
  machine-only footprint, DECISIONS S34b-2) and `PutKASpec`, `GopCSSpec`, `GopUSpec`, `IdxASpec`
  (`Fn/BaDetect/Contracts.lean`) over the hash-map memory model `Fn/BaDetect/HashMap.lean`
  (Zig 0.16 `HashMapUnmanaged` layout: header `{metadata, size, available}`, block
  `{values, keys, capacity}` 24 bytes before the metadata). The four are fields of `Sig`: every
  `BAD` theorem is `closed-on-assumptions` against them (rule 11).
- Caller obligations recorded on `f_8001e8fc` in `reviews.json`.
- No existing statement changed.

## S34 (compressed forms, `zisk_host.zkvm_abort`)

- **Sail model:** regenerated with `Zca` (`nix/proof.nix`); it decoded every compressed parcel as
  illegal, unlike the ELF and the pinned ZisK (`riscv2zisk_context.rs:319-386`, `decode_16`).
- **`Configured.misa` adds `_get_Misa_C v = 1#1`** (the `F_RVC` fetch and arm gate on
  `currentlyEnabled Ext_Zca`). A precondition added to every Sail-level end theorem through `Rel`;
  `configuredB` checks it.
- **Machine model:** `decodeC` (nine forms), `Machine.execC`, `stepC` (after the service steps in
  `next`); `ziskExit` accepts the exit `ecall` at any 2-aligned `pc` (`Svc.fetchAny`). No existing
  end theorem's statement changes; `next` gains transitions only where it had none.
- **New soundness theorems:** `SailLink.decC_sound`, `SailLink.sail_stepC_sim`; `sail_runsIn`
  covers the compressed steps.
- **Refactor, statements kept:** `sim_of_exec`, `sim_wreg`, `sim_ctl`, `sim_store_of_exec(')`,
  `sim_ld`, `sim_sd` are now specialisations of `sim_of_run`, `sim_wreg_at`, `sim_ctl_at`,
  `sim_store_at(')`, `sim_ld_at`, `sim_sd_at` (execute state `T s q`, any `q`).
- **New contract `Fn/Abort` (draft, unreviewed):** `Pre` = `StackOk m 16`; `Post` = at the exit
  `ecall` (`zisk_host.zkvm_abort+0xe`), `next = none`, `a7 = 93`, `a0 = 1`, memory changed only
  in `[sp-16, sp)`, `ziskExit` = the 256 output bytes. `abort_spec`, `abort_sail`,
  `pre_nonvacuous`, `post_snapshot` (emulator set `fn-zkvm_abort`).
