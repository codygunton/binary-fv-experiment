# `sort.block.block`: proof strategy for the 8 compiled copies (plan S27 step 2)

Tier 2, written before any `sort.block.block` proof. Inputs: `std/sort/block.zig` (Zig 0.16,
`/usr/lib/zig/std/sort/block.zig`), `map/map.json`, `map/varloc/`, the `mergeInPlace` and
`mem.rotate` family libraries, the S26 replay rates and the S27 `__anon_10916` run.

## 1. The copies

| id | copy | instr | cut points | loops | element | comparator | merge step | rotation |
|---|---|---:|---:|---:|---|---|---|---|
| `f_80076ed0` | `__anon_10553` | 5,990 | 465 | 192 | 104 B | called: `computeHash…lessThan` (247 instr) | inlined | `mem.rotate__anon_10572` (closed) |
| `f_8006b858` | `__anon_9057` | 8,773 | 386 | 88 | 32 B? (S28 confirms) | called: `buildAccessedEntries.lt` | `mergeInPlace__anon_9098` (called) | `mem.swap__anon_9080` |
| `f_8005a564` | `__anon_8316` | 10,298 | 607 | 327 | 48 B | inlined | inlined | `mem.rotate__anon_8330` (closed) |
| `f_8009f348` | `__anon_12614` | 9,978 | 456 | 326 | 64 B | inlined | inlined | `mem.rotate__anon_12629` (closed) |
| `f_8004fd6c` | `__anon_8211` | 10,750 | 608 | 327 | 64 B | inlined | inlined | `mem.rotate__anon_12629` (closed) |
| `f_80042f84` | `__anon_7840` | 12,545 | 563 | 219 | 32 B `[32]u8` | inlined (byte loop) | `mergeInPlace__anon_7964` (closed) | `mem.swap__anon_7854` |
| `f_8007d198` | `__anon_10892` | 13,365 | 730 | 84 | 32 B `u256` | inlined (limbs) | `mergeInPlace__anon_10916` (closed, S27) | `mem.swap__anon_10898` |
| `f_8008baec` | `__anon_11541` | 13,500 | 776 | 215 | 32 B slice-keyed | inlined (string loop) | `mergeInPlace__anon_11564` (closed) | `mem.swap__anon_11546` |

Total 4,591 cut points. Element sizes come from the rotate/merge callees each copy uses
(`mem.rotate` copies are 48/64/104 B; the `mergeInPlace` copies are 32 B). Every copy also calls
`memcpy`/`memset` (the 512-element `cache` and buffer extraction); `__anon_10553` also `memmove`.

## 2. Source loops against the control-flow graphs

`block` (WikiSort) has these source loops; the map's loop heads of each copy fall into them in
order (the compiler keeps the source nesting; hoisted searches become inner loops of the
caller's cut):

1. **Short input** (`items.len < 4`): straight-line insertion sort, no loop.
2. **Sorting networks** over groups of 4–8 (`iterator` over ranges, `swap` with `order`): one
   loop; the `switch (range.length())` arms are unrolled networks. In the inlined-comparator
   copies every network comparison is a full comparator expansion — this is where most of their
   instructions are (`__anon_10892`/`__anon_11541`: limb/string comparisons ×19 per network).
3. **Merge levels** (`while (true)` doubling `iterator.length()`):
   - 3a. *Cache branch* (`length < 512`): `mergeInto` of two pairs into `cache` and back, or
     `mergeExternal` through the cache — three element-copy loops and a merge loop each.
   - 3b. *In-place branch*: per level, **buffer extraction** (`findFirstForward`/`Backward`,
     `findLastForward`/`Backward` searches, then `mem.rotate` to pull unique values), **block
     tagging and rolling** (`blockSwap`, the minA search), **local merges** (`mergeInternal` with
     the internal buffer, `mergeExternal` with the cache, or `mergeInPlace` when no buffer), and
     **buffer redistribution** (insertion sort of the buffer, `binaryFirst`/`binaryLast` +
     `mem.rotate` to spread the buffer back).
4. `mergeInPlace`, `rotate`, `swap`, the `find*` and `binary*` searches: inlined or called per
   the table above; `mergeInPlace` is called in four copies and already proved in three of them.

Correspondence on two copies (from `map.json` loop heads and `map/varloc` scopes, read for this
document): in `__anon_10553` the 192 loops split into network/insertion (≈40), cache merges
(≈30), the 3b searches (≈60, each `find*` a loop with a doubling skip), `blockSwap`/roll (≈20),
`mergeInternal` (≈10), redistribution (≈30). In `__anon_9057` (88 loops) the comparator,
`mergeInPlace` and `swap` are calls, so the searches and merges are loops over calls and the
network arms are call sequences; it has fewer loops but 235 call sites. **Differences that
matter for the proof**: (i) comparator called vs inlined (a called comparator is one callee
contract per call site; an inlined one is a per-copy comparison lemma like `ltBy_u256`);
(ii) element size (48/64/104/32) — only address arithmetic and the swap/rotate step lemmas,
already parameterised (`Fn/Rotate` `Cfg.E`); (iii) `mergeInPlace` called vs inlined (called: use
the family contract; inlined: re-prove its loops in the copy, or better cut so the inlined body
is a sub-plan reusing `Fn/MergeInPlace` assertions); (iv) cache use: identical source, the
`cache` is a 512-element frame array whose size depends on the element size (frame layout per
copy, from `Cfg`).

## 3. The model and the top-level postcondition

Reuse `Fn/MergeInPlace/Model.lean`: elements are byte strings, the order is `ltBy key` with the
copy's key (`id`, `u256Key`, `sliceKey`, or the comparator callee's contract read as a key or a
relation). New pure model in `Fn/SortBlock/Model.lean`, parameterised by the element size `E`
and an order `lt : α → α → Bool` that is a strict weak order (stated once as a structure
`StrictWeak lt` with `lexLt`/`ltBy` an instance):

    Post: Returns ∧ SameOutside (items ∪ frame) ∧
          SortedPerm lt (input items) (output items) ∧ Stable lt (input) (output)

`SortedPerm` = `List.Perm` + `Sorted (le of lt)`. Stability is part of `block`'s contract (the
networks track `order`); prove it as a separate conjunct only if a caller needs it (the zesu
callers sort keys with distinct values or are order-insensitive — check in S28 step 2; if no
caller needs it, leave it out of the end theorem and record that in `STATEMENTS.md`).

## 4. Algorithm lemmas (pure Lean, proved once in `Fn/SortBlock/`)

- `network_n_sorts` (n = 4…8): the unrolled network with the `order` tie-break yields a
  sorted permutation of the range (decidable per n over the order type of 8 positions:
  prove over permutations of `Fin n` by `decide` on the network's swap list, then transport).
- `insertion3_sorts`, `insertion2_sorts`: the `len < 4` arms.
- `mergeInto_spec`, `mergeExternal_spec`, `mergeInternal_spec`: two sorted runs ⇒ sorted
  permutation (reuse `Inv`/`inv_first`/`inv_last` of `Fn/MergeInPlace/Model`; the cache and
  internal-buffer variants add a "buffer contents are a permutation of the saved buffer" clause).
- `find{First,Last}{Forward,Backward}_spec`: the doubling-skip searches return the first/last
  position not below/above the value within the range (same `First`/`Last` predicates as
  `binaryFirst`/`binaryLast`, with a skip phase lemma).
- `blockSwap_perm`, `rotate_perm` (exists: `Fn/Rotate` `rot`), `roll_invariant` (the A-block
  tags stay sorted by their first elements).
- `level_spec`: one merge level turns sorted runs of length `L` into sorted runs of length
  `2L`, the whole array a permutation of its input (the WikiSort level invariant; the buffer
  extraction and redistribution steps preserve the multiset and leave the non-buffer runs
  sorted).
- `block_spec`: by induction on the level count, the output is a sorted permutation.

## 5. Cut assertions and configuration

Assertions are stated over source variables of `block` and its inlined callees — `iterator`
(`decimal`, `numerator`, `denominator`, `decimal_step`, `numerator_step`), `A`, `B`, `buffer1`,
`buffer2`, `block_size`, `buffer_size`, `index`, `lastA`, `lastB`, `blockA`, `blockB`,
`firstA`, `indexA`, `minA`, `findA`, `pull[2]`, `cache`, the searches' `curr`/`size`/`index`/
`skip` — plus the abstract array `G` (`Items`) and the level invariant. The machine half of each
cut is generated by `tools/zmap/famconf.py` from `map/varloc/<id>.json` with a `SortBlock`
vocabulary (source variable piece → Lean term), exactly as for `mergeInPlace__anon_10916`:

- S27 measured on `__anon_10916` (16 cuts): 78 table entries generated, 75 kept (3 rejected by
  Lean: a reused slot), 8 of them with a cut-specific term (`size` after `size /= 2`), 63
  written by hand (4 common entry spills of `items.ptr`, which has no DWARF location; the rest
  derived addresses `p + 32·i + 15`, `32·as`, loop end pointers, the comparison result, `B.end`).
  So the table supplies ~54% of the register/slot facts of a copy; the rest are derived
  values. For `block`, coverage at cut points is 63% (`__anon_10553`: 4,386 of 6,952
  in-scope variables located) and 66% (`__anon_9057`).
- To cut the hand share: (a) add `items.ptr`/`items.len` as known spills per copy, found once by
  pattern from the prologue (a `Cfg` field, not per cut); (b) a derived-term vocabulary
  (`&items[x]` ↦ `ptr m + w (E * x)`, biased pointers `+15`/`-16` from the rotate/swap loops'
  step lemmas) so `famconf` emits them from the expression locations DWARF already has
  (`=(t4-a5)` forms) — these are still checked by Lean.

## 6. Which copies share the library

- **Shared `Fn/SortBlock` library with configuration only** (same inlining shape: comparator
  inlined, rotate called, merges inlined): `__anon_8316` (E=48), `__anon_12614` and
  `__anon_8211` (E=64, both call `rotate__anon_12629`; likely two instantiations of one key
  type — check whether their machine code differs beyond addresses; if not, the second is the
  rotate-family case at reuse ≈ 0.05). These need a per-copy comparison lemma (like
  `ltBy_u256`) for the inlined comparator.
- **Shared library, comparator as a callee**: `__anon_10553` (S28 first copy) and
  `__anon_9057` (S28 second copy) — the comparator is a call, so leaves at comparisons consume
  the callee contract instead of a comparison lemma; `__anon_9057` also calls `mergeInPlace`
  and `swap`, which shrinks its proof (the merge loops become single call leaves).
- **Own part needed**: `__anon_7840`, `__anon_10892`, `__anon_11541` — they call the
  `mergeInPlace` copies (closed) but inline byte/limb/string comparisons into ~19×N network
  comparisons each; the network arms are the bulk (12.5–13.5k instructions). Their library use
  is the level/merge/search lemmas; the network leaves need a per-copy comparison lemma
  (`ltBy_u256` exists for `__anon_10892`, `lexLt` byte loop for `__anon_7840`, `sliceKey` for
  `__anon_11541`, all from the `mergeInPlace` copies) and a network-step tactic.

## 7. Cost estimate (measured rates)

Measured: proofs take 3.4–3.5 items per cut point; S26 tier-1 cut lemmas $0.011/item at 95%
hit; S27 `__anon_10916`: 19 of 19 tier-1 items (18 cut lemmas, 1 post leaf) hit at tier 1
(mean 2.4 attempts); every leaf of class `cut`/`budget` (46) is tier 2 by `routing.json`;
tier-2 leaf $0.70 (ledger mean, S26). Fully ledgered proofs: $1.30–$5.68 per cut point.

Per cut point (first copy of a shape): 1 cut lemma at tier 1 ($0.01) + ~2.5 leaves at tier 2
($1.75) ≈ **$1.8**, plus library work. Per later copy of the same shape with configuration:
leaves are textual copies (rotate family, S16: 0.03–0.09 of the first) when the machine shape
matches; otherwise 0.94 (merge family, S16).

| copy | cut points | role | estimate |
|---|---:|---|---:|
| `__anon_10553` | 465 | first copy + `Fn/SortBlock` library (≈$400 library) | $840–$1,250 |
| `__anon_9057` | 386 | second copy, callee shape (merges called) | $200–$700 |
| `__anon_8316` | 607 | first inlined-comparator copy | $1,100 |
| `__anon_12614` | 456 | config of 8316's shape (E=64) | $80–$800 |
| `__anon_8211` | 608 | config (E=64, same rotate) | $40–$1,100 |
| `__anon_7840` | 563 | own network part, byte comparator | $700–$1,000 |
| `__anon_10892` | 730 | own network part, limb comparator | $900–$1,300 |
| `__anon_11541` | 776 | own network part, string comparator | $1,000–$1,400 |
| **total** | 4,591 | | **$4,900–$8,500** |

The range's low end assumes the rotate-family reuse (leaves copied, ≤ 0.1 of the first) for
same-shape copies; the high end the merge-family outcome (0.94). The S28 checkpoint (100 cut
points of `__anon_10553`) replaces the $1.8/cut point assumption with a measured figure.

## 8. Risks

- The network arms of the inlined copies give thousands of straight-line comparison leaves;
  without a network-step tactic over the comparison lemma they are tier-2 leaves at $0.70 each.
- The `cache` array (512·E bytes) makes the frame large (up to 53 KiB for E=104); `Common`'s
  frame-presence and keep lists must be stated as ranges, not enumerated (`kOut`-style lists
  would be too large for `decide`).
- Leaves of class `cut` never hit at tier 1 in S26; the leaf share at tier 1 stays near zero
  unless leaves are made checkable (S24/S25 form and `leaf_check`).
