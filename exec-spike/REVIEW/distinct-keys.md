# Review pack: distinct-keys precondition of the two `sort.block.block` copies

Copies `sort.block.block__anon_10553` (`f_80076ed0`, `closed+sail`) and `__anon_9057`
(`f_8006b858`, `in-proof`) (`map/map.json`). `map/reviews.json:174-187`: both `contract: draft`,
`review: unreviewed`, model `SortedPerm`. Obligations: `map/reviews.json:249-262`. Paths are
relative to `exec-spike/`; `ZS/` is pinned Zesu `b5483dda`
(`/home/cody/zesislar/_build/p0c-zesu-source/src`); `ZIG/` is
`/nix/store/j7hf4ycb8b1wmddbg41q9l66d1p7ra8l-zig-0.16.0/lib/zig/std`.

## 1. The statement in plain language

`block(items)` sorts `len` elements of `E` bytes in place. The shared contract says: from a
sane stack and items in RAM, it returns, writes only the items, its stack and the `memcpy` staging
word, and leaves the items a sorted permutation of the entry items (by the copy's key). For these
two copies `Pre` also requires that **no two entry elements have equal keys** (the 20-byte
address). With equal keys the theorems say nothing.

This moves a proof obligation to the callers:
- `transition.BaTracker.computeHash__anon_5051` (`f_80012b64`, `waiting`, 12,134 instructions)
  must show the `bal.EncodeEntry` values it sorts have pairwise distinct `address` fields;
- `main.executeBlockStateless` (`f_800308b0`, `blocked`, 12,192 instructions), which inlines
  `buildAccessedEntries`, must show the same for its `SortEntry.addr` fields.

Neither caller is proved; both obligations are open (`map/metrics.json:428`
`obligations_open: 2`).

## 2. The Lean statement

- `Cfg.keysDistinct : Bool := false` (`ZesuExec/Fn/SortBlock/Spec.lean:42-44`).
- `KeysDistinct m := ((elems c m (ptr m) (len m)).map c.key).Nodup` (`Spec.lean:75-76`).
- `Pre` (`Spec.lean:78-83`), last conjunct `c.keysDistinct = true → KeysDistinct c m` (`:83`);
  `Post` (`:89-91`) with `SortedPerm c.key` (model, `ZesuExec/Fn/SortBlock/Model.lean`).
- Copy 10553: `cfg` (`ZesuExec/Fn/SortBlock/C10553/Runs.lean:26-37`): `E = 104`, key
  `BaLessThan.key` (20 bytes at offset 80, `ZesuExec/Fn/BaLessThan/Spec.lean:44`),
  `keysDistinct := true` (`:37`). End theorems `b10553_spec`, `b10553_sail`
  (`ZesuExec/Fn/SortBlock/C10553/Proof.lean:73`, `:78`), `pre_nonvacuous` (`C10553/NonVac.lean:70`).
- Copy 9057: `cfg` (`ZesuExec/Fn/SortBlock/C9057/Runs.lean:30-44`): `E = 24`, key
  `AeLessThan.key` (`addr` at offset 4), `keysDistinct := true` (`:44`). No end theorem yet.
- Record of the change and the ruling ("Option A", per copy): `STATEMENTS.md:943-979`.

## 3. Source lines it rests on

Copy 10553, caller `computeHash` (`ZS/stateless/executor/transition.zig`):
- `all_addrs` is an `AddrMap(void)` (`:378`), `std.HashMapUnmanaged(input.Address, V,
  primitives.AddressContext, 80)` (`:21-23`); filled by `put` (`:381-394`).
- One iteration per key: `var addr_it = all_addrs.keyIterator()` (`:399-400`); at most one
  `entries.append` per iteration (`:464`; `continue` at `:412`).
- Sorted by address: `std.mem.sort(…, std.mem.lessThan(u8, &x.address, &y.address))` (`:474-478`).

Copy 9057, caller `buildAccessedEntries` (`ZS/stateless/executor/main.zig`), inlined in
`executeBlockStateless` (`:418`):
- Loop 1 over `access_log.accounts.iterator()` (`:152-254`), one `entries.append` (`:243`);
  `accounts` is `std.HashMap(primitives.Address, …, primitives.AddressContext, 80)`
  (`ZS/evm/context/journal.zig:66`).
- Loop 2 over `post_alloc` (`std.AutoHashMapUnmanaged`, `main.zig:146`) (`:259-302`), skipping
  keys already in `accounts` (`:262`), one append (`:291`).
- `sort_buf[i] = .{ .addr = e.address, .idx = i }` (`:304-307`), sorted by `addr` (`:308-312`).
- `AddressContext.eql` is byte equality (`ZS/evm/primitives/main.zig:63-65`).

Why it matters inside `block` (`ZIG/sort/block.zig`): the in-place arm (`:319-`) extracts
internal buffers of *unique* values (`:361-430`) and has fallbacks when too few exist (`:322`
"adjust … if we couldn't find enough unique values", `find_separately` `:372`, `mergeInPlace`
when `buffer2` is empty `:648`, `:708`). Under `KeysDistinct` those fallbacks are infeasible
leaves (`STATEMENTS.md:960-962`): 88 cut points with 182 leaves of `__anon_10553` exist only for
duplicate keys (`GO.md:1381-1386`; `ZESU_VERIFICATION_PROGRAMME_PLAN.md:63`).

## 4. A concrete input the statement gets wrong

Two `bal.EncodeEntry` elements (104 bytes) with the **same address** at offset 80 but different
other bytes (e.g. different `balance_changes` slices), `len = 2`. `KeysDistinct` is false, so `Pre`
fails and `b10553_spec` says nothing; any output, including one that drops an element, is
consistent with the theorem. A wrong (too weak) obligation — "the caller sorts a list" without the
uniqueness — would let `computeHash` be proved while this input stays uncovered. The flag must
not be reused for the `storage_reads` slot list, which is sorted *with* duplicates and then
deduplicated (`transition.zig:314-321`, `:432`).

Wrong the other way: if the flag were in the shared contract (not per copy), a `block` copy whose
caller sorts duplicates would get an unprovable call site.

## 5. Tests that exist and what they do not cover

- Snapshots: 19 per copy, `test/snapshots/B10553/`, `test/snapshots/B9057/` (`n0`–`n8`, `n20`,
  `n33`, `n47`, `n60`, `n1100`, `n2048`, `sorted8`, `rev8`, `rev40`, `lastbyte5`; inputs
  `tools/snap_inputs/block.json`). `SnapOk` (`ZesuExec/Fn/SortBlock/Snap.lean:124-134`) checks
  `Post` and, with the flag set, strict sortedness of the keys and equality with a stable sort of
  the entry (`:132-133`). `post_snapshot`: `C10553/SnapCheck.lean:80`, `C9057/SnapCheck.lean:83`.
- All snapshot inputs have distinct keys (`C9057/SnapCheck.lean:8-13`, "all with distinct keys"); none checks behaviour on
  duplicates.
- **No snapshot reaches the in-place merge arm.** `mergeInternal`/`mergeInPlace`
  (`block.zig:646`, `:648`) run only when an A block is longer than the 512-element cache
  (`:116`, `:643`); blocks are `sqrt(iterator.length())` long (`:330`), so a level needs more
  than 2^18 elements (513^2 = 263,169). The largest snapshot is `n2048`
  (`C9057/SnapCheck.lean:8-15`). `n1100`, `n2048` reach the internal-buffer levels (`:319`) but
  merge through the cache (`:643-644`).
- Nothing tests the callers: `computeHash` and `executeBlockStateless` have no contract, no
  snapshot, and the obligation is text in `map/reviews.json:249-262`.

## 6. Questions the reviewer must answer

1. Do you accept "keys distinct by construction" for `computeHash` from `transition.zig:399`
   (keys of one hash map) and for `buildAccessedEntries` from `main.zig:152`, `:259`, `:262`
   (keys of `accounts` plus keys of `post_alloc` not in `accounts`)? Note the two maps use
   different contexts (`AddressContext`, `journal.zig:66`; `AutoHashMapUnmanaged`, `main.zig:146`):
   is `accounts.contains` (`:262`) the same equality as `AutoContext`'s for `[20]u8`?
2. The argument needs a key-uniqueness invariant of Zig's `HashMap` (no two live slots with
   `eql` keys). Is it acceptable to state it as an obligation on the caller's proof, or must it
   be a separate contract of the hash map's `put`/`keyIterator` code in the binary?
3. Is dropping stability acceptable (`STATEMENTS.md:937-938`)? With distinct keys a sorted
   permutation is unique, so stability follows (`STATEMENTS.md:955`).
4. Are you content that the 2^18-element in-place arm is proved (copy 10553) but never run on
   any test input? Should a snapshot with a merge level above 2^18 elements be taken?
5. Should duplicate-key behaviour of `block` be proved once (the shared contract with the flag
   off) for future callers, at the cost `GO.md:1384-1386` estimates?
