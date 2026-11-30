# Review pack: `mem.swap__anon_9080` contract (same element or two disjoint ones)

Function `mem.swap__anon_9080` (`f_80074838`, 82 instructions, `ZesuExec/Fn/MemSwap/C9080/Spec.lean:4`),
`std.mem.swap(T, a, b)` for the 24-byte `SortEntry` of `buildAccessedEntries`. Status in the
map: `closed+sail`, `contract: null` (`map/map.json`, entry `f_80074838`); **it has no entry in
`map/reviews.json`** (no `contract`/`review` record) and no section in `STATEMENTS.md`. Paths are
relative to `exec-spike/`; `ZIG/` is
`/nix/store/j7hf4ycb8b1wmddbg41q9l66d1p7ra8l-zig-0.16.0/lib/zig/std`; `ELF` is
`/home/cody/zesislar/build/stock-zisk/zesu-zisk.elf` (disassembly by `llvm-objdump -d`).

## 1. The statement in plain language

Called with two pointers `a0 = a`, `a1 = b` to 24-byte elements that are either **the same
element** or **two disjoint elements**, both present and writable and apart from the 80-byte frame,
the function returns normally (callee-saved registers restored), changes memory only in the two
elements and its frame, and afterwards each element holds the other's entry bytes (for `a = b`:
the element is unchanged). Partially overlapping elements are outside the contract.

## 2. The Lean statement

- `Pre` (`ZesuExec/Fn/MemSwap/C9080/Spec.lean:45-49`): `RodataLoaded`, `StackOk m 80`,
  `RetAligned`, `ElemOk` of both (`:42-43`: writable RAM and present), **`a0 = a1 ∨ Disjoint
  (a0, 24) (a1, 24)`** (`:48`), each element disjoint from the frame `[sp-80, sp)` (`:49`).
- `Post` (`Spec.lean:55-58`): `Returns`, `SameOutside (Writes m)` (`:52-53`: the two elements or
  the frame), and `∀ j < 24, m'[a0+j] = m[a1+j] ∧ m'[a1+j] = m[a0+j]`.
- End theorems: `swap9080_spec : Spec zesuImage entry bound Pre Post`, bound 82
  (`ZesuExec/Fn/MemSwap/C9080/Proof.lean:19-23`; the proof splits on the disjunct of `Spec.lean:48`
  and uses alt cut `cQ` for `a0 = a1`, `cE` for disjoint); `swap9080_sail` (`Proof.lean:25-28`).
- Non-vacuity: `pre_nonvacuous` (`Proof.lean:56`) on a machine with disjoint elements
  `a0 = 0xa0002000`, `a1 = 0xa0003000` (`Proof.lean:32-37`).
- Two symbolic start states: `S0` (three regions) and `SQ` (one element region for both pointers)
  (`ZesuExec/Fn/MemSwap/C9080/Runs.lean:122-125`).

## 3. Source lines it rests on

- Zig 0.16 `ZIG/mem.zig:3851-3868`: `pub fn swap(comptime T: type, noalias a: *T, noalias b: *T)`;
  at run time a byte loop `for (a_bytes, b_bytes) |*ab, *bb| { tmp = ab.*; ab.* = bb.*; bb.* = tmp; }`
  (`:3860-3866`).
- The binary (`ELF` `0x80074838-0x8007497c`): saves `ra`, `s0`–`s7`; loads `b[0..12]` and
  `a[0..20]`, `b[13..16]`, then stores `b`'s bytes into `a` in groups (`0x800748b4-0x800748e0`)
  while still loading `b[17..23]` (`0x800748c4-0x800748d0`, `0x800748e4-0x800748ec`) and `a[21..23]`
  (`0x80074900-0x80074908`) after `a[0..16]` is written; finally stores the saved `a` bytes into
  `b` (`0x80074918-0x80074950`). Summarised in `Spec.lean:8-17`.
- Callers: the only caller is `sort.block.block__anon_9057` (`f_8006b858`, `map/map.json`
  `callers`), 62 call sites (`0x8006b8ec` … `0x80074120`). In Zig 0.16 `ZIG/sort/block.zig` the
  calls are `:121-127` (short input), `:595`, `:635`, `:825`, `:830`, `:845` (`blockSwap`), and
  `:1072` (the sorting networks' `swap`, `:1062-1075`).
- Where `a = b` arises: `blockSwap(T, items, blockA.start, minA, block_size)` (`block.zig:632`)
  when the minimum A block is already first (`minA = blockA.start`, `:625-631`) calls
  `mem.swap(&items[i], &items[i])` (`:845`).

## 4. A concrete input a wrong version gets wrong

**Too strict (rejects a real call).** A `Pre` with `Disjoint` only (no `a0 = a1` disjunct) rejects
`a0 = a1 = 0xa0002000`, which `block.zig:632` → `:845` produces; `block__anon_9057`'s proof could
then not discharge its call at those sites. The snapshot `same` covers this case
(`ZesuExec/Fn/MemSwap/C9080/Snaps.lean:51`).

**Too weak (accepts a wrong result).** A `Pre` without the aliasing clause, with `Post` written as
the Zig byte loop (`mem.zig:3863-3865`), would accept `b = a + 8` on bytes `x[i] = i`
(`i = 0..31`). The Zig loop leaves bytes `0..31` as `8..15, 16..23, 24..31, 0..7`; the binary
(the 82 instructions of §3 replayed on this input in a scratch simulation, not committed) leaves
`8..15, 0..23`. The current `Post` (`Spec.lean:57-58`) cannot hold on any overlap: address `a+8`
is `b+0`, and `Post` asks `m'[a+8] = m[b+8] = 16` and `m'[b+0] = m[a+0] = 0`. So the current
statement excludes the case by `Pre` rather than claiming a wrong result.

## 5. Tests that exist and what they do not cover

- `post_snapshot` (`Proof.lean:76-78`): `SnapOk` (`ZesuExec/Fn/MemSwap/C9080/Snap.lean:94-101`,
  `Post` on recorded values) by `decide +kernel` on five Unicorn snapshots `test/snapshots/S9080`:
  `adjacent`, `adjacent_rev`, `apart`, `apart_rev`, `same` (`Snaps.lean:7`, `:18`, `:29`, `:40`,
  `:51`; inputs `tools/snap_inputs/swap.json`).
- Not covered: partial overlap (outside `Pre`, never run); a frame overlapping an element; the
  Sail level by difftest (`LOG.md` records no `zesu-difftest` run on `S9080`); `SnapOk` checks
  return and saved registers `x2, x8, x9, x18–x27` (`Snap.lean:99`), not the temporaries.
- `pre_nonvacuous` exhibits only the disjoint case (`Proof.lean:32-37`); the `a0 = a1` branch of
  `Pre` has no witness theorem (it has the `same` snapshot).

## 6. Questions the reviewer must answer

1. Zig declares both parameters `noalias` (`mem.zig:3851`). Does `swap(&x, &x)` from
   `block.zig:845` count as illegal behaviour in Zig 0.16 (making the source wrong, not the
   contract), or is it defined because no write through one pointer is read through the other
   in a way the optimiser exploits? Either way: is allowing `a0 = a1` in `Pre` correct for *this
   binary* (it is: every store writes back the byte it read, `Spec.lean:14-16`)?
2. Is excluding partial overlap acceptable? It is sound only if `block__anon_9057` never passes
   pointers 1–23 bytes apart: elements of one `[]SortEntry` are 24 bytes apart. Does its proof show
   that at all 62 call sites?
3. Should `mem.swap__anon_9080` get a `map/reviews.json` entry (`contract: draft`,
   `review: unreviewed`) and a `STATEMENTS.md` section like the other drafted contracts? Today
   neither exists.
4. Are the other swap copies (`mem.swap__anon_7854`, `__anon_10898`, `__anon_11546`, `map/map.json`,
   state `ready`) to use the same "equal or disjoint" shape when proved?
5. Is "each holds the other's entry bytes" enough for the caller, or should `Post` also say the
   frame's contents are unspecified (today `SameOutside` permits any frame bytes)?
