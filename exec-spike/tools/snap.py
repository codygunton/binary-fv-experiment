#!/usr/bin/env python3
"""Entry/return snapshots of F0-F6, TX, DTF, the allocator, the scratch arena and the S16 functions
under Unicorn, for `zesu-difftest` and the `post_snapshot` theorems.

    snap.py --runner <zesislar>/tools/oblig/exec/run.py
            --fn F0|F1|F2|F3|F4|F5|F6|TX|DTF|Alloc|Free|ScratchFree|ScratchRemap|ScratchAlloc|R8330
                 |R10572|R12629|M7964|M11564|M10916|M9098|L5392|A4980|S9080|B10553|B9057
                 [--elf ELF] [--inputs FILE ...]
                 [--input ID ...] --out DIR
            [--cuts [--map MAP] [--max-visits 50]]

Imports zesislar's Unicorn runner `run.py` as a module and runs its profile (`keysEnsureCapacity`
for F1, `decodeItem` for F2, `keysToOwnedSlice` for F4, `entriesToOwnedSlice` for F5,
`decodeParentHeader` for F6, `txAccessList` for TX; the runner has none for these: DTF uses
`dtf_profile` below, F0 (`alt_fl_alloc.remap`) `remap_profile`, F3 (`rlp_decode.nextUint64`)
`next_uint64_profile`, `alt_fl_alloc.alloc` and `free` `alloc_profile`, `scratch_arena.free` and `remap`
`scratch_profile`, `scratch_arena.alloc` `scratch_alloc_profile`, the `mem.rotate` copies `R<n>`
`rotate_profile`, the `sort.block.mergeInPlace` copies `M<n>` `merge_profile`, the
`computeHash…lessThan` comparator `L5392` and the `buildAccessedEntries…lt` comparator `A4980`
`lessthan_profile`, the `mem.swap__anon_9080` copy `S9080` `swap_profile`, the `sort.block.block`
copies `B10553` and `B9057` `block_profile`) on each input of the given input sets
(runner schema `oblig-exec-inputs/1`; default: `inputs/<profile>.json` beside `run.py`, for DTF
`tools/snap_inputs/decodeTxFields.json`, for F0 and F3 `tools/snap_inputs/remap.json` and
`next_uint64.json`, for Alloc and Free `tools/snap_inputs/alloc.json` and
`free.json`, for ScratchFree, ScratchRemap and ScratchAlloc `scratch_free.json`,
`scratch_remap.json` and `scratch_alloc.json`, for the rotate copies `tools/snap_inputs/rotate.json`,
for the merge copies `tools/snap_inputs/merge.json` (`merge_slices.json`, `merge_u256.json`,
`merge_ae.json`),
for L5392 and A4980 `tools/snap_inputs/lessthan.json`, for S9080 `tools/snap_inputs/swap.json`,
for B10553 and B9057 `tools/snap_inputs/block.json`;
`tools/snap_inputs/` adds F1 paths the runner's set lacks). Unlike `run.py`, the allocator entries are not hooked:
Unicorn executes the real `alt_fl_alloc.{alloc,remap,free}` reached through the vtable; only the
`memcpy` stub is replaced, by the runner's ZisK service hook. The hook stages the count at the
runner's `ZISK_SCRATCH`; `load_runner` fails unless that is `EXTRA_PARAMS` (`Layout.extraParams`,
read with the other platform addresses from `map/platform.json`, which `zmap platform --emit`
writes from `ZesuExec/Platform.lean`).

Writes `DIR/<Fn>/<input id>.json`, schema `zesu-snap/1`:

    {"schema", "fn", "symbol", "elf_sha256", "snap_py_blob", "runner", "runner_sha256", "unicorn",
     "zisk_scratch", "inputs", "input", "stop", "unicorn_insns", "outcome", "unmapped",
     "entry": {"pc", "regs": [x1..x31], "mem": [{"base", "hex"}]},
     "exit":  {"pc", "regs": [x1..x31], "changed": [{"base", "hex"}]}}

Provenance (programme plan S30.2 step 4; `zmap check` regenerates one snapshot per closed function
from these fields and compares the bytes): `snap_py_blob`, the git blob id of this file (`git log
--find-object=<id>` names the commit; a blob id exists before the commit that adds it, and for an
uncommitted file); `runner` and `runner_sha256`, the runner's path and the sha256 of its bytes;
`unicorn`, the Unicorn version; `zisk_scratch`, the address where the `memcpy` hook staged the
count; `inputs`, the input set the row came from (relative to the package when inside it).

`entry.mem`: every byte (zero or not) of every 4 KiB page, clipped to rodata, input and RAM, that the
run reads or writes (including `memcpy` source, destination and the ZisK scratch word) or that holds
an argument range or initialised ELF data. The machine's memory is partial, so this lists every
byte the run needs present. `exit.changed`: the bytes of those pages that differ at the return.

`--cuts` (programme plan S24 step 4, for `zesu-assert-test`): also records every visit of every
cut point of the function (`vc_cuts` of its `map.json` record, else its `cuts`), at most
`--max-visits` per cut point and input: the registers before the cut's instruction runs and the
bytes written so far that differ from the entry. Writes `DIR/<symbol>/<input id>.json.gz`, schema
`zesu-cutsnap/1`: the fields above plus `"cuts": [pc …]` and
`"visits": [{"pc", "k", "regs": [x1..x31], "changed": [{"base", "hex"}]}]` (`k`: the visit's
number at its cut point).
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import importlib.util
import json
import sys
from pathlib import Path

import unicorn

PKG = Path(__file__).resolve().parent.parent

FNS = {'F0': 'remap', 'F1': 'keysEnsureCapacity', 'F2': 'decodeItem', 'F3': 'nextUint64',
       'F4': 'keysToOwnedSlice', 'F5': 'entriesToOwnedSlice', 'F6': 'decodeParentHeader',
       'TX': 'txAccessList', 'DTF': 'decodeTxFields',
       'Alloc': 'alloc', 'Free': 'free', 'ScratchFree': 'scratch_arena.free',
       'ScratchRemap': 'scratch_arena.remap', 'ScratchAlloc': 'scratch_arena.alloc',
       'R8330': 'rotate', 'R10572': 'rotate', 'R12629': 'rotate', 'M7964': 'mergeInPlace',
       'M11564': 'mergeInPlace', 'M10916': 'mergeInPlace', 'M9098': 'mergeInPlace',
       'L5392': 'lessThan', 'A4980': 'lessThan', 'S9080': 'swap', 'B10553': 'block',
       'B9057': 'block'}
# Own inputs (the runner has no profile for these functions).
OWN_INPUTS = {'DTF': 'decodeTxFields.json', 'F0': 'remap.json', 'F3': 'next_uint64.json',
              'Alloc': 'alloc.json', 'Free': 'free.json',
              'ScratchFree': 'scratch_free.json', 'ScratchRemap': 'scratch_remap.json',
              'ScratchAlloc': 'scratch_alloc.json',
              'R8330': 'rotate.json', 'R10572': 'rotate.json',
              'R12629': 'rotate.json', 'M7964': 'merge.json', 'M11564': 'merge_slices.json',
              'M10916': 'merge_u256.json', 'M9098': 'merge_ae.json', 'L5392': 'lessthan.json',
              'A4980': 'lessthan.json', 'S9080': 'swap.json', 'B10553': 'block.json',
              'B9057': 'block.json'}
# `ScratchArena` (also `scratch_alloc_profile`'s) and its newest chunk header for `scratch_profile`
# (owned argument cells).
SCRATCH_CTX, SCRATCH_CHUNK = 0xa0600000, 0xa0610000
# `alt_fl_alloc`'s memory (`ZesuExec/Fn/Alloc/Inv.lean`): the 22 free-list heads, HEAP_POS, HEAP_TOP.
FL_BASE, POS_ADDR, HEAP_LO, HEAP_TOP = 0xa0534008, 0xa0d34520, 0xa0d34530, 0xbfff0000
# `mem.rotate` copies: symbol and element size.
ROTATE = {'R8330': ('mem.rotate__anon_8330', 48), 'R10572': ('mem.rotate__anon_10572', 104),
          'R12629': ('mem.rotate__anon_12629', 64)}
# `sort.block.mergeInPlace` copies: symbol and element order: `bytes` (the element itself,
# byte-lexicographic), `slice` (first 16 bytes a byte slice `{ptr, len}`, ordered by the
# pointed-to bytes), `u256` (the element as a little-endian number) or `aeaddr`
# (`buildAccessedEntries`' 24-byte `SortEntry`, ordered by its 20-byte `addr` at offset 4).
MERGE = {'M7964': ('sort.block.mergeInPlace__anon_7964', 'bytes'),
         'M11564': ('sort.block.mergeInPlace__anon_11564', 'slice'),
         'M10916': ('sort.block.mergeInPlace__anon_10916', 'u256'),
         'M9098': ('sort.block.mergeInPlace__anon_9098', 'aeaddr')}
# Element size of a merge order (32 bytes unless listed).
MERGE_ELEM = {'aeaddr': 24}
# `bal.EncodeEntry` (104 bytes) and the offset and length of its `address` field, the
# `computeHash…lessThan` key.
BA_ELEM, BA_OFF, BA_KLEN = 104, 80, 20
# The comparators ordering elements by a 20-byte address field: symbol, element size, field offset
# (`bal.EncodeEntry` for `computeHash…lessThan`; `buildAccessedEntries`' 24-byte `SortEntry`,
# `addr` at offset 4, for its `lt`).
LESSTHAN = {'L5392': ('transition.BaTracker.computeHash__anon_5051__struct_5392.lessThan', BA_ELEM, BA_OFF),
            'A4980': ('main.buildAccessedEntries__struct_5732.lt', 24, 4)}
# `sort.block.block` copies: symbol, element size, offset of the 20-byte address key
# (`bal.EncodeEntry` for `__anon_10553`; `buildAccessedEntries`' `SortEntry` for `__anon_9057`).
BLOCK = {'B10553': ('sort.block.block__anon_10553', BA_ELEM, BA_OFF),
         'B9057': ('sort.block.block__anon_9057', 24, 4)}
# `mem.swap` copies: symbol and element size.
SWAP = {'S9080': ('mem.swap__anon_9080', 24)}
# Where the keyed elements' strings live: `strs[k]` at `STRS + 0x40 k + (3 k) % 8`.
STRS = 0xa0800000
PAGE = 0x1000
# `ZesuExec/Platform.lean`'s constants, as `zmap platform --emit` writes them after checking them
# against the pinned ZisK and the ELF.
with open(Path(__file__).resolve().parent.parent / 'map' / 'platform.json') as _f:
    PLATFORM = json.load(_f)
# Readable regions of `ZesuExec.Layout` (half-open): rodata (an ELF fact), input, RAM.
REGIONS = [(0x8010fd80, 0x80118678), (PLATFORM['inputAddr'], PLATFORM['inputHi']),
           (PLATFORM['ramAddr'], PLATFORM['ramHi'])]
# `ZesuExec.Layout.extraParams`: EXTRA_PARAMS_ADDR, where the `memcpy` service (CSR 0x813) stages
# the count.
EXTRA_PARAMS = PLATFORM['extraParamsAddr']


def load_runner(path: Path):
    spec = importlib.util.spec_from_file_location('zesislar_exec_run', path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    # The runner's `memcpy` hook stages at its own `ZISK_SCRATCH`; it must be the model's.
    if mod.ZISK_SCRATCH != EXTRA_PARAMS:
        sys.exit(f'snap.py: the runner stages memcpy counts at {mod.ZISK_SCRATCH:#x}, '
                 f'not at Layout.extraParams {EXTRA_PARAMS:#x} (map/platform.json)')
    return mod


def dtf_profile(r):
    """`rlp_decode.decodeTxFields` (zesislar's runner has no profile for it).

    a0 = result `anyerror!input.Transaction` (0x128 bytes; u16 error code at +0x120), a1 = allocator
    object `{ctx, vtable}`, a2 = `tx_type` (input field `tx_type`, 0-4), a3/a4 = the payload slice
    (input field `hex`: the content of the transaction's RLP list). Layout of `input.Transaction`
    from the debug object (`OPEN/DTF/BLOCKERS.md`, `ZesuExec/Fn/DTF/Spec.lean`).
    """
    import struct

    class DecodeTxFields(r.Profile):
        name, symbol = 'decodeTxFields', 'rlp_decode.decodeTxFields'
        oom_expect = {'kind': 'Error'}

        def setup(self, m, row):
            data = bytes.fromhex(row['hex'])
            m.own('input', r.DATA_PTR, len(data), False, data)
            allocator = r.allocator_cells(m, r.CELLS + 0x20)
            m.own('result', r.RESULT_PTR, 0x128, True, b'\xaa' * 0x128)
            return [r.RESULT_PTR, allocator, row['tx_type'], r.DATA_PTR, len(data)]

        def outcome(self, m, row):
            res = m.read(r.RESULT_PTR, 0x128)
            err = struct.unpack_from('<H', res, 0x120)[0]
            if err != 0:
                return {'kind': 'Error' if err == 3 else f'Other(err={err})', 'err': err}
            le = lambda o, n: int.from_bytes(res[o:o + n], 'little')  # noqa: E731
            opt = lambda o, n, t: le(o, n) if res[t] == 1 else None  # noqa: E731
            sl = lambda o: (le(o, 8), le(o + 8, 8))  # noqa: E731
            (dp, dn), (ap, an), (bp, bn), (up, un) = sl(0xc0), sl(0xd0), sl(0xe0), sl(0xf0)
            return {'kind': 'Success', 'err': 0, 'tx_type': res[0x108], 'chain_id': opt(0xa0, 8, 0xa8),
                    'nonce': le(0xb0, 8), 'gas_price': le(0, 16),
                    'gas_priority_fee': opt(0x10, 16, 0x20), 'gas_limit': le(0xb8, 8),
                    'to': res[0x109:0x11d].hex() if res[0x11d] == 1 else None, 'value': le(0x30, 32),
                    'data': m.read(dp, dn).hex() if dn else '', 'access_list_len': an,
                    'blob_hashes': [m.read(bp + 32 * k, 32).hex() for k in range(bn)],
                    'max_fee_per_blob_gas': le(0x50, 16), 'authorizations': un, 'v': le(0x100, 8),
                    'r': le(0x60, 32), 's': le(0x80, 32)}

    return DecodeTxFields()


def remap_profile(r):
    """`alt_fl_alloc.remap(ctx, old_buf, buf_align, new_len, ret_addr)` (zesu
    `src/zkvm/alt_fl_alloc.zig:132`, always null): a0 = `alt_fl_alloc.state`, a1/a2 = `old_buf`
    (`DATA_PTR + ptr`, `len`; not read), a3 = log2 alignment, a4 = `new_len`, a5 = 0 (row fields
    `ptr`, default 0, `len`, `align`, `new_len`)."""

    class Remap(r.Profile):
        name, symbol = 'remap', 'alt_fl_alloc.remap'

        def setup(self, m, row):
            return [m.elf.sym('alt_fl_alloc.state'), r.DATA_PTR + row.get('ptr', 0), row['len'],
                    row['align'], row['new_len'], 0]

        def outcome(self, m, row):
            ptr = m.reg(r.A[0])
            return {'kind': 'null' if ptr == 0 else 'ptr', 'ptr': ptr}

    return Remap()


def next_uint64_profile(r):
    """`rlp_decode.nextUint64(rest: *[]const u8) error{InvalidBlock}!u64` (zesu
    `src/stateless/rlp_decode.zig:629`): a0 = result (16 bytes: the `u64` at 0, the `u16` error
    code at 8, 3 = `error.InvalidBlock`), a1 = `rest`, the slice `{DATA_PTR, len}` at `CELLS`
    (row field `hex`: the bytes at `DATA_PTR`)."""
    import struct

    class NextUint64(r.Profile):
        name, symbol = 'nextUint64', 'rlp_decode.nextUint64'

        def setup(self, m, row):
            data = bytes.fromhex(row['hex'])
            m.own('input', r.DATA_PTR, len(data), False, data)
            m.own('rest', r.CELLS, 16, True, struct.pack('<QQ', r.DATA_PTR, len(data)))
            m.own('result', r.RESULT_PTR, 16, True, b'\xaa' * 16)
            return [r.RESULT_PTR, r.CELLS]

        def outcome(self, m, row):
            err = struct.unpack('<H', m.read(r.RESULT_PTR + 8, 2))[0]
            out = {'err': err, 'consumed': m.u64(r.CELLS) - r.DATA_PTR}
            if err == 0:
                out.update(kind='Success', value=m.u64(r.RESULT_PTR))
            else:
                out['kind'] = 'Error' if err == 3 else f'Other(err={err})'
            return out

    return NextUint64()


def own_heap(m, row):
    """`alt_fl_alloc`'s free-list state from the row: field `fl` maps a class to its free blocks
    (head first; each block's first word is the next), `pos` is `HEAP_POS` (default the heap
    bottom). The head cells, `HEAP_POS`, `HEAP_TOP` and every free block's first word are owned,
    so their pages are in the snapshot."""
    import struct
    heads = [0] * 22
    for k, blocks in row.get('fl', {}).items():
        for p, nxt in zip(blocks, blocks[1:] + [0]):
            m.own(f'fl{k}', p, 8, True, struct.pack('<Q', nxt))
        heads[int(k)] = blocks[0] if blocks else 0
    m.own('free_lists', FL_BASE, 176, True, struct.pack('<22Q', *heads))
    m.own('heap_pos', POS_ADDR, 16, True, struct.pack('<QQ', row.get('pos', HEAP_LO), HEAP_TOP))


def alloc_profile(r, fn: str):
    """`alt_fl_alloc.alloc(ctx, len, log2_align, ret_addr)` and `free(ctx, ptr, len, log2_align,
    ret_addr)` from the free-list state of the row (`own_heap`); `live` lists the live blocks
    (`[ptr, len]`, not written: the Lean check needs them). Alloc rows give `len` and `align`
    (log2), free rows also `ptr`."""

    class Alloc(r.Profile):
        name, symbol = FNS[fn], f'alt_fl_alloc.{FNS[fn]}'

        def setup(self, m, row):
            own_heap(m, row)
            ctx = m.elf.sym('alt_fl_alloc.state')
            if fn == 'Alloc':
                return [ctx, row['len'], row['align'], 0]
            return [ctx, row['ptr'], row['len'], row['align'], 0]

        def outcome(self, m, row):
            if fn == 'Free':
                return {'kind': 'returned'}
            ptr = m.reg(r.A[0])
            return {'kind': 'null' if ptr == 0 else 'block', 'ptr': ptr}

    return Alloc()


def scratch_alloc_profile(r):
    """`scratch_arena.alloc(ctx, len, log2_align, ret_addr)` over `alt_fl_alloc` as the child. The
    child's state is the row's (`own_heap`); the arena at `SCRATCH_CTX` holds
    `child = {alt_fl_alloc.state, alt_fl_alloc.vtable}` (the vtable cells owned), `chunks` (row
    field `chunk`, an address, default 0) and `last_chunk_size` (`last`, default 0). With a chunk
    its header holds `next` 0, `cap` and `used` from the row; the chunk is a block of the child, so
    `live` lists it (`[chunk, cap]`). Rows give `len` and `align` (log2)."""
    import struct

    class ScratchAlloc(r.Profile):
        name = symbol = FNS['ScratchAlloc']

        def setup(self, m, row):
            own_heap(m, row)
            vt, ch = m.elf.sym('alt_fl_alloc.vtable'), row.get('chunk', 0)
            m.own('arena', SCRATCH_CTX, 32, True,
                  struct.pack('<QQQQ', m.elf.sym('alt_fl_alloc.state'), vt, ch, row.get('last', 0)))
            m.own('vtable', vt, 32, False)
            if ch:
                m.own('chunk', ch, 24, True, struct.pack('<QQQ', 0, row['cap'], row['used']))
            return [SCRATCH_CTX, row['len'], row['align'], 0]

        def outcome(self, m, row):
            ptr = m.reg(r.A[0])
            return {'kind': 'null' if ptr == 0 else 'ptr', 'ptr': ptr}

    return ScratchAlloc()


def scratch_profile(r, fn: str):
    """`scratch_arena.free(ctx, ptr, len, log2_align, ret_addr)` and `remap(ctx, ptr, len,
    log2_align, new_len, ret_addr)` (`src/stateless/executor/scratch_arena.zig`). The arena at
    `SCRATCH_CTX` holds `child` (null), `chunks` at 16 and `last_chunk_size` (0); row field `chunk`
    (default true) puts one chunk at `SCRATCH_CHUNK` (`next` null, `cap` and `used` from the row),
    false leaves `chunks` null. `ptr` is an offset from the chunk's start, `len` a length; remap
    rows add `new_len`. Log2 alignment 3."""
    import struct

    class Scratch(r.Profile):
        name = symbol = FNS[fn]

        def setup(self, m, row):
            has = row.get('chunk', True)
            m.own('arena', SCRATCH_CTX, 32, True, struct.pack('<QQQQ', 0, 0, SCRATCH_CHUNK if has else 0, 0))
            if has:
                m.own('chunk', SCRATCH_CHUNK, 24, True, struct.pack('<QQQ', 0, row['cap'], row['used']))
            ptr = SCRATCH_CHUNK + row['ptr']
            if fn == 'ScratchFree':
                return [SCRATCH_CTX, ptr, row['len'], 3, 0]
            return [SCRATCH_CTX, ptr, row['len'], 3, row['new_len'], 0]

        def outcome(self, m, row):
            if fn == 'ScratchFree':
                return {'kind': 'returned'}
            ptr = m.reg(r.A[0])
            return {'kind': 'null' if ptr == 0 else 'ptr', 'ptr': ptr}

    return Scratch()


def slice_bytes(row: dict, size: int) -> bytes:
    """The input slice of a rotate row: `size` bytes from the row's seed."""
    return bytes((row['seed'] * 131 + 7 * i + i * i) % 256 for i in range(size))


def rotate_profile(r, fn: str):
    """`mem.rotate(T, items, amount)`: a0 = items.ptr (RAM at `DATA_PTR`), a1 = items.len,
    a2 = amount (row fields `n`, `amount`; the bytes come from `seed`). The outcome checks the
    slice against the rotation `e ↦ (e + amount) % n`."""
    symbol, elem = ROTATE[fn]

    class Rotate(r.Profile):
        name = 'rotate'

        def setup(self, m, row):
            n = row['n']
            m.own('items', r.DATA_PTR, n * elem, True, slice_bytes(row, n * elem))
            return [r.DATA_PTR, n, row['amount']]

        def outcome(self, m, row):
            n, a = row['n'], row['amount']
            before, after = slice_bytes(row, n * elem), m.read(r.DATA_PTR, n * elem)
            want = b''.join(before[elem * ((e + a) % n):elem * ((e + a) % n) + elem] for e in range(n))
            return {'kind': 'rotated' if after == want else 'wrong'}

    Rotate.symbol = symbol
    return Rotate()


def merge_element(spec: str) -> bytes:
    """A 32-byte element: the hex prefix `spec`, then the fixed filler `(37 i + 11) % 256` at
    offset `i`, so equal specs give equal elements."""
    head = bytes.fromhex(spec)
    return head + bytes((37 * i + 11) % 256 for i in range(len(head), 32))


def str_addr(k: int) -> int:
    return STRS + 0x40 * k + (3 * k) % 8


def slice_element(row: dict, spec: list[int]) -> bytes:
    """A keyed element `[k, seed]`: the slice `strs[k]` (`{ptr, len}`), then 16 filler bytes."""
    k, seed = spec
    return (str_addr(k).to_bytes(8, 'little') + (len(row['strs'][k]) // 2).to_bytes(8, 'little')
            + bytes((29 * seed + 5 * i) % 256 for i in range(16)))


def ae_element(spec: list) -> bytes:
    """A `SortEntry` element `[addr, seed]` (24 bytes): `ba_element` with the 20-byte `addr`
    field (the hex prefix `addr`) at offset 4 and the 4-byte `idx` from `seed`."""
    addr, seed = spec
    return ba_element(addr, seed, 24, 4)


def merge_key(row: dict, order: str):
    """The order's key of an element spec: the element itself, its string, its bytes most
    significant first, or its address field."""
    if order == 'slice':
        return lambda s: bytes.fromhex(row['strs'][s[0]])
    if order == 'u256':
        return lambda s: merge_element(s)[::-1]
    if order == 'aeaddr':
        return lambda s: ae_element(s)[4:4 + BA_KLEN]
    return merge_element


def merge_items(row: dict, order: str) -> tuple[bytes, int, int, int]:
    """The items array of a merge row (`pre ++ a ++ b ++ post`) and A.start, A.end = B.start, B.end."""
    pre, a, b, post = row['pre'], row['a'], row['b'], row['post']
    enc = ((lambda s: slice_element(row, s)) if order == 'slice'  # noqa: E731
           else ae_element if order == 'aeaddr' else merge_element)
    data = b''.join(enc(e) for e in pre + a + b + post)
    return data, len(pre), len(pre) + len(a), len(pre) + len(a) + len(b)


def merge_profile(r, fn: str):
    """`sort.block.mergeInPlace(items, A, B)` on 32-byte (`aeaddr`: 24-byte) elements: a0 =
    items.ptr (RAM at `DATA_PTR`), a1 = &A and a2 = &B (`Range = {start, end}`, two `u64` LE, at
    `CELLS` and `CELLS + 0x10`). Row fields `pre`, `a`, `b`, `post`: A = the `a` elements, B = the
    `b` elements, each sorted. Plain copies: element hex prefixes (`merge_element`), ordered
    byte-lexicographically or, for `u256` copies, as little-endian numbers. Keyed copies:
    `[k, seed]` (`slice_element`) over the row's `strs` (hex; `strs[k]` at `str_addr(k)`,
    read-only), ordered by the strings. `aeaddr` copies: `[addr, seed]` (`ae_element`), ordered by
    the address field. The outcome checks `items[A.start..B.end]` is the stable merge and every
    other element kept."""
    import struct
    symbol, order = MERGE[fn]
    keyed = order == 'slice'
    size = MERGE_ELEM.get(order, 32)

    class Merge(r.Profile):
        name = 'mergeInPlace'

        def setup(self, m, row):
            data, a_s, a_e, b_e = merge_items(row, order)
            key = merge_key(row, order)
            for run in ('a', 'b'):
                assert row[run] == sorted(row[run], key=key), f"{row['id']}: {run} not sorted"
            if keyed:
                for k, s in enumerate(row['strs']):
                    m.own(f'str{k}', str_addr(k), len(s) // 2, False, bytes.fromhex(s))
            m.own('items', r.DATA_PTR, len(data), True, data)
            m.own('ranges', r.CELLS, 32, False, struct.pack('<QQQQ', a_s, a_e, a_e, b_e))
            return [r.DATA_PTR, r.CELLS, r.CELLS + 0x10]

        def outcome(self, m, row):
            before, a_s, _, b_e = merge_items(row, order)
            after = m.read(r.DATA_PTR, len(before))
            key = merge_key(row, order)
            specs = row['pre'] + row['a'] + row['b'] + row['post']
            els = lambda d: [d[size * e:size * e + size] for e in range(len(d) // size)]  # noqa: E731
            x, y = els(before), els(after)
            mid = sorted(range(a_s, b_e), key=lambda e: key(specs[e]))
            want = x[:a_s] + [x[e] for e in mid] + x[b_e:]
            return {'kind': 'merged' if y == want else 'wrong'}

    Merge.symbol = symbol
    return Merge()


def ba_element(addr: str, seed: int, size: int = BA_ELEM, off: int = BA_OFF) -> bytes:
    """A `size`-byte element (default `bal.EncodeEntry`): filler from `seed`, the 20-byte address
    field at `off` (default 80) = the hex prefix `addr`, then the fixed filler `(37 i + 11) % 256`
    at field offset `i` (equal prefixes give equal fields)."""
    head = bytes.fromhex(addr)
    field = head + bytes((37 * i + 11) % 256 for i in range(len(head), BA_KLEN))
    fill = bytes((53 * seed + 7 * i) % 256 for i in range(size))
    return fill[:off] + field + fill[off + BA_KLEN:]


def lessthan_profile(r, fn: str):
    """A comparator `lt(&a, &b)` of `LESSTHAN[fn]` (`a0` = `&a`, `a1` = `&b`): row fields `a`, `b`
    (address hex prefixes, `ba_element`), `swap` (default false: `a` at `DATA_PTR`, `b` right
    after it; true: the other way round). The outcome checks `a0` is
    `std.mem.lessThan(u8, a.address, b.address)`."""
    sym, size, off = LESSTHAN[fn]

    class LessThan(r.Profile):
        name = 'lessThan'
        symbol = sym

        def place(self, row):
            pa, pb = r.DATA_PTR, r.DATA_PTR + size
            return (pb, pa) if row.get('swap') else (pa, pb)

        def setup(self, m, row):
            pa, pb = self.place(row)
            m.own('a', pa, size, False, ba_element(row['a'], 1, size, off))
            m.own('b', pb, size, False, ba_element(row['b'], 2, size, off))
            return [pa, pb]

        def outcome(self, m, row):
            ka = ba_element(row['a'], 1, size, off)[off:off + BA_KLEN]
            kb = ba_element(row['b'], 2, size, off)[off:off + BA_KLEN]
            return {'kind': 'ok' if m.reg(r.A[0]) == int(ka < kb) else 'wrong'}

    return LessThan()


def swap_profile(r, fn: str):
    """`mem.swap(T, a, b)` of `SWAP[fn]` (`a0` = `a`, `a1` = `b`): row fields `seed` (the bytes of
    `a` from `seed`, of `b` from `seed + 1`, `slice_bytes`) and `gap` (`b` at `a + gap`; negative:
    before `a`; 0: the same element). The outcome checks the two elements' bytes are exchanged."""
    sym, size = SWAP[fn]

    class Swap(r.Profile):
        name = 'swap'
        symbol = sym

        def place(self, row):
            gap = row['gap']
            pa = r.DATA_PTR + max(0, -gap)
            return pa, pa + gap

        def bytes_of(self, row):
            return slice_bytes(row, size), slice_bytes({'seed': row['seed'] + 1}, size)

        def setup(self, m, row):
            pa, pb = self.place(row)
            da, db = self.bytes_of(row)
            if pa == pb:
                m.own('a', pa, size, True, da)
            else:
                lo = min(pa, pb)
                buf = bytearray(abs(pb - pa) + size)
                buf[pa - lo:pa - lo + size] = da
                buf[pb - lo:pb - lo + size] = db
                m.own('ab', lo, len(buf), True, bytes(buf))
            return [pa, pb]

        def outcome(self, m, row):
            pa, pb = self.place(row)
            da, db = self.bytes_of(row)
            if pa == pb:
                db = da
            ok = m.read(pa, size) == db and m.read(pb, size) == da
            return {'kind': 'ok' if ok else 'wrong'}

    return Swap()


def block_addrs(row: dict) -> list[bytes]:
    """The 20-byte `address` keys of a block row: `addrs` (hex, padded with the field filler) if
    given, else `n` distinct pseudo-random addresses from `seed` (sha256 of `seed:i`)."""
    import hashlib
    if 'addrs' in row:
        return [ba_element(a, 0)[BA_OFF:BA_OFF + BA_KLEN] for a in row['addrs']]
    out = [hashlib.sha256(f"{row['seed']}:{i}".encode()).digest()[:BA_KLEN] for i in range(row['n'])]
    assert len(set(out)) == len(out), row['id']
    return out


def block_items(row: dict, size: int = BA_ELEM, off: int = BA_OFF) -> bytes:
    """`n` `size`-byte elements (default `bal.EncodeEntry`): filler from the element's index, the
    address at `off` (default 80)."""
    els = []
    for i, k in enumerate(block_addrs(row)):
        fill = bytes((53 * i + 7 * j + 3) % 256 for j in range(size))
        els.append(fill[:off] + k + fill[off + BA_KLEN:])
    return b''.join(els)


def block_profile(r, fn: str):
    """`sort.block.block(items)` of `BLOCK[fn]` (`a0` = items.ptr at `DATA_PTR`, `a1` = items.len,
    elements ordered by their 20-byte address field: the 104-byte `bal.EncodeEntry` at offset 80,
    `computeHash…lessThan`, for `__anon_10553`; `buildAccessedEntries`' 24-byte `SortEntry` at
    offset 4, its `lt`, for `__anon_9057`).
    Row fields: `n` and `seed` (distinct pseudo-random addresses) or `addrs` (hex prefixes). The
    `memmove` and `memset` services (CSR `0x813`, `0x816`, which Unicorn lacks) are stubbed like
    the runner's `memcpy`: the bytes moved or filled, the count staged at the scratch word for
    `memmove`. The outcome checks the items are the stable sort by address."""
    _, size, off = BLOCK[fn]

    class Block(r.Profile):
        name = 'block'
        symbol = BLOCK[fn][0]

        def setup(self, m, row):
            data = block_items(row, size, off)
            m.own('items', r.DATA_PTR, len(data), True, data)
            return [r.DATA_PTR, len(data) // size]

        def stubs(self, m):
            import struct

            def memmove():
                dst, src, n = (m.reg(x) for x in r.A[:3])
                m.uc.mem_write(dst, m.read(src, n))
                m.uc.mem_write(r.ZISK_SCRATCH, struct.pack('<Q', n))
                m.memcpy.append({'site': m._caller(), 'dst': dst, 'src': src, 'len': n})
                m._return(None)

            def memset():
                dst, c, n = (m.reg(x) for x in r.A[:3])
                m.uc.mem_write(dst, bytes([c & 0xff]) * n)
                m.memcpy.append({'site': m._caller(), 'dst': dst, 'src': dst, 'len': n})
                m._return(None)

            return {m.elf.sym('memmove'): memmove, m.elf.sym('memset'): memset}

        def outcome(self, m, row):
            before = block_items(row, size, off)
            n = len(before) // size
            after = m.read(r.DATA_PTR, len(before))
            els = lambda d: [d[size * e:size * e + size] for e in range(n)]  # noqa: E731
            want = sorted(els(before), key=lambda x: x[off:off + BA_KLEN])
            return {'kind': 'sorted' if els(after) == want else 'wrong'}

    return Block()


def profile_for(r, fn: str):
    if fn == 'F0':
        return remap_profile(r)
    if fn == 'F3':
        return next_uint64_profile(r)
    if fn == 'DTF':
        return dtf_profile(r)
    if fn in ('Alloc', 'Free'):
        return alloc_profile(r, fn)
    if fn in ('ScratchFree', 'ScratchRemap'):
        return scratch_profile(r, fn)
    if fn in ROTATE:
        return rotate_profile(r, fn)
    if fn in MERGE:
        return merge_profile(r, fn)
    if fn in LESSTHAN:
        return lessthan_profile(r, fn)
    if fn in SWAP:
        return swap_profile(r, fn)
    if fn in BLOCK:
        return block_profile(r, fn)
    if fn == 'ScratchAlloc':
        return scratch_alloc_profile(r)
    return r.PROFILES[FNS[fn]]


def runs(a: int, data: bytes) -> list[dict]:
    """Maximal runs of the given bytes starting at `a` as `{"base", "hex"}` rows."""
    return [{'base': a, 'hex': data.hex()}] if data else []


def changed_runs(base: int, before: bytes, after: bytes) -> list[dict]:
    out, i, n = [], 0, len(before)
    while i < n:
        if before[i] == after[i]:
            i += 1
            continue
        j = i
        while j < n and before[j] != after[j]:
            j += 1
        out.append({'base': base + i, 'hex': after[i:j].hex()})
        i = j
    return out


def page_spans(pages: set[int]) -> list[tuple[int, int]]:
    """Merge pages into spans and clip them to the readable regions."""
    spans: list[list[int]] = []
    for p in sorted(pages):
        lo = p * PAGE
        if spans and spans[-1][1] == lo:
            spans[-1][1] = lo + PAGE
        else:
            spans.append([lo, lo + PAGE])
    out = []
    for lo, hi in spans:
        for rlo, rhi in REGIONS:
            a, b = max(lo, rlo), min(hi, rhi)
            if a < b:
                out.append((a, b))
    return out


def add_range(pages: set[int], a: int, n: int):
    if n > 0:
        pages.update(range(a // PAGE, (a + n - 1) // PAGE + 1))


def regs(r, m) -> list[int]:
    return [m.reg(r.XREG[i]) for i in range(1, 32)]


def cut_pcs(map_path: Path, symbol: str) -> list[int]:
    """The cut points of `symbol` in `map.json`: its plan's (`vc_cuts`), else the static map's."""
    for f in json.loads(map_path.read_text())['functions']:
        if f['name'] == symbol:
            return sorted({c['pc'] for c in (f.get('vc_cuts') or f['cuts'])})
    raise SystemExit(f'{map_path}: no function {symbol!r}')


def snapshot(r, elf, fn: str, row: dict, max_insns: int, cuts: list[int] | None = None,
             max_visits: int = 50, head: dict | None = None) -> dict:
    """The snapshot of `row`; `head` (provenance) follows `elf_sha256`."""
    profile = profile_for(r, fn)

    def machine():
        m = r.Machine(elf, profile, row, [], None, 'top', max_insns)
        m.stubs = {elf.sym('memcpy'): m._memcpy}   # real alloc, remap, free
        if hasattr(profile, 'stubs'):
            m.stubs.update(profile.stubs(m))
        return m

    m0, m = machine(), machine()
    pages: set[int] = set()

    def on_access(uc, access, addr, size, value, _):
        add_range(pages, addr, size)

    m.uc.hook_add(r.UC_HOOK_MEM_READ | r.UC_HOOK_MEM_WRITE, on_access)
    entry = {'pc': m.reg(r.R.UC_RISCV_REG_PC), 'regs': regs(r, m)}
    visits: list[dict] = []
    if cuts:
        written: set[int] = set()
        seen = {pc: 0 for pc in cuts}

        def on_write(uc, access, addr, size, value, _):
            written.update(range(addr, addr + size))

        def on_cut(uc, addr, size, _):
            k = seen[addr]
            seen[addr] += 1
            # the first half of the budget, then every 23rd visit (spread over later loop rounds)
            half = max_visits // 2
            if k >= half and ((k - half) % 23 or k >= half + 23 * (max_visits - half)):
                return
            changed, run_base, run = [], None, bytearray()
            for a in sorted(written):
                b = m.read(a, 1)
                if b == m0.read(a, 1):
                    continue
                if run_base is not None and a == run_base + len(run):
                    run += b
                else:
                    if run_base is not None:
                        changed.append({'base': run_base, 'hex': run.hex()})
                    run_base, run = a, bytearray(b)
            if run_base is not None:
                changed.append({'base': run_base, 'hex': run.hex()})
            visits.append({'pc': addr, 'k': k, 'regs': regs(r, m), 'changed': changed})

        m.uc.hook_add(r.UC_HOOK_MEM_WRITE, on_write)
        for pc in cuts:
            m.uc.hook_add(r.UC_HOOK_CODE, on_cut, None, pc, pc)
    m.run()
    for c in m.memcpy:
        add_range(pages, c['src'], c['len'])
        add_range(pages, c['dst'], c['len'])
    add_range(pages, r.ZISK_SCRATCH, 8)
    for _, base, size, _ in m.ranges:
        add_range(pages, base, size)
    for vaddr, memsz, data in elf.segments:
        if r.RAM[0] <= vaddr < r.RAM[1] and any(data):
            add_range(pages, vaddr, len(data))
    spans = page_spans(pages)
    entry['mem'] = [row_ for lo, hi in spans for row_ in runs(lo, m0.read(lo, hi - lo))]
    changed = [c for lo, hi in spans for c in changed_runs(lo, m0.read(lo, hi - lo), m.read(lo, hi - lo))]
    s = {'schema': 'zesu-snap/1', 'fn': fn, 'symbol': profile.symbol, 'elf_sha256': elf.sha256,
         **(head or {}),
         'input': row['id'], 'stop': m.stop, 'unicorn_insns': m.insns,
         'outcome': profile.outcome(m, row), 'unmapped': len(m.unmapped),
         'entry': entry,
         'exit': {'pc': m.reg(r.R.UC_RISCV_REG_PC), 'regs': regs(r, m), 'changed': changed}}
    if cuts:
        s.update(schema='zesu-cutsnap/1', cuts=cuts, visits=visits)
    return s


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('--runner', type=Path, required=True, help="zesislar's tools/oblig/exec/run.py")
    ap.add_argument('--fn', required=True, choices=sorted(FNS))
    ap.add_argument('--elf', type=Path, help="default: the runner's DEFAULT_ELF")
    ap.add_argument('--inputs', type=Path, action='append',
                    help="input sets (repeatable; default: inputs/<profile>.json beside the runner)")
    ap.add_argument('--input', action='append', help='only these input ids')
    ap.add_argument('--max-insns', type=int, default=1_000_000)
    ap.add_argument('--out', type=Path, required=True)
    ap.add_argument('--cuts', action='store_true',
                    help='record every cut point visit (DIR/<symbol>/<input>.json.gz)')
    ap.add_argument('--map', type=Path, default=Path(__file__).parent.parent / 'map' / 'map.json',
                    help='map.json with the cut points (default: map/map.json)')
    ap.add_argument('--max-visits', type=int, default=50, help='visits kept per cut point and input')
    args = ap.parse_args(argv)
    runner = args.runner.resolve()
    r = load_runner(runner)
    me = Path(__file__).read_bytes()
    head = {'snap_py_blob': hashlib.sha1(b'blob %d\0' % len(me) + me).hexdigest(),
            'runner': str(runner), 'runner_sha256': hashlib.sha256(runner.read_bytes()).hexdigest(),
            'unicorn': unicorn.__version__, 'zisk_scratch': r.ZISK_SCRATCH}
    elf = r.Elf(args.elf or r.DEFAULT_ELF)
    rows = []
    default = (Path(__file__).parent / 'snap_inputs' / OWN_INPUTS[args.fn] if args.fn in OWN_INPUTS
               else args.runner.parent / 'inputs' / f'{FNS[args.fn]}.json')
    for f in args.inputs or [default]:
        spec = json.loads(f.read_text())
        if spec.get('function') != FNS[args.fn]:
            raise SystemExit(f'{f}: inputs are for {spec.get("function")!r}, not {FNS[args.fn]!r}')
        fr = f.resolve()
        src = str(fr.relative_to(PKG)) if fr.is_relative_to(PKG) else str(fr)
        rows += [(src, row) for row in spec['inputs'] if not args.input or row['id'] in args.input]
    symbol = profile_for(r, args.fn).symbol
    cuts = cut_pcs(args.map, symbol) if args.cuts else None
    out = args.out / (symbol if args.cuts else args.fn)
    out.mkdir(parents=True, exist_ok=True)
    bad = 0
    for src, row in rows:
        s = snapshot(r, elf, args.fn, row, args.max_insns, cuts, args.max_visits,
                     {**head, 'inputs': src})
        if args.cuts:
            with gzip.open(out / f"{row['id']}.json.gz", 'wt') as fh:
                fh.write(json.dumps(s) + '\n')
        else:
            (out / f"{row['id']}.json").write_text(json.dumps(s) + '\n')
        nbytes = sum(len(x['hex']) // 2 for x in s['entry']['mem'])
        nchg = sum(len(x['hex']) // 2 for x in s['exit']['changed'])
        print(f"{args.fn}\t{row['id']}\t{s['stop']}\t{s['outcome'].get('kind')}\tinsns={s['unicorn_insns']}\t"
              f"entry_bytes={nbytes}\tchanged={nchg}\tunmapped={s['unmapped']}"
              + (f"\tvisits={len(s['visits'])}" if args.cuts else ''))
        bad += s['stop'] != 'returned'
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
