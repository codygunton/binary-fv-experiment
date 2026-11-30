#!/usr/bin/env python3
"""Render Unicorn snapshots (`tools/snap.py`, schema `zesu-snap/1`) of slice functions as Lean data
for the `post_snapshot` theorems (programme plan, contract rule (b)).

    snap_post.py --fn R8330 --ns ZesuExec.Fn.Rotate.C8330 --elem 48 \
        --snaps test/snapshots/R8330 --out ZesuExec/Fn/Rotate/C8330/Snaps.lean
    snap_post.py --kind merge --fn M7964 --ns ZesuExec.Fn.MergeInPlace.C7964 \
        --snaps test/snapshots/M7964 --out ZesuExec/Fn/MergeInPlace/C7964/Snaps.lean
    snap_post.py --kind keyed --fn M11564 --ns ZesuExec.Fn.MergeInPlace.C11564 \
        --snaps test/snapshots/M11564 --out ZesuExec/Fn/MergeInPlace/C11564/Snaps.lean
    snap_post.py --kind merge --fn M9098 --ns ZesuExec.Fn.MergeInPlace.C9098 --mod MergeInPlace.C9098 \
        --elem 24 --snaps test/snapshots/M9098 --out ZesuExec/Fn/MergeInPlace/C9098/Snaps.lean
    snap_post.py --kind lessthan --fn L5392 --ns ZesuExec.Fn.BaLessThan \
        --snaps test/snapshots/L5392 --out ZesuExec/Fn/BaLessThan/Snaps.lean
    snap_post.py --kind lessthan --fn A4980 --ns ZesuExec.Fn.AeLessThan --mod AeLessThan --off 4 \
        --snaps test/snapshots/A4980 --out ZesuExec/Fn/AeLessThan/Snaps.lean
    snap_post.py --kind swap --fn S9080 --ns ZesuExec.Fn.MemSwap.C9080 --mod MemSwap.C9080 \
        --elem 24 --snaps test/snapshots/S9080 --out ZesuExec/Fn/MemSwap/C9080/Snaps.lean
    snap_post.py --kind dtf --fn DTF --ns ZesuExec.Fn.DTF \
        --snaps test/snapshots/DTF --out ZesuExec/Fn/DTF/Snaps.lean
    snap_post.py --kind block --fn B10553 --ns ZesuExec.Fn.SortBlock.C10553 --elem 104 \
        --snaps test/snapshots/B10553 --out ZesuExec/Fn/SortBlock/C10553/Snaps.lean
    snap_post.py --kind win --fn TX --ns ZesuExec.Fn.TX \
        --snaps test/snapshots/TX --out ZesuExec/Fn/TX/Snaps.lean

Rotate (default): per snapshot the argument registers, `sp` and `ra` at entry, the exit `pc` and
registers, the slice bytes (`a1 * elem` bytes at `a0`) at entry and at exit, and the address of
every byte that changed. The Lean side (`Rotate.SnapOk`) checks `Post` on exactly these values.

Merge (`mergeInPlace(items, &A, &B)`, 32-byte elements unless `--elem`): the same registers, `pc`
and changed addresses, the ranges `A`, `B` (the `u64` pairs at `a1`, `a2` in the entry memory) and
the items bytes `[0, elem * B.end)` at `a0` at entry and at exit; checked by `MergeInPlace.SnapOk`
or, for `--elem 24` (`SortEntry`, keyed by its 20-byte address at offset 4), by the `SnapOk` of
`--mod MergeInPlace.C9098`.

Keyed (merge whose elements start with a byte slice `{ptr, len}`, ordered by the pointed-to
bytes): as merge, plus `keys`, the `(ptr, len, bytes)` of every distinct slice among the entry
elements `[0, B.end)`, its bytes read from the entry memory.

Lessthan (a comparator `lt(&a, &b)` on elements with a 20-byte address field at `--off`, default
80 for the 104-byte `bal.EncodeEntry` of `computeHash…lessThan`): the registers, `pc` and changed
addresses, and `ka`, `kb`, the 20-byte fields at `a0 + off` and `a1 + off` in the entry memory;
checked by the `SnapOk` of `--mod` (default `BaLessThan`).

Swap (`mem.swap(T, a, b)`, `--elem` bytes per element): the registers, `pc` and changed
addresses, and the `--elem` bytes at `a0` and at `a1` at entry and at exit; checked by the
`SnapOk` of `--mod`.

Dtf (`decodeTxFields(res, ao, tx_type, payload.ptr, payload.len)`): the registers, `pc` and
changed addresses, the payload bytes (`a4` bytes at `a3`) in the entry memory, and `segs`, the
exit bytes of the `0x128`-byte result at `a0` and of every buffer its slices point to when the
error halfword is 0 (the data, the access list's entries and each entry's keys, the blob hashes,
the authorization tuples), as `(base, bytes)` runs; checked by `DTF.dtfOk`.

Block (`sort.block.block(items)`, `--elem` bytes per element): the registers and `pc`, the `a1`
elements at `a0` at entry and at exit, each as the little-endian number of its bytes (in chunks
of 256 elements, one definition each, to keep literals shallow), and the changed bytes as runs
`(base, length)`; checked by `SortBlock.SnapOk`.

Win (F0-F6, TX: `--fn` names the windows in `WINDOWS`): `ZesuExec.Fn.Emu.ESnap` values
(`Fn/EmuSnap.lean`, as `tools/snap_emu.py` writes them): the registers, `pc` and windows
`(base, length, bytes at entry, bytes at exit)`, the bytes as little-endian numbers. The windows
are the ranges the function's `Post` reads (`WINDOWS[fn]`: the argument structures, the input,
the buffers the result or the list header points to at entry or at exit, the `memcpy` scratch
word) and every run of changed bytes, merged where they meet; so `Emu.keepsB s W` says every
changed byte lies in `W`. Checked by the `snapOk` of `ZesuExec.Fn.<F>.Snap`.
"""
import argparse
import json
from pathlib import Path

# `ZesuExec.Layout.extraParams` (`zmap platform --emit` writes `map/platform.json`).
with open(Path(__file__).resolve().parent.parent / 'map' / 'platform.json') as _f:
    EXTRA_PARAMS = json.load(_f)['extraParamsAddr']


def _u64(mem, x):
    return int.from_bytes(bytes(mem[x + j] for j in range(8)), 'little')


def _list_windows(eb, hdr, ao, res):
    """`std.ArrayListUnmanaged` functions: the header at `hdr`, its items at entry, the allocator
    object at `ao`, the 24-byte result `res` (when given) and the slice it points to at exit, the
    buffer the header points to at exit, the scratch word."""
    def f(r, m0, m1):
        p, n = _u64(m0, hdr(r)), _u64(m0, hdr(r) + 8)
        out = [(hdr(r), 24), (p, n * eb), (ao(r), 16), (EXTRA_PARAMS, 8)]
        if res is not None:
            out += [(res(r), 24), (_u64(m1, res(r)), _u64(m1, res(r) + 8) * eb)]
        return out + [(_u64(m1, hdr(r)), _u64(m1, hdr(r) + 8) * eb)]
    return f


def _tx_windows(r, m0, m1):
    rest = r[11]
    out = [(r[9], 24), (r[10], 16), (rest, 16), (_u64(m0, rest), _u64(m0, rest + 8)),
           (EXTRA_PARAMS, 8)]
    p, n = _u64(m1, r[9]), _u64(m1, r[9] + 8)
    if _u64(m1, r[9] + 16) & 0xffff == 0:
        out.append((p, 40 * n))
        out += [(_u64(m1, p + 40 * e), 32 * _u64(m1, p + 40 * e + 8)) for e in range(n)]
    return out


# Per function: the windows `(base, length)` from the entry registers `r` (`r[i - 1]` is `x<i>`)
# and the entry and exit memories.
WINDOWS = {
    'F0': lambda r, m0, m1: [],
    'F1': _list_windows(32, lambda r: r[9], lambda r: r[10], None),
    'F2': lambda r, m0, m1: [(r[9], 40), (r[10], r[11])],
    'F3': lambda r, m0, m1: [(r[9], 16), (r[10], 16), (_u64(m0, r[10]), _u64(m0, r[10] + 8))],
    'F4': _list_windows(32, lambda r: r[10], lambda r: r[11], lambda r: r[9]),
    'F5': _list_windows(40, lambda r: r[10], lambda r: r[11], lambda r: r[9]),
    'F6': lambda r, m0, m1: [(r[9], 80), (r[10], r[11]), (EXTRA_PARAMS, 8)],
    'TX': _tx_windows,
}


def le_num(b: bytes) -> str:
    """`b` as a little-endian number, written in hex (big-endian digits)."""
    return '0x' + (b[::-1].hex() or '0')


def win(a):
    """`--kind win`: see the module docstring."""
    rows = []
    for f in sorted(a.snaps.glob('*.json')):
        s = json.loads(f.read_text())
        assert s['fn'] == a.fn and s['stop'] == 'returned', f
        ent, ext = s['entry'], s['exit']
        mem0 = byte_map(ent['mem'])
        chg = byte_map(ext['changed'])
        mem1 = {**mem0, **chg}
        # a range the run did not touch is not in the snapshot (an unchanged buffer); a check
        # that reads it finds no window and fails
        spans = [(b, n) for b, n in WINDOWS[a.fn](ent['regs'], mem0, mem1)
                 if n > 0 and all(x in mem0 for x in range(b, b + n))]
        spans += [(c['base'], len(c['hex']) // 2) for c in ext['changed']]
        merged = []
        for b, n in sorted(spans):
            if merged and b <= merged[-1][1]:
                merged[-1][1] = max(merged[-1][1], b + n)
            else:
                merged.append([b, b + n])
        wins = []
        for lo, hi in merged:
            b0 = bytes(mem0[x] for x in range(lo, hi))
            b1 = bytes(mem1[x] for x in range(lo, hi))
            wins.append(f'({lo:#x}, {hi - lo}, {le_num(b0)}, {le_num(b1)})')
        rows.append(f"  -- {s['input']}\n  .ofLE {ent['regs']} {ext['regs']} {ext['pc']:#x}\n"
                    f"    [{', '.join(wins)}]")
    a.out.write_text(
        f'-- Generated by tools/snap_post.py --kind win from {a.snaps}. Do not edit.\n'
        'import ZesuExec.Fn.EmuSnap\n\n'
        f'namespace {a.ns}\n\n'
        f'/-- The Unicorn snapshots (`{a.snaps}`), as `Emu.ESnap` values. -/\n'
        'def snaps : List ZesuExec.Fn.Emu.ESnap := [\n' + ',\n'.join(rows) + ']\n\n'
        f'end {a.ns}\n')


def byte_map(rows):
    out = {}
    for r in rows:
        bs = bytes.fromhex(r['hex'])
        for i, b in enumerate(bs):
            out[r['base'] + i] = b
    return out


def block(a):
    """`--kind block`: see the module docstring."""
    lst = lambda xs: '[' + ', '.join(str(x) for x in xs) + ']'  # noqa: E731
    out = [f'-- Generated by tools/snap_post.py from {a.snaps}. Do not edit.\n',
           'import ZesuExec.Fn.SortBlock.Snap\n\n', f'namespace {a.ns}\nopen ZesuExec.Fn.SortBlock\n\n']
    names = []
    for f in sorted(a.snaps.glob('*.json')):
        s = json.loads(f.read_text())
        assert s['fn'] == a.fn and s['stop'] == 'returned', f
        ent, ext = s['entry'], s['exit']
        mem0 = byte_map(ent['mem'])
        mem1 = {**mem0, **byte_map(ext['changed'])}
        regs0, regs1 = ent['regs'], ext['regs']
        p, n, e = regs0[9], regs0[10], a.elem
        el = lambda mem, i: int.from_bytes(bytes(mem[p + e * i + o] for o in range(e)), 'little')  # noqa: E731
        j = len(names)
        parts = {}
        for side, mem in (('b', mem0), ('a', mem1)):
            xs = [el(mem, i) for i in range(n)]
            chunks = [xs[k:k + 256] for k in range(0, len(xs), 256)]
            for k, ch in enumerate(chunks):
                out.append(f'set_option maxRecDepth 8000 in\ndef snap{j}_{side}{k} : List Nat := {lst(ch)}\n\n')
            parts[side] = ' ++ '.join(f'snap{j}_{side}{k}' for k in range(len(chunks))) or '[]'
        runs = [(c['base'], len(c['hex']) // 2) for c in ext['changed']]
        names.append(f'snap{j}')
        out.append(f'set_option maxRecDepth 8000 in\n/-- Snapshot `{s["input"]}` (len {n}). -/\n'
                   f'def snap{j} : Snap :=\n  {{ regs0 := {lst(regs0)},\n    regs1 := {lst(regs1)},\n'
                   f'    pc1 := {ext["pc"]},\n    before := {parts["b"]},\n    after := {parts["a"]},\n'
                   '    changed := [' + ', '.join(f'({b}, {k})' for b, k in runs) + '] }\n\n')
    out.append(f'/-- The Unicorn snapshots (`{a.snaps}`), as `Snap` values. -/\n')
    out.append('def snaps : List Snap := [' + ', '.join(names) + ']\n\n')
    out.append(f'end {a.ns}\n')
    a.out.write_text(''.join(out))


def dtf(a):
    """`--kind dtf`: see the module docstring."""
    u64 = lambda mem, x: int.from_bytes(bytes(mem[x + j] for j in range(8)), 'little')  # noqa: E731
    lst = lambda xs: '[' + ', '.join(str(x) for x in xs) + ']'  # noqa: E731
    out = [f'-- Generated by tools/snap_post.py from {a.snaps}. Do not edit.\n',
           'import ZesuExec.Fn.DTF.Snap\n\n', f'namespace {a.ns}\n\n']
    names = []
    for f in sorted(a.snaps.glob('*.json')):
        s = json.loads(f.read_text())
        assert s['fn'] == a.fn and s['stop'] == 'returned', f
        ent, ext = s['entry'], s['exit']
        mem0 = byte_map(ent['mem'])
        chg = byte_map(ext['changed'])
        mem1 = {**mem0, **chg}
        regs0, regs1 = ent['regs'], ext['regs']
        res, inp, n = regs0[9], regs0[12], regs0[13]
        payload = [mem0[inp + j] for j in range(n)]
        runs = [(res, 0x128)]
        if mem1[res + 0x120] == 0 and mem1[res + 0x121] == 0:
            for off, size in ((0xc0, 1), (0xe0, 32), (0xf0, 0x90)):
                p, k = u64(mem1, res + off), u64(mem1, res + off + 8)
                if k:
                    runs.append((p, size * k))
            p, k = u64(mem1, res + 0xd0), u64(mem1, res + 0xd8)
            if k:
                runs.append((p, 40 * k))
                for e in range(k):
                    kp, kn = u64(mem1, p + 40 * e), u64(mem1, p + 40 * e + 8)
                    if kn:
                        runs.append((kp, 32 * kn))
        segs = [(b, [mem1[b + j] for j in range(size)]) for b, size in runs]
        j = len(names)
        names.append(f'snap{j}')
        out.append(f'set_option maxRecDepth 8000 in\n/-- Snapshot `{s["input"]}`. -/\n'
                   f'def snap{j} : Snap :=\n  {{ regs0 := {lst(regs0)},\n    regs1 := {lst(regs1)},\n'
                   f'    pc1 := {ext["pc"]},\n    payload := {lst(payload)},\n'
                   '    segs := [' + ', '.join(f'({b}, {lst(bs)})' for b, bs in segs) + '],\n'
                   f'    changed := {lst(sorted(chg))} }}\n\n')
    out.append('/-- The Unicorn snapshots (`test/snapshots/DTF`), as `Snap` values. -/\n')
    out.append('def snaps : List Snap := [' + ', '.join(names) + ']\n\n')
    out.append(f'end {a.ns}\n')
    a.out.write_text(''.join(out))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--fn', required=True)
    ap.add_argument('--ns', required=True)
    ap.add_argument('--kind', choices=['rotate', 'merge', 'keyed', 'lessthan', 'swap', 'dtf', 'block',
                                       'win'],
                    default='rotate')
    ap.add_argument('--elem', type=int,
                    help='element size (rotate, swap, block; merge: default 32, keyed: 32)')
    ap.add_argument('--off', type=int, default=80, help='key field offset (lessthan)')
    ap.add_argument('--mod', help='module under ZesuExec.Fn holding Snap and SnapOk')
    ap.add_argument('--snaps', type=Path, required=True)
    ap.add_argument('--out', type=Path, required=True)
    a = ap.parse_args()
    if a.kind == 'win':
        return win(a)
    if a.kind == 'block':
        if a.elem is None:
            ap.error('--elem is required for --kind block')
        return block(a)
    if a.kind == 'dtf':
        return dtf(a)
    if a.kind in ('rotate', 'swap') and a.elem is None:
        ap.error(f'--elem is required for --kind {a.kind}')
    u64 = lambda mem, x: int.from_bytes(bytes(mem[x + j] for j in range(8)), 'little')  # noqa: E731
    items = []
    for f in sorted(a.snaps.glob('*.json')):
        s = json.loads(f.read_text())
        assert s['fn'] == a.fn and s['stop'] == 'returned', f
        ent, ext = s['entry'], s['exit']
        mem0 = byte_map(ent['mem'])
        chg = byte_map(ext['changed'])
        mem1 = {**mem0, **chg}
        regs0, regs1 = ent['regs'], ext['regs']
        if a.kind == 'lessthan':
            key = lambda q: [mem0[q + a.off + j] for j in range(20)]  # noqa: E731
            items.append((s['input'], regs0, regs1, ext['pc'], key(regs0[9]), key(regs0[10]),
                          sorted(chg)))
            continue
        if a.kind == 'swap':
            el = lambda mem, q: [mem[q + j] for j in range(a.elem)]  # noqa: E731
            items.append((s['input'], regs0, regs1, ext['pc'], el(mem0, regs0[9]), el(mem0, regs0[10]),
                          el(mem1, regs0[9]), el(mem1, regs0[10]), sorted(chg)))
            continue
        if a.kind in ('merge', 'keyed'):
            p = regs0[9]
            rng = (u64(mem0, regs0[10]), u64(mem0, regs0[10] + 8),
                   u64(mem0, regs0[11]), u64(mem0, regs0[11] + 8))
            size = (a.elem or 32) * rng[3]
        else:
            p, n = regs0[9], regs0[10]
            rng, size = None, n * a.elem
        before = [mem0[p + j] for j in range(size)]
        after = [mem1[p + j] for j in range(size)]
        keys = None
        if a.kind == 'keyed':
            sl = sorted({(u64(mem0, p + 32 * e), u64(mem0, p + 32 * e + 8)) for e in range(rng[3])})
            keys = [(q, n, [mem0[q + j] for j in range(n)]) for q, n in sl]
        items.append((s['input'], regs0, regs1, ext['pc'], rng, before, after, sorted(chg), keys))
    lst = lambda xs: '[' + ', '.join(str(x) for x in xs) + ']'  # noqa: E731
    mod = a.mod or {'rotate': 'Rotate', 'lessthan': 'BaLessThan'}.get(a.kind, 'MergeInPlace')
    with open(a.out, 'w') as o:
        o.write(f'-- Generated by tools/snap_post.py from {a.snaps}. Do not edit.\n')
        o.write(f'import ZesuExec.Fn.{mod}.Snap\n\n')
        o.write(f'namespace {a.ns}\nopen ZesuExec.Fn.{mod}\n\n')
        for j, item in enumerate(items):
            if a.kind == 'lessthan':
                i, r0, r1, pc, ka, kb, c = item
                o.write(f'/-- Snapshot `{i}`. -/\n'
                        f'def snap{j} : Snap :=\n  {{ regs0 := {lst(r0)},\n    regs1 := {lst(r1)},\n'
                        f'    pc1 := {pc},\n    ka := {lst(ka)},\n    kb := {lst(kb)},\n'
                        f'    changed := {lst(c)} }}\n\n')
                continue
            if a.kind == 'swap':
                i, r0, r1, pc, ea, eb, ea1, eb1, c = item
                o.write(f'/-- Snapshot `{i}`. -/\n'
                        f'def snap{j} : Snap :=\n  {{ regs0 := {lst(r0)},\n    regs1 := {lst(r1)},\n'
                        f'    pc1 := {pc},\n    ea := {lst(ea)},\n    eb := {lst(eb)},\n'
                        f'    ea1 := {lst(ea1)},\n    eb1 := {lst(eb1)},\n'
                        f'    changed := {lst(c)} }}\n\n')
                continue
            i, r0, r1, pc, rng, b, af, c, ks = item
            ranges = ('' if rng is None else
                      f'    aS := {rng[0]},\n    aE := {rng[1]},\n    bS := {rng[2]},\n    bE := {rng[3]},\n')
            # a literal of several hundred elements exceeds Lean's default elaboration depth
            o.write(f'set_option maxRecDepth 8000 in\n/-- Snapshot `{i}`. -/\n'
                    f'def snap{j} : Snap :=\n  {{ regs0 := {lst(r0)},\n    regs1 := {lst(r1)},\n'
                    f'    pc1 := {pc},\n{ranges}    before := {lst(b)},\n    after := {lst(af)},\n'
                    f'    changed := {lst(c)}')
            if ks is not None:
                o.write(',\n    keys := [' + ', '.join(f'({q}, {n}, {lst(bs)})' for q, n, bs in ks) + ']')
            o.write(' }\n\n')
        o.write('/-- The Unicorn snapshots (`test/snapshots`), as `Snap` values. -/\n')
        o.write('def snaps : List Snap := [' + ', '.join(f'snap{j}' for j in range(len(items))))
        o.write(']\n\n')
        o.write(f'end {a.ns}\n')


if __name__ == '__main__':
    main()
