#!/usr/bin/env python3
"""Check a candidate proof of one proof item (programme plan S26 step 2).

    python3 P/tools/prove_item.py --fn F --item I --proof <file>

The candidate is the text that follows `:=` (a term or `by ...`; for a configuration item the
definition's body). It goes into a scratch copy of the item's module (cut after the item; a
configuration item keeps its module and the copy's `Leaves.lean`), which `lake env lean`
elaborates under the memory fence. Prints `ok`, or the error text with line numbers relative to
the candidate file. A candidate that fails `tools/forbidden.sh` is rejected before Lean runs (a
failed attempt). `ok` needs: no error, no `sorry`, no banned word in the candidate, and
`#print axioms` of the item listing only `propext`, `Classical.choice`, `Quot.sound`.

Attempt budget: with `--attempts-log PATH`, every call appends one JSON row (fn, item, ok, wall
seconds, time, `--tag` as a label); with `--max-attempts N` a call refuses once N non-original rows
exist for the item in that log, whatever their tag (one log per replay run). `--original` checks
the item's existing proof (tool self-test; never given to a prover). `--pack FILE` records the goal
pack the prover worked from: its path and SHA-256 go into the attempt row (`pack`, `pack_sha256`),
so `zmap replay audit` and the replay rows can tie each attempt to the text the prover was given.
"""
import argparse
import datetime
import fcntl
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from zmap import pack  # noqa: E402

FORBIDDEN = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'forbidden.sh')


def _attempts(path, it):
    try:
        with open(path) as fh:
            rows = [json.loads(x) for x in fh if x.strip()]
    except FileNotFoundError:
        return 0
    return sum(1 for r in rows if r.get('item') == it['name'] and not r.get('original'))


def _log(path, row):
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    with open(path, 'a') as fh:
        fcntl.flock(fh, fcntl.LOCK_EX)
        fh.write(json.dumps(row) + '\n')
        fcntl.flock(fh, fcntl.LOCK_UN)


def forbidden(candidate):
    """tools/forbidden.sh's report on the candidate text, or None when it passes."""
    with tempfile.NamedTemporaryFile('w', suffix='.lean', prefix='candidate-') as fh:
        fh.write(candidate)
        fh.flush()
        r = subprocess.run([FORBIDDEN, fh.name], capture_output=True, text=True)
    if r.returncode == 0:
        return None
    return (r.stdout + r.stderr).replace(fh.name, 'candidate').strip() or f'exit {r.returncode}'


def check(it, candidate, timeout=900):
    """(ok, report text, wall seconds). A candidate failing tools/forbidden.sh is rejected before
    Lean runs (plan S30.1 step 5); the caller logs it as a failed attempt like any other."""
    bad = forbidden(candidate)
    if bad:
        return False, f'rejected by tools/forbidden.sh:\n{bad}', 0.0
    m = pack.BANNED.search(candidate)
    if m:
        return False, f'rejected: the candidate contains `{m.group(0)}`', 0.0
    src, first = pack.scratch_source(it, candidate)
    path = pack.write_scratch(src, it['name'])
    try:
        msgs, _, wall = pack.run_lean(path, timeout)
    finally:
        os.unlink(path)
    n_cand = candidate.rstrip().count('\n') + 1
    errs, axioms = [], None
    for msg in msgs:
        sev, d = msg.get('severity'), msg.get('data', '')
        line = (msg.get('pos') or {}).get('line', 0)
        if sev == 'information' and 'depends on axioms' in d:
            axioms = set(re.findall(r'[\w.]+', d.split('depends on axioms:')[1]))
            continue
        if sev == 'information' and 'does not depend on any axioms' in d:
            axioms = set()
            continue
        if sev == 'warning' and 'sorry' in d:
            sev = 'error'
        if sev != 'error':
            continue
        rel = line - first + 1
        if 1 <= rel <= n_cand:
            where = f'candidate line {rel}, col {(msg.get("pos") or {}).get("column", 0)}'
        elif line > first:
            where = 'after the candidate (a later proof of the module that uses this item)'
        else:
            where = 'before the candidate (module context)'
        errs.append(f'{where}: {d.strip()}')
    if not errs and it['kind'] != 'config':
        if axioms is None:
            errs.append('no `#print axioms` output: the item was not declared')
        elif not axioms <= pack.OK_AXIOMS:
            errs.append('axioms beyond propext, Classical.choice, Quot.sound: '
                        + ', '.join(sorted(axioms - pack.OK_AXIOMS)))
    if errs:
        txt = '\n\n'.join(errs)
        return False, txt[:6000] + ('\n… (truncated)' if len(txt) > 6000 else ''), wall
    return True, 'ok', wall


def main(argv=None):
    p = argparse.ArgumentParser(prog='prove_item.py', description=__doc__.split('\n\n')[0])
    p.add_argument('--fn', required=True)
    p.add_argument('--item', required=True)
    g = p.add_mutually_exclusive_group(required=True)
    g.add_argument('--proof', help='file with the candidate (text after `:=`)')
    g.add_argument('--original', action='store_true', help='check the existing proof')
    p.add_argument('--attempts-log')
    p.add_argument('--max-attempts', type=int)
    p.add_argument('--tag', default='')
    p.add_argument('--pack', help='goal pack the candidate was written from (provenance record)')
    p.add_argument('--timeout', type=int, default=900)
    p.add_argument('--json', action='store_true')
    a = p.parse_args(argv)
    its = pack.items(pack.load_status(), pack.stems(), with_open=True)
    try:
        it = pack.resolve(its, a.fn, a.item)
    except KeyError as e:
        sys.exit(f'prove_item: {e}')
    if a.original:
        lines = pack.read_lines(it['file'])
        cand = pack.split_at_body(lines, *it['lines'])[1].lstrip(' ')
    else:
        with open(a.proof) as fh:
            cand = fh.read()
    if a.attempts_log and a.max_attempts is not None \
            and _attempts(a.attempts_log, it) >= a.max_attempts:
        print(f'refused: {a.max_attempts} attempts used for {it["name"]}')
        sys.exit(3)
    prov = {}
    if a.pack:
        with open(a.pack, 'rb') as fh:
            prov = {'pack': os.path.abspath(a.pack),
                    'pack_sha256': hashlib.sha256(fh.read()).hexdigest()}
    ok, txt, wall = check(it, cand, a.timeout)
    if a.attempts_log:
        _log(a.attempts_log, {'ts': datetime.datetime.now(datetime.timezone.utc).strftime(
            '%Y-%m-%dT%H:%M:%SZ'), 'fn': it['fn'], 'item': it['name'], 'tag': a.tag, 'ok': ok,
            'wall_s': round(wall, 1), 'original': a.original, **prov})
    if a.json:
        print(json.dumps({'item': it['name'], 'ok': ok, 'report': txt, 'wall_s': round(wall, 1)}))
    else:
        print(txt)
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
