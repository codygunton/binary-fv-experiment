#!/usr/bin/env python3
"""Plan rule 24: after a change to `ZesuExec/Image/*`, build the image-sensitive modules.

Checks first that every read-only range in `tools/gen_image.sh` is at most 32 bytes (except the
`legacy_rodata` ranges of `map/image_sensitive.json`, which predate the rule) and that the
decode-table count in `ZesuExec/Test/Decode.lean` equals the table in `Image/Expected.lean`; then
builds each module of `map/image_sensitive.json` one at a time, each under the fence
(`systemd-run ... MemoryMax=48G`). Exits 0 iff every check and build passes.
"""
import json
import os
import re
import subprocess
import sys

P = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# One module per job; lake still builds that module's stale imports in parallel, so each job runs
# under the full-build lock at rule 13's 64 GiB (a 48 GiB fence killed C10553/Plan's rebuild).
FENCE = ['/usr/bin/flock', '/home/cody/.cache/zesu-tmp/fullbuild.lock', 'systemd-run', '--user',
         '--scope', '--slice=zesuworkloads.slice', '-p', 'MemoryMax=64G', '-q', '--']
MAX_RODATA = 32


def rodata_sizes(text):
    m = re.search(r'--rodata(.*?)--out', text, re.S)
    return [(a, int(n)) for a, n in re.findall(r'(0x[0-9a-f]+):(\d+)', m.group(1))] if m else []


def main():
    fails = []
    with open(os.path.join(P, 'map', 'image_sensitive.json')) as f:
        cfg = json.load(f)
    legacy = set(cfg.get('legacy_rodata', []))
    with open(os.path.join(P, 'tools', 'gen_image.sh')) as f:
        big = [(a, n) for a, n in rodata_sizes(f.read())
               if n > MAX_RODATA and f'{a}:{n}' not in legacy]
    for a, n in big:
        fails.append(f'rodata range {a}:{n} exceeds {MAX_RODATA} bytes; emit it in segments')
    with open(os.path.join(P, 'ZesuExec', 'Image', 'Expected.lean')) as f:
        # entries of the `table_<n>` parts only (`ctable` holds the compressed words)
        parts = re.findall(r'^def table_\d+ .*?(?=^def |\Z)', f.read(), re.S | re.M)
        count = sum(len(re.findall(r'\(0x[0-9a-f]*, 0x[0-9a-f]*, "', p)) for p in parts)
    with open(os.path.join(P, 'ZesuExec', 'Test', 'Decode.lean')) as f:
        m = re.search(r'decode_table_size : Expected\.table\.length = (\d+)', f.read())
    if not m or int(m.group(1)) != count:
        fails.append(f'decode_table_size is {m and m.group(1)}, Expected.lean has {count}')
    for mod in cfg['modules']:
        r = subprocess.run(FENCE + ['lake', 'build', '+' + mod], cwd=P, capture_output=True,
                           text=True)
        ok = r.returncode == 0
        print(f'{"PASS" if ok else "FAIL"} {mod}', flush=True)
        if not ok:
            errs = [ln for ln in r.stdout.splitlines() if ln.startswith('error')]
            print('\n'.join(errs[:5]))
            fails.append(f'{mod} does not build')
    for x in fails:
        print('FAIL', x)
    print('imagecheck:', 'PASS' if not fails else f'FAIL ({len(fails)})')
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())
