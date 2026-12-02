#!/usr/bin/env python3
"""Split `Runs` files so that their `sym_run` commands elaborate in parallel (plan S38.2 item 2).

A `Runs` file (`ZesuExec/Fn/**/<P>Runs<S>.lean`) holds the definitions its runs share, then one
`sym_run` command per cut point, each preceded by its own `--` comments. Lean elaborates a
module's commands one after another, so the runs of one file check on one thread. When the runs
of a file take more than `LIMIT` seconds, this script renders it as

  `<P>RunDefs<S>.lean`      everything but the runs (imports, doc, definitions), unchanged;
  `<P>Run<S>/R<k>.lean`     consecutive runs of at most `BUDGET` seconds each, importing it;
  `<P>Runs<S>.lean`         imports of the two above, so no importer changes.

Seconds per run come from `map/runtimes.json`, which `times` writes: S37's per-command times
(`map/buildprofile/decltime/commands.tar.gz`, measured at `PROFILE_COMMIT`, keyed by run name);
for runs without one, the measured time of the module that holds them (`map/build.json`, or
`map/buildprofile/s33_c9057.json` for a file changed after `PROFILE_COMMIT`, or after a split
the part module, from `map/build.json` or a Lake log), less what is known, shared equally.
A split file keeps its parts while each fits in `LIMIT`; otherwise it is partitioned again.

  python3 tools/splitruns.py times [--lake-log LOG…]  # (re)write map/runtimes.json
  python3 tools/splitruns.py split [FILE…]    # render every Runs file (default) or the FILEs
  python3 tools/splitruns.py join FILE…       # back to one file, to edit runs by hand
  python3 tools/splitruns.py split --check    # fail when a rendered file would change

The definitions file is the original text; the run files are rendered and are not edited by
hand: `join`, edit, `split`. A Runs file that a sortnet generator rewrites is split again after.
Run from `exec-spike/`.
"""
import argparse
import glob
import io
import json
import math
import os
import re
import subprocess
import sys
import tarfile

PACKAGE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TIMES = 'map/runtimes.json'
BUILD = 'map/build.json'
DECLTIME = 'map/buildprofile/decltime/commands.tar.gz'
S33 = 'map/buildprofile/s33_c9057.json'
PROFILE_COMMIT = '2d53c3d2'   # the tree S37 profiled (BUILDPROFILE.md, first line)
LIMIT = 120.0                 # S38.8: a command, and S38.2: a run file, at most 120 s
BUDGET = 100.0                # target per run file: LIMIT less import and estimate error
IMPORT_S = 1.0                # a run file's import and definitions, beside its runs
MIN_RUN_S = 1.0

RUNS_NAME = re.compile(r'^(?P<p>[A-Za-z0-9]*)Runs(?P<s>[0-9]*)\.lean$')
SYM_RUN = re.compile(r'^sym_run\s+(?P<name>[^\s:]+)\s*:=')
SCOPE = re.compile(r'^(namespace|section)\b\s*(\S*)')
OPEN = re.compile(r'^open\b(?!.*\bin\s*$)')
END = re.compile(r'^end\b\s*(\S*)\s*$')
SECTION_DOC = re.compile(r'^/-!.*-/\s*$')


def rel(path):
    return os.path.relpath(os.path.abspath(path), PACKAGE).replace(os.sep, '/')


def module(relpath):
    return relpath[:-len('.lean')].replace('/', '.')


def names(relpath):
    """(definitions file, run directory) of a Runs file, package-relative."""
    d, b = os.path.split(relpath)
    m = RUNS_NAME.match(b)
    return f"{d}/{m['p']}RunDefs{m['s']}.lean", f"{d}/{m['p']}Run{m['s']}"


def read(relpath):
    with open(os.path.join(PACKAGE, relpath)) as fh:
        return fh.read()


def is_split(relpath):
    return os.path.exists(os.path.join(PACKAGE, names(relpath)[0]))


def runs_files():
    out = []
    for p in sorted(glob.glob(os.path.join(PACKAGE, 'ZesuExec/Fn/**/*.lean'), recursive=True)):
        r = rel(p)
        if RUNS_NAME.match(os.path.basename(r)) and not re.search(r'Run[0-9]*/R[0-9]+\.lean$', r):
            out.append(r)
    return out


# ------------------------------------------------------------------------------ parsing

class Unsplittable(Exception):
    """A Runs file whose runs this script cannot move apart (e.g. definitions between runs
    that name earlier runs' leaves); left as it is when its runs fit in `LIMIT`."""


class Parsed:
    """A monolithic Runs file: `head` lines (all but the runs), `blocks` (the runs, each with
    its leading comments and blank lines), `tail` (the closing `end` lines), and the scope
    (`namespace`/`section` and `open` lines) in force at the runs."""

    def __init__(self, text, where):
        lines = text.split('\n')
        if lines and lines[-1] == '':
            lines.pop()
        first = next((i for i, l in enumerate(lines) if SYM_RUN.match(l)), None)
        if first is None:
            raise Unsplittable(f'{where}: no sym_run')
        start = first
        while start > 0 and lines[start - 1].startswith('--'):
            start -= 1
        self.head = lines[:start]
        self.scopes, self.opens = [], []
        for l in self.head:
            if (m := SCOPE.match(l)):
                self.scopes.append((m[1], m[2]))
                self.opens.append([])
            elif (m := END.match(l)) and self.scopes:
                self.scopes.pop()
                self.opens.pop()
            elif OPEN.match(l):
                if not self.opens:
                    raise Unsplittable(f'{where}: `open` outside a namespace')
                self.opens[-1].append(l)
            elif re.match(r'^(set_option|variable|universe|local|scoped|attribute|'
                          r'noncomputable section|private)\b', l) and not l.rstrip().endswith(' in'):
                # scope state this script does not carry into the run files
                raise Unsplittable(f'{where}: unsupported scope command before the runs: {l}')
        self.blocks, cur, i = [], [], start
        tail_from = None
        while i < len(lines):
            l = lines[i]
            if SYM_RUN.match(l):
                cur.append(l)
                i += 1
                while i < len(lines) and lines[i][:1] in (' ', '\t') and lines[i].strip():
                    cur.append(lines[i])
                    i += 1
                self.blocks.append(cur)
                cur = []
                continue
            if END.match(l):
                tail_from = i
                break
            if l.strip() == '' or l.startswith('--') or SECTION_DOC.match(l):
                cur.append(l)
                i += 1
                continue
            raise Unsplittable(f'{where}:{i + 1}: not a run, comment or `end` after the first run: {l}')
        if tail_from is None:
            raise Unsplittable(f'{where}: no closing `end`')
        if any(x.strip() for x in cur):
            raise Unsplittable(f'{where}: comments after the last run')
        self.tail = [x for x in lines[tail_from:] if x.strip()]
        want = [f'end {n}'.rstrip() for _, n in reversed(self.scopes)]
        if self.tail != want:
            raise Unsplittable(f'{where}: closing lines {self.tail} are not {want}')
        self.name = [SYM_RUN.match(next(x for x in b if SYM_RUN.match(x)))['name'] for b in self.blocks]
        while self.head and not self.head[-1].strip():
            self.head.pop()
        self.generated = bool(re.search(r'[Gg]enerated by\b|\bgenerated \(', '\n'.join(lines[:6])))

    def text(self):
        body = []
        for b in self.blocks:
            body += b
        return '\n'.join(self.head + [''] + body + [''] + self.tail) + '\n'


def strip_blank(block):
    i = 0
    while i < len(block) and not block[i].strip():
        i += 1
    return block[i:]


def joined_text(relpath):
    """The monolithic text of a Runs file, joining a split one."""
    if not is_split(relpath):
        return read(relpath)
    defs, rdir = names(relpath)
    head = read(defs).rstrip('\n').split('\n')
    while head and END.match(head[-1]):
        head.pop()
    while head and not head[-1].strip():
        head.pop()
    body, tail = [], None
    for k in range(1, 10 ** 6):
        p = f'{rdir}/R{k}.lean'
        if not os.path.exists(os.path.join(PACKAGE, p)):
            break
        lines = read(p).rstrip('\n').split('\n')
        b = lines.index(BODY_MARK) + 1
        e = len(lines)
        while END.match(lines[e - 1]):
            e -= 1
        tail = lines[e:]
        part = lines[b:e]
        while part and not part[-1].strip():
            part.pop()
        body += part
    return '\n'.join(head + [''] + body + [''] + (tail or [])) + '\n'


# ------------------------------------------------------------------------------ rendering

BODY_MARK = '-- (runs)'


def partition(costs, budget):
    """Consecutive groups of `costs`: the fewest groups whose sums are at most `budget` (one
    run above it gets a group of its own), balanced to the smallest largest sum."""
    k, s = 0, None
    for c in costs:
        if s is None or s + c > budget:
            k, s = k + 1, c
        else:
            s += c
    n = len(costs)
    pre = [0.0]
    for c in costs:
        pre.append(pre[-1] + c)
    INF = float('inf')
    # best[j][i]: smallest largest sum splitting costs[:i] into j groups
    best = [[INF] * (n + 1) for _ in range(k + 1)]
    cut = [[0] * (n + 1) for _ in range(k + 1)]
    best[0][0] = 0.0
    for j in range(1, k + 1):
        for i in range(j, n + 1):
            for m in range(j - 1, i):
                v = max(best[j - 1][m], pre[i] - pre[m])
                if v < best[j][i]:
                    best[j][i], cut[j][i] = v, m
    bounds, i = [], n
    for j in range(k, 0, -1):
        bounds.append((cut[j][i], i))
        i = cut[j][i]
    return list(reversed(bounds))


def render(relpath, parsed, secs, keep=None):
    """{path: text} of the split layout, or of the one file when it needs no split. `keep`: the
    run counts of the present parts, kept while every part fits in `LIMIT` (no churn)."""
    costs = [secs.get(n) for n in parsed.name]
    missing = [n for n, c in zip(parsed.name, costs) if c is None]
    if missing:
        raise SystemExit(f'{relpath}: no time for {", ".join(missing[:5])}… (run `times`)')
    groups = None
    if keep and sum(keep) == len(costs):
        bounds, a = [], 0
        for c in keep:
            bounds.append((a, a + c))
            a += c
        if all(sum(costs[x:y]) <= LIMIT for x, y in bounds):
            groups = bounds
    if groups is None:
        if sum(costs) <= LIMIT:
            return {relpath: parsed.text()}
        groups = partition(costs, BUDGET)
    defs, rdir = names(relpath)
    out = {defs: '\n'.join(parsed.head + [''] + parsed.tail) + '\n'}
    scope = []
    for (kind, n), opens in zip(parsed.scopes, parsed.opens):
        scope.append(f'{kind} {n}'.rstrip())
        scope += opens
    base = os.path.basename(relpath)
    gen = (['The runs are generated by the generator named in that file\'s header.']
           if parsed.generated else [])
    for k, (a, b) in enumerate(groups, 1):
        body = []
        for blk in parsed.blocks[a:b]:
            body += strip_blank(blk) if not body else blk
        doc = [f'/-! Runs `{parsed.name[a]}` … `{parsed.name[b - 1]}` of `{base}`, part {k} of '
               f'{len(groups)}; definitions in',
               f'`{os.path.basename(defs)}`.'] + gen + [
               'Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/']
        out[f'{rdir}/R{k}.lean'] = '\n'.join(
            [f'import {module(defs)}', ''] + doc + [''] + scope + ['', BODY_MARK] + body + [''] +
            parsed.tail) + '\n'
    imports = [f'import {module(defs)}'] + [f'import {module(f"{rdir}/R{k}.lean")}'
                                             for k in range(1, len(groups) + 1)]
    out[relpath] = '\n'.join(imports + [
        '',
        f'/-! The runs of `{base}`, split for parallel elaboration (plan S38.2): definitions in',
        f'`{os.path.basename(defs)}`, runs in `{os.path.basename(rdir)}/R1.lean` … '
        f'`R{len(groups)}.lean`.',
        'Rendered by `python3 tools/splitruns.py split`; edit with `join` and `split`. -/']) + '\n'
    return out


def current_files(relpath):
    """Package-relative paths of a Runs file's present layout."""
    if not is_split(relpath):
        return [relpath]
    defs, rdir = names(relpath)
    return [relpath, defs] + sorted(rel(p) for p in glob.glob(os.path.join(PACKAGE, rdir, 'R*.lean')))


def load_times():
    p = os.path.join(PACKAGE, TIMES)
    if not os.path.exists(p):
        return {}
    with open(p) as fh:
        return json.load(fh)['files']


def go_split(a):
    times = load_times()
    files = [rel(f) for f in a.files] if a.files else runs_files()
    stale = []
    for f in files:
        entry = times.get(f, {})
        if 'unsplittable' in entry:
            if is_split(f):
                raise SystemExit(f'{f}: split, but `times` found it unsplittable')
            continue
        parsed = Parsed(joined_text(f), f)
        keep = None
        if is_split(f):
            keep = [len(Parsed(read(p).replace(BODY_MARK, ''), p).name) for p in
                    sorted(current_files(f)[2:], key=lambda p: int(re.search(r'R(\d+)\.lean$', p)[1]))]
        want = render(f, parsed, entry.get('runs', {}), keep)
        have = current_files(f)
        for p in have:
            if p not in want:
                stale.append(p)
                if not a.check:
                    os.remove(os.path.join(PACKAGE, p))
        for p, t in want.items():
            q = os.path.join(PACKAGE, p)
            if os.path.exists(q) and read(p) == t:
                continue
            stale.append(p)
            if not a.check:
                os.makedirs(os.path.dirname(q), exist_ok=True)
                with open(q, 'w') as fh:
                    fh.write(t)
        if not a.check:
            rd = os.path.join(PACKAGE, names(f)[1])
            if os.path.isdir(rd) and not os.listdir(rd):
                os.rmdir(rd)
    for p in stale:
        print(('stale: ' if a.check else 'wrote: ') + p)
    return 1 if a.check and stale else 0


def go_join(a):
    for f in a.files:
        f = rel(f)
        t = Parsed(joined_text(f), f).text()
        for p in current_files(f):
            if p != f:
                os.remove(os.path.join(PACKAGE, p))
        rd = os.path.join(PACKAGE, names(f)[1])
        if os.path.isdir(rd) and not os.listdir(rd):
            os.rmdir(rd)
        with open(os.path.join(PACKAGE, f), 'w') as fh:
            fh.write(t)
        print('wrote: ' + f)
    return 0


# ------------------------------------------------------------------------------ times

def git_show(commit, relpath):
    top = subprocess.run(['git', 'rev-parse', '--show-prefix'], cwd=PACKAGE, capture_output=True,
                         text=True, check=True).stdout.strip()
    p = subprocess.run(['git', 'show', f'{commit}:{top}{relpath}'], cwd=PACKAGE,
                       capture_output=True, text=True)
    return p.stdout if p.returncode == 0 else None


def changed_since(commit, relpath):
    return subprocess.run(['git', 'diff', '--quiet', commit, '--', relpath], cwd=PACKAGE).returncode != 0


def decltime():
    """{Runs file: {run: seconds}} from S37's per-command times, by the text at PROFILE_COMMIT."""
    out = {}
    with tarfile.open(os.path.join(PACKAGE, DECLTIME)) as tf:
        for m in tf.getmembers():
            if not m.isfile() or not m.name.endswith('.decls.jsonl'):
                continue
            f = os.path.basename(m.name)[:-len('.decls.jsonl')].replace('_', '/') + '.lean'
            if not RUNS_NAME.match(os.path.basename(f)):
                continue
            old = git_show(PROFILE_COMMIT, f)
            if old is None:
                continue
            src = old.split('\n')
            runs = {}
            for line in tf.extractfile(m).read().decode().splitlines():
                r = json.loads(line)
                if r.get('kind', '').endswith('symRunCmd'):
                    n = SYM_RUN.match(src[r['line'] - 1])
                    if n is None:
                        raise SystemExit(f'{f}:{r["line"]}: DeclTime line is not a sym_run at {PROFILE_COMMIT}')
                    runs[n['name']] = round(r['ms'] / 1000, 2)
            out[f] = runs
    return out


LAKE_BUILT = re.compile(r'\[\d+/\d+\] Built (\S+) \((\d+(?:\.\d+)?)(ms|s)\)')


def module_times(logs=()):
    """{module: (seconds, source)} measured for whole modules: `map/build.json`, then the
    `Built M (t)` lines of Lake logs given with `--lake-log` (later ones win)."""
    with open(os.path.join(PACKAGE, BUILD)) as fh:
        b = json.load(fh)
    out = {m['module']: (m.get('cpu_s') or m['wall_s'], m.get('source', 'build'))
           for m in b['modules'] if m.get('ok', True) and m.get('wall_s') is not None}
    for log in logs:
        with open(log, encoding='utf-8', errors='replace') as fh:
            for m in LAKE_BUILT.finditer(fh.read()):
                out[m[1]] = (float(m[2]) / (1000 if m[3] == 'ms' else 1), 'lake log')
    return out


def go_times(a):
    old = load_times()
    dt = decltime()
    mods = module_times(a.lake_log)
    s33 = {}
    if os.path.exists(os.path.join(PACKAGE, S33)):
        with open(os.path.join(PACKAGE, S33)) as fh:
            s33 = {x['mod']: x['user'] for x in json.load(fh) if x.get('rc') == 0}
    files = {}
    for f in runs_files():
        try:
            parsed = Parsed(joined_text(f), f)
        except Unsplittable as e:
            total = mods.get(module(f), (None,))[0]
            if total is None or total > LIMIT:
                raise SystemExit(f'{e} (module {total} s, above {LIMIT:.0f} s or unmeasured)')
            files[f] = {'total_s': total, 'unsplittable': str(e)}
            continue
        known = {n: dt[f][n] for n in parsed.name if n in dt.get(f, {})}
        prev = old.get(f, {}).get('runs', {})
        est = {n: prev[n] for n in parsed.name if n in prev and n not in known}
        notes = []
        # groups of runs with a measured module time: the parts when split, else the file
        groups = []
        if is_split(f):
            defs, rdir = names(f)
            for p in current_files(f)[2:]:
                ns = [n for n in Parsed(read(p).replace(BODY_MARK, ''), p).name]
                if module(p) in mods and mods[module(p)][1] != 's37':
                    groups.append((ns, mods[module(p)][0], module(p)))
        elif changed_since(PROFILE_COMMIT, f):
            if module(f) in s33:
                groups.append((parsed.name, s33[module(f)], 's33_c9057.json'))
        elif module(f) in mods:
            groups.append((parsed.name, mods[module(f)][0], f'build.json ({mods[module(f)][1]})'))
        for ns, total, src in groups:
            unk = [n for n in ns if n not in known]
            if not unk:
                continue
            rest = total - IMPORT_S - sum(known[n] for n in ns if n in known)
            each = max(MIN_RUN_S, rest / len(unk))
            for n in unk:
                est[n] = round(each, 2)
            notes.append(f'{len(unk)} runs at {each:.1f} s from {src}')
        missing = [n for n in parsed.name if n not in known and n not in est]
        if missing:
            raise SystemExit(f'{f}: no measurement for {len(missing)} runs')
        runs = {n: known.get(n, est.get(n)) for n in parsed.name}
        files[f] = {'total_s': round(sum(runs.values()), 1),
                    'measured': len(known), 'estimated': len(parsed.name) - len(known),
                    'notes': notes, 'runs': runs}
    doc = {'schema': 'splitruns.v1',
           'doc': 'Seconds per sym_run (tools/splitruns.py times): S37 per-command times where '
                  'measured, else the module time less the known runs, shared equally.',
           'limit_s': LIMIT, 'budget_s': BUDGET, 'files': files}
    with open(os.path.join(PACKAGE, TIMES), 'w') as fh:
        json.dump(doc, fh, indent=1, sort_keys=False)
        fh.write('\n')
    for f, v in files.items():
        if 'unsplittable' in v:
            print(f"{v['total_s']:8.1f} s  left as is: {v['unsplittable']}")
            continue
        print(f"{v['total_s']:8.1f} s  {v['measured']:3d} measured {v['estimated']:3d} estimated  {f}")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    sub = ap.add_subparsers(dest='cmd', required=True)
    t = sub.add_parser('times')
    t.add_argument('--lake-log', action='append', default=[],
                   help='a Lake build log whose `Built` lines measure part modules')
    t.set_defaults(go=go_times)
    s = sub.add_parser('split')
    s.add_argument('files', nargs='*')
    s.add_argument('--check', action='store_true')
    s.set_defaults(go=go_split)
    j = sub.add_parser('join')
    j.add_argument('files', nargs='+')
    j.set_defaults(go=go_join)
    a = ap.parse_args(argv)
    return a.go(a)


if __name__ == '__main__':
    sys.exit(main())
