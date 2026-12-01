"""S18 whole-target run census (no proofs): `zmap census run|diag|show`.

`run` (phase A) runs `lake exe zesu-census` (compiled `ZesuExec.Census.censusGo`, the executor
`Sym.run` from a contract-free state, callees ending the leaf at the call) from every map cut
point of every target function whose forms are supported. Each function is one job fenced by
`systemd-run --scope -p MemoryMax=<mem>` and `timeout <secs>`; a job that is killed is recorded
as not finished with its last cut point and path count.

`diag` (phase B) writes a Lean file per function that evaluates the same runs inside Lean,
adds each cut point's leaves as a constant (as `sym_run` does, without the kernel theorem),
registers a census plan (`ZesuExec.Census.censusPlan`: assertion = the generic state matches,
callees with precondition `False`, postcondition `True`) and runs `leaf_diag` on every leaf,
printing its residual class and the head symbol of the first open goal. Same fences.

Both write into `P/map/census.json` (`functions`: one record per function). Agents read it
through `zmap census show`, never whole.
"""
import concurrent.futures as cf
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time

from . import elfread

SLICE = 'zesuworkloads.slice'
FORM_BLOCKERS = ('unsupported-form', 'compressed', 'misaligned-32', 'ecall')
TEXT_LO = 0x80000000
RODATA_LO = 0x8010FD80


def census_fns(m):
    """Target functions the census runs: forms supported (no form, compressed, misaligned or ecall
    blocker)."""
    out, skipped = [], []
    for f in m['functions']:
        if f['set'] != 'target':
            continue
        kinds = sorted({b['kind'] for b in f['blockers'] if b['kind'] in FORM_BLOCKERS})
        (skipped if kinds else out).append((f, kinds))
    return [f for f, _ in out], [(f, k) for f, k in skipped]


class Elf:
    def __init__(self, path):
        self.text = elfread.section_bytes(path, '.text')
        self.rodata_hex = elfread.section_bytes(path, '.rodata').hex()

    def words_hex(self, entry, size):
        b = self.text[entry - TEXT_LO: entry - TEXT_LO + size]
        n = len(b) // 4
        return ''.join(f'{int.from_bytes(b[4 * i:4 * i + 4], "little"):08x}' for i in range(n))


def write_input(path, f, elf, only=None):
    with open(path, 'w') as fh:
        fh.write(f'entry {f["entry"]}\n')
        fh.write('cuts ' + ' '.join(str(c['pc']) for c in f['cuts']) + '\n')
        if only:
            fh.write('only ' + ' '.join(str(c) for c in only) + '\n')
        fh.write(f'words {elf.words_hex(f["entry"], f["size"])}\n')
        fh.write(f'rodata {elf.rodata_hex}\n')


def fenced(cmd, mem, secs, timefile, cwd=None, out=None, watch=None, stall=None):
    """Run `cmd` in its own memory-capped scope under `timeout`; returns (exit code, seconds,
    peak RSS in MiB, stalled). Peak RSS is `/usr/bin/time`'s maximum resident set of the command.
    With `watch` and `stall`: when the file `watch` has not grown for `stall` seconds, the job is
    killed and `stalled` is true."""
    full = ['systemd-run', '--user', '--scope', f'--slice={SLICE}', '-p', f'MemoryMax={mem}',
            '-p', 'MemorySwapMax=0', '-q', '--',
            '/usr/bin/time', '-f', '%e %M', '-o', timefile,
            'timeout', '-s', 'KILL', str(secs)] + cmd
    t0 = time.monotonic()
    proc = subprocess.Popen(full, cwd=cwd, stdout=out, stderr=subprocess.STDOUT,
                            start_new_session=True)
    stalled = False
    size, seen = -1, t0
    while True:
        try:
            rc = proc.wait(timeout=5)
            break
        except subprocess.TimeoutExpired:
            pass
        if watch and stall:
            n = os.path.getsize(watch) if os.path.exists(watch) else 0
            now = time.monotonic()
            if n != size:
                size, seen = n, now
            elif now - seen > stall:
                stalled = True
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
    wall = time.monotonic() - t0
    peak = None
    try:
        with open(timefile) as fh:
            for line in fh:
                p = line.split()
                if len(p) == 2 and p[1].isdigit():
                    peak = int(p[1]) // 1024
    except OSError:
        pass
    return rc, round(wall, 2), peak, stalled


def kill_reason(rc, wall, secs):
    """`time` (the `timeout` kill), `memory` (the scope's OOM kill: the command or the scope is
    killed by a signal before the time limit), else the exit code (an error in the run)."""
    if rc == 0:
        return None
    if wall >= secs - 1:
        return 'time'
    if rc in (137, 143, -9, -15):
        return 'memory'
    return f'exit {rc}'


# ---------------------------------------------------------------- phase A: runs

def parse_run(lines):
    head, cuts, last, done = None, [], None, None
    for line in lines:
        line = line.strip()
        if not line.startswith('{'):
            continue
        try:
            r = json.loads(line)
        except ValueError:
            continue
        if 'fn' in r:
            head = r
        elif 'cut' in r:
            cuts.append(r)
            last = r
        elif 'progress' in r:
            last = r
        elif r.get('done'):
            done = r
    return head, cuts, last, done


SUM_KEYS = ('leaves', 'exact', 'at', 'call', 'callInd', 'ret', 'jumpInd', 'havoc', 'outside',
            'fuel', 'stuck', 'unreachable', 'conds', 'obligs')


def run_one(f, elf, exe, work, mem, secs):
    d = os.path.join(work, f['id'])
    os.makedirs(d, exist_ok=True)
    inp = os.path.join(d, 'input.txt')
    write_input(inp, f, elf)
    log = os.path.join(d, 'run.jsonl')
    with open(log, 'w') as out:
        rc, wall, peak, _ = fenced([exe, inp], mem, secs, os.path.join(d, 'run.time'), out=out)
    with open(log) as fh:
        head, cuts, last, done = parse_run(fh)
    rec = {'finished': bool(done) and rc == 0, 'seconds': wall, 'peak_mib': peak,
           'cuts_run': len(cuts), 'cuts': len(f['cuts'])}
    if head:
        rec['frame'] = head['frame']
        rec['fp'] = head['fp']
    tot = {k: sum(c[k] for c in cuts) for k in SUM_KEYS}
    tot['max_steps'] = max((c['max_steps'] for c in cuts), default=0)
    rec.update(tot)
    rec['per_cut'] = [[c['cut'], c['leaves'], c['exact'], c['havoc'], c['ms']] for c in cuts]
    if not rec['finished']:
        done_pcs = {c['cut'] for c in cuts}
        nxt = next((c['pc'] for c in f['cuts'] if c['pc'] not in done_pcs), None)
        rec['killed'] = kill_reason(rc, wall, secs)
        rec['last_cut'] = nxt
        rec['paths'] = (last or {}).get('paths', tot['leaves'])
        rec['last_cut_paths'] = (last or {}).get('cut_paths') if last and 'progress' in last else 0
    return rec


# ---------------------------------------------------------------- phase B: leaf_diag

DIAG_TEMPLATE = '''import ZesuExec.Vc.CensusPlan
namespace ZesuExec.Census.Run
open ZesuExec ZesuExec.Census

def fnText : Fn :=
  {{ entry := {entry}, words := ofHex 8 "{words}", cuts := [{cuts}], frame := {frame},
    fp := {fp}, calls := [{calls}] }}
def img : Image := rodataImage "{rodata}"

set_option maxRecDepth 1000000
census_diag {fn} := img, fnText{only}
'''


def write_diag(path, f, elf, frame, fp, only=None):
    """The frame and frame pointer are phase A's (`prologue`), written as literals so that no
    kernel check evaluates the prologue scan."""
    cuts = ', '.join(str(c['pc']) for c in f['cuts'])
    with open(path, 'w') as fh:
        fh.write(DIAG_TEMPLATE.format(
            entry=f['entry'], words=elf.words_hex(f['entry'], f['size']), cuts=cuts,
            rodata=elf.rodata_hex, fn='F', frame=frame, calls=direct_calls(f),
            fp='none' if fp is None else f'some {fp}',
            only=(' only [' + ', '.join(str(c) for c in only) + ']') if only else ''))


def direct_calls(f):
    """`(ret, target)` Lean pairs of the call sites with one target function."""
    out = []
    for c in f['calls']:
        if c['ret'] is not None and len(c['targets']) == 1 and c['targets'][0].startswith('f_'):
            out.append(f'({c["ret"]}, {int(c["targets"][0][2:], 16)})')
    return ', '.join(out)


CLASS = re.compile(r'class ([^\s;]+)(?: ([^\s;]+))?')


def parse_diag(lines):
    leaves, cuts, done = [], [], None
    for line in lines:
        i = line.find('{"')
        if i < 0:
            continue
        try:
            r = json.loads(line[i:])
        except ValueError:
            continue
        if 'leaf' in r:
            leaves.append(r)
        elif 'cutrun' in r:
            cuts.append(r)
        elif r.get('diag_done'):
            done = r
    return leaves, cuts, done


def residual(r):
    """(class, head) of one diag line: `auto` when leaf_diag closed the leaf."""
    if r['ok']:
        return 'auto', ''
    m = CLASS.search(r['residual'])
    if m:
        return m.group(1), m.group(2) or ''
    return 'other', r['residual'][:60]


def diag_one(f, run, elf, lean_env, work, mem, secs, leaf_secs, stall):
    """leaf_diag on every leaf of `f`, within `secs` in total. A leaf whose hang the per-leaf
    cancel token does not reach (no output for `stall` seconds) is recorded as class `timeout`
    head `hang`, and the job restarts after it (`ZESU_CENSUS_FROM`, `ZESU_CENSUS_SKIP`)."""
    d = os.path.join(work, f['id'])
    os.makedirs(d, exist_ok=True)
    src = os.path.join(d, 'Diag.lean')
    write_diag(src, f, elf, run['frame'], run['fp'])
    log = os.path.join(d, 'diag.log')
    open(log, 'w').close()
    open(os.path.join(d, 'diag.out'), 'w').close()
    leaves, cuts, done = {}, [], None
    hung = []
    wall_all, peak_all, rc, attempts = 0.0, None, 0, 0
    nxt = 0
    while True:
        attempts += 1
        before = os.path.getsize(log)
        with open(os.path.join(d, 'diag.out'), 'a') as out:
            rc, wall, peak, stalled = fenced(
                ['env', f'LEAN_PATH={lean_env["LEAN_PATH"]}', f'ZESU_CENSUS_OUT={log}',
                 f'ZESU_CENSUS_LEAF_SECS={leaf_secs}', f'ZESU_CENSUS_FROM={nxt}',
                 'ZESU_CENSUS_SKIP=' + ','.join(str(k) for k in hung),
                 lean_env['LEAN'], '--tstack=4000000', src],
                mem, max(1, int(secs - wall_all)), os.path.join(d, 'diag.time'), out=out,
                watch=log, stall=stall)
        wall_all += wall
        if peak is not None:
            peak_all = max(peak_all or 0, peak)
        with open(log) as fh:
            fh.seek(before)
            ls, cs, done = parse_diag(fh)
        for r in ls:
            leaves[r['k']] = r
            peak_all = max(peak_all or 0, r.get('hwm_mib', 0))
        if not cuts:
            cuts = cs
        total = sum(c['leaves'] for c in cuts)
        if not stalled or len(cuts) < len(f['cuts']) or wall_all >= secs - 1:
            break
        k = next((k for k in range(nxt, total) if k not in leaves and k not in hung), None)
        if k is None:
            break
        hung.append(k)
        nxt = k + 1
    order = [(c['cutrun'], j) for c in cuts for j in range(c['leaves'])]
    rec = {'finished': bool(done) and rc == 0, 'seconds': round(wall_all, 2),
           'peak_mib': peak_all, 'attempts': attempts,
           'leaves_done': len(leaves) + len(hung), 'eval_ms': sum(c['ms'] for c in cuts),
           'leaves_total': len(order)}
    keyed = {k: residual(r) for k, r in leaves.items()}
    for k in hung:
        keyed[k] = ('timeout', 'hang')
    classes, heads, per_cut = {}, {}, {}
    for k in sorted(keyed):
        c, h = keyed[k]
        classes[c] = classes.get(c, 0) + 1
        key = f'{c} {h}'.strip()
        heads[key] = heads.get(key, 0) + 1
        per_cut.setdefault(order[k][0] if k < len(order) else None, []).append(key)
    rec['classes'] = dict(sorted(classes.items(), key=lambda kv: -kv[1]))
    rec['heads'] = dict(sorted(heads.items(), key=lambda kv: -kv[1]))
    rec['leaf_ms'] = sum(r['ms'] for r in leaves.values())
    rec['hung'] = [list(order[k]) for k in hung if k < len(order)]
    # per cut point, one entry per leaf in run order: "<class> <head>"
    rec['per_leaf'] = [[pc, ks] for pc, ks in per_cut.items()]
    if not rec['finished']:
        rec['killed'] = 'hang' if stalled else kill_reason(rc, wall_all, secs)
        if rc != 0 and not leaves:
            with open(os.path.join(d, 'diag.out')) as fh:
                rec['error'] = [l.rstrip()[:300] for l in fh if 'error' in l][:3]
    return rec


# ---------------------------------------------------------------- driver

def load_census(path):
    if os.path.exists(path):
        with open(path) as fh:
            return json.load(fh)
    return {'schema': 1, 'functions': []}


def save_census(path, c):
    c['functions'].sort(key=lambda r: r['entry'])
    tmp = path + '.tmp'
    with open(tmp, 'w') as fh:
        json.dump(c, fh, separators=(',', ':'))
    os.replace(tmp, path)


def lean_env(package):
    env = subprocess.run(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=package,
                         capture_output=True, text=True, check=True).stdout.strip()
    lean = subprocess.run(['lake', 'env', 'which', 'lean'], cwd=package,
                          capture_output=True, text=True, check=True).stdout.strip()
    return {'LEAN_PATH': env, 'LEAN': lean}


def select(fns, args):
    if args.fn:
        want = set(args.fn)
        fns = [f for f in fns if f['id'] in want or f['name'] in want]
    if args.max_instr:
        fns = [f for f in fns if f['n_instr'] <= args.max_instr]
    # largest first, so the long jobs start early
    return sorted(fns, key=lambda f: -f['n_instr'])


def cmd_run(args, package, phase):
    with open(args.map) as fh:
        m = json.load(fh)
    fns, skipped = census_fns(m)
    todo = select(fns, args)
    elf = Elf(args.elf)
    work = args.work
    os.makedirs(work, exist_ok=True)
    out_path = args.out
    c = load_census(out_path)
    c['elf_sha256'] = m['elf_sha256']
    c['skipped'] = [{'id': f['id'], 'name': f['name'], 'cuts': len(f['cuts']), 'blockers': k}
                    for f, k in skipped]
    c.setdefault('limits', {})[phase] = {'memory': args.mem, 'seconds': args.secs,
                                         'workers': args.workers}
    if phase == 'diag':
        c['limits'][phase]['leaf_seconds'] = args.leaf_secs
    by_id = {r['id']: r for r in c['functions']}
    if phase == 'run':
        exe = os.path.join(package, '.lake', 'build', 'bin', 'zesu-census')
        job = lambda f: run_one(f, elf, exe, work, args.mem, args.secs)
    else:
        le = lean_env(package)
        missing = [f['id'] for f in todo if 'run' not in by_id.get(f['id'], {})]
        if missing:
            sys.exit(f'zmap census diag: run phase A first for {", ".join(missing[:5])}')
        job = lambda f: diag_one(f, by_id[f['id']]['run'], elf, le, work, args.mem, args.secs,
                                 args.leaf_secs, args.stall)
    t0 = time.monotonic()
    with cf.ThreadPoolExecutor(max_workers=args.workers) as ex:
        futs = {ex.submit(job, f): f for f in todo}
        for fut in cf.as_completed(futs):
            f = futs[fut]
            rec = fut.result()
            row = by_id.setdefault(f['id'], {'id': f['id'], 'name': f['name'],
                                             'entry': f['entry'], 'n_instr': f['n_instr'],
                                             'cuts': len(f['cuts'])})
            row['cuts'] = len(f['cuts'])
            row[phase] = rec
            if phase == 'run':
                row['finished'] = rec['finished']
                row['leaves'] = rec['leaves']
            if f['id'] not in {r['id'] for r in c['functions']}:
                c['functions'].append(row)
            save_census(out_path, c)
            fin = 'finished' if rec['finished'] else f'NOT finished ({rec.get("killed")})'
            n = rec.get('leaves', rec.get('leaves_done'))
            print(f'{phase} {f["id"]} {f["name"][:50]}: {fin}, {n} leaves, {rec["seconds"]} s, '
                  f'{rec["peak_mib"]} MiB  [{time.monotonic() - t0:.0f} s]', flush=True)
    summarise(c)
    save_census(out_path, c)


def summarise(c):
    rows = c['functions']
    run = [r for r in rows if 'run' in r]
    cuts_all = sum(r['cuts'] for r in run) + sum(s['cuts'] for s in c.get('skipped', []))
    fin = [r for r in run if r['run']['finished']]
    s = {'functions_run': len(run), 'functions_finished': len(fin),
         'functions_skipped': len(c.get('skipped', [])),
         'target_cuts': cuts_all,
         'cuts_finished': sum(r['cuts'] for r in fin),
         'leaves': sum(r['run']['leaves'] for r in fin)}
    s['cut_share_finished'] = round(s['cuts_finished'] / cuts_all, 4) if cuts_all else None
    s['leaves_per_cut'] = round(s['leaves'] / s['cuts_finished'], 3) if s['cuts_finished'] else None
    ex = {k: sum(r['run'][k] for r in fin) for k in ('exact', 'at', 'call', 'callInd', 'ret',
                                                      'jumpInd', 'havoc', 'outside', 'fuel',
                                                      'stuck', 'unreachable')}
    s['leaves_by_exit'] = ex
    s['not_finished'] = [{'id': r['id'], 'name': r['name'], 'cuts': r['cuts'],
                          'killed': r['run'].get('killed'), 'last_cut': r['run'].get('last_cut'),
                          'paths': r['run'].get('paths')} for r in run if not r['run']['finished']]
    diag = [r for r in rows if 'diag' in r]
    if diag:
        cls, done = {}, 0
        for r in diag:
            for k, v in r['diag']['classes'].items():
                cls[k] = cls.get(k, 0) + v
            done += r['diag']['leaves_done']
        dfin = [r for r in diag if r['diag']['finished']]
        s['diag'] = {'functions': len(diag), 'finished': len(dfin), 'leaves': done,
                     'cuts_finished': sum(r['cuts'] for r in dfin),
                     'classes': dict(sorted(cls.items(), key=lambda kv: -kv[1])),
                     'classes_per_cut': {k: round(v / max(1, sum(r['cuts'] for r in diag)), 3)
                                         for k, v in cls.items()},
                     'not_finished': [{'id': r['id'], 'name': r['name'],
                                       'killed': r['diag'].get('killed'),
                                       'leaves_done': r['diag']['leaves_done']}
                                      for r in diag if not r['diag']['finished']]}
    c['summary'] = s


def cmd_show(args):
    c = load_census(args.census)
    if args.fn:
        for r in c['functions']:
            if args.fn in (r['id'], r['name']) or r['name'].startswith(args.fn):
                r = dict(r)
                if not args.full:
                    for ph in ('run', 'diag'):
                        if ph in r:
                            r[ph] = {k: v for k, v in r[ph].items()
                                     if k not in ('per_cut', 'per_leaf')}
                print(json.dumps(r, indent=1))
        return
    s = c.get('summary', {})
    print(json.dumps({k: v for k, v in s.items() if k != 'not_finished'}, indent=1))
    nf = s.get('not_finished', [])
    if nf:
        print(f'not finished ({len(nf)}):')
        for r in nf:
            print(f'  {r["id"]} {r["name"][:60]} cuts {r["cuts"]} {r["killed"]} '
                  f'last_cut {r["last_cut"]:#x} paths {r["paths"]}'
                  if r['last_cut'] else f'  {r["id"]} {r["name"][:60]} {r["killed"]}')


def register(sub, package):
    default_map = os.path.join(package, 'map', 'map.json')
    default_out = os.path.join(package, 'map', 'census.json')
    p = sub.add_parser('census', help='S18 whole-target run census (no proofs)')
    cs = p.add_subparsers(dest='census_cmd', required=True)
    for name, phase in (('run', 'run'), ('diag', 'diag')):
        r = cs.add_parser(name, help='phase A: leaf counts' if phase == 'run'
                          else 'phase B: leaf_diag class and head per leaf')
        r.add_argument('--map', default=default_map)
        r.add_argument('--elf', default='/home/cody/zesislar/build/stock-zisk/zesu-zisk.elf')
        r.add_argument('--out', default=default_out)
        r.add_argument('--work', default='/home/cody/.cache/zesu-tmp/census/work')
        r.add_argument('--fn', action='append', help='id or name (repeatable); default all')
        r.add_argument('--max-instr', type=int)
        r.add_argument('--workers', type=int, default=4)
        r.add_argument('--mem', default='64G', help='MemoryMax per job')
        r.add_argument('--secs', type=int, default=3600, help='wall limit per job')
        r.add_argument('--leaf-secs', type=int, default=120,
                       help='diag: wall limit per leaf (recorded as class timeout wall)')
        r.add_argument('--stall', type=int, default=300,
                       help='diag: seconds without output after which a leaf counts as hung')
        r.set_defaults(func=lambda a, ph=phase: cmd_run(a, package, ph))
    s = cs.add_parser('show', help='summary, or one function without per-cut/per-leaf data')
    s.add_argument('fn', nargs='?')
    s.add_argument('--census', default=default_out)
    s.add_argument('--full', action='store_true', help='with per-cut and per-leaf data')
    s.set_defaults(func=cmd_show)
