#!/usr/bin/env python3
"""The one way to build this package (programme plan S38.3, rule 13).

    tools/build.py [--mem GIB] [--profile] [--dry-run] [target ...]
    tools/build.py --cone FILE
    tools/build.py --seed MODULES_JSON

A target is what `lake build` takes (`+Module`, a library or executable name, nothing for the
default targets), a `.lean` file or a directory (every module under it).

1. Rebuild set: what Lake will rebuild in the targets' import closure, read from Lake's own
   `.trace` files with Lake's hashes (`lake_hash`, `mix`). A module is stale when its `.olean`,
   `.olean.hash` or `.trace` is missing, when its source's hash differs from the one its
   `.trace` recorded, or when the `.trace` recorded for an import of this package an artifact
   hash (`<import>:importAllArts`) or a transitive-imports hash other than the import's current
   one; the set is the stale modules and everything in the closure importing one. No file
   times: a `.lake` copied by `tools/new_worktree.sh` has them in copy order.
2. Memory: each module's peak from `map/build.json` (unmeasured: `DEFAULT_PEAK_GIB`). A build of
   `n` concurrent modules needs `LAKE_GIB` plus the sum of the `n` largest peaks. The build asks
   the admission ledger (`BUDGET`, one file-locked JSON for all worktrees, `TOTAL_GIB` in all) for
   enough to run every module at once (at most one per CPU, at most `--mem`) and accepts any grant
   that fits its largest module. It waits for memory, first come first served; no lock is held
   while waiting. `N` is the largest `n` that fits the grant.
3. Runs `LEAN_NUM_THREADS=N lake build <targets>` in a systemd scope with `MemoryMax` = the grant
   and no swap. Lake starts at most `LEAN_NUM_THREADS` `lean` processes at once. If the scope
   kills a process for memory (the sampler saw `oom_kill`, or Lake or a `lean` died of SIGKILL,
   or the scope was stopped with SIGTERM, as systemd's `OOMPolicy=stop` does after an OOM kill),
   the build is retried once with `N` halved; both are recorded in `map/build.json` under
   `events`.
4. Passive measurement: for every module Lake reports as built, the wall time from Lake's log and
   CPU seconds and peak RSS from a sampler over the scope's `lean` processes are merged into
   `map/build.json` (latest measurement wins; a failed module keeps the larger peak).
5. `--cone FILE` prints what an edit to FILE would rebuild (every module, default targets or not)
   and the estimated wall time at the `N` a full grant gives; it builds nothing.
   `--profile` runs Lake under lakeprof and stores the log and report in
   `map/buildprofile/<commit>/`. `--seed` replaces `map/build.json` by S37's per-module rows.

Within one worktree build.py runs one at a time (`.lake/build.py.lock`): Lake itself does not
serialise two builds of one package, and two `lake build` runs in different worktrees do not block
each other (both measured in S38.3, `LOG.md`).
"""
import argparse
import contextlib
import datetime
import fcntl
import heapq
import json
import os
import re
import struct
import subprocess
import sys
import threading
import time

P = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BUILD_JSON = os.path.join(P, 'map', 'build.json')
BUDGET = os.environ.get('ZESU_BUILDBUDGET', '/home/cody/.cache/zesu-tmp/buildbudget.json')
TOTAL_GIB = 150.0
LAKE_GIB = 1.0          # Lake itself and the scope's page cache headroom
MIN_GRANT_GIB = 2.0     # a build whose rebuild set is empty (Lake only replays)
DEFAULT_PEAK_GIB = 6.0  # unmeasured module: S37, 602 of 634 modules peak below 6 GiB
DEFAULT_WALL_S = 10.0   # unmeasured module, for estimates only
SLICE = 'zesuworkloads.slice'
LAKEPROF = ['uvx', '--from',
            'git+https://github.com/Kha/lakeprof@4b456daea316fae73974c468e52b9b1807f6007d',
            'lakeprof']
NIL = 1723  # Lake's `Hash.nil`
OLEAN_DIR = os.path.join('.lake', 'build', 'lib', 'lean')
GIB = 2 ** 30


def now():
    return datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')


# ------------------------------------------------------------------------------- import graph

DECL = re.compile(r'^(@\[([^\]]*)\]\s*)?(lean_lib|lean_exe)\s+(«[^»]+»|[\w.]+)(.*)$')
NAME = r'`([\w.«»]+)'


def lakefile(pkg=P):
    """`lean_lib`/`lean_exe` declarations of `lakefile.lean`: name -> {kind, srcDir, roots,
    default}."""
    with open(os.path.join(pkg, 'lakefile.lean')) as f:
        lines = f.read().split('\n')
    out, cur = {}, None
    for ln in lines:
        m = DECL.match(ln)
        if m:
            name = m.group(4).strip('«»')
            cur = out[name] = {'kind': m.group(3), 'default': 'default_target' in (m.group(2) or ''),
                               'text': m.group(5)}
        elif cur is not None and ln[:1] in (' ', '\t'):
            cur['text'] += '\n' + ln
        else:
            cur = None
    for name, d in out.items():
        text = d.pop('text')
        m = re.search(r'srcDir\s*:=\s*"([^"]*)"', text)
        d['srcDir'] = m.group(1) if m else '.'
        if d['kind'] == 'lean_lib':
            m = re.search(r'roots\s*:=\s*#\[([^\]]*)\]', text)
            d['roots'] = re.findall(NAME, m.group(1)) if m else [name]
        else:
            m = re.search(r'root\s*:=\s*' + NAME, text)
            d['roots'] = [m.group(1) if m else name]
    return out


def header_imports(text):
    """Module names imported by a Lean file's header."""
    out, depth = [], 0
    for ln in text.split('\n'):
        s = ln.strip()
        if depth:
            depth += s.count('/-') - s.count('-/')
            continue
        if not s or s.startswith('--') or s in ('prelude', 'module'):
            continue
        if s.startswith('/-'):
            depth = s.count('/-') - s.count('-/')
            continue
        m = re.match(r'(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?(.*)', s)
        if not m:
            break
        out += [w for w in m.group(1).split('--')[0].split()]
    return out


class Graph:
    """Package modules reachable from the libraries' and executables' roots and from every
    `.lean` file under a library's root directory: module -> file, imports, importers."""

    def __init__(self, pkg=P):
        self.pkg = pkg
        self.targets = lakefile(pkg)
        self.dirs = sorted({d['srcDir'] for d in self.targets.values()})
        self.file, self.imports = {}, {}
        seeds = []
        for d in self.targets.values():
            seeds += d['roots']
            if d['kind'] == 'lean_lib':
                for r in d['roots']:
                    top = os.path.join(pkg, d['srcDir'], r.split('.')[0])
                    for root, _, files in os.walk(top):
                        for fn in files:
                            if fn.endswith('.lean'):
                                rel = os.path.relpath(os.path.join(root, fn),
                                                      os.path.join(pkg, d['srcDir']))
                                seeds.append(rel[:-5].replace(os.sep, '.'))
        self.add(seeds)
        self.importers = {m: set() for m in self.file}
        for m, imps in self.imports.items():
            for i in imps:
                self.importers[i].add(m)

    def resolve(self, mod):
        for d in self.dirs:
            f = os.path.join(d, *mod.split('.')) + '.lean'
            if os.path.isfile(os.path.join(self.pkg, f)):
                return os.path.normpath(f)
        return None

    def add(self, mods):
        todo = list(mods)
        while todo:
            m = todo.pop()
            if m in self.file:
                continue
            f = self.resolve(m)
            if f is None:
                continue  # Init, Lean, Std, Lake: not this package's
            self.file[m] = f
            with open(os.path.join(self.pkg, f), encoding='utf-8') as fh:
                imps = header_imports(fh.read())
            self.imports[m] = [i for i in imps if self.resolve(i)]
            todo += self.imports[m]

    def module_of(self, path):
        rel = os.path.normpath(os.path.relpath(os.path.abspath(path), self.pkg))
        return next((m for m, f in self.file.items() if f == rel), None)

    def closure(self, roots):
        seen, todo = set(), [r for r in roots if r in self.file]
        while todo:
            m = todo.pop()
            if m not in seen:
                seen.add(m)
                todo += self.imports[m]
        return seen

    def cone(self, mods):
        """`mods` and every module that imports one of them, transitively."""
        seen, todo = set(), list(mods)
        while todo:
            m = todo.pop()
            if m not in seen:
                seen.add(m)
                todo += self.importers.get(m, ())
        return seen

    def lake_targets(self, args):
        """(arguments for `lake build`, root modules, unknown targets) for build.py's targets."""
        lake, roots, unknown = [], [], []
        if not args:
            for d in self.targets.values():
                if d['default']:
                    roots += d['roots']
            return lake, roots, unknown
        for a in args:
            path = os.path.join(self.pkg, a) if not os.path.isabs(a) else a
            if os.path.isdir(path):
                rel = os.path.normpath(os.path.relpath(path, self.pkg))
                mods = sorted(m for m, f in self.file.items()
                              if f.startswith(rel + os.sep) or rel == '.')
                lake += ['+' + m for m in mods]
                roots += mods
            elif a.endswith('.lean') and os.path.isfile(path):
                m = self.module_of(path)
                if m is None:
                    unknown.append(a)
                    lake.append(a)
                else:
                    lake.append('+' + m)
                    roots.append(m)
            else:
                lake.append(a)
                name = a.split(':')[0].lstrip('+').split('/')[-1].strip('«»')
                if name in self.targets:
                    roots += self.targets[name]['roots']
                elif name in self.file:
                    roots.append(name)
                else:
                    unknown.append(a)
        return lake, roots, unknown


# --------------------------------------------------------------------------- rebuild set

M64 = 0xc6a4a7935bd1e995
MASK = (1 << 64) - 1


def mix(h, k):
    """Lean's `mixHash` (`lean_uint64_mix_hash`)."""
    k = (k * M64) & MASK
    k ^= k >> 47
    k ^= M64
    return ((h ^ k) * M64) & MASK


def murmur(b, seed=11):
    """Lean's `String.hash` / `ByteArray.hash` (MurmurHash64A, seed 11) of bytes `b`."""
    n = len(b)
    h = (seed ^ (n * M64)) & MASK
    for (k,) in struct.iter_unpack('<Q', b[:n - n % 8]):
        k = (k * M64) & MASK
        k ^= k >> 47
        h ^= (k * M64) & MASK
        h = (h * M64) & MASK
    t = b[n - n % 8:]
    if t:
        h ^= int.from_bytes(t, 'little')
        h = (h * M64) & MASK
    h ^= h >> 47
    h = (h * M64) & MASK
    return h ^ (h >> 47)


def lake_hash(text):
    """Lake's `Hash.ofText` of a source file's bytes."""
    return mix(NIL, murmur(text.replace(b'\r\n', b'\n')))


def trace_inputs(path):
    """A Lake `.trace` file -> (source hash, [(import name, legacy transitive hash, artifacts
    hash)] in import order); None if it is missing or unreadable."""
    try:
        with open(path) as f:
            t = json.load(f)
    except (OSError, ValueError):
        return None
    src, imps, last = None, [], {}
    todo = [t.get('inputs', [])]
    while todo:
        x = todo.pop()
        if not isinstance(x, list):
            continue
        if len(x) == 2 and isinstance(x[0], str) and isinstance(x[1], str):
            k, v = x
            if k.endswith('.lean'):
                src = int(v, 16)
            elif k.endswith(' transitive imports (legacy)'):
                last = {'name': k[:-len(' transitive imports (legacy)')], 'L': int(v, 16)}
            elif k.endswith(':importAllArts') and last.get('name') == k[:-len(':importAllArts')]:
                imps.append((last['name'], last['L'], int(v, 16)))
            continue
        if len(x) == 2 and x[0] == 'imports':
            todo.append(x[1])
            continue
        todo += reversed(x)  # depth first, in order
    return src, imps


def stale(g, mods):
    """Modules of `mods` (closed under imports) that Lake would rebuild by themselves; their
    importers follow by the cone."""
    info, olean = {}, {}
    for m in mods:
        base = os.path.join(g.pkg, OLEAN_DIR, *m.split('.'))
        try:
            os.stat(base + '.olean')
            with open(base + '.olean.hash') as f:
                olean[m] = int(f.read().strip(), 16)
        except (OSError, ValueError):
            olean[m] = None
        info[m] = trace_inputs(base + '.trace')

    def legacy(m):
        """The transitive-imports hash an importer of `m` records, from `m`'s own trace."""
        h = NIL
        for _, lh, ah in info[m][1]:
            h = mix(mix(h, lh), ah)
        return h

    out = set()
    for m in mods:
        if olean[m] is None or info[m] is None:
            out.add(m)
            continue
        src, imps = info[m]
        with open(os.path.join(g.pkg, g.file[m]), 'rb') as f:
            if src != lake_hash(f.read()):
                out.add(m)
                continue
        for x, lh, ah in imps:
            if x not in mods:
                continue  # Lean's own libraries: fixed by the toolchain
            if (olean[x] is None or info[x] is None or ah != mix(NIL, olean[x])
                    or lh != legacy(x)):
                out.add(m)
                break
    return out


def rebuild_set(g, roots):
    """(modules Lake will rebuild, import closure of `roots`)."""
    closure = g.closure(roots)
    return g.cone(stale(g, closure)) & closure, closure


# ----------------------------------------------------------------------------- estimates

def load_build(path=BUILD_JSON):
    try:
        with open(path) as f:
            return json.load(f)
    except (OSError, ValueError):
        return {'schema': 'zmap.build.v2', 'modules': [], 'events': []}


def by_module(b):
    return {r['module']: r for r in b.get('modules', [])}


def peaks(mods, rows):
    """Peak GiB of each module, largest first."""
    return sorted(((rows.get(m) or {}).get('peak_gib') or DEFAULT_PEAK_GIB for m in mods),
                  reverse=True)


def need(pk, n):
    """Memory for `n` modules of peaks `pk` (largest first) at once, in GiB."""
    return LAKE_GIB + sum(pk[:n])


def request(pk, cpus, cap=TOTAL_GIB):
    """(least, most) GiB the build asks the ledger for: its largest module alone, every module at
    once (at most one per CPU); both at most `cap`."""
    if not pk:
        return MIN_GRANT_GIB, MIN_GRANT_GIB
    lo = max(need(pk, 1), MIN_GRANT_GIB)
    hi = max(need(pk, min(len(pk), cpus)), lo)
    return min(lo, cap), min(hi, cap)


def threads(pk, grant, cpus):
    """The largest N (1..cpus) whose worst case, the N largest peaks at once, fits `grant`."""
    if not pk:
        return cpus
    n = 1
    while n < min(len(pk), cpus) and need(pk, n + 1) <= grant:
        n += 1
    return n


def estimate(g, mods, rows, n):
    """(estimated wall s with `n` modules at a time, critical path s) of building `mods`, from
    each module's measured wall time; list scheduling, longest remaining path first."""
    mods = set(mods)
    wall = {m: (rows.get(m) or {}).get('wall_s') or DEFAULT_WALL_S for m in mods}
    deps = {m: [i for i in g.imports[m] if i in mods] for m in mods}
    order, seen = [], set()

    def visit(m):
        stack = [(m, False)]
        while stack:
            x, done = stack.pop()
            if done:
                order.append(x)
            elif x not in seen:
                seen.add(x)
                stack.append((x, True))
                stack += [(d, False) for d in deps[x]]

    for m in sorted(mods):
        visit(m)
    tail = {}
    users = {m: [] for m in mods}
    for m in mods:
        for d in deps[m]:
            users[d].append(m)
    for m in reversed(order):
        tail[m] = wall[m] + max((tail[u] for u in users[m]), default=0.0)
    crit = max(tail.values(), default=0.0)
    waiting = {m: len(deps[m]) for m in mods}
    ready = [(-tail[m], m) for m in mods if not deps[m]]
    heapq.heapify(ready)
    running, t = [], 0.0
    while ready or running:
        while ready and len(running) < n:
            _, m = heapq.heappop(ready)
            heapq.heappush(running, (t + wall[m], m))
        t, m = heapq.heappop(running)
        for u in users[m]:
            waiting[u] -= 1
            if not waiting[u]:
                heapq.heappush(ready, (-tail[u], u))
    return t, crit


# ----------------------------------------------------------------------- admission ledger

def proc_start(pid):
    """Start time of `pid` in clock ticks since boot, or None if it is gone."""
    try:
        with open(f'/proc/{pid}/stat') as f:
            return int(f.read().rsplit(')', 1)[1].split()[19])
    except (OSError, IndexError, ValueError):
        return None


def alive(e):
    return proc_start(e['pid']) == e['start']


def grant_of(state, me, total=TOTAL_GIB):
    """Grant in GiB for waiting entry `me` of ledger `state`, or None to keep waiting.

    Free memory is `total` less the running builds' grants. Earlier waiters are served first:
    their least needs are set aside before `me` may take anything, so a large build is not
    starved by a stream of small ones."""
    free = total - sum(e['grant_gib'] for e in state['builds'] if e['state'] == 'running')
    ahead = [e for e in state['builds'] if e['state'] == 'waiting'
             and (e['since'], e['id']) < (me['since'], me['id'])]
    free -= sum(min(e['min_gib'], total) for e in ahead)
    if free < min(me['min_gib'], total):
        return None
    return round(min(me['max_gib'], free), 1)


@contextlib.contextmanager
def ledger(path=BUDGET):
    """The admission ledger, read and written under its file lock (held for milliseconds)."""
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path + '.lock', 'a') as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        try:
            with open(path) as f:
                state = json.load(f)
        except (OSError, ValueError):
            state = {'total_gib': TOTAL_GIB, 'builds': []}
        state['builds'] = [e for e in state['builds'] if alive(e)]
        yield state
        with open(path + '.tmp', 'w') as f:
            json.dump(state, f, indent=1)
        os.replace(path + '.tmp', path)


def acquire(lo, hi, what, path=BUDGET, total=TOTAL_GIB, poll=2.0, say=print):
    """Wait until the ledger grants this process memory; returns the grant in GiB."""
    pid = os.getpid()
    me = {'id': f'{pid}-{time.time_ns()}', 'pid': pid, 'start': proc_start(pid), 'worktree': P,
          'what': what, 'state': 'waiting', 'since': time.time(), 'min_gib': lo, 'max_gib': hi,
          'grant_gib': 0.0}
    last = 0.0
    while True:
        with ledger(path) as st:
            mine = next((e for e in st['builds'] if e['id'] == me['id']), None)
            if mine is None:
                st['builds'].append(me)
                mine = me
            g = grant_of(st, mine, total)
            if g is not None:
                mine.update(state='running', grant_gib=g)
                return me['id'], g
            used = sum(e['grant_gib'] for e in st['builds'] if e['state'] == 'running')
        if time.time() - last > 60:
            say(f'build.py: waiting for memory: need {lo:.1f} GiB, {total - used:.1f} of '
                f'{total:.0f} GiB free')
            last = time.time()
        time.sleep(poll)


def release(eid, path=BUDGET):
    with ledger(path) as st:
        st['builds'] = [e for e in st['builds'] if e['id'] != eid]


# ------------------------------------------------------------------------ running Lake

# Lake marks a module that built with info messages `ℹ`, with warnings `⚠`, failed `✖`.
BUILT = re.compile(r'([✔⚠✖ℹ]) \[\d+/\d+\] (Built|Building|Replayed) (\S+)'
                   r'(?: \((\d+(?:\.\d+)?)(ms|s)\))?')


def lake_log(text):
    """Lake's output -> ({module: wall s} of modules built, set of modules that failed)."""
    built, failed = {}, set()
    for ln in text.split('\n'):
        m = BUILT.search(ln)
        if not m:
            continue
        if m.group(1) == '✖':
            failed.add(m.group(3))
        elif m.group(2) == 'Built':
            s = float(m.group(4)) / (1000 if m.group(5) == 'ms' else 1) if m.group(4) else None
            built[m.group(3)] = s
    return built, failed


class Sampler(threading.Thread):
    """Every `period` s, the scope's `lean` processes: per source file, peak RSS (VmHWM), CPU
    seconds and first/last time seen; and the scope's `memory.peak` and `oom_kill` count."""

    def __init__(self, pid, unit, period=0.5):
        super().__init__(daemon=True)
        self.pid, self.unit, self.period = pid, unit, period
        self.stop = threading.Event()
        self.procs = {}   # pid -> {file, hwm_kb, cpu_s, first, last}
        self.scope_peak = 0
        self.oom_kills = 0
        self.tick = os.sysconf('SC_CLK_TCK')

    def cgroup(self):
        try:
            with open(f'/proc/{self.pid}/cgroup') as f:
                path = f.read().strip().split('::', 1)[-1]
        except OSError:
            return None
        return '/sys/fs/cgroup' + path if path.endswith(self.unit + '.scope') else None

    def sample(self, cg):
        try:
            with open(cg + '/cgroup.procs') as f:
                pids = f.read().split()
            with open(cg + '/memory.peak') as f:
                self.scope_peak = max(self.scope_peak, int(f.read()))
            with open(cg + '/memory.events') as f:
                ev = dict(ln.split() for ln in f if ln.strip())
            self.oom_kills = max(self.oom_kills, int(ev.get('oom_kill', 0)))
        except OSError:
            return
        t = time.time()
        for p in pids:
            try:
                with open(f'/proc/{p}/comm') as f:
                    if f.read().strip() != 'lean':
                        continue
                if p not in self.procs:
                    with open(f'/proc/{p}/cmdline', 'rb') as f:
                        args = [a.decode() for a in f.read().split(b'\0')]
                    src = next((a for a in args if a.endswith('.lean')), None)
                    if src is None:
                        continue
                    self.procs[p] = {'file': src, 'hwm_kb': 0, 'cpu_s': 0.0, 'first': t}
                with open(f'/proc/{p}/status') as f:
                    hwm = re.search(r'VmHWM:\s+(\d+)', f.read())
                with open(f'/proc/{p}/stat') as f:
                    st = f.read().rsplit(')', 1)[1].split()
                r = self.procs[p]
                r['hwm_kb'] = max(r['hwm_kb'], int(hwm.group(1)) if hwm else 0)
                r['cpu_s'] = (int(st[11]) + int(st[12])) / self.tick
                r['last'] = t
            except (OSError, ValueError, IndexError):
                continue

    def run(self):
        cg = None
        while not self.stop.is_set():
            cg = cg or self.cgroup()
            if cg:
                self.sample(cg)
            self.stop.wait(self.period)

    def by_file(self, pkg=P):
        """Source file (relative to the package) -> {peak_gib, cpu_s, seen_s}."""
        out = {}
        for r in self.procs.values():
            rel = os.path.normpath(os.path.relpath(r['file'], pkg))
            out[rel] = {'peak_gib': round(r['hwm_kb'] / 2 ** 20, 3), 'cpu_s': round(r['cpu_s'], 2),
                        'seen_s': round(r.get('last', r['first']) - r['first'], 1)}
        return out


def run_lake(lake_args, n, grant, profile_log=None, say=print):
    """One fenced Lake run; (returncode, Lake output, Sampler)."""
    unit = f'zesubuild-{os.getpid()}-{time.time_ns()}'
    cmd = ['systemd-run', '--user', '--scope', '--quiet', f'--unit={unit}', f'--slice={SLICE}',
           '-p', f'MemoryMax={int(grant * 1024)}M', '-p', 'MemorySwapMax=0', '--']
    if profile_log:
        cmd += LAKEPROF + ['record', '-o', profile_log]
    cmd += ['lake', 'build'] + lake_args
    env = dict(os.environ, LEAN_NUM_THREADS=str(n))
    say(f'build.py: LEAN_NUM_THREADS={n} lake build {" ".join(lake_args)} '
        f'(fence {grant:.1f} GiB)')
    proc = subprocess.Popen(cmd, cwd=P, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, bufsize=1)
    smp = Sampler(proc.pid, unit)
    smp.start()
    out = []
    for ln in proc.stdout:
        sys.stdout.write(ln)
        out.append(ln)
    rc = proc.wait()
    smp.stop.set()
    smp.join()
    return rc, ''.join(out), smp


def memory_killed(rc, text, smp):
    """The scope's OOM killer struck: seen by the sampler, or as a SIGKILL of Lake (which can
    die before the first sample) or of a `lean` it ran, or as the SIGTERM with which systemd
    (`OOMPolicy=stop`) stops the whole scope after an OOM kill."""
    return (smp.oom_kills > 0 or rc in (-9, 137, -15, 143)
            or 'exited with code 137' in text)


# ------------------------------------------------------------------------- build.json

def commit_of(pkg=P):
    r = subprocess.run(['git', '-C', pkg, 'rev-parse', 'HEAD'], capture_output=True, text=True)
    return r.stdout.strip() or None


def merge_measurements(b, g, built, failed, files, commit, n):
    """Merge one run's measurements into build.json's dict `b` (in place)."""
    rows = by_module(b)
    ts = now()
    for m in set(built) | failed:
        if m not in g.file:
            continue
        s = files.get(g.file[m], {})
        old = rows.get(m, {'module': m})
        if m in failed:
            if s.get('peak_gib', 0) > (old.get('peak_gib') or 0):
                old['peak_gib'] = s['peak_gib']
            old.update(module=m, file=g.file[m], ok=False, measured=ts, commit=commit)
        else:
            new = {'module': m, 'file': g.file[m], 'ok': True, 'source': 'build.py',
                   'commit': commit, 'measured': ts, 'threads': n,
                   'wall_s': built[m] if built[m] is not None else s.get('seen_s')}
            if s:  # a process shorter than one sample period keeps the earlier CPU and peak
                new.update(cpu_s=s['cpu_s'], peak_gib=s['peak_gib'])
            else:
                new.update({k: old[k] for k in ('cpu_s', 'peak_gib') if k in old})
            old = new
        rows[m] = old
    b['modules'] = sorted(rows.values(), key=lambda r: r['module'])
    b['generated'] = ts


def write_build(b, path=BUILD_JSON):
    b.setdefault('schema', 'zmap.build.v2')
    with open(path + '.tmp', 'w') as f:
        json.dump(b, f, indent=1)
        f.write('\n')
    os.replace(path + '.tmp', path)


def seed(rows):
    """build.json from S37's `map/buildprofile/modules.json` rows: wall and CPU of the alone run
    (else Lake's duration), peak = the largest of the alone, wave-build and parallel peaks."""
    mods = []
    for r in rows:
        pk = [r.get(k) for k in ('alone_maxrss_gib', 'peak_rss_gib_wavebuild',
                                 'peak_rss_gib_parallel') if r.get(k) is not None]
        cpu = (r.get('alone_user_s') or 0) + (r.get('alone_sys_s') or 0)
        row = {'module': r['module'], 'file': r['file'], 'ok': r.get('alone_rc', 0) == 0,
               'source': 's37', 'wall_s': r.get('alone_wall_s') or r.get('lake_build_s')}
        if 'alone_user_s' in r:
            row['cpu_s'] = round(cpu, 2)
        if pk:
            row['peak_gib'] = max(pk)
        mods.append(row)
    return {'schema': 'zmap.build.v2', 'generated': now(), 'modules':
            sorted(mods, key=lambda x: x['module']), 'events': []}


# ------------------------------------------------------------------------------- commands

@contextlib.contextmanager
def worktree_lock(pkg=P):
    os.makedirs(os.path.join(pkg, '.lake'), exist_ok=True)
    with open(os.path.join(pkg, '.lake', 'build.py.lock'), 'a') as lk:
        try:
            fcntl.flock(lk, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print('build.py: another build.py runs in this worktree; waiting for it', flush=True)
            fcntl.flock(lk, fcntl.LOCK_EX)
        yield


def cone_cmd(g, path, cpus):
    m = g.module_of(path)
    if m is None:
        sys.exit(f'build.py: {path} is not a module of this package')
    mods = g.cone([m])
    rows = by_module(load_build())
    pk = peaks(mods, rows)
    n = threads(pk, request(pk, cpus)[1], cpus)
    wall, crit = estimate(g, mods, rows, n)
    d = os.path.dirname(g.file[m])
    outside = sorted(x for x in mods if os.path.dirname(g.file[x]) != d
                     and not g.file[x].startswith(d + os.sep))
    for x in sorted(mods):
        print(x)
    print(f'cone of {m}: {len(mods)} modules, {len(outside)} outside {d}/; estimated '
          f'{wall:.0f} s wall at N={n} ({need(pk, n):.1f} GiB), critical path {crit:.0f} s')
    return 0


def build_cmd(g, a, cpus):
    lake_args, roots, unknown = g.lake_targets(a.targets)
    if unknown:
        print(f'build.py: not a module, library or executable here: {" ".join(unknown)}; '
              'assuming every module may rebuild')
        roots = list(g.file)
    with worktree_lock():
        mods, closure = rebuild_set(g, roots)
        b = load_build()
        rows = by_module(b)
        pk = peaks(mods, rows)
        lo, hi = request(pk, cpus, a.mem)
        if pk and need(pk, 1) > a.mem:
            print(f'build.py: warning: the largest module needs {need(pk, 1):.1f} GiB, more '
                  f'than --mem {a.mem:g}')
        wall, crit = estimate(g, mods, rows, threads(pk, hi, cpus))
        print(f'build.py: {len(mods)} of {len(closure)} modules to rebuild; asking for '
              f'{lo:.1f} to {hi:.1f} GiB; estimated {wall:.0f} s (critical path {crit:.0f} s)',
              flush=True)
        if a.dry_run:
            print(f'build.py: N={threads(pk, hi, cpus)} at {hi:.1f} GiB')
            for m in sorted(mods):
                print(m)
            return 0
        eid, grant = acquire(lo, hi, ' '.join(a.targets) or '(default)',
                             say=lambda s: print(s, flush=True))
        try:
            n = threads(pk, grant, cpus)
            commit = commit_of()
            prof = None
            if a.profile:
                prof = os.path.join(P, 'map', 'buildprofile', commit or 'nocommit')
                os.makedirs(prof, exist_ok=True)
            rc, text, smp = run_lake(lake_args, n, grant,
                                     prof and os.path.join(prof, 'lakeprof.log'))
            runs = [(rc, text, smp, n)]
            if rc != 0 and memory_killed(rc, text, smp):
                ev = {'ts': now(), 'kind': 'memory-kill', 'commit': commit, 'worktree': P,
                      'targets': a.targets, 'grant_gib': grant, 'threads': n,
                      'scope_peak_gib': round(smp.scope_peak / GIB, 2)}
                if n > 1:
                    n = max(1, n // 2)
                    ev['retry_threads'] = n
                    print(f'build.py: killed for memory; retrying once with N={n}', flush=True)
                    rc, text, smp = run_lake(lake_args, n, grant,
                                             prof and os.path.join(prof, 'lakeprof.log'))
                    runs.append((rc, text, smp, n))
                    ev['retry_rc'] = rc
                else:
                    ev['retry_threads'] = None  # N was 1: nothing to halve
                b = load_build()
                b.setdefault('events', []).append(ev)
                write_build(b)
            b = load_build()
            for rc_i, text_i, smp_i, n_i in runs:
                built, failed = lake_log(text_i)
                merge_measurements(b, g, built, failed, smp_i.by_file(), commit, n_i)
            write_build(b)
            if prof:
                rep = subprocess.run(LAKEPROF + ['report', '-i', os.path.join(prof, 'lakeprof.log'),
                                                 '-p'], cwd=P, capture_output=True, text=True)
                with open(os.path.join(prof, 'report.txt'), 'w') as f:
                    f.write(rep.stdout + rep.stderr)
                print(f'build.py: profile in {os.path.relpath(prof, P)}/')
            return rc if rc >= 0 else 128 - rc
        finally:
            release(eid)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('targets', nargs='*')
    ap.add_argument('--mem', type=float, default=TOTAL_GIB, help='ask for at most this many GiB')
    ap.add_argument('--cone', metavar='FILE', help='print what an edit to FILE rebuilds')
    ap.add_argument('--profile', action='store_true', help='run under lakeprof')
    ap.add_argument('--dry-run', action='store_true', help='print the plan, build nothing')
    ap.add_argument('--seed', metavar='MODULES_JSON', help="replace map/build.json by S37's rows")
    a = ap.parse_args(argv)
    if a.seed:
        with open(a.seed) as f:
            write_build(seed(json.load(f)))
        return 0
    cpus = os.cpu_count() or 1
    g = Graph()
    if a.cone:
        return cone_cmd(g, a.cone, cpus)
    return build_cmd(g, a, cpus)


if __name__ == '__main__':
    sys.exit(main())
