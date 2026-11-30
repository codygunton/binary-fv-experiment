#!/usr/bin/env python3
"""Memory-bounded wave build of ZesuExec (S31 finish, rule 13).

Topologically orders ZesuExec modules by their imports and builds them in waves: each wave is
one `flock fullbuild.lock systemd-run ... MemoryMax=64G lake build +M...` over modules whose
ZesuExec imports are built, chosen so the estimated memory stays under BUDGET. A module that
fails without a Lean error in its own file (killed) is retried alone. Modules with Lean errors
and their dependants are reported, not retried. Samples peak RSS per module.
"""
import json
import os
import re
import subprocess
import sys
import threading
import time

# Package = the directory above this script; logs under $WAVEBUILD_OUT (default a per-package dir).
P = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.environ.get('WAVEBUILD_OUT') or os.path.join(
    '/home/cody/.cache/zesu-tmp/wavebuild', P.strip('/').replace('/', '_'))
LOCK = '/home/cody/.cache/zesu-tmp/fullbuild.lock'
BUDGET = 52.0
IMP = re.compile(r'^(?:(?:public|meta|private)\s+)*import\s+([A-Za-z0-9_.]+)', re.M)

# seeded from the S31 full build's measured peaks
peak = {k: v for k, v in json.load(open('/home/cody/.cache/zesu-tmp/s31/finish/status.json'))
        .get('peak', {}).items()}  # rel file -> GB


def sampler(stop):
    while not stop.is_set():
        for pid in os.listdir('/proc'):
            if not pid.isdigit():
                continue
            try:
                with open(f'/proc/{pid}/cmdline', 'rb') as f:
                    args = f.read().split(b'\0')
                if not args or not args[0].endswith(b'/lean'):
                    continue
                files = [a.decode() for a in args if a.endswith(b'.lean')]
                if not files or 'wt-s305b' not in files[-1]:
                    continue
                with open(f'/proc/{pid}/statm') as f:
                    rss = int(f.read().split()[1]) * 4096 / 2**30
                rel = files[-1].split('exec-spike/', 1)[-1]
                if rss > peak.get(rel, 0):
                    peak[rel] = rss
            except (OSError, IndexError, ValueError):
                pass
        time.sleep(0.5)


def modules():
    mods = {}
    for root, _, files in os.walk(os.path.join(P, 'ZesuExec')):
        for fn in files:
            if fn.endswith('.lean'):
                rel = os.path.relpath(os.path.join(root, fn), P)
                mods[rel[:-5].replace('/', '.')] = rel
    mods['ZesuExec'] = 'ZesuExec.lean'
    deps = {}
    for m, rel in mods.items():
        txt = open(os.path.join(P, rel)).read()
        head = txt.split('\nnamespace', 1)[0]
        deps[m] = {d for d in IMP.findall(head) if d in mods}
    return mods, deps


def estimate(rel, size):
    base = os.path.basename(rel)
    if rel in peak:
        return max(peak[rel] * 1.3, 2.5)
    if base.startswith('Runs'):
        return 20.0
    if (base.startswith(('Proof', 'Leaves', 'RunAliases', 'NetLeaves', 'Snaps', 'Ip3'))
            or base in ('Vc.lean', 'Reach.lean', 'Cuts.lean') or size > 100_000):
        return 7.0
    return 3.0


def olean(m):
    return os.path.join(P, '.lake/build/lib/lean', m.replace('.', '/') + '.olean')


def run_wave(n, targets):
    cmd = ['/usr/bin/flock', LOCK, 'systemd-run', '--user', '--scope',
           '--slice=zesuworkloads.slice', '-p', 'MemoryMax=64G', '-q', '--',
           'lake', 'build'] + ['+' + t for t in targets]
    log = os.path.join(OUT, f'wave_{n:03d}.log')
    t0 = time.time()
    with open(log, 'w') as f:
        f.write(' '.join(cmd) + '\n')
        f.flush()
        rc = subprocess.call(cmd, cwd=P, stdout=f, stderr=subprocess.STDOUT)
    return rc, open(log).read(), time.time() - t0, t0


def main():
    os.makedirs(OUT, exist_ok=True)
    mods, deps = modules()
    sizes = {m: os.path.getsize(os.path.join(P, r)) for m, r in mods.items()}
    only = set(sys.argv[1:])
    if only:  # restrict to these modules and their transitive deps
        keep, todo = set(), list(only)
        while todo:
            m = todo.pop()
            if m not in keep:
                keep.add(m)
                todo.extend(deps[m])
        mods = {m: r for m, r in mods.items() if m in keep}
    done, failed, blocked = set(), {}, set()
    # already up to date: olean newer than source and all deps (cheap pre-pass is unsafe with
    # lake traces, so let lake decide; everything is scheduled)
    stop = threading.Event()
    threading.Thread(target=sampler, args=(stop,), daemon=True).start()
    alone = set()
    n = 0
    status = {'waves': []}
    while True:
        ready = [m for m in mods if m not in done and m not in failed and m not in blocked
                 and deps[m] <= done]
        if not ready:
            break
        ready.sort(key=lambda m: -estimate(mods[m], sizes[m]))
        wave, used = [], 0.0
        for m in ready:
            if m in alone:
                if not wave:
                    wave = [m]
                    break
                continue
            e = estimate(mods[m], sizes[m])
            if not wave or used + e <= BUDGET:
                wave.append(m)
                used += e
        n += 1
        rc, text, dt, t0 = run_wave(n, wave)
        ok, bad = [], []
        for m in wave:
            o = olean(m)
            if os.path.exists(o) and os.path.getmtime(o) >= t0 - 1 or (
                    rc == 0):
                ok.append(m)
            else:
                bad.append(m)
        done.update(ok)
        for m in bad:
            rel = mods[m]
            errs = [l for l in text.splitlines() if rel in l and 'error' in l
                    and 'exited with code' not in l]
            if errs:
                failed[m] = errs
            elif m in alone:
                failed[m] = ['failed alone without Lean error (see log)']
            else:
                alone.add(m)
        # dependants of failed modules
        changed = True
        while changed:
            changed = False
            for m in mods:
                if m not in blocked and m not in failed and (deps[m] & (set(failed) | blocked)):
                    blocked.add(m)
                    changed = True
        w = {'n': n, 'rc': rc, 'secs': round(dt, 1), 'est': round(used, 1), 'mods': wave,
             'bad': bad}
        status['waves'].append(w)
        print(json.dumps(w), flush=True)
        status.update(done=len(done), failed=failed, blocked=sorted(blocked),
                      peak={k: round(v, 2) for k, v in sorted(peak.items(), key=lambda kv: -kv[1])})
        json.dump(status, open(os.path.join(OUT, 'status.json'), 'w'), indent=1)
    stop.set()
    print(f'done {len(done)} failed {len(failed)} blocked {len(blocked)} of {len(mods)}')
    top = sorted(peak.items(), key=lambda kv: -kv[1])[:10]
    for k, v in top:
        print(f'peak {v:.2f} GiB {k}')


if __name__ == '__main__':
    main()
