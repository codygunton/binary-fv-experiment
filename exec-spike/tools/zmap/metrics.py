"""Metrics, history, forecast, agent brief and the check (programme plan S10.4, S10.7).

`compute(map, items, per_agent, build)` returns `metrics.json`: one object per group of plan
S10.4 (`coverage`, `trust`, `contracts`, `meaning`, `automation`, `effort`, `build`,
`map_precision`, `census`, `fragility`, `forecast`) and of S29 (`tiers`, `replay`, `reuse`,
`varloc`, `fit`), each a dict of named values and tables (`{"columns": [...], "rows": [[...]]}`).
It also sets each function's `forecast` in the map. Groups without data say so in `note`.

`append_history` adds one line per commit to `history.jsonl` (the line of the same commit is
replaced): the coverage headline and every target function's state and meaning level.
"""
import datetime
import glob
import json
import os
import re
import statistics
import subprocess
from collections import Counter, defaultdict

from .merge import CLASSES, CLOSED, MEANING, PROVED, STATES

UNITS = ('functions', 'instructions', 'cut_points', 'loops', 'call_sites')
BUCKETS = ('closed', 'closed-on-assumptions', 'conditional', 'open')
GROUPS = ('coverage', 'trust', 'contracts', 'meaning', 'automation', 'effort', 'build',
          'map_precision', 'census', 'fragility', 'forecast', 'tiers', 'replay', 'reuse',
          'varloc', 'fit')
PCTS = (25, 50, 75)


def table(columns, rows):
    return {'columns': list(columns), 'rows': [list(r) for r in rows]}


def bucket(f):
    s = f['state']
    if s in CLOSED:
        return 'closed'
    if s in ('closed-on-assumptions', 'conditional'):
        return s
    return 'open'


def units(f):
    return {'functions': 1, 'instructions': f['n_instr'], 'cut_points': len(f['cuts']),
            'loops': len(f['loops']), 'call_sites': len(f['calls'])}


def pct(vals, p):
    """Linear-interpolated percentile of a non-empty list."""
    v = sorted(vals)
    if len(v) == 1:
        return v[0]
    k = (len(v) - 1) * p / 100
    lo = int(k)
    hi = min(lo + 1, len(v) - 1)
    return v[lo] + (v[hi] - v[lo]) * (k - lo)


def _lines(path):
    try:
        with open(path) as f:
            return sum(1 for _ in f)
    except OSError:
        return 0


def _r(x, n=4):
    return round(x, n) if isinstance(x, float) else x


# ---------------------------------------------------------------------------------- groups

def coverage(target):
    tot = {u: Counter() for u in UNITS}
    for f in target:
        for u, n in units(f).items():
            tot[u][bucket(f)] += n
    rows = [[u] + [tot[u][b] for b in BUCKETS] + [sum(tot[u].values())] for u in UNITS]
    per_class = []
    for c in CLASSES:
        cnt = Counter()
        for f in target:
            if c in f['classes']:
                cnt[bucket(f)] += len(f['cuts'])
        per_class.append([c] + [cnt[b] for b in BUCKETS] + [sum(cnt.values())])
    cp = tot['cut_points']
    return {'headline': {'cut_points_closed': cp['closed'],
                         'cut_points_closed_on_assumptions': cp['closed-on-assumptions'],
                         'cut_points_total': sum(cp.values())},
            'by_unit': table(('unit',) + BUCKETS + ('total',), rows),
            'cut_points_by_class': table(('class',) + BUCKETS + ('total',), per_class),
            'states': dict(Counter(f['state'] for f in target))}


def trust(m, target, reviews_csr, package_dir):
    by_id = {f['id']: f for f in m['functions']}
    assumed = [f for f in m['functions'] if f['assumed'] and not f['service']]
    csr_total = sorted({k.split(':', 1)[1] for f in target for b in f['blockers']
                        if b['kind'] == 'unsupported-form' for k in b['detail'] if ':' in k})
    defined = sorted(k for k in reviews_csr if reviews_csr[k].get('defined'))
    tested = sorted(k for k in reviews_csr if reviews_csr[k].get('emulator_tested'))
    zx = os.path.join(package_dir, 'ZesuExec')
    contracts = sum(_lines(p) for p in glob.glob(os.path.join(zx, 'Fn', '*', 'Spec.lean')))
    services = _lines(os.path.join(zx, 'Service.lean')) + sum(
        _lines(p) for p in glob.glob(os.path.join(zx, 'Service', '*.lean')))
    hunks = 0
    for p in glob.glob(os.path.join(package_dir, 'sail', '*.patch')):
        with open(p) as f:
            hunks += sum(1 for line in f if line.startswith('@@'))
    configured = 0
    rel = os.path.join(zx, 'Sail', 'Rel.lean')
    if os.path.exists(rel):
        with open(rel) as f:
            src = f.read().split('\n')
        for i, line in enumerate(src):
            if line.startswith('structure Configured'):
                j = i
                while j < len(src) and src[j].strip():
                    j += 1
                configured = j - i
    rev = Counter((f['contract'] or {}).get('review') for f in m['functions'] if f['contract'])
    rests = [[f['id'], f['name'], f['state'],
              ', '.join(by_id[r]['name'] for r in f['rests_on']) or '-']
             for f in m['functions'] if f['state'] in PROVED]
    obl = [[t['fn'], t['name'], t['from_name'], t['note']]
           for t in m.get('trust', []) if t['kind'] == 'obligation' and t['open']]
    return {'assumed_non_service': len(assumed),
            'assumed_non_service_fns': [f['id'] for f in assumed],
            'csr': {'defined': len(defined), 'emulator_tested': len(tested),
                    'total': len(csr_total), 'numbers': csr_total},
            'trusted_lines': {'contracts': contracts, 'service_definitions': services,
                              'sail_patch_hunks': hunks, 'configured': configured},
            'contracts_reviewed': rev.get('reviewed', 0),
            'contracts_unreviewed': rev.get('unreviewed', 0),
            'rests_on': table(('fn', 'name', 'state', 'rests on'), rests),
            'obligations_open': len(obl),
            'obligations': table(('obligor', 'name', 'imposed by', 'obligation'), obl)}


def rework(fid, history):
    """Changes of a function's contract hashes after its first dependent proof (history)."""
    seen = None
    n = 0
    for h in history:
        e = (h.get('hashes') or {}).get(fid)
        if not e:
            continue
        key = (e.get('pre'), e.get('post'), e.get('cuts'), e.get('callees'))
        if seen is not None and key != seen:
            n += 1
        if seen is not None or e.get('dep'):
            seen = key
    return n


def contracts(m, history):
    rows = []
    for f in m['functions']:
        c = f['contract']
        if not c and not f['hashes']:
            continue
        rows.append([f['id'], f['name'], (c or {}).get('contract', '-'),
                     (c or {}).get('review', '-'), f['nonvacuity'] or '-', f['snapshot'] or '-',
                     rework(f['id'], history)])
    return {'contracts': table(('fn', 'name', 'contract', 'review', 'non-vacuity', 'snapshot',
                                'rework'), rows),
            'missing_nonvacuity': sum(1 for r in rows if r[4] == '-'),
            'missing_snapshot': sum(1 for r in rows if r[5] == '-')}


def meaning(m, target, package_dir):
    by_id = {f['id']: f for f in m['functions']}
    good = ('spec-sail', 'model')
    memo = {}

    def complete(fid, stack=()):
        if fid in memo:
            return memo[fid]
        f = by_id[fid]
        ok = f['meaning'] in good and all(
            complete(c, stack + (fid,)) for c in f['callees'] if c != fid and c not in stack)
        memo[fid] = ok
        return ok

    fn_cnt = Counter(f['meaning'] for f in target)
    cp_cnt = Counter()
    for f in target:
        cp_cnt[f['meaning']] += len(f['cuts'])
    comp = sum(len(f['cuts']) for f in target if complete(f['id']))
    rows = []
    cdir = os.path.join(package_dir, 'ZesuExec', 'Compliance')
    for f in m['functions']:
        if not f['status_id']:
            continue
        key = f['status_id'].split('.')[-1]
        files = [p for p in glob.glob(os.path.join(cdir, '*.lean'))
                 if os.path.basename(p).startswith(key)]
        rows.append([f['id'], f['name'], f['meaning'], sum(_lines(p) for p in files)])
    return {'functions': {k: fn_cnt.get(k, 0) for k in MEANING},
            'cut_points': {k: cp_cnt.get(k, 0) for k in MEANING},
            'meaning_complete_cut_points': comp,
            'compliance_lines': table(('fn', 'name', 'meaning', 'compliance lines'), rows)}


def residual_class(residual):
    from .costmodel import residual_class as rc
    return rc(residual)


def automation(m, pre_revision):
    st = Counter()
    by_class = defaultdict(Counter)
    rules = Counter()
    hand = []
    per_fn = []
    new_st = Counter()
    for f in m['functions']:
        if not f['vc_cuts']:
            continue
        for c in f['vc_cuts']:
            if (c.get('thm') or {}).get('rule', '').startswith('auto'):
                rules[c['thm']['rule']] += 1
            for lf in c['leaves']:
                s = lf.get('state', 'open')
                st[s] += 1
                if f['id'] not in pre_revision:
                    new_st[s] += 1
                k = 'auto' if s == 'auto' else residual_class(lf.get('residual'))
                by_class[k][s] += 1
                th = lf.get('thm') or {}
                if th.get('rule', '').startswith('auto'):
                    rules[th['rule']] += 1
                if s == 'manual' and th.get('lines'):
                    hand.append(th['lines'][1] - th['lines'][0] + 1)
        lv = f['leaves']
        per_fn.append([f['id'], f['name'], lv['auto'], lv['manual'], lv['open'], f['auto_share']])
    n = sum(st.values())
    nn = sum(new_st.values())
    return {'auto_share': _r(st['auto'] / n) if n else None,
            'leaves': dict(st),
            'auto_share_after_revision': _r(new_st['auto'] / nn) if nn else None,
            'leaves_after_revision': dict(new_st),
            'by_residual_class': table(('class', 'auto', 'manual', 'open'),
                                       [[k, v['auto'], v['manual'], v['open']]
                                        for k, v in sorted(by_class.items())]),
            'per_function': table(('fn', 'name', 'auto', 'manual', 'open', 'auto share'), per_fn),
            'rule_hits': dict(rules),
            'hand_lines_per_manual_leaf': _r(statistics.mean(hand), 2) if hand else None}


EFFORT_KEYS = ('usd', 'totalTokens', 'requests', 'minutes', 'builds')


def _sum(items):
    t = {k: 0.0 for k in EFFORT_KEYS}
    for i in items:
        c = i.get('cost') or {}
        for k in EFFORT_KEYS:
            t[k] += (i.get('minutes') or 0) if k == 'minutes' else (c.get(k) or 0)
    return {k: round(v, 2) for k, v in t.items()}


def effort(m, items, per_agent):
    by_kind = defaultdict(list)
    for i in items:
        by_kind[i.get('kind') or '-'].append(i)
    kinds = [[k, len(v)] + [_sum(v)[x] for x in EFFORT_KEYS] for k, v in sorted(by_kind.items())]
    fns = []
    for f in m['functions']:
        c = f['cost']['all']
        if not c['items']:
            continue
        cuts = len(f['cuts']) or 1
        fns.append([f['id'], f['name'], f['state'], c['items'], round(c['usd'], 2),
                    c['totalTokens'], c['requests'], c['minutes'], c['builds'],
                    round(c['usd'] / cuts, 2), round(c['usd'] / max(f['n_instr'], 1), 4)])
    total = _sum(items)
    infra = _sum(by_kind.get('infra', []))
    sess = sum(a['session']['usd'] for a in per_agent.values())
    un = sum(a['unattributed']['usd'] for a in per_agent.values())
    agents = [[a, round(v['session']['usd'], 2), round(v['items']['usd'], 2),
               round(v['unattributed']['usd'], 2), v['unattributed_share'], v['session']['unknown']]
              for a, v in sorted(per_agent.items(), key=lambda kv: -kv[1]['session']['usd'])]
    unknown = sum(a['session']['unknown'] for a in per_agent.values())
    reqs = sum(a['session']['requests'] for a in per_agent.values())
    return {'total': total, 'session_usd': round(sess, 2), 'unattributed_usd': round(un, 2),
            'unattributed_share': _r(un / sess) if sess else None,
            'unknown_cost_requests': unknown,
            'unknown_cost_share': _r(unknown / reqs) if reqs else None,
            'infrastructure_share': _r(infra['usd'] / total['usd']) if total['usd'] else None,
            'abandoned': _sum([i for i in items if i.get('outcome') == 'abandoned']),
            'by_kind': table(('kind', 'items') + EFFORT_KEYS, kinds),
            'by_function': table(('fn', 'name', 'state', 'items', 'usd', 'tokens', 'requests',
                                  'minutes', 'builds', 'usd/cut', 'usd/instr'), fns),
            'by_agent': table(('agent', 'session usd', 'in items usd', 'unattributed usd',
                               'unattributed share', 'unknown-cost requests'), agents)}


def build(m, b):
    """Per-module measurements of `map/build.json` (written by `tools/build.py`)."""
    if not b:
        return {'note': 'no data: map/build.json is missing (tools/build.py writes it)'}
    mods = b.get('modules', [])
    cpu = sum(x.get('cpu_s') or 0 for x in mods)
    instr = sum(f['n_instr'] for f in m['functions'] if f['state'] in PROVED)
    return {'generated': b.get('generated'),
            'total': {'wall_s': round(sum(x.get('wall_s') or 0 for x in mods), 1),
                      'cpu_s': round(cpu, 1),
                      'peak_gib_max': max((x.get('peak_gib') or 0 for x in mods), default=0)},
            'cpu_s_per_proved_instruction': _r(cpu / instr) if instr else None,
            'modules': table(('module', 'wall s', 'cpu s', 'peak GiB', 'ok'),
                             [[x['module'], x.get('wall_s'), x.get('cpu_s'), x.get('peak_gib'),
                               x.get('ok')] for x in mods])}


def map_precision(m, target):
    by_id = {f['id']: f for f in m['functions']}
    res = Counter(c['resolution'] for f in target for c in f['calls'] if c['kind'] == 'indirect')
    unres = sum(len(b['detail']) if isinstance(b['detail'], list) else 1
                for f in target for b in f['blockers'] if b['kind'] == 'indirect-jump-unresolved')
    tables = sum(len(f['jump_tables']) for f in target)
    # recursion through direct calls only (what survives once heuristic edges go)
    direct = {f['id']: {t for c in f['calls'] if c['resolution'] == 'direct' for t in c['targets']}
              for f in target}
    surviving = []
    for f in target:
        if not f['recursive']:
            continue
        seen, todo = set(), list(direct.get(f['id'], ()))
        while todo:
            x = todo.pop()
            if x == f['id']:
                surviving.append(f['id'])
                break
            if x in seen or x not in direct:
                continue
            seen.add(x)
            todo.extend(direct[x])
    return {'indirect_calls_by_resolution': dict(res),
            'indirect_jumps': {'resolved_tables': tables, 'unresolved': unres},
            'recursive': sum(1 for f in target if f['recursive']),
            'recursive_through_direct_calls': len(surviving),
            'recursive_through_direct_calls_fns': [by_id[x]['name'] for x in surviving]}


def fragility(m, package_dir):
    """Plan S31 step 7: the address literals `zmap names check` rejects in the hand-written Lean
    files under `ZesuExec/` (must be 0), per file."""
    from . import names
    bad = names.check_count(package_dir)
    rows = [[rel, len(xs)] for rel, xs in sorted(bad.items())]
    return {'names_check_literals': sum(len(xs) for xs in bad.values()),
            'address_literals': table(('file', 'literals'), rows)}


def ledger_by_fn(m, items):
    """Costed items per map function id (status aliases resolved)."""
    by_fn = {f['id'] for f in m['functions']}
    alias = {f['status_id']: f['id'] for f in m['functions'] if f.get('status_id')}
    led = defaultdict(list)
    for i in items:
        fid = alias.get(i.get('fn'), i.get('fn'))
        if fid in by_fn:
            led[fid].append(i)
    return led


def ledgered(led, fid, key):
    """All ledgered `cost[key]` of one function."""
    return sum((i.get('cost') or {}).get(key) or 0 for i in led.get(fid, ()))


def families(m, led):
    """Generic-copy target functions with ledger items, by stem; each list in order of its
    first item, so the first copy comes first."""
    fams = defaultdict(list)
    for f in m['functions']:
        if f['set'] == 'target' and 'generic-copy' in f['classes'] and led.get(f['id']):
            fams[f['stem']].append(f)
    for fs in fams.values():
        fs.sort(key=lambda f: min(i.get('ts') or '' for i in led[f['id']]))
    return fams


def sampled_classes(m, led):
    """Plan S34 step 5: a class is sampled when a function in it is closed, or has at least
    `SAMPLED_MIN_CLOSED_CUTS` closed cut points and ledgered cost."""
    return {c for f in m['functions']
            if f['state'] in CLOSED
            or (sum(1 for p in f.get('cut_points') or () if p.get('closed')) >= SAMPLED_MIN_CLOSED_CUTS
                and ledgered(led, f['id'], 'usd') > 0)
            for c in f['classes']}


# Plan S34 step 5. `sort.block.block__anon_10553` closed 465 map cut points, 88 of them reachable
# only with duplicate keys (GO.md S28 sitting 7, "Condition 4"), so 377 with distinct keys. A
# function recorded in `map/reviews.json` `distinct_keys` with `distinct: false` is costed per
# open cut point at that copy's ledgered cost over these 377.
DUP_KEYS_REF, DUP_KEYS_REF_CUTS = 'f_80076ed0', 377
# Plan S34 step 5: every copy is costed at its family's first-copy rate, except a family whose
# measured later-copy ratio is under this, which keeps the reuse discount.
REUSE_DISCOUNT_BELOW = 0.4
SAMPLED_MIN_CLOSED_CUTS = 30
RATE_KEYS = ('usd', 'totalTokens')


def fully_ledgered(m, led, excluded=()):
    """Functions whose whole proof is in the ledger (plan S29): proved or conditional, with a
    `contract` item (the proof was ledgered from its contract on), and not listed in
    `waivers.json` `not_fully_ledgered` (proved before the ledger, later items cover only
    refinements)."""
    return [f for f in m['functions']
            if (f['state'] in PROVED or f['state'] == 'conditional') and f['id'] not in excluded
            and any(i.get('kind') == 'contract' for i in led.get(f['id'], ()))]


def forecast(m, target, items, excluded=(), census_by_id=None, distinct_keys=None):
    """Open work x measured dollars and tokens per unit of work (plan S10.4, S18, S29, S34).

    Sample: the fully ledgered functions; each gives one rate, all its items' dollars (tokens)
    over its units. Totals sum over size bands (a function is in exactly one) the band's open
    units times the 25th/50th/75th percentile of the band's sample rates; a band without a
    sample takes the pooled sample.

    Copies (plan S34 step 5, `by_copy`), taken out of their bands, one rate for all percentiles:
    a function with `distinct_keys` (`map/reviews.json`) `distinct: false` costs its open cut
    points at `DUP_KEYS_REF`'s ledgered cost over `DUP_KEYS_REF_CUTS`; any other generic copy of
    a stem (`families`) whose first copy is in the sample costs its open units at the first
    copy's rate, times the mean later-copy ratio (proved later copies, by dollars; by tokens for
    tokens) when that ratio is under `REUSE_DISCOUNT_BELOW`. `by_copy` lists those with open
    units.

    Two units. Cut points: a function's open cut points are all its cuts when unproved, the cuts
    with an open item when it has a plan. Leaves (the S18 census, `census_by_id`: census.json
    records by id): a function's open leaves are its census leaves, or for a plan those at its
    open cut points; a function the census did not finish takes its open cut points times the
    census leaves per cut point over finished target functions (`open_leaves_from_cuts`). The
    headline (`totals_usd`, `totals_tokens`, `by_band`, `by_class`, each function's `forecast`)
    is in leaves when there is a census, else in cut points; `per_cut` always has cut points.
    `unsampled_share`: open units in a class `sampled_classes` does not cover."""
    led = ledger_by_fn(m, items)
    band = {f['id']: f['classes'][0] for f in m['functions']}
    distinct_keys = distinct_keys or {}
    fams = families(m, led)
    sampled = sampled_classes(m, led)
    tids = {f['id'] for f in target}

    def open_cuts(f):
        if f['state'] in PROVED or f['service']:
            return 0
        return f['open_cuts'] if f['vc_cuts'] else len(f['cuts'])

    cuts_unit = {'name': 'cut', 'size': lambda f: len(f['cuts']), 'open': open_cuts}
    units = {'cut': cuts_unit}
    estimated = 0
    if census_by_id:
        fin = {k: r for k, r in census_by_id.items() if (r.get('run') or {}).get('finished')}
        ft = [f for f in target if f['id'] in fin]
        fc = sum(len(f['cuts']) for f in ft)
        lpc = sum(fin[f['id']]['run']['leaves'] for f in ft) / fc if fc else 0

        def leaves_of(f):
            r = fin.get(f['id'])
            return r['run']['leaves'] if r else None

        def open_leaves(f):
            oc = open_cuts(f)
            r = fin.get(f['id'])
            if not oc or r is None:
                return oc * lpc
            if not f['vc_cuts']:
                return r['run']['leaves']
            per = {x[0]: x[1] for x in r['run'].get('per_cut') or ()}
            pcs = [p['pc'] for p in f['cut_points'] if not p['closed']]
            return sum(per[pc] if pc in per else lpc for pc in pcs)
        estimated = sum(open_cuts(f) for f in target if open_cuts(f) and f['id'] not in fin)
        units['leaf'] = {'name': 'leaf', 'size': leaves_of, 'open': open_leaves,
                         'per_cut': lpc}

    def copy_rates(unit, sample):
        """{fn: (rule, unit name, open units, usd rate, tokens rate)} for the copies."""
        sids = {f['id'] for f in sample}
        dup = ([ledgered(led, DUP_KEYS_REF, k) / DUP_KEYS_REF_CUTS for k in RATE_KEYS]
               if led.get(DUP_KEYS_REF) else None)
        out = {}
        for f in target:
            if dup and (distinct_keys.get(f['id']) or {}).get('distinct') is False:
                out[f['id']] = ('duplicate keys', 'cut', open_cuts(f), *dup)
                continue
            fs = fams.get(f['stem']) if 'generic-copy' in f['classes'] else None
            if not fs or fs[0]['id'] not in sids:
                continue
            first = fs[0]
            base = [ledgered(led, first['id'], k) for k in RATE_KEYS]
            r = [b / unit['size'](first) for b in base]
            later = [g for g in fs[1:] if g['state'] in PROVED]
            ratio = [statistics.mean(ledgered(led, g['id'], k) / b for g in later)
                     if later and b else 1 for k, b in zip(RATE_KEYS, base)]
            if later and base[0] and ratio[0] < REUSE_DISCOUNT_BELOW:
                out[f['id']] = ('reuse discount', unit['name'], unit['open'](f),
                                *(x * q for x, q in zip(r, ratio)))
            else:
                out[f['id']] = ('first copy', unit['name'], unit['open'](f), *r)
        return out

    def project(unit):
        sample = [f for f in fully_ledgered(m, led, excluded) if unit['size'](f)]
        copies = copy_rates(unit, sample)

        def rate(f, key):
            return sum((i.get('cost') or {}).get(key) or 0 for i in led[f['id']]) / unit['size'](f)

        def rates(fs):
            return [rate(f, 'usd') for f in fs], [rate(f, 'totalTokens') for f in fs]
        pooled = rates(sample)

        def q(vals, p):
            return pct(vals, p) if vals else None

        def row(label, ou, fs):
            (usd, tok), has = (rates(fs), True) if fs else (pooled, False)
            u = {p: q(usd, p) for p in PCTS}
            t = {p: q(tok, p) for p in PCTS}
            return ([label, round(ou), len(fs) if has else 'pooled']
                    + [_r(u[50], 3), None if t[50] is None else round(t[50])]
                    + [None if u[p] is None else round(ou * u[p]) for p in PCTS]
                    + [None if t[p] is None else round(ou * t[p]) for p in PCTS]), u, t

        tot_usd = {p: 0.0 for p in PCTS}
        tot_tok = {p: 0.0 for p in PCTS}
        by_band, band_rates = [], {}
        for b in sorted({band[f['id']] for f in target}):
            ou = sum(unit['open'](f) for f in target if band[f['id']] == b and f['id'] not in copies)
            r, u, t = row(b, ou, [f for f in sample if band[f['id']] == b])
            band_rates[b] = (u, t)
            by_band.append(r)
            for p in PCTS:
                tot_usd[p] += ou * (u[p] or 0)
                tot_tok[p] += ou * (t[p] or 0)
        by_id = {f['id']: f for f in target}
        copy_rows = []
        for fid, (rule, un, ou, cu, ct) in sorted(copies.items()):
            if ou:
                copy_rows.append([fid, by_id[fid]['name'], rule, un, round(ou), _r(cu, 3),
                                  round(ct), round(ou * cu, 2), round(ou * ct)])
            for p in PCTS:
                tot_usd[p] += ou * cu
                tot_tok[p] += ou * ct
        open_total = unsampled = 0
        per_fn = {}
        for f in target:
            ou = unit['open'](f)
            open_total += ou
            if any(c not in sampled for c in f['classes']):
                unsampled += ou
            if f['id'] in copies:
                _, _, co, cu, ct = copies[f['id']]
                per_fn[f['id']] = (dict({f'p{p}': round(co * cu, 2) for p in PCTS},
                                        **{f'tokens_p{p}': round(co * ct) for p in PCTS})
                                   if co else None)
                continue
            u, t = band_rates[band[f['id']]]
            per_fn[f['id']] = (dict({f'p{p}': round(ou * u[p], 2) for p in PCTS},
                                    **{f'tokens_p{p}': round(ou * t[p]) for p in PCTS})
                               if ou and u[50] is not None else None)
        by_class = [row(c, sum(unit['open'](f) for f in target if c in f['classes']),
                        [f for f in sample if c in f['classes']])[0] for c in CLASSES]
        n = unit['name']
        ns = {'leaf': 'leaves', 'cut': 'cuts'}[n]
        cols = (f'open {ns}', 'sample functions', f'$/{n} p50', f'tokens/{n} p50',
                '$ p25', '$ p50', '$ p75', 'tokens p25', 'tokens p50', 'tokens p75')
        rate_rows = [[f['id'], f['name'], f['state'], unit['size'](f), len(led[f['id']]),
                      round(sum((i.get('cost') or {}).get('usd') or 0 for i in led[f['id']]), 2),
                      _r(rate(f, 'usd'), 3), round(rate(f, 'totalTokens'))] for f in sample]
        return per_fn, {
            'unit': n, 'sample_functions': [f['id'] for f in sample],
            'totals_usd': {f'p{p}': round(tot_usd[p]) for p in PCTS},
            'totals_tokens': {f'p{p}': round(tot_tok[p]) for p in PCTS},
            f'open_{ns}': round(open_total),
            'unsampled_share': _r(unsampled / open_total) if open_total else None,
            'sample': table(('fn', 'name', 'state', ns, 'items', 'usd', f'usd/{n}',
                             f'tokens/{n}'), rate_rows),
            'by_band': table(('size band',) + cols, by_band),
            'by_copy': table(('fn', 'name', 'rule', 'unit', 'open', 'usd/unit', 'tokens/unit',
                              'usd', 'tokens'), copy_rows),
            'by_class': table(('class',) + cols, by_class)}

    per_fn_cut, cut = project(cuts_unit)
    if 'leaf' in units:
        per_fn, out = project(units['leaf'])
        out['open_cut_points'] = cut['open_cuts']
        out['census_leaves_per_cut'] = _r(units['leaf']['per_cut'], 3)
        out['open_leaves_from_cuts'] = estimated
    else:
        per_fn, out = per_fn_cut, dict(cut)
        out['open_cut_points'] = cut['open_cuts']
    for f in target:
        f['forecast'] = per_fn[f['id']]
    out['excluded'] = sorted(excluded)
    out['per_cut'] = {k: cut[k] for k in ('totals_usd', 'totals_tokens', 'unsampled_share',
                                          'sample_functions', 'by_band')}
    return out


# ---------------------------------------------------------------------------------- census

def load_census(package_dir):
    """`map/census.json` records by function id (S18), or None."""
    c = _read_json(os.path.join(package_dir, 'map', 'census.json'))
    if not isinstance(c, dict):
        return None
    return c


def attach_census(m, c):
    """Each map function the census ran gets `census`: run finished, leaves, seconds, peak MiB,
    and the `leaf_diag` phase's finished flag, leaves diagnosed and residual class counts (the
    viewer's Census layer)."""
    by = {r['id']: r for r in (c or {}).get('functions', [])}
    skipped = {s['id']: s for s in (c or {}).get('skipped', [])}
    for f in m['functions']:
        r = by.get(f['id'])
        if r:
            run, dg = r.get('run') or {}, r.get('diag') or {}
            f['census'] = {'finished': bool(run.get('finished')), 'leaves': run.get('leaves'),
                           'seconds': run.get('seconds'), 'peak_mib': run.get('peak_mib'),
                           'killed': run.get('killed'),
                           'diag_finished': dg.get('finished'),
                           'diag_leaves': dg.get('leaves_done'), 'classes': dg.get('classes')}
        elif f['id'] in skipped:
            f['census'] = {'finished': False, 'skipped': skipped[f['id']].get('blockers')}
        else:
            f['census'] = None
    return by


def census(m, target, c):
    """S18 measures over the target set: share of cut points where the run finished; leaves
    (and diagnosed residual classes) per cut point per structural class; functions not finished
    (run or diagnosis) and why, and functions the census skipped with their blockers."""
    if not c:
        return {'note': 'no data: census.json is written by S18'}
    by = {r['id']: r for r in c.get('functions', [])}
    skipped = {s['id']: s for s in c.get('skipped', [])}
    cuts = sum(len(f['cuts']) for f in target)
    fin = [f for f in target if (by.get(f['id'], {}).get('run') or {}).get('finished')]
    fin_cuts = sum(len(f['cuts']) for f in fin)
    leaves = sum(by[f['id']]['run']['leaves'] for f in fin)
    res = sorted({k for r in by.values() for k in ((r.get('diag') or {}).get('classes') or {})})
    rows = []
    for cl in CLASSES:
        fs = [f for f in fin if cl in f['classes']]
        fc = sum(len(f['cuts']) for f in fs)
        dg = [f for f in fs if (by[f['id']].get('diag') or {}).get('finished')]
        dc = sum(len(f['cuts']) for f in dg)
        rc = Counter()
        for f in dg:
            rc.update(by[f['id']]['diag'].get('classes') or {})
        rows.append([cl, len(fs), fc, sum(by[f['id']]['run']['leaves'] for f in fs),
                     _r(sum(by[f['id']]['run']['leaves'] for f in fs) / fc, 3) if fc else None]
                    + [_r(rc[k] / dc, 3) if dc else None for k in res])
    nf = []
    for f in target:
        r = by.get(f['id'])
        if r is None:
            why = ('skipped: ' + ', '.join(skipped[f['id']].get('blockers') or [])
                   if f['id'] in skipped else 'not in census')
            nf.append([f['id'], f['name'], len(f['cuts']), 'run', why])
            continue
        run, dg = r.get('run') or {}, r.get('diag') or {}
        if not run.get('finished'):
            nf.append([f['id'], f['name'], len(f['cuts']), 'run',
                       f'{run.get("killed")}; last cut {run.get("last_cut")}, paths {run.get("paths")}'])
        elif dg and not dg.get('finished'):
            nf.append([f['id'], f['name'], len(f['cuts']), 'diag',
                       f'{dg.get("killed")}; {dg.get("leaves_done")} of {dg.get("leaves_total")} leaves'])
    rc_all = Counter()
    for r in by.values():
        rc_all.update((r.get('diag') or {}).get('classes') or {})
    return {'target_functions': len(target), 'functions_run': sum(f['id'] in by for f in target),
            'functions_finished': len(fin), 'functions_skipped': sum(f['id'] in skipped for f in target),
            'cut_points': cuts, 'cut_points_finished': fin_cuts,
            'cut_share_finished': _r(fin_cuts / cuts) if cuts else None,
            'leaves': leaves, 'leaves_per_cut': _r(leaves / fin_cuts, 3) if fin_cuts else None,
            'residual_classes': dict(rc_all.most_common()),
            'by_class': table(('class', 'finished functions', 'cut points', 'leaves',
                               'leaves/cut') + tuple(f'{k}/cut' for k in res), rows),
            'not_finished': table(('fn', 'name', 'cut points', 'phase', 'why'), nf)}


# ---------------------------------------------------------------------------------- S29 groups

def tier_of(i):
    """An item's model tier; ledger records without one predate S29 and ran at tier 2 (plan rule
    14: every kind started at tier 2 until S26)."""
    return i.get('tier') or 2


def tier1_invalid(rows):
    """(agent, ledger id) of the items a schema-2 `note` record marks `tier1_invalid` (`zmap
    replay audit`: the agent read files outside its goal pack, so its hits are not tier-1
    evidence)."""
    return {(r.get('agent'), r.get('ref')) for r in rows
            if r.get('schema') == 2 and r.get('rec') == 'note' and r.get('tier1_invalid')}


def tiers(m, items, invalid=frozenset()):
    """Cost per item and per cut point by tier, share of items closed at tier 1 (the items whose
    (agent, ledger id) is in `invalid`, `tier1_invalid`, left out), escalations."""
    v2 = [i for i in items if not i.get('backfill')]
    by_fn = {f['id']: f for f in m['functions']}
    led = ledger_by_fn(m, v2)
    rows = []
    for t in (1, 2):
        its = [i for i in v2 if tier_of(i) == t]
        s = _sum(its)
        fns = {fid for fid, its_f in led.items() if any(tier_of(i) == t for i in its_f)
               and by_fn[fid]['state'] in PROVED}
        cuts = sum(len(by_fn[fid]['cuts']) for fid in fns)
        fusd = sum((i.get('cost') or {}).get('usd') or 0 for fid in fns for i in led[fid]
                   if tier_of(i) == t)
        ftok = sum((i.get('cost') or {}).get('totalTokens') or 0 for fid in fns for i in led[fid]
                   if tier_of(i) == t)
        rows.append([t, len(its), sum(i.get('outcome') == 'closed' for i in its),
                     sum(1 for i in its if i.get('tier') is None), s['usd'], s['totalTokens'],
                     _r(s['usd'] / len(its), 2) if its else None,
                     round(s['totalTokens'] / len(its)) if its else None,
                     len(fns), cuts, _r(fusd / cuts, 2) if cuts else None,
                     round(ftok / cuts) if cuts else None])
    bad = lambda i: (i.get('agent'), i.get('id')) in invalid  # noqa: E731
    closed = [i for i in v2 if i.get('outcome') == 'closed' and not bad(i)]
    esc = [[i.get('id'), i.get('agent'), i.get('fn'), i.get('item'), i.get('escalates'),
            i.get('outcome')] for i in v2 if i.get('escalates') is not None]
    return {'tier1_closed_share': _r(sum(tier_of(i) == 1 for i in closed) / len(closed))
            if closed else None,
            'closed_items': len(closed), 'escalations': len(esc),
            'tier1_invalid_items': sum(map(bad, v2)),
            'by_tier': table(('tier', 'items', 'closed', 'without tier (pre-S29)', 'usd', 'tokens',
                              'usd/item', 'tokens/item', 'proved functions', 'their cut points',
                              'usd/cut', 'tokens/cut'), rows),
            'escalated_items': table(('id', 'agent', 'fn', 'item', 'escalates', 'outcome'), esc)}


def _read_json(path):
    try:
        with open(path) as f:
            return json.load(f)
    except (FileNotFoundError, ValueError):
        return None


def replay(package_dir, items):
    """S26 replay results (`map/replay.jsonl`): per kind and residual class, hit rate, attempts,
    tier-1 cost per item, beside the ledger's tier-2 dollars per closed item of that kind."""
    p = os.path.join(package_dir, 'map', 'replay.jsonl')
    try:
        with open(p) as f:
            rs = [json.loads(line) for line in f if line.strip()]
    except FileNotFoundError:
        rs = []
    routing = os.path.exists(os.path.join(package_dir, 'map', 'routing.json'))
    if not rs:
        return {'note': 'no data (map/replay.jsonl missing)', 'routing_json': routing}
    t2 = defaultdict(list)
    for i in items:
        if tier_of(i) == 2 and i.get('outcome') == 'closed':
            t2[i.get('kind')].append((i.get('cost') or {}).get('usd') or 0)
    groups = defaultdict(list)
    for r in rs:
        groups[(r.get('kind') or '-', r.get('class') or '-')].append(r)
    rows = []
    for (k, c), g in sorted(groups.items()):
        hits = sum(bool(r.get('hit')) for r in g)
        rows.append([k, c, len(g), hits, _r(hits / len(g), 2),
                     _r(statistics.mean(r.get('attempts') or 0 for r in g), 2),
                     _r(sum(r.get('usd') or 0 for r in g) / len(g), 3),
                     round(sum(r.get('tokens') or 0 for r in g) / len(g)),
                     _r(statistics.mean(t2[k]), 2) if t2.get(k) else None])
    hits = sum(bool(r.get('hit')) for r in rs)
    return {'items': len(rs), 'hits': hits, 'hit_rate': _r(hits / len(rs)),
            'usd': round(sum(r.get('usd') or 0 for r in rs), 2), 'routing_json': routing,
            'by_class': table(('kind', 'class', 'items', 'hits', 'hit rate', 'attempts mean',
                               'tier-1 usd/item', 'tier-1 tokens/item',
                               'ledger tier-2 usd/closed item'), rows)}


def reuse(m, items):
    """Family reuse ratios: per stem with two or more ledgered copies, each later copy's dollars
    and tokens over the first copy's (the copy whose first item is earliest)."""
    led = ledger_by_fn(m, items)
    rows = []
    for s, fs in sorted(families(m, led).items()):
        if len(fs) < 2:
            continue
        first = fs[0]
        u0, t0 = ledgered(led, first['id'], 'usd'), ledgered(led, first['id'], 'totalTokens')
        for f in fs[1:]:
            u, t = ledgered(led, f['id'], 'usd'), ledgered(led, f['id'], 'totalTokens')
            rows.append([s, first['id'], f['id'], f['state'], round(u0, 2), round(u, 2),
                         _r(u / u0, 2) if u0 else None, _r(t / t0, 2) if t0 else None])
    if not rows:
        return {'note': 'no data (no family with two ledgered copies)'}
    return {'ratios': table(('stem', 'first copy', 'copy', 'state', 'first usd', 'copy usd',
                             'usd ratio', 'tokens ratio'), rows)}


def varloc(m, target, package_dir):
    """S23 coverage: variables in scope at cut points with a machine location, from
    `map/varloc/index.json` (else the per-function files' `coverage`)."""
    d = os.path.join(package_dir, 'map', 'varloc')
    idx = _read_json(os.path.join(d, 'index.json'))
    per = {}
    if isinstance(idx, dict):
        fns = idx.get('functions') if isinstance(idx.get('functions'), dict) else idx
        per = {k: v for k, v in fns.items() if k.startswith('f_') and isinstance(v, dict)}
    for f in target:
        if f['id'] not in per:
            cov = (_read_json(os.path.join(d, f['id'] + '.json')) or {}).get('coverage')
            if cov:
                per[f['id']] = cov
    if not per:
        return {'note': 'no data (map/varloc/ missing)'}
    tids = {f['id'] for f in target}
    have = [k for k in per if k in tids]
    ins = sum(per[k].get('in_scope') or 0 for k in have)
    loc = sum(per[k].get('located') or 0 for k in have)
    by_id = {f['id']: f for f in target}
    rows = [[k, by_id[k]['name'], per[k].get('in_scope'), per[k].get('located'),
             _r(per[k]['located'] / per[k]['in_scope'], 3) if per[k].get('in_scope') else None]
            for k in sorted(have)]
    return {'target_functions': len(target), 'functions_with_table': len(have),
            'in_scope': ins, 'located': loc, 'located_share': _r(loc / ins) if ins else None,
            'by_function': table(('fn', 'name', 'in scope', 'located', 'share'), rows)}


FIT_RE = re.compile(r'\b(assertions|leaves)\b\W*(\d+)\s+of\s+(\d+)', re.I)


def fit(package_dir):
    """S24 fit counts (`OPEN/checkable/fit.json`, else `FIT.md` lines `assertions: n of m`,
    `leaves: n of m`) and snapshot-screen results (`map/screen.json`)."""
    out = {}
    d = os.path.join(package_dir, 'OPEN', 'checkable')
    fj = _read_json(os.path.join(d, 'fit.json'))
    counts = {}
    if isinstance(fj, dict):
        counts = {k: fj[k] for k in ('assertions', 'leaves') if isinstance(fj.get(k), dict)}
    else:
        try:
            with open(os.path.join(d, 'FIT.md')) as f:
                for k, n, t in FIT_RE.findall(f.read()):
                    counts.setdefault(k.lower(), {'fit': int(n), 'total': int(t)})
        except FileNotFoundError:
            pass
    for k in ('assertions', 'leaves'):
        c = counts.get(k)
        out[f'{k}_fit'] = c.get('fit') if c else None
        out[f'{k}_total'] = c.get('total') if c else None
        out[f'{k}_share'] = _r(c['fit'] / c['total']) if c and c.get('total') else None
    sc = _read_json(os.path.join(package_dir, 'map', 'screen.json'))
    if isinstance(sc, list) and sc:
        res = Counter(r.get('result') or '-' for r in sc)
        out['screen'] = table(('result', 'assertions'), sorted(res.items()))
    if not counts and 'screen' not in out:
        return {'note': 'no data (OPEN/checkable/FIT.md, map/screen.json missing)'}
    return out


# ---------------------------------------------------------------------------------- compute

def read_history(path):
    try:
        with open(path) as f:
            return [json.loads(line) for line in f if line.strip()]
    except FileNotFoundError:
        return []


def load_waivers(package_dir):
    p = os.path.join(package_dir, 'map', 'waivers.json')
    try:
        with open(p) as f:
            return json.load(f)
    except FileNotFoundError:
        return {'pre_revision': [], 'waivers': {}}


def compute(m, items, per_agent, build_json=None, package_dir='.', reviews_csr=None,
            history=None, census_json=False):
    """`census_json`: the census (`census.json` contents, or None for none); by default read from
    `package_dir`. Sets each map function's `census` and `forecast`."""
    from . import ledger
    target = [f for f in m['functions'] if f['set'] == 'target']
    if history is None:
        history = read_history(os.path.join(package_dir, 'map', 'history.jsonl'))
    waivers = load_waivers(package_dir)
    pre = set(waivers.get('pre_revision', []))
    cen = load_census(package_dir) if census_json is False else census_json
    cen_by_id = attach_census(m, cen)
    reviews = _read_json(os.path.join(package_dir, 'map', 'reviews.json')) or {}
    if reviews_csr is None:
        reviews_csr = reviews.get('csr', {})
    return {'schema': 'zmap.metrics.v1',
            'generated': datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ'),
            'coverage': coverage(target),
            'trust': trust(m, target, reviews_csr, package_dir),
            'contracts': contracts(m, history),
            'meaning': meaning(m, target, package_dir),
            'automation': automation(m, pre),
            'effort': effort(m, items, per_agent),
            'build': build(m, build_json),
            'map_precision': map_precision(m, target),
            'census': census(m, target, cen),
            'fragility': fragility(m, package_dir),
            'forecast': forecast(m, target, items, set(waivers.get('not_fully_ledgered', {})),
                                 cen_by_id, reviews.get('distinct_keys')),
            'tiers': tiers(m, items, tier1_invalid(ledger.read(os.path.join(package_dir, 'map',
                                                                           'ledger.jsonl')))),
            'replay': replay(package_dir, items),
            'reuse': reuse(m, items),
            'varloc': varloc(m, target, package_dir),
            'fit': fit(package_dir)}


def _git(package_dir, *args):
    try:
        return subprocess.run(['git', '-C', package_dir, *args], capture_output=True, text=True,
                              check=True).stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return None


def append_history(path, m, met, package_dir):
    commit = _git(package_dir, 'rev-parse', 'HEAD')
    code = {s: i for i, s in enumerate(STATES)}
    mcode = {s: i for i, s in enumerate(MEANING)}
    callers = defaultdict(bool)
    for f in m['functions']:
        if f['registered'] or f['state'] in PROVED:
            for c in f['proof_callees']:
                callers[c] = True
    line = {'commit': commit, 'ts': met['generated'],
            'state_codes': list(STATES), 'meaning_codes': list(MEANING),
            'coverage': met['coverage']['headline'],
            'auto_share': met['automation']['auto_share'],
            'usd': met['effort']['total']['usd'],
            'fns': {f['id']: [code[f['state']], mcode[f['meaning']]]
                    for f in m['functions'] if f['set'] == 'target'},
            'hashes': {f['id']: dict(f['hashes'], dep=bool(f['state'] in PROVED or callers[f['id']]))
                       for f in m['functions'] if f['hashes']}}
    old = [h for h in read_history(path) if h.get('commit') != commit]
    with open(path, 'w') as f:
        for h in old + [line]:
            f.write(json.dumps(h, separators=(',', ':')) + '\n')


# ---------------------------------------------------------------------------------- printing

def _cell(x):
    if x is None:
        return '-'
    if isinstance(x, float):
        return f'{x:.4g}' if abs(x) < 1 else f'{x:,.2f}'.rstrip('0').rstrip('.')
    return str(x)


def render_group(name, g):
    """Markdown of one metrics group: scalars, then tables."""
    out = [f'## {name}', '']
    for k, v in g.items():
        if isinstance(v, dict) and 'columns' in v:
            continue
        if isinstance(v, list) and len(v) > 12:
            v = v[:12] + ['…']
        out.append(f'- {k}: {json.dumps(v) if isinstance(v, (dict, list)) else _cell(v)}')
    for k, v in g.items():
        if isinstance(v, dict) and 'columns' in v:
            out += ['', f'{k}:', '', '| ' + ' | '.join(v['columns']) + ' |',
                    '|' + '---|' * len(v['columns'])]
            out += ['| ' + ' | '.join(_cell(x) for x in r) + ' |' for r in v['rows']]
    return '\n'.join(out) + '\n'


# ---------------------------------------------------------------------------------- brief

def brief(m, fid_or_name, items, routing=None, renames=None):
    """At most 60 lines for a subagent (plan S10.7); each open item carries its starting tier
    and attempts before escalation from `map/routing.json` (plan S26 step 6). Addresses carry
    `NS+0x<off>`, open items their names, ledger items resolve through `renames` (plan S31)."""
    from . import names, workqueue
    from .costmodel import residual_class as rc
    from .replay import route
    routing = routing or {}
    renames = renames or {}

    def tier(kind, cls):
        t, k = route(routing, kind, cls)
        return f'  [tier {t}' + (f', {k} attempts then tier 2]' if t == 1 else ']')
    by_id = {f['id']: f for f in m['functions']}
    f = workqueue.find(m, fid_or_name)
    L = [f'{f["id"]} {f["name"]}  state {f["state"]}  meaning {f["meaning"]}  '
         f'classes {",".join(f["classes"])}']
    def spec(g):
        return (g['theorem_names'] or {}).get('spec') if g['theorems']['spec'] else None
    c = f['contract'] or {}
    hyps = ', '.join(h['name'] + ': ' + h['type'] for h in f['hyps'] or [])
    L.append(f'contract: {c.get("contract", "none")}/{c.get("review", "-")}; end theorem '
             f'{spec(f) or "-"}; hyps {hyps or "-"}')
    if f['rests_on']:
        L.append('rests on: ' + ', '.join(f'{r} {by_id[r]["name"]}' for r in f['rests_on']))
    L.append('callee contracts:')
    for cid in (f['proof_callees'] or f['callees'])[:12]:
        g = by_id[cid]
        L.append(f'  {cid} {g["name"]} [{g["state"]}] {spec(g) or "-"}')
    res = names.Resolver(m)

    def at(a):
        """`0x<abs> (NS+0x<off>)` (plan S31 step 8)."""
        r = res.rel(a)
        return f'{a:#x} ({r})' if r else f'{a:#x}'
    L.append(f'cuts ({len(f["cuts"])}): ' + ' '.join(f'{at(x["pc"])}:{x["why"]}' for x in f['cuts'][:16])
             + (' …' if len(f['cuts']) > 16 else ''))
    opens = []
    for cu in f['vc_cuts']:
        off, alt = cu['pc'] - f['entry'], cu.get('alt', 0)
        if cu.get('cut_lemma') == 'open':
            k = rc(cu.get('residual'))
            opens.append(f'  {names.cut_name(off, alt)} at {at(cu["pc"])}: {k}' + tier('cut_lemma', k))
        for lf in cu['leaves']:
            if lf.get('state') == 'open':
                k = rc(lf.get('residual'))
                opens.append(f'  {names.leaf_name(off, lf["i"], alt)} at {at(cu["pc"])} -> '
                             f'{lf.get("exit")} '
                             f'{at(lf["target"]) if lf.get("target") is not None else lf.get("target_sym")}: '
                             f'{k}' + tier('leaf', k))
    L.append(f'open items ({len(opens)}):')
    L += opens[:20] + ([f'  … {len(opens) - 20} more (zmap show)'] if len(opens) > 20 else [])
    # cheapest comparable closed items: same kind as the open work, in functions sharing a class
    kinds = ('leaf', 'cut_lemma') if opens else ('contract', 'assertion', 'leaf')
    cls = set(f['classes'])
    alias = {g['status_id']: g['id'] for g in m['functions'] if g['status_id']}
    cand = []
    for it in items:
        g = by_id.get(alias.get(it.get('fn'), it.get('fn')))
        if (g and g['id'] != f['id'] and it.get('outcome') == 'closed' and it.get('kind') in kinds
                and cls & set(g['classes']) and (it.get('cost') or {}).get('usd')):
            cand.append((it['cost']['usd'], it, g))
    cand.sort(key=lambda x: x[0])
    L.append('cheapest comparable closed items:')
    for usd, it, g in cand[:3]:
        L.append(f'  ${usd:.2f} {it.get("minutes") or 0:.0f} min  {it["kind"]} '
                 f'{names.resolve(it["item"] or "", renames)} ({g["name"]})')
    if not cand:
        L.append('  none')
    return '\n'.join(L[:60])


# ---------------------------------------------------------------------------------- check

def family_dir(f):
    """`<Family>` when the function's proof module is under `ZesuExec/Fn/<Family>/`, else None."""
    p = (f.get('status_id') or '').split('.')
    return p[2] if len(p) >= 4 and p[:2] == ['ZesuExec', 'Fn'] else None


def family_failures(m):
    """Plan rule 16, S29: every copy with proof material of a stem that has several target
    copies, one of them proved, is in `ZesuExec/Fn/<Family>/`; all such copies use one family
    directory, and that directory serves no other stem."""
    stems = defaultdict(list)
    dir_stems = defaultdict(set)
    for f in m['functions']:
        if f.get('set') == 'target':
            stems[f.get('stem')].append(f)
        if family_dir(f):
            dir_stems[family_dir(f)].add(f.get('stem'))
    fails = []
    for s, fs in sorted(stems.items(), key=lambda kv: str(kv[0])):
        if len(fs) < 2 or not any(f['state'] in PROVED for f in fs):
            continue
        proofs = [f for f in fs if f.get('status_id')]
        for f in proofs:
            if family_dir(f) is None:
                fails.append(f'{f["id"]} {f["name"]} shares stem {s} with a proved copy but is '
                             f'proved outside ZesuExec/Fn/<Family>/ ({f["status_id"]})')
        dirs = sorted({family_dir(f) for f in proofs} - {None})
        if len(dirs) > 1:
            fails.append(f'copies of {s} are proved in several directories: '
                         + ', '.join(f'Fn/{d}' for d in dirs))
        for d in dirs:
            other = sorted(str(x) for x in dir_stems[d] - {s})
            if other:
                fails.append(f'family directory Fn/{d} of {s} also serves {", ".join(other)}')
    return fails


def check(package_dir, now=None):
    """Failures of plan S10.7's and S29's `zmap check`; [] when it passes."""
    from . import ledger
    from .cost import parse_ts
    mp = os.path.join(package_dir, 'map')
    now = now if now is not None else datetime.datetime.now(datetime.timezone.utc).timestamp()
    fails = []
    rows = ledger.read(os.path.join(mp, 'ledger.jsonl'))
    for it in ledger.pair(rows):
        if it['stop'] is None and now - parse_ts(it['ts']) > 24 * 3600:
            fails.append(f'ledger item {it["id"]} ({it["agent"]}: {it["item"]}) started {it["ts"]} '
                         f'has no stop after 24 hours')
    for i, r in enumerate(rows):
        if ledger.is_v2(r):
            typed = [k for k in ledger.TYPED if k in r]
            if typed:
                fails.append(f'ledger line {i + 1}: schema-2 record carries typed {", ".join(typed)}')
    w_all = load_waivers(package_dir)
    since = w_all.get('tier_required_from')
    for it in ledger.pair(rows):
        if it.get('tier') not in ledger.TIERS and (since is None or it['ts'] >= since):
            fails.append(f'ledger item {it["id"]} ({it["agent"]}: {it["item"]}) started '
                         f'{it["ts"]} has no tier')
    try:
        with open(os.path.join(mp, 'map.json')) as f:
            m = json.load(f)
    except FileNotFoundError:
        return fails + ['map/map.json missing']
    waivers = w_all.get('waivers', {})
    fails += family_failures(m)
    for f in m['functions']:
        if f['state'] not in CLOSED:
            continue
        if f.get('hyps'):
            fails.append(f'{f["id"]} {f["name"]} is {f["state"]} with non-Pre hypotheses: '
                         + ', '.join(h['name'] for h in f['hyps']))
        w = set(waivers.get(f['id'], []))
        if not f.get('nonvacuity') and 'nonvacuity' not in w:
            fails.append(f'{f["id"]} {f["name"]} is {f["state"]} without a non-vacuity theorem')
        if not f.get('snapshot') and 'snapshot' not in w:
            fails.append(f'{f["id"]} {f["name"]} is {f["state"]} without a snapshot test')
    met = os.path.join(mp, 'metrics.json')
    if not os.path.exists(met):
        fails.append('map/metrics.json missing')
    elif os.path.getmtime(met) < os.path.getmtime(os.path.join(mp, 'map.json')):
        fails.append('map/metrics.json is older than map/map.json')
    fails += names_failures(package_dir)
    return fails


def names_failures(package_dir):
    """Plan S31 step 7: one failure per address literal `zmap names check` rejects. Plan S38.4:
    one per generated file `zmap gen` would change (the names table among them, S38.1), and the
    import rules of converted functions (`gen.import_failures`)."""
    from . import gen, names
    fails = [f'{rel}:{line}: address literal {lit} in a hand-written Lean file (zmap names check)'
             for rel, xs in sorted(names.check_count(package_dir).items()) for line, lit in xs]
    if os.path.exists(os.path.join(package_dir, names.NAMES_LEAN)):
        fails += gen.gen_failures(package_dir)
    return fails + gen.import_failures(package_dir)


def worktrees(package_dir):
    """[(path, core.hooksPath or None)] for W (the worktree on branch exec-spike) and every
    `wt-*` worktree of the repository holding `package_dir` (plan S30.1 step 6). Worktrees whose
    directory is gone (prunable) are skipped."""
    out = subprocess.run(['git', '-C', package_dir, 'worktree', 'list', '--porcelain', '-z'],
                         capture_output=True, text=True, check=True).stdout
    res = []
    for rec in out.split('\0\0'):
        fields = dict((f.split(' ', 1) + [''])[:2] for f in rec.split('\0') if f)
        path = fields.get('worktree')
        if not path or 'prunable' in fields or not os.path.isdir(path):
            continue
        if fields.get('branch') != 'refs/heads/exec-spike' \
                and not os.path.basename(path).startswith('wt-'):
            continue
        hp = subprocess.run(['git', '-C', path, 'config', '--get', 'core.hooksPath'],
                            capture_output=True, text=True).stdout.strip()
        res.append((path, hp or None))
    return res


def hook_failures(wts):
    """Failures for worktrees from `worktrees` that have no core.hooksPath (plan S30.1 step 6)."""
    return [f'worktree {p} has no core.hooksPath (tools/new_worktree.sh installs the pre-commit '
            f'hook: git config --worktree core.hooksPath {p}/exec-spike/tools/hooks)'
            for p, hp in wts if not hp]


def register(sub, package, load):
    import sys
    mp = os.path.join(package, 'map')
    me = sub.add_parser('metrics', help='write metrics.json, or print one group')
    me.add_argument('--group', choices=GROUPS)
    me.add_argument('--map', default=os.path.join(mp, 'map.json'))
    me.add_argument('--out', default=os.path.join(mp, 'metrics.json'))

    def go_metrics(a):
        if a.group:
            met = load(a.out)
            print(render_group(a.group, met[a.group]), end='')
            return
        from . import cost, ledger
        m = load(a.map)
        agents = cost.Agents(cost.read_rows(cost.load_sessions(os.path.join(mp, 'sessions.json'))))
        items, per_agent = cost.attribute(ledger.read(os.path.join(mp, 'ledger.jsonl')),
                                          cost.read_backfill(os.path.join(mp, 'backfill.jsonl')),
                                          agents)
        bp = os.path.join(mp, 'build.json')
        met = compute(m, items, per_agent, load(bp) if os.path.exists(bp) else None, package)
        with open(a.out, 'w') as f:
            json.dump(met, f, indent=1)
            f.write('\n')
        print(f'zmap: metrics -> {a.out}')
    me.set_defaults(func=go_metrics)

    br = sub.add_parser('brief', help='at most 60 lines about one function, for a subagent, then '
                                      'the variable table of each cut point (S23)')
    br.add_argument('fn')
    br.add_argument('--map', default=os.path.join(mp, 'map.json'))
    br.add_argument('--no-vars', dest='vars', action='store_false',
                    help='omit the variable table (map/varloc/<id>.json)')

    def go_brief(a):
        from . import cost, ledger, varloc, workqueue
        m = load(a.map)
        agents = cost.Agents(cost.read_rows(cost.load_sessions(os.path.join(mp, 'sessions.json'))))
        items, _ = cost.attribute(ledger.read(os.path.join(mp, 'ledger.jsonl')),
                                  cost.read_backfill(os.path.join(mp, 'backfill.jsonl')), agents)
        try:
            rp = os.path.join(mp, 'routing.json')
            from . import names
            print(brief(m, a.fn, items, load(rp) if os.path.exists(rp) else None,
                        names.load_renames(package)))
        except KeyError as e:
            sys.exit(f'zmap: no function {e}')
        if a.vars:
            t = varloc.load(package, workqueue.find(m, a.fn)['id'])
            print(varloc.render(t) if t else 'variables at cut points: no map/varloc table '
                                                  '(zmap varloc build)')
    br.set_defaults(func=go_brief)

    ck = sub.add_parser('check', help='tracking check (plan S10.7, S30.1, S30.2, S30.5, S38.2); exit 1 '
                                      'on a failure')

    def go_check(a):
        from . import autoleaves, platform, snapcheck
        fails = check(package) + hook_failures(worktrees(package))
        af, aw = autoleaves.failures(package)
        fails += af
        for w in aw:
            print('WARN ' + w)
        if os.path.exists(os.path.join(mp, 'map.json')):
            fails += snapcheck.failures(package, load(os.path.join(mp, 'map.json')))
        pf, pw, _ = platform.findings(package, platform.STRICT_IN_CHECK)
        fails += pf
        for w in pw:
            print('WARN platform: ' + w)
        for x in fails:
            print('FAIL ' + x)
        if fails:
            sys.exit(1)
        print('zmap check: pass')
    ck.set_defaults(func=go_check)
