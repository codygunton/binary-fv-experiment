"""Cheap-model replay and routing table (programme plan S26 steps 3, 5 and 6).

`zmap replay sample` draws the replay sample into `map/replay_sample.json`:

* 100 manual leaves, stratified by (function, residual class): one per stratum, the rest in
  proportion to stratum size (largest remainders);
* 60 manual cut lemmas, stratified the same way;
* 20 others: 12 non-vacuity theorems and the 8 configuration definitions of `pack.CONFIGS`.

Seeded (`--seed`, default 26), so the sample is reproducible from `map/status.json`.

`zmap replay collect --dispatch D --attempts A` turns one replay run into rows of
`map/replay.jsonl` (one per item; fields `fn item kind class hit attempts tokens usd minutes`
plus `tier sample agent ledger_id wall_s`): hit and attempts from `prove_item.py`'s attempts log
`A` (non-original rows), tokens, dollars and minutes from the item's ledger record costed from the
session logs (`cost.attribute`), the dispatch file `D` (JSONL: item, fn, agent, ledger_id, tier)
written by the dispatcher.

`zmap replay table` prints step 5's table (per kind and residual class: items, hits, hit rate,
mean attempts, tier-1 $ per item, tier-2 $ per item from the ledger). Tier-2 cost per item: the
ledger's closed, costed items of that kind whose text names a status item of that class
(`leaf_<pc>_<j>`, `cut_<pc>`); with fewer than 3 such items, the kind's figure; for kinds the
ledger does not record per item (non-vacuity, configuration), all costed leaf and cut-lemma items.

`zmap replay routing` writes `map/routing.json` (step 6): per kind and class the starting tier and
the attempts before escalation. A class starts at tier 1 when tier-1 cost per item is below hit
rate × tier-2 cost per item (and tier 1 hit at least once); else tier 2. Tier-1 attempts before
escalation: 5 (the replay's budget). Unsampled classes and kinds start at tier 2.
"""
import collections
import json
import os
import random
import re

from . import pack

N_LEAF, N_CUT, N_NONVAC = 100, 60, 12
TIER1_ATTEMPTS = 5
KIND_LEDGER = {'leaf': 'leaf', 'cut_lemma': 'cut_lemma'}


def stratified(population, n, key, rng):
    """One per stratum, the rest proportional to stratum size by largest remainders."""
    strata = collections.defaultdict(list)
    for x in population:
        strata[key(x)].append(x)
    keys = sorted(strata)
    if n < len(keys):
        keys = sorted(rng.sample(keys, n))
    alloc = {k: 1 for k in keys}
    rest = n - len(keys)
    tot = sum(len(strata[k]) - 1 for k in keys)
    if rest > 0 and tot > 0:
        quota = {k: rest * (len(strata[k]) - 1) / tot for k in keys}
        for k in keys:
            alloc[k] += int(quota[k])
        left = n - sum(alloc.values())
        for k in sorted(keys, key=lambda k: (-(quota[k] - int(quota[k])), k))[:left]:
            alloc[k] += 1
    out = []
    for k in keys:
        pool = sorted(strata[k], key=lambda x: x['name'])
        out += rng.sample(pool, min(alloc[k], len(pool)))
    return out


def sample(all_items, seed=26):
    rng = random.Random(seed)
    key = lambda x: (x['fn_name'], x['cls'])  # noqa: E731
    leaves = stratified([x for x in all_items if x['kind'] == 'leaf'], N_LEAF, key, rng)
    cuts = stratified([x for x in all_items if x['kind'] == 'cut_lemma'], N_CUT, key, rng)
    nv = sorted([x for x in all_items if x['kind'] == 'nonvacuity'], key=lambda x: x['name'])
    nv = rng.sample(nv, min(N_NONVAC, len(nv)))
    cfg = [x for x in all_items if x['kind'] == 'config']
    out = []
    for grp, xs in (('leaf', leaves), ('cut_lemma', cuts), ('other', nv + cfg)):
        for x in xs:
            out.append({'sample': grp, 'fn': x['fn'], 'fn_name': x['fn_name'], 'item': x['name'],
                        'kind': x['kind'], 'class': x['cls']})
    return out


def _read_jsonl(path):
    try:
        with open(path) as fh:
            return [json.loads(x) for x in fh if x.strip()]
    except FileNotFoundError:
        return []


def collect(package, dispatch_path, attempts_path, out_path):
    """Append one row per dispatched item not yet in `out_path`."""
    from . import cost, ledger
    mp = os.path.join(package, 'map')
    disp = _read_jsonl(dispatch_path)
    att = [r for r in _read_jsonl(attempts_path) if not r.get('original')]
    agents = cost.Agents(cost.read_rows(cost.load_sessions(os.path.join(mp, 'sessions.json'))))
    items, _ = cost.attribute(ledger.read(os.path.join(mp, 'ledger.jsonl')),
                              cost.read_backfill(os.path.join(mp, 'backfill.jsonl')), agents)
    by_led = {(i['agent'], i.get('id')): i for i in items if not i['backfill']}
    done = {r['item'] for r in _read_jsonl(out_path)}
    smp = {s['item']: s for s in _read_jsonl_or_json(os.path.join(mp, 'replay_sample.json'))}
    rows = []
    for d in disp:
        if d['item'] in done or 'ledger_id' not in d:
            continue
        a = [r for r in att if r['item'] == d['item'] and r.get('tag') == d.get('tag', '')]
        li = by_led.get((d['agent'], d['ledger_id']))
        c = (li or {}).get('cost') or {}
        s = smp.get(d['item'], {})
        rows.append({'fn': d['fn'], 'item': d['item'], 'kind': s.get('kind'),
                     'class': s.get('class'), 'hit': any(r['ok'] for r in a),
                     'attempts': len(a), 'tokens': c.get('totalTokens'), 'usd': c.get('usd'),
                     'minutes': (li or {}).get('minutes'), 'tier': d.get('tier', 1),
                     'sample': s.get('sample'), 'agent': d['agent'], 'ledger_id': d['ledger_id'],
                     'wall_s': round(sum(r.get('wall_s') or 0 for r in a), 1),
                     'requests': c.get('requests'), 'model': d.get('model')})
    with open(out_path, 'a') as fh:
        for r in rows:
            fh.write(json.dumps(r) + '\n')
    return rows


def _read_jsonl_or_json(path):
    try:
        with open(path) as fh:
            return json.load(fh)
    except FileNotFoundError:
        return []


ITEM_RE = re.compile(r'\b(leaf|cut)_([0-9a-f]{8})(?:_(\d+))?\b')


def tier2_costs(package, all_items):
    """{(kind, class): (n, $/item)} and {kind: (n, $/item)} from closed, costed ledger items
    (excluding replay items); `('proof', None)` pools leaves and cut lemmas."""
    from . import cost, ledger
    mp = os.path.join(package, 'map')
    agents = cost.Agents(cost.read_rows(cost.load_sessions(os.path.join(mp, 'sessions.json'))))
    items, _ = cost.attribute(ledger.read(os.path.join(mp, 'ledger.jsonl')),
                              cost.read_backfill(os.path.join(mp, 'backfill.jsonl')), agents)
    cls_of = {}
    for x in all_items:
        m = re.search(r'\.(leaf|cut)_([0-9a-f]{8})(?:_(\d+))?$', x['name'])
        if m:
            cls_of[(x['fn'], m.group(1), m.group(2), m.group(3))] = x['cls']
    by_cls, by_kind = collections.defaultdict(list), collections.defaultdict(list)
    for i in items:
        usd = (i.get('cost') or {}).get('usd')
        if i.get('kind') not in KIND_LEDGER.values() or i.get('outcome') != 'closed' or not usd:
            continue
        by_kind[i['kind']].append(usd)
        by_kind['proof'].append(usd)
        ms = ITEM_RE.findall(i.get('item') or '')
        if len(ms) == 1:
            k = cls_of.get((i.get('fn'), ms[0][0], ms[0][1], ms[0][2] or None))
            if k is not None:
                by_cls[(i['kind'], k)].append(usd)
    mean = lambda xs: (len(xs), sum(xs) / len(xs)) if xs else (0, None)  # noqa: E731
    return ({k: mean(v) for k, v in by_cls.items()}, {k: mean(v) for k, v in by_kind.items()})


def tier2_for(kind, cls, t2c, t2k):
    lk = KIND_LEDGER.get(kind)
    if lk:
        n, v = t2c.get((lk, cls), (0, None))
        if n >= 3:
            return v, f'ledger {lk}/{cls} ({n})'
        n, v = t2k.get(lk, (0, None))
        return v, f'ledger {lk} ({n})'
    n, v = t2k.get('proof', (0, None))
    return v, f'ledger leaf+cut_lemma ({n})'


def table(rows, t2c, t2k):
    """[(kind, class, n, hits, rate, mean attempts, t1 $/item, t2 $/item, t2 source, tier)]."""
    g = collections.defaultdict(list)
    for r in rows:
        g[(r['kind'], r['class'])].append(r)
    out = []
    for (kind, cls), rs in sorted(g.items()):
        n = len(rs)
        hits = sum(r['hit'] for r in rs)
        rate = hits / n
        att = sum(r['attempts'] for r in rs) / n
        usd = [r['usd'] for r in rs if r.get('usd') is not None]
        t1 = sum(usd) / len(usd) if usd else None
        t2, src = tier2_for(kind, cls, t2c, t2k)
        tier = 1 if (hits and t1 is not None and t2 is not None and t1 < rate * t2) else 2
        out.append((kind, cls, n, hits, rate, att, t1, t2, src, tier))
    return out


def routing(tab, rows):
    classes = {}
    for kind, cls, n, hits, rate, att, t1, t2, src, tier in tab:
        classes.setdefault(kind, {})[cls] = {
            'tier': tier, 'attempts_before_escalation': TIER1_ATTEMPTS if tier == 1 else 0,
            'replay': {'items': n, 'hits': hits, 'hit_rate': round(rate, 3),
                       'tier1_usd_per_item': None if t1 is None else round(t1, 4),
                       'tier2_usd_per_item': None if t2 is None else round(t2, 4),
                       'tier2_source': src}}
    return {'schema': 1,
            'rule': 'plan S26 step 6: a (kind, class) starts at tier 1 when tier-1 $/item < hit '
                    'rate x tier-2 $/item; unlisted kinds and classes start at tier 2',
            'tiers': {'1': 'role prover (anthropic/claude-haiku-5-5), highest effort',
                      '2': 'strongest model (anthropic/claude-opus-5-5)'},
            'default': {'tier': 2, 'attempts_before_escalation': 0},
            'replay_items': len(rows), 'kinds': classes}


def route(routing_json, kind, cls):
    """(tier, attempts before escalation) for an item of `kind` and residual class `cls`."""
    k = (routing_json.get('kinds') or {}).get(kind, {}).get(cls)
    d = k or routing_json.get('default') or {'tier': 2, 'attempts_before_escalation': 0}
    return d['tier'], d['attempts_before_escalation']


def markdown(tab):
    L = ['| kind | residual class | items | hits | hit rate | mean attempts | tier-1 $/item | '
         'tier-2 $/item | tier-2 source | starts at |', '|---|---|---:|---:|---:|---:|---:|---:|---|---:|']
    f = lambda x: '-' if x is None else f'{x:.3f}'  # noqa: E731
    for kind, cls, n, hits, rate, att, t1, t2, src, tier in tab:
        L.append(f'| {kind} | {cls} | {n} | {hits} | {100 * rate:.0f}% | {att:.1f} | {f(t1)} | '
                 f'{f(t2)} | {src} | tier {tier} |')
    return '\n'.join(L)


def register(sub, package):
    mp = os.path.join(package, 'map')
    r = sub.add_parser('replay', help='cheap-model replay: sample, collect, table, routing (S26)')
    rs = r.add_subparsers(dest='replay_cmd', required=True)

    s = rs.add_parser('sample', help='draw the replay sample')
    s.add_argument('--seed', type=int, default=26)
    s.add_argument('--out', default=os.path.join(mp, 'replay_sample.json'))

    def go_sample(a):
        its = pack.items(pack.load_status(), pack.stems())
        smp = sample(its, a.seed)
        with open(a.out, 'w') as fh:
            json.dump(smp, fh, indent=1)
            fh.write('\n')
        c = collections.Counter(x['sample'] for x in smp)
        print(f'zmap: replay sample {dict(c)} -> {a.out}')
    s.set_defaults(func=go_sample)

    c = rs.add_parser('collect', help='rows of map/replay.jsonl from a replay run')
    c.add_argument('--dispatch', required=True)
    c.add_argument('--attempts', required=True)
    c.add_argument('--out', default=os.path.join(mp, 'replay.jsonl'))

    def go_collect(a):
        rows = collect(package, a.dispatch, a.attempts, a.out)
        print(f'zmap: {len(rows)} replay rows -> {a.out}')
    c.set_defaults(func=go_collect)

    def tab_of(a):
        rows = _read_jsonl(a.replay)
        t2c, t2k = tier2_costs(package, pack.items(pack.load_status(), pack.stems()))
        return rows, table(rows, t2c, t2k)

    t = rs.add_parser('table', help='step 5 table (Markdown)')
    t.add_argument('--replay', default=os.path.join(mp, 'replay.jsonl'))
    t.set_defaults(func=lambda a: print(markdown(tab_of(a)[1])))

    ro = rs.add_parser('routing', help='write map/routing.json')
    ro.add_argument('--replay', default=os.path.join(mp, 'replay.jsonl'))
    ro.add_argument('--out', default=os.path.join(mp, 'routing.json'))

    def go_routing(a):
        rows, tab = tab_of(a)
        with open(a.out, 'w') as fh:
            json.dump(routing(tab, rows), fh, indent=1)
            fh.write('\n')
        print(f'zmap: routing for {len(tab)} classes -> {a.out}')
    ro.set_defaults(func=go_routing)
