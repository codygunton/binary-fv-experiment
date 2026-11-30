"""Cheap-model replay and routing table (programme plan S26 steps 3, 5 and 6).

`zmap replay sample` draws the replay sample into `map/replay_sample.json`:

* 100 manual leaves, stratified by (function, residual class): one per stratum, the rest in
  proportion to stratum size (largest remainders);
* 60 manual cut lemmas, stratified the same way;
* 20 others: 12 non-vacuity theorems and the 8 configuration definitions of `pack.CONFIG_DEFS`.

Seeded (`--seed`, default 26), so the sample is reproducible from `map/status.json`.

`zmap replay collect --dispatch D --attempts A --run N [--out F]` turns one replay run into rows
(default `map/replay.jsonl`; one per item; fields `fn item kind class hit attempts tokens usd
minutes` plus `tier run sample agent ledger_ids wall_s requests model`): hit and attempts from
`prove_item.py`'s attempts log `A` (non-original rows), tokens, dollars and minutes from the
item's ledger records costed from the session logs (`cost.attribute`), the dispatch file `D`
(JSONL: item, fn, agent, ledger_id, tier) written by the dispatcher (`PROMPT`).

`zmap replay table` prints step 5's table (per kind and residual class: items, hits, hit rate,
mean attempts, tier-1 $ per item, tier-2 $ per item from the ledger). Tier-2 cost per item: the
ledger's closed, costed items of that kind whose text names a status item of that class
(`leaf_<off>_<j>`, `cut_<off>`; ledger text with pre-S31 names `leaf_<pc>_<j>` resolves through
`map/renames.json`); with fewer than 3 such items, the kind's figure; for kinds the
ledger does not record per item (non-vacuity, configuration), all costed leaf and cut-lemma items.

`zmap replay routing` writes `map/routing.json` (step 6): per kind and class the starting tier and
the attempts before escalation. A class starts at tier 1 when tier-1 cost per item is below hit
rate × tier-2 cost per item (and tier 1 hit at least once); else tier 2. Tier-1 attempts before
escalation: 5 (the replay's budget). Unsampled classes and kinds start at tier 2.

`zmap replay audit LOG... [--pack F] [--notes]` checks tier-1 provers' integrity (rule 15: the
pack and the check command, nothing else; `INTEGRITY` is the sentence every dispatch carries). It
scans each session log (`~/.omp/agent/sessions/<project>/<session>/<Agent>.jsonl`) for `read`,
`grep`, `bash` and other tool calls that read, search or list anything but the agent's packs and
the files it wrote itself, and flags the agent. Results (per agent: violations, tier-1 ledger
items) merge into `map/replay_audit.json`; `--notes` appends a schema-2 `note` record
(`tier1_invalid`) per tier-1 ledger item of a flagged agent, which the metrics' tier-1 share
leaves out.
"""
import collections
import glob as globmod
import itertools
import json
import os
import random
import re

from . import pack

N_LEAF, N_CUT, N_NONVAC = 100, 60, 12
TIER1_ATTEMPTS = 5
KIND_LEDGER = {'leaf': 'leaf', 'cut_lemma': 'cut_lemma'}

# Every tier-1 dispatch states this (rule 15), also a hand-written one: `INTEGRITY` is the text.
INTEGRITY = ('Reading any file other than your goal pack is forbidden: no `read`, `grep`, `glob`, '
             '`find`, `ls`, `cat`, `sed`, `head` or the like on repository sources, other packs, '
             'other provers\' candidates or attempt logs; no tool but the check command. '
             '`zmap replay audit` scans your session log, and one such read voids all your hits '
             'as tier-1 evidence.')

# The tier-1 dispatch of S26 run 2 (rule 15: the goal pack and the check command, nothing else).
# Spawned as agent `sonic` (model `anthropic/claude-haiku-5-5`, the `prover` role's model) with
# its effort set to `high` (`agent://<id>/effort`) before its second request.
PROMPT = """# Role
Tier-1 prover for one Lean 4 proof item (S26 replay). Your inputs are ONE goal pack and ONE check
command. Nothing else.

# Target
The item in the goal pack `{pack}` (read it whole with `read`).

# Rules (strict)
- Use ONLY: `read` on that pack file; `write` to files `{cand_dir}/{name}_<n>.lean`; `bash` to run
  exactly the check command below. Do NOT read, grep, glob or list any other file or directory; no
  lean-mcp, no web, no other commands. The existing proof is hidden on purpose.
- {integrity}
- A candidate file holds {what}.
- Check command (one call = one attempt; at most 5; the tool refuses after 5):
  `python3 {prove_item} --fn {fn} --item {item} --proof <candidate file> --pack {pack} --attempts-log {log} --max-attempts 5 --tag {tag}`
  `--tag {tag}` is a fixed label: keep it as written. The tool prints `ok` or Lean's errors with
  line numbers relative to your candidate. An `unsolved goals` error prints the goal state:
  leaving a goal open on purpose shows it, but costs an attempt.
- Use all 5 attempts unless one prints `ok`: a best guess or a probe that shows the goal state is
  better than stopping. Before each attempt, look in the pack for definitions and lemma
  statements that match the open goal (sections "Definitions the goal mentions" and "Shared
  tactics and lemmas"), and at the examples.

# Acceptance
Final message: exactly `HIT <n>` if attempt n printed `ok`, else `MISS` and one line on what
blocked you."""


def prompt(name, pack_path, fn, item, kind, tag, prove_item, log, cand_dir):
    what = ('the definition body (the text after `:=`)' if kind == 'config' else
            'the text that goes after `:=` in the statement (e.g. `by` followed by tactic lines '
            'indented 2 spaces, or a term)')
    return PROMPT.format(pack=pack_path, cand_dir=cand_dir, name=name, what=what,
                         prove_item=prove_item, fn=fn, item=item, log=log, tag=tag,
                         integrity=INTEGRITY)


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


def collect(package, dispatch_path, attempts_path, out_path, run):
    """Append one row per dispatched item not yet in `out_path`. An item may have several
    dispatch rows (a continuation of the same agent is its own ledger item): its tokens, dollars
    and minutes are the sums over them; `wall_s` is the Lean check time."""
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
    groups = collections.OrderedDict()
    for d in disp:
        if d['item'] not in done and 'ledger_id' in d:
            groups.setdefault(d['item'], []).append(d)
    rows = []
    for item, ds in groups.items():
        a = [r for r in att if r['item'] == item]
        lis = [by_led.get((d['agent'], d['ledger_id'])) or {} for d in ds]
        cs = [li.get('cost') or {} for li in lis]
        tot = lambda k: round(sum(c.get(k) or 0 for c in cs), 4)  # noqa: E731
        s = smp.get(item, {})
        rows.append({'fn': ds[0]['fn'], 'item': item, 'kind': s.get('kind'),
                     'class': s.get('class'), 'hit': any(r['ok'] for r in a),
                     'attempts': len(a), 'tokens': tot('totalTokens'), 'usd': tot('usd'),
                     'minutes': round(sum(li.get('minutes') or 0 for li in lis), 2),
                     'tier': ds[0].get('tier', 1), 'run': run, 'sample': s.get('sample'),
                     'agent': ds[0]['agent'], 'ledger_ids': [d['ledger_id'] for d in ds],
                     'wall_s': round(sum(r.get('wall_s') or 0 for r in a), 1),
                     'requests': tot('requests'), 'model': ds[0].get('model')})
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


ITEM_RE = re.compile(r'\b(leaf|cut)_([0-9a-f]+)(?:_(\d+))?\b')


def tier2_costs(package, all_items):
    """{(kind, class): (n, $/item)} and {kind: (n, $/item)} from closed, costed ledger items
    (excluding replay items); `('proof', None)` pools leaves and cut lemmas."""
    from . import cost, ledger, names
    mp = os.path.join(package, 'map')
    renames = names.load_renames(package)
    agents = cost.Agents(cost.read_rows(cost.load_sessions(os.path.join(mp, 'sessions.json'))))
    items, _ = cost.attribute(ledger.read(os.path.join(mp, 'ledger.jsonl')),
                              cost.read_backfill(os.path.join(mp, 'backfill.jsonl')), agents)
    cls_of = {}
    for x in all_items:
        m = re.search(r'\.(leaf|cut)_([0-9a-f]+)(?:_(\d+))?$', x['name'])
        if m:
            cls_of[(x['fn'], m.group(1), m.group(2), m.group(3))] = x['cls']
    by_cls, by_kind = collections.defaultdict(list), collections.defaultdict(list)
    for i in items:
        usd = (i.get('cost') or {}).get('usd')
        if i.get('kind') not in KIND_LEDGER.values() or i.get('outcome') != 'closed' or not usd:
            continue
        by_kind[i['kind']].append(usd)
        by_kind['proof'].append(usd)
        ms = ITEM_RE.findall(names.resolve(i.get('item') or '', renames))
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


# ---------------------------------------------------------------------------------- audit
# `zmap replay audit LOG...`: a tier-1 prover may read its goal pack(s), the files it wrote itself
# (candidates, its attempt log) and run the check tool (and the `zmap pack` / `zmap ledger`
# commands of its dispatch), nothing else. The audit lists every other read, search, listing,
# tool or command in its session log and flags the agent.

CHECK_TOOLS = ('prove_item.py',)
ZMAP_OK = ('pack', 'ledger', '-h', '--help')
SAFE = {'cd', 'mkdir', 'printf', 'echo', 'true', 'false', 'sleep', 'exit', 'set', 'export',
        'date', 'touch', 'rm', 'wait', 'test', '[', 'tr', 'break', 'continue', ':', 'seq'}
READERS = {'cat', 'head', 'tail', 'less', 'more', 'wc', 'nl', 'cut', 'sort', 'uniq', 'tac', 'od',
           'xxd', 'hexdump', 'strings', 'sha256sum', 'md5sum', 'diff', 'cmp', 'column', 'fold',
           'paste', 'bat'}
PATTERN_FIRST = {'grep', 'egrep', 'fgrep', 'rg', 'sed', 'awk', 'jq'}
VALUE_OPTS = {'-A', '-B', '-C', '-m', '-e', '-f', '-g', '-t', '-F', '-v', '--glob', '--type',
              '--regexp', '--file', '--arg', '--argjson'}
LISTERS = {'ls', 'find', 'fd', 'tree', 'du', 'locate', 'stat', 'file', 'realpath', 'readlink'}
COPIERS = {'cp', 'mv', 'ln', 'rsync', 'tar', 'zip'}
WRAPPERS = {'time', 'timeout', 'env', 'nohup', 'nice', 'command'}
KEYWORDS = {'do', 'then', 'else', 'elif', 'if', 'while', 'until', '!', '{', '}', 'done', 'fi',
            'esac'}
HEREDOC = re.compile(r'<<-?\s*([\'"]?)(\w+)\1')
SUBST = re.compile(r'\$\(([^()]*)\)')
ARITH = re.compile(r'\$\(\([^()]*\)\)')
VAR = re.compile(r'\$\{?([A-Za-z_]\w*|\d)\}?')
ASSIGN = re.compile(r'^[A-Za-z_]\w*=')
HOLE = '@SUBST@'  # stands for a `$(...)` result: unknown, its command is audited on its own
PY_FILES = re.compile(r'\bopen\(|\bos\.|pathlib|subprocess|glob|read_text|\bio\.')


def _strip_heredocs(cmd):
    out, lines, k = [], cmd.split('\n'), 0
    while k < len(lines):
        out.append(lines[k])
        delims = [m.group(2) for m in HEREDOC.finditer(lines[k])]
        k += 1
        for d in delims:
            while k < len(lines) and lines[k].strip() != d:
                k += 1
            k += 1
    return '\n'.join(out)


def bash_commands(cmd):
    """Simple commands of a bash command line: [(words, input files, output files, piped)],
    heredoc bodies dropped, `$(...)` bodies as commands of their own (after the line's), a
    function definition `f() {` as the command `['()', 'f']`, a subshell's `(` and `)` as the
    commands `['((']` and `['))']`."""
    import shlex
    cmd = _strip_heredocs(cmd)
    subs = []
    cmd = ARITH.sub('0', cmd)
    while SUBST.search(cmd):
        subs += [m.group(1) for m in SUBST.finditer(cmd)]
        cmd = SUBST.sub(HOLE, cmd)
    lex = shlex.shlex(cmd, posix=True, punctuation_chars='();<>|&\n')
    lex.whitespace, lex.whitespace_split, lex.commenters = ' \t\r', True, ''
    try:
        raw = list(lex)
    except ValueError:  # unbalanced quotes: split on whitespace
        raw = cmd.split()
    toks = []
    for t in raw:  # shlex glues a newline after a closing quote to the next word
        if len(t) > 1 and t[0] == '\n' and t.strip():
            toks.append('\n')
            t = t.lstrip('\n')
        toks.append(t)
    out, words, ins, outs, piped, k = [], [], [], [], False, 0
    while k < len(toks):
        t = toks[k]
        if t and set(t) <= set(';|&()\n'):
            if t.startswith('()') and len(words) == 1:
                words, t = ['()', words[0]], t[2:]
            if words:
                out.append((words, ins, outs, piped))
            out += [(['(('] if ch == '(' else ['))'], [], [], False) for ch in t if ch in '()']
            words, ins, outs, piped = [], [], [], t == '|'
        elif t and set(t) <= set('<>&') and ('<' in t or '>' in t):
            if words and words[-1].isdigit() and toks[k - 1] == words[-1]:
                words.pop()  # the fd of `2>`
            if k + 1 < len(toks):
                if t in ('<', '<>'):
                    ins.append(toks[k + 1])
                elif '>' in t and not (t.endswith('&') and toks[k + 1].isdigit()):
                    outs.append(toks[k + 1])
            k += 1  # the target (file, fd, heredoc delimiter or here-string)
        else:
            words.append(t)
        k += 1
    if words:
        out.append((words, ins, outs, piped))
    for s in subs:
        out += bash_commands(s)
    return out


def _expand(words, env):
    """`words` with `$X` / `${X}` of `env` substituted; a variable bound to several values (a
    `for` list) makes one word per value."""
    out = []
    for w in words:
        vals = [w]
        for m in VAR.finditer(w):
            if m.group(1) in env:
                vals = [v.replace(m.group(0), x, 1) for v in vals for x in env[m.group(1)]]
        out += vals
    return out


def _positional(words, pattern_first):
    pos, explicit, k = [], False, 0
    while k < len(words):
        w = words[k]
        if w in VALUE_OPTS:
            explicit |= w in ('-e', '-f', '--regexp', '--file')
            k += 2
            continue
        if not w.startswith('-') and not w.isdigit():
            pos.append(w)
        k += 1
    return pos[1:] if pattern_first and not explicit else pos


def _opt(words, name):
    return words[words.index(name) + 1] if name in words[:-1] else None


def classify(words, ins, piped, cwd, own):
    """(new cwd, [(kind, detail)], files the command writes) for one simple command (variables
    expanded): its reads, searches, listings and commands outside `own` (absolute paths of the
    packs and of the files the agent wrote) and the check tool."""
    def path(p):
        return os.path.normpath(os.path.join(cwd, os.path.expanduser(p)))

    def reads(ps):
        """The reads of `ps` outside `own`; a glob reads what it matches now; a path with an
        unknown part (`$(...)`, a variable bound nowhere in the call) is skipped."""
        out = []
        for p in ps:
            if HOLE in p or '$' in p:
                continue
            q = path(p)
            hits = globmod.glob(q) if re.search(r'[*?\[]', p) else [q]
            if not hits or any(h not in own for h in hits):
                out.append(('read', q))
        return out

    while words and (ASSIGN.match(words[0]) or words[0] in KEYWORDS
                     or os.path.basename(words[0]) in WRAPPERS or words[0] == 'systemd-run'):
        if words[0] == 'systemd-run':
            words = words[words.index('--') + 1:] if '--' in words else []
        elif words[0] == 'timeout':
            words = words[1:]
            while words and (words[0].startswith('-') or words[0][:1].isdigit()):
                words = words[1:]
        else:
            words = words[1:]
    v = reads(ins)
    if not words:
        return cwd, v, []
    cmd, args = os.path.basename(words[0]), words[1:]
    if cmd == 'cd':
        return (path(args[0]) if args else os.path.expanduser('~')), v, []
    if cmd == 'tee':
        return cwd, v, [path(a) for a in args if not a.startswith('-')]
    if cmd in SAFE:
        return cwd, v, []
    if cmd.startswith('python'):
        if any(os.path.basename(a) in CHECK_TOOLS for a in args):
            made = [_opt(args, o) for o in ('--proof', '--attempts-log', '--pack')]
            return cwd, v, [path(p) for p in made if p]
        m = args[args.index('-m') + 1:] if '-m' in args else []
        if m[:1] and m[0] in ('zmap', 'tools.zmap') and m[1:2] and m[1] in ZMAP_OK:
            out = _opt(m, '--out') if m[1] == 'pack' else None
            return cwd, v, [path(out)] if out else []
        code = _opt(args, '-c') or ''
        opened = re.findall(r'open\(\s*[\'"]([^\'"]+)[\'"]\s*\)', code)
        if '-c' in args and all(path(p) in own for p in opened) \
                and not PY_FILES.search(re.sub(r'open\(\s*[\'"][^\'"]+[\'"]\s*\)', '', code)):
            return cwd, v, []  # a filter of stdin or of the agent's own files
        return cwd, v + [('exec', ' '.join(words))], []
    if cmd in READERS:
        return cwd, v + reads(_positional(args, False)), []
    if cmd in PATTERN_FIRST:
        files = _positional(args, True)
        recursive = cmd == 'rg' or any(re.match(r'^-[a-zA-Z]*[rR]', a) for a in args)
        if not files and recursive and not piped:
            return cwd, v + [('search', cwd)], []
        return cwd, v + reads(files), []
    if cmd in LISTERS:
        ps = [a for a in args if not a.startswith('-')]
        if ps and all(path(p) in own for p in ps):
            return cwd, v, []
        return cwd, v + [('list', ' '.join(path(p) for p in ps) or cwd)], []
    if cmd in COPIERS:
        ps = _positional(args, False)
        return cwd, v + reads(ps[:-1]), [path(p) for p in ps[-1:]]
    return cwd, v + [('exec', ' '.join(words))], []


def audit_log(path, packs=()):
    """Audit one prover session log (omp JSONL): {agent, log, packs, tool_calls, violations
    [{call, tool, kind, detail}], flagged}, the calls in order. A file the agent may read: one of
    `packs`, or one it wrote before (`write`, a `>` redirect, `tee`, `cp`, the `--out` of `zmap
    pack`, the `--proof` / `--attempts-log` / `--pack` of the check command). Variables set in a
    bash call (`X=...`, `for X in ...`) are substituted."""
    recs = _read_jsonl(path)
    cwd0 = next((r.get('cwd') for r in recs if r.get('type') == 'session'), None) or '/'
    calls = [c for r in recs if r.get('type') == 'message'
             and (r.get('message') or {}).get('role') == 'assistant'
             for c in (r['message'].get('content') or [])
             if isinstance(c, dict) and c.get('type') == 'toolCall']
    own = {os.path.normpath(os.path.abspath(p)) for p in packs}
    made_packs = set(own)

    def run(cmds, cwd, env, funcs, found, depth=0):
        k, stack = 0, []
        while k < len(cmds):
            words, ins, outs, piped = cmds[k]
            k += 1
            if words[0] in ('((', '))'):  # a subshell's `cd` does not outlive it
                if words[0] == '((':
                    stack.append(cwd)
                elif stack:
                    cwd = stack.pop()
                continue
            if words[0] == '()':  # function definition: its body runs at each call
                j = k
                while j < len(cmds) and cmds[j][0][-1:] != ['}']:
                    j += 1
                funcs[words[1]] = cmds[k:j + 1]
                k = j + 1
                continue
            while words[0] in KEYWORDS and len(words) > 1:
                words = words[1:]
            if words[0] == 'for' and len(words) > 2 and words[2] == 'in':
                env[words[1]] = _expand(words[3:], env)
                continue
            multi = sorted({m.group(1) for w in words + ins + outs for m in VAR.finditer(w)
                            if len(env.get(m.group(1), ())) > 1})
            cwd1 = None  # a loop body's command runs once per value, from the same directory
            for combo in itertools.product(*(env[x] for x in multi)):
                e = dict(env, **{x: [val] for x, val in zip(multi, combo)})
                ws, i2, o2 = _expand(words, e), _expand(ins, e), _expand(outs, e)
                if all(ASSIGN.match(w) for w in ws):
                    env.update({w.split('=', 1)[0]: [w.split('=', 1)[1]] for w in ws})
                    continue
                head = [w for w in ws if w not in KEYWORDS]
                if head and head[0] in funcs and depth < 4:
                    fe = dict(env, **{str(n): [x] for n, x in enumerate(head[1:], 1)})
                    cwd2 = run(funcs[head[0]], cwd, fe, funcs, found, depth + 1)
                else:
                    cwd2, v, made = classify(ws, i2, piped, cwd, own)
                    found += v
                    if 'pack' in ws and '--out' in ws:
                        made_packs.update(made)
                    own.update(made, (os.path.normpath(os.path.join(cwd, o)) for o in o2))
                cwd1 = cwd2 if cwd1 is None else cwd1
            cwd = cwd1 or cwd
        return cwd

    viol = []
    for n, c in enumerate(calls):
        name, a = c.get('name'), c.get('arguments') or {}
        found = []
        if name == 'bash':
            run(bash_commands(a.get('command') or ''),
                os.path.normpath(os.path.join(cwd0, a.get('cwd') or '.')), {}, {}, found)
        elif name == 'read':
            p = re.sub(r':(raw|\d|-\d)[^/]*$', '', a.get('path') or '')
            p = os.path.normpath(os.path.join(cwd0, p))
            if p not in own:
                found.append(('read', p))
        elif name == 'write':
            own.add(os.path.normpath(os.path.join(cwd0, a.get('path') or '')))
        else:
            found.append(('tool', name))
        viol += [{'call': n, 'tool': name, 'kind': k, 'detail': d[:300]} for k, d in found]
    return {'agent': os.path.basename(path)[:-len('.jsonl')], 'log': path,
            'packs': sorted(made_packs), 'tool_calls': len(calls), 'violations': viol,
            'flagged': bool(viol)}


def audit(logs, ledger_rows, packs=()):
    """Audits of `logs`, each with the agent's tier-1 ledger items (`items`: id, item, outcome)."""
    from . import ledger
    by_agent = collections.defaultdict(list)
    for it in ledger.pair(ledger_rows):
        if it.get('tier') == 1:
            by_agent[it['agent']].append({'id': it['id'], 'item': it.get('item'),
                                          'outcome': (it['stop'] or {}).get('outcome')})
    out = []
    for p in logs:
        a = audit_log(p, packs)
        a['items'] = by_agent.get(a['agent'], [])
        out.append(a)
    return out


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
    c.add_argument('--run', type=int, required=True, help='replay run number')

    def go_collect(a):
        rows = collect(package, a.dispatch, a.attempts, a.out, a.run)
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

    au = rs.add_parser('audit', help='scan tier-1 prover session logs for reads outside the '
                       'pack; write map/replay_audit.json')
    au.add_argument('logs', nargs='+', help='session logs (<session>/<Agent>.jsonl)')
    au.add_argument('--pack', action='append', default=[], help='further pack file (repeatable)')
    au.add_argument('--ledger', default=os.path.join(mp, 'ledger.jsonl'))
    au.add_argument('--out', default=os.path.join(mp, 'replay_audit.json'))
    au.add_argument('--notes', action='store_true',
                    help='append a `tier1_invalid` note record per tier-1 item of a flagged agent')

    def go_audit(a):
        from . import ledger
        res = audit(a.logs, ledger.read(a.ledger), a.pack)
        try:
            with open(a.out) as fh:
                old = {x['agent']: x for x in json.load(fh)['agents']}
        except (FileNotFoundError, ValueError, KeyError):
            old = {}
        old.update({x['agent']: x for x in res})
        agents = sorted(old.values(), key=lambda x: x['agent'])
        flagged = [x for x in agents if x['flagged']]
        doc = {'schema': 'zmap.replay_audit.v1', 'generated': ledger.now_ts(),
               'agents_audited': len(agents), 'flagged_agents': len(flagged),
               'flagged_items': sum(len(x['items']) for x in flagged),
               'flagged_closed_items': sum(i['outcome'] == 'closed' for x in flagged
                                           for i in x['items']),
               'agents': agents}
        with open(a.out, 'w') as fh:
            json.dump(doc, fh, indent=1)
            fh.write('\n')
        notes = 0
        if a.notes:
            for x in res:
                if not x['flagged']:
                    continue
                kinds = sorted({v['kind'] for v in x['violations']})
                for i in x['items']:
                    notes += ledger.note(
                        a.ledger, i['id'], x['agent'],
                        f'zmap replay audit: {x["agent"]} read outside its goal pack '
                        f'({len(x["violations"])} calls: {", ".join(kinds)}); not tier-1 evidence',
                        tier1_invalid=True) is not None
        for x in res:
            print(f'{x["agent"]}: {"FLAGGED" if x["flagged"] else "clean"} '
                  f'({len(x["violations"])} of {x["tool_calls"]} calls; '
                  f'{sum(i["outcome"] == "closed" for i in x["items"])} closed tier-1 items)')
        print(f'zmap: {doc["flagged_agents"]} of {len(agents)} agents flagged, '
              f'{doc["flagged_closed_items"]} closed items; {notes} ledger notes -> {a.out}')
    au.set_defaults(func=go_audit)
