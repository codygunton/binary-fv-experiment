"""Goal packs and proof items (programme plan S26 steps 1 and 2).

An item is one proof whose answer is known: a manual leaf or cut lemma of `map/status.json`, a
non-vacuity theorem (`pre_nonvacuous`), or a family configuration definition (the per-copy
register equations and budgets of a `mem.rotate` copy, `CONFIGS`). `items(status)` lists them with
their module, line span and residual class; `resolve(status, fn, item)` finds one.

`python3 -m zmap pack --fn F --item I [--out FILE]` writes the goal pack of S26 step 1, built
only from text that does not contain the item's own proof:

1. the item's statement with its proof replaced by a hole;
2. the goal pretty-printed by Lean: `sym_show` (leaves) and the goal after `leaf_intro` /
   `cut_intro` (`trace_state`), from a scratch copy of the module cut after the item;
3. the source of the definitions the goal mentions (constants of the goal before and after the
   intro tactic, `ZesuExec.*` only, the item's own lines never);
4. the doc comments of the shared tactics: the framework's tactic docs (`Vc/`, `Sym/Tactic`), and
   the module docs, tactic macros and documented declarations of the modules the item's module
   imports inside its `Fn/<Family>/` directory and of its own module before the item (headers
   only, no proofs). Every declaration that the item's closed siblings' proofs (same plan, same
   kind) use is always included, also from the rest of the import closure; the others are ranked
   by that use, then by mention of the goal's constants, and cut at a line budget; the pack
   states how many headers it shows and leaves out;
5. three closed items of the same kind and residual class from functions of another stem
   (another source function), with their proofs; configuration items show the family's first
   copy instead, with both copies' disassembly.

`P/tools/prove_item.py` checks a candidate proof for an item (`scratch_source`).
"""
from collections import Counter
import json
import os
import re
import subprocess
import sys
import tempfile

from . import names
from .costmodel import residual_class

PACKAGE = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SCRATCH = os.environ.get('ZESU_SCRATCH', '/home/cody/.cache/zesu-tmp/s26/scratch')
ELF = '/home/cody/zesislar/build/stock-zisk/zesu-zisk.elf'
OBJDUMP = 'riscv64-elf-objdump'
FENCE = ['systemd-run', '--user', '--scope', '--slice=zesuworkloads.slice', '-p', 'MemoryMax=48G',
         '-q', '--']
OK_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
BANNED = re.compile(r'\b(sorry|admit|native_decide|bv_decide|implemented_by|axiom|unsafe|'
                    r'extern|debug\.skipKernelTC|maxHeartbeats\s+(\d{7,}|[5-9]\d{5}))\b')

# Family configurations replayed in S26 (plan S26 step 3: the per-copy files of the two later
# `mem.rotate` copies). Each is one definition of the copy's `Vc.lean`; it is checked by the
# copy's `Vc.lean` and `Leaves.lean` elaborated as one scratch file.
CONFIG_FNS = {'f_8007cc68': 'ZesuExec/Fn/Rotate/C10572', 'f_800a8f30': 'ZesuExec/Fn/Rotate/C12629'}
CONFIG_FIRST = 'ZesuExec/Fn/Rotate/C8330'
CONFIG_DEFS = ('eqO1', 'eqO2', 'eqO3', 'R1')

DECL = re.compile(r'^(@\[[^\]]*\]\s*)?(private\s+|protected\s+|noncomputable\s+)*'
                  r'(theorem|lemma|def|abbrev|instance|structure|inductive|class)\s+(\S+)')
TOP = re.compile(r'^(theorem|lemma|def|abbrev|instance|structure|inductive|class|end|namespace|'
                 r'section|open|/--|/-!|@\[|#|attribute|set_option|private|protected|'
                 r'noncomputable|macro|syntax|elab|zesu_|sym_run|variable|example|local|scoped)')


# ------------------------------------------------------------------------------------ items

def _short_fn(f):
    return f['fn'].split('.')[-1]


# Module texts with an open item's statement inserted (`materialize`), read instead of the file.
VIRTUAL = {}


def read_lines(rel):
    if rel in VIRTUAL:
        return list(VIRTUAL[rel])
    with open(os.path.join(PACKAGE, rel)) as fh:
        return fh.read().split('\n')


def decl_end(lines, start):
    """0-based index of the last line of the declaration starting at `start` (0-based): before
    the next top-level command, trailing blank lines dropped."""
    j = start + 1
    while j < len(lines) and not (lines[j] and not lines[j][0].isspace() and TOP.match(lines[j])):
        j += 1
    j -= 1
    while j > start and not lines[j].strip():
        j -= 1
    return j


def find_decl(rel, name):
    """(start, end) 1-based lines of declaration `name` (full name) in module `rel`: namespaces
    tracked by `namespace`/`end` lines."""
    lines = read_lines(rel)
    ns = []
    for k, ln in enumerate(lines):
        m = re.match(r'^namespace\s+(\S+)', ln)
        if m:
            ns.append(m.group(1))
            continue
        m = re.match(r'^end\s+(\S+)', ln)
        if m and ns and ns[-1] == m.group(1):
            ns.pop()
            continue
        m = DECL.match(ln)
        if m:
            full = '.'.join(ns + [m.group(4)])
            if full == name:
                return k + 1, decl_end(lines, k) + 1
    raise KeyError(f'{name} not found in {rel}')


def _module_files():
    out = {}
    root = os.path.join(PACKAGE, 'ZesuExec')
    for d, _, fs in os.walk(root):
        for f in fs:
            if f.endswith('.lean'):
                rel = os.path.relpath(os.path.join(d, f), PACKAGE)
                out[rel[:-5].replace('/', '.')] = rel
    return out


def nonvac_file(name):
    """Module of a non-vacuity theorem: the file that declares it."""
    last = name.split('.')
    for rel in sorted(_module_files().values()):
        with open(os.path.join(PACKAGE, rel)) as fh:
            txt = fh.read()
        if 'pre_nonvacuous' not in txt:
            continue
        for k in range(len(last) - 1, 0, -1):
            if re.search(r'^theorem\s+' + re.escape('.'.join(last[k:])) + r'\b', txt, re.M):
                try:
                    find_decl(rel, name)
                    return rel
                except KeyError:
                    break
    raise KeyError(name)


def _open_file(f):
    """Module that holds (or will hold) function `f`'s manual items: the file of one of them,
    else `Leaves.lean` in the plan's namespace directory."""
    for c in f.get('cuts') or []:
        for t in [c.get('thm') or {}] + [lf.get('thm') or {} for lf in c.get('leaves') or []]:
            if t.get('file') and t.get('lines'):
                return t['file']
    rel = '/'.join(f['fn'].split('.')[:-1]) + '/Leaves.lean'
    return rel if os.path.exists(os.path.join(PACKAGE, rel)) else None


def pre_file(ns):
    """Module under `ns`'s directory that declares `<ns>.Pre`, else None."""
    d = ns.replace('.', '/')
    for rel in sorted(_module_files().values()):
        if os.path.dirname(rel) != d:
            continue
        try:
            find_decl(rel, ns + '.Pre')
            return rel
        except KeyError:
            pass
    return None


def items(status, fn_stems=None, with_open=False):
    """Every replayable item: dicts with fn (id), fn_name (short), kind, cls, name, file,
    lines (1-based inclusive), stem. With `with_open` (a dispatch, not a replay), also the open
    leaves and cut lemmas (no theorem yet) and the open non-vacuity theorem of a function with an
    end theorem but no `pre_nonvacuous` (contract rule (a), `∃ m, Pre m`, in the module that
    declares `Pre`): `open` set, `lines` None until `resolve` materializes their statement."""
    out = []
    fn_stems = fn_stems or {}
    for f in status['functions']:
        short = _short_fn(f)
        stem = fn_stems.get(f['id'], short)
        pcs = [c['pc'] for c in f.get('cuts') or []]
        for ci, c in enumerate(f.get('cuts') or []):
            alt = c.get('alt', 0)
            off = c['pc'] - f['entry']
            ak = {'alt': alt, 'cut_index': ci} if alt else {}
            t = c.get('thm') or {}
            if c.get('cut_lemma') == 'manual' and t.get('lines'):
                out.append({'fn': f['id'], 'fn_name': short, 'stem': stem, 'kind': 'cut_lemma',
                            'cls': residual_class(c.get('residual')), 'name': t['name'],
                            'file': t['file'], 'lines': t['lines'], 'pc': c['pc'], 'pcs': pcs,
                            **ak})
            elif c.get('cut_lemma') == 'open' and with_open:
                out.append({'fn': f['id'], 'fn_name': short, 'stem': stem, 'kind': 'cut_lemma',
                            'cls': residual_class(c.get('residual')), 'open': True,
                            'name': f'{f["fn"]}.{names.cut_name(off, alt)}', 'plan': f['fn'],
                            'off': off,
                            'cut_index': ci, 'file': _open_file(f),
                            'lines': None, 'pc': c['pc'], 'pcs': pcs, **ak})
            for lf in c.get('leaves') or []:
                t = lf.get('thm') or {}
                if lf.get('state') == 'manual' and t.get('lines'):
                    out.append({'fn': f['id'], 'fn_name': short, 'stem': stem, 'kind': 'leaf',
                                'cls': residual_class(lf.get('residual')), 'name': t['name'],
                                'file': t['file'], 'lines': t['lines'], 'pc': c['pc'],
                                'target': lf.get('target'), 'pcs': pcs, **ak})
                elif lf.get('state') == 'open' and with_open:
                    out.append({'fn': f['id'], 'fn_name': short, 'stem': stem, 'kind': 'leaf',
                                'cls': residual_class(lf.get('residual')), 'open': True,
                                'name': f'{f["fn"]}.{names.leaf_name(off, lf["i"], alt)}',
                                'off': off,
                                'plan': f['fn'], 'cut_index': ci, 'leaf': lf['i'],
                                'file': _open_file(f), 'lines': None, 'pc': c['pc'],
                                'target': lf.get('target'), 'pcs': pcs, **ak})
        nv = f.get('nonvacuity')
        if nv:
            try:
                rel = nonvac_file(nv)
                lo, hi = find_decl(rel, nv)
            except KeyError:
                continue
            out.append({'fn': f['id'], 'fn_name': short, 'stem': stem, 'kind': 'nonvacuity',
                        'cls': 'nonvacuity', 'name': nv, 'file': rel, 'lines': [lo, hi]})
        elif with_open and (f.get('names') or {}).get('spec'):
            ns = f['names']['spec'].rsplit('.', 1)[0]
            rel = pre_file(ns)
            if rel:
                out.append({'fn': f['id'], 'fn_name': short, 'stem': stem, 'kind': 'nonvacuity',
                            'cls': 'nonvacuity', 'open': True, 'name': ns + '.pre_nonvacuous',
                            'ns': ns, 'file': rel, 'lines': None})
        if f['id'] in CONFIG_FNS:
            d = CONFIG_FNS[f['id']]
            ns = 'ZesuExec.Fn.' + d.split('ZesuExec/Fn/')[1].replace('/', '.')
            for dn in CONFIG_DEFS:
                lo, hi = find_decl(d + '/Vc.lean', f'{ns}.{dn}')
                out.append({'fn': f['id'], 'fn_name': short, 'stem': stem, 'kind': 'config',
                            'cls': 'config', 'name': f'{ns}.{dn}', 'file': d + '/Vc.lean',
                            'lines': [lo, hi], 'check_with': [d + '/Leaves.lean']})
    return out


def load_status(path=None):
    with open(path or os.path.join(PACKAGE, 'map', 'status.json')) as fh:
        return json.load(fh)


def stems(map_path=None):
    """{function id: stem} from the merged map."""
    try:
        with open(map_path or os.path.join(PACKAGE, 'map', 'map.json')) as fh:
            m = json.load(fh)
    except FileNotFoundError:
        return {}
    return {f['id']: f.get('stem') or f['name'] for f in m['functions'] if f.get('status_id')
            or f.get('theorems')}


def resolve(all_items, fn, item):
    """The item of function `fn` (id, short name or full name) named `item` (full name or a
    suffix after a dot)."""
    def fn_ok(it):
        return fn in (it['fn'], it['fn_name']) or it['name'].startswith(fn + '.')
    c = [it for it in all_items if fn_ok(it)
         and (it['name'] == item or it['name'].endswith('.' + item))]
    if len(c) != 1:
        raise KeyError(f'{fn} {item}: {len(c)} matching items')
    if c[0].get('open'):
        materialize(c[0])
    return c[0]


def open_statement(it):
    """The statement of an open leaf or cut lemma, relative to the plan's namespace; the leaf
    list is addressed `addr% NS + 0x<off>` (plan rule 19; the module imports the function's
    `Addr.lean`). A non-vacuity item: contract rule (a) for a unary `Pre`."""
    if it['kind'] == 'nonvacuity':
        return 'theorem pre_nonvacuous : ∃ m, Pre m := by'
    r = it['plan'].split('.')[-1]
    alt = it.get('alt', 0)
    if it['kind'] == 'cut_lemma':
        return (f'theorem {r}.{names.cut_name(it["off"], alt)} : CutOK {r}.plan '
                f'{r}.plan.cuts[{it["cut_index"]}]! := by')
    pc = f'(addr% {r} + {it["off"]:#x})'
    leaves = f'{r}.plan.leavesAlt {pc} {alt}' if alt else f'{r}.plan.leaves {pc}'
    return (f'theorem {r}.{names.leaf_name(it["off"], it["leaf"], alt)} : LeafGoal {r}.plan '
            f'{r}.plan.cuts[{it["cut_index"]}]! ({leaves})[{it["leaf"]}]! := by')


def materialize(it):
    """Insert an open item's statement (body a placeholder that `scratch_source` replaces) into
    its module before the module's first item of the plan (a non-vacuity item: before the
    module's `end <ns>`), and set `lines`. Everything above that point (imports, the plan's
    helpers and tactics) is the item's context; no other item is. The file on disk is not
    changed."""
    if not it['file']:
        raise KeyError(f'{it["name"]}: no module for the function\'s items')
    lines = read_lines(it['file'])
    if it['kind'] == 'nonvacuity':
        k = max(i for i, ln in enumerate(lines) if ln.strip() == f'end {it["ns"]}')
    else:
        r = it['plan'].split('.')[-1]
        first = re.compile(r'^(private\s+)?theorem\s+' + re.escape(r) + r'\.(cut|leaf)_[0-9a-f]')
        k = next((i for i, ln in enumerate(lines) if first.match(ln)), None)
        if k is None:
            k = max(i for i, ln in enumerate(lines) if re.match(r'^end\s', ln))
    VIRTUAL[it['file']] = lines[:k] + [open_statement(it), '  skip', ''] + lines[k:]
    it['lines'] = [k + 1, k + 2]


# ------------------------------------------------------------------------------- splicing

def split_at_body(lines, lo, hi):
    """For the declaration on 1-based lines lo..hi: (head, body) where head ends with `:=` at
    bracket depth 0 (the statement) and body is the proof or definition text after it."""
    txt = '\n'.join(lines[lo - 1:hi])
    depth = 0
    k = 0
    while k < len(txt) - 1:
        ch = txt[k]
        if ch in '([{⟨':
            depth += 1
        elif ch in ')]}⟩':
            depth -= 1
        elif txt.startswith('--', k):
            k = txt.find('\n', k)
            if k < 0:
                break
            continue
        elif txt.startswith('/-', k):
            k = txt.find('-/', k) + 2
            continue
        elif depth == 0 and txt.startswith(':=', k):
            return txt[:k + 2], txt[k + 2:]
        k += 1
    m = re.search(r'\bwhere\b', txt)
    if m:
        return txt[:m.end()], txt[m.end():]
    raise ValueError('no `:=` in the declaration')


def scratch_source(it, candidate, probe=False):
    """(source, first candidate line (1-based)) of the scratch file that checks `candidate` as
    the item's body, then `#print axioms` of the item. The module is cut after the item, except
    configuration items, which keep their module and the modules of `check_with` (imports
    dropped). `probe`: the goal-pack probe instead (elaborator inserted, no `#print axioms`)."""
    lines = read_lines(it['file'])
    lo, hi = it['lines']
    head, _ = split_at_body(lines, lo, hi)
    pre = lines[:lo - 1]
    if probe:
        pre = _insert_probe(pre)
    text = '\n'.join(pre) + '\n' + head + ' '
    first = text.count('\n') + 1
    text += candidate.rstrip() + '\n'
    if it['kind'] == 'config':
        text += '\n'.join(lines[hi:]) + '\n'
        for rel in it.get('check_with', []):
            text += '\n'.join(ln for ln in read_lines(rel) if not ln.startswith('import ')) + '\n'
    elif not probe:
        text += f'\n#print axioms {it["name"]}\n'
    return text, first


PROBE = r'''
section zpack
open Lean Elab Tactic Meta
/-- Goal pack: the `ZesuExec` constants of the goal and context with their declaration ranges
(`ZPACK`), then the `ZesuExec.Fn` constants that the values of the goal's `ZesuExec.Fn`
definitions use (`ZPACK2`: one level further, e.g. the predicates inside a cut's assertion). -/
elab "zpack_consts" : tactic => withMainContext do
  let mut cs : Array Name := (← instantiateMVars (← getMainTarget)).getUsedConstants
  for d in (← getLCtx) do
    if !d.isImplementationDetail then
      cs := cs ++ (← instantiateMVars d.type).getUsedConstants
  let env ← getEnv
  let mut deeper : Array Name := #[]
  for c in cs do
    if (`ZesuExec.Fn).isPrefixOf c then
      if let some v := (env.find? c).bind (·.value?) then
        deeper := deeper ++ v.getUsedConstants.filter (fun x => (`ZesuExec.Fn).isPrefixOf x)
  let mut out : Array String := #[]
  let mut seen : Std.HashSet Name := {}
  for (tag, c) in cs.map (("ZPACK", ·)) ++ deeper.map (("ZPACK2", ·)) do
    if seen.contains c then continue
    seen := seen.insert c
    unless (`ZesuExec).isPrefixOf c do continue
    if let some r ← findDeclarationRanges? c then
      let mod := match env.getModuleIdxFor? c with
        | some i => env.header.moduleNames[i.toNat]!.toString
        | none => "_"
      out := out.push s!"{tag} {c} {mod} {r.range.pos.line} {r.range.endPos.line}"
  logInfo (String.intercalate "\n" out.toList)
end zpack
'''


def _insert_probe(pre):
    """Insert the probe elaborator after the import block of `pre` (lines)."""
    k = 0
    while k < len(pre) and (pre[k].startswith('import ') or not pre[k].strip()):
        k += 1
    return pre[:k] + PROBE.split('\n') + pre[k:]


def run_lean(path, timeout=900):
    """`lake env lean --json` on `path` (fenced); (messages, returncode, wall seconds)."""
    import time
    t0 = time.time()
    try:
        p = subprocess.run(FENCE + ['lake', 'env', 'lean', '--json', path], cwd=PACKAGE,
                           capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return [{'severity': 'error', 'pos': {'line': 0, 'column': 0},
                 'data': f'timeout after {timeout} s'}], -1, time.time() - t0
    msgs = []
    for ln in p.stdout.splitlines():
        try:
            msgs.append(json.loads(ln))
        except ValueError:
            if ln.strip():
                msgs.append({'severity': 'error', 'pos': {'line': 0, 'column': 0}, 'data': ln})
    if p.returncode != 0 and not any(m.get('severity') == 'error' for m in msgs):
        msgs.append({'severity': 'error', 'pos': {'line': 0, 'column': 0},
                     'data': (p.stderr or '').strip()[-2000:] or f'exit {p.returncode}'})
    return msgs, p.returncode, time.time() - t0


def write_scratch(text, tag):
    os.makedirs(SCRATCH, exist_ok=True)
    fd, path = tempfile.mkstemp(prefix=re.sub(r'[^A-Za-z0-9_]', '_', tag)[-60:] + '_',
                                suffix='.lean', dir=SCRATCH)
    with os.fdopen(fd, 'w') as fh:
        fh.write(text)
    return path


# ---------------------------------------------------------------------------------- pack

PROBE_TAC = {
    'leaf': 'by\n  zpack_consts\n  first | leaf_intro | skip\n  (try sym_show)\n  trace_state\n'
            '  zpack_consts\n  sorry',
    'cut_lemma': 'by\n  zpack_consts\n  first | cut_intro | skip\n  trace_state\n  zpack_consts\n'
                 '  sorry',
    'nonvacuity': 'by\n  zpack_consts\n  trace_state\n  sorry',
}


def probe_goal(it):
    """(goal text, [(const, module, lo, hi)]) from Lean."""
    src, _ = scratch_source(it, PROBE_TAC[it['kind']], probe=True)
    path = write_scratch(src, 'pack_' + it['name'])
    try:
        msgs, _, _ = run_lean(path)
    finally:
        os.unlink(path)
    goal, consts, errs = [], [], []
    for m in msgs:
        d = m.get('data', '')
        if m.get('severity') == 'information':
            if d.startswith('ZPACK'):
                # constants of the scratch module itself (`_`) are numbered in the scratch file,
                # which has the probe inserted after the imports
                shift = len(PROBE.split('\n'))
                for ln in d.splitlines():
                    tag, c, mod, a, b = ln.split(' ')
                    a, b = (int(a) - shift, int(b) - shift) if mod == '_' else (int(a), int(b))
                    consts.append((c, mod, a, b, 1 if tag == 'ZPACK' else 2))
            else:
                goal.append(d)
        elif m.get('severity') == 'error':
            errs.append(d)
    if errs and not goal:
        goal = ['(Lean could not print the goal: ' + errs[0][:1500] + ')']
    return '\n\n'.join(goal), consts


def _mod_rel(mod, it):
    if mod == '_':
        return it['file']
    rel = mod.replace('.', '/') + '.lean'
    return rel if os.path.exists(os.path.join(PACKAGE, rel)) else None


SKIP_CONSTS = ('ZesuExec.zesuImage',)


def _src_block(rel, lo, hi, per):
    lines = read_lines(rel)
    a = lo - 1  # include a doc comment right above
    if a >= 1 and lines[a - 1].rstrip().endswith('-/'):
        while a >= 1 and not lines[a - 1].lstrip().startswith('/--'):
            a -= 1
    body = lines[max(a - 1, 0):hi]
    if len(body) > per:
        body = body[:per] + [f'  … ({len(body) - per} more lines)']
    return body


def definitions(it, consts, limit=600, per=40):
    """Source of the goal's constants (first level), then of the `ZesuExec.Fn` constants their
    values use (second level): `ZesuExec.*`, the item's lines never, a declaration inside another
    one's range (constructors, fields) folded into it, instances dropped; a block that does not
    fit the line budget is skipped and named."""
    cand = []
    for c, mod, lo, hi, level in sorted(consts, key=lambda x: x[4]):
        rel = _mod_rel(mod, it)
        last = c.split('.')[-1]
        if (not rel or '._' in c or '.match_' in c or '.proof_' in c or c in SKIP_CONSTS
                or last.startswith('inst')):
            continue
        if rel == it['file'] and not (hi < it['lines'][0] or lo > it['lines'][1]):
            continue
        cand.append((c, rel, lo, hi))
    keep, seen = [], set()
    for c, rel, lo, hi in cand:
        if any(r == rel and (a, b) != (lo, hi) and a <= lo and hi <= b for _, r, a, b in cand):
            continue
        if (rel, lo) in seen:
            continue
        seen.add((rel, lo))
        keep.append((c, rel, lo, hi))
    out, n, skipped = [], 0, []
    for c, rel, lo, hi in keep:
        block = [f'-- {c}  ({rel}:{lo})'] + _src_block(rel, lo, hi, per)
        if n + len(block) > limit:
            skipped.append(c)
            continue
        out += block + ['']
        n += len(block) + 1
    if skipped:
        out.append('-- not shown (line budget): ' + ', '.join(skipped))
    return '\n'.join(out)


def plan_cuts(it):
    """Source of the item's cut and, for a leaf ending at a cut of the plan, the target cut:
    from the plan definition `zesu_plan F := P` whose `cuts := [...]` lists one definition per
    status cut (in order). '' when the plan is not written that way."""
    if 'pcs' not in it:
        return ''
    for rel in [it['file']] + closure(it['file']):
        lines = read_lines(rel)
        for ln in lines:
            m = re.match(r'^zesu_planw?\s+\S+\s*:=\s*(\S+)', ln)
            if not m:
                continue
            txt = '\n'.join(lines)
            mc = re.search(r'def\s+' + re.escape(m.group(1)) + r'\b[^\n]*\n\s*cuts\s*:=\s*\[([^\]]*)\]',
                           txt)
            names = [x.strip() for x in mc.group(1).split(',')] if mc else []
            if len(names) != len(it['pcs']):
                return ''
            # the item's own cut by index (several cuts may share its pc: alt cuts); a target
            # pc with alt cuts shows its first cut
            want = [('this item\'s cut', it.get('cut_index', it['pcs'].index(it['pc'])))]
            if it.get('target') in it['pcs'] and it['target'] != it['pc']:
                want.append(('the leaf\'s target cut', it['pcs'].index(it['target'])))
            out = []
            for what, i in want:
                nm, pc = names[i], it['pcs'][i]
                for k, x in enumerate(lines):
                    if re.match(r'^(@\[[^\]]*\]\s*)?def\s+' + re.escape(nm) + r'\b', x):
                        hi = decl_end(lines, k) + 1
                        out += [f'-- {what}: {nm} at {pc:#x} ({rel}:{k + 1})'] + \
                            _src_block(rel, k + 1, hi, 60) + ['']
            return '\n'.join(out)
    return ''


def imports(rel):
    out = []
    for ln in read_lines(rel):
        m = re.match(r'^import\s+(ZesuExec\.\S+)', ln)
        if m:
            out.append(m.group(1).replace('.', '/') + '.lean')
    return out


def closure(rel):
    seen, order, todo = set(), [], [rel]
    while todo:
        r = todo.pop(0)
        for i in imports(r):
            if i not in seen and (i in VIRTUAL or os.path.exists(os.path.join(PACKAGE, i))):
                seen.add(i)
                order.append(i)
                todo.append(i)
    return order


def _header(lines, d):
    hdr = []
    for x in lines[d:d + 6]:
        hdr.append(x)
        if ':=' in x or re.search(r'\bwhere\b', x) or x.startswith(('macro', 'syntax')):
            break
    return hdr


def doc_headers(lines, upto=None, skip=()):
    """Blocks of `lines[:upto]`: ('doc', lines) for module docs and tactic macros, ('decl', lines)
    for a declaration's doc comment (if any) + header (statement up to `:=`/`where`, at most 6
    lines), never a proof. `skip`: 1-based line ranges whose declarations are hidden items."""
    lines = lines[:upto] if upto else lines
    out, k = [], 0
    while k < len(lines):
        ln = lines[k]
        if ln.startswith('/-!'):
            j = k
            while j < len(lines) and '-/' not in lines[j][(3 if j == k else 0):]:
                j += 1
            out.append(('doc', lines[k:j + 1]))
            k = j + 1
            continue
        if ln.startswith('/--'):
            j = k
            while j < len(lines) and '-/' not in lines[j]:
                j += 1
            d = j + 1
            while d < len(lines) and (lines[d].startswith('@[') and not DECL.match(lines[d])):
                d += 1
            if d < len(lines) and not any(a <= d + 1 <= b for a, b in skip):
                kind = 'doc' if re.match(r'^(macro|syntax|elab)\s', lines[d]) else 'decl'
                out.append((kind, lines[k:j + 1] + _header(lines, d)))
            k = d + 1
            continue
        if re.match(r'^(macro|syntax|elab)\s+"', ln):
            out.append(('doc', [ln.split('=>')[0].rstrip()]))
        elif DECL.match(ln) and not any(a <= k + 1 <= b for a, b in skip):
            out.append(('decl', _header(lines, k)))
        k += 1
    return out


IDENT = re.compile(r"[A-Za-z_][\w'.]*")


def sibling_uses(it, all_items):
    """Counter of the identifiers (each also under its last component) in the proofs (text
    after `:=`) of the item's closed siblings: the other closed items of the same plan
    (function) and kind."""
    c = Counter()
    for x in all_items:
        if (x is it or x.get('open') or not x.get('lines') or x['fn'] != it['fn']
                or x['kind'] != it['kind'] or x['name'] == it['name']):
            continue
        try:
            body = split_at_body(read_lines(x['file']), *x['lines'])[1]
        except ValueError:
            continue
        for tok in IDENT.findall(body):
            tok = tok.strip('.')
            c[tok] += 1
            if '.' in tok:
                c[tok.rsplit('.', 1)[1]] += 1
    return c


def _decl_name(ls):
    """Short name (last component) of the declaration a header block declares, or None."""
    for x in ls:
        m = DECL.match(x)
        if m:
            return m.group(4).rsplit('.', 1)[-1]
    return None


def tactic_docs(it, all_items, relevant=(), glob_limit=180, limit=600, uses=None):
    """Shared tactic docs: the framework's tactic docs, then the module docs and tactic macros of
    the item's family modules and of its own module before the item, then their declaration
    headers: first every declaration the item's closed siblings' proofs use (`uses`, from
    `sibling_uses`; also from the rest of the item's import closure; never cut), then the others
    ranked by sibling use and by how many of the `relevant` names (the goal's constants) they
    mention, up to `limit` lines, printed by file in source order. Every cut is stated."""
    uses = uses if uses is not None else sibling_uses(it, all_items)
    glob = []
    tl = read_lines('ZesuExec/Vc/Tactics.lean')
    a = next(i for i, ln in enumerate(tl) if ln.startswith('/-!'))
    b = next(i for i in range(a, len(tl)) if tl[i].rstrip().endswith('-/'))
    glob += tl[a:b + 1] + ['']
    for rel in ('ZesuExec/Vc/Tactics.lean', 'ZesuExec/Vc/Regions.lean', 'ZesuExec/Sym/Tactic.lean',
                'ZesuExec/Vc/Assemble.lean'):
        ls = read_lines(rel)
        for i, ln in enumerate(ls):
            if re.match(r'^(syntax|macro)\s+(\(name := \w+\)\s+)?"', ln):
                j = i - 1
                doc = []
                if j >= 0 and ls[j].rstrip().endswith('-/'):
                    s = j
                    while s >= 0 and not ls[s].lstrip().startswith('/--'):
                        s -= 1
                    doc = ls[s:j + 1]
                glob += doc + [ln.split('=>')[0].rstrip(), '']
    parts = it['file'].split('/')
    famdir = '/'.join(parts[:3]) + '/' if parts[:2] == ['ZesuExec', 'Fn'] else None
    hidden = {}
    for x in all_items:
        if x['lines'] and x is not it:
            hidden.setdefault(x['file'], []).append(tuple(x['lines']))
    files = [(it['file'] + ' (before the item)',
              doc_headers(read_lines(it['file']), it['lines'][0] - 1, hidden.get(it['file'], ())))]
    rest = []
    for rel in closure(it['file']):
        if famdir and (rel.startswith(famdir) or rel == 'ZesuExec/Fn/Common.lean'):
            files.append((rel, doc_headers(read_lines(rel), None, hidden.get(rel, ()))))
        else:
            rest.append(rel)
    # Declarations the siblings use from the rest of the closure (only those, as an extra file).
    have = {_decl_name(ls) for _, blocks in files for kind, ls in blocks if kind == 'decl'}
    want = {n for n in uses if '.' not in n} - have
    for rel in rest:
        if not want:
            break
        sel = [('decl', ls) for kind, ls in doc_headers(read_lines(rel), None, hidden.get(rel, ()))
               if kind == 'decl' and _decl_name(ls) in want]
        if sel:
            want -= {_decl_name(ls) for _, ls in sel}
            files.append((rel + ' (statements the closed siblings\' proofs use)', sel))
    rel_re = re.compile(r'\b(' + '|'.join(sorted(map(re.escape, relevant))) + r')\b') \
        if relevant else None
    chosen, n = set(), 0
    for fi, (_, blocks) in enumerate(files):  # module docs and macros first
        for bi, (kind, ls) in enumerate(blocks):
            if kind == 'doc':
                chosen.add((fi, bi))
                n += len(ls) + 1
    decls = [(fi, bi, ls) for fi, (_, blocks) in enumerate(files)
             for bi, (kind, ls) in enumerate(blocks) if kind == 'decl']
    used = lambda ls: uses.get(_decl_name(ls) or '', 0)  # noqa: E731
    score = lambda ls: len(set(rel_re.findall('\n'.join(ls)))) if rel_re else 0  # noqa: E731
    left_out = n_used = 0
    for fi, bi, ls in sorted(decls, key=lambda x: (-used(x[2]), -score(x[2]), x[0], x[1])):
        if used(ls):
            n_used += 1
        elif n + len(ls) + 1 > limit:
            left_out += 1
            continue
        chosen.add((fi, bi))
        n += len(ls) + 1
    fam = []
    for fi, (name, blocks) in enumerate(files):
        sel = [ls for bi, (_, ls) in enumerate(blocks) if (fi, bi) in chosen]
        if sel:
            fam.append(f'-- {name}')
            for ls in sel:
                fam += ls + ['']
    fam.append(f'-- {len(decls) - left_out} of {len(decls)} declaration headers shown '
               f'({n_used} used by the closed siblings\' proofs, all shown); '
               f'{left_out} not shown')
    if len(glob) > glob_limit:
        fam.append(f'-- … {len(glob) - glob_limit} further lines of framework tactic docs not '
                   f'shown')
    return '\n'.join(glob[:glob_limit] + [''] + fam)


def item_text(it):
    lines = read_lines(it['file'])
    return '\n'.join(lines[it['lines'][0] - 1:it['lines'][1]])


def examples(it, all_items, k=3):
    """Three closed items of the same kind and class from functions of another stem (another
    function when no other stem has one): the ones nearest the median length, distinct
    functions first."""
    same = [x for x in all_items if x['kind'] == it['kind'] and x['cls'] == it['cls']
            and x['fn'] != it['fn'] and not x.get('open')]
    other = [x for x in same if x['stem'] != it['stem']] or same
    other = [x for x in other if x['lines'][1] - x['lines'][0] <= 60] or other
    if not other:
        return []
    other.sort(key=lambda x: (x['lines'][1] - x['lines'][0], x['name']))
    mid = len(other) // 2
    order = sorted(range(len(other)), key=lambda i: (abs(i - mid), i))
    out, fns = [], set()
    for i in order:
        if other[i]['fn'] not in fns:
            out.append(other[i])
            fns.add(other[i]['fn'])
        if len(out) == k:
            break
    for i in order:
        if len(out) == k:
            break
        if other[i] not in out:
            out.append(other[i])
    return out


def disasm(fn_id, n_instr=None):
    entry = int(fn_id[2:], 16)
    try:
        with open(os.path.join(PACKAGE, 'map', 'static.json')) as fh:
            st = json.load(fh)
        f = next(x for x in st['functions'] if x['id'] == fn_id)
        size = f['size']
    except (FileNotFoundError, StopIteration, KeyError):
        size = 4 * (n_instr or 100)
    p = subprocess.run([OBJDUMP, '-d', '--no-show-raw-insn', f'--start-address={entry:#x}',
                        f'--stop-address={entry + size:#x}', ELF], capture_output=True, text=True)
    return '\n'.join(ln for ln in p.stdout.splitlines() if re.match(r'^\s+[0-9a-f]+:', ln))


def config_pack(it):
    d = os.path.dirname(it['file'])
    first_vc = read_lines(CONFIG_FIRST + '/Vc.lean')
    vc = read_lines(it['file'])
    lo, hi = it['lines']
    hole = vc[:lo - 1] + [split_at_body(vc, lo, hi)[0] + ' ?_   -- the item'] + vc[hi:]
    first_id = 'f_8006464c'
    S = [f'## Item (configuration of a `mem.rotate` copy)', '',
         f'Write the body of `{it["name"]}` (the text after `:=`). The check elaborates this '
         f'copy\'s `Vc.lean` and `Leaves.lean` with your body: the copy\'s hand proofs must still '
         f'go through.', '',
         f'### {it["file"]} with the hole', '', '```lean', '\n'.join(hole), '```', '',
         f'### {d}/Runs.lean', '', '```lean', '\n'.join(read_lines(d + '/Runs.lean')), '```', '',
         '### Example: the first copy (`mem.rotate__anon_8330`) — '
         f'{CONFIG_FIRST}/Vc.lean', '', '```lean', '\n'.join(first_vc), '```', '',
         f'### {CONFIG_FIRST}/Runs.lean', '', '```lean',
         '\n'.join(read_lines(CONFIG_FIRST + '/Runs.lean')), '```', '',
         f'### Shared definitions: ZesuExec/Fn/Rotate/Cuts.lean (doc comments and headers)', '',
         '```lean', '\n'.join([x for _, ls in doc_headers(read_lines('ZesuExec/Fn/Rotate/Cuts.lean'))
                               for x in ls + ['']][:250]),
         '```', '',
         f'### Disassembly of this copy ({it["fn"]})', '', '```', disasm(it['fn']), '```', '',
         f'### Disassembly of the first copy ({first_id})', '', '```', disasm(first_id), '```']
    return '\n'.join(S)


def build(it, all_items):
    """The goal pack's Markdown text."""
    if it['kind'] == 'config':
        return config_pack(it)
    head, _ = split_at_body(read_lines(it['file']), *it['lines'])
    goal, consts = probe_goal(it)
    relevant = {c.split('.')[-1] for c, *_ in consts if c.startswith('ZesuExec.Fn.')}
    S = [f'# Goal pack: {it["name"]}', '',
         f'Function `{it["fn"]}` ({it["fn_name"]}); kind `{it["kind"]}`; residual class '
         f'`{it["cls"]}`; module `{it["file"]}` (your proof replaces the hole; everything above '
         f'the item in that module is in scope).', '',
         '## Statement', '', '```lean', head + ' ?_', '```', '',
         '## Goal (Lean: `sym_show` and the goal after the intro tactic)', '', '```',
         goal.strip(), '```', '',
         '## Cuts (the item\'s cut and the leaf\'s target cut)', '', '```lean',
         plan_cuts(it) or '(the plan is not written as a list of cut definitions)', '```', '',
         '## Definitions the goal mentions', '', '```lean', definitions(it, consts), '```', '',
         '## Shared tactics and lemmas (doc comments and statements)', '', '```lean',
         tactic_docs(it, all_items, relevant), '```', '',
         '## Closed items of the same kind and class from other functions', '']
    for x in examples(it, all_items):
        S += [f'### {x["name"]} ({x["fn_name"]}, {x["file"]})', '', '```lean', item_text(x),
              '```', '']
    return '\n'.join(S)


def register(sub, package):
    p = sub.add_parser('pack', help='goal pack of one proof item (plan S26 step 1)')
    p.add_argument('--fn', required=True, help='function id or short name')
    p.add_argument('--item', required=True, help='theorem/definition name or suffix')
    p.add_argument('--out', help='file (default: stdout)')
    p.add_argument('--status', default=os.path.join(package, 'map', 'status.json'))

    def go(a):
        its = items(load_status(a.status), stems(), with_open=True)
        try:
            it = resolve(its, a.fn, a.item)
        except KeyError as e:
            sys.exit(f'zmap pack: {e}')
        txt = build(it, its)
        if a.out:
            with open(a.out, 'w') as fh:
                fh.write(txt + '\n')
            print(f'zmap: pack {it["name"]} ({len(txt.splitlines())} lines) -> {a.out}')
        else:
            print(txt)
    p.set_defaults(func=go)
