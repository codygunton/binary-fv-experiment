"""`zmap relocate`: the rewrite of programme plan S31 step 4, driven by `map/map.json`.

Over every Lean file under `ZesuExec/`:

* hand-written files (`names.is_hand_written`), in code: an address literal (`names.LIT`) that
  is a platform constant of `tools/zmap/platform_addrs.json` -> `plat% name`, inside one of its
  platform ranges -> `plat% base + 0x<off>` (the constants are defined once, in
  `ZesuExec/Platform.lean`); inside a function -> `addr% NS + 0x<off>` (`addr% NS` at the
  entry), `NS` the function's plan namespace, else the namespace this script registers for it
  (`names.register_name`, written to `tools/zmap/namespaces.json`); inside a data name of the
  table -> `sym% name + 0x<off>`; a bit-vector literal `0x…#w` -> `(BitVec.ofNat w (…))`, what
  its notation unfolds to. In comments and doc strings the same names as the text
  `NS+0x<off>` / `name+0x<off>`. A file that gets a form imports the module that registers its
  names (`gen.addr_module`: its function's `Addr.lean`, else its directory's `Addrs.lean`; a
  function's file that names another function imports that one's `Addr.lean` by hand, which
  `zmap check` asks for) and `ZesuExec.Platform` for `plat%`. Unchanged: the constants'
  literals in `Platform.lean`, the listed non-addresses, and the expected output of
  `#guard_msgs` (Lean's messages);
* every file (generated ones too): item names `cut_<pc>`, `leaf_<pc>…`, `run_<pc>…`,
  `call_<pc>…` -> the offset form (`names.cut_name` …), the offset taken from the entry of the
  function containing `pc` (a plan's entry is its function's entry, `zesu-status`).

Left unchanged and reported (`unclassified`): a literal nothing above names, a bit-vector
literal whose width is no numeral, a literal in a string.

Without `--write` nothing is written but the report. With `--write`: the files, `map/renames.json`
(old full item name -> new, every cut and leaf of `map/status.json`), the namespaces, the
generated files (`zmap gen --no-image`), and the report at `map/relocate.md`.
"""
import collections
import json
import os
import re

from . import gen, names

PLATFORM_IMPORT = 'import ZesuExec.Platform'
FORM = {'plat': 'plat%', 'fn': 'addr%', 'fn-registered': 'addr%', 'sym': 'sym%'}
RULE = {'plat': 'plat% (platform constant)', 'fn': 'addr% (plan namespace)',
        'fn-registered': 'addr% (registered namespace)', 'sym': 'sym% (data name)'}


class Run:
    def __init__(self, package, m, status):
        self.package = package
        self.m = m
        self.platform = names.Platform()
        self.registered = dict(names.load_registered())
        self.res = names.Resolver(m, self.registered)
        self.addr_mods = gen.addr_modules(package)
        self.status = status
        self.counts = collections.Counter()
        self.unclassified = []   # (file, line, literal, why, context)
        self.samples = []        # (file, line, before, after)
        self.new_registrations = {}
        self.items_renamed = collections.Counter()
        self.unrenamed = []

    # ---- names

    def ns_for(self, f):
        ns = self.res.ns(f)
        if ns:
            return ns, 'plan' if f.get('status_id') else 'registered'
        key = f.get('key') or f['name']
        ns = names.register_name(key)
        self.registered[key] = ns
        self.new_registrations[key] = ns
        return ns, 'registered'

    def name_of(self, a, rel):
        """('plat'|'fn'|'fn-registered'|'sym', name, off) or None."""
        p = self.platform.name(a, rel)
        if p:
            return ('plat', p[0], p[1])
        c = self.res.code(a)
        if c:
            f, _, off = c
            ns, how = self.ns_for(f)
            return ('fn' if how == 'plan' else 'fn-registered', ns, off)
        d = self.res.datum(a)
        if d:
            return ('sym', d[0], d[1])
        return None

    # ---- one file

    def line_of(self, text, pos):
        return text.count('\n', 0, pos) + 1

    def context(self, text, pos):
        s = text.rfind('\n', 0, pos) + 1
        e = text.find('\n', pos)
        return text[s:e if e >= 0 else len(text)].strip()[:160]

    def rewrite_literals(self, rel, text):
        out, last, forms = [], 0, set()
        for kind, s, e in names.segments(text):
            for mt in names.LIT.finditer(text, s, e):
                a = int(mt.group(1), 16)
                pos = mt.start()
                if self.platform.allowed(a, rel):
                    self.counts['allowed (platform literal in Platform.lean, or no address)'] += 1
                    continue
                if kind == 'guard':
                    self.counts['#guard_msgs expected output (unchanged)'] += 1
                    continue
                why, width = None, None
                if kind == 'string':
                    why = 'in a string'
                elif kind == 'code' and text.startswith('#', mt.end()):
                    w = names.BITVEC_WIDTH.match(text, mt.end())
                    if w:
                        width = w
                    else:
                        why = 'bit-vector literal 0x…#<term>'
                nm = None if why else self.name_of(a, rel)
                if nm is None:
                    why = why or 'nothing names it'
                    self.unclassified.append((rel, self.line_of(text, pos), mt.group(0), why,
                                              self.context(text, pos)))
                    continue
                how, name, off = nm
                end = width.end() if width else mt.end()
                if kind == 'code':
                    after = text[end:e]
                    plus = after.lstrip(' ').startswith('+')
                    form = f'{FORM[how]} {names.lean_ident(name)}'
                    if off or (plus and not width):
                        form += f' + {off:#x}'
                    if width:
                        # `0x…#w` is notation for `BitVec.ofNat w 0x…`
                        form = f'(BitVec.ofNat {width.group(1)} ({form}))'
                    elif after.startswith('.'):
                        form = f'({form})'
                    rule = f'code: {RULE[how]}'
                    forms.add('names')
                    if how == 'plat':
                        forms.add('platform')
                else:
                    form = f'{name}+{off:#x}'
                    rule = f'comment: {RULE[how]}'
                self.counts[rule] += 1
                out.append(text[last:pos])
                out.append(form)
                last = end
                self.samples.append((rel, self.line_of(text, pos), text[pos:end], form, rule))
        out.append(text[last:])
        return ''.join(out), forms

    def rename_items(self, rel, text):
        def sub(mt):
            pc = int(mt.group(2), 16)
            f = self.res.function(pc)
            if f is None:
                self.unrenamed.append((rel, self.line_of(text, mt.start()), mt.group(0)))
                return mt.group(0)
            self.items_renamed[mt.group(1)] += 1
            return f'{mt.group(1)}_{pc - f["entry"]:x}'
        return names.ITEM_OLD.sub(sub, text)

    def add_import(self, text, line):
        """`text` with `line` after its last leading import (unless present); (text, added)."""
        lines = text.split('\n')
        if line in lines:
            return text, False
        last = -1
        for i, ln in enumerate(lines):
            if ln.startswith('import '):
                last = i
            elif ln.strip() and last >= 0:
                break
        lines.insert(last + 1, line)
        return '\n'.join(lines), True

    def file(self, path):
        rel = os.path.relpath(path, self.package).replace(os.sep, '/')
        with open(path, encoding='utf-8') as f:
            text = f.read()
        new = text
        if names.is_hand_written(rel, text):
            new, forms = self.rewrite_literals(rel, new)
            for k in sorted(forms):
                line = PLATFORM_IMPORT if k == 'platform' else \
                    f'import {gen.addr_module(rel, self.addr_mods)}'
                new, added = self.add_import(new, line)
                self.counts[f'imports added: {line}'] += added
        new = self.rename_items(rel, new)
        return rel, text, new

    # ---- renames

    def renames(self):
        out = {}
        for st in self.status['functions']:
            entry = st['entry']
            for c in st.get('cuts', []):
                off, alt = c['pc'] - entry, c.get('alt', 0)
                old_c = f'{st["fn"]}.cut_{c["pc"]:x}{names.alt_sfx(alt)}'
                out[old_c] = f'{st["fn"]}.{names.cut_name(off, alt)}'
                for lf in c.get('leaves', []):
                    old_l = f'{st["fn"]}.leaf_{c["pc"]:x}{names.alt_sfx(alt)}_{lf["i"]}'
                    out[old_l] = f'{st["fn"]}.{names.leaf_name(off, lf["i"], alt)}'
        return out

    # ---- report

    def report(self, changed):
        L = ['# `zmap relocate` report (programme plan S31 step 4)', '',
             f'Files changed: {len(changed)}.', '', '## Literals by rule', '']
        for k, v in sorted(self.counts.items()):
            L.append(f'- {k}: {v}')
        L.append(f'- unclassified (unchanged): {len(self.unclassified)}')
        L += ['', '## Item names renamed', '']
        L += [f'- {k}_<pc>: {v}' for k, v in sorted(self.items_renamed.items())]
        L.append(f'- left (pc in no function): {len(self.unrenamed)}')
        for rel, line, s in self.unrenamed:
            L.append(f'  - {rel}:{line}: {s}')
        L += ['', f'## Namespaces registered ({len(self.new_registrations)})', '']
        L += [f'- `{k}` -> `{v}`' for k, v in sorted(self.new_registrations.items())]
        L += ['', f'## Unclassified literals ({len(self.unclassified)})', '']
        by_why = collections.Counter(u[3] for u in self.unclassified)
        L += [f'- {k}: {v}' for k, v in sorted(by_why.items())]
        L.append('')
        for rel, line, lit, why, ctx in self.unclassified:
            L.append(f'- {rel}:{line}: `{lit}` ({why}): `{ctx}`')
        L += ['', '## Sample of 30 rewrites', '']
        step = max(1, len(self.samples) // 30)
        for rel, line, before, after, rule in self.samples[::step][:30]:
            L.append(f'- {rel}:{line}: `{before}` -> `{after}` ({rule})')
        return '\n'.join(L) + '\n'


def run(package, write=False, report_path=None):
    m = names.load_map(package)
    if 'data' not in m:
        raise SystemExit('zmap relocate: map/map.json has no data names; run make -C tools/zmap map')
    with open(os.path.join(package, 'map', 'status.json')) as f:
        status = json.load(f)
    r = Run(package, m, status)
    changed = []
    for path in names.tree_files(package):
        rel, old, new = r.file(path)
        if new != old:
            changed.append((path, new))
    text = r.report(changed)
    if write:
        for path, new in changed:
            with open(path, 'w', encoding='utf-8') as f:
                f.write(new)
        reg = dict(names.load_registered())
        reg.update(r.new_registrations)
        with open(names.NAMESPACES, 'w') as f:
            json.dump({'comment': 'Namespaces of functions without a plan, registered by zmap '
                                  'relocate (programme plan S31 step 4): ELF symbol -> namespace '
                                  'for addr%. Read by zmap merge and zmap gen.',
                       'namespaces': dict(sorted(reg.items()))}, f, indent=1)
            f.write('\n')
        with open(os.path.join(package, 'map', 'renames.json'), 'w') as f:
            json.dump({'comment': 'Old item name -> new (programme plan S31 step 3): the pc in an '
                                  'item name became its offset from the plan\'s entry. Ledger '
                                  'history resolves through this table (zmap names resolve).',
                       'items': r.renames()}, f, indent=1)
            f.write('\n')
        gen.write_all(package, image=False)
        report_path = report_path or os.path.join(package, 'map', 'relocate.md')
    if report_path:
        with open(report_path, 'w') as f:
            f.write(text)
    return r, changed, text


def register(sub, package):
    p = sub.add_parser('relocate', help='rewrite address literals and item names (plan S31 '
                                        'step 4); without --write only the report')
    p.add_argument('--write', action='store_true')
    p.add_argument('--report', help='report path (default with --write: map/relocate.md)')

    def go(a):
        r, changed, _ = run(package, a.write, a.report)
        n = sum(v for k, v in r.counts.items() if k.startswith(('code:', 'comment:')))
        print(f'zmap relocate: {len(changed)} files, {n} literals '
              f'({len(r.unclassified)} unclassified), '
              f'{sum(r.items_renamed.values())} item names'
              + (' -> written' if a.write else ' (dry run)'))
    p.set_defaults(func=go)
