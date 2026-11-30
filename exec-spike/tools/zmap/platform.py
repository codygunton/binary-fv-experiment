"""Platform guard (programme plan S30.5 step 7), part of `zmap check` and `zmap platform`.

Evidence, in the plan's order of authority: the ELF's symbol `_init_stack_top`, and the constants
of the pinned ZisK (`core/src/mem.rs`, and `CAUSE_EXIT` of the transpiler) read with `git show
<pin>:<file>` from the pinned checkout, the pin being `sources.zisk.commit` of `build-recipe.json`.
Rust constant expressions (`RAM_ADDR + STACK_SIZE`, `1 << 20`, …) are evaluated in file order.

Checks:

* the ELF's `_init_stack_top` is ZisK's stack top `RAM_ADDR + STACK_SIZE`;
* every `def NAME : T := <literal>` of `ZesuExec/Platform.lean` equals its pinned source: an ELF
  symbol (`ELF_SYMS`), an expression over the pinned constants (`ALIASES`), or the pinned constant
  whose name is NAME in upper snake case (`extraParamsAddr` → `EXTRA_PARAMS_ADDR`); a name with no
  source, a right-hand side that is not a literal, or a missing `REQUIRED` fact fails;
* every stored snapshot set was taken on the pinned layout: an emulator snapshot
  (`zesu-emusnap/1`) names a `ziskemu` whose sha256 `emulators.json` records as built from the pin;
  a Unicorn snapshot (`zesu-snap/1`) staged the `memcpy` count at the pinned `EXTRA_PARAMS_ADDR`.
* `map/platform.json` (written by `--emit`; `tools/snap.py` and `tools/svc_test.py` read their
  platform addresses from it) holds exactly the `Platform.lean` constants.

Strictness: a missing `Platform.lean` and snapshot sets not taken on the pinned layout are the
state S30.5 steps 2 to 5 repaired, so outside `--strict` they are warnings. `zmap check` runs with
`STRICT_IN_CHECK` (true since S30.5b). Everything else always fails.
"""
import ast
import json
import os
import re
import subprocess

ZISK_REPO = '/home/cody/zesislar/_build/stock-zisk/sources/zisk'
RECIPE = '/home/cody/zesislar/build/stock-zisk/build-recipe.json'
ELF = '/home/cody/zesislar/build/stock-zisk/zesu-zisk.elf'
PIN_FILES = ('core/src/mem.rs', 'transpilers/riscv/src/riscv2zisk_context.rs')
REGISTRY = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'emulators.json')
STRICT_IN_CHECK = True
EMITTED = os.path.join('map', 'platform.json')

# Lean names whose pinned source is an ELF symbol.
ELF_SYMS = {'initStackTop': '_init_stack_top', 'stackTop': '_init_stack_top'}
# Lean names whose pinned source is an expression over the pinned constants.
ALIASES = {
    'ramLo': 'RAM_ADDR', 'ramHi': 'RAM_ADDR + RAM_SIZE',
    'inputLo': 'INPUT_ADDR', 'inputHi': 'INPUT_ADDR + MAX_INPUT_SIZE',
    'romLo': 'ROM_ADDR', 'romHi': 'ROM_ADDR + ROM_SIZE',
    'outputHi': 'OUTPUT_ADDR + OUTPUT_MAX_SIZE',
    'extraParams': 'EXTRA_PARAMS_ADDR', 'archId': 'ARCH_ID_ZISK',
    'marchid': 'ARCH_ID_CSR', 'marchidAddr': 'ARCH_ID_CSR_ADDR',
}
# Facts the model relies on today; `Platform.lean` must define a constant for each (source
# expression or ELF symbol), under any name that resolves to it.
REQUIRED = ('RAM_ADDR', 'RAM_ADDR + RAM_SIZE', 'INPUT_ADDR', 'SYS_ADDR', 'OUTPUT_ADDR', 'CSR_ADDR',
            'EXTRA_PARAMS_ADDR', 'ARCH_ID_ZISK', 'CAUSE_EXIT', 'elf:_init_stack_top')

RUST_CONST = re.compile(r'^[ \t]*(?:pub(?:\([^)]*\))?\s+)?const\s+([A-Z][A-Z0-9_]*)\s*:\s*u64\s*='
                        r'\s*([^;]+);', re.M)
LEAN_DEF = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
                      r"(?:def|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)\s*:\s*[^:=]+?:=\s*(.*?)\s*"
                      r"(?:--.*)?$")
LITERAL = re.compile(r'0x[0-9a-fA-F_]+|[0-9][0-9_]*')
OPS = {ast.Add: lambda a, b: a + b, ast.Sub: lambda a, b: a - b, ast.Mult: lambda a, b: a * b,
       ast.LShift: lambda a, b: a << b, ast.RShift: lambda a, b: a >> b,
       ast.BitOr: lambda a, b: a | b, ast.BitAnd: lambda a, b: a & b,
       ast.BitXor: lambda a, b: a ^ b, ast.FloorDiv: lambda a, b: a // b}


def evaluate(expr, env):
    """The value of a Rust integer constant expression over `env` ({name: int})."""
    expr = re.sub(r'//[^\n]*', '', expr)
    expr = re.sub(r'\bas\s+u(?:64|32|16|8|size)\b', '', expr).strip()

    def go(n):
        if isinstance(n, ast.Expression):
            return go(n.body)
        if isinstance(n, ast.Constant) and type(n.value) is int:
            return n.value
        if isinstance(n, ast.Name):
            if n.id not in env:
                raise KeyError(n.id)
            return env[n.id]
        if isinstance(n, ast.BinOp) and type(n.op) in OPS:
            return OPS[type(n.op)](go(n.left), go(n.right))
        raise ValueError(f'unsupported expression {expr!r}')
    return go(ast.parse(expr, mode='eval'))


def rust_consts(text, fname, env=None, where=None):
    """Add the `u64` constants of one Rust file to `env` ({name: value}) and `where` ({name:
    'file:line'}), in file order; constants whose expression names an unknown constant are
    skipped. The first definition of a name wins."""
    env = {} if env is None else env
    where = {} if where is None else where
    for m in RUST_CONST.finditer(text):
        name = m.group(1)
        if name in env:
            continue
        try:
            env[name] = evaluate(m.group(2), env)
        except (KeyError, ValueError, SyntaxError):
            continue
        where[name] = f'{fname}:{text.count(chr(10), 0, m.start(1)) + 1}'
    return env, where


def lean_consts(text):
    """[(name, value or None when not a literal, line)] of the `def NAME : T := …` lines."""
    out = []
    for i, line in enumerate(text.splitlines(), 1):
        m = LEAN_DEF.match(line)
        if m:
            rhs = m.group(2)
            val = int(rhs.replace('_', ''), 0) if LITERAL.fullmatch(rhs) else None
            out.append((m.group(1), val, i))
    return out


def snake(name):
    return re.sub(r'(?<=[a-z0-9])(?=[A-Z])', '_', name).upper()


class Pin:
    """The evidence: ZisK pin commit, its constants with their source lines, the ELF's symbols."""

    def __init__(self, commit, consts, where, elf_syms):
        self.commit, self.consts, self.where, self.elf_syms = commit, consts, where, elf_syms

    def source(self, lean_name):
        """(key, expression or 'elf:<symbol>') of a Lean constant name, or None."""
        if lean_name in ELF_SYMS:
            return 'elf:' + ELF_SYMS[lean_name]
        if lean_name in ALIASES:
            return ALIASES[lean_name]
        s = snake(lean_name)
        return s if s in self.consts else None

    def value(self, src):
        if src.startswith('elf:'):
            return self.elf_syms[src[4:]]
        return evaluate(src, self.consts)

    def cite(self, src):
        if src.startswith('elf:'):
            return f'ELF symbol {src[4:]}'
        names = re.findall(r'[A-Z][A-Z0-9_]*', src)
        return src + ' (' + ', '.join(f'{n} {self.where.get(n, "?")}' for n in names) + ')'


def load_pin(recipe=RECIPE, repo=ZISK_REPO, elf=ELF):
    from . import elfread
    with open(recipe) as f:
        commit = json.load(f)['sources']['zisk']['commit']
    env, where = {}, {}
    for rel in PIN_FILES:
        text = subprocess.run(['git', '-C', repo, 'show', f'{commit}:{rel}'], check=True,
                              capture_output=True, text=True).stdout
        rust_consts(text, rel, env, where)
    syms = {s: elfread.symbol_value(elf, s) for s in sorted(set(ELF_SYMS.values()))}
    return Pin(commit, env, where, syms)


def snapshot_sets(snap_root):
    """{set directory: [(file, header)]} of every stored snapshot."""
    out = {}
    for dirpath, _, files in os.walk(snap_root):
        for name in sorted(f for f in files if f.endswith('.json')):
            with open(os.path.join(dirpath, name)) as fh:
                out.setdefault(dirpath, []).append((name, json.load(fh)))
    return out


def stale_snapshots(pin, snap_root, registry):
    """One line per stored snapshot set not taken on the pinned layout."""
    emus = registry['emulators']
    scratch = pin.consts['EXTRA_PARAMS_ADDR']
    out = []
    for d, snaps in sorted(snapshot_sets(snap_root).items()):
        rel = os.path.relpath(d, os.path.dirname(os.path.dirname(snap_root)))
        bad = {}
        for name, s in snaps:
            if s.get('schema') == 'zesu-emusnap/1':
                e = emus.get(s.get('ziskemu_sha256'))
                if e is None:
                    why = f'emulator {s.get("ziskemu")} (sha256 {s.get("ziskemu_sha256")}) is not ' \
                          f'in tools/zmap/emulators.json'
                elif e['commit'] != pin.commit:
                    why = f'emulator {s.get("ziskemu")} is built from ZisK {e["commit"][:9]}, ' \
                          f'not the pin {pin.commit[:9]}'
                else:
                    continue
            elif s.get('schema') == 'zesu-snap/1':
                if s.get('zisk_scratch') == scratch:
                    continue
                z = s.get('zisk_scratch')
                why = f'memcpy staging word {hex(z) if isinstance(z, int) else z} is not the ' \
                      f'pinned EXTRA_PARAMS_ADDR {scratch:#x} ({pin.where["EXTRA_PARAMS_ADDR"]})'
            else:
                continue
            bad.setdefault(why, []).append(name)
        for why, names in bad.items():
            out.append(f'snapshot set {rel} ({len(names)} of {len(snaps)} files): {why}')
    return out


def findings(package, strict=False, pin=None, registry=None, check_emitted=True):
    """(failures, warnings, rows) of the platform guard; rows are (Lean name, Lean value, source,
    pinned value, agree) for each `Platform.lean` constant. `check_emitted`: compare
    `map/platform.json`, when the package has one, with the rows."""
    pin = pin or load_pin()
    if registry is None:
        with open(REGISTRY) as f:
            registry = json.load(f)
    fails, warns, rows = [], [], []
    soft = fails if strict else warns
    top = pin.elf_syms.get('_init_stack_top')
    want = evaluate('RAM_ADDR + STACK_SIZE', pin.consts)
    if top != want:
        fails.append(f'ELF _init_stack_top = {top:#x} is not ZisK\'s stack top RAM_ADDR + STACK_SIZE '
                     f'= {want:#x} ({pin.cite("RAM_ADDR + STACK_SIZE")})')
    path = os.path.join(package, 'ZesuExec', 'Platform.lean')
    if not os.path.exists(path):
        soft.append('Platform.lean missing: ZesuExec/Platform.lean (plan S30.5 step 2)')
    else:
        with open(path) as f:
            defs = lean_consts(f.read())
        seen = set()
        for name, val, line in defs:
            src = pin.source(name)
            at = f'ZesuExec/Platform.lean:{line} {name}'
            if src is None:
                fails.append(f'{at}: no pinned source (an ELF symbol in ELF_SYMS, an expression in '
                             f'ALIASES, or a constant {snake(name)} of the pinned ZisK)')
                continue
            seen.add(src)
            if val is None:
                fails.append(f'{at}: right-hand side is not a numeric literal')
                continue
            pv = pin.value(src)
            rows.append((name, val, pin.cite(src), pv, val == pv))
            if val != pv:
                fails.append(f'{at} = {val:#x} differs from the pin: {pin.cite(src)} = {pv:#x}')
        for r in REQUIRED:
            if r not in seen:
                fails.append(f'ZesuExec/Platform.lean defines no constant for {r}')
    emitted = os.path.join(package, EMITTED)
    if check_emitted and rows and os.path.exists(emitted):
        with open(emitted) as f:
            got = json.load(f)
        if got != {n: v for n, v, _, _, _ in rows}:
            fails.append(f'{EMITTED} differs from ZesuExec/Platform.lean: run `zmap platform --emit '
                         f'{EMITTED}` (tools/snap.py and tools/svc_test.py read it)')
    soft += stale_snapshots(pin, os.path.join(package, 'test', 'snapshots'), registry)
    return fails, warns, rows


def register(sub, package):
    import sys
    pl = sub.add_parser('platform', help='platform guard (plan S30.5 step 7): pinned ZisK and ELF '
                                         'against ZesuExec/Platform.lean and the snapshot headers')
    pl.add_argument('--strict', action='store_true',
                    help='a missing Platform.lean and snapshot sets not taken on the pinned layout '
                         'fail instead of warning')
    pl.add_argument('--recipe', default=RECIPE)
    pl.add_argument('--zisk', default=ZISK_REPO, help='checkout holding the pinned commit')
    pl.add_argument('--elf', default=ELF)
    pl.add_argument('--emit', help='write the Platform.lean constants as JSON {name: value} '
                                   '(after the guard passes)')

    def go(a):
        pin = load_pin(a.recipe, a.zisk, a.elf)
        fails, warns, rows = findings(package, a.strict, pin, check_emitted=not a.emit)
        for name, val, src, pv, ok in rows:
            print(f'{name:16} {val:#012x}  {"agree " if ok else "DIFFER"}  {src} = {pv:#x}')
        for w in warns:
            print('WARN ' + w)
        for x in fails:
            print('FAIL ' + x)
        if fails:
            sys.exit(1)
        if a.emit:
            with open(a.emit, 'w') as f:
                json.dump({n: v for n, v, _, _, _ in rows}, f, indent=1)
                f.write('\n')
        print(f'zmap platform: pass ({len(rows)} constants, {len(warns)} warnings; ZisK pin '
              f'{pin.commit[:9]})')
    pl.set_defaults(func=go)
