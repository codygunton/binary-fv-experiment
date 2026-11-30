"""Read the ELF through the LLVM tools: symbols, sections, disassembly, section bytes."""
import hashlib
import os
import re
import subprocess
import tempfile

LLVM = '/usr/bin'

INSN = re.compile(r'^\s*([0-9a-f]+):\s+([0-9a-f]+)\s+(\S+)(?:\s+(.*?))?\s*$')
COMMENT = re.compile(r'\s*<[^>]*>\s*$')


def tool(name, *args):
    return subprocess.run([os.path.join(LLVM, name), *args], check=True,
                          capture_output=True, text=True).stdout


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def sections(elf):
    """name -> (addr, size) of every section with an address."""
    out = {}
    for line in tool('llvm-readelf', '-SW', elf).splitlines():
        m = re.match(r'\s*\[\s*\d+\]\s+(\S+)\s+\S+\s+([0-9a-f]{16})\s+[0-9a-f]+\s+([0-9a-f]+)', line)
        if m:
            out[m.group(1)] = (int(m.group(2), 16), int(m.group(3), 16))
    return out


def symbol_fields(line):
    """The fields of one `llvm-readelf -sW` line; the name (the eighth) keeps its spaces
    (`hash_map.HashMap(struct { [20]u8, u256 },…).put`)."""
    return line.rstrip().split(None, 7)


def func_symbols(elf):
    """[(entry, size, name)] for every FUNC symbol with nonzero size."""
    out = []
    for line in tool('llvm-readelf', '-sW', elf).splitlines():
        parts = symbol_fields(line)
        if len(parts) >= 8 and parts[3] == 'FUNC':
            size = int(parts[2], 0)
            if size:
                out.append((int(parts[1], 16), size, parts[7]))
    return out


def symbol_value(elf, name):
    for line in tool('llvm-readelf', '-sW', elf).splitlines():
        parts = symbol_fields(line)
        if len(parts) >= 8 and parts[7] == name:
            return int(parts[1], 16)
    raise KeyError(name)


PAIRS = (('_start', '_end'), ('_bottom', '_top'))


def data_symbols(elf):
    """The data names of the ELF (programme plan S31 step 2), sorted by address, each
    `{name, addr, size, kind}`: `object` for an OBJECT symbol with nonzero size; `marker` for a
    defined global NOTYPE symbol (a linker symbol), its size the distance to its partner when it
    starts a pair `X_start`/`X_end` or `X_bottom`/`X_top`, else 0; `section` for a section with an
    address."""
    out, markers = [], {}
    for line in tool('llvm-readelf', '-sW', elf).splitlines():
        parts = symbol_fields(line)
        if len(parts) < 8 or not parts[0][:-1].isdigit() or parts[6] == 'UND':
            continue
        addr, size, typ, bind, name = int(parts[1], 16), int(parts[2], 0), parts[3], parts[4], parts[7]
        if typ == 'OBJECT' and size:
            out.append({'name': name, 'addr': addr, 'size': size, 'kind': 'object'})
        elif typ == 'NOTYPE' and bind == 'GLOBAL':
            markers[name] = addr
    for name, addr in markers.items():
        size = 0
        for a, b in PAIRS:
            if name.endswith(a) and name[:-len(a)] + b in markers:
                size = max(0, markers[name[:-len(a)] + b] - addr)
        out.append({'name': name, 'addr': addr, 'size': size, 'kind': 'marker'})
    for name, (addr, size) in sections(elf).items():
        if addr:
            out.append({'name': name, 'addr': addr, 'size': size, 'kind': 'section'})
    return sorted(out, key=lambda d: (d['addr'], d['kind'], d['name']))


def section_bytes(elf, name):
    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, 'sec.bin')
        tool('llvm-objcopy', '-O', 'binary', f'--only-section={name}', elf, out)
        with open(out, 'rb') as f:
            return f.read()


class Insn:
    __slots__ = ('pc', 'size', 'mn', 'ops', 'target')

    def __init__(self, pc, size, mn, ops, target):
        self.pc, self.size, self.mn, self.ops, self.target = pc, size, mn, ops, target

    @property
    def next(self):
        return self.pc + self.size

    def __repr__(self):
        return f'{self.pc:x}: {self.mn} {", ".join(self.ops)}'


def parse_insn(line):
    m = INSN.match(line)
    if not m:
        return None
    pc, enc, mn, rest = int(m.group(1), 16), m.group(2), m.group(3), m.group(4) or ''
    rest = COMMENT.sub('', rest)
    ops = [o.strip() for o in rest.split(',')] if rest else []
    target = None
    if mn in BRANCHES or mn in ('jal', 'c.j', 'c.jal'):
        target = int(ops[-1], 16)
    return Insn(pc, len(enc) // 2, mn, ops, target)


BRANCHES = {'beq', 'bne', 'blt', 'bge', 'bltu', 'bgeu', 'c.beqz', 'c.bnez'}


def disassemble(elf):
    """pc -> Insn for every instruction llvm-objdump prints."""
    out = {}
    for line in tool('llvm-objdump', '-d', '-M', 'no-aliases', elf).splitlines():
        insn = parse_insn(line)
        if insn is not None:
            out[insn.pc] = insn
    return out
