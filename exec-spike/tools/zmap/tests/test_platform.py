"""Platform guard (programme plan S30.5 step 7): Rust constant evaluation, `Platform.lean`
parsing, the comparison, and the snapshot-header checks; one test against the real pin and ELF."""
import json
import os
import sys
import tempfile
import unittest

TOOLS = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, TOOLS)

from zmap import platform  # noqa: E402

MEM_RS = """
/// Fist input data memory address
pub const INPUT_ADDR: u64 = 0x4000_0000;
pub const MAX_INPUT_SIZE: u64 = 0x4000_0000; // 128M,
pub const RAM_ADDR: u64 = 0xa0000000;
pub const RAM_SIZE: u64 = 0x20000000; // 512M
pub const STACK_SIZE: u64 = 0x400000; // 4MB
pub const SYS_ADDR: u64 = RAM_ADDR + STACK_SIZE;
pub const SYS_SIZE: u64 = 0x10000;
pub const OUTPUT_ADDR: u64 = SYS_ADDR + SYS_SIZE;
pub const ROM_ENTRY_SIZE: u64 = 1 << 20;
pub const MAX_ZISK_OS_ROM_ADDR: u64 = 0x10000000 - 1;
pub const ARCH_ID_ZISK: u64 = 0xFFFEEEE;
pub const EXTRA_PARAMS_ADDR: u64 = SYS_ADDR + 0x0F00;
pub const CSR_ADDR: u64 = SYS_ADDR + 0x8000;
pub const ARCH_ID_CSR: u64 = 0xF12;
pub const ARCH_ID_CSR_ADDR: u64 = CSR_ADDR + (ARCH_ID_CSR * 8);
pub const ELSEWHERE: u64 = OTHER_CRATE + 1;
pub const FIELD: usize = 3;
"""
CTX_RS = "const CAUSE_EXIT: u64 = 93;\n"

GOOD = """/-! Platform constants -/
namespace ZesuExec.Platform
/-- `RAM_ADDR` (`core/src/mem.rs:113`). -/
def ramAddr : Nat := 0xa0000000
def ramHi : Nat := 0xc0000000
def inputAddr : Nat := 0x40000000
def sysAddr : Nat := 0xa0400000
def outputAddr : Nat := 0xa0410000  -- OUTPUT_ADDR
def csrAddr : Nat := 0xa0408000
def extraParams : Nat := 0xa0400f00
def archId : Nat := 0xFFFEEEE
def causeExit : Nat := 93
def stackTop : Nat := 0xa040_0000
theorem sysAddr_eq : sysAddr = 0xa0400000 := rfl
def helper (x : Nat) : Nat := x + 1
end ZesuExec.Platform
"""
PIN_COMMIT = 'f' * 40
REG = {'emulators': {'a' * 64: {'commit': PIN_COMMIT, 'patch': None},
                     'b' * 64: {'commit': 'e' * 40, 'patch': None}}}


def pin(top=0xa0400000):
    env, where = platform.rust_consts(MEM_RS, 'core/src/mem.rs')
    platform.rust_consts(CTX_RS, 'ctx.rs', env, where)
    return platform.Pin(PIN_COMMIT, env, where, {'_init_stack_top': top})


def put(path, obj):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w') as f:
        f.write(obj if isinstance(obj, str) else json.dumps(obj))


class Platform(unittest.TestCase):
    def test_rust_consts(self):
        env, where = platform.rust_consts(MEM_RS, 'core/src/mem.rs')
        self.assertEqual(env['SYS_ADDR'], 0xa0400000)
        self.assertEqual(env['OUTPUT_ADDR'], 0xa0410000)
        self.assertEqual(env['ARCH_ID_CSR_ADDR'], 0xa0408000 + 8 * 0xf12)
        self.assertEqual(env['ROM_ENTRY_SIZE'], 1 << 20)
        self.assertEqual(env['MAX_ZISK_OS_ROM_ADDR'], 0x0fffffff)
        self.assertEqual(env['INPUT_ADDR'], 0x40000000)
        self.assertNotIn('ELSEWHERE', env)       # names a constant of another file
        self.assertNotIn('FIELD', env)           # not u64
        self.assertEqual(where['SYS_ADDR'], 'core/src/mem.rs:8')
        self.assertEqual(platform.evaluate('(A as u64) << 2 // c', {'A': 3}), 12)
        with self.assertRaises(ValueError):
            platform.evaluate('f(1)', {})

    def test_lean_consts(self):
        got = {n: (v, ln) for n, v, ln in platform.lean_consts(GOOD + 'def bad : Nat := sysAddr + 1\n')}
        self.assertEqual(got['outputAddr'], (0xa0410000, 8))
        self.assertEqual(got['stackTop'][0], 0xa0400000)
        self.assertIsNone(got['bad'][0])
        self.assertNotIn('helper', got)
        self.assertNotIn('sysAddr_eq', got)
        self.assertEqual(platform.snake('extraParamsAddr'), 'EXTRA_PARAMS_ADDR')

    def test_agree(self):
        with tempfile.TemporaryDirectory() as pkg:
            put(os.path.join(pkg, 'ZesuExec', 'Platform.lean'), GOOD)
            fails, warns, rows = platform.findings(pkg, True, pin(), REG)
            self.assertEqual(fails, [])
            self.assertEqual(warns, [])
            self.assertEqual(len(rows), 10)
            self.assertTrue(all(r[4] for r in rows))
            emitted = os.path.join(pkg, 'map', 'platform.json')
            put(emitted, {n: v for n, v, _, _, _ in rows})
            self.assertEqual(platform.findings(pkg, True, pin(), REG)[0], [])
            put(emitted, {**{n: v for n, v, _, _, _ in rows}, 'outputAddr': 0xa0010000})
            fails = platform.findings(pkg, True, pin(), REG)[0]
            self.assertEqual(len(fails), 1, fails)
            self.assertIn('map/platform.json differs', fails[0])
            self.assertEqual(platform.findings(pkg, True, pin(), REG, check_emitted=False)[0], [])

    def test_differ_unknown_missing(self):
        text = (GOOD.replace('0xa0400f00', '0xa0000f00').replace('def causeExit : Nat := 93\n', '')
                + 'def frobAddr : Nat := 1\ndef ramSize : Nat := ramHi - ramAddr\n')
        with tempfile.TemporaryDirectory() as pkg:
            put(os.path.join(pkg, 'ZesuExec', 'Platform.lean'), text)
            fails, _, _ = platform.findings(pkg, False, pin(), REG)
            self.assertEqual(len(fails), 4, fails)
            self.assertTrue(any('extraParams = 0xa0000f00 differs' in f and 'mem.rs:14' in f
                                for f in fails))
            self.assertTrue(any('frobAddr: no pinned source' in f for f in fails))
            self.assertTrue(any('ramSize: right-hand side is not a numeric literal' in f
                                for f in fails))
            self.assertTrue(any('no constant for CAUSE_EXIT' in f for f in fails))

    def test_missing_file_and_elf(self):
        with tempfile.TemporaryDirectory() as pkg:
            fails, warns, _ = platform.findings(pkg, False, pin(), REG)
            self.assertEqual((fails, len(warns)), ([], 1))
            self.assertIn('Platform.lean missing', warns[0])
            fails, warns, _ = platform.findings(pkg, True, pin(top=0xa0000000), REG)
            self.assertEqual(warns, [])
            self.assertEqual(len(fails), 2)
            self.assertIn('_init_stack_top = 0xa0000000', fails[0])

    def test_snapshots(self):
        with tempfile.TemporaryDirectory() as pkg:
            put(os.path.join(pkg, 'ZesuExec', 'Platform.lean'), GOOD)
            sd = os.path.join(pkg, 'test', 'snapshots')
            emu = {'schema': 'zesu-emusnap/1', 'ziskemu': '/z/emu'}
            put(os.path.join(sd, 'emu', 'fn-a', '0.json'), {**emu, 'ziskemu_sha256': 'a' * 64})
            put(os.path.join(sd, 'emu', 'fn-b', '0.json'), {**emu, 'ziskemu_sha256': 'b' * 64})
            put(os.path.join(sd, 'emu', 'fn-b', '1.json'), {**emu, 'ziskemu_sha256': 'b' * 64})
            put(os.path.join(sd, 'emu', 'fn-c', '0.json'), {**emu, 'ziskemu_sha256': 'c' * 64})
            uni = {'schema': 'zesu-snap/1', 'fn': 'M'}
            put(os.path.join(sd, 'M', 'a.json'), {**uni, 'zisk_scratch': 0xa0400f00})
            put(os.path.join(sd, 'M', 'b.json'), {**uni, 'zisk_scratch': 0xa0000f00})
            fails, warns, _ = platform.findings(pkg, False, pin(), REG)
            self.assertEqual(fails, [])
            self.assertEqual(len(warns), 3, warns)
            self.assertTrue(any('test/snapshots/emu/fn-b (2 of 2 files)' in w and 'eeeeeeeee' in w
                                for w in warns))
            self.assertTrue(any('fn-c' in w and 'not in tools/zmap/emulators.json' in w
                                for w in warns))
            self.assertTrue(any('test/snapshots/M (1 of 2 files)' in w and '0xa0000f00' in w
                                for w in warns))
            fails, warns, _ = platform.findings(pkg, True, pin(), REG)
            self.assertEqual((len(fails), warns), (3, []))

    def test_real_pin(self):
        """The pinned ZisK and the ELF in use agree with each other (S30.5 audit)."""
        if not (os.path.isdir(platform.ZISK_REPO) and os.path.exists(platform.ELF)):
            self.skipTest('pinned ZisK or ELF not present')
        p = platform.load_pin()
        self.assertEqual(p.commit, 'fbbc69bcd2ea9a78d1a438b4a897bc48ff0b00a3')
        self.assertEqual(p.consts['SYS_ADDR'], 0xa0400000)
        self.assertEqual(p.consts['EXTRA_PARAMS_ADDR'], 0xa0400f00)
        self.assertEqual(p.consts['CAUSE_EXIT'], 93)
        self.assertEqual(p.where['SYS_ADDR'], 'core/src/mem.rs:121')
        self.assertEqual(p.elf_syms['_init_stack_top'], 0xa0400000)


if __name__ == '__main__':
    unittest.main()
