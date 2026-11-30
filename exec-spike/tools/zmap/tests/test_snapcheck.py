"""Snapshot drift check (programme plan S30.2 step 4): which snapshot is regenerated, with which
command, and the failures for missing sets and provenance."""
import json
import os
import sys
import tempfile
import unittest

TOOLS = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, TOOLS)

from zmap import snapcheck  # noqa: E402

HEAD = {'snap_py_blob': 'b' * 40, 'runner': '/r/run.py', 'runner_sha256': 'c' * 64,
        'unicorn': '2.1.4', 'zisk_scratch': 0xa0000f00, 'inputs': 'tools/snap_inputs/merge.json'}
EMU = {'svc_test_blob': 'd' * 40, 'ziskemu': '/z/ziskemu', 'ziskemu_sha256': 'e' * 64,
       'elf_sha256': 'f' * 64, 'seed': '14'}


def put(path, obj):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w') as f:
        json.dump(obj, f)


def fn(i, name, state='closed+sail', snap='T.post_snapshot'):
    return {'id': i, 'name': name, 'state': state, 'snapshot': snap}


class SnapCheck(unittest.TestCase):
    def test_plan(self):
        with tempfile.TemporaryDirectory() as pkg:
            sd = os.path.join(pkg, 'test', 'snapshots')
            for inp, n in (('big', 900), ('small', 4)):
                put(os.path.join(sd, 'M1', f'{inp}.json'),
                    {'schema': 'zesu-snap/1', 'fn': 'M1', 'symbol': 'sort.m', **HEAD,
                     'input': inp, 'unicorn_insns': n})
            put(os.path.join(sd, 'R1', 'a.json'),
                {'schema': 'zesu-snap/1', 'fn': 'R1', 'symbol': 'mem.r', 'input': 'a',
                 'unicorn_insns': 1})
            for case in (0, 1):
                put(os.path.join(sd, 'emu', 'fn-memset', f'{case}.json'),
                    {'schema': 'zesu-emusnap/1', 'fn': 'f_3', 'check': 'fn-memset', 'case': case,
                     **EMU})
            m = {'functions': [fn('f_1', 'sort.m'), fn('f_2', 'mem.r'), fn('f_3', 'memset'),
                               fn('f_4', 'other'), fn('f_5', 'open', state='in-proof'),
                               fn('f_6', 'nosnap', snap=None)]}
            jobs, fails = snapcheck.plan(pkg, m)
            self.assertEqual(len(fails), 2)
            self.assertIn('f_2 mem.r', fails[0])
            self.assertIn('snap_py_blob', fails[0])
            self.assertIn('f_4 other', fails[1])
            self.assertIn('no snapshot set', fails[1])
            (l1, s1, c1, r1, _), (l3, s3, c3, r3, _) = jobs
            self.assertTrue(s1.endswith(os.path.join('M1', 'small.json')))
            self.assertEqual(c1[2:], ['--runner', '/r/run.py', '--elf', snapcheck.ELF, '--fn', 'M1',
                                      '--inputs', os.path.join(pkg, 'tools/snap_inputs/merge.json'),
                                      '--input', 'small'])
            self.assertEqual(r1, os.path.join('M1', 'small.json'))
            self.assertTrue(s3.endswith(os.path.join('fn-memset', '0.json')))
            self.assertEqual(c3[2:], ['--snap-n', '1', '--check', 'fn-memset', '--ziskemu',
                                      '/z/ziskemu', '--seed', '14'])
            self.assertEqual(r3, os.path.join('fn-memset', '0.json'))


if __name__ == '__main__':
    unittest.main()
