"""tools/build.py (programme plan S38.3): thread count, admission ledger, rebuild set and cone,
estimates, Lake log and measurement merging."""
import importlib.util
import json
import os
import subprocess
import tempfile
import threading
import time
import unittest

TOOLS = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
PACKAGE = os.path.dirname(TOOLS)
_spec = importlib.util.spec_from_file_location('build', os.path.join(TOOLS, 'build.py'))
bp = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(bp)


class Threads(unittest.TestCase):
    def test_largest_n_whose_worst_case_fits(self):
        pk = [10.0, 8.0, 4.0, 2.0]          # largest first; LAKE_GIB is added once
        self.assertEqual(bp.threads(pk, bp.LAKE_GIB + 18, 64), 2)
        self.assertEqual(bp.threads(pk, bp.LAKE_GIB + 21.9, 64), 2)
        self.assertEqual(bp.threads(pk, bp.LAKE_GIB + 22, 64), 3)
        self.assertEqual(bp.threads(pk, 1000, 64), 4)   # never more than the modules
        self.assertEqual(bp.threads(pk, 1000, 2), 2)    # nor than the CPUs
        self.assertEqual(bp.threads(pk, 3, 64), 1)      # below the largest module: still 1
        self.assertEqual(bp.threads([], 2, 64), 64)     # nothing to rebuild

    def test_request(self):
        pk = [10.0, 8.0, 4.0, 2.0]
        lo, hi = bp.request(pk, 64)
        self.assertEqual((lo, hi), (bp.LAKE_GIB + 10, bp.LAKE_GIB + 24))
        self.assertEqual(bp.request(pk, 2), (bp.LAKE_GIB + 10, bp.LAKE_GIB + 18))
        self.assertEqual(bp.request(pk, 64, cap=15), (bp.LAKE_GIB + 10, 15))
        self.assertEqual(bp.request(pk, 64, cap=5), (5, 5))
        self.assertEqual(bp.request([], 64), (bp.MIN_GRANT_GIB, bp.MIN_GRANT_GIB))

    def test_unmeasured_modules_get_the_default(self):
        rows = {'A': {'peak_gib': 9.0}, 'B': {}}
        self.assertEqual(bp.peaks(['A', 'B', 'C'], rows),
                         [9.0, bp.DEFAULT_PEAK_GIB, bp.DEFAULT_PEAK_GIB])


def entry(i, state, lo, hi, grant=0.0, since=None):
    return {'id': i, 'state': state, 'min_gib': lo, 'max_gib': hi, 'grant_gib': grant,
            'since': since if since is not None else 0.0}


class Admission(unittest.TestCase):
    def test_grant_is_what_is_free_up_to_the_ask(self):
        me = entry('b', 'waiting', 10, 100, since=1)
        st = {'builds': [entry('a', 'running', 0, 0, grant=120), me]}
        self.assertEqual(bp.grant_of(st, me, 150), 30)
        st['builds'][0]['grant_gib'] = 145
        self.assertIsNone(bp.grant_of(st, me, 150))
        st['builds'][0]['grant_gib'] = 20
        self.assertEqual(bp.grant_of(st, me, 150), 100)

    def test_earlier_waiters_first(self):
        big = entry('big', 'waiting', 60, 60, since=1)
        small = entry('small', 'waiting', 5, 5, since=2)
        st = {'builds': [entry('r', 'running', 0, 0, grant=100), big, small]}
        # 50 free: the earlier 60 GiB build cannot start, and the later one may not take its share
        self.assertIsNone(bp.grant_of(st, big, 150))
        self.assertIsNone(bp.grant_of(st, small, 150))
        st['builds'][0]['grant_gib'] = 80   # 70 free: 60 set aside, 10 left for the small one
        self.assertEqual(bp.grant_of(st, big, 150), 60)
        self.assertEqual(bp.grant_of(st, small, 150), 5)

    def test_a_build_larger_than_the_total_still_runs_alone(self):
        me = entry('x', 'waiting', 200, 200)
        self.assertEqual(bp.grant_of({'builds': [me]}, me, 150), 150)

    def test_ledger_waits_for_memory_and_drops_dead_builds(self):
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, 'buildbudget.json')
            dead = subprocess.Popen(['true'])
            dead.wait()
            with bp.ledger(path) as st:
                st['builds'].append(dict(entry('gone', 'running', 0, 0, grant=10),
                                         pid=dead.pid, start=-1))
            eid, g = bp.acquire(8, 8, 'first', path=path, total=10, poll=0.01, say=lambda s: 0)
            self.assertEqual(g, 8)   # the dead build's 10 GiB were reclaimed
            got = []
            t = threading.Thread(target=lambda: got.append(
                bp.acquire(4, 6, 'second', path=path, total=10, poll=0.01, say=lambda s: 0)))
            t.start()
            time.sleep(0.3)
            self.assertEqual(got, [])  # 2 GiB free, 4 needed: waits
            with open(path) as f:
                self.assertEqual(sorted(e['state'] for e in json.load(f)['builds']),
                                 ['running', 'waiting'])
            bp.release(eid, path=path)
            t.join(5)
            self.assertEqual(got[0][1], 6)
            bp.release(got[0][0], path=path)
            with open(path) as f:
                self.assertEqual(json.load(f)['builds'], [])


LAKEFILE = '''import Lake
open Lake DSL
package toy
lean_lib Dep where srcDir := "dep"
@[default_target] lean_lib Toy where
  moreLeanArgs := #["--tstack=4000000"]
/-- doc -/
@[default_target] lean_lib Extra where roots := #[`Toy.Extra]
lean_exe «toy-exe» where root := `Toy.Main
'''
FILES = {
    'dep/Dep.lean': '',
    'Toy.lean': 'import Toy.C\nimport Toy.D\n',
    'Toy/A.lean': '/- header\ncomment -/\nimport Dep\n-- c\ntheorem a : True := trivial\n'
                  'import Toy.Nope\n',
    'Toy/B.lean': 'import Toy.A\n',
    'Toy/C.lean': 'public import Toy.B\n',
    'Toy/D.lean': 'import Lean\n',
    'Toy/Extra.lean': 'import Toy.A\n',
    'Toy/Main.lean': 'import Toy.D\n',
    'Toy/Sub/E.lean': 'import Toy.B\n',
}


class Graph(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.p = self.tmp.name
        with open(os.path.join(self.p, 'lakefile.lean'), 'w') as f:
            f.write(LAKEFILE)
        for rel, text in FILES.items():
            os.makedirs(os.path.dirname(os.path.join(self.p, rel)), exist_ok=True)
            with open(os.path.join(self.p, rel), 'w') as f:
                f.write(text)
        self.g = bp.Graph(self.p)

    def tearDown(self):
        self.tmp.cleanup()

    def test_lakefile(self):
        t = bp.lakefile(self.p)
        self.assertEqual(t['Dep'], {'kind': 'lean_lib', 'default': False, 'srcDir': 'dep',
                                    'roots': ['Dep']})
        self.assertEqual(t['Extra']['roots'], ['Toy.Extra'])
        self.assertTrue(t['Toy']['default'])
        self.assertEqual(t['toy-exe']['roots'], ['Toy.Main'])

    def test_imports_and_cone(self):
        g = self.g
        self.assertEqual(g.imports['Toy.A'], ['Dep'])   # header only; Lean is not the package's
        self.assertEqual(g.file['Dep'], os.path.join('dep', 'Dep.lean'))
        self.assertIn('Toy.Sub.E', g.file)              # found under the library directory
        self.assertEqual(g.cone(['Toy.A']), {'Toy.A', 'Toy.B', 'Toy.C', 'Toy.Extra', 'Toy.Sub.E',
                                             'Toy'})
        self.assertEqual(g.cone(['Toy.D']), {'Toy.D', 'Toy', 'Toy.Main'})

    def test_targets(self):
        g = self.g
        lake, roots, unknown = g.lake_targets([])
        self.assertEqual((lake, sorted(roots), unknown), ([], ['Toy', 'Toy.Extra'], []))
        lake, roots, _ = g.lake_targets(['Toy/Sub', 'Toy/B.lean', 'toy-exe', '+Toy.D', 'Nope'])
        self.assertEqual(lake, ['+Toy.Sub.E', '+Toy.B', 'toy-exe', '+Toy.D', 'Nope'])
        self.assertEqual(roots, ['Toy.Sub.E', 'Toy.B', 'Toy.Main', 'Toy.D'])
        self.assertEqual(g.lake_targets(['Nope'])[2], ['Nope'])

    def lake(self, mod, art):
        """Do what Lake's build of `mod` leaves on disk: an `.olean` with hash `art` and a
        `.trace` recording the source hash and each import's artifact and transitive hashes."""
        g = self.g
        base = os.path.join(self.p, bp.OLEAN_DIR, *mod.split('.'))
        os.makedirs(os.path.dirname(base), exist_ok=True)
        with open(base + '.olean', 'w') as f:
            f.write(str(art))
        with open(base + '.olean.hash', 'w') as f:
            f.write(f'{art:016x}')
        imps = []
        for i in g.imports[mod]:
            ib = os.path.join(self.p, bp.OLEAN_DIR, *i.split('.'))
            with open(ib + '.olean.hash') as f:
                a = bp.mix(bp.NIL, int(f.read(), 16))
            h = bp.NIL
            for _, lh, ah in bp.trace_inputs(ib + '.trace')[1]:
                h = bp.mix(bp.mix(h, lh), ah)
            imps += [[f'{i} transitive imports (legacy)', f'{h:016x}'],
                     [f'{i}:importAllArts', f'{a:016x}']]
        with open(os.path.join(self.p, g.file[mod]), 'rb') as f:
            src = bp.lake_hash(f.read())
        trace = {'inputs': [[f'{mod}:deps', [['deps', [['imports', imps or '00000000000006bb']]]]],
                            [os.path.join(self.p, g.file[mod]), f'{src:016x}']]}
        with open(base + '.trace', 'w') as f:
            json.dump(trace, f)

    def lake_all(self):
        for k, m in enumerate(['Dep', 'Toy.A', 'Toy.B', 'Toy.C', 'Toy.D', 'Toy', 'Toy.Extra',
                               'Toy.Sub.E', 'Toy.Main']):
            self.lake(m, 100 + k)

    def test_hashes_are_lakes(self):
        # values from a `lake build` of a toy package with Lean 4.29.0
        self.assertEqual(bp.lake_hash(b'theorem a : True := trivial\n'), 0x4bfab6d6e889f1fe)
        self.assertEqual(bp.lake_hash(b'import Toy.A\ntheorem b : True := a\n'),
                         0xcbbd86e5c163c788)
        self.assertEqual(bp.mix(bp.NIL, 0x16316a5421c2e1a0), 0x51422e6ecc90a946)  # importAllArts
        self.assertEqual(bp.mix(bp.mix(bp.NIL, bp.NIL), 0x51422e6ecc90a946),
                         0x2b20fb65434a9e7d)  # transitive imports (legacy)

    def test_rebuild_set(self):
        g = self.g
        self.lake_all()
        mods, closure = bp.rebuild_set(g, ['Toy'])
        self.assertEqual(mods, set())
        self.assertEqual(closure, {'Toy', 'Toy.A', 'Toy.B', 'Toy.C', 'Toy.D', 'Dep'})
        # file times do not matter (a copied `.lake` has them in copy order)
        for m in g.file:
            os.utime(os.path.join(self.p, g.file[m]))
        self.assertEqual(bp.rebuild_set(g, ['Toy'])[0], set())
        # an edited source: it and its importers inside the closure (not Toy.Extra, Toy.Sub.E)
        a = os.path.join(self.p, 'Toy', 'A.lean')
        with open(a, 'a') as f:
            f.write('-- edit\n')
        self.assertEqual(bp.rebuild_set(g, ['Toy'])[0], {'Toy.A', 'Toy.B', 'Toy.C', 'Toy'})
        # a targeted build of Toy.A alone: its importers are stale though their sources are not
        self.lake('Toy.A', 200)
        self.assertEqual(bp.rebuild_set(g, ['Toy'])[0], {'Toy.B', 'Toy.C', 'Toy'})
        self.assertEqual(bp.rebuild_set(g, ['Toy.Extra'])[0], {'Toy.Extra'})
        self.lake_all()
        # early cutoff: Toy.A rebuilt to the same .olean leaves its importers up to date
        self.lake('Toy.A', 101)
        self.assertEqual(bp.rebuild_set(g, ['Toy'])[0], set())
        # a changed .olean two levels down reaches Toy.B through the transitive-imports hash
        self.lake('Dep', 300)
        self.lake('Toy.A', 101)
        self.assertEqual(bp.rebuild_set(g, ['Toy'])[0], {'Toy.B', 'Toy.C', 'Toy'})
        self.lake_all()
        # a missing .olean
        os.remove(os.path.join(self.p, bp.OLEAN_DIR, 'Toy', 'D.olean'))
        self.assertEqual(bp.rebuild_set(g, ['Toy'])[0], {'Toy.D', 'Toy'})

    def test_memory_killed(self):
        class S:
            oom_kills = 0
        for rc in (-9, 137, -15, 143):
            self.assertTrue(bp.memory_killed(rc, '', S), rc)
        self.assertFalse(bp.memory_killed(1, 'error: ZesuExec/X.lean:1:0: unknown', S))
        self.assertTrue(bp.memory_killed(1, "error: 'lean' exited with code 137", S))
        S.oom_kills = 1
        self.assertTrue(bp.memory_killed(1, '', S))

    def test_estimate(self):
        g = self.g
        rows = {'Toy.A': {'wall_s': 10}, 'Toy.B': {'wall_s': 20}, 'Toy.C': {'wall_s': 5},
                'Toy.Extra': {'wall_s': 30}, 'Toy.Sub.E': {'wall_s': 30}, 'Toy': {'wall_s': 1}}
        mods = g.cone(['Toy.A'])
        # critical path A, B, E = 60 s; one at a time, the sum 96 s
        self.assertEqual(bp.estimate(g, mods, rows, 64), (60.0, 60.0))
        self.assertEqual(bp.estimate(g, mods, rows, 1), (96.0, 60.0))
        # two at a time: A; B and Extra; C and E (E ends at 60); Toy after C at 36
        self.assertEqual(bp.estimate(g, mods, rows, 2), (60.0, 60.0))
        self.assertEqual(bp.estimate(g, set(), rows, 4), (0.0, 0.0))


class Measure(unittest.TestCase):
    def test_lake_log(self):
        text = ('[0.46] ✔ [2/9] Built ZesuExec.Platform (145ms)\n'
                '⚠ [3/9] Built ZesuExec.A (12s)\n'
                '✔ [4/9] Built ZesuExec.B\n'
                '⚠ [5/9] Replayed ZesuExec.C\n'
                'ℹ [6/9] Built ZesuExec.E (7.5s)\n'
                '✖ [7/9] Building ZesuExec.D (3.5s)\n'
                'error: ZesuExec/D.lean:3:0: unknown\n')
        built, failed = bp.lake_log(text)
        self.assertEqual(built, {'ZesuExec.Platform': 0.145, 'ZesuExec.A': 12.0,
                                 'ZesuExec.B': None, 'ZesuExec.E': 7.5})
        self.assertEqual(failed, {'ZesuExec.D'})

    def test_merge(self):
        class G:
            file = {'M.A': 'M/A.lean', 'M.B': 'M/B.lean', 'M.C': 'M/C.lean', 'M.D': 'M/D.lean'}
        b = {'modules': [{'module': 'M.A', 'peak_gib': 9.0, 'cpu_s': 50, 'wall_s': 40},
                         {'module': 'M.C', 'peak_gib': 3.0, 'cpu_s': 7, 'wall_s': 6},
                         {'module': 'M.D', 'peak_gib': 2.0, 'ok': True}]}
        files = {'M/A.lean': {'peak_gib': 4.0, 'cpu_s': 20.0, 'seen_s': 15.0},
                 'M/D.lean': {'peak_gib': 5.0, 'cpu_s': 1.0, 'seen_s': 1.0}}
        bp.merge_measurements(b, G, {'M.A': 16.0, 'M.B': 0.2, 'X.Y': 1.0}, {'M.D'}, files,
                              'abc', 8)
        rows = bp.by_module(b)
        self.assertEqual(sorted(rows), ['M.A', 'M.B', 'M.C', 'M.D'])
        self.assertEqual({k: rows['M.A'][k] for k in ('wall_s', 'cpu_s', 'peak_gib', 'threads')},
                         {'wall_s': 16.0, 'cpu_s': 20.0, 'peak_gib': 4.0, 'threads': 8})
        self.assertEqual(rows['M.B']['wall_s'], 0.2)
        self.assertNotIn('peak_gib', rows['M.B'])     # too short to sample: no invented peak
        self.assertEqual(rows['M.C']['peak_gib'], 3.0)  # not rebuilt: untouched
        self.assertEqual((rows['M.D']['ok'], rows['M.D']['peak_gib']), (False, 5.0))

    def test_seed(self):
        rows = [{'module': 'A', 'file': 'A.lean', 'alone_rc': 0, 'alone_wall_s': 3.0,
                 'alone_user_s': 2.0, 'alone_sys_s': 0.5, 'alone_maxrss_gib': 1.5,
                 'peak_rss_gib_wavebuild': 2.5, 'peak_rss_gib_parallel': None,
                 'lake_build_s': 9.0},
                {'module': 'B', 'file': 'B.lean', 'lake_build_s': 4.0,
                 'peak_rss_gib_wavebuild': None, 'peak_rss_gib_parallel': None}]
        out = bp.by_module(bp.seed(rows))
        self.assertEqual((out['A']['wall_s'], out['A']['cpu_s'], out['A']['peak_gib']),
                         (3.0, 2.5, 2.5))
        self.assertEqual(out['B']['wall_s'], 4.0)
        self.assertNotIn('peak_gib', out['B'])

    def test_package_lakefile(self):
        t = bp.lakefile(PACKAGE)
        self.assertTrue(t['ZesuExec']['default'])
        self.assertEqual(t['BinaryFv']['srcDir'], 'bfv')
        self.assertEqual(t['zesu-status']['roots'], ['ZesuExec.Vc.Status'])


if __name__ == '__main__':
    unittest.main()
