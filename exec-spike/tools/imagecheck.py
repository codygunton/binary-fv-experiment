#!/usr/bin/env python3
"""Plan rule 24, as S38.6 left it: every image file is fresh, i.e. `python3 -m zmap gen` would not
change `ZesuExec/Image/All.lean`, `Cfg.lean`, `Expected.lean` (rendered from the ELF) or any
function's `Image.lean` (`zmap.gen.image_failures`). Exits 0 iff none is stale.
"""
import os
import sys

P = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(P, 'tools'))
from zmap import gen  # noqa: E402


def main():
    fails = gen.image_failures(P)
    for x in fails:
        print('FAIL', x)
    print('imagecheck:', 'PASS' if not fails else f'FAIL ({len(fails)})')
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())
