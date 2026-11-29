#!/usr/bin/env python3
"""Generate the network leaves of `sort.block.block__anon_9057` (GO.md S28 sitting 13).

    SORTNET=/tmp/s28c2 python3 tools/sortnet/leaves9057.py N [--only PC[_I]] \\
        > ZesuExec/Fn/SortBlock/C9057/NetLeavesN.lean            (from exec-spike/)

Inputs (`$SORTNET`): `forms9057.pkl` (`ana9057.py`), `vc9057.pkl` (`emit9057.py vc`: budgets and plan
indices) and `dump9057.txt` (`emit9057.py dump`: every leaf's exit, steps, branch conditions).
For the network of `N`: its cut lemmas (`cutF_of_net`) and the leaves of its cuts (its entry
included), one template per kind as `leaves.py` (10553) without the swap loop: the source phase's
facts, the branch (comparator answer `res_ne`/`res_eq`, an order-byte test `sym_ord`/`ord_cmp` or a
known order `ord_lt_of_reach`), the run's step (`stepF_net`), the target's registers and slots
(`regs_of_chk`/`slots_of_chk`), then the exit: a comparator call (`net_call_pre`/`net_call_post`),
a `mem.swap` call (`net_swap_pre`/`netItems_swap`) or a cut (`netF_mk`/`netF_mk0`).
The cuts the five networks share (`n = 0`) and the loop's own cuts are in `C9057/NetLoop.lean`.
"""
import os
import pickle
import re
import sys

W = os.environ.get('SORTNET', '/tmp/s28c2')
HERE = os.path.dirname(os.path.abspath(__file__))
_e = open(os.path.join(HERE, 'emit9057.py')).read().split("\nif __name__")[0]
exec(_e)

RN = {'zero': 0, 'ra': 1, 'sp': 2, 'gp': 3, 'tp': 4, 't0': 5, 't1': 6, 't2': 7, 's0': 8, 's1': 9,
      'a0': 10, 'a1': 11, 'a2': 12, 'a3': 13, 'a4': 14, 'a5': 15, 'a6': 16, 'a7': 17, 's2': 18,
      's3': 19, 's4': 20, 's5': 21, 's6': 22, 's7': 23, 's8': 24, 's9': 25, 's10': 26, 's11': 27,
      't3': 28, 't4': 29, 't5': 30, 't6': 31}
SAVED = {9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27}
NET = {4: [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)],
       5: [(0, 1), (3, 4), (2, 4), (2, 3), (1, 4), (0, 3), (0, 2), (1, 3), (1, 2)],
       6: [(1, 2), (4, 5), (0, 2), (3, 5), (0, 1), (3, 4), (2, 5), (0, 3), (1, 4), (2, 4), (1, 3), (2, 3)],
       7: [(1, 2), (3, 4), (5, 6), (0, 2), (3, 5), (4, 6), (0, 1), (4, 5), (2, 6), (0, 4), (1, 5), (0, 3),
           (2, 5), (1, 3), (2, 4), (2, 3)],
       8: [(0, 1), (2, 3), (4, 5), (6, 7), (0, 2), (1, 3), (4, 6), (5, 7), (1, 2), (5, 6), (0, 4), (3, 7),
           (1, 5), (2, 6), (1, 4), (3, 6), (2, 4), (3, 5), (3, 4)]}


def reach(net, j, p):
    vals = [{q} for q in range(8)]
    for (x, y) in net[:j]:
        u = vals[x] | vals[y]
        vals[x], vals[y] = set(u), set(u)
    return vals[p]


def lst_pairs(ps):
    return '[' + ', '.join('(%d, %s)' % (k, ntl(v)) for k, v in ps) + ']'


def jv(n, ph):
    """The phase's order index (`Ph.j`) at network `n`."""
    if ph[0] == 'inv':
        return 0
    if ph[0] == 'swd':
        return ph[1] + 1
    return len(NET[n]) - 1 if ph[1] == 'last' else ph[1]


def operand(s, src):
    m = re.fullmatch(r'(\w+)₀', s)
    if m:
        r = RN[m.group(1)]
        t = src['regs'][r]
        assert t[0] == 'ord', (s, t)
        return 'Sym.var %d' % r, t[1]
    m = re.fullmatch(r'R0\[0x([0-9a-f]+)\]:8', s)
    if m:
        off = int(m.group(1), 16)
        t = src['slots'][off]
        assert t[0] == 'ord', (s, t)
        return 'Sym.init 0 %d 8' % off, t[1]
    raise ValueError(s)


def gen_leaf(F, Dm, V, pc, i):
    src = F[pc]
    n, ph = src['n'], src['ph']
    net = NET[n]
    j = jv(n, ph)
    ex, steps, conds, _ = Dm[pc][i]
    kind, callee, tgt_pc = exit_of(ex)
    tgt = F[tgt_pc]
    tph = tgt['ph']
    idx = V['idx'][pc]
    Ls, Lt = V['Lm'][pc], V['Lm'][tgt_pc]
    L = []
    a = L.append
    a('theorem B9057.leaf_%x_%d : LeafGoal B9057.plan B9057.plan.cuts[%d]! '
      '(B9057.plan.leaves 0x%x)[%d]! := by' % (pc, i, idx, pc, i))
    a('  leaf_intro')
    a('  intro m mh hA hc')
    a('  obtain ⟨k, D, x2, hpre, hpc, hcom, hlo, hn, hsl, hP, hr1, hr2⟩ := netF_iff.mp hA')
    a('  simp only [nn_pos (show (%d : Nat) ≠ 0 by decide), Ph.j, Ph.P, Ph.regs, Ph.isInv, J.val_ofNat] '
      'at hn hsl hP hr1 hr2' % n)
    a("  have hn' : RangeN m k D %d := hn.resolve_left (by decide)" % n)
    jp = ph[1] if ph[0] == 'swd' else j
    x, y = net[jp] if jp < len(net) else (None, None)
    if x is not None:
        a('  have hxy : (network %d)[%d]! = (%d, %d) := by decide' % (n, jp, x, y))
    if ph[0] in ('net', 'ret1'):
        a('  obtain ⟨hi, hj⟩ := hP')
    elif ph[0] in ('ret2', 'pre2'):
        a('  obtain ⟨hi, hj, hl1, hord0⟩ := hP')
    elif ph[0] in ('presw', 'swd'):
        a('  obtain ⟨hi, hj, hcd⟩ := hP')
    vars_ = '(envF_vars cfg m mh)'
    # ------------------------------------------------------------------ the branch
    out = 'same'
    hordP = None
    if ph[0] == 'ret1':
        t = '!= 0' in conds[0]
        a('  simp only [RegsAre] at hr1')
        a('  have hlt := %s hr1.1 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using '
          'hc _ List.mem_cons_self)' % ('res_ne' if t else 'res_eq'))
        if t:
            out = 'swapT'
            a('  have hcd : Cond m k D %d %d = true := cond_lt1 hlt' % (n, j))
        else:
            second = tph[0] in ('ret2', 'pre2') and not (kind == 'call' and tph[0] == 'ret1')
            if len(conds) == 1:
                if second:
                    assert all(v < u for u in reach(net, j, x) for v in reach(net, j, y)), (hex(pc), i)
                    out = 'second'
                    a('  have hord : sg m D k %d %d ((network %d)[%d]!).2 < sg m D k %d %d ((network %d)[%d]!).1 '
                      ':= by rw [hxy]; exact ord_lt_of_reach (by decide)' % (n, j, n, j, n, j, n, j))
                else:
                    assert all(u < v for u in reach(net, j, x) for v in reach(net, j, y)), (hex(pc), i)
                    out = 'skip'
                    a('  have hcd : Cond m k D %d %d = false := cond_not_order hlt (by rw [hxy]; exact '
                      'Nat.le_of_lt (ord_lt_of_reach (by decide)))' % (n, j))
            else:
                mo = re.fullmatch(r'(.+) (<u|>=u) (.+)', conds[1])
                sa, p = operand(mo.group(1), src)
                sb, q = operand(mo.group(3), src)
                assert {p, q} == {x, y}, (hex(pc), i, p, q)
                a('  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)')
                for nm, s, pp in (('ha', sa, p), ('hb', sb, q)):
                    a('  have %s := sym_ord (fr := 0) (s := %s) (p := %d) %s hr2 hsl (fun _ => rfl) '
                      'redOf_ok hlo (len_lt hpre) rfl' % (nm, s, pp, vars_))
                a('  rw [(ord_cmp (a := %s) (b := %s) ha hb (by decide) (by decide) (by decide)).%d] at hc1'
                  % (sa, sb, 1 if mo.group(2) == '<u' else 2))
                a("  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hc1")
                if second:
                    out = 'second'
                    a('  have hord : sg m D k %d %d ((network %d)[%d]!).2 < sg m D k %d %d ((network %d)[%d]!).1 '
                      ':= by rw [hxy]; dsimp only; omega' % (n, j, n, j, n, j, n, j))
                else:
                    out = 'skip'
                    a('  have hcd : Cond m k D %d %d = false := cond_not_order hlt (by rw [hxy]; dsimp only; omega)'
                      % (n, j))
    elif ph[0] == 'ret2':
        t = '!= 0' in conds[0]
        a('  simp only [RegsAre] at hr1')
        a('  have hlt := %s hr1.1 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using '
          'hc _ List.mem_cons_self)' % ('res_ne' if t else 'res_eq'))
        if t:
            out = 'skip'
            a('  have hcd : Cond m k D %d %d = false := cond_not_lt2 hlt' % (n, j))
        else:
            out = 'swapT'
            a('  have hcd : Cond m k D %d %d = true := cond_lt2 hl1 hord0 hlt' % (n, j))
    elif ph[0] == 'presw':
        out = 'swapT'
    elif ph[0] == 'pre2':
        out = 'second'
    else:
        assert not conds, (hex(pc), i, conds)
    if out == 'second' and ph[0] in ('ret2', 'pre2'):
        a('  have hlt := hl1')
        a('  have hord := hord0')
    # ------------------------------------------------------------------ target j, sub
    if kind == 'call' and callee == SWAP:
        assert out == 'swapT', (hex(pc), i, out)
        j2, sub, hsub = j + 1, '(xch %d %d id)' % (x, y), '(sub_swap hj hcd)'
    elif out == 'skip':
        j2, sub, hsub = j + 1, 'id', '(sub_keep hj hcd)'
    else:
        j2, sub, hsub = j, 'id', 'sub_id'
    tj = jv(n, tph)
    if tph[0] != 'inv':
        assert tj == j2, (hex(pc), i, tph, j2)
    red, hred = 'redOf %d %d' % (n, j), 'redOf_ok'
    if ph[0] == 'swd':
        red, hred = 'redSw %d %d %d %d' % (n, jp, x, y), '(redSw_ok hj hcd hxy)'
    if ph[0] in ('ret2', 'pre2') or out == 'second':
        hordv = 'hord0' if ph[0] in ('ret2', 'pre2') else 'hord'
        a("  have hordP : sg m D k %d %d %d < sg m D k %d %d %d := by simpa only [hxy] using %s"
          % (n, j, y, n, j, x, hordv))
        red, hred = 'redPair %d %d %d %d' % (n, j, x, y), '(redPair_ok hordP)'
    # ------------------------------------------------------------------ the step
    a('  have hb0 := bN_dc (rd := 18) (L := %d) hr2 (by decide) hpre hlo' % Ls)
    a("  refine ⟨by simp, by dsimp only; rw [hb0]; unfold netB; omega, fun m' hm' he hso => ?_⟩")
    a("  dsimp only at hm' he hso")
    a('  simp only [ExitOk] at he')
    a("  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩")
    if out == 'skip':
        a("  have hi' := netItems_skip hj hcd (netItems_keep_mem hst.2 hi)")
    else:
        a("  have hi' := netItems_keep_mem hst.2 hi")
    # ------------------------------------------------------------------ the target's registers
    extra = []
    trs = sorted(tgt['regs'].items())
    if kind == 'call':
        if callee == LT:
            X, Y = net[tj]
            A_, B_ = (Y, X) if tph[0] == 'ret1' else (X, Y)
        else:
            A_, B_ = x, y
        extra = [(10, ('item', A_, 0)), (11, ('item', B_, 0)), (1, ('c', tgt_pc))]
        assert all(r in SAVED for r, _ in trs), (hex(tgt_pc), trs)
    tslots = sorted(tgt['slots'].items())
    common = "hm' %s hr2 hsl (fun _ => rfl)" % vars_
    a("  have hR := regs_of_chk (n := %d) (j := %d) (j' := %d) (fr := 0) (sub := %s) (red := %s)"
      % (n, j, j2, sub, red))
    a('    (tgt := %s)' % lst_pairs(extra + trs))
    a('    %s %s %s hlo (len_lt hpre) (by decide)' % (common, hsub, hred))
    a("  have hS := slots_of_chk (n := %d) (j := %d) (j' := %d) (fr := 0) (sub := %s) (red := %s)"
      % (n, j, j2, sub, red))
    a('    (tgt := %s)' % lst_pairs(tslots))
    a('    %s (by decide) (by simp [envF, entryEnv, Env.size, cfg_fs])' % common)
    a('    (by simp [envF, entryEnv, Env.base]) %s %s hlo (len_lt hpre) (by decide)' % (hsub, hred))
    EXIT = ['  exit_intro', '  all_goals dsimp only', '  · exact he']
    mk = 'netF_mk0' if tgt['n'] == 0 else 'netF_mk'
    if kind == 'call':
        a("  obtain ⟨h10, h11, h1, hR'⟩ := hR")
        a('  simp only [NT.eval] at h10 h11 h1')
        a("  replace h1 : m'.reg 1 = w 0x%x := h1" % tgt_pc)
        a("  replace h10 : m'.reg 10 = _ := h10")
        a("  replace h11 : m'.reg 11 = _ := h11")
        L.extend(EXIT)
        if callee == LT:
            cx, cy = (X, Y) if tph[0] == 'ret1' else (Y, X)
            a("  · exact net_call_pre hpre hst.1 hlo hn' hi' (x := %d) (y := %d) (by decide) (by decide) "
              "(by decide) h10 h11 (by unfold RetAligned; rw [h1]; decide)" % (cx, cy))
            a("  all_goals rename_i m'' hpost")
            a("  all_goals have hq := net_call_post hpre hst.1 hlo hn' hi' (x := %d) (y := %d) (by decide) "
              "(by decide) h10 h11 hpost" % (cx, cy))
            a('  · rw [hq.2.2.2.1, h1]; decide')
            if tph[0] == 'ret1':
                P = '⟨hq.2.1, by decide⟩'
            else:
                P = '⟨hq.2.1, by decide, hlt, hord⟩'
            a("  · exact %s hpre (by rw [hq.2.2.2.1, h1]; decide) hq.1 hlo (.inr hn')" % mk)
            a("      (slots_call hpre hst.1 hpost hS (by decide)) %s ⟨hq.2.2.1, trivial⟩" % P)
            a("      (regsAre_call hq.2.2.2.2 (by decide) hR')")
            a("  · have hb1 := bN_dc (rd := 18) (L := %d) (regsAre_call hq.2.2.2.2 (by decide) hR') (by decide) hpre hlo" % Lt)
            a('    rw [hb0, hb1]; simp only [ltC, AeLessThan.bound]; omega')
        else:
            a("  · exact net_swap_pre hpre hst.1 hlo hn' hj hi' hxy h10 h11 "
              "(by unfold RetAligned; rw [h1]; decide)")
            a("  all_goals rename_i m'' hpost")
            a("  all_goals have hq := netItems_swap hpre hst.1 hlo hn' hj hcd hi' hxy h10 h11 hpost")
            a('  · rw [hq.2.2.1, h1]; decide')
            a("  · exact %s hpre (by rw [hq.2.2.1, h1]; decide) hq.1 hlo (.inr hn')" % mk)
            P = '⟨hq.2.1, hj, hcd⟩' if tph[0] == 'swd' else '⟨hq.2.1, by decide⟩'
            a("      (slots_swap hpre hq.2.2.2.2 hS (by decide)) %s trivial" % P)
            a("      (regsAre_call hq.2.2.2.1 (by decide) hR')")
            a("  · have hb1 := bN_dc (rd := 18) (L := %d) (regsAre_call hq.2.2.2.1 (by decide) hR') (by decide) hpre hlo" % Lt)
            a('    rw [hb0, hb1]; simp only [swapC, MemSwap.C9080.bound]; omega')
        return '\n'.join(L)
    L.extend(EXIT)
    if tph[0] == 'inv':
        assert tgt_pc == END and j2 == len(net), (hex(pc), i)
        a("  · exact netF_mk0 (n' := %d) hpre he hst.1 hlo (.inl rfl) (slotsOk_nj (by decide) hS)" % n)
        a("      (invItems_done hlo hn' (by decide) (by decide) (show NetItems m m' k D %d (network %d).length "
          "from hi')) trivial (regsAre_nj (by decide) hR)" % (n, n))
    elif tph[0] == 'net':
        a("  · exact %s hpre he hst.1 hlo (.inr hn') hS ⟨hi', by decide⟩ trivial hR" % mk)
    elif tph[0] == 'pre2':
        assert out == 'second', (hex(pc), i)
        a("  · exact %s hpre he hst.1 hlo (.inr hn') hS ⟨hi', by decide, hlt, hord⟩ trivial hR" % mk)
    elif tph[0] == 'presw':
        assert out == 'swapT', (hex(pc), i)
        a("  · exact %s hpre he hst.1 hlo (.inr hn') hS ⟨hi', by decide, hcd⟩ trivial hR" % mk)
    else:
        raise Exception('target %s' % (tph,))
    a('  · have hb1 := bN_dc (rd := 18) (L := %d) hR (by decide) hpre hlo' % Lt)
    a('    rw [hb0, hb1]; omega')
    return '\n'.join(L)


HDR = '''import ZesuExec.Fn.SortBlock.C9057.Plan
import ZesuExec.Fn.SortBlock.C9057.NetLemmas
import ZesuExec.Vc.Tactics

/-!
# `sort.block.block__anon_9057`: network-of-{n} cut lemmas and leaves (programme plan S28)

Generated by `tools/sortnet/leaves9057.py {n}` from the network's forms and its runs' leaves (one
template per leaf kind; `C9057/NetLemmas.lean`). Do not edit by hand: regenerate.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy)
open ZesuExec.Fn.Rotate (SliceIs RegsAre)

-- `exit_intro` walks the plan's cut list
set_option maxRecDepth 8000
'''


def main():
    n = int(sys.argv[1])
    only = sys.argv[sys.argv.index('--only') + 1] if '--only' in sys.argv else None
    F = load()
    Dm = parse_dump()
    V = pickle.load(open(os.path.join(W, 'vc9057.pkl'), 'rb'))
    pcs = sorted(p for p, v in F.items() if v['n'] == n)
    out = [HDR.format(n=n)]
    if not only:
        for pc in pcs:
            out.append('theorem B9057.cut_%x : CutOK B9057.plan B9057.plan.cuts[%d]! := by\n'
                       '  cut_intro\n  intro m mh hA\n  exact cutF_of_net hA\n' % (pc, V['idx'][pc]))
    for pc in pcs:
        for i in range(len(Dm[pc])):
            name = '%x_%d' % (pc, i)
            if only and not (name == only or '%x' % pc == only):
                continue
            out.append(gen_leaf(F, Dm, V, pc, i))
            out.append('')
    out.append('end ZesuExec.Fn.SortBlock.C9057')
    print('\n'.join(out))


if __name__ == '__main__':
    main()
