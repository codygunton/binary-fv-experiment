#!/usr/bin/env python3
"""Generate the network leaves of `sort.block.block__anon_10553` (GO.md S28 sitting 4).

    python3 tools/sortnet/leaves.py N [--only PC[:I]] > ZesuExec/Fn/SortBlock/C10553/NetLeavesN.lean

Inputs (working directory `$SORTNET`, default /tmp/s28c): `forms_4_5_6.pkl` (gen.py: every
network cut's n, phase, registers, slots), `runsN.log` (the runs' leaf lists, for the budgets of
emitvc.py) and `dump.txt` (Dump.lean: every leaf's exit, steps and branch conditions, printed).

Each leaf is one of a few kinds (source phase x branch x target phase); its proof is the kind's
template with the cut's numbers: the comparator answer (`res_ne`/`res_eq`), an order-byte branch
(`sym_ord`, `ord_cmp`) or a known order (`ord_lt_of_reach`), the swap loop's test (`swp_cond`),
the run's step (`stepF_net`/`stepWd_net`), the target's registers and slots by `regs_of_chk` /
`slots_of_chk`, the target's items (`netItems_*`, `invItems_done`) and the budgets (`*_dc`).
"""
import os
import pickle
import re
import sys

W = os.environ.get('SORTNET', '/tmp/s28c')
HERE = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE, 'emit.py')).read().split("\nif __name__")[0])
_ev = open(os.path.join(HERE, 'emitvc.py')).read().split("\nif __name__")[0]
_ev = '\n'.join(ln for ln in _ev.splitlines() if not ln.startswith('exec('))
exec(_ev)

RN = {'zero': 0, 'ra': 1, 'sp': 2, 'gp': 3, 'tp': 4, 't0': 5, 't1': 6, 't2': 7, 's0': 8, 's1': 9,
      'a0': 10, 'a1': 11, 'a2': 12, 'a3': 13, 'a4': 14, 'a5': 15, 'a6': 16, 'a7': 17, 's2': 18,
      's3': 19, 's4': 20, 's5': 21, 's6': 22, 's7': 23, 's8': 24, 's9': 25, 's10': 26, 's11': 27,
      't3': 28, 't4': 29, 't5': 30, 't6': 31}
SAVED = {9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27}
END = 0x80077158
KS = {224: ('ptrc', 312), 232: ('ln',), 248: ('ptrc', 832), 256: ('ptrc', 728), 264: ('dR',),
      272: ('dD',), 280: ('dS',), 288: ('ptrc', 416), 320: ('ptrc', 624), 328: ('ptrc', 520)}
ENDF = dict(n=0, ph=('inv', 1), join=False,
            regs={9: ('ptrc', 0), 12: ('ln',), 14: ('dR',), 15: ('dS',), 19: ('numR',), 24: ('dc',),
                  27: ('c', 4)},
            slots={**KS, 408: ('flag',), 416: ('carry',)}, bud=('bN', 24, 'bLB'))
FIRST = {4: 18, 5: 30, 6: 59, 7: 100, 8: 150}


def load():
    forms = pickle.load(open(os.path.join(W, 'forms_4_5_6.pkl'), 'rb'))
    forms.update(pickle.load(open(os.path.join(W, 'forms_7.pkl'), 'rb')))
    forms.update(pickle.load(open(os.path.join(W, 'forms_8.pkl'), 'rb')))
    for n in (4, 5, 6, 7, 8):
        fn = {pc: v for pc, v in forms.items() if v['n'] == n}
        Lm = budgets(fn, os.path.join(W, 'runs%d.log' % n))
        for k, pc in enumerate(sorted(fn)):
            v = forms[pc]
            v['idx'] = FIRST[n] + k
            kind, r = rd_of(v)
            if v['ph'][0] == 'swp' and not v['join']:
                lo, hi = hi_of(pc)
                v['bud'] = ('bS' if kind == 'r' else 'bSs', r, lo, hi, Lm[pc])
                x, y = NET[n][v['ph'][1]]
                v['state'] = ('SWd', v['ph'][2], v['ph'][3], y - x)
            else:
                v['bud'] = ('bN' if kind == 'r' else 'bNs', r, Lm[pc])
                v['state'] = ('SF',)
    join_regs(forms)
    forms[END] = ENDF
    return forms


def parse_dump():
    dump = {}
    for line in open(os.path.join(W, 'dump.txt')):
        if line.startswith('@@'):
            name, rest = line[2:].split(' ', 1)
            out = []
            for m in re.finditer(r'\((at 0x[0-9a-f]+|call 0x8007cdbc ret 0x[0-9a-f]+|jumpInd [^,]*), '
                                 r'\((\d+), \(\[(.*?)\], (\d+)\)\)\)', rest):
                out.append((m.group(1), int(m.group(2)),
                            [c.strip() for c in m.group(3).split(', ')] if m.group(3) else [],
                            int(m.group(4))))
            dump[name] = out
    return dump


def lst(d):
    return '[' + ', '.join('(%d, %s)' % (k, ntl(v)) for k, v in sorted(d.items())) + ']'


def lst_pairs(ps):
    return '[' + ', '.join('(%d, %s)' % (k, ntl(v)) for k, v in ps) + ']'


def reach(net, j, p):
    """Values position p can hold after the first j swaps (Net.lean `reach`)."""
    vals = [{q} for q in range(8)]
    for (x, y) in net[:j]:
        u = vals[x] | vals[y]
        vals[x], vals[y] = set(u), set(u)
    return vals[p]


def operand(s, src):
    """(Lean Sym, order position) of a printed branch operand of an `SF` run."""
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


def budget_eq(b, hr, hs):
    """The lemma text rewriting a budget `b` to `netB len (dec …) + L (+ gap)`."""
    if b[0] == 'bN':
        return 'bN_dc (rd := %d) (L := %s) %s (by decide) hpre hlo' % (b[1], b[2], hr)
    if b[0] == 'bNs':
        return 'bNs_dc (sl := %d) (L := %d) %s (by decide) hpre hlo' % (b[1], b[2], hs)
    if b[0] == 'bS':
        return 'bS_dc (rd := %d) (lo := %d) (hi := %d) (L := %d) %s (by decide) hpre hlo' % (b[1], b[2], b[3], b[4], hr)
    return 'bSs_dc (sl := %d) (lo := %d) (hi := %d) (L := %d) %s (by decide) hpre hlo' % (b[1], b[2], b[3], b[4], hs)


def gen_leaf(F, D, pc, i):
    src = F[pc]
    n, ph = src['n'], src['ph']
    net = NET[n]
    j = ph[1]
    ex, steps, conds, _ = D['run%x' % pc][i]
    tgt_pc = int(ex.split()[-1], 16)
    is_call = ex.startswith('call')
    tgt = F[tgt_pc]
    swp_src = ph[0] == 'swp' and not src['join']
    L = []
    a = L.append
    a('theorem B10553.leaf_%x_%d : LeafGoal B10553.plan B10553.plan.cuts[%d]! '
      '(B10553.plan.leaves 0x%x)[%d]! := by' % (pc, i, src['idx'], pc, i))
    a('  leaf_intro')
    a('  intro m mh hA hc')
    a('  obtain ⟨k, D, kb, hpre, hpc, hcom, hlo, hn, hsl, hP, hr1, hr2⟩ := netF_iff.mp hA')
    a("  have hn' : RangeN m k D %d := hn.resolve_left (by decide)" % n)
    a('  have hdl := dec_le_len hlo')
    # ---------------------------------------------------------------- the source's facts
    if ph[0] in ('ret1', 'ret2') or ph[0] == 'net':
        x, y = net[j]
        a('  have hxy : (network %d)[%d]! = (%d, %d) := by decide' % (n, j, x, y))
        if ph[0] == 'ret2':
            a('  obtain ⟨hi, hj, hl1, hord0⟩ := hP')
        else:
            a('  obtain ⟨hi, hj⟩ := hP')
        if ph[0] != 'net':
            a('  simp only [Ph.regs, RegsAre] at hr1')
    else:
        x, y = net[j]
        a('  have hxy : (network %d)[%d]! = (%d, %d) := by decide' % (n, j, x, y))
        a('  obtain ⟨hj, hcd, hkb, hi⟩ := hP')
        a('  simp only [Ph.regs, RegsAre, hxy] at hr1 hi')
    fr = 1 if swp_src else 0
    env = 'envWd' if swp_src else 'envF'
    envargs = ('cfg %d %d %d m mh' % src['state'][1:]) if swp_src else 'cfg m mh'
    vars_ = '(%s_vars %s)' % (env, envargs)
    # ---------------------------------------------------------------- the branch
    # outcome: 'swap' (Cond true, swap j starts), 'skip' (Cond false, j+1), 'ret2' (2nd compare of j),
    # 'iter' (swap loop next byte), 'done' (swap j done, j+1), 'same' (no decision: join)
    if ph[0] == 'ret1':
        t = '!= 0' in conds[0]
        a('  have hlt := %s hr1.1 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using '
          'hc _ List.mem_cons_self)' % ('res_ne' if t else 'res_eq'))
        if t:
            out = 'swap'
            a('  have hcd : Cond m k D %d %d = true := cond_lt1 hlt' % (n, j))
        elif len(conds) == 1:
            assert all(u < v for u in reach(net, j, x) for v in reach(net, j, y)), (hex(pc), i)
            out = 'skip'
            a('  have hcd : Cond m k D %d %d = false := cond_not_order hlt (Nat.le_of_lt '
              '(ord_lt_of_reach (by decide)))' % (n, j))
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
            a('  simp only [decide_eq_true_eq, Bool.not_eq_true\', decide_eq_false_iff_not] at hc1')
            if tgt['ph'][0] == 'ret2' and is_call:
                out = 'ret2'
                a('  have hord : sg m D k %d %d ((network %d)[%d]!).2 < sg m D k %d %d ((network %d)[%d]!).1 '
                  ':= by rw [hxy]; simp only [Ph.j] at hc1 ⊢; omega' % (n, j, n, j, n, j, n, j))
            else:
                out = 'skip'
                a('  have hcd : Cond m k D %d %d = false := cond_not_order hlt (by rw [hxy]; simp only [Ph.j] at hc1 ⊢; omega)'
                  % (n, j))
    elif ph[0] == 'ret2':
        t = '!= 0' in conds[0]
        a('  have hlt := %s hr1.1 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using '
          'hc _ List.mem_cons_self)' % ('res_ne' if t else 'res_eq'))
        if t:
            out = 'skip'
            a('  have hcd : Cond m k D %d %d = false := cond_not_lt2 hlt' % (n, j))
        else:
            out = 'swap'
            a('  have hcd : Cond m k D %d %d = true := cond_lt2 hl1 hord0 hlt' % (n, j))
    elif ph[0] == 'net':
        out = 'same'
    elif swp_src:
        lo, off = ph[2], ph[3]
        bud = src['bud']
        hi = bud[3]
        hiT = src['regs'][hi]
        assert hiT[0] == 'item', hiT
        mo = re.fullmatch(r'R0\+(0x[0-9a-f]+|\d+) (!=|==) (\w+)₀', conds[0])
        c = int(mo.group(1), 0)
        assert RN[mo.group(3)] == hi and c == off + 1, (hex(pc), conds)
        a('  have hbase := swp_base hr1.1')
        a('  have hhi : mh.reg (Fin.ofNat 32 %d) = ptr m + w (cfg.E * (dec m D k + %d) + %d) := '
          'regsAre_get hr2 (by simp [NT.eval, Ph.j])' % (hi, hiT[1], hiT[2]))
        a('  have hc0 := hc _ List.mem_cons_self')
        a('  simp only [SBool.eval, Sym.eval_ptr, Sym.eval_var, envWd, entryEnv, Env.base, '
          'List.getD_cons_zero, bne_iff_ne, beq_iff_eq, ne_eq] at hc0')
        a('  rw [swp_cond (c := %d) (ci := %d) hpre hlo hn\' (x := %d) (b := %d) (o₂ := %d) (by decide) '
          '(by decide) hbase hhi hkb (by decide) (by decide) rfl] at hc0' % (c, c, x, hiT[1], hiT[2]))
        a('  have hg := swp_gap (a := %d) (off := %d) (b := %d) (o₂ := %d) hpre hlo hn\' hr1.1 hhi (by decide) (by simp only [cfgE] at hkb ⊢; omega) '
          '(by decide) (by simp only [cfgE] at hkb ⊢; omega) (by decide)' % (x, off, hiT[1], hiT[2]))
        if mo.group(2) == '!=':
            out = 'iter'
            a("  have hkb' : kb + 1 < cfg.E := by simp only [cfgE] at *; omega")
        else:
            out = 'done'
            a("  have hE : kb + 1 = cfg.E := by simp only [cfgE] at *; omega")
    else:
        # the swap loop's join (`SF`, before the loop head): nothing decided
        out = 'same'
    # ---------------------------------------------------------------- the target's j, sub, items
    if out in ('swap', 'same', 'ret2', 'iter'):
        j2, sub, hsub = j, 'id', 'sub_id'
    elif out == 'skip':
        j2, sub, hsub = j + 1, 'id', '(sub_keep hj hcd)'
    else:  # done
        j2, sub, hsub = j + 1, '(xch %d %d id)' % (x, y), '(sub_swap hj hcd)'
    tph = tgt['ph']
    if tgt_pc != END:
        assert tph[1] == j2 or (tph[0] == 'swp' and tph[1] == j2), (hex(pc), i, tph, j2)
    # ---------------------------------------------------------------- the step
    srcb = budget_eq(src['bud'], 'hr2', 'hsl')
    a('  have hb0 := %s' % srcb)
    a('  refine ⟨by simp, by dsimp only; rw [hb0]; unfold netB; omega, fun m\' hm\' he hso => ?_⟩')
    a("  dsimp only at hm' he hso")
    a('  simp only [ExitOk] at he')
    if swp_src:
        a("  have hst := stepWd_net hpre hcom hlo hn' (by decide) (by decide) hkb hi hbase hm' hso "
          "⟨rfl, rfl, by decide, rfl, rfl⟩")
    else:
        a("  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩")
    # items at m'
    if swp_src:
        if out == 'iter':
            items = None
        else:
            a("  have hi' : NetItems m m' k D %d %d 0 0 0 := netItems_done hj hcd (by rw [hxy, ← hE]; "
              "exact hst.2)" % (n, j2))
            items = "hi'"
    else:
        keep = 'netItems_keep_mem hst.2 hi'
        if out == 'skip':
            a("  have hi' := netItems_skip hj hcd (%s)" % keep)
            items = "hi'"
        elif ph[0] == 'swp':  # swap join: swap items kept
            a("  have hi' := %s" % keep)
            items = "hi'"
        else:
            a("  have hi' := %s" % keep)
            items = "hi'"
    # ---------------------------------------------------------------- the target's registers
    extra = []
    if is_call:
        if tph[0] == 'ret1':
            X, Y = net[tph[1]]
            A_, B_ = Y, X
        else:
            X, Y = net[tph[1]]
            A_, B_ = X, Y
        extra = [(10, ('item', A_, 0)), (11, ('item', B_, 0)), (1, ('c', tgt_pc))]
        trs = sorted(tgt['regs'].items())
        assert all(r in SAVED for r, _ in trs), (hex(tgt_pc), trs)
    elif tph[0] == 'swp' and out != 'iter' and not (ph[0] == 'swp' and src['join']):
        X, Y = net[tph[1]]
        extra = [(tph[2], ('item', X, tph[3]))]
        trs = sorted(tgt['regs'].items())
    else:
        trs = sorted(tgt['regs'].items())
    tslots = sorted(tgt['slots'].items())
    common = ("hm' %s hr2 hsl (fun _ => rfl)" % vars_)
    red, hred = 'redOf %d %d' % (n, j), 'redOf_ok'
    if ph[0] == 'ret2' or out == 'ret2':
        a("  have hordP : sg m D k %d %d %d < sg m D k %d %d %d := by simpa only [hxy] using %s"
          % (n, j, y, n, j, x, 'hord0' if ph[0] == 'ret2' else 'hord'))
        red, hred = 'redPair %d %d %d %d' % (n, j, x, y), '(redPair_ok hordP)'
    a('  have hR := regs_of_chk (fr := %d) (sub := %s) (red := %s) (j\' := %d)' % (fr, sub, red, j2))
    a('    (tgt := %s)' % lst_pairs(extra + trs))
    a('    %s %s %s hlo (len_lt hpre) (by decide)' % (common, hsub, hred))
    a('  have hS := slots_of_chk (fr := %d) (sub := %s) (red := %s) (j\' := %d)' % (fr, sub, red, j2))
    a('    (tgt := %s)' % lst_pairs(tslots))
    a('    %s (by decide) (by simp [%s, entryEnv, Env.size, cfg_fs])' % (common, env))
    a('    (by simp [%s, entryEnv, Env.base]) %s %s hlo (len_lt hpre) (by decide)' % (env, hsub, hred))
    # ---------------------------------------------------------------- the exit
    EXIT = ['  exit_intro', '  all_goals dsimp only', '  · exact he']
    tb = tgt['bud']
    if is_call:
        X, Y = net[tph[1]]
        if tph[0] == 'ret1':
            cx, cy = X, Y
        else:
            cx, cy = Y, X
        a("  obtain ⟨h10, h11, h1, hR'⟩ := hR")
        a('  simp only [NT.eval] at h10 h11 h1')
        a("  replace h1 : m'.reg 1 = w 0x%x := h1" % tgt_pc)
        a("  replace h10 : m'.reg 10 = _ := h10")
        a("  replace h11 : m'.reg 11 = _ := h11")
        L.extend(EXIT)
        a('  · exact net_call_pre hpre hst.1 hlo hn\' %s (x := %d) (y := %d) (by decide) (by decide) '
          '(by decide) h10 h11 (by unfold RetAligned; rw [h1]; decide)' % (items, cx, cy))
        a('  all_goals rename_i m\'\' hpost')
        a('  all_goals have hq := net_call_post hpre hst.1 hlo hn\' %s (x := %d) (y := %d) (by decide) '
          '(by decide) h10 h11 hpost' % (items, cx, cy))
        a('  · rw [hq.2.2.2.1, h1]; decide')
        if tph[0] == 'ret1':
            P = '⟨hq.2.1, by decide⟩'
        else:
            P = '⟨hq.2.1, by decide, hlt, hord⟩'
        a("  · refine netF_iff.mpr ⟨k, D, 0, hpre, by rw [hq.2.2.2.1, h1]; decide, hq.1, hlo, hn,")
        a("      slots_call hpre hst.1 hpost hS (by decide), %s, ⟨hq.2.2.1, trivial⟩," % P)
        a("      regsAre_call hq.2.2.2.2 (by decide) hR'⟩")
        a("  · have hb1 := %s" % budget_eq(tb, "(regsAre_call hq.2.2.2.2 (by decide) hR')",
                                          "(slots_call hpre hst.1 hpost hS (by decide))"))
        a('    rw [hb0, hb1]; simp only [ltC, BaLessThan.bound]; omega')
        return '\n'.join(L)
    L.extend(EXIT)
    if tgt_pc == END:
        a("  · refine netF_iff.mpr ⟨k, D, 0, hpre, he, hst.1, hlo, Or.inl rfl, slotsOk_nj (by decide) hS,")
        a("      invItems_done hlo hn' (by decide) (by decide) (show NetItems m m' k D %d (network %d).length 0 0 0 "
          "from %s), trivial, regsAre_nj (by decide) hR⟩" % (n, n, items))
        a("  · have hb1 := %s" % budget_eq(tb, 'hR', 'hS'))
        a('    rw [hb0, hb1]; unfold bLB; omega')
        return '\n'.join(L)
    if tph[0] == 'net':
        a("  · exact netF_iff.mpr ⟨k, D, 0, hpre, he, hst.1, hlo, hn, hS, ⟨%s, by decide⟩, trivial, hR⟩" % items)
        a("  · have hb1 := %s" % budget_eq(tb, 'hR', 'hS'))
        a('    rw [hb0, hb1]; omega')
        return '\n'.join(L)
    # swap-loop targets
    X, Y = net[tph[1]]
    lo2, off2 = tph[2], tph[3]
    if out == 'iter':
        L.insert(len(L) - len(EXIT), "  have hlo' := swp_reg_next (c := %d) hm' (by decide) rfl (by simp [envWd, entryEnv, Env.base]) "
          "hr1.1 rfl" % (off2 + 1))
        a("  · refine netF_iff.mpr ⟨k, D, kb + 1, hpre, he, hst.1, hlo, hn, hS, ⟨hj, hcd, hkb', ?_⟩, ?_, hR⟩")
        a('    · simpa only [hxy] using hst.2')
        a("    · simp only [Ph.regs, RegsAre, hxy]; exact ⟨hlo', trivial⟩")
        kbt = 'kb + 1'
        hlo_t = "hlo'"
    elif ph[0] == 'swp' and src['join']:
        # the join before the loop head: same kb, same swap
        L[len(L) - len(EXIT):len(L) - len(EXIT)] = [
            "  have hlo' : m'.reg (Fin.ofNat 32 %d) = ptr m + w (cfg.E * (dec m D k + %d) + %d + kb) := by" % (lo2, X, off2),
            "    rw [ZesuExec.Fn.Rotate.reg_at hm' %d (by decide)]; exact hr1.1" % lo2]
        a("  · refine netF_iff.mpr ⟨k, D, kb, hpre, he, hst.1, hlo, hn, hS, ⟨hj, hcd, hkb, ?_⟩, ?_, hR⟩")
        a("    · simpa only [hxy] using hi'")
        a("    · simp only [Ph.regs, RegsAre, hxy]; exact ⟨hlo', trivial⟩")
        kbt = 'kb'
        hlo_t = "hlo'"
    else:
        a("  · refine netF_iff.mpr ⟨k, D, 0, hpre, he, hst.1, hlo, hn, hS, ⟨hj, hcd, by decide, netItems_start %s⟩, ?_, hR.2⟩" % items)
        a("    rw [phregs_swp (x := %d) (y := %d) (by decide) rfl]; exact ⟨hR.1, trivial⟩" % (X, Y))
        L.insert(len(L) - len(EXIT) - 2, "  have hlo' : m'.reg (Fin.ofNat 32 %d) = ptr m + w (cfg.E * (dec m D k + %d) + %d + 0) := "
          "regsAre_get hR (by simp [NT.eval, Ph.j])" % (lo2, X, off2))
        kbt = '0'
        hlo_t = "hlo'"
    if tgt['join']:
        a("  · have hb1 := %s" % budget_eq(tb, 'hR', 'hS'))
        a('    rw [hb0, hb1]; omega')
        return '\n'.join(L)
    hi2 = tb[3]
    hiT2 = tgt['regs'][hi2]
    assert hiT2[0] == 'item', hiT2
    a("  · have hhi' : m'.reg (Fin.ofNat 32 %d) = ptr m + w (cfg.E * (dec m D k + %d) + %d) := "
      "regsAre_get hR (by simp [NT.eval, Ph.j])" % (hi2, hiT2[1], hiT2[2]))
    a("    have hg' := swp_gap (a := %d) (off := %d) (b := %d) (o₂ := %d) (kb := %s) hpre hlo hn' %s hhi' (by decide) (by simp only [cfgE] at *; omega) "
      "(by decide) (by simp only [cfgE] at *; omega) (by decide)" % (X, off2, hiT2[1], hiT2[2], kbt, hlo_t))
    a("    have hb1 := %s" % budget_eq(tb, 'hR', 'hS'))
    a('    rw [hb0, hb1, hg\'%s]; simp only [cfgE] at *; omega' % (', hg' if swp_src else ''))
    return '\n'.join(L)


HDR = '''import ZesuExec.Fn.SortBlock.C10553.Plan
import ZesuExec.Fn.SortBlock.C10553.NetLeafLib
import ZesuExec.Vc.Tactics

/-!
# `sort.block.block__anon_10553`: network-of-{n} leaves (programme plan S28)

Generated by `tools/sortnet/leaves.py {n}` from the network's forms and its runs' leaves (one
template per leaf kind; `C10553/NetLeafLib.lean`). Do not edit by hand: regenerate.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy)
open ZesuExec.Fn.Rotate (SliceIs RegsAre)

-- `exit_intro` walks the plan's cut list (202 cuts)
set_option maxRecDepth 4000
'''

ENTRY = {4: (0x800771f8, 12, 'runA4'), 5: (0x8007735c, 13, 'runA5'), 6: (0x80077294, 14, 'runA6'),
         7: (0x80077304, 15, 'runA7'), 8: (0x8007723c, 16, 'runA8')}


def gen_entry(F, D, n):
    """The leaf from network `n`'s entry (`nfA`, `C10553/NetVc.lean`) to its first comparator
    call: the `net` → call template with the entry's form (`C10553/LoopLeaves.lean`)."""
    pc, idx, run = ENTRY[n]
    F[pc] = dict(n=n, ph=('net', 0), join=False,
                 regs={9: ('ptrc', 0), 19: ('item', 0, 0), 24: ('dc',), 27: ('d104',)},
                 slots={**KS, 400: ('numR',), 408: ('flag',), 416: ('carry',)},
                 bud=('bN', 24, 'bLA'), state=('SF',), idx=idx)
    D['run%x' % pc] = D[run]
    return (gen_leaf(F, D, pc, 0)
            .replace('unfold netB; omega', 'unfold netB bLA; omega')
            .replace('simp only [ltC, BaLessThan.bound]; omega',
                     'simp only [ltC, BaLessThan.bound, bLA]; omega'))



def main():
    if sys.argv[1] == 'entries':
        # python3 tools/sortnet/leaves.py entries 4 5 6 7 8: the network entries' leaves
        F = load()
        D = parse_dump()
        print('\n\n'.join(gen_entry(F, D, int(a)) for a in sys.argv[2:]))
        return
    n = int(sys.argv[1])
    only = None
    if '--only' in sys.argv:
        only = sys.argv[sys.argv.index('--only') + 1]
    skip = set()
    if '--skip' in sys.argv:
        skip = set(sys.argv[sys.argv.index('--skip') + 1].split(','))
    F = load()
    D = parse_dump()
    out = [HDR.format(n=n)]
    proofs = os.environ.get('SORTNET_PROOFS', '/home/cody/.cache/zesu-tmp/s28d/proofs')
    for pc in sorted(p for p, v in F.items() if v['n'] == n):
        if only:
            continue
        # the cut lemma: the tier-1 prover's checked proof (`prove_item.py`), else the one-liner
        f = os.path.join(proofs, 'cut_%08x.lean' % pc)
        if os.path.exists(f):
            body = open(f).read().rstrip()
        elif F[pc]['state'][0] == 'SF':
            body = 'by\n  cut_intro\n  intro m mh hA\n  exact cutF_of_net hA'
        else:
            x, y = NET[n][F[pc]['ph'][1]]
            body = ('by\n  cut_intro\n  intro m mh hA\n  exact cutW_of_net (x := %d) (y := %d) (by decide) '
                    '(by decide) (by decide) (by decide) hA' % (x, y))
        out.append('theorem B10553.cut_%x : CutOK B10553.plan B10553.plan.cuts[%d]! := %s\n'
                   % (pc, F[pc]['idx'], body))
    for pc in sorted(p for p, v in F.items() if v['n'] == n):
        for i in range(len(D['run%x' % pc])):
            name = '%x_%d' % (pc, i)
            if only and not (name == only or '%x' % pc == only):
                continue
            if name in skip:
                continue
            out.append(gen_leaf(F, D, pc, i))
            out.append('')
    out.append('end ZesuExec.Fn.SortBlock.C10553')
    print('\n'.join(out))


if __name__ == '__main__':
    main()
