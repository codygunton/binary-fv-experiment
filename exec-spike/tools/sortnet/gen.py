import pickle, re, sys, json, collections
exec(open('/tmp/s28c/live.py').read())
exec(open('/tmp/s28c/drive.py').read().split("import sys\narms=")[0])  # defs only
exec(open('/tmp/s28c/desc.py').read())
import sys
arms=[int(a) for a in sys.argv[1:]] or [4,5,6,7,8]
for n in arms:
    run_arm(n,init_regs,init_slots,cuts,report)
RNinv={v:k for k,v in RN.items()}
def nt(v):
    if v[0]=='c': return ('c',v[1])
    if v[0]=='ord': return ('ord',v[1])
    if v[0]=='L':
        d=dict(v[1]); c=v[2]
        if d=={'ptr':1}: return ('ptrc',c)
        if d=={'ptr':1,'d':104}: return ('item',c//104,c%104)
        if d=={'len':1} and c==0: return ('ln',)
        if d=={'D':1} and c==0: return ('dD',)
        if d=={'S':1} and c==0: return ('dS',)
        if d=={'R':1} and c==0: return ('dR',)
        if d=={'d':1} and c==0: return ('dc',)
        if d=={'u':1} and c==0: return ('nm',)
        if d=={'u':1,'R':1} and c==0: return ('numR',)
        if d=={'flag':1} and c==0: return ('flag',)
        if d=={'carry':1} and c==0: return ('carry',)
        if d=={'d':104} and c==0: return ('d104',)
    return ('BAD',v)
out={}
for pc in sorted(agg):
    if pc==0x80077158: continue
    vs=agg[pc]
    ns=set(v[0] for v in vs); phs=set(v[2] for v in vs)
    JOIN=None
    if len(phs)>1:
        js=set(p[1] for p in phs)
        assert len(js)==1, (hex(pc),phs)
        jj=list(js)[0]
        if any(p[0]=='swapped' for p in phs): JOIN=('net',jj+1)
        elif L[pc][0]=='mv' and L[pc+4][0]=='lbu':
            dst,srcr=[x.strip() for x in L[pc][1].split(',')]
            JOIN=('dec',jj,RN[srcr],RN[dst])
        else:
            # both comparisons' "no exchange" outcomes meet: swap jj skipped
            assert all(p[0] in ('ret1','ret2') for p in phs), (hex(pc),phs)
            JOIN=('net',jj+1)
        ph=list(phs)[0]
    n=list(ns)[0]
    if not JOIN: ph=list(phs)[0]
    globals()['NN']=n
    lv=live[pc]
    regs={}; bad=[]
    skip={2,8}
    if ph[0] in('ret1','ret2'): skip|={10}
    lo=None
    if JOIN and JOIN[0]=='net': ph=('netj',JOIN[1])
    if JOIN and JOIN[0]=='dec':
        x,y=NET[n][JOIN[1]]
        lo=JOIN[2]; skip|={lo}
        A=vs[0][3][lo]; offp=A[2]-104*x
    if ph[0]=='swap':
        lo=RN[ph[2]]; skip|={lo}
        x,y=NET[n][ph[1]]
        A=vs[0][3][lo]; offp=A[2]-104*x
    for r in sorted(x for x in lv if isinstance(x,int)):
        if r in skip: continue
        globals()['PREF']=True
        dsc=describe([(v[3].get(r,('?',)),v[5]) for v in vs])[0]
        t=nt(dsc)
        if t[0]=='BAD': bad.append((r,dsc))
        regs[r]=t
    slots={}
    for s in sorted(x[1] for x in lv if isinstance(x,tuple) and x[0]=='S'):
        so=s-0xd000
        globals()['PREF']=True
        dsc=describe([(v[4].get(so,('?',)),v[5]) for v in vs])[0]
        t=nt(dsc)
        if t[0]=='BAD': bad.append(('slot',hex(s),dsc))
        slots[1552+s]=t
    if JOIN and JOIN[0]=='dec': P=('swp',JOIN[1],lo,offp)
    elif ph[0]=='netj': P=('net',ph[1])
    elif ph[0]=='ret1': P=('ret1',ph[1])
    elif ph[0]=='ret2': P=('ret2',ph[1])
    elif ph[0]=='swap': P=('swp',ph[1],lo,offp)
    else: P=ph
    out[pc]=dict(n=n,ph=P,regs=regs,slots=slots,bad=bad,join=bool(JOIN))
pickle.dump(out,open('/tmp/s28c/forms_%s.pkl'%('_'.join(map(str,arms))),'wb'))
for pc,d in out.items():
    if d['bad']: print(hex(pc),d['n'],d['ph'],'BAD',d['bad'])
print(len(out),'cuts')
