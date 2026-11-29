exec(open('/tmp/s28c/ana.py').read())
fp=lin({'fp':1})
def F(off): return off-0xd000  # slot offset relative to fp
init_slots={F(-0x4f0):lin({'ptr':1},0x1a0),F(-0x4c8):lin({'ptr':1},0x208),F(-0x530):lin({'ptr':1},0x138),
 F(-0x4d0):lin({'ptr':1},0x270),F(-0x510):lin({'ptr':1},0x2d8),F(-0x518):lin({'ptr':1},0x340),
 F(-0x528):lin({'len':1}),F(-0x500):lin({'D':1}),F(-0x508):lin({'R':1}),F(-0x4f8):lin({'S':1}),
 F(-0x478):lin({'flag':1}),F(-0x470):lin({'carry':1}),F(-0x480):lin({'u':1,'R':1})}
init_regs={8:fp,2:lin({'fp':1},-54800),9:lin({'ptr':1}),19:lin({'ptr':1,'d':104}),20:lin({'D':1}),24:lin({'d':1}),
 27:lin({'d':104}),12:lin({'len':1}),14:lin({'R':1}),15:lin({'S':1}),1:('?',)}
cuts=set(cut)|{0x80077158} if False else None
src=open('/home/cody/.cache/zesu-tmp/zmap/wt-s28/exec-spike/ZesuExec/Fn/SortBlock/C10553/Runs.lean').read()
cuts=set(int(x,16) for x in re.findall(r'0x[0-9a-f]+', src.split('def cutPcs')[1].split(']')[0]))
agg=collections.defaultdict(list)
def report(pc,n,j,ph,regs,slots,sig):
    agg[pc].append((n,j,ph,dict(regs),dict(slots),sig))
import sys
arms=[int(a) for a in sys.argv[1:]] or [4,5,6,7,8]
for n in arms:
    try:
        run_arm(n,init_regs,init_slots,cuts,report)
    except Exception as e:
        print('ARM',n,'ERR',e)
PREF=True
def describe(vals):
    # vals: list of (value, sig)
    vs=set(v for v,_ in vals)
    if all(v[0] in('c','o') for v in vs) and PREF:
        for p in range(8):
            if all(v[1]==sig[p] for v,sig in vals): return [('ord',p)]
    if len(vs)==1: return list(vs)
    return ['MULTI']
res={}
for pc in sorted(agg):
    vs=agg[pc]
    ns=set(v[0] for v in vs); phs=set((v[1],v[2]) for v in vs)
    regs={}; slots={}
    allr=set().union(*[set(v[3]) for v in vs])
    for r in sorted(allr):
        PREF=(r!=27); regs[r]=describe([(v[3].get(r,('?',)),v[5]) for v in vs])
    alls=set().union(*[set(v[4]) for v in vs])
    for s in sorted(alls):
        PREF=True; slots[s]=describe([(v[4].get(s,('?',)),v[5]) for v in vs])
    res[pc]=(ns,phs,regs,slots,len(vs))
import pickle; pickle.dump(res,open('/tmp/s28c/res.pkl','wb'))
for pc,(ns,phs,regs,slots,cnt) in sorted(res.items()):
    print(hex(pc),'n',ns,'ph',phs,'visits',cnt)
    print('   regs:',{k:v[0] for k,v in regs.items() if v!=[('?',)]})
    print('   slots:',{hex(k+0xd000):v[0] for k,v in slots.items() if k+0xd000<0x600})
