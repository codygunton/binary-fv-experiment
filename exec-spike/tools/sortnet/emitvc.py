import pickle, sys, re
exec(open('/tmp/s28c/emit.py').read().split("if __name__")[0])
K={224:('ptrc',312),232:('ln',),248:('ptrc',832),256:('ptrc',728),264:('dR',),272:('dD',),280:('dS',),288:('ptrc',416),320:('ptrc',624),328:('ptrc',520)}
def leaves_from_log(path):
    cur=None; out={}
    for line in open(path):
        m=re.match(r'ZesuExec\.Fn\.SortBlock\.C10553\.(\w+): (\d+) leaves',line)
        if m: cur=m.group(1); out[cur]=[]; continue
        m=re.match(r'\s+\[(\d+)\] (call 0x8007cdbc ret 0x([0-9a-f]+)|at 0x([0-9a-f]+)|jumpInd.*?) steps (\d+)',line)
        if m and cur:
            if m.group(3): out[cur].append(('call',int(m.group(3),16),int(m.group(5))))
            elif m.group(4): out[cur].append(('at',int(m.group(4),16),int(m.group(5))))
            else: out[cur].append(('jump',None,int(m.group(5))))
    return out

LB=64; L0=2**19; LT=L0-64; LA=L0-128
def budgets(forms, runlog):
    lv=leaves_from_log(runlog)
    Lm={0x80077158:LB}
    swp={pc for pc,v in forms.items() if v['ph'][0]=='swp' and not v.get('join')}
    def Lfull(t):
        return Lm[t]+(6*104 if t in swp else 0)
    pcs=sorted(forms)
    changed=True
    while changed:
        changed=False
        for pc in pcs:
            ls=lv['run%x'%pc]
            best=0; ok=True
            for kind,tgt,st in ls:
                if tgt==pc: continue
                if tgt not in Lm: ok=False; break
                c=st+(400 if kind=='call' else 0)+Lfull(tgt)
                if pc in swp: c-=6
                best=max(best,c)
            if ok:
                val=best+8
                if Lm.get(pc)!=val: Lm[pc]=val; changed=True
    return Lm
def rd_of(v):
    for r,t in sorted(v['regs'].items()):
        if t==('dc',): return ('r',r)
    for s,t in sorted(v['slots'].items()):
        if t==('dc',): return ('s',s)
    raise Exception('no d register or slot')
def hi_of(pc):
    # the swap loop's end register: bne lo, hi, head at pc+20
    exec(open('/tmp/s28c/cfg.py').read(),globals())
    op,args=L[pc+20]; ar=[x.strip() for x in args.split(',')]
    RN={'zero':0,'ra':1,'sp':2,'gp':3,'tp':4,'t0':5,'t1':6,'t2':7,'s0':8,'s1':9,'a0':10,'a1':11,'a2':12,'a3':13,'a4':14,'a5':15,'a6':16,'a7':17,'s2':18,'s3':19,'s4':20,'s5':21,'s6':22,'s7':23,'s8':24,'s9':25,'s10':26,'s11':27}
    assert op=='bne'
    return RN[ar[0]],RN[ar[1]]
def join_regs(forms):
    # the swap loop's join (before the loop head, kb = 0): its loop register is an item address
    for pc,v in forms.items():
        if v['ph'][0]=='swp' and v.get('join'):
            x,y=NET[v['n']][v['ph'][1]]; off=v['ph'][3]
            v['regs'][v['ph'][2]]=('item',x+off//104,off%104)
def emit_vc(forms, Lm):
    out=[]
    join_regs(forms)
    for pc,v in sorted(forms.items()):
        h='%x'%pc
        out.append('def nf%s : Form Machine :=\n  netF 0x%s %d %s\n    %s\n    %s'%(h,h,v['n'],phl(v['ph']),lst(v['regs']),lst(v['slots'])))
        rd=rd_of(v)
        if v['ph'][0]=='swp' and not v.get('join'):
            x,y=NET[v['n']][v['ph'][1]]
            lo,hi=hi_of(pc)
            assert lo==v['ph'][2]
            out.append('def cn%s : Cut Machine := ⟨0x%s, %s, nf%s.A, fun m mh => envWd cfg %d %d %d m mh, %s %d %d %d %d⟩'%(h,h,state(pc,v),h,v['ph'][2],v['ph'][3],y-x,'bS' if rd[0]=='r' else 'bSs',rd[1],lo,hi,Lm[pc]))
        else:
            out.append('def cn%s : Cut Machine := ⟨0x%s, SF cfg, nf%s.A, fun m mh => envF cfg m mh, %s %d %d⟩'%(h,h,h,'bN' if rd[0]=='r' else 'bNs',rd[1],Lm[pc]))
    return '\n'.join(out)
if __name__=='__main__':
    forms=pickle.load(open(sys.argv[1],'rb'))
    Lm=budgets(forms,sys.argv[2])
    print(emit_vc(forms,Lm))
    print('-- order:', ' '.join('cn%x'%pc for pc in sorted(forms)))
    print('-- runs:', ' '.join('run%x'%pc for pc in sorted(forms)))
