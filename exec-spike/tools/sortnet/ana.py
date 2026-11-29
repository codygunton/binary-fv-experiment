import re, sys, json, collections
exec(open('/tmp/s28c/cfg.py').read())
NET={4:[(0,1),(2,3),(0,2),(1,3),(1,2)],
5:[(0,1),(3,4),(2,4),(2,3),(1,4),(0,3),(0,2),(1,3),(1,2)],
6:[(1,2),(4,5),(0,2),(3,5),(0,1),(3,4),(2,5),(0,3),(1,4),(2,4),(1,3),(2,3)],
7:[(1,2),(3,4),(5,6),(0,2),(3,5),(4,6),(0,1),(4,5),(2,6),(0,4),(1,5),(0,3),(2,5),(1,3),(2,4),(2,3)],
8:[(0,1),(2,3),(4,5),(6,7),(0,2),(1,3),(4,6),(5,7),(1,2),(5,6),(0,4),(3,7),(1,5),(2,6),(1,4),(3,6),(2,4),(3,5),(3,4)]}
ARMS={4:0x800771f8,5:0x8007735c,6:0x80077294,7:0x80077304,8:0x8007723c}
RN={'zero':0,'ra':1,'sp':2,'gp':3,'tp':4,'t0':5,'t1':6,'t2':7,'s0':8,'s1':9,'a0':10,'a1':11,'a2':12,'a3':13,'a4':14,'a5':15,'a6':16,'a7':17,'s2':18,'s3':19,'s4':20,'s5':21,'s6':22,'s7':23,'s8':24,'s9':25,'s10':26,'s11':27,'t3':28,'t4':29,'t5':30,'t6':31}
CALLEE=0x8007cdbc
# values: ('L', frozenset of (atom,coef)), const) linear ; ('o', int) order value ; ('r', id) call result ; ('?',) unknown
def lin(d,c=0):
    d={k:v for k,v in d.items() if v}
    if not d: return ('c',c)
    return ('L',tuple(sorted(d.items())),c)
def asLin(v):
    if v[0]=='c': return {},v[1]
    if v[0]=='L': return dict(v[1]),v[2]
    if v[0]=='o': return None
    return None
def add(a,b,sgn=1):
    A=asLin(a);B=asLin(b)
    if A is None or B is None:
        # order constants
        if a[0]=='o' and b[0]=='c': return ('o',a[1]+sgn*b[1]) if False else ('?',)
        return ('?',)
    d=dict(A[0])
    for k,v in B[0].items(): d[k]=d.get(k,0)+sgn*v
    return lin(d,A[1]+sgn*B[1])
def C(v): return ('c',v)
def imm(s): return int(s,0)
MASK=2**64
class St:
    pass
def parse_mem(arg):
    m=re.match(r'(-?0x[0-9a-f]+|-?\d+)\((\w+)\)',arg); return imm(m.group(1)),RN[m.group(2)]
def run_arm(n, init_regs, init_slots, cuts, report):
    # DFS over (pc, regs, slots, sigma, j, phase)
    start=(ARMS[n], tuple(sorted(init_regs.items())), tuple(sorted(init_slots.items())), tuple(range(8)), 0, None)
    stack=[start]; seen=set()
    net=NET[n]
    while stack:
        st=stack.pop()
        if st in seen: continue
        seen.add(st)
        pc,regs,slots,sig,j,ph=st
        regs=dict(regs); slots=dict(slots); sig=list(sig)
        first=(pc==ARMS[n])
        while True:
            if pc in cuts and not first:
                report(pc, n, j, ph, regs, slots, tuple(sig))
                if pc==0x80077158: break
            first=False
            op,args=L[pc]; ar=[x.strip() for x in args.split(',')] if args else []
            g=lambda r: C(0) if r=='zero' else regs.get(RN[r],('?',))
            def s(r,v):
                if r!='zero': regs[RN[r]]=v
            nxt=pc+4
            if op=='mv': s(ar[0],g(ar[1]))
            elif op=='li': s(ar[0],C(imm(ar[1])))
            elif op=='lui': s(ar[0],C(imm(ar[1])<<12))
            elif op=='addi':
                v=g(ar[1])
                s(ar[0], ('o',v[1]+imm(ar[2])) if v[0]=='o' else add(v,C(imm(ar[2]))))
            elif op=='add': s(ar[0],add(g(ar[1]),g(ar[2])))
            elif op=='sub': s(ar[0],add(g(ar[1]),g(ar[2]),-1))
            elif op=='andi':
                v=g(ar[1])
                if imm(ar[2])==1 and v[0]=='r': s(ar[0],v)
                elif v[0]=='c': s(ar[0],C(v[1]&imm(ar[2])))
                else: s(ar[0],('?',))
            elif op in('ld','sd','lbu','sb'):
                off,base=parse_mem(ar[1]); bv=regs.get(base,('?',))
                A=asLin(bv)
                fr = A is not None and A[0]=={'fp':1}
                if fr:
                    so=A[1]+off
                    if op=='ld': s(ar[0],slots.get(so,('?',)))
                    elif op=='sd': slots[so]=g(ar[0])
                    else: raise Exception('byte frame %x'%pc)
                else:
                    if op in('ld','sd'): raise Exception('non-frame ld/sd %x %s'%(pc,bv))
                    # byte access to items: swap loop
                    if op=='lbu': s(ar[0],('?',))
            elif op=='mul':
                a=g(ar[1]);b=g(ar[2])
                if b==C(104) and a==lin({'d':1}): s(ar[0],lin({'d':104}))
                else: raise Exception('mul %x'%pc)
            elif op=='auipc': s(ar[0],C(pc+(imm(ar[1])<<12)))
            elif op=='jalr':
                # call
                a0=g('a0');a1=g('a1')
                def idx(v):
                    A=asLin(v)
                    if A and A[0]=={'ptr':1,'d':104} and A[1]%104==0: return A[1]//104
                    raise Exception('call arg %x %s'%(pc,v))
                yy,xx=idx(a0),idx(a1)
                if j<len(net) and (xx,yy)==net[j] :
                    nph=('ret1',j); j2=j+1
                elif j>0 and (yy,xx)==net[j-1]:
                    nph=('ret2',j-1); j2=j
                else: raise Exception('call pair %x %s %s j=%d'%(pc,(xx,yy),net,j))
                for t in (5,6,7,10,11,12,13,14,15,16,17,28,29,30,31,1): regs[t]=('?',)
                regs[1]=C(pc+4)
                nxt=pc+4
                # fork on result
                for res in (0,1):
                    r2=dict(regs); r2[10]=('r',res)
                    stack.append((nxt, tuple(sorted(r2.items())), tuple(sorted(slots.items())), tuple(sig), j2, nph))
                break
            elif op in ('beqz','bnez'):
                v=g(ar[0]); t=int(ar[1],16)
                if v[0]=='r': z=(v[1]==0)
                elif v[0]=='c': z=(v[1]==0)
                else: raise Exception('branch on %s at %x'%(v,pc))
                nxt = t if (z == (op=='beqz')) else pc+4
            elif op in ('bne','beq','bltu','bgeu'):
                a=g(ar[0]); b=g(ar[1]); t=int(ar[2],16)
                if op in('bne','beq') and L[pc-4][0]=='addi':
                    # swap loop back edge: handled at loop head
                    raise Exception('loop bne reached %x'%pc)
                if a[0] in('o','c') and b[0] in('o','c'):
                    x,y=a[1],b[1]
                    cnd={'bne':x!=y,'beq':x==y,'bltu':x<y,'bgeu':x>=y}[op]
                    nxt=t if cnd else pc+4
                else: raise Exception('cmp branch %x %s %s'%(pc,a,b))
            elif op=='j': nxt=int(ar[0],16)
            else: raise Exception('op %s at %x'%(op,pc))
            # swap loop head detection
            if nxt in cuts and L[nxt][0]=='lbu':
                # pattern: lbu r1, o1(p); lbu r2, o2(p); sb ...; addi p,p,1; bne p,e,head
                ops=[L[nxt+4*i] for i in range(6)]
                assert ops[4][0]=='addi' and ops[5][0]=='bne', hex(nxt)
                p=ops[4][1].split(',')[0].strip()
                o1,_=parse_mem(ops[0][1].split(',')[1].strip()); o2,_=parse_mem(ops[1][1].split(',')[1].strip())
                pv=regs.get(RN[p]); A=asLin(pv)
                if not A or A[0]!={'ptr':1,'d':104}: raise Exception('loop ptr %x %s'%(nxt,pv))
                lo=min(o1,o2)+A[1]; hi=max(o1,o2)+A[1]
                assert lo%104==0 and hi%104==0, hex(nxt)
                xx,yy=lo//104,hi//104
                jj=j-1
                assert net[jj]==(xx,yy), (hex(nxt),net[jj],(xx,yy))
                # report the loop head visit at k=0 symbolic
                rr=dict(regs); report(nxt,n,j,('swap',jj,p,min(o1,o2)),rr,slots,tuple(sig))
                endr=ops[5][1].split(',')[1].strip()
                ev=regs.get(RN[endr])
                # after loop p == end
                regs[RN[p]]=ev
                for rr_ in (ops[0][1].split(',')[0].strip(),ops[1][1].split(',')[0].strip()): regs[RN[rr_]]=('?',)
                sig[xx],sig[yy]=sig[yy],sig[xx]
                ph=('swapped',jj)
                pc=nxt+24; first=True
                # check end reg consistency
                if ev!=add(pv,C(104*(yy-xx) if o1==min(o1,o2) and False else 0)) and False: pass
                continue
            pc=nxt
    return
