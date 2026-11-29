import re
exec(open('/tmp/s28c/cfg.py').read())
RN={'zero':0,'ra':1,'sp':2,'gp':3,'tp':4,'t0':5,'t1':6,'t2':7,'s0':8,'s1':9,'a0':10,'a1':11,'a2':12,'a3':13,'a4':14,'a5':15,'a6':16,'a7':17,'s2':18,'s3':19,'s4':20,'s5':21,'s6':22,'s7':23,'s8':24,'s9':25,'s10':26,'s11':27,'t3':28,'t4':29,'t5':30,'t6':31}
CALLER=[1,5,6,7,10,11,12,13,14,15,16,17,28,29,30,31]
ARMS=[0x800771f8,0x8007735c,0x80077294,0x80077304,0x8007723c]
def frame_off(a, base):
    # if previous instr is 'sub base, s0, base' and before 'lui base, 0xd'
    p=L.get(a-4)
    if p and p[0]=='sub':
        ar=[x.strip() for x in p[1].split(',')]
        if ar[0]==base and ar[1]=='s0' and ar[2]==base: return True
    return False
def ud(a):
    op,args=L[a]; ar=[x.strip() for x in args.split(',')] if args else []
    U=set();D=set()
    def r(x): return RN.get(x)
    if op in('mv','addi','andi','xori','slli','srli','srai','sltiu','not','neg','seqz','snez','sext.w'):
        D.add(r(ar[0])); U.add(r(ar[1]))
    elif op in('li','lui','auipc'): D.add(r(ar[0]))
    elif op in('add','sub','and','or','xor','sltu','slt','mul','divu','sll','srl','subw','addw','mulw','remu'):
        D.add(r(ar[0])); U.add(r(ar[1])); U.add(r(ar[2]))
    elif op in('ld','lbu','lw','lwu','lh','lhu','lb'):
        m=re.match(r'(-?0x[0-9a-f]+|-?\d+)\((\w+)\)',ar[1]); D.add(r(ar[0])); U.add(r(m.group(2)))
        if op=='ld' and frame_off(a,m.group(2)): U.add(('S',int(m.group(1),0)))
    elif op in('sd','sb','sw','sh'):
        m=re.match(r'(-?0x[0-9a-f]+|-?\d+)\((\w+)\)',ar[1]); U.add(r(ar[0])); U.add(r(m.group(2)))
        if op=='sd' and frame_off(a,m.group(2)): D.add(('S',int(m.group(1),0)))
    elif op in('beq','bne','bltu','bgeu','blt','bge'): U.add(r(ar[0])); U.add(r(ar[1]))
    elif op in('beqz','bnez','bltz','bgez','blez','bgtz'): U.add(r(ar[0]))
    elif op=='jalr':
        U.update([10,11,1]); D.update(CALLER)
    elif op=='jr': U.add(r(ar[0]))
    elif op=='ret': U.update([1,2,8,9,18,19,20,21,22,23,24,25,26,27,10])
    elif op in('j',): pass
    elif op=='': pass
    else: U.add(('?',op))
    U.discard(0); D.discard(0); U.discard(None); D.discard(None)
    return U,D
def succs(a):
    op,_=L[a]
    if op=='jr': return list(ARMS)
    if op=='ret': return []
    s=succ(a)
    return [x for x in s if x in L]
live={a:set() for a in order}
UD={a:ud(a) for a in order}
changed=True
while changed:
    changed=False
    for a in reversed(order):
        out=set()
        for s in succs(a): out|=live[s]
        U,D=UD[a]
        new=(out-D)|U
        if new!=live[a]: live[a]=new; changed=True
