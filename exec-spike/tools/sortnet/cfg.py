import re,sys
L={}
order=[]
for line in open('d10553.txt'):
    m=re.match(r'\s*([0-9a-f]{8}):\s+(\S+)\s*(.*)',line)
    if m:
        a=int(m.group(1),16); L[a]=(m.group(2),m.group(3).split('<')[0].strip()); order.append(a)
src=open('/home/cody/.cache/zesu-tmp/zmap/wt-s28/exec-spike/ZesuExec/Fn/SortBlock/C10553/Runs.lean').read()
cuts=set(int(x,16) for x in re.findall(r'0x[0-9a-f]+', src.split('def cutPcs')[1].split(']')[0]))
def succ(a):
    op,args=L[a]
    ar=[x.strip() for x in args.split(',')]
    t=None
    if op in('j',): return [int(ar[0],16)]
    if op in('beq','bne','blt','bge','bltu','bgeu'): return [int(ar[2],16),a+4]
    if op in('beqz','bnez','bltz','bgez','blez','bgtz'): return [int(ar[1],16),a+4]
    if op=='jr' or op=='ret': return []
    if op=='jalr': return [a+4]  # call returns
    return [a+4]
