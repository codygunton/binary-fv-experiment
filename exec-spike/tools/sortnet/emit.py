import pickle, sys
NET={4:[(0,1),(2,3),(0,2),(1,3),(1,2)],
5:[(0,1),(3,4),(2,4),(2,3),(1,4),(0,3),(0,2),(1,3),(1,2)],
6:[(1,2),(4,5),(0,2),(3,5),(0,1),(3,4),(2,5),(0,3),(1,4),(2,4),(1,3),(2,3)],
7:[(1,2),(3,4),(5,6),(0,2),(3,5),(4,6),(0,1),(4,5),(2,6),(0,4),(1,5),(0,3),(2,5),(1,3),(2,4),(2,3)],
8:[(0,1),(2,3),(4,5),(6,7),(0,2),(1,3),(4,6),(5,7),(1,2),(5,6),(0,4),(3,7),(1,5),(2,6),(1,4),(3,6),(2,4),(3,5),(3,4)]}
def ntl(t):
    k=t[0]
    if k=='c': return '.c %d'%t[1]
    if k=='ord': return '.ord %d'%t[1]
    if k=='ptrc': return '.ptrc %d'%t[1]
    if k=='item': return '.item %d %d'%(t[1],t[2])
    return '.'+k
def phl(p):
    if p[0]=='swp': return '(.swp %d %d %d)'%(p[1],p[2],p[3])
    return '(.%s %d)'%(p[0],p[1])
def lst(d): return '[' + ', '.join('(%d, %s)'%(k,ntl(v)) for k,v in sorted(d.items())) + ']'
def state(pc,v):
    p=v['ph']
    if p[0]=='swp' and not v.get('join'):
        x,y=NET[v['n']][p[1]]
        return 'SWd cfg %d %d %d'%(p[2],p[3],y-x)
    return 'SF cfg'
if __name__=='__main__':
    d=pickle.load(open(sys.argv[1],'rb'))
    mode=sys.argv[2]
    for pc,v in sorted(d.items()):
        h='%x'%pc
        if mode=='runs':
            print('sym_run run%s := run zesuImage netStops 400 0x%s (%s)'%(h,h,state(pc,v)))
        elif mode=='forms':
            print('def nf%s : Form Machine :=\n  netF 0x%s %d %s\n    %s\n    %s'%(h,h,v['n'],phl(v['ph']),lst(v['regs']),lst(v['slots'])))
