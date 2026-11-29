PREF=True
def describe(vals):
    # vals: list of (value, sig)
    vs=set(v for v,_ in vals)
    if all(v[0] in('c','o') for v in vs) and PREF:
        for p in range(NN):
            if all(v[1]==sig[p] for v,sig in vals): return [('ord',p)]
    if len(vs)==1: return list(vs)
    return ['MULTI']
