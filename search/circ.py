# circulant G on Z_N, N=4k-1: min degree >= 2k-1 (so even degree >= 2k), closed-nbhd union <= 3k-1 on edges
import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
def run(k):
    N=4*k-1; H=(N-1)//2
    pool=IDPool(); s=Cadical153()
    d=lambda i: pool.id(('d',i))  # distance i in 1..H in S
    def inS(x):
        x%=N; 
        if x==0: return None
        return d(min(x,N-x))
    for i in range(1,H+1): d(i)
    # |S| = 2*sum d >= 2k  => sum d >= k
    c=CardEnc.atleast([d(i) for i in range(1,H+1)], bound=k, vpool=pool, encoding=EncType.seqcounter)
    for cl in c.clauses: s.add_clause(cl)
    # for each s in 1..H: if d(s): |{0}∪S ∪ (s+{0}∪S)| <= 3k-1, elements x≠0,s : in iff inS(x) or inS(x-s)
    for sd in range(1,H+1):
        ys=[]
        for x in range(N):
            if x in (0,sd): continue
            y=pool.id(('y',sd,x)); ys.append(y)
            a=inS(x); b=inS(x-sd)
            s.add_clause([-a,y]); s.add_clause([-b,y])
        c=CardEnc.atmost(ys, bound=3*k-3, vpool=pool, encoding=EncType.seqcounter)
        g=d(sd)
        for cl in c.clauses: s.add_clause(cl+[-g])
    if s.solve():
        m=set(l for l in s.get_model() if l>0)
        return [i for i in range(1,H+1) if d(i) in m]
    return None
for k in range(int(sys.argv[1]), int(sys.argv[2])+1):
    print(k, 4*k-1, run(k), flush=True)
