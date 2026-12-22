# Direct SAT model for two-colour K_N avoiding a monochromatic double star
# (centre u with a leaves adjacent to centre v with b leaves).
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import ITotalizer
from pysat.formula import IDPool

def solve(N, a, b, extra=None):
    pool=IDPool()
    def x(i,j): return pool.id(('x',min(i,j),max(i,j)))
    for i,j in itertools.combinations(range(N),2): x(i,j)
    s=Cadical153(); top=[pool.top]
    def tot(lits, ub):
        t=ITotalizer(lits=lits, ubound=ub, top_id=pool.top)
        pool.occupy(pool.top+1, t.top_id); pool.top=t.top_id
        for c in t.cnf.clauses: s.add_clause(c)
        return t.rhs  # rhs[j] true if sum >= j+1
    for sign in (1,-1):
        L=lambda i,j: sign*x(i,j)
        degge={}
        for u in range(N):
            r=tot([L(u,w) for w in range(N) if w!=u], a+1)
            degge[u]=r
        for u in range(N):
            for v in range(N):
                if u==v: continue
                zs=[]
                for w in range(N):
                    if w in (u,v): continue
                    z=pool.id(('z',sign,min(u,v),max(u,v),w))
                    # z >= L(u,w) or L(v,w)  (upward only)
                    s.add_clause([-L(u,w), z]); s.add_clause([-L(v,w), z])
                    zs.append(z)
                if u<v or True:
                    r=tot(zs, a+b)
                    s.add_clause([-L(u,v), -degge[u][a], -degge[v][b], -r[a+b-1]])
    if extra: 
        for c in extra(x): s.add_clause(c)
    t=time.time(); res=s.solve(); dt=time.time()-t
    if not res: return None, dt
    m=set(l for l in s.get_model() if l>0)
    return {(i,j) for i,j in itertools.combinations(range(N),2) if x(i,j) in m}, dt

if __name__=="__main__":
    k=int(sys.argv[1]); N=4*k-1
    red,dt=solve(N,2*k-1,k-1)
    print(f"k={k} N={N} S({2*k-1},{k-1}) time={dt:.1f}s", "UNSAT" if red is None else "SAT")
    if red is not None: print(sorted(red))
