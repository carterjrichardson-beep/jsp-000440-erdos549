import sys, itertools, time
from pysat.solvers import Cadical153

def double_star(a, b):
    # centre 0 with a leaves, centre 1 with b leaves; returns edge list on a+b+2 vertices
    E=[(0,1)]; n=2
    for _ in range(a): E.append((0,n)); n+=1
    for _ in range(b): E.append((1,n)); n+=1
    return n,E

def find_copy(nT, ET, N, adj):
    # adj: list of sets (colour graph on N). Return dict tree-vertex->host or None
    tadj=[[] for _ in range(nT)]
    for x,y in ET: tadj[x].append(y); tadj[y].append(x)
    root=max(range(nT), key=lambda v: len(tadj[v]))
    order=[root]; par={root:None}
    for v in order:
        for w in sorted(tadj[v], key=lambda w:-len(tadj[w])):
            if w not in par: par[w]=v; order.append(w)
    deg=[len(t) for t in tadj]
    img={}; used=set()
    def rec(i):
        if i==nT: return True
        t=order[i]
        cands = range(N) if par[t] is None else adj[img[par[t]]]
        for h in cands:
            if h in used or len(adj[h])<deg[t]: continue
            img[t]=h; used.add(h)
            if rec(i+1): return True
            used.discard(h); del img[t]
        return False
    return dict(img) if rec(0) else None

def search(nT, ET, N, timeout=None, verbose=False):
    var={}
    for i,j in itertools.combinations(range(N),2): var[(i,j)]=len(var)+1
    def v(i,j): return var[(min(i,j),max(i,j))]
    s=Cadical153()
    s.add_clause([v(0,1)])  # symmetry: edge 01 red
    it=0; t0=time.time()
    while True:
        if not s.solve(): return None, it
        m=set(l for l in s.get_model() if l>0)
        found=False
        for colour in (True,False):
            adj=[set() for _ in range(N)]
            for (i,j),x in var.items():
                if (x in m)==colour: adj[i].add(j); adj[j].add(i)
            c=find_copy(nT,ET,N,adj)
            if c:
                lits=[v(c[x],c[y]) for x,y in ET]
                s.add_clause([-l for l in lits] if colour else lits)
                found=True
        it+=1
        if not found:
            return {e for e,x in var.items() if x in m}, it
        if verbose and it%500==0: print(it, time.time()-t0, flush=True)

if __name__=="__main__":
    k=int(sys.argv[1]); a=int(sys.argv[2]); b=int(sys.argv[3])
    nT,ET=double_star(a,b); assert nT==3*k
    N=4*k-1
    t=time.time(); red,it=search(nT,ET,N,verbose=True)
    print("k",k,"S(%d,%d)"%(a,b),"N",N,"iters",it,"time %.1f"%(time.time()-t), "RESULT", "UNSAT" if red is None else "SAT")
    if red is not None: print(sorted(red))
