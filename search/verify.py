import itertools, ast, sys
from search import find_copy, double_star
k=4; N=15
red=set(ast.literal_eval(open('colouring_k4.txt').read().splitlines()[1]))
nT,ET=double_star(7,3)
for col in (True,False):
    adj=[set() for _ in range(N)]
    for i,j in itertools.combinations(range(N),2):
        if ((i,j) in red)==col: adj[i].add(j); adj[j].add(i)
    print("red" if col else "blue", "degrees", sorted(len(a) for a in adj), "copy:", find_copy(nT,ET,N,adj))
    # exhaustive structural check
    bad=[(u,v) for u in range(N) for v in adj[u] if len(adj[u])>=8 and len(adj[v])>=4 and len((adj[u]|adj[v])-{u,v})>=10]
    print(" bad pairs", bad)
