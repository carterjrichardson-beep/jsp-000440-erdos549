# Search log

Goal: find `k ≥ 2`, a tree `T` with bipartition classes of sizes `k` and `2k`, and a 2-edge-colouring
of `K_{4k-1}` with no monochromatic copy of `T`. That colouring shows `R(T) ≠ 4k − 1`.

Tools: python-sat (CaDiCaL 1.5.3) from `~/erdos196/.venv`. The scripts are in `search/`.

## Notation

`S(a,b)` is the double star: a centre with `a` leaves joined to a centre with `b` leaves.
The only double star with bipartition `(k, 2k)` is `S(2k−1, k−1)`.

A graph `G` contains `S(a,b)` iff some edge `uv` has
`deg u ≥ a+1`, `deg v ≥ b+1`, and `|N(u) ∪ N(v) \ {u,v}| ≥ a+b`.

## Runs

| k | N = 4k−1 | tree | method | result |
|---|---|---|---|---|
| 2 | 7 | S(3,1) | lazy CEGAR (`search.py`): solve, find a mono copy by backtracking, block it | **UNSAT** (no colouring) |
| 2 | 7 | spider `b1,b2 – a1 – b3 – a2 – b4` (the only other (2,4) tree) | lazy CEGAR | **UNSAT** |
| 3 | 11 | S(5,2) | lazy CEGAR | stopped (> 2 min, too slow) |
| 3 | 11 | S(5,2) | direct cardinality encoding (`ds.py`) | timed out at 900 s. Not needed: Grossman–Harary–Klawe (n odd, m ≤ 2), as quoted in NSZ Thm 1.1, gives R(S(5,2)) = 11 = 4k−1 |
| 4 | 15 | S(7,3) | direct encoding (`ds.py`) | **SAT in 0.2 s** → counterexample |
| 5 | 19 | S(9,4) | direct encoding (`ds.py`) | **SAT in 4.4 s** → counterexample |
| 2–14 | 4k−1 | S(2k−1,k−1) | circulant colourings where one class has min degree ≥ 2k−1 and `|N[u] ∪ N[v]| ≤ 3k−1` on every edge (NSZ Thm 2.4 criterion; `circ.py`) | none for k ≤ 8 or k = 10–13; found for k = 9 and k = 14; script hit its 300 s cap at k = 15 |

Non-double-star trees for k = 3 were not searched, because k = 4 already gives a counterexample.

Separately, the NSZ blow-up of the line graph of `K_7`, with each vertex replaced by a 3-clique,
gives an explicit counterexample at k = 16 (63 vertices).

## The counterexample used in the Lean proof (k = 4, T = S(7,3), N = 15)

Red neighbourhoods (blue is the complement):

```
 0: 1 2 3 4 5 7 8 9      5: 0 1 2 6 7 8 13     10: 1 6 9 11 12 13 14
 1: 0 3 4 5 6 8 10       6: 1 3 5 7 10 12 14   11: 2 4 9 10 12 13 14
 2: 0 3 5 7 9 11 12      7: 0 2 4 5 6 9 13     12: 2 6 8 10 11 13 14
 3: 0 1 2 6 8 9 13       8: 0 1 3 4 5 12 14    13: 3 5 7 10 11 12 14
 4: 0 1 7 8 9 11 14      9: 0 2 3 4 7 10 11    14: 4 6 8 10 11 12 13
```

* **Red:** 7-regular except vertex 0, which has degree 8. For every red neighbour `v` of 0,
  `|N(0) ∪ N(v)| < 12`.
* **Blue:** maximum degree 7. A copy of S(7,3) needs a vertex of degree 8.

`search/verify.py` re-checks this colouring independently, with a generic backtracking
embedding search and with the structural condition.
