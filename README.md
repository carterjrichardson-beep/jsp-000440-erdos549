# Erdős Problem 549 (JSP-000440): a sorry-free Lean 4 disproof

## The problem

Erdős Problem 549 asks: if `T` is a tree that is bipartite with `k` vertices in one class and `2k`
in the other, is `R(T) = 4k − 1`?

The answer is **no**. Norin, Sun and Zhao (arXiv:1605.03612, 2016) showed asymptotically that the
double star with classes `k` and `2k` has `R(T) ≥ (4.2 − o(1))k`. This repo gives an explicit
counterexample at **k = 4**.

## Formal statement

The statement is copied verbatim from Formal Conjectures,
`FormalConjectures/ErdosProblems/549.lean`:

```lean
theorem erdos_549 :
    ¬ ∀ (k : ℕ) (hk : 2 ≤ k) (T : SimpleGraph (Fin k ⊕ Fin (2 * k))),
      T.IsTree →
      (∀ x₁ x₂, ¬ T.Adj (Sum.inl x₁) (Sum.inl x₂)) →
      (∀ y₁ y₂, ¬ T.Adj (Sum.inr y₁) (Sum.inr y₂)) →
      SimpleGraph.diagonalGraphRamsey T = 4 * k - 1
```

The definitions are also copied verbatim, with the Apache-2.0 notice, from FC's
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`:

```
diagonalGraphRamsey T = graphRamsey T T
                      = sInf { n | ∀ C : SimpleGraph (Fin n), T ⊑ C ∨ T ⊑ Cᶜ }
```

`C` is one colour class of `K_n` and `Cᶜ` is the other. Because `sInf ∅ = 0` for `ℕ`, the proof
only needs one fact: some 2-colouring of `K_{4k−1}` contains `T` in neither colour.
* If the set is nonempty, `sInf` is a member of it, so it can't be `4k − 1`.
* If the set is empty, the value is `0 ≠ 4k − 1`.

The proof never needs the existence of Ramsey numbers.

## The counterexample

* **k = 4.** `T` is the double star **S(7,3)** on `Fin 4 ⊕ Fin 8`, with
  `Adj (inl i) (inr j) ↔ i = 0 ∨ j = 0`. Vertex `inl 0` has 7 leaves plus `inr 0`; vertex `inr 0`
  has 3 leaves `inl 1..3`.
* **Colouring of K₁₅.** The red neighbourhoods below define the colouring; blue is the
  complement:

```
 0: 1 2 3 4 5 7 8 9      5: 0 1 2 6 7 8 13     10: 1 6 9 11 12 13 14
 1: 0 3 4 5 6 8 10       6: 1 3 5 7 10 12 14   11: 2 4 9 10 12 13 14
 2: 0 3 5 7 9 11 12      7: 0 2 4 5 6 9 13     12: 2 6 8 10 11 13 14
 3: 0 1 2 6 8 9 13       8: 0 1 3 4 5 12 14    13: 3 5 7 10 11 12 14
 4: 0 1 7 8 9 11 14      9: 0 2 3 4 7 10 11    14: 4 6 8 10 11 12 13
```

**Why there is no monochromatic S(7,3).** A copy of `T` in a graph `G` forces an edge `uv` with
`deg u ≥ 8` and `|N(u) ∪ N(v)| ≥ 12`, because every vertex of `T` is adjacent to one of the two
centres. This is lemma `copy_forces`.
* **Blue** has maximum degree 7, so it has no copy.
* **Red** has a single vertex of degree 8 (vertex 0). Every red edge at vertex 0 has
  `|N(0) ∪ N(v)| ≤ 11`.

Both finite checks are done by `decide` in the kernel. So `R(S(7,3)) ≥ 16 > 15 = 4·4 − 1`.

## Build and check

You need the Lean toolchain `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b…`. Both are
pinned in `lean-toolchain` and `lakefile.toml`.

```
lake exe cache get   # fetch Mathlib build cache
lake build           # builds Erdos549/Main.lean; prints the axioms
```

Or run `lake env lean Erdos549/Main.lean`.

Axioms output:

```
'Erdos549.erdos_549' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The proof uses no `sorry`, `admit`, `native_decide`, axiom declarations, or `set_option`.

`extras/Erdos549WithFC.lean` is the same proof, except that it imports FC's own `graphRamsey` and
`diagonalGraphRamsey` instead of the verbatim copy. It compiles in the verifier's FC workspace,
with the same axioms.

## Files

* `Erdos549/Main.lean`: the proof (231 lines).
* `SEARCH.md`: the computer search, listing every `(k, T)` tried.
* `search/`: SAT search and verification scripts, plus the found colourings for k = 4 and k = 5.
* `PROVENANCE.md`: the sources used.

## References

* S. Norin, Y. R. Sun, Y. Zhao, *Asymptotics of Ramsey numbers of double stars*,
  arXiv:1605.03612 (2016). This is the mathematical solution.
* Formal Conjectures, `FormalConjectures/ErdosProblems/549.lean` (google-deepmind/formal-conjectures).
* S. A. Burr, *Generalized Ramsey theory for graphs — a survey* (1974).
* [erdosproblems.com/549](https://www.erdosproblems.com/549)
