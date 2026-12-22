# Provenance

This work was done clean-room. I did not open, search for, or read any existing Lean proof of
Erdős Problem 549. That includes the palomar-registry entry linked in the Formal Conjectures
file's `formal_proof` attribute, the JSP award PRs, and GitHub repos about Erdős 549.

## Sources used

* **Formal Conjectures** (google-deepmind/formal-conjectures, Apache-2.0):
  * `FormalConjectures/ErdosProblems/549.lean` at upstream commit
    `d4399c9755950c03b62b547218037120d8d73865`. Source of the theorem statement.
  * `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`. Source of the
    definitions of `graphRamsey` and `diagonalGraphRamsey`, copied verbatim with attribution.
    This file is identical in the verifier's vendored copy, commit `6adcbe13…`.
* **Mathlib** at `065356127b1dc0016f66b7283ce0ce2c4055aa55` (v4.35.0-rc2), with Lean
  `v4.35.0-rc2`. These are the versions in the verifier workspace.
* **S. Norin, Y. R. Sun, Y. Zhao, "Asymptotics of Ramsey numbers of double stars",
  arXiv:1605.03612.** Read for:
  * the double-star convention;
  * the copy criterion (Thm 2.4);
  * the Grossman–Harary–Klawe values quoted there (Thm 1.1);
  * the line-graph-of-K₇ construction.

  The paper does not contain the k = 4 colouring. That colouring was found by my own SAT search.
* **Own computation:** python-sat / CaDiCaL scripts in `search/`. See SEARCH.md.

## Proof

The Lean proof in `Erdos549/Main.lean` was written from scratch for this repo.
