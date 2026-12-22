/-
The two definitions in the section marked "Copied verbatim from Formal Conjectures"
(`SimpleGraph.graphRamsey`, `SimpleGraph.diagonalGraphRamsey`) and the statement of
`Erdos549.erdos_549` are taken verbatim from google-deepmind/formal-conjectures
(files FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean and
FormalConjectures/ErdosProblems/549.lean), which carry the following notice:

  Copyright 2026 The Formal Conjectures Authors.

  Licensed under the Apache License, Version 2.0 (the "License");
  you may not use this file except in compliance with the License.
  You may obtain a copy of the License at

      https://www.apache.org/licenses/LICENSE-2.0

  Unless required by applicable law or agreed to in writing, software
  distributed under the License is distributed on an "AS IS" BASIS,
  WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
  See the License for the specific language governing permissions and
  limitations under the License.

Everything else in this file (the counterexample and the proof) is original.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat

/-! ## Copied verbatim from Formal Conjectures -/

namespace SimpleGraph

/--
The two-color Ramsey number `graphRamsey G H` is the minimum number of vertices `n`
such that every 2-coloring of the edges of the complete graph on `n` vertices contains
a copy of `G` in the first color or a copy of `H` in the second color.

A 2-coloring of the complete graph on `Fin n` is represented by a graph `C` (the edges of the
first color) and its complement `Cᶜ` (the edges of the second color).
-/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- The diagonal graph Ramsey number `R(G, G)`. -/
noncomputable def diagonalGraphRamsey {α : Type*} [Fintype α] (G : SimpleGraph α) : ℕ :=
  graphRamsey G G

end SimpleGraph

/-! ## The counterexample (original work) -/

namespace Erdos549

open SimpleGraph Finset

/-! ### The tree: the double star `S(7,3)` with bipartition classes of sizes `4` and `8`.

`Sum.inl 0` is the centre with `7` leaves `Sum.inr 1, …, Sum.inr 7`;
`Sum.inr 0` is the centre with `3` leaves `Sum.inl 1, Sum.inl 2, Sum.inl 3`;
the two centres are adjacent. -/

/-- Adjacency of the double star (as a relation from the left class to the right class). -/
def dsRel : Fin 4 ⊕ Fin (2 * 4) → Fin 4 ⊕ Fin (2 * 4) → Prop
  | Sum.inl i, Sum.inr j => i = 0 ∨ j = 0
  | Sum.inr j, Sum.inl i => i = 0 ∨ j = 0
  | _, _ => False

instance : DecidableRel dsRel := fun x y => by
  rcases x with i | j <;> rcases y with i' | j' <;> unfold dsRel <;> infer_instance

/-- The double star `S(7,3)` on `Fin 4 ⊕ Fin (2 * 4)`. -/
def T : SimpleGraph (Fin 4 ⊕ Fin (2 * 4)) where
  Adj := dsRel
  symm := ⟨fun x y h => by
    rcases x with i | j <;> rcases y with i' | j' <;> simp_all [dsRel]⟩
  loopless := ⟨fun x h => by
    rcases x with i | j <;> simp [dsRel] at h⟩

instance : DecidableRel T.Adj := inferInstanceAs (DecidableRel dsRel)

theorem T_adj_inl_inr (i : Fin 4) (j : Fin (2 * 4)) :
    T.Adj (Sum.inl i) (Sum.inr j) ↔ i = 0 ∨ j = 0 := Iff.rfl

theorem T_left : ∀ x₁ x₂, ¬ T.Adj (Sum.inl x₁) (Sum.inl x₂) := fun _ _ h => h

theorem T_right : ∀ y₁ y₂, ¬ T.Adj (Sum.inr y₁) (Sum.inr y₂) := fun _ _ h => h

/-- Every vertex is adjacent to one of the two centres. -/
theorem T_adj_centre (x : Fin 4 ⊕ Fin (2 * 4)) :
    T.Adj (Sum.inr 0) x ∨ T.Adj (Sum.inl 0) x := by
  rcases x with i | j
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)

theorem T_connected : T.Connected := by
  have h : ∀ x, T.Reachable (Sum.inl 0) x := by
    have h0 : T.Adj (Sum.inl 0) (Sum.inr 0) := Or.inl rfl
    intro x
    rcases T_adj_centre x with hx | hx
    · exact h0.reachable.trans hx.reachable
    · exact hx.reachable
  exact ⟨fun x y => (h x).symm.trans (h y)⟩

theorem T_card_edges : Nat.card T.edgeSet = 11 := by
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  have h22 : 2 * #T.edgeFinset = 22 := by
    rw [two_mul_card_edgeFinset]
    decide
  omega

theorem T_isTree : T.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨T_connected, ?_⟩
  rw [T_card_edges, Nat.card_eq_fintype_card]
  rfl

/-! ### Structural lemma: a copy of `T` forces an edge `uv` with `deg u ≥ 8` and
`|N(u) ∪ N(v)| ≥ 12`. -/

theorem copy_forces {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hT : T.IsContained G) :
    ∃ u v, G.Adj u v ∧ 8 ≤ #(univ.filter (G.Adj u ·)) ∧
      12 ≤ #(univ.filter (G.Adj u ·) ∪ univ.filter (G.Adj v ·)) := by
  obtain ⟨f⟩ := hT
  refine ⟨f (Sum.inl 0), f (Sum.inr 0), f.toHom.map_adj (Or.inl rfl), ?_, ?_⟩
  · -- the 8 right-class vertices are all adjacent to `Sum.inl 0`
    have hsub : univ.image (fun j : Fin (2 * 4) => f (Sum.inr j)) ⊆
        univ.filter (G.Adj (f (Sum.inl 0)) ·) := by
      intro w hw
      obtain ⟨j, -, rfl⟩ := mem_image.mp hw
      exact mem_filter.mpr ⟨mem_univ _, f.toHom.map_adj (Or.inl rfl)⟩
    have hinj : Function.Injective (fun j : Fin (2 * 4) => f (Sum.inr j)) :=
      fun a b h => Sum.inr_injective (f.injective h)
    have := card_le_card hsub
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this
    exact this
  · -- all 12 vertices are adjacent to one of the two centres
    have hsub : univ.image f ⊆
        univ.filter (G.Adj (f (Sum.inl 0)) ·) ∪ univ.filter (G.Adj (f (Sum.inr 0)) ·) := by
      intro w hw
      obtain ⟨x, -, rfl⟩ := mem_image.mp hw
      rcases T_adj_centre x with hx | hx
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, f.toHom.map_adj hx⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, f.toHom.map_adj hx⟩)
    have := card_le_card hsub
    rw [card_image_of_injective _ (by exact f.injective), card_univ] at this
    exact this

/-! ### The colouring of `K₁₅`.

Vertex `i` is joined in the first colour ("red") to the vertices whose bits are set in
`redNbr i`. Red neighbourhoods:
```
 0: 1 2 3 4 5 7 8 9      5: 0 1 2 6 7 8 13     10: 1 6 9 11 12 13 14
 1: 0 3 4 5 6 8 10       6: 1 3 5 7 10 12 14   11: 2 4 9 10 12 13 14
 2: 0 3 5 7 9 11 12      7: 0 2 4 5 6 9 13     12: 2 6 8 10 11 13 14
 3: 0 1 2 6 8 9 13       8: 0 1 3 4 5 12 14    13: 3 5 7 10 11 12 14
 4: 0 1 7 8 9 11 14      9: 0 2 3 4 7 10 11    14: 4 6 8 10 11 12 13
```
-/

/-- Red neighbourhoods as bitmasks. -/
def redNbr (i : Fin 15) : ℕ :=
  [958, 1401, 6825, 9031, 19331, 8647, 21674, 8821, 20539, 3229, 31298, 30228, 27972,
    23720, 15696].getD i 0

theorem redNbr_symm : ∀ i j : Fin 15, (redNbr i).testBit j = (redNbr j).testBit i := by
  decide

theorem redNbr_irrefl : ∀ i : Fin 15, (redNbr i).testBit i = false := by
  decide

/-- The red colour class. The blue colour class is its complement. -/
def red : SimpleGraph (Fin 15) where
  Adj i j := (redNbr i).testBit j = true
  symm := ⟨fun i j h => by simpa [redNbr_symm j i] using h⟩
  loopless := ⟨fun i h => by simp [redNbr_irrefl i] at h⟩

instance : DecidableRel red.Adj := fun i j =>
  inferInstanceAs (Decidable ((redNbr i).testBit j = true))

/-- Red: no edge satisfies the condition of `copy_forces`. -/
theorem red_check : ∀ u v : Fin 15, red.Adj u v → 8 ≤ #(univ.filter (red.Adj u ·)) →
    #(univ.filter (red.Adj u ·) ∪ univ.filter (red.Adj v ·)) < 12 := by
  decide

/-- Blue: every vertex has blue degree at most `7`. -/
theorem blue_check : ∀ u : Fin 15, #(univ.filter (redᶜ.Adj u ·)) < 8 := by
  decide

theorem no_red_copy : ¬ T.IsContained red := by
  intro h
  obtain ⟨u, v, huv, hu, huv'⟩ := copy_forces red h
  exact absurd huv' (not_le.mpr (red_check u v huv hu))

theorem no_blue_copy : ¬ T.IsContained redᶜ := by
  intro h
  obtain ⟨u, -, -, hu, -⟩ := copy_forces redᶜ h
  exact absurd hu (not_le.mpr (blue_check u))

/-- The colouring `red` of `K₁₅` witnesses `15 ∉ {n | every 2-colouring of K_n has a
monochromatic T}`, hence `R(T) ≠ 15 = 4 * 4 - 1`. -/
theorem diagonalGraphRamsey_T_ne : diagonalGraphRamsey T ≠ 4 * 4 - 1 := by
  intro h
  set S := { n : ℕ | ∀ (C : SimpleGraph (Fin n)), T.IsContained C ∨ T.IsContained Cᶜ }
  have h15 : (15 : ℕ) ∉ S := fun hm => by
    rcases hm red with h1 | h1
    · exact no_red_copy h1
    · exact no_blue_copy h1
  have hS : sInf S = 15 := h
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he, Nat.sInf_empty] at hS
    exact absurd hS (by decide)
  · exact h15 (hS ▸ Nat.sInf_mem hne)

/-! ## The Formal Conjectures statement -/

theorem erdos_549 :
    ¬ ∀ (k : ℕ) (hk : 2 ≤ k) (T : SimpleGraph (Fin k ⊕ Fin (2 * k))),
      T.IsTree →
      (∀ x₁ x₂, ¬ T.Adj (Sum.inl x₁) (Sum.inl x₂)) →
      (∀ y₁ y₂, ¬ T.Adj (Sum.inr y₁) (Sum.inr y₂)) →
      SimpleGraph.diagonalGraphRamsey T = 4 * k - 1 := by
  intro h
  exact diagonalGraphRamsey_T_ne (h 4 (by decide) T T_isTree T_left T_right)

end Erdos549

#print axioms Erdos549.erdos_549
