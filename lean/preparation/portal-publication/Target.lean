import Mathlib

/-- An undirected edge with its smaller endpoint first. -/
def dikoMazakOrderedEdge {n : ℕ} (u v : Fin n) : Fin n × Fin n :=
  if u ≤ v then (u, v) else (v, u)

/-- An exact edge partition into simple even cycles, with disjoint cycles in each color. -/
def dikoMazakHasColoredECD {n : ℕ} (edges : Finset (Fin n × Fin n)) (k : ℕ) : Prop :=
  ∃ (count : ℕ) (extra : Fin count → ℕ)
    (vertex : (i : Fin count) → Fin (extra i + 4) → Fin n) (color : Fin count → Fin k),
    let cycleVertices (i : Fin count) := Finset.univ.image (vertex i)
    let cycleEdges (i : Fin count) := Finset.univ.image fun j =>
      dikoMazakOrderedEdge (vertex i j) (vertex i (finRotate (extra i + 4) j))
    (∀ i, Even (extra i + 4) ∧ Function.Injective (vertex i)) ∧
    Finset.univ.biUnion cycleEdges = edges ∧
    (∀ i j, i ≠ j → Disjoint (cycleEdges i) (cycleEdges j)) ∧
    (∀ i j, i ≠ j → color i = color j → Disjoint (cycleVertices i) (cycleVertices j))

/-- The degree-six case of Diko and Mazák's Question 2. -/
def wishpool_target_prop : Prop :=
  ∃ (n : ℕ) (edges : Finset (Fin n × Fin n)) (G : SimpleGraph (Fin n))
    (adj : DecidableRel G.Adj),
    letI : DecidableRel G.Adj := adj
    (∀ e ∈ edges, e.1 < e.2) ∧
    (∀ u v, G.Adj u v ↔ dikoMazakOrderedEdge u v ∈ edges) ∧
    G.Connected ∧ (∀ v, (G.neighborFinset v).card = 6) ∧
    (∃ k : ℕ, dikoMazakHasColoredECD edges k) ∧ ¬ dikoMazakHasColoredECD edges 4
