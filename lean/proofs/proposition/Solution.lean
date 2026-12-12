-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.Graph.EvenCycleDecomposition.DikoMazakQuestionTwo

open D5.S3.Combinatorics.Graph.EvenCycleDecomposition

private theorem dikoMazak_hasColoredECD_iff {n : ℕ}
    (edges : Finset (Fin n × Fin n)) (k : ℕ) :
    dikoMazakHasColoredECD edges k ↔ CycleColoring.HasColoredEvenCycleDecomposition edges k := by
  constructor
  · rintro ⟨count, extra, vertex, color, h⟩
    exact ⟨{ count := count, cycle := fun i => ⟨extra i, vertex i⟩, color := color }, h⟩
  · rintro ⟨family, h⟩
    exact ⟨family.count, (fun i => (family.cycle i).extra),
      (fun i => (family.cycle i).vertex), family.color, h⟩

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨edges, G, adj, normalized, adjacent, connected, degree, five, noFour⟩ :=
    DikoMazakQuestionTwo.result
  exact ⟨138, edges, G, adj, normalized, adjacent, connected, degree,
    ⟨5, (dikoMazak_hasColoredECD_iff edges 5).mpr five⟩,
    fun h => noFour ((dikoMazak_hasColoredECD_iff edges 4).mp h)⟩
