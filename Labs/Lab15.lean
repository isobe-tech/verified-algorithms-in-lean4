import VerifiedAlgorithms.Dijkstra
open VerifiedAlgorithms.Road

example (g : Graph) (s v d : Nat) (unit : UnitEdges g) :
    (v, d) ∈ bfs g s ↔ (v, d) ∈ dijkstra g s := by
  rw [distance_iff]
  have report := bfs_correct s unit
  constructor
  · exact report.1 (v, d)
  · intro best
    obtain ⟨c, hit⟩ := report.2 v d best.1 best.1.listed
    have other := report.1 (v, c) hit
    have cd : c = d := Nat.le_antisymm
      (other.2 d best.1) (best.2 c other.1)
    exact cd ▸ hit
