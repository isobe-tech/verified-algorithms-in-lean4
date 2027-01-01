import VerifiedAlgorithms.Breadth
open VerifiedAlgorithms.Road

example (g : Graph) (s u v d w : Nat) (unit : UnitEdges g)
    (served : (u, d) ∈ bfs g s)
    (road : edge g u v = some w) :
    ∃ c, (v, c) ∈ bfs g s ∧ c ≤ d + 1 := by
  have report := bfs_correct s unit
  have toU := (report.1 (u, d) served).1
  have toV := toU.hop road
  obtain ⟨c, hit⟩ := report.2 v (d + w) toV toV.listed
  have bound := (report.1 (v, c) hit).2 (d + w) toV
  exact ⟨c, hit, by simpa [unit u v w road] using bound⟩
