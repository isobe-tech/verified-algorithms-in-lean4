import VerifiedAlgorithms.Certificate
open VerifiedAlgorithms.Road

example (g : Graph) (s u t c w : Nat) (L : Label)
    (zero : L s = 0) (ok : localChecks g s L = true)
    (trip : Reach g s u c) (last : edge g u t = some w)
    (total : L t = c + w) : Best g s u c := by
  have row := List.all_eq_true.mp ok u trip.listed
  have entry := List.all_eq_true.mp row t (destination last)
  have localBound : L t ≤ L u + w := by
    simpa [respects, last] using entry
  refine ⟨trip, ?_⟩
  intro d other
  have lower := labels_lower zero ok other
  omega
