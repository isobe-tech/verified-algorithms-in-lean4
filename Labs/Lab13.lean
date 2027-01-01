import VerifiedAlgorithms.Paths
open VerifiedAlgorithms.Road

example (g : Graph) (s u v d fee : Nat) (xs : List Nat)
    (paid : follow g (s, 0) xs = some (u, d)) :
    follow g (s, 0) (xs ++ [v]) = some (v, d + fee) ↔
      edge g u v = some fee := by
  rw [follow_append, paid]
  change follow g (u, d) [v] = some (v, d + fee) ↔ _
  cases link : edge g u v <;> simp [follow, link]

example : follow town (0, 0) ([2, 1] ++ [3]) =
    some (3, 3 + 2) := rfl
