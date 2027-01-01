import VerifiedAlgorithms.Comparisons
open VerifiedAlgorithms

def failedTests (k : Nat) (xs : List Nat) : Nat :=
  let (hit, cost) := measured k xs
  if hit.isSome then cost - 1 else cost

example (k : Nat) (xs : List Nat) :
    failedTests k xs = (firstIndex k xs).getD xs.length := by
  simp only [failedTests, measured_fst, measured_snd]
  cases firstIndex k xs <;> simp [budget]

example : failedTests 7 [4, 7] = 1 := by decide
example : failedTests 7 [4, 8] = 2 := by decide
