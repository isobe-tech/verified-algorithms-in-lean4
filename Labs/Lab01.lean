import VerifiedAlgorithms.FirstMatch
open VerifiedAlgorithms

def beforeCutoff (k n : Nat) (xs : List Nat) :=
  (firstIndex k xs).filter (fun i => decide (i < n))

example (k n i : Nat) (xs : List Nat) :
    beforeCutoff k n xs = some i ↔
      First k xs i ∧ i < n := by
  unfold beforeCutoff
  rw [Option.filter_eq_some_iff, firstIndex_eq_some_iff]
  simp

example : beforeCutoff 7 1 [4, 7, 7] = none := by decide
example : beforeCutoff 7 2 [4, 7, 7] = some 1 := by decide
