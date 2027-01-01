import VerifiedAlgorithms.Schedule
open VerifiedAlgorithms

example (x bonus : Nat) (xs : List Nat) :
    let old := (scores (x :: xs)).1
    let new := (scores ((x + bonus) :: xs)).1
    old ≤ new ∧ new ≤ old + bonus := by
  simp only [scores, List.foldr_cons, extend]
  omega

example : (scores [4, 7]).1 = (scores [6, 7]).1 := rfl
example : (scores [9, 7]).1 = (scores [4, 7]).1 + 2 := rfl
