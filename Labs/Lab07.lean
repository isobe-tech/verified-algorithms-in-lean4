import VerifiedAlgorithms.Pivot
open VerifiedAlgorithms

example (p : Nat) (xs : List Nat) :
    (pivotSort (p :: xs))[(below p xs).length]? =
      some p := by
  have size := (pivot_sorts (below p xs)).2.length_eq
  rw [pivotSort, ← size]
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

example : (pivotSort [3, 1, 3, 4, 3])[1]? = some 3 := by
  decide +kernel
