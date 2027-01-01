import VerifiedAlgorithms.LowerBound
open VerifiedAlgorithms

example {a : Array Nat} (s : Increasing a)
    (k i : Nat) (hi : i < a.size) :
    a[i] = k ↔
      lowerBound a k ≤ i ∧ i < lowerBound a (k + 1) := by
  have lo := lowerBound_cut s k
  have up := lowerBound_cut s (k + 1)
  have before := lo.2.1 i hi
  have after := up.2.2 i hi
  constructor
  · intro hit
    omega
  · rintro ⟨left, right⟩
    have l := lo.2.2 i hi left
    have u := up.2.1 i hi right
    omega

example : lowerBound #[2, 7, 7, 7, 9] 8 = 4 :=
  by decide +kernel
