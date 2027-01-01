import VerifiedAlgorithms.Halving
open VerifiedAlgorithms

example (a b : Array Nat) (limit : Nat)
    (prior : ∀ k, probes a k ≤ limit)
    (growth : b.size ≤ 2 * a.size + 1) :
    ∀ k, probes b k ≤ limit + 1 := by
  have room := (all_keys_budget a limit).mp prior
  apply (all_keys_budget b (limit + 1)).mpr
  rw [Nat.pow_succ]
  omega

example : probes (Array.replicate 32 7) 0 = 6 :=
  by decide +kernel
