import VerifiedAlgorithms.Priority
open VerifiedAlgorithms

example (limit : Nat) {xs ys : List Nat} {m : Nat}
    (step : popMin xs = some (m, ys)) :
    m ≤ limit ↔ ∃ z ∈ xs, z ≤ limit := by
  have h := pop_correct step
  constructor
  · intro fits
    have mem : m ∈ xs := h.contents.mem_iff.mp (by simp)
    exact ⟨m, mem, fits⟩
  · rintro ⟨z, mem, fits⟩
    exact Nat.le_trans (h.least z mem) fits
