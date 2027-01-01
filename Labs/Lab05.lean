import VerifiedAlgorithms.Insertion
open VerifiedAlgorithms

def invoice (price : Nat → Nat) (xs : List Nat) :=
  (xs.map price).sum

example (price : Nat → Nat) {xs ys : List Nat}
    (h : Sorts xs ys) :
    invoice price ys = invoice price xs := by
  unfold invoice
  have p := h.2.map price
  generalize xs.map price = a, ys.map price = b at p ⊢
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y zs => simp [Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

example : invoice (fun k => 10 * k) [2, 1, 2] = 50 := rfl
