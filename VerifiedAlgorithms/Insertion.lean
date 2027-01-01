import Std

/-! Chapter 5. Permutations protect repetitions. -/
namespace VerifiedAlgorithms

-- begin sortContract
def Ordered (xs : List Nat) : Prop :=
  xs.Pairwise (· ≤ ·)

def Sorts (xs ys : List Nat) : Prop :=
  Ordered ys ∧ ys.Perm xs

example (xs : List Nat) : Ordered ((fun _ => []) xs) :=
  List.Pairwise.nil

example : ¬ Sorts [2, 1, 2] [1, 1, 2] := by
  intro h
  have wrong := h.2.count_eq 2
  contradiction
-- end sortContract

-- begin program
def put (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x ≤ y then x :: y :: ys else y :: put x ys

def insertion : List Nat → List Nat
  | [] => []
  | x :: xs => put x (insertion xs)

example : insertion [5, 2, 5, 1] = [1, 2, 5, 5] := rfl
-- end program

-- begin content
theorem put_perm (x : Nat) (xs : List Nat) :
    (put x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    rw [put]
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap x y ys)
-- end content

-- begin head
theorem ordered_cons {x : Nat} {xs : List Nat} :
    Ordered (x :: xs) ↔ (∀ y ∈ xs, x ≤ y) ∧ Ordered xs :=
  List.pairwise_cons

theorem put_ordered (x : Nat) {xs : List Nat}
    (h : Ordered xs) :
    Ordered (put x xs) := by
  induction xs with
  | nil => exact List.pairwise_singleton _ _
  | cons y ys ih =>
    obtain ⟨lower, tail⟩ := ordered_cons.mp h
    rw [put]
    split
    · rename_i xy
      refine ordered_cons.mpr ⟨?_, h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | rest
      · exact xy
      · exact Nat.le_trans xy (lower z rest)
    · rename_i xy
      refine ordered_cons.mpr ⟨?_, ih tail⟩
      intro z hz
      have fromInput := (put_perm x ys).mem_iff.mp hz
      rcases List.mem_cons.mp fromInput with rfl | rest
      · omega
      · exact lower z rest
-- end head

-- begin insertionSorts
theorem insertion_sorts (xs : List Nat) :
    Sorts xs (insertion xs) := by
  induction xs with
  | nil => exact ⟨List.Pairwise.nil, .refl _⟩
  | cons x xs ih =>
    exact ⟨put_ordered x ih.1,
      (put_perm x (insertion xs)).trans (ih.2.cons x)⟩
-- end insertionSorts

-- begin consequences
theorem Sorts.inventory {xs ys : List Nat} (h : Sorts xs ys)
    (sku : Nat) :
    ys.count sku = xs.count sku ∧ ys.length = xs.length :=
  ⟨h.2.count_eq sku, h.2.length_eq⟩

example (xs : List Nat) :
    (insertion xs).count 5 = xs.count 5 :=
  ((insertion_sorts xs).inventory 5).1
-- end consequences

end VerifiedAlgorithms
