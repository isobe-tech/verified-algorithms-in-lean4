import VerifiedAlgorithms.Merge

/-! Chapter 7. The pivot is removed exactly once. Its equals stay on the right. -/
namespace VerifiedAlgorithms

-- begin loss
def strictBuckets (p : Nat) (xs : List Nat) : List Nat :=
  xs.filter (· < p) ++ p :: xs.filter (p < ·)

example : strictBuckets 3 [1, 3, 4, 3] = [1, 3, 4] := rfl
example : ¬ Sorts [3, 1, 3, 4, 3]
    (strictBuckets 3 [1, 3, 4, 3]) := by
  intro h
  have wrong := (h.inventory 3).1
  contradiction
-- end loss

-- begin halves
def below (p : Nat) (xs : List Nat) := xs.filter (· < p)
def rest (p : Nat) (xs : List Nat) :=
  xs.filter (fun x => !(x < p))

theorem split_perm (p : Nat) (xs : List Nat) :
    (below p xs ++ p :: rest p xs).Perm (p :: xs) := by
  apply List.perm_middle.trans
  exact (List.filter_append_perm
      (fun x => decide (x < p)) xs).cons p
-- end halves

-- begin quick
def pivotSort : List Nat → List Nat
  | [] => []
  | p :: xs =>
      pivotSort (below p xs) ++ p :: pivotSort (rest p xs)
termination_by input => input.length
decreasing_by
  · exact Nat.lt_succ_of_le (List.length_filter_le _ _)
  · exact Nat.lt_succ_of_le (List.length_filter_le _ _)

example : pivotSort [3, 1, 3, 4, 3] = [1, 3, 3, 3, 4] := by
  decide +kernel
-- end quick

-- begin join
theorem join_pivot {p : Nat} {xs l r : List Nat}
    (hl : Sorts (below p xs) l) (hr : Sorts (rest p xs) r) :
    Sorts (p :: xs) (l ++ p :: r) := by
  have small : ∀ z ∈ l, z < p := by
    intro z hz
    have mem := hl.2.mem_iff.mp hz
    simpa [below] using (List.mem_filter.mp mem).2
  have big : ∀ z ∈ r, p ≤ z := by
    intro z hz
    have mem := hr.2.mem_iff.mp hz
    simpa [rest] using (List.mem_filter.mp mem).2
  constructor
  · refine List.pairwise_append.mpr
      ⟨hl.1, ordered_cons.mpr ⟨big, hr.1⟩, ?_⟩
    intro x hx
    exact lower_all (Nat.le_of_lt (small x hx)) big
  · exact (hl.2.append (hr.2.cons p)).trans (split_perm p xs)
-- end join

-- begin proof
theorem pivot_sorts (input : List Nat) :
    Sorts input (pivotSort input) := by
  cases input with
  | nil =>
    rw [pivotSort]
    exact ⟨List.Pairwise.nil, .refl _⟩
  | cons p xs =>
    rw [pivotSort]
    exact join_pivot (pivot_sorts (below p xs))
      (pivot_sorts (rest p xs))
termination_by input.length
decreasing_by
  · exact Nat.lt_succ_of_le (List.length_filter_le _ _)
  · exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem pivot_count (x : Nat) (xs : List Nat) :
    (pivotSort xs).count x = xs.count x :=
  ((pivot_sorts xs).inventory x).1
-- end proof

-- begin agreement
theorem Sorts.unique {xs ys zs : List Nat}
    (y : Sorts xs ys) (z : Sorts xs zs) : ys = zs :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
    y.1 z.1 (y.2.trans z.2.symm)

theorem same_output (xs : List Nat) :
    pivotSort xs = insertion xs ∧
      pivotSort xs = halveSort xs :=
  ⟨(pivot_sorts xs).unique (insertion_sorts xs),
   (pivot_sorts xs).unique (halveSort_sorts xs)⟩
-- end agreement

end VerifiedAlgorithms
