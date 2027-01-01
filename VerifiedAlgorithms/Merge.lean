import VerifiedAlgorithms.Insertion

/-! Chapter 6. Merging decreases the sum of lengths. Splitting decreases
    a single length in two separate recursive calls. -/
namespace VerifiedAlgorithms

-- begin merge
def weave : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys =>
    if x ≤ y then x :: weave xs (y :: ys)
    else y :: weave (x :: xs) ys
termination_by xs ys => xs.length + ys.length
decreasing_by all_goals simp <;> omega

example : weave [1, 3, 5] [2, 3] = [1, 2, 3, 3, 5] := by
  decide +kernel
-- end merge

-- begin conservation
theorem weave_perm (xs ys : List Nat) :
    (weave xs ys).Perm (xs ++ ys) := by
  cases xs with
  | nil => simp [weave]
  | cons x xs =>
    cases ys with
    | nil => simp [weave]
    | cons y ys =>
      rw [weave]
      split
      · exact (weave_perm xs (y :: ys)).cons x
      · exact ((weave_perm (x :: xs) ys).cons y).trans
          List.perm_middle.symm
termination_by xs.length + ys.length
decreasing_by all_goals simp <;> omega
-- end conservation

-- begin prepend
theorem prepend_weave {x : Nat} {xs ys : List Nat}
    (left : ∀ z ∈ xs, x ≤ z) (right : ∀ z ∈ ys, x ≤ z)
    (tail : Ordered (weave xs ys)) :
    Ordered (x :: weave xs ys) := by
  refine ordered_cons.mpr ⟨?_, tail⟩
  intro z hz
  have member := (weave_perm xs ys).mem_iff.mp hz
  exact (List.mem_append.mp member).elim (left z) (right z)

theorem lower_all {x y : Nat} {ys : List Nat} (xy : x ≤ y)
    (lower : ∀ z ∈ ys, y ≤ z) : ∀ z ∈ y :: ys, x ≤ z := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | rest
  · exact xy
  · exact Nat.le_trans xy (lower z rest)
-- end prepend

-- begin ordering
theorem weave_ordered {xs ys : List Nat}
    (hx : Ordered xs) (hy : Ordered ys) :
    Ordered (weave xs ys) := by
  cases xs with
  | nil => simpa [weave] using hy
  | cons x xs =>
    cases ys with
    | nil => simpa [weave] using hx
    | cons y ys =>
      obtain ⟨lx, tx⟩ := ordered_cons.mp hx
      obtain ⟨ly, ty⟩ := ordered_cons.mp hy
      rw [weave]
      split
      · rename_i xy
        exact prepend_weave lx (lower_all xy ly)
          (weave_ordered tx hy)
      · rename_i xy
        exact prepend_weave (lower_all (by omega) lx) ly
          (weave_ordered hx ty)
termination_by xs.length + ys.length
decreasing_by all_goals subst_vars; simp
-- end ordering

-- begin halves
theorem parts_shrink (xs : List Nat) (h : ¬ xs.length < 2) :
    (xs.take (xs.length / 2)).length < xs.length ∧
    (xs.drop (xs.length / 2)).length < xs.length := by
  rw [List.length_take, List.length_drop]
  omega

def halveSort (xs : List Nat) : List Nat :=
  if h : xs.length < 2 then xs
  else
    let m := xs.length / 2
    weave (halveSort (xs.take m)) (halveSort (xs.drop m))
termination_by xs.length
decreasing_by
  · exact (parts_shrink xs h).1
  · exact (parts_shrink xs h).2
-- end halves

-- begin full
theorem halveSort_sorts (xs : List Nat) :
    Sorts xs (halveSort xs) := by
  rw [halveSort]
  split
  · rename_i tiny
    refine ⟨?_, .refl _⟩
    cases xs with
    | nil => exact List.Pairwise.nil
    | cons x xs =>
      cases xs with
      | nil => exact List.pairwise_singleton _ _
      | cons => simp at tiny; omega
  · let m := xs.length / 2
    have l := halveSort_sorts (xs.take m)
    have r := halveSort_sorts (xs.drop m)
    refine ⟨weave_ordered l.1 r.1, ?_⟩
    have p := (weave_perm _ _).trans (l.2.append r.2)
    rw [List.take_append_drop] at p
    exact p
termination_by xs.length
decreasing_by
  · exact (parts_shrink xs (by assumption)).1
  · exact (parts_shrink xs (by assumption)).2
-- end full

-- begin reverse
example : (weave [3, 1] [2]).Perm ([3, 1] ++ [2]) :=
  weave_perm _ _

example : ¬ Ordered (weave [3, 1] [2]) := by
  simp [weave, Ordered]

example : halveSort [4, 1, 4, 2, 1] = [1, 1, 2, 4, 4] := by
  decide +kernel
-- end reverse

end VerifiedAlgorithms
