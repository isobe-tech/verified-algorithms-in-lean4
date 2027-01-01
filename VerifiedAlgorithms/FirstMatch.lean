import Std

/-! Chapter 1. An index into a list is zero-based. -/
namespace VerifiedAlgorithms

-- begin search
def firstIndex (key : Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs =>
    if x = key then some 0
    else (firstIndex key xs).map Nat.succ
-- end search

-- begin witnesses
example : firstIndex 7 [4, 7, 4, 9, 7] = some 1 := by decide
example : firstIndex 8 [4, 7, 4, 9, 7] = none := by decide
example : firstIndex 7 [] = none := by decide
example : firstIndex 7 [7, 7] = some 0 := by decide
-- end witnesses

-- begin specifications
def Hit (key : Nat) (xs : List Nat) (i : Nat) : Prop :=
  xs[i]? = some key

def First (key : Nat) (xs : List Nat) (i : Nat) : Prop :=
  xs[i]? = some key ∧ ∀ j, j < i → xs[j]? ≠ some key
-- end specifications

-- begin counterexample
example : Hit 7 [4, 7, 4, 9, 7] 4 := by rfl

example : ¬ First 7 [4, 7, 4, 9, 7] 4 := by
  intro h
  exact h.2 1 (by decide) (by decide)
-- end counterexample

-- begin none
theorem firstIndex_eq_none_iff (key : Nat) (xs : List Nat) :
    firstIndex key xs = none ↔ key ∉ xs := by
  induction xs with
  | nil => simp [firstIndex]
  | cons x xs ih =>
    by_cases h : x = key
    · subst x
      simp [firstIndex]
    · simp [firstIndex, h, Ne.symm h, ih]
-- end none

-- begin shift
theorem first_cons_succ (key x i : Nat) (xs : List Nat) :
    First key (x :: xs) (i + 1) ↔
      x ≠ key ∧ First key xs i := by
  constructor
  · rintro ⟨hit, earlier⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa using earlier 0 (Nat.zero_lt_succ i)
    · simpa using hit
    · intro j hj
      simpa using earlier (j + 1) (Nat.succ_lt_succ hj)
  · rintro ⟨hx, hit, earlier⟩
    refine ⟨?_, ?_⟩
    · simpa using hit
    · intro j hj
      cases j with
      | zero => simpa using hx
      | succ j =>
        simpa using earlier j (Nat.lt_of_succ_lt_succ hj)
-- end shift

-- begin some
theorem firstIndex_eq_some_iff (key : Nat) (xs : List Nat)
    (i : Nat) :
    firstIndex key xs = some i ↔ First key xs i := by
  induction xs generalizing i with
  | nil => simp [firstIndex, First]
  | cons x xs ih =>
    cases i with
    | zero =>
      by_cases h : x = key
      · simp [firstIndex, First, h]
      · simp [firstIndex, First, h]
    | succ i =>
      rw [first_cons_succ]
      by_cases h : x = key
      · simp [firstIndex, h]
      · simp [firstIndex, h, ← ih]
-- end some

-- begin unique
theorem First.unique {key i j : Nat} {xs : List Nat}
    (hi : First key xs i) (hj : First key xs j) : i = j := by
  have a := (firstIndex_eq_some_iff key xs i).mpr hi
  have b := (firstIndex_eq_some_iff key xs j).mpr hj
  exact Option.some.inj (a.symm.trans b)
-- end unique

end VerifiedAlgorithms
