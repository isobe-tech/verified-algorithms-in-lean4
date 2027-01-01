import VerifiedAlgorithms.FirstMatch

/-! Chapter 2. The second projection counts calls to the equality test
    in the source algorithm. It does not measure elapsed time. -/
namespace VerifiedAlgorithms

-- begin instrument
def measured (key : Nat) : List Nat → Option Nat × Nat
  | [] => (none, 0)
  | x :: xs =>
    if x = key then (some 0, 1)
    else
      let (answer, cost) := measured key xs
      (answer.map Nat.succ, cost + 1)
-- end instrument

-- begin examples
example : measured 7 [4, 7, 4, 9, 7] = (some 1, 2) :=
  by decide
example : measured 7 [7, 9, 7] = (some 0, 1) := by decide
example : measured 7 [4, 9, 7] = (some 2, 3) := by decide
example : measured 7 [4, 9, 8] = (none, 3) := by decide
example : measured 7 [] = (none, 0) := by decide
-- end examples

-- begin preservation
theorem measured_fst (key : Nat) (xs : List Nat) :
    (measured key xs).1 = firstIndex key xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = key
    · simp [measured, firstIndex, h]
    · simp [measured, firstIndex, h, ih]
-- end preservation

-- begin budget
def budget (n : Nat) : Option Nat → Nat
  | none => n
  | some i => i + 1

theorem budget_shift (n : Nat) (r : Option Nat) :
    budget (n + 1) (r.map Nat.succ) = budget n r + 1 := by
  cases r <;> rfl
-- end budget

-- begin exact
theorem measured_snd (key : Nat) (xs : List Nat) :
    (measured key xs).2 =
      budget xs.length (firstIndex key xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = key
    · simp [measured, firstIndex, h, budget]
    · simp [measured, firstIndex, h, ih, budget_shift]
-- end exact

-- begin applications
theorem cost_of_first {key i : Nat} {xs : List Nat}
    (h : First key xs i) : (measured key xs).2 = i + 1 := by
  rw [measured_snd, (firstIndex_eq_some_iff key xs i).mpr h]
  rfl

theorem cost_of_absence {key : Nat} {xs : List Nat}
    (h : key ∉ xs) : (measured key xs).2 = xs.length := by
  rw [measured_snd, (firstIndex_eq_none_iff key xs).mpr h]
  rfl
-- end applications

-- begin bound
theorem cost_le_length (key : Nat) (xs : List Nat) :
    (measured key xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    by_cases h : x = key
    · simp [measured, h]
    · simpa [measured, h] using ih
-- end bound

-- begin extension
theorem same_hit_cost {key i : Nat} {xs ys : List Nat}
    (hx : First key xs i) (hy : First key ys i) :
    (measured key xs).2 = (measured key ys).2 := by
  rw [cost_of_first hx, cost_of_first hy]
-- end extension

-- begin append
theorem append_of_mem (key : Nat) (xs ys : List Nat)
    (h : key ∈ xs) :
    firstIndex key (xs ++ ys) = firstIndex key xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : x = key
    · simp [firstIndex, hx]
    · have ht : key ∈ xs := by simpa [Ne.symm hx] using h
      simp [firstIndex, hx, ih ht]

theorem append_cost (key : Nat) (xs ys : List Nat)
    (h : key ∈ xs) :
    (measured key (xs ++ ys)).2 = (measured key xs).2 := by
  rw [measured_snd, measured_snd, append_of_mem key xs ys h]
  cases he : firstIndex key xs with
  | none =>
    exact ((firstIndex_eq_none_iff key xs).mp he h).elim
  | some i => rfl
-- end append

end VerifiedAlgorithms
