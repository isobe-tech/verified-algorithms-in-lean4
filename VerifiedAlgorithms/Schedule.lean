import Std

/-! Chapter 12. A value is optimal when it is both achievable and an upper bound. -/
namespace VerifiedAlgorithms

-- begin feasible
inductive Earn : List Nat → Nat → Prop
  | endOfDay : Earn [] 0
  | skip {xs v} (x : Nat) (p : Earn xs v) : Earn (x :: xs) v
  | choose {xs : List Nat} {v} (x : Nat)
      (p : Earn xs.tail v) :
      Earn (x :: xs) (x + v)

example : Earn [4, 7, 4] 8 :=
  .choose (xs := [7, 4]) 4 (.choose (xs := []) 4 .endOfDay)
-- end feasible

-- begin reference
def exhaustive : List Nat → Nat
  | [] => 0
  | x :: xs => max (exhaustive xs) (x + exhaustive xs.tail)
termination_by input => input.length
decreasing_by all_goals simp <;> omega

example : exhaustive [4, 7, 4] = 8 := by decide +kernel
-- end reference

-- begin bound
theorem Earn.bound {xs : List Nat} {v : Nat} (p : Earn xs v) :
    v ≤ exhaustive xs := by
  induction p with
  | endOfDay => simp [exhaustive]
  | skip x p ih =>
    rw [exhaustive]
    exact Nat.le_trans ih (Nat.le_max_left _ _)
  | choose x p ih =>
    rw [exhaustive]
    exact Nat.le_trans (Nat.add_le_add_left ih x)
      (Nat.le_max_right _ _)
-- end bound

-- begin attain
theorem achievable (xs : List Nat) :
    Earn xs (exhaustive xs) := by
  cases xs with
  | nil =>
    rw [exhaustive]
    exact .endOfDay
  | cons x xs =>
    rw [exhaustive]
    by_cases h : exhaustive xs ≤ x + exhaustive xs.tail
    · rw [Nat.max_eq_right h]
      exact .choose x (achievable xs.tail)
    · rw [Nat.max_eq_left (by omega)]
      exact .skip x (achievable xs)
termination_by xs.length
decreasing_by all_goals subst_vars; simp <;> omega
-- end attain

-- begin pair
def extend (x : Nat) (r : Nat × Nat) : Nat × Nat :=
  (max r.1 (x + r.2), r.1)

def scores (xs : List Nat) : Nat × Nat :=
  xs.foldr extend (0, 0)

example : scores [4, 7, 4] = (8, 7) := rfl
example : scores [8, 1, 1, 8] = (16, 9) := rfl
-- end pair

-- begin refinement
theorem scores_correct (xs : List Nat) :
    scores xs = (exhaustive xs, exhaustive xs.tail) := by
  induction xs with
  | nil => simp [scores, exhaustive]
  | cons x xs ih =>
    change extend x (scores xs) = _
    rw [ih, exhaustive]
    rfl

theorem optimum (xs : List Nat) :
    Earn xs (scores xs).1 ∧
      ∀ v, Earn xs v → v ≤ (scores xs).1 := by
  rw [scores_correct]
  exact ⟨achievable xs, fun _ p => p.bound⟩
-- end refinement

-- begin iterate
def runRight (xs : List Nat) : Nat × Nat :=
  xs.reverse.foldl (fun state x => extend x state) (0, 0)

theorem runRight_eq (xs : List Nat) :
    runRight xs = scores xs := by
  simp [runRight, scores, List.foldl_reverse]
-- end iterate

end VerifiedAlgorithms
