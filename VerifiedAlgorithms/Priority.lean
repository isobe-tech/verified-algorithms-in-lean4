import Std

/-! Chapter 11. Remove one occurrence of a minimum from an unordered list. -/
namespace VerifiedAlgorithms

-- begin contract
structure Removal (xs : List Nat) (m : Nat)
    (ys : List Nat) : Prop where
  contents : (m :: ys).Perm xs
  least : ∀ z ∈ xs, m ≤ z

example : ¬ Removal [3, 1, 1, 4] 1 [3, 4] := by
  intro h
  have wrong := h.contents.length_eq
  contradiction
-- end contract

-- begin candidates
def selectMin (x : Nat) : List Nat → Nat × List Nat
  | [] => (x, [])
  | y :: ys =>
    if x ≤ y then
      let r := selectMin x ys
      (r.1, y :: r.2)
    else
      let r := selectMin y ys
      (r.1, x :: r.2)

def popMin : List Nat → Option (Nat × List Nat)
  | [] => none
  | x :: xs => some (selectMin x xs)

example : popMin [3, 1, 1, 4] = some (1, [3, 1, 4]) := rfl
-- end candidates

-- begin putBack
theorem restore {x y m : Nat} {ys zs : List Nat}
    (xy : x ≤ y) (rec : Removal (x :: ys) m zs) :
    Removal (x :: y :: ys) m (y :: zs) := by
  constructor
  · exact (List.Perm.swap y m zs).trans
      ((rec.contents.cons y).trans (.swap x y ys))
  · have mx := rec.least x (by simp)
    intro z hz
    rcases List.mem_cons.mp hz with rfl | tail
    · exact mx
    rcases List.mem_cons.mp tail with rfl | rest
    · exact Nat.le_trans mx xy
    · exact rec.least z (by simp [rest])

theorem Removal.swapInput {x y m : Nat} {xs ys : List Nat}
    (h : Removal (x :: y :: xs) m ys) :
    Removal (y :: x :: xs) m ys := by
  have p := List.Perm.swap y x xs
  exact ⟨h.contents.trans p,
    fun z hz => h.least z (p.mem_iff.mpr hz)⟩
-- end putBack

-- begin selection
theorem select_correct (x : Nat) (xs : List Nat) :
    Removal (x :: xs) (selectMin x xs).1
      (selectMin x xs).2 := by
  induction xs generalizing x with
  | nil =>
    refine ⟨.refl _, ?_⟩
    simp [selectMin]
  | cons y ys ih =>
    rw [selectMin]
    split
    · rename_i xy
      exact restore xy (ih x)
    · exact (restore (by omega) (ih y)).swapInput
-- end selection

-- begin public
theorem pop_none (xs : List Nat) :
    popMin xs = none ↔ xs = [] := by
  cases xs <;> simp [popMin]

theorem pop_correct {xs ys : List Nat} {m : Nat}
    (step : popMin xs = some (m, ys)) : Removal xs m ys := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have eq : selectMin x xs = (m, ys) := Option.some.inj step
    have law := select_correct x xs
    rw [eq] at law
    exact law
-- end public

-- begin counts
theorem Removal.counts {m : Nat} {xs ys : List Nat}
    (h : Removal xs m ys) (z : Nat) :
    xs.count z = ys.count z + if m = z then 1 else 0 := by
  rw [← h.contents.count_eq z, List.count_cons]
  simp
-- end counts

end VerifiedAlgorithms
