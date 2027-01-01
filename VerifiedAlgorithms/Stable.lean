import Std

/-! Chapter 8. Shipment IDs are opaque. Only priority participates in sorting. -/
namespace VerifiedAlgorithms

-- begin contract
structure Shipment where
  priority : Nat
  ticket : String
  deriving Repr, DecidableEq

abbrev Manifest := List Shipment

def lane (k : Nat) (xs : Manifest) : Manifest :=
  xs.filter (fun x => x.priority == k)

def ByPriority (xs : Manifest) : Prop :=
  xs.Pairwise (fun a b => a.priority ≤ b.priority)

structure StableResult (xs ys : Manifest) : Prop where
  ordered : ByPriority ys
  contents : ys.Perm xs
  ties : ∀ k, lane k ys = lane k xs
-- end contract

-- begin bad
def north : Shipment := ⟨2, "N"⟩
def south : Shipment := ⟨2, "S"⟩
def rush : Shipment := ⟨1, "R"⟩

example : ByPriority [south, north] ∧
    [south, north].Perm [north, south] := by
  exact ⟨by simp [ByPriority, south, north], .swap _ _ _⟩

example : ¬ StableResult [north, south] [south, north] := by
  intro h
  have bad := h.ties 2
  contradiction
-- end bad

-- begin program
def place (x : Shipment) : Manifest → Manifest
  | [] => [x]
  | y :: ys => if x.priority ≤ y.priority then x :: y :: ys
               else y :: place x ys

def dispatch : Manifest → Manifest
  | [] => []
  | x :: xs => place x (dispatch xs)

example : dispatch [north, rush, south] =
    [rush, north, south] := rfl
-- end program

-- begin lane
theorem lane_place (k : Nat) (x : Shipment) (xs : Manifest) :
    lane k (place x xs) = lane k (x :: xs) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [place]
    split
    · rfl
    · rename_i later
      unfold lane at *
      rw [List.filter_cons, ih]
      by_cases hx : x.priority = k
      · have hy : y.priority ≠ k := by omega
        simp [hx, hy]
      · simp [List.filter_cons, hx]
-- end lane

-- begin permutation
theorem place_perm (x : Shipment) (xs : Manifest) :
    (place x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    rw [place]
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap x y ys)
-- end permutation

-- begin order
theorem place_ordered (x : Shipment) {xs : Manifest}
    (h : ByPriority xs) : ByPriority (place x xs) := by
  induction xs with
  | nil => exact List.pairwise_singleton _ _
  | cons y ys ih =>
    obtain ⟨low, tail⟩ := List.pairwise_cons.mp h
    rw [place]
    split
    · rename_i xy
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | rest
      · exact xy
      · exact Nat.le_trans xy (low z rest)
    · rename_i xy
      refine List.pairwise_cons.mpr ⟨?_, ih tail⟩
      intro z hz
      rcases List.mem_cons.mp
        ((place_perm x ys).mem_iff.mp hz) with
        rfl | rest
      · omega
      · exact low z rest
-- end order

-- begin dispatch
theorem dispatch_stable (xs : Manifest) :
    StableResult xs (dispatch xs) := by
  induction xs with
  | nil => exact ⟨List.Pairwise.nil, .refl _, fun _ => rfl⟩
  | cons x xs ih =>
    refine ⟨place_ordered x ih.ordered,
      (place_perm x _).trans (ih.contents.cons x), ?_⟩
    intro k
    rw [dispatch, lane_place]
    have same := ih.ties k
    unfold lane at *
    rw [List.filter_cons, List.filter_cons, same]
-- end dispatch

-- begin strict
def insertLate (x : Shipment) : Manifest → Manifest
  | [] => [x]
  | y :: ys => if x.priority < y.priority then x :: y :: ys
               else y :: insertLate x ys

example : insertLate north [south] = [south, north] := rfl
example : lane 2 (insertLate north [south]) ≠
    lane 2 [north, south] := by
  decide
-- end strict

end VerifiedAlgorithms
