import Std

/-! A shortest route on the cover. A move flips one specified bit, keeping
    the prefix and suffix. Every walk preserves the length of the word. -/
namespace VerifiedAlgorithms.Cube

-- begin moves
inductive Walk : List Bool → List Bool → Nat → Prop
  | done (v) : Walk v v 0
  | step (pre : List Bool) (b : Bool) (post : List Bool)
      {goal : List Bool} {n : Nat}
      (tail : Walk (pre ++ (!b) :: post) goal n) :
      Walk (pre ++ b :: post) goal (n + 1)
-- end moves

-- begin potential
theorem Walk.bound {u v : List Bool} {n : Nat}
    (w : Walk u v n) :
    v.count true ≤ u.count true + n := by
  induction w with
  | done => exact Nat.le_refl _
  | step pre b post tail ih =>
    cases b <;> simp at ih ⊢ <;> omega
-- end potential

-- begin route
def start := List.replicate 6 false
def finish := List.replicate 6 true

theorem red_route : Walk start finish 6 := by
  refine .step [false] false [false, false, false, false] ?_
  refine .step [false, true, false, false, false] false [] ?_
  refine .step [false, true, false] false [false, true] ?_
  refine .step [] false [true, false, true, false, true] ?_
  refine .step [true, true] false [true, false, true] ?_
  refine .step [true, true, true, true] false [true] ?_
  exact .done finish

theorem shortest {n : Nat} (w : Walk start finish n) :
    6 ≤ n := by
  simpa [start, finish] using w.bound
-- end route

end VerifiedAlgorithms.Cube
