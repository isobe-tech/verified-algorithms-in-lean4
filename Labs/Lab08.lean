import VerifiedAlgorithms.Stable
open VerifiedAlgorithms

example (a b : Manifest) (k : Nat) :
    lane k (dispatch (dispatch a ++ dispatch b)) =
      lane k (dispatch (a ++ b)) := by
  have ha := (dispatch_stable a).ties k
  have hb := (dispatch_stable b).ties k
  rw [(dispatch_stable _).ties k,
      (dispatch_stable (a ++ b)).ties k]
  unfold lane at *
  rw [List.filter_append, List.filter_append, ha, hb]

example : lane 2 (dispatch [north, south]) ≠
    lane 2 (dispatch [south, north]) := by decide
