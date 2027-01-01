import VerifiedAlgorithms.Tree
open VerifiedAlgorithms

example (x y q : Nat) {t : Index} (h : Valid t) :
    lookup q (plant x (plant y t)) = true ↔
    lookup q (plant y (plant x t)) = true := by
  have hx : Valid (plant x t) := plant_inside h trivial
  have hy : Valid (plant y t) := plant_inside h trivial
  rw [lookup_plant x q hy, lookup_plant y q h,
      lookup_plant y q hx, lookup_plant x q h]
  exact or_left_comm

example : plant 7 (plant 4 .empty) ≠
    plant 4 (plant 7 .empty) := by decide
