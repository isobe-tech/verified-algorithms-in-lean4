import VerifiedAlgorithms.Merge
open VerifiedAlgorithms

def updateRun (old late : List Nat) :=
  weave old (halveSort late)

example (old late : List Nat) (h : Ordered old) :
    Sorts (old ++ late) (updateRun old late) := by
  have fresh := halveSort_sorts late
  constructor
  · exact weave_ordered h fresh.1
  · exact (weave_perm old (halveSort late)).trans
      ((List.Perm.refl old).append fresh.2)

example : updateRun [1, 4, 8] [4, 2] =
    [1, 2, 4, 4, 8] := by decide +kernel
