import VerifiedAlgorithms.Paths

/-! Chapter 16. The trusted checker imports only the graph and route semantics. -/
namespace VerifiedAlgorithms.Road

-- begin test
abbrev Label := Nat → Nat

def respects (g : Graph) (label : Label) (u v : Nat) : Bool :=
  match edge g u v with
  | none => true
  | some w => decide (label v ≤ label u + w)

def localChecks (g : Graph) (s : Nat)
    (label : Label) : Bool :=
  (s :: g.nodes).all
    (fun u => g.nodes.all (respects g label u))

def certify (g : Graph) (s t : Nat) (stops : List Nat)
    (label : Label) : Bool :=
  (label s == 0) &&
  (follow g (s, 0) stops == some (t, label t)) &&
  localChecks g s label
-- end test

-- begin fixtures
def ticket : Label
  | 0 => 0
  | 1 => 3
  | 2 => 2
  | _ => 5

example : certify town 0 3 [2, 1, 3] ticket = true := rfl
example : certify town 0 3 [1, 3] ticket = false := rfl

def inflated : Label
  | 0 => 0
  | 1 => 9
  | 2 => 2
  | _ => 11

example : follow town (0, 0) [1, 3] =
    some (3, inflated 3) := rfl
example : respects town inflated 2 1 = false := rfl
example : certify town 0 3 [1, 3] inflated = false := rfl
-- end fixtures

-- begin lower
theorem labels_lower {g : Graph} {s v c : Nat} {label : Label}
    (init : label s = 0)
    (checks : localChecks g s label = true)
    (way : Reach g s v c) : label v ≤ c := by
  induction way with
  | start => exact Nat.le_of_eq init
  | @hop u v d w prev link ih =>
    have row := List.all_eq_true.mp checks u prev.listed
    have one := List.all_eq_true.mp row v (destination link)
    have bound : label v ≤ label u + w := by
      simpa [respects, link] using one
    omega
-- end lower

-- begin sound
theorem certify_sound {g : Graph} {s t : Nat}
    {stops : List Nat}
    {label : Label}
    (accepted : certify g s t stops label = true) :
    Best g s t (label t) := by
  simp only [certify, Bool.and_eq_true, beq_iff_eq]
    at accepted
  obtain ⟨⟨init, walk⟩, checks⟩ := accepted
  exact ⟨follow_sound stops .start walk, fun _ way =>
    labels_lower init checks way⟩

example : Best town 0 3 5 :=
  certify_sound (g := town) (s := 0) (t := 3)
    (stops := [2, 1, 3]) (label := ticket) rfl
-- end sound

end VerifiedAlgorithms.Road
