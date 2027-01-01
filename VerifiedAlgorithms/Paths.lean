import Std

/-! Chapter 13. A directed graph on listed destinations, plus the starting vertex.
    A missing edge differs from an edge with weight zero. -/
namespace VerifiedAlgorithms.Road

-- begin graph
abbrev Entry := Nat × Nat

structure Graph where
  nodes : List Nat
  weight : Nat → Nat → Option Nat

def edge (g : Graph) (u v : Nat) : Option Nat :=
  if v ∈ g.nodes then g.weight u v else none

def town : Graph where
  nodes := [0, 1, 2, 3, 4]
  weight
    | 0, 1 => some 9
    | 0, 2 => some 2
    | 2, 1 => some 1
    | 1, 3 => some 2
    | 2, 3 => some 8
    | _, _ => none
-- end graph

-- begin trace
def follow (g : Graph) : Entry → List Nat → Option Entry
  | e, [] => some e
  | (u, d), v :: more =>
    match edge g u v with
    | none => none
    | some w => follow g (v, d + w) more

example : follow town (0, 0) [2, 1, 3] = some (3, 5) := rfl
example : follow town (0, 0) [1, 3] = some (3, 11) := rfl
example : follow town (0, 0) [1, 2, 3] = none := rfl
-- end trace

-- begin valid
def Connected (g : Graph) : Nat → List Nat → Prop
  | _, [] => True
  | u, v :: vs =>
      (∃ w, edge g u v = some w) ∧ Connected g v vs

theorem follows_iff (g : Graph) (u d : Nat) (vs : List Nat) :
    follow g (u, d) vs ≠ none ↔ Connected g u vs := by
  induction vs generalizing u d with
  | nil => simp [follow, Connected]
  | cons v vs ih =>
    cases e : edge g u v <;> simp [follow, Connected, e, ih]
-- end valid

-- begin reach
inductive Reach (g : Graph) (s : Nat) : Nat → Nat → Prop
  | start : Reach g s s 0
  | hop {u v d w : Nat} (prev : Reach g s u d)
      (link : edge g u v = some w) : Reach g s v (d + w)

def Best (g : Graph) (s v d : Nat) : Prop :=
  Reach g s v d ∧ ∀ c, Reach g s v c → d ≤ c

variable {g : Graph} {s u v d c : Nat}
-- end reach

-- begin sound
theorem follow_sound (vs : List Nat) (p : Reach g s u d)
    (h : follow g (u, d) vs = some (v, c)) :
    Reach g s v c := by
  induction vs generalizing u d with
  | nil =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact p
  | cons a vs ih =>
    cases e : edge g u a with
    | none => simp [follow, e] at h
    | some w =>
      exact ih (p.hop e) (by simpa [follow, e] using h)
-- end sound

-- begin append
theorem follow_append (g : Graph) (a : Entry)
    (xs ys : List Nat) :
    follow g a (xs ++ ys) =
      (follow g a xs).bind (fun b => follow g b ys) := by
  induction xs generalizing a with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨u, d⟩ := a
    cases e : edge g u v <;> simp [follow, e, ih]

theorem Reach.witness (p : Reach g s v c) :
    ∃ vs, follow g (s, 0) vs = some (v, c) := by
  induction p with
  | start => exact ⟨[], rfl⟩
  | @hop u v d w prev link ih =>
    obtain ⟨xs, seen⟩ := ih
    refine ⟨xs ++ [v], ?_⟩
    rw [follow_append, seen]
    simp [follow, link]
-- end append

-- begin domain
theorem destination {w : Nat} (link : edge g u v = some w) :
    v ∈ g.nodes := by
  by_cases h : v ∈ g.nodes
  · exact h
  · simp [edge, h] at link

theorem Reach.listed (p : Reach g s v c) :
    v ∈ s :: g.nodes := by
  cases p with
  | start => simp
  | hop _ link =>
    exact List.mem_cons_of_mem _ (destination link)
-- end domain

end VerifiedAlgorithms.Road
