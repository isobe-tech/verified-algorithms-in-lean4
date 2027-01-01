import VerifiedAlgorithms.Queue
open VerifiedAlgorithms

def takeTwo {α : Type} (q : Line α) := do
  let (x, r) ← dequeue q
  let (y, s) ← dequeue r
  pure (x, y, s)

example {α : Type} {q t : Line α} {a b : α}
    (h : takeTwo q = some (a, b, t)) :
    view q = a :: b :: view t := by
  cases e : dequeue q with
  | none => simp [takeTwo, e] at h
  | some pair =>
    obtain ⟨x, r⟩ := pair
    cases f : dequeue r with
    | none => simp [takeTwo, e, f] at h
    | some pair =>
      obtain ⟨y, s⟩ := pair
      simp [takeTwo, e, f] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rw [dequeue_some e, dequeue_some f]
