import Std

/-! Chapter 9. A queue is observed through its sequence, never its layout. -/
namespace VerifiedAlgorithms

-- begin model
structure Line (α : Type) where
  front : List α
  rear : List α
  deriving Repr, DecidableEq

variable {α : Type}

def view (q : Line α) : List α := q.front ++ q.rear.reverse

def enqueue (x : α) (q : Line α) : Line α :=
  ⟨q.front, x :: q.rear⟩

example : view ⟨[4], [9, 7]⟩ = view ⟨[4, 7], [9]⟩ := rfl
example : view (enqueue 9 ⟨[], [7, 4]⟩) = [4, 7, 9] := rfl
-- end model

-- begin enqueue
theorem view_enqueue (x : α) (q : Line α) :
    view (enqueue x q) = view q ++ [x] := by
  simp [view, enqueue, List.append_assoc]
-- end enqueue

-- begin dequeue
def refill (q : Line α) : Line α :=
  match q.front with
  | [] => ⟨q.rear.reverse, []⟩
  | _ :: _ => q

def dequeue (q : Line α) : Option (α × Line α) :=
  let r := refill q
  match r.front with
  | [] => none
  | x :: xs => some (x, ⟨xs, r.rear⟩)

example : dequeue (α := Nat) ⟨[], [9, 7, 4]⟩ =
    some (4, ⟨[7, 9], []⟩) := rfl
-- end dequeue

-- begin observe
def uncons {β : Type} : List β → Option (β × List β)
  | [] => none
  | x :: xs => some (x, xs)

def observe (r : Option (α × Line α)) : Option (α × List α) :=
  r.map (fun p => (p.1, view p.2))
-- end observe

-- begin proofs
theorem view_refill (q : Line α) :
    view (refill q) = view q := by
  obtain ⟨front, rear⟩ := q
  cases front <;> simp [refill, view]

theorem dequeue_correct (q : Line α) :
    observe (dequeue q) = uncons (view q) := by
  obtain ⟨front, rear⟩ := q
  cases front with
  | cons x xs => rfl
  | nil =>
    simp only [dequeue, refill, view, List.nil_append]
    cases rear.reverse <;> simp [observe, view, uncons]
-- end proofs

-- begin two
theorem dequeue_none (q : Line α) :
    dequeue q = none ↔ view q = [] := by
  have law := dequeue_correct q
  cases step : dequeue q <;> cases layout : view q <;>
    simp [step, layout, observe, uncons] at law ⊢

theorem dequeue_some {q next : Line α} {x : α}
    (step : dequeue q = some (x, next)) :
    view q = x :: view next := by
  have law := dequeue_correct q
  rw [step] at law
  cases layout : view q <;>
    simp [layout, observe, uncons] at law
  rw [law.1, law.2]
-- end two

-- begin exercise
theorem enqueue_after_pop {q next : Line α} {x : α}
    (step : dequeue q = some (x, next)) (y : α) :
    observe (dequeue (enqueue y q)) =
      some (x, view (enqueue y next)) := by
  rw [dequeue_correct, view_enqueue,
    dequeue_some step, view_enqueue]
  rfl
-- end exercise

end VerifiedAlgorithms
