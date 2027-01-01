import VerifiedAlgorithms.Paths

/-! Chapter 14. A finite, list-based search engine. A policy chooses the
next candidate. All offers for a finalized vertex are retired together. -/
namespace VerifiedAlgorithms.Road

-- begin engine
abbrev Pool := List Entry
abbrev Pick := Entry → Pool → Entry

def offers (g : Graph) (x : Entry) : Pool :=
  g.nodes.filterMap fun v =>
    (edge g x.1 v).map (fun w => (v, x.2 + w))

def retire (todo : List Nat) (x : Entry) : List Nat :=
  todo.filter (· != x.1)

def advance (g : Graph) (todo : List Nat)
    (q : Pool) (x : Entry) : Pool :=
  (q ++ offers g x).filter
    (fun e => (retire todo x).contains e.1)

def explore (g : Graph) (pick : Pick) :
    Nat → List Nat → Pool → Pool
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | fuel + 1, todo, y :: ys =>
    let x := pick y ys
    x :: explore g pick fuel (retire todo x)
      (advance g todo (y :: ys) x)

def search (g : Graph) (s : Nat) (pick : Pick) : Pool :=
  let todo := s :: g.nodes
  explore g pick todo.length todo [(s, 0)]
-- end engine

-- begin frontier
structure Boundary (g : Graph) (s : Nat) (todo : List Nat)
    (q : Pool) : Prop where
  live : ∀ e ∈ q, e.1 ∈ todo
  real : ∀ e ∈ q, Reach g s e.1 e.2
  seed : s ∈ todo → (s, 0) ∈ q
  cross : ∀ {u c v w}, u ∉ todo → Reach g s u c →
    edge g u v = some w → v ∈ todo →
      ∃ d, (v, d) ∈ q ∧ d ≤ c + w

variable {g : Graph} {s : Nat} {todo : List Nat}
    {q : Pool} {x : Entry}
-- end frontier

-- begin crossing
theorem Boundary.cheaper (h : Boundary g s todo q)
    {v c : Nat} (way : Reach g s v c) (pending : v ∈ todo) :
    ∃ e ∈ q, e.2 ≤ c := by
  induction way with
  | start => exact ⟨(s, 0), h.seed pending, Nat.le_refl _⟩
  | @hop u v c w prev link ih =>
    by_cases old : u ∈ todo
    · obtain ⟨e, mem, le⟩ := ih old
      exact ⟨e, mem, Nat.le_trans le (Nat.le_add_right c w)⟩
    · obtain ⟨d, mem, le⟩ := h.cross old prev link pending
      exact ⟨(v, d), mem, le⟩

def Cheapest (x : Entry) (q : Pool) : Prop :=
  x ∈ q ∧ ∀ e ∈ q, x.2 ≤ e.2

theorem Boundary.best (h : Boundary g s todo q)
    (m : Cheapest x q) :
    Best g s x.1 x.2 := by
  refine ⟨h.real x m.1, ?_⟩
  intro c way
  obtain ⟨e, mem, le⟩ := h.cheaper way (h.live x m.1)
  exact Nat.le_trans (m.2 e mem) le
-- end crossing

-- begin membership
theorem offered {e : Entry} :
    e ∈ offers g x ↔
      ∃ w, edge g x.1 e.1 = some w ∧ e.2 = x.2 + w := by
  constructor
  · intro h
    obtain ⟨v, _, eq⟩ := List.mem_filterMap.mp h
    cases link : edge g x.1 v with
    | none => simp [link] at eq
    | some w =>
      simp [link] at eq
      subst e
      exact ⟨w, link, rfl⟩
  · rintro ⟨w, link, total⟩
    refine List.mem_filterMap.mpr ⟨e.1, destination link, ?_⟩
    simp [link, ← total]

theorem remains {v : Nat} :
    v ∈ retire todo x ↔ v ∈ todo ∧ v ≠ x.1 := by
  simp [retire]

theorem retained {e : Entry} :
    e ∈ advance g todo q x ↔
      (e ∈ q ∨ e ∈ offers g x) ∧ e.1 ∈ retire todo x := by
  simp [advance]; grind only
-- end membership

-- begin preserve
theorem Boundary.advance (h : Boundary g s todo q)
    (m : Cheapest x q) :
    Boundary g s (retire todo x)
      (Road.advance g todo q x) := by
  have best := h.best m
  constructor
  · exact fun _ he => (retained.mp he).2
  · intro e he
    rcases (retained.mp he).1 with old | fresh
    · exact h.real e old
    · obtain ⟨w, link, total⟩ := offered.mp fresh
      rw [total]
      exact best.1.hop link
  · intro pending
    exact retained.mpr
      ⟨.inl (h.seed (remains.mp pending).1), pending⟩
  · intro u c v w closed way link pending
    by_cases same : u = x.1
    · subst u
      refine ⟨x.2 + w, retained.mpr ⟨.inr ?_, pending⟩, ?_⟩
      · exact offered.mpr ⟨w, link, rfl⟩
      · exact Nat.add_le_add_right (best.2 c way) w
    · have old : u ∉ todo :=
        fun hu => closed (remains.mpr ⟨hu, same⟩)
      obtain ⟨d, mem, le⟩ :=
        h.cross old way link (remains.mp pending).1
      exact ⟨d, retained.mpr ⟨.inl mem, pending⟩, le⟩
-- end preserve

-- begin interface
structure Policy (g : Graph) (pick : Pick)
    (ok : Pool → Prop) : Prop where
  initial : ∀ s, ok [(s, 0)]
  low : ∀ y ys, ok (y :: ys) → Cheapest (pick y ys) (y :: ys)
  next : ∀ y ys todo, ok (y :: ys) →
    ok (advance g todo (y :: ys) (pick y ys))

def Report (g : Graph) (s : Nat)
    (todo : List Nat) (out : Pool) : Prop :=
  (∀ e ∈ out, Best g s e.1 e.2) ∧
  (∀ v c, Reach g s v c → v ∈ todo → ∃ d, (v, d) ∈ out)

variable {pick : Pick} {ok : Pool → Prop}
-- end interface

-- begin report
theorem exhaust (rule : Policy g pick ok) (fuel : Nat)
    (h : Boundary g s todo q) (order : ok q)
    (size : todo.length ≤ fuel) :
    Report g s todo (explore g pick fuel todo q) := by
  induction fuel generalizing todo q with
  | zero =>
    rw [explore]
    have done : todo = [] := by simpa using size
    simp [Report, done]
  | succ fuel ih =>
    cases q with
    | nil =>
      rw [explore]
      refine ⟨by simp, ?_⟩
      intro v c way pending
      obtain ⟨e, mem, _⟩ := h.cheaper way pending
      contradiction
    | cons y ys =>
      let x := pick y ys
      have low : Cheapest x (y :: ys) := rule.low y ys order
      have shrink : (retire todo x).length < todo.length := by
        apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨x.1, h.live x low.1, by simp⟩
      have later := ih (h.advance low)
        (rule.next y ys todo order) (by omega)
      rw [explore]
      constructor
      · intro e he
        rcases List.mem_cons.mp he with rfl | tail
        · exact h.best low
        · exact later.1 e tail
      · intro v c way pending
        by_cases same : v = x.1
        · exact ⟨x.2, List.mem_cons.mpr (.inl (by rw [same]))⟩
        · obtain ⟨d, mem⟩ :=
            later.2 v c way (remains.mpr ⟨pending, same⟩)
          exact ⟨d, List.mem_cons_of_mem _ mem⟩
-- end report

-- begin beginSearch
theorem search_correct (s : Nat) (rule : Policy g pick ok) :
    Report g s (s :: g.nodes) (search g s pick) := by
  have start : Boundary g s (s :: g.nodes) [(s, 0)] := by
    constructor
    · simp
    · intro e he
      obtain rfl := List.mem_singleton.mp he
      exact .start
    · simp
    · intro u c v w closed way
      exact (closed way.listed).elim
  exact exhaust rule _ start (rule.initial s) (Nat.le_refl _)
-- end beginSearch

end VerifiedAlgorithms.Road
