import VerifiedAlgorithms.Frontier

/-! Chapter 14 continued. With unit edges a first-in first-out list suffices. -/
namespace VerifiedAlgorithms.Road

-- begin layers
def UnitEdges (g : Graph) : Prop :=
  ∀ u v w, edge g u v = some w → w = 1

def fifo (y : Entry) (_ : Pool) := y

def Layered (q : Pool) : Prop :=
  q.Pairwise (fun a b => a.2 ≤ b.2 ∧ b.2 ≤ a.2 + 1)

def bfs (g : Graph) (s : Nat) : Pool := search g s fifo
-- end layers

-- begin policy
theorem fifo_rule {g : Graph} (unit : UnitEdges g) :
    Policy g fifo Layered := by
  constructor
  · intro s
    exact List.pairwise_singleton _ _
  · intro y ys h
    refine ⟨by simp [fifo], ?_⟩
    intro e mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact Nat.le_refl _
    · exact ((List.pairwise_cons.mp h).1 e later).1
  · intro y ys todo h
    have next : ∀ z ∈ offers g y, z.2 = y.2 + 1 := by
      intro z hz
      obtain ⟨w, link, eq⟩ := offered.mp hz
      rw [eq, unit _ _ _ link]
    apply List.Pairwise.filter
    refine List.pairwise_append.mpr ⟨h, ?_, ?_⟩
    · apply List.pairwise_of_forall_mem_list
      intro a ha b hb
      rw [next a ha, next b hb]
      omega
    · intro a ha b hb
      rw [next b hb]
      rcases List.mem_cons.mp ha with rfl | later
      · omega
      · have bounds := (List.pairwise_cons.mp h).1 a later
        omega

theorem bfs_correct {g : Graph} (s : Nat)
    (unit : UnitEdges g) :
    Report g s (s :: g.nodes) (bfs g s) :=
  search_correct s (fifo_rule unit)
-- end policy

-- begin undirected
def lanes : List Entry := [(0, 1), (0, 2), (1, 3), (2, 3)]

def loopRoad : Graph where
  nodes := [0, 1, 2, 3, 4]
  weight u v :=
    if (u, v) ∈ lanes ∨ (v, u) ∈ lanes then some 1 else none

theorem loop_unit : UnitEdges loopRoad := by
  intro u v w link
  simp [edge, loopRoad] at link
  exact link.2.2.symm

example : bfs loopRoad 0 =
    [(0, 0), (1, 1), (2, 1), (3, 2)] := by
  decide +kernel
-- end undirected

-- begin missed
theorem missing {g : Graph} {s v : Nat} {out : Pool}
    (ok : Report g s (s :: g.nodes) out) :
    (∀ d, (v, d) ∉ out) ↔ (∀ c, ¬ Reach g s v c) := by
  constructor
  · intro miss c way
    obtain ⟨d, he⟩ := ok.2 v c way way.listed
    exact miss d he
  · intro unreachable d he
    exact unreachable d (ok.1 (v, d) he).1
-- end missed

end VerifiedAlgorithms.Road
