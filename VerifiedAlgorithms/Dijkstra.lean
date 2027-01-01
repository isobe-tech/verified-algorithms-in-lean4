import VerifiedAlgorithms.Breadth

/-! Chapter 15. A linear scan for the cheapest tentative distance. -/
namespace VerifiedAlgorithms.Road

-- begin fail
example : bfs town 0 = [(0, 0), (1, 9), (2, 2), (3, 11)] := by
  decide +kernel

example : ¬ Best town 0 3 11 := by
  intro h
  have shortcut : Reach town 0 3 5 :=
    follow_sound [2, 1, 3] .start rfl
  have wrong := h.2 5 shortcut
  omega
-- end fail

-- begin minimum
def minimum (x : Entry) : Pool → Entry
  | [] => x
  | y :: ys =>
    if x.2 ≤ y.2 then minimum x ys else minimum y ys

def dijkstra (g : Graph) (s : Nat) := search g s minimum

example : dijkstra town 0 =
    [(0, 0), (2, 2), (1, 3), (3, 5)] := by
  decide +kernel
-- end minimum

-- begin winner
theorem min_correct (x : Entry) (xs : Pool) :
    Cheapest (minimum x xs) (x :: xs) := by
  induction xs generalizing x with
  | nil => simp [Cheapest, minimum]
  | cons y ys ih =>
    rw [minimum]
    split
    · rename_i xy
      obtain ⟨mem, low⟩ := ih x
      have less := low x (by simp)
      constructor
      · simp only [List.mem_cons] at mem ⊢
        grind only
      · intro e he
        rcases List.mem_cons.mp he with rfl | tail
        · exact less
        rcases List.mem_cons.mp tail with rfl | rest
        · exact Nat.le_trans less xy
        · exact low e (List.mem_cons_of_mem _ rest)
    · rename_i xy
      obtain ⟨mem, low⟩ := ih y
      refine ⟨List.mem_cons_of_mem _ mem, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | tail
      · have less := low y (by simp)
        omega
      · exact low e tail
-- end winner

-- begin result
theorem dijkstra_correct (g : Graph) (s : Nat) :
    Report g s (s :: g.nodes) (dijkstra g s) := by
  have rule : Policy g minimum (fun _ => True) :=
    ⟨fun _ => trivial, fun y ys _ => min_correct y ys,
      fun _ _ _ _ => trivial⟩
  exact search_correct s rule

theorem distance_iff (g : Graph) (s v d : Nat) :
    (v, d) ∈ dijkstra g s ↔ Best g s v d := by
  have report := dijkstra_correct g s
  constructor
  · exact report.1 (v, d)
  · intro good
    obtain ⟨c, hc⟩ := report.2 v d good.1 good.1.listed
    have other := report.1 (v, c) hc
    have eq : d = c :=
      Nat.le_antisymm (good.2 c other.1) (other.2 d good.1)
    exact eq.symm ▸ hc
-- end result

-- begin absent
example : ∀ c, ¬ Reach town 0 4 c := by
  apply (missing (dijkstra_correct town 0)).mp
  have out : dijkstra town 0 =
      [(0, 0), (2, 2), (1, 3), (3, 5)] := by
    decide +kernel
  simp [out]
-- end absent

end VerifiedAlgorithms.Road
