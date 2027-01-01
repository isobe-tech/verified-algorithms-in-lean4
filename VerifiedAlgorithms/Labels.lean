import VerifiedAlgorithms.Certificate
import VerifiedAlgorithms.Dijkstra

/-! Chapter 16 continued. One producer of labels, separate from the checker. -/
namespace VerifiedAlgorithms.Road

-- begin scan
def quoteFor (v cap : Nat) : Pool → Nat
  | [] => cap
  | (u, d) :: more =>
    let old := quoteFor v cap more
    if u = v then min d old else old

def prices (g : Graph) (s cap : Nat) : Label :=
  fun v => quoteFor v cap (dijkstra g s)
-- end scan

-- begin bounds
theorem quote_spec (v cap : Nat) (out : Pool) :
    quoteFor v cap out ≤ cap ∧
    (∀ d, (v, d) ∈ out → quoteFor v cap out ≤ d) ∧
    (quoteFor v cap out = cap ∨
      (v, quoteFor v cap out) ∈ out) := by
  induction out with
  | nil => simp [quoteFor]
  | cons e es ih =>
    obtain ⟨u, d⟩ := e
    obtain ⟨le, all, source⟩ := ih
    rw [quoteFor]
    by_cases same : u = v
    · subst u
      simp only [ite_true, List.mem_cons,
        Prod.mk.injEq, true_and]
      refine ⟨by omega, ?_, ?_⟩
      · intro c he
        rcases he with rfl | tail
        · omega
        · have := all c tail
          omega
      · by_cases first : d ≤ quoteFor v cap es
        · exact .inr (.inl (by omega))
        · rw [Nat.min_eq_right (by omega)]
          exact source.imp_right Or.inr
    · simpa [same, Ne.symm same, le, source] using all
-- end bounds

-- begin label
theorem prices_spec (g : Graph) (s cap v : Nat) :
    prices g s cap v ≤ cap ∧
    (∀ c, Reach g s v c → prices g s cap v ≤ c) ∧
    (prices g s cap v = cap ∨
      Reach g s v (prices g s cap v)) := by
  have h := quote_spec v cap (dijkstra g s)
  have report := dijkstra_correct g s
  refine ⟨h.1, ?_, ?_⟩
  · intro c way
    obtain ⟨d, mem⟩ := report.2 v c way way.listed
    exact Nat.le_trans (h.2.1 d mem)
      ((report.1 (v, d) mem).2 c way)
  · exact h.2.2.imp_right (fun mem => (report.1 _ mem).1)
-- end label

-- begin local
theorem prices_local (g : Graph) (s cap : Nat) :
    localChecks g s (prices g s cap) = true := by
  apply List.all_eq_true.mpr
  intro u _
  apply List.all_eq_true.mpr
  intro v _
  unfold respects
  cases link : edge g u v with
  | none => rfl
  | some w =>
    apply decide_eq_true
    rcases (prices_spec g s cap u).2.2 with high | real
    · have top := (prices_spec g s cap v).1
      omega
    · exact (prices_spec g s cap v).2.1 _ (real.hop link)
-- end local

-- begin complete
theorem certificate_exists {g : Graph} {s t d : Nat}
    (best : Best g s t d) :
    ∃ stops label, label t = d ∧
      certify g s t stops label = true := by
  obtain ⟨stops, path⟩ := best.1.witness
  have zero : prices g s d s = 0 :=
    Nat.eq_zero_of_le_zero
      ((prices_spec g s d s).2.1 0 .start)
  have top : prices g s d t = d := by
    have h := prices_spec g s d t
    rcases h.2.2 with same | real
    · exact same
    · exact Nat.le_antisymm h.1 (best.2 _ real)
  refine ⟨stops, prices g s d, top, ?_⟩
  simp [certify, zero, path, top, prices_local]
-- end complete

-- begin characterize
theorem optimal_iff_certificate (g : Graph) (s t d : Nat) :
    Best g s t d ↔
      ∃ stops label, label t = d ∧
        certify g s t stops label = true := by
  constructor
  · exact certificate_exists
  · rintro ⟨stops, label, rfl, accepted⟩
    exact certify_sound accepted
-- end characterize

end VerifiedAlgorithms.Road
