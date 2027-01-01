import VerifiedAlgorithms.FirstMatch

/-! Chapter 3. Half-open array intervals. Every position is zero-based. -/
namespace VerifiedAlgorithms

-- begin contract
def Increasing (a : Array Nat) : Prop :=
  ∀ (i j : Nat) (hi : i < a.size) (hj : j < a.size),
    i ≤ j → a[i] ≤ a[j]

def Cut (a : Array Nat) (key p : Nat) : Prop :=
  p ≤ a.size ∧
  (∀ i (h : i < a.size), i < p → a[i] < key) ∧
  (∀ i (h : i < a.size), p ≤ i → key ≤ a[i])
-- end contract

-- begin tooLate
example : (#[2, 7, 7, 7, 9] : Array Nat)[2]? =
    some 7 := by rfl
example : ¬ Cut #[2, 7, 7, 7, 9] 7 2 := by
  intro h
  have wrong := h.2.1 1 (by decide) (by decide)
  exact (Nat.lt_irrefl 7) wrong
-- end tooLate

-- begin program
def narrow (a : Array Nat) (key lo hi : Nat)
    (cap : hi ≤ a.size) : Nat × Nat :=
  if h : lo < hi then
    let m := lo + (hi - lo) / 2
    have hm : m < hi := by omega
    if a[m] < key then
      let r := narrow a key (m + 1) hi cap
      (r.1, r.2 + 1)
    else
      let r := narrow a key lo m (by omega)
      (r.1, r.2 + 1)
  else (lo, 0)
termination_by hi - lo
decreasing_by all_goals omega

def lowerBound (a : Array Nat) (key : Nat) : Nat :=
  (narrow a key 0 a.size (Nat.le_refl _)).1
-- end program

-- begin trials
example : lowerBound #[] 7 = 0 := by decide +kernel
example : lowerBound #[2, 7, 7, 7, 9] 7 = 1 :=
  by decide +kernel
example : lowerBound #[2, 7, 7, 7, 9] 8 = 4 :=
  by decide +kernel
example : lowerBound #[2, 7, 7, 7, 9] 10 = 5 :=
  by decide +kernel
-- end trials

-- begin invariant
structure Window (a : Array Nat)
    (key lo hi : Nat) : Prop where
  ordered : lo ≤ hi
  cap : hi ≤ a.size
  left : ∀ i (h : i < a.size), i < lo → a[i] < key
  right : ∀ i (h : i < a.size), hi ≤ i → key ≤ a[i]
-- end invariant

variable {a : Array Nat} {key lo hi m : Nat}

-- begin steps
theorem Window.dropLeft (w : Window a key lo hi)
    (s : Increasing a) (hm : m < hi)
    (lt : a[m]'(Nat.lt_of_lt_of_le hm w.cap) < key) :
    Window a key (m + 1) hi := by
  refine ⟨hm, w.cap, ?_, w.right⟩
  intro i h small
  exact Nat.lt_of_le_of_lt (s i m h _ (by omega)) lt

theorem Window.dropRight (w : Window a key lo hi)
    (s : Increasing a) (ml : lo ≤ m) (hm : m < hi)
    (ge : key ≤ a[m]'(Nat.lt_of_lt_of_le hm w.cap)) :
    Window a key lo m := by
  refine ⟨ml, Nat.le_of_lt (Nat.lt_of_lt_of_le hm w.cap),
    w.left, ?_⟩
  intro i h large
  exact Nat.le_trans ge (s m i _ h large)
-- end steps

-- begin proof
theorem narrow_cut {lo hi : Nat}
    (s : Increasing a) (w : Window a key lo hi) :
    Cut a key (narrow a key lo hi w.cap).1 := by
  rw [narrow]
  split
  · rename_i active
    let m := lo + (hi - lo) / 2
    have hm : m < hi := by omega
    dsimp only
    split
    · rename_i lt
      exact narrow_cut s (w.dropLeft s hm lt)
    · rename_i ge
      exact narrow_cut s
        (w.dropRight s (by omega) hm (Nat.le_of_not_lt ge))
  · have eq : lo = hi := Nat.le_antisymm w.ordered (by omega)
    subst hi
    exact ⟨w.cap, w.left, w.right⟩
termination_by hi - lo
decreasing_by all_goals omega

theorem lowerBound_cut (s : Increasing a) (key : Nat) :
    Cut a key (lowerBound a key) := by
  have start : Window a key 0 a.size :=
    ⟨Nat.zero_le _, Nat.le_refl _,
      by intros; omega, by intros; omega⟩
  exact narrow_cut s start
-- end proof

-- begin unique
theorem Cut.le {i j : Nat} (x : Cut a key i)
    (y : Cut a key j) :
    i ≤ j := by
  by_cases h : j < i
  · have hj := Nat.lt_of_lt_of_le h x.1
    exact False.elim
      ((Nat.not_lt_of_ge (y.2.2 j hj (Nat.le_refl _)))
      (x.2.1 j hj h))
  · omega

theorem Cut.unique {i j : Nat} (x : Cut a key i)
    (y : Cut a key j) :
    i = j :=
  Nat.le_antisymm (x.le y) (y.le x)
-- end unique

-- begin bridge
theorem Cut.matches {p i : Nat}
    (c : Cut a key p) (s : Increasing a)
    (hit : a[i]? = some key) : First key a.toList p := by
  obtain ⟨hi, eq⟩ := Array.getElem?_eq_some_iff.mp hit
  have pi : p ≤ i := by
    by_cases wrong : i < p
    · have small := c.2.1 i hi wrong
      omega
    · omega
  have hp := Nat.lt_of_le_of_lt pi hi
  have ge := c.2.2 p hp (Nat.le_refl _)
  refine ⟨?_, ?_⟩
  · rw [Array.getElem?_toList, Array.getElem?_eq_getElem hp]
    have upper := s p i hp hi pi
    exact congrArg some (Nat.le_antisymm (by omega) ge)
  · intro j hj
    have hj' := Nat.lt_trans hj hp
    have before := c.2.1 j hj' hj
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem hj']
    exact fun e => (Nat.ne_of_lt before) (Option.some.inj e)
-- end bridge

end VerifiedAlgorithms
