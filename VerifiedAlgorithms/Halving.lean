import VerifiedAlgorithms.LowerBound

/-! Chapter 4. A sharp comparison budget for the implementation in Chapter 3. -/
namespace VerifiedAlgorithms

-- begin probes
def probes (a : Array Nat) (key : Nat) : Nat :=
  (narrow a key 0 a.size (Nat.le_refl _)).2

example : probes #[] 7 = 0 := by decide +kernel
example : probes #[7] 7 = 1 := by decide +kernel
example : probes #[7] 8 = 1 := by decide +kernel
example : probes #[2, 7, 7, 7, 9] 7 = 3 := by decide +kernel
example : probes #[2, 7, 7, 7, 9] 8 = 3 := by decide +kernel
-- end probes

-- begin shrink
theorem halves (lo hi b : Nat) (h : lo < hi)
    (room : hi - lo < 2 ^ (b + 1)) :
    let m := lo + (hi - lo) / 2
    m - lo < 2 ^ b ∧ hi - (m + 1) < 2 ^ b := by
  rw [Nat.pow_succ] at room
  dsimp only
  omega
-- end shrink

-- begin allowance
theorem narrow_budget (a : Array Nat) (key b lo hi : Nat)
    (cap : hi ≤ a.size) (room : hi - lo < 2 ^ b) :
    (narrow a key lo hi cap).2 ≤ b := by
  induction b generalizing lo hi with
  | zero =>
    have done : ¬ lo < hi := by simp at room; omega
    rw [narrow, dite_eq_right done]
    exact Nat.le_refl 0
  | succ b ih =>
    rw [narrow]
    split
    · rename_i h
      obtain ⟨left, right⟩ := halves lo hi b h room
      dsimp only
      split
      · exact Nat.succ_le_succ (ih _ _ _ right)
      · exact Nat.succ_le_succ (ih _ _ _ left)
    · exact Nat.zero_le _

theorem probes_le (a : Array Nat) (key b : Nat)
    (room : a.size < 2 ^ b) : probes a key ≤ b :=
  narrow_budget a key b 0 a.size (Nat.le_refl _) (by simpa)
-- end allowance

-- begin sharp
theorem zero_needs (a : Array Nat) (b lo hi : Nat)
    (cap : hi ≤ a.size)
    (enough : (narrow a 0 lo hi cap).2 ≤ b) :
    hi - lo < 2 ^ b := by
  induction b generalizing lo hi with
  | zero =>
    by_cases h : lo < hi
    · rw [narrow, dite_eq_left h] at enough
      simp at enough
    · simp; omega
  | succ b ih =>
    rw [Nat.pow_succ]
    by_cases h : lo < hi
    · rw [narrow, dite_eq_left h] at enough
      let m := lo + (hi - lo) / 2
      have bound : m ≤ a.size := by omega
      have step : (narrow a 0 lo m bound).2 ≤ b := by
        simpa [m] using enough
      have smaller := ih lo m bound step
      omega
    · have pos : 0 < 2 ^ b := Nat.two_pow_pos _
      omega
-- end sharp

-- begin iff
theorem all_keys_budget (a : Array Nat) (b : Nat) :
    (∀ key, probes a key ≤ b) ↔ a.size < 2 ^ b := by
  constructor
  · intro fits
    simpa using
      zero_needs a b 0 a.size (Nat.le_refl _) (fits 0)
  · intro room key
    exact probes_le a key b room
-- end iff

-- begin power
theorem power_boundary (a : Array Nat) (k : Nat)
    (size : a.size = 2 ^ k) : probes a 0 = k + 1 := by
  have pos : 0 < 2 ^ k := Nat.two_pow_pos _
  have upper := probes_le a 0 (k + 1) (by
    rw [size, Nat.pow_succ]
    omega)
  have lower : ¬ probes a 0 ≤ k := by
    intro tooFew
    have bad := zero_needs a k 0 a.size (Nat.le_refl _) tooFew
    omega
  omega
-- end power

end VerifiedAlgorithms
