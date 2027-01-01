import Std

/-! Chapter 10. Inherited bounds combine the constraints of all ancestors. -/
namespace VerifiedAlgorithms

-- begin shape
inductive Index where
  | empty
  | fork (left : Index) (key : Nat) (right : Index)
  deriving Repr, DecidableEq

def keys : Index → List Nat
  | .empty => []
  | .fork l k r => keys l ++ k :: keys r

def lookup (q : Nat) : Index → Bool
  | .empty => false
  | .fork l k r =>
    if q < k then lookup q l
    else if k < q then lookup q r
    else true

def crooked : Index :=
  .fork (.fork .empty 4 (.fork .empty 12 .empty)) 9 .empty

example : 12 ∈ keys crooked ∧
    lookup 12 crooked = false := by decide
-- end shape

-- begin range
def Within (ok : Nat → Prop) : Index → Prop
  | .empty => True
  | .fork l k r =>
    ok k ∧ Within (fun x => ok x ∧ x < k) l ∧
           Within (fun x => ok x ∧ k < x) r

def Valid (t : Index) : Prop := Within (fun _ => True) t

example : ¬ Valid crooked := by simp [Valid, crooked, Within]
-- end range

-- begin all
theorem keys_allowed {ok : Nat → Prop} {t : Index}
    (h : Within ok t)
    {x : Nat} (hx : x ∈ keys t) : ok x := by
  induction t generalizing ok with
  | empty => simp [keys] at hx
  | fork l k r il ir =>
    obtain ⟨hk, hl, hr⟩ := h
    simp only [keys, List.mem_append, List.mem_cons] at hx
    rcases hx with left | same | right
    · exact (il hl left).1
    · exact same.symm ▸ hk
    · exact (ir hr right).1
-- end all

-- begin branch
theorem lookup_inside (q : Nat) {ok : Nat → Prop} {t : Index}
    (h : Within ok t) : lookup q t = true ↔ q ∈ keys t := by
  induction t generalizing ok with
  | empty => simp [lookup, keys]
  | fork l k r il ir =>
    obtain ⟨_, hl, hr⟩ := h
    simp only [lookup, keys, List.mem_append, List.mem_cons]
    by_cases left : q < k
    · have absent : q ∉ keys r := by
        intro mem
        have larger := (keys_allowed hr mem).2
        omega
      simp [left, il hl, Nat.ne_of_lt left, absent]
    · by_cases right : k < q
      · have absent : q ∉ keys l := by
          intro mem
          have smaller := (keys_allowed hl mem).2
          omega
        simp [left, right, ir hr,
          Ne.symm (Nat.ne_of_lt right), absent]
      · have same : q = k := by omega
        simp [same]
-- end branch

-- begin add
def plant (x : Nat) : Index → Index
  | .empty => .fork .empty x .empty
  | .fork l k r =>
    if x < k then .fork (plant x l) k r
    else if k < x then .fork l k (plant x r)
    else .fork l k r

theorem plant_inside {x : Nat} {ok : Nat → Prop} {t : Index}
    (h : Within ok t) (hx : ok x) :
    Within ok (plant x t) := by
  induction t generalizing ok with
  | empty => exact ⟨hx, trivial, trivial⟩
  | fork l k r il ir =>
    obtain ⟨hk, hl, hr⟩ := h
    rw [plant]
    split
    · exact ⟨hk, il hl ⟨hx, by assumption⟩, hr⟩
    · split
      · exact ⟨hk, hl, ir hr ⟨hx, by assumption⟩⟩
      · exact ⟨hk, hl, hr⟩
-- end add

-- begin behavior
theorem mem_plant (x q : Nat) (t : Index) :
    q ∈ keys (plant x t) ↔ q = x ∨ q ∈ keys t := by
  induction t with
  | empty => simp [plant, keys]
  | fork l k r il ir =>
    rw [plant]
    split
    · simp only [keys, List.mem_append, List.mem_cons, il]
      grind only
    · split
      · simp only [keys, List.mem_append, List.mem_cons, ir]
        grind only
      · have same : x = k := by omega
        simp only [keys, List.mem_append, List.mem_cons, same]
        grind only

theorem lookup_plant (x q : Nat) {t : Index} (h : Valid t) :
    lookup q (plant x t) = true ↔
      q = x ∨ lookup q t = true := by
  have keep : Valid (plant x t) := plant_inside h trivial
  rw [lookup_inside q keep, mem_plant, lookup_inside q h]
-- end behavior

end VerifiedAlgorithms
