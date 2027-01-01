import VerifiedAlgorithms
open VerifiedAlgorithms
#print axioms firstIndex_eq_none_iff
#print axioms first_cons_succ
#print axioms firstIndex_eq_some_iff
#print axioms First.unique
#print axioms measured_fst
#print axioms budget_shift
#print axioms measured_snd
#print axioms cost_of_first
#print axioms cost_of_absence
#print axioms cost_le_length
#print axioms same_hit_cost
#print axioms append_of_mem
#print axioms append_cost

#print axioms Window.dropLeft
#print axioms Window.dropRight
#print axioms narrow_cut
#print axioms lowerBound_cut
#print axioms Cut.le
#print axioms Cut.unique
#print axioms Cut.matches
#print axioms halves
#print axioms narrow_budget
#print axioms probes_le
#print axioms zero_needs
#print axioms all_keys_budget
#print axioms power_boundary
#print axioms put_perm
#print axioms ordered_cons
#print axioms put_ordered
#print axioms insertion_sorts
#print axioms Sorts.inventory
#print axioms weave_perm
#print axioms prepend_weave
#print axioms lower_all
#print axioms weave_ordered
#print axioms parts_shrink
#print axioms halveSort_sorts
#print axioms split_perm
#print axioms join_pivot
#print axioms pivot_sorts
#print axioms pivot_count
#print axioms Sorts.unique
#print axioms same_output
#print axioms lane_place
#print axioms place_perm
#print axioms place_ordered
#print axioms dispatch_stable
#print axioms Cube.Walk.bound
#print axioms Cube.red_route
#print axioms Cube.shortest

#print axioms view_enqueue
#print axioms view_refill
#print axioms dequeue_correct
#print axioms dequeue_none
#print axioms dequeue_some
#print axioms enqueue_after_pop
#print axioms keys_allowed
#print axioms lookup_inside
#print axioms plant_inside
#print axioms mem_plant
#print axioms lookup_plant
#print axioms restore
#print axioms Removal.swapInput
#print axioms select_correct
#print axioms pop_none
#print axioms pop_correct
#print axioms Removal.counts
#print axioms Earn.bound
#print axioms achievable
#print axioms scores_correct
#print axioms optimum
#print axioms runRight_eq

#print axioms Road.follows_iff
#print axioms Road.follow_sound
#print axioms Road.follow_append
#print axioms Road.Reach.witness
#print axioms Road.destination
#print axioms Road.Reach.listed
#print axioms Road.Boundary.cheaper
#print axioms Road.Boundary.best
#print axioms Road.offered
#print axioms Road.remains
#print axioms Road.retained
#print axioms Road.Boundary.advance
#print axioms Road.exhaust
#print axioms Road.search_correct
#print axioms Road.fifo_rule
#print axioms Road.bfs_correct
#print axioms Road.loop_unit
#print axioms Road.missing
#print axioms Road.min_correct
#print axioms Road.dijkstra_correct
#print axioms Road.distance_iff
#print axioms Road.labels_lower
#print axioms Road.certify_sound
#print axioms Road.quote_spec
#print axioms Road.prices_spec
#print axioms Road.prices_local
#print axioms Road.certificate_exists
#print axioms Road.optimal_iff_certificate

-- This finite check uses indices as a reference.
def inputs : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 =>
    (inputs n).flatMap (fun xs => [0 :: xs, 1 :: xs, 2 :: xs])

-- Test each subset. Reject adjacent jobs.
def maskOpt (xs : List Nat) : Nat := Id.run do
  let mut best := 0
  for m in List.range (2 ^ xs.length) do
    let mut prev := false
    let mut ok := true
    let mut value := 0
    for (x,i) in xs.zipIdx do
      let bit := m.testBit i
      if bit && prev then ok := false
      if bit then value := value + x
      prev := bit
    if ok then best := max best value
  return best

def models (xs : List Nat) : IO Unit := do
  for k in List.range (xs.length + 1) do
    let q : Line Nat := ⟨xs.take k, (xs.drop k).reverse⟩
    unless view q == xs && observe (dequeue q) == uncons xs &&
        view (enqueue 8 q) == xs ++ [8] do
      throw <| IO.userError
        s!"Queue error on {xs} split at {k}"
  let t := xs.foldl (fun a x => plant x a) Index.empty
  for x in [0,1,2,3] do
    unless lookup x t == xs.contains x do
      throw <| IO.userError
        s!"Lookup failure on {xs}, key {x}"
  match popMin xs, xs.mergeSort with
  | none, [] => pure ()
  | some (m,tail), y::ys =>
    unless m == y && tail.mergeSort == ys do
      throw <| IO.userError s!"Minimum error on {xs}"
  | _, _ =>
    throw <| IO.userError "Priority queue empty mismatch"
  unless (scores xs).1 == maskOpt xs &&
      scores xs == runRight xs &&
      (scores xs).1 == exhaustive xs do
    throw <| IO.userError s!"Schedule error on {xs}"

open VerifiedAlgorithms.Road

-- Three choices for each of six directed roads.
-- In unit mode both nonzero digits mean a fare of one.
def smallRoad (m : Nat) (unit : Bool) : Graph where
  nodes := [0, 1, 2]
  weight u v :=
    if u = v then none
    else
      let k := 2*u + (if v < u then v else v-1)
      match (m / (3^k)) % 3 with
      | 0 => none
      | 1 => some (if unit then 1 else 0)
      | _ => some (if unit then 1 else 2)

-- Every simple route on three vertices has at most two edges.
def smallReference (g : Graph) (s t : Nat) : Option Nat :=
  Id.run do
  if s == t then return some 0
  let alt := 3 - (s+t)
  let direct := edge g s t
  let via := do
    let x ← edge g s alt
    let y ← edge g alt t
    pure (x+y)
  match direct, via with
  | none, other | other, none => return other
  | some x, some y => return some (min x y)

def checkRoads : IO Unit := do
  let mut total := 0
  for m in List.range 729 do
    for unit in [false, true] do
      let g := smallRoad m unit
      for s in g.nodes do
        let result := if unit then bfs g s else dijkstra g s
        for t in g.nodes do
          let hits :=
            (result.filter (fun e => e.1 == t)).map Prod.snd
          let oracle := smallReference g s t
          unless hits == oracle.toList do
            throw <| IO.userError
              s!"Graph {m}, unit {unit}, {s} to {t}"
          if let some d := oracle then
            let paths := [[], [t], [3 - (s+t), t]]
            let label := prices g s d
            unless label t == d &&
               paths.any (fun vs => certify g s t vs label) do
              throw <| IO.userError
                s!"Certificate failure at {m}, {s} to {t}"
          total := total + 1
  unless total == 13122 do
    throw <| IO.userError "Graph checks incomplete"
  IO.println s!"{total} graph comparisons passed."
  unless certify town 0 3 [2,1,3] ticket &&
      !certify town 0 3 [1,3] inflated &&
      !certify town 0 3 [1,2,3] ticket do
    throw <| IO.userError "Town route check failed"
  IO.println
    "Valid, inflated and broken routes distinguished."


def main : IO Unit := do
  checkRoads
  let mut tested := 0
  let mut batches := 0
  for n in List.range 6 do
    for xs in inputs n do
      models xs
      -- Compare with a library sort and priority groups.
      let sorted := xs.mergeSort
      unless insertion xs == sorted &&
          halveSort xs == sorted &&
          pivotSort xs == sorted do
        throw <| IO.userError s!"Sorts disagree on {xs}"
      let jobs : Manifest :=
        xs.zipIdx.map fun (k,i) => ⟨k, toString i⟩
      let expected :=
        ([0,1,2] : List Nat).flatMap (fun k => lane k jobs)
      unless dispatch jobs == expected do
        throw <| IO.userError s!"Unstable batch {xs}"
      batches := batches + 1
      let a := sorted.toArray
      for k in [0, 1, 2, 3] do
        let (p, c) := narrow a k 0 a.size (Nat.le_refl _)
        let linear :=
          (sorted.takeWhile (fun v => v < k)).length
        unless p == linear && (a.size == 0 || c > 0) &&
            c ≤ probes a 0 && a.size < 2 ^ (probes a 0) do
          throw <| IO.userError
            s!"Binary search error on {a}, key {k}"
        let answer := (List.range xs.length).find?
          (fun j => xs[j]? == some k)
        let cost := match answer with
          | none => xs.length
          | some i => i + 1
        unless firstIndex k xs == answer &&
            measured k xs == (answer, cost) do
          throw <| IO.userError
            s!"Unexpected result on {xs}, key {k}"
        tested := tested + 1
  unless tested == 1456 do
    throw <| IO.userError "Incomplete enumeration"
  IO.println s!"{tested} enumeration checks passed."
  IO.println
    s!"{tested} lower-bound checks passed on sorted copies."
  IO.println (s!"{batches} three-sort and " ++
    "stable-dispatch checks passed.")
  IO.println (s!"{batches} queue, tree, priority " ++
    "and schedule checks passed.")
  for n in [0, 1, 2, 3, 4, 7, 8, 15, 16, 1023, 1024] do
    let a := Array.replicate n 7
    let c := probes a 0
    unless n < 2 ^ c && (c == 0 || 2 ^ (c - 1) ≤ n) &&
        lowerBound a 7 == 0 && lowerBound a 8 == n do
      throw <| IO.userError s!"Unexpected boundary at {n}"
  IO.println "11 power and endpoint checks passed."
  for k in [7, 8] do IO.println (measured k [4, 7, 4, 9, 7])
