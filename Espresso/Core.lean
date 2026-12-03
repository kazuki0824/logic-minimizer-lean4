import Std

/-!+# Binary, single-output Espresso core

The core manipulates symbolic cubes. In particular, subtraction, coverage,
complement, reduction and cover selection do not enumerate truth assignments.
The variable dimension is fixed by the type; every cube is satisfiable.

This is a Lean implementation of the Espresso search strategy, not a line-for-line
port of Berkeley's data structures or tie-breaking rules. Cover selection
exhausts its finite candidate search with branch-and-bound; there is no fixed
node, candidate or iteration cutoff. The outer search is heuristic and does
not promise global minimality.
-/

namespace Espresso

abbrev Assignment (n : Nat) := Fin n → Bool

/-- A cube stores each coordinate once. The vector length is part of its type;
    clients can still read a coordinate using the function notation `c i`. -/
structure Cube (n : Nat) where
  values : Vector (Option Bool) n
  deriving Repr, DecidableEq

instance {n : Nat} : CoeFun (Cube n) (fun _ => Fin n → Option Bool) :=
  ⟨fun c i => c.values.get i⟩

def Cube.ofFn {n : Nat} (f : Fin n → Option Bool) : Cube n := ⟨Vector.ofFn f⟩

@[simp] theorem Cube.ofFn_apply {n : Nat} (f : Fin n → Option Bool) (i : Fin n) :
    Cube.ofFn f i = f i := by
  simp [Cube.ofFn, Vector.get]

abbrev Cover (n : Nat) := List (Cube n)

/-- Cache coordinates once. Without this boundary, a hull represented by a
    function would recursively recompute earlier sharp/hull operations on every
    lookup. The public representation remains dimension-indexed. -/
def materializeCube {n : Nat} (c : Fin n → Option Bool) : Cube n := Cube.ofFn c

@[simp] theorem materializeCube_apply {n : Nat} (c : Fin n → Option Bool) (i : Fin n) :
    materializeCube c i = c i := by
  simp [materializeCube]

def cubeMatches {n : Nat} (c : Cube n) (v : Assignment n) : Bool :=
  (List.finRange n).all fun i =>
    match c i with
    | none => true
    | some b => b == v i

def covered {n : Nat} (cs : Cover n) (v : Assignment n) : Bool :=
  cs.any (cubeMatches · v)

def universeCube (n : Nat) : Cube n := Cube.ofFn fun _ => none

def minterm {n : Nat} (v : Assignment n) : Cube n := Cube.ofFn fun i => some (v i)

def setLiteral {n : Nat} (c : Cube n) (i : Fin n) (b : Option Bool) : Cube n :=
  ⟨c.values.set i.val b i.isLt⟩

@[simp] theorem setLiteral_apply {n : Nat} (c : Cube n) (i j : Fin n) (b : Option Bool) :
    setLiteral c i b j = (if j = i then b else c j) := by
  change (c.values.set i.val b i.isLt)[j.val] =
    if j = i then b else c.values[j.val]
  rw [Vector.getElem_set]
  simp [Fin.ext_iff, eq_comm]

def dropLiteral {n : Nat} (c : Cube n) (i : Fin n) : Cube n :=
  setLiteral c i none

def cubeEqual {n : Nat} (a b : Cube n) : Bool :=
  decide (a = b)

/-- `cubeSubsumes a b` means that every point of `b` belongs to `a`. -/
def cubeSubsumes {n : Nat} (a b : Cube n) : Bool :=
  (List.finRange n).all fun i =>
    match a i with
    | none => true
    | some x => b i == some x

def cubeDisjoint {n : Nat} (a b : Cube n) : Bool :=
  (List.finRange n).any fun i =>
    match a i, b i with
    | some x, some y => x != y
    | _, _ => false

def cubeIntersection {n : Nat} (a b : Cube n) : Option (Cube n) :=
  if cubeDisjoint a b then none
  else some (materializeCube fun i => (a i).or (b i))

def coverIntersection {n : Nat} (as bs : Cover n) : Cover n :=
  as.flatMap fun a => bs.filterMap (cubeIntersection a)

/-- Orthogonal sharp: a disjoint cover of `a \ b`. Each split emits the side
    outside `b` and continues with the side inside that literal of `b`. -/
def sharp {n : Nat} (a b : Cube n) : Cover n :=
  if cubeDisjoint a b then [a]
  else
    let (_, pieces) := (List.finRange n).foldl (fun (state : Cube n × Cover n) i =>
      let (inside, pieces) := state
      match inside i, b i with
      | none, some value =>
        (setLiteral inside i (some value),
          setLiteral inside i (some (!value)) :: pieces)
      | _, _ => state) (a, [])
    pieces.reverse

/-- Remove duplicate and subsumed cubes, without enumerating their points. -/
def normalize {n : Nat} (cs : Cover n) : Cover n :=
  (cs.foldl (fun acc c =>
    if acc.any (fun d => cubeSubsumes d c) then acc
    else c :: acc.filter (fun d => !(cubeSubsumes c d))) []).reverse

/-- A variable may occur positively, negatively, or not at all, but never with
    both polarities. In this case the normalized SOP is its prime cover. -/
def isUnate {n : Nat} (cs : Cover n) : Bool :=
  (List.finRange n).all fun i =>
    !((cs.any fun c => c i == some false) && (cs.any fun c => c i == some true))

def coverDifference {n : Nat} (as bs : Cover n) : Cover n :=
  bs.foldl (fun rest b => normalize (rest.flatMap (sharp · b))) (normalize as)

def coverSubset {n : Nat} (as bs : Cover n) : Bool :=
  (coverDifference as bs).isEmpty

def coverEquivalent {n : Nat} (as bs : Cover n) : Bool :=
  coverSubset as bs && coverSubset bs as

def complement {n : Nat} (cs : Cover n) : Cover n :=
  coverDifference [universeCube n] cs

def tautology {n : Nat} (cs : Cover n) : Bool :=
  (complement cs).isEmpty

/-- Restrict one variable, then remove that variable's constraint from each
    surviving cube. The ambient dimension stays unchanged. -/
def cofactor {n : Nat} (cs : Cover n) (i : Fin n) (value : Bool) : Cover n :=
  normalize (cs.filterMap fun c =>
    match c i with
    | none => some c
    | some b => if b == value then some (dropLiteral c i) else none)

def literalCount {n : Nat} (c : Cube n) : Nat :=
  ((List.finRange n).filter fun i => (c i).isSome).length

/-- Lexicographic objective: number of products, then number of literals. -/
def cost {n : Nat} (cs : Cover n) : Nat × Nat :=
  (cs.length, cs.foldl (fun s c => s + literalCount c) 0)

def costLess (a b : Nat × Nat) : Bool :=
  (lexOrd.compare a b).isLT

def costLE (a b : Nat × Nat) : Bool :=
  (lexOrd.compare a b).isLE

/-- Connect the executable standard-library comparison to a well-founded order. -/
theorem costLess_cases (a b : Nat × Nat) (h : costLess a b = true) :
    a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) := by
  by_cases hlt : a.1 < b.1
  · exact Or.inl hlt
  · by_cases heq : a.1 = b.1
    · right
      refine ⟨heq, ?_⟩
      by_cases hlt₂ : a.2 < b.2
      · exact hlt₂
      · by_cases heq₂ : a.2 = b.2 <;>
          simp [costLess, lexOrd, compareLex, compareOn, compare, compareOfLessAndEq,
            Ordering.then, Ordering.isLT, hlt, heq, hlt₂, heq₂] at h
    · simp [costLess, lexOrd, compareLex, compareOn, compare, compareOfLessAndEq,
        Ordering.then, Ordering.isLT, hlt, heq] at h

theorem costLess_lex (a b : Nat × Nat) (h : costLess a b = true) :
    Prod.Lex Nat.lt Nat.lt a b := by
  rcases costLess_cases a b h with hleft | ⟨heq, hright⟩
  · exact Prod.Lex.left _ _ hleft
  · cases a with
    | mk a₁ a₂ =>
      cases b with
      | mk b₁ b₂ =>
        simp only [Prod.fst, Prod.snd] at heq hright
        subst b₁
        exact Prod.Lex.right _ hright

theorem costLE_refl (a : Nat × Nat) : costLE a a = true := by
  simp [costLE, lexOrd, compareLex, compareOn, compare, compareOfLessAndEq,
    Ordering.then, Ordering.isLE]

def better {n : Nat} (a b : Cover n) : Bool := costLess (cost a) (cost b)

private def chooseBetter {n : Nat} (a b : Cover n) : Cover n :=
  if better a b then a else b

/-- Keep the original cover if a changed heuristic ever worsens its objective. -/
def keepNonworse {n : Nat} (candidate original : Cover n) : Cover n :=
  if costLE (cost candidate) (cost original) then candidate else original

theorem keepNonworse_cost {n : Nat} (candidate original : Cover n) :
    costLE (cost (keepNonworse candidate original)) (cost original) = true := by
  unfold keepNonworse
  split
  · assumption
  · exact costLE_refl _

private def sortedByLiterals {n : Nat} (cs : Cover n) (ascending : Bool) : Cover n :=
  cs.mergeSort fun a b =>
    if ascending then decide (literalCount a ≤ literalCount b)
    else decide (literalCount b ≤ literalCount a)

def intersectsCover {n : Nat} (c : Cube n) (cs : Cover n) : Bool :=
  cs.any fun d => !(cubeDisjoint c d)

private def absorbedCount {n : Nat} (c : Cube n) (cs : Cover n) : Nat :=
  (cs.filter (cubeSubsumes c)).length

/-- EXPAND chooses an admissible literal deletion that absorbs the largest
    number of reference cubes. OFF-set intersection blocks a deletion.
    The input cube must avoid `offSet`. With all coordinates in `order`, the
    result is a prime implicant of the complement of `offSet`. -/
def expandCube {n : Nat} (offSet : Cover n) (order : List (Fin n))
    (c : Cube n) (reference : Cover n := []) : Cube n :=
  go n c
where
  go : Nat → Cube n → Cube n
    | 0, current => current
    | fuel + 1, current =>
      let choices := order.filterMap fun i =>
        if (current i).isNone then none
        else
          let next := dropLiteral current i
          if intersectsCover next offSet then none else some next
      match choices with
      | [] => current
      | first :: rest =>
        let best := rest.foldl (fun best next =>
          if absorbedCount best reference < absorbedCount next reference then next else best) first
        go fuel best

/-- Expand a whole cover and skip terms already covered by earlier expansions.
    Every input cube must avoid `offSet`; use the full complement of the desired
    function as `offSet` when requiring equivalent output. -/
def expand {n : Nat} (offSet : Cover n) (order : List (Fin n))
    (cs : Cover n) : Cover n :=
  normalize ((sortedByLiterals cs true).foldl (fun acc c =>
    if coverSubset [c] acc then acc
    else expandCube offSet order c cs :: acc) [])

/-- Sequential deletion yields an irredundant subset for `target`. Cubes with
    more literals are considered for deletion first. The caller supplies a pool
    covering `target`. -/
def irredundantFor {n : Nat} (target cs : Cover n) : Cover n :=
  go [] (sortedByLiterals (normalize cs) false)
where
  go (done : Cover n) : Cover n → Cover n
    | [] => done.reverse
    | c :: rest =>
      if coverSubset target (done ++ rest) then go done rest
      else go (c :: done) rest

def irredundant {n : Nat} (cs : Cover n) : Cover n := irredundantFor cs cs

/-- Smallest cube containing a nonempty cover. All represented cubes are
    satisfiable, so the empty cover is exactly the no-point case. -/
def hull {n : Nat} (cs : Cover n) : Option (Cube n) :=
  match cs with
  | [] => none
  | first :: rest => some (materializeCube fun i =>
    match first i with
    | none => none
    | some b => if rest.all (fun c => c i == some b) then some b else none)

/-- REDUCE shrinks a cube to the hull of its exclusive region. Earlier
    reductions are visible to later ones; `fixed` terms are protected. -/
def reduceWithFixed {n : Nat} (fixed cs : Cover n) : Cover n :=
  go [] cs
where
  go (done : Cover n) : Cover n → Cover n
    | [] => done.reverse
    | c :: rest =>
      match hull (coverDifference [c] (fixed ++ done ++ rest)) with
      | none => go done rest
      | some smaller => go (smaller :: done) rest

def reduceCover {n : Nat} (cs : Cover n) : Cover n := reduceWithFixed [] cs

private def flipCoordinate {n : Nat} (c : Cube n) (i : Fin n) : Cube n :=
  setLiteral c i ((c i).map Bool.not)

/-- Points of prime `c` not covered by any alternative prime of `onSet`.
    A point has an alternative prime precisely when flipping a constrained
    coordinate of `c` stays in the ON-set. This test uses symbolic subtraction. -/
def essentialRegion {n : Nat} (onSet : Cover n) (c : Cube n) : Cover n :=
  (List.finRange n).foldl (fun remaining i =>
    if (c i).isNone then remaining
    else coverDifference remaining (onSet.map (flipCoordinate · i))) [c]

/-- Extract globally essential primes from an existing prime cover. -/
def essentialPrimes {n : Nat} (onSet primes : Cover n) : Cover n :=
  primes.filter fun c => !(essentialRegion onSet c).isEmpty

private def cubeWitness {n : Nat} (c : Cube n) : Assignment n :=
  fun i => (c i).getD false

private structure CoverNode (n : Nat) where
  remaining : Cover n
  pool : Cover n
  chosen : Cover n

structure CoverSelection (n : Nat) where
  cover : Cover n
  /-- True means all branches were exhausted for this candidate family only. -/
  complete : Bool
  visited : Nat

private def coverBranches {n : Nat} (v : Assignment n) (node : CoverNode n) :
    List (CoverNode n) :=
  go [] node.pool
where
  go (nonmatching : Cover n) : Cover n → List (CoverNode n)
    | [] => []
    | c :: rest =>
      if cubeMatches c v then
        { remaining := coverDifference node.remaining [c]
          pool := nonmatching.reverse ++ rest
          chosen := c :: node.chosen } :: go nonmatching rest
      else go (c :: nonmatching) rest

private theorem coverBranches_go_pool_lt {n : Nat} (v : Assignment n) (node : CoverNode n)
    (pool kept : Cover n) (child : CoverNode n)
    (h : child ∈ coverBranches.go v node kept pool) :
    child.pool.length < kept.length + pool.length := by
  induction pool generalizing kept with
  | nil => simp [coverBranches.go] at h
  | cons c rest ih =>
    simp only [coverBranches.go] at h
    split at h
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · simp only [List.length_append, List.length_reverse, List.length_cons]
        omega
      · have hlt := ih kept h
        simp only [List.length_cons]
        omega
    · have hlt := ih (c :: kept) h
      simp only [List.length_cons] at hlt ⊢
      omega

private theorem coverBranches_pool_lt {n : Nat} (v : Assignment n) (node child : CoverNode n)
    (h : child ∈ coverBranches v node) : child.pool.length < node.pool.length := by
  simpa using coverBranches_go_pool_lt v node node.pool [] child h

/-- Exact branch-and-bound set-cover selection, without a node-count cutoff.
    Each recursive branch strictly decreases the finite candidate pool; Lean
    checks this termination argument. A complete best cover is always retained.
    No truth-table chart is constructed: residual regions are symbolic covers.
    Candidate cubes may extend beyond `target`; this function solves coverage,
    not equality. The optimizer supplies only implicants of its desired function.
    If `pool` cannot cover `target`, the fallback is `target` itself and
    `complete = false`; it need not then be a subset of `pool`. -/
def selectCover {n : Nat} (target pool : Cover n) :
    CoverSelection n :=
  let pool := normalize pool
  let start := irredundantFor target pool
  if !(coverSubset target pool) then ⟨target, false, 0⟩
  else search { remaining := normalize target, pool := pool, chosen := [] } start 0
where
  search (node : CoverNode n) (best : Cover n) (visited : Nat) : CoverSelection n :=
    match node.remaining with
    | [] =>
      ⟨chooseBetter (irredundantFor target node.chosen) best, true, visited + 1⟩
    | first :: _ =>
      if node.chosen.length ≥ best.length || !(coverSubset node.remaining node.pool) then
        ⟨best, true, visited + 1⟩
      else
        (coverBranches (cubeWitness first) node).attach.foldl (fun result child =>
          search child.val result.cover result.visited) ⟨best, true, visited + 1⟩
  termination_by node.pool.length
  decreasing_by exact coverBranches_pool_lt _ _ _ child.property

structure Config where
  /-- Attempt extra independently reduced seeds when the normal loop stalls. -/
  useLastGasp : Bool := true
  /-- Use SUPER_GASP instead of LAST_GASP, even when `useLastGasp` is false. -/
  useSuperGasp : Bool := false
  deriving Repr

private def withoutCubes {n : Nat} (cs omitted : Cover n) : Cover n :=
  cs.filter fun c => !(omitted.any (cubeEqual c))

/-- Independent reductions retain the link to the corresponding original term.
    Redundant terms have no exclusive region and are omitted. The main optimizer
    calls this on an irredundant cover, where each original has one seed. -/
structure GaspSeed (n : Nat) where
  original : Cube n
  reduced : Cube n
  changed : Bool

def reduceGasp {n : Nat} (current : Cover n) : List (GaspSeed n) :=
  current.filterMap fun c =>
    (hull (coverDifference [c] (withoutCubes current [c]))).map fun reduced =>
      ⟨c, reduced, !(cubeEqual c reduced)⟩

/-- Smallest cube containing both arguments, including when they are disjoint. -/
def cubeHull {n : Nat} (a b : Cube n) : Cube n :=
  Cube.ofFn fun i => if a i == b i then a i else none

/-- OFF-set blocking rows: a row lists the seed literals of which at least one
    must be retained to keep the expanded cube disjoint from that OFF cube. -/
def blockingRows {n : Nat} (offSet : Cover n) (seed : Cube n) : List (List (Fin n)) :=
  offSet.map fun blocker => (List.finRange n).filter fun i =>
    match seed i, blocker i with
    | some a, some b => a != b
    | _, _ => false

/-- Symbolic binary counterpart of PyEDA's `essen_parts`/`essen_raising`.
    Singleton blocking rows force retained literals; rows hit by these forced
    literals are inactive. Literals unused by the remaining rows can be raised
    together without choosing between alternative expansions. This safe rule
    also raises a literal unconstrained by an active OFF cube; PyEDA's positional
    bit-union implementation can leave such a literal free until final expansion,
    so intermediate RAISE cubes are not promised to be identical. -/
def gaspRaise {n : Nat} (offSet : Cover n) (seed : Cube n) : Cube n :=
  let rows := blockingRows offSet seed
  let forced := (rows.filterMap fun row =>
    match row with
    | [i] => some i
    | _ => none).eraseDups
  let active := rows.filter fun row => !(row.any forced.contains)
  Cube.ofFn fun i =>
    if forced.contains i || active.any (fun row => row.contains i) then seed i else none

/-- PyEDA 0.29.0's binary `expand1_gasp` pair procedure. In particular, a target
    is reduced again after the source's original cube is replaced by its reduced
    seed. Only feasible hulls that can cover that enlarged target requirement
    become candidates. Every eligible ordered source/target pair is examined. -/
def lastGaspCandidates {n : Nat} (offSet fixed current : Cover n) : Cover n := Id.run do
  let seeds := reduceGasp current
  let mut candidates : Cover n := []
  for source in seeds do
    if fixed.any (cubeEqual source.original) then continue
    let raised := gaspRaise offSet source.reduced
    for target in seeds do
      if cubeEqual source.original target.original || !target.changed ||
          fixed.any (cubeEqual target.original) then continue
      if intersectsCover (cubeHull raised target.reduced) offSet then continue
      let others := source.reduced :: withoutCubes current [source.original, target.original]
      match hull (coverDifference [target.original] others) with
      | none => pure ()
      | some required =>
        let candidate := cubeHull raised required
        if !(intersectsCover candidate offSet) then
          candidates := candidate :: candidates
  return candidates.reverse

/-- LAST_GASP: independent reduction, feasible source/target pair generation,
    prime expansion, then selection from old and new primes. This follows the
    binary pair procedure in PyEDA 0.29.0 `gasp.c`; expansion tie-breaking and
    cover selection remain specific to this implementation. -/
def lastGasp {n : Nat} (onSet offSet fixed current : Cover n) : Cover n :=
  let candidates := lastGaspCandidates offSet fixed current
  if candidates.isEmpty then current
  else
    let newPrimes := expand offSet (List.finRange n) (normalize candidates)
    chooseBetter (selectCover onSet (current ++ newPrimes)).cover current

structure PrimeEnumeration (n : Nat) where
  primes : Cover n
  /-- All branches for the supplied seed(s) were exhausted. This does not claim
      that these seeds generate every prime of the original Boolean function. -/
  complete : Bool
  visited : Nat

private def privateBlockers {n : Nat} (rows : List (List (Fin n)))
    (retained : List (Fin n)) : Bool :=
  retained.all fun i => rows.any fun row =>
    row.contains i && (retained.filter row.contains).length == 1

private def primeBranches {n : Nat} (row retained available : List (Fin n)) :
    List (List (Fin n) × List (Fin n)) :=
  go [] available
where
  go (nonmatching : List (Fin n)) : List (Fin n) →
      List (List (Fin n) × List (Fin n))
    | [] => []
    | i :: rest =>
      if row.contains i then
        (i :: retained, nonmatching.reverse ++ rest) :: go nonmatching rest
      else go (i :: nonmatching) rest

private theorem primeBranches_go_available_lt {n : Nat}
    (row retained pool kept : List (Fin n)) (child : List (Fin n) × List (Fin n))
    (h : child ∈ primeBranches.go row retained kept pool) :
    child.2.length < kept.length + pool.length := by
  induction pool generalizing kept with
  | nil => simp [primeBranches.go] at h
  | cons i rest ih =>
    simp only [primeBranches.go] at h
    split at h
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · simp only [List.length_append, List.length_reverse, List.length_cons]
        omega
      · have hlt := ih kept h
        simp only [List.length_cons]
        omega
    · have hlt := ih (i :: kept) h
      simp only [List.length_cons] at hlt ⊢
      omega

private theorem primeBranches_available_lt {n : Nat}
    (row retained available : List (Fin n)) (child : List (Fin n) × List (Fin n))
    (h : child ∈ primeBranches row retained available) :
    child.2.length < available.length := by
  simpa using primeBranches_go_available_lt row retained available [] child h

/-- Enumerate prime supercubes of one valid seed as inclusion-minimal hitting
    sets of its OFF-set blocking rows. This is the binary problem solved by
    PyEDA's `find_all_primes`; no truth table or global prime chart is built.

    The search is deterministic and enumerates every prime supercube.
    Each branch strictly decreases the available-literal list; Lean verifies
    that termination argument without a depth counter or candidate cutoff.
    The number of internal nodes can still be exponential. An invalid seed has
    no valid supercube and returns an empty complete enumeration. -/
def primeSupercubes {n : Nat} (offSet : Cover n) (seed : Cube n) : PrimeEnumeration n :=
  let rows := blockingRows offSet seed
  if rows.any List.isEmpty then ⟨[], true, 0⟩
  else
    let available := (List.finRange n).filter fun i => (seed i).isSome
    search rows [] available
where
  search (rows : List (List (Fin n)))
      (retained available : List (Fin n)) : PrimeEnumeration n :=
    if !(privateBlockers rows retained) then ⟨[], true, 1⟩
    else
      let remaining := rows.filter fun row => !(row.any retained.contains)
      match remaining with
      | [] =>
        ⟨[Cube.ofFn fun i => if retained.contains i then seed i else none], true, 1⟩
      | first :: _ =>
        (primeBranches first retained available).attach.foldl (fun result child =>
          let found := search rows child.val.1 child.val.2
          { primes := result.primes ++ found.primes
            complete := result.complete && found.complete
            visited := result.visited + found.visited }) ⟨[], true, 1⟩
  termination_by available.length
  decreasing_by exact primeBranches_available_lt _ _ _ _ child.property

/-- Collect complete prime-supercube enumerations of the independent reduced
    seeds, then remove duplicate primes. -/
def superGaspCandidates {n : Nat} (offSet fixed current : Cover n) : PrimeEnumeration n := Id.run do
  let seeds := (reduceGasp current).filter fun s => !(fixed.any (cubeEqual s.original))
  let mut candidates : Cover n := []
  let mut complete := true
  let mut visited := 0
  for seed in seeds do
    let found := primeSupercubes offSet seed.reduced
    candidates := candidates ++ found.primes
    complete := complete && found.complete
    visited := visited + found.visited
  return ⟨normalize candidates, complete, visited⟩

/-- SUPER_GASP uses prime supercubes of every independently reduced seed, rather
    than LAST_GASP's source/target pairs. It exhausts these candidates and their
    cover selection, but does not enumerate primes unrelated to the seeds and
    therefore does not promise globally minimal SOPs. -/
def superGasp {n : Nat} (onSet offSet fixed current : Cover n) : Cover n :=
  let candidates := superGaspCandidates offSet fixed current
  if candidates.primes.isEmpty then current
  else chooseBetter
    (selectCover onSet (current ++ candidates.primes)).cover current

structure SearchResult (n : Nat) where
  cover : Cover n
  inputCost : Nat × Nat
  outputCost : Nat × Nat
  /-- Number of strictly improving iterations accepted after initialization. -/
  improvingRounds : Nat
  /-- The selected local search reached a point with no strict improvement.
      There is no iteration cutoff. This does not imply global optimality. -/
  converged : Bool

/-- Espresso's EXPAND/IRREDUNDANT initialization, followed by
    REDUCE/EXPAND/IRREDUNDANT and the selected GASP when stalled. No fixed
    iteration count is used: accepted iterations strictly decrease the
    lexicographic pair (products, literals), a well-founded order. -/
def minimizeCoverWithStats {n : Nat} (input : Cover n) (config : Config := {}) :
    SearchResult n :=
  let onSet := normalize input
  let (result, rounds, converged) := if isUnate onSet then (onSet, 0, true) else Id.run do
    let offSet := complement onSet
    let primeCover := expand offSet (List.finRange n) onSet
    let start := (selectCover onSet primeCover).cover
    let fixed := essentialPrimes onSet start
    return improve onSet offSet fixed start 0
  -- This public boundary enforces the advertised objective even if a future
  -- heuristic changes. The semantic certificate belongs to the AST layer.
  let result := keepNonworse result input
  ⟨result, cost input, cost result, rounds, converged⟩
where
  improve (onSet offSet fixed best : Cover n) (rounds : Nat) : Cover n × Nat × Bool :=
      let flexible := withoutCubes best fixed
      let reduced := fixed ++ reduceWithFixed fixed flexible
      let order := if rounds % 2 == 0 then (List.finRange n).reverse else List.finRange n
      let expanded := expand offSet order reduced
      let next := (selectCover onSet (best ++ expanded)).cover
      if h : better next best then improve onSet offSet fixed next (rounds + 1)
      else
        let gasp := if config.useSuperGasp then superGasp onSet offSet fixed best
          else if config.useLastGasp then lastGasp onSet offSet fixed best else best
        if hg : better gasp best then improve onSet offSet fixed gasp (rounds + 1)
        else (best, rounds, true)
  termination_by ((cost best).1, (cost best).2)
  decreasing_by
    all_goals apply costLess_lex
    all_goals assumption

def minimizeCover {n : Nat} (cs : Cover n) (config : Config := {}) : Cover n :=
  (minimizeCoverWithStats cs config).cover

/-- The advertised two-level objective cannot worsen, independently of the
    optimizer's search choices. -/
theorem minimizeCover_cost {n : Nat} (cs : Cover n) (config : Config := {}) :
    costLE (cost (minimizeCover cs config)) (cost cs) = true := by
  exact keepNonworse_cost _ cs

theorem minimizeCover_cost_le {n : Nat} (cs : Cover n) (config : Config := {}) :
    costLE (cost (minimizeCover cs config)) (cost cs) = true :=
  minimizeCover_cost cs config

end Espresso
