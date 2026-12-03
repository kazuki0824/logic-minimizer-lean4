import Espresso.Core

/-!
Executable regression tests. The reference evaluator below reads cube
coordinates directly and never calls the implementation's coverage checker.
The native executable (rather than `#guard`/`native_decide`) runs the large
enumerations. These tests are evidence about the actual Lean implementation,
not a second implementation in another programming language.
-/

namespace Espresso.Tests

private def ensure (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw <| IO.userError message

private def progress (message : String) : IO Unit := do
  IO.println message
  (← IO.getStdout).flush

/-- Independent pointwise interpretation, indexed by a binary input word. -/
def oracleCube {n : Nat} (c : Cube n) (word : Nat) : Bool :=
  (List.finRange n).all fun i =>
    match c i with
    | none => true
    | some b => b == word.testBit i.val

def oracleCover {n : Nat} (cs : Cover n) (word : Nat) : Bool :=
  cs.any fun c => oracleCube c word

def oracleMask {n : Nat} (cs : Cover n) : Nat :=
  (List.range (2 ^ n)).foldl (fun mask word =>
    if oracleCover cs word then mask + 2 ^ word else mask) 0

def allCubes : (n : Nat) → List (Cube n)
  | 0 => [Cube.ofFn (fun i => Fin.elim0 i)]
  | n + 1 => (allCubes n).flatMap fun c =>
      [Cube.ofFn (Fin.cases none c), Cube.ofFn (Fin.cases (some false) c),
        Cube.ofFn (Fin.cases (some true) c)]

def mintermOfWord (n word : Nat) : Cube n :=
  Cube.ofFn fun i => some (word.testBit i.val)

def coverOfMask (n mask : Nat) : Cover n :=
  (List.range (2 ^ n)).filterMap fun word =>
    if mask.testBit word then some (mintermOfWord n word) else none

private def oracleCost {n : Nat} (cs : Cover n) : Nat × Nat :=
  (cs.length, (cs.map fun c =>
    ((List.finRange n).filter fun i => (c i).isSome).length).sum)

private def costLE (a b : Nat × Nat) : Bool :=
  decide (a.1 < b.1) || (a.1 == b.1 && decide (a.2 ≤ b.2))

private def oracleIrredundant {n : Nat} (cs : Cover n) : Bool :=
  cs.zipIdx |>.all fun (c, index) =>
    let others := cs.take index ++ cs.drop (index + 1)
    (List.range (2 ^ n)).any fun word =>
      oracleCube c word && !oracleCover others word

private def oraclePrime {n : Nat} (mask : Nat) (cs : Cover n) : Bool :=
  cs.all fun c => (List.finRange n).all fun i =>
    match c i with
    | none => true
    | some _ =>
      let larger : Cube n := Cube.ofFn fun j => if j == i then none else c j
      (List.range (2 ^ n)).any fun word =>
        oracleCube larger word && !mask.testBit word

private def checkResult {n : Nat} (label : String) (input output : Cover n) : IO Unit := do
  let target := oracleMask input
  ensure (oracleMask output == target) s!"{label}: semantic mismatch"
  ensure (costLE (oracleCost output) (oracleCost input))
    s!"{label}: cost increased: {oracleCost input} -> {oracleCost output}"
  ensure (oracleIrredundant output) s!"{label}: redundant output cube"
  ensure (oraclePrime target output) s!"{label}: nonprime output cube"

/-- LAST remains the default; SUPER is explicitly selected by the caller. -/
def checkConfig : IO Unit := do
  let config : Config := {}
  ensure (config.useLastGasp && !config.useSuperGasp)
    "default GASP selection must remain LAST, with SUPER opt-in"
  ensure (Espresso.costLess (1, 100) (2, 0) && !Espresso.costLE (2, 0) (1, 100))
    "cover cost order must compare product count before literal count"
  progress "PASS Config modes: LAST default, SUPER opt-in"

private def sameOrderedCover {n : Nat} (as bs : Cover n) : Bool :=
  (as.map fun c => oracleMask [c]) == (bs.map fun c => oracleMask [c])

/-- Exercise the opt-in branch and its precedence. -/
def checkSuperFunctions : IO Unit := do
  let both : Config := { useSuperGasp := true }
  let onlySuper : Config := { useSuperGasp := true, useLastGasp := false }
  let mut count := 0
  for n in List.range 4 do
    for mask in List.range (2 ^ (2 ^ n)) do
      let input := coverOfMask n mask
      let result := minimizeCover input both
      checkResult s!"SUPER truth table n={n}, mask={mask}" input result
      ensure (sameOrderedCover result (minimizeCover input onlySuper))
        s!"SUPER did not take precedence over LAST: n={n}, mask={mask}"
      ensure (sameOrderedCover result (minimizeCover input both))
        s!"SUPER output was not deterministic: n={n}, mask={mask}"
      count := count + 1
  progress s!"PASS SUPER minimizer: {count} functions n=0..3; semantics/cost/prime/irredundancy, precedence, determinism"

/-- Every possible pair of binary cubes, including the empty coordinate space. -/
def checkPrimitives (maxVariables : Nat := 4) : IO Unit := do
  let mut pairs := 0
  for n in List.range (maxVariables + 1) do
    let cubes := allCubes n
    for a in cubes do
      for b in cubes do
        pairs := pairs + 1
        let diff := sharp a b
        let meet := cubeIntersection a b
        for word in List.range (2 ^ n) do
          let av := oracleCube a word
          let bv := oracleCube b word
          ensure (oracleCover diff word == (av && !bv))
            s!"sharp mismatch: n={n}, pair={pairs}, word={word}"
          let mv := match meet with
            | none => false
            | some c => oracleCube c word
          ensure (mv == (av && bv))
            s!"intersection mismatch: n={n}, pair={pairs}, word={word}"
        let expectedSubsumes := (List.range (2 ^ n)).all fun word =>
          !oracleCube b word || oracleCube a word
        ensure (cubeSubsumes a b == expectedSubsumes)
          s!"subsumption mismatch: n={n}, pair={pairs}"
  progress s!"PASS symbolic primitives: {pairs} cube pairs, n=0..{maxVariables}"

/-- The previous 4-term/12-literal counterexample must not become 5/15. -/
def regressionCover : Cover 4 :=
  [Cube.ofFn (fun i => if i == 0 then some true else if i == 1 then none else some false),
   Cube.ofFn (fun i => if i == 0 then some false else if i == 1 then some true
       else if i == 2 then none else some false),
   Cube.ofFn (fun i => if i == 0 then some true else if i == 1 then some false
       else if i == 2 then some true else none),
   Cube.ofFn (fun i => if i == 0 || i == 1 then some false
       else if i == 2 then none else some true)]

def checkRegressions : IO Unit := do
  ensure (oracleCost regressionCover == (4, 12)) "bad regression fixture"
  let result := minimizeCover regressionCover
  checkResult "4-term input regression" regressionCover result
  checkResult "SUPER 4-term input regression" regressionCover
    (minimizeCover regressionCover { useSuperGasp := true })
  ensure (costLE (oracleCost result) (4, 12)) "4-term regression still present"
  -- Duplicates, strict containment, and joint coverage (consensus term).
  let consensus : Cover 3 :=
    [Cube.ofFn (fun i => if i == 2 then none else some true),
     Cube.ofFn (fun i => if i == 1 then none else some true),
     Cube.ofFn (fun i => if i == 0 then none else some (i == 1))]
  checkResult "consensus" consensus (minimizeCover consensus)
  let dup := consensus ++ consensus
  checkResult "duplicate cover" dup (minimizeCover dup)
  let trueCover : Cover 0 := [Cube.ofFn (fun i => Fin.elim0 i)]
  checkResult "zero-dimensional true" trueCover (minimizeCover trueCover)
  checkResult "zero-dimensional false" ([] : Cover 0) (minimizeCover [])
  progress s!"PASS core regressions: 4-term input -> {oracleCost result}"

private def cube4 (a b c d : Option Bool) : Cube 4 :=
  Cube.ofFn fun i => if i == 0 then a else if i == 1 then b else if i == 2 then c else d

/-- The target must be reduced again after the source replacement. The first
fixture would offer a spurious opportunity if that step were omitted. The
second genuinely produces new candidates and improves the cover. -/
def checkLastGasp : IO Unit := do
  let z := some false
  let o := some true
  let blocked : Cover 4 :=
    [cube4 none z z o, cube4 none z o z, cube4 none o z z,
     cube4 z none o none, cube4 z o none none]
  let blockedOff := complement blocked
  let initialHull := cube4 z none none o
  ensure (!(intersectsCover initialHull blockedOff)) "bad LAST re-reduction fixture: initial hull blocked"
  ensure ((lastGaspCandidates blockedOff [] blocked).isEmpty)
    "LAST skipped the target re-reduction after replacing its source"
  let accepted : Cover 4 :=
    [cube4 z z none o, cube4 z z o none, cube4 z o none z, cube4 z o z none]
  let acceptedOff := complement accepted
  let p := cube4 z none z o
  let q := cube4 z none o z
  let candidates := lastGaspCandidates acceptedOff [] accepted
  ensure (sameOrderedCover candidates [p, q, q, p])
    "LAST did not enumerate the expected ordered source/target opportunities"
  let result := lastGasp accepted acceptedOff [] accepted
  checkResult "direct LAST opportunity" accepted result
  ensure (oracleCost result == (3, 9))
    s!"LAST opportunity did not improve4/12 to3/9: {oracleCost result}"
  progress "PASS LAST procedure: target re-reduction rejects spurious pair; accepted pairs produce new candidates and improve4/12 to3/9"

/-- Distinct presentations of a function must retain the input cost bound. -/
def checkInputCovers : IO Unit := do
  let cubes := allCubes 2
  for mask in List.range (2 ^ cubes.length) do
    let cs := cubes.zipIdx |>.filterMap fun (c, i) =>
      if mask.testBit i then some c else none
    checkResult s!"arbitrary cover mask={mask}" cs (minimizeCover cs)
    checkResult s!"reversed cover mask={mask}" cs.reverse (minimizeCover cs.reverse)
    let target := oracleMask cs
    for (stage, output) in [("normalize", normalize cs),
        ("REDUCE", reduceCover cs), ("IRREDUNDANT", irredundant cs),
        ("EXPAND", expand (complement cs) (List.finRange 2) cs)] do
      ensure (oracleMask output == target)
        s!"{stage} directly changed semantics, cover mask={mask}"
    ensure (oracleMask (complement cs) == 15 - target)
      s!"COMPLEMENT mismatch, cover mask={mask}"
    ensure (tautology cs == (target == 15))
      s!"TAUTOLOGY mismatch, cover mask={mask}"
    for i in List.finRange 2 do
      for value in [false, true] do
        let result := cofactor cs i value
        for word in List.range 4 do
          let updated := if word.testBit i.val == value then word
            else if value then word + 2 ^ i.val else word - 2 ^ i.val
          ensure (oracleCover result word == oracleCover cs updated)
            s!"COFACTOR mismatch, cover mask={mask}, coordinate={i.val}, value={value}"
  -- The core's symbolic operations must work when 2^n enumeration is infeasible.
  let high : Cover 128 :=
    [Cube.ofFn (fun i => if i.val == 0 then some true
      else if i.val == 127 then some false else none),
     Cube.ofFn (fun i => if i.val == 0 then some false
      else if i.val == 127 then some true else none)]
  let highOut := minimizeCover high
  ensure (oracleCost highOut == (2, 4)) "sparse 128-coordinate XOR changed cost"
  for word in [0, 1, 2 ^ 127, 2 ^ 127 + 1, 2 ^ 128 - 1] do
    ensure (oracleCover highOut word == oracleCover high word)
      s!"sparse 128-coordinate XOR mismatch: {word}"
  progress "PASS input covers/direct stages: all 512 two-variable covers and reversals; sparse 128-coordinate XOR"

private def oraclePrimes (n mask : Nat) : Cover n :=
  (allCubes n).filter fun c =>
    ((List.range (2 ^ n)).all fun word => !oracleCube c word || mask.testBit word) &&
      oraclePrime mask [c]

private def oracleSubsumes {n : Nat} (larger smaller : Cube n) : Bool :=
  (List.range (2 ^ n)).all fun word => !oracleCube smaller word || oracleCube larger word

private def sameCubeSet {n : Nat} (as bs : Cover n) : Bool :=
  let left := as.map fun c => oracleMask [c]
  let right := bs.map fun c => oracleMask [c]
  left.length == right.length && left.all right.contains &&
    left.eraseDups.length == left.length && right.eraseDups.length == right.length

/-- Compare the complete prime generator with an independent exhaustive cube
oracle for every feasible seed of every function with at most three variables. -/
def checkPrimeEnumeration : IO Unit := do
  let mut seeds := 0
  for n in List.range 4 do
    for mask in List.range (2 ^ (2 ^ n)) do
      let onSet := coverOfMask n mask
      let offSet := complement onSet
      let expectedPrimes := oraclePrimes n mask
      for seed in allCubes n do
        if (List.range (2 ^ n)).all (fun word => !oracleCube seed word || mask.testBit word) then
          seeds := seeds + 1
          let expected := expectedPrimes.filter fun c => oracleSubsumes c seed
          let actual := primeSupercubes offSet seed
          ensure (actual.complete && sameCubeSet actual.primes expected)
            s!"prime supercube enumeration mismatch: n={n}, mask={mask}, seed={oracleMask [seed]}"
          ensure (sameOrderedCover actual.primes (primeSupercubes offSet seed).primes)
            "prime supercube enumeration is not deterministic"
  ensure (seeds == 1944) s!"unexpected independent prime-oracle case count: {seeds}"
  -- Seven independent two-literal blockers require one retained literal from
  -- each pair: 2^7 = 128 primes, exceeding the removed 64-candidate cap.
  let offPairs : Cover 14 := (List.range 7).map fun pair => Cube.ofFn fun i =>
    if i.val / 2 == pair then some false else none
  let seed : Cube 14 := Cube.ofFn fun _ => some true
  let expected : Cover 14 := (List.range 128).map fun choice => Cube.ofFn fun i =>
    if (i.val % 2 == 1) == choice.testBit (i.val / 2) then some true else none
  let actual := primeSupercubes offPairs seed
  let sameCoords (a b : Cube 14) := (List.finRange 14).all fun i => a i == b i
  ensure (actual.complete && actual.primes.length == 128 &&
    expected.all (fun p => actual.primes.any (sameCoords p)))
    "full prime enumeration stopped at or before the old 64-candidate cap"
  progress s!"PASS complete SUPER prime enumeration: {seeds} seed/function cases n=0..3 vs all-cube oracle; all128 primes of14-variable fixture; determinism"

def checkEssentialPrimes : IO Unit := do
  let mut functions := 0
  for n in List.range 4 do
    for mask in List.range (2 ^ (2 ^ n)) do
      let onSet := coverOfMask n mask
      let primes := oraclePrimes n mask
      let expected := primes.filter fun c =>
        let others := primes.filter fun d => oracleMask [d] != oracleMask [c]
        (List.range (2 ^ n)).any fun word =>
          oracleCube c word && !oracleCover others word
      let actual := essentialPrimes onSet primes
      ensure (actual.length == expected.length && expected.all (fun c =>
        actual.any fun d => oracleMask [c] == oracleMask [d]))
        s!"essential-prime mismatch n={n}, mask={mask}"
      functions := functions + 1
  progress s!"PASS globally essential primes: {functions} functions, n=0..3"

private def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => let rest := subsets xs; rest ++ rest.map (x :: ·)

def checkCoverSelection : IO Unit := do
  let pools := subsets (allCubes 2)
  for pool in pools do
    let target := oracleMask pool
    let best := (subsets pool).foldl (fun best cs =>
      if oracleMask cs == target && costLE (oracleCost cs) (oracleCost best)
      then cs else best) pool
    let result := selectCover pool pool
    ensure result.complete "exact covering search did not complete"
    ensure (oracleMask result.cover == target) "cover selection lost points"
    ensure (oracleCost result.cover == oracleCost best)
      s!"complete cover search was not optimal within its pool: {oracleCost result.cover} vs {oracleCost best}"
  let invalid := selectCover ([universeCube 1] : Cover 1) []
  ensure (!invalid.complete && oracleMask invalid.cover == 3)
    "invalid candidate pool did not return the complete target with failure status"
  -- All 24 two-literal cubes on four variables. At least four are necessary
  -- (each covers4/16 points), and the four polarities of any variable pair
  -- suffice. This small fixture explores619 nodes in the witness search.
  let pairPool : Cover 4 := (allCubes 4).filter fun c => oracleCost [c] == (1, 2)
  let longSearch := selectCover [universeCube 4] pairPool
  ensure (longSearch.complete && oracleMask longSearch.cover == 65535 &&
    oracleCost longSearch.cover == (4, 8))
    "complete covering search truncated the two-literal candidate family"
  ensure (decide (longSearch.visited > 256))
    s!"long-search fixture did not exceed the old node bound: {longSearch.visited}"
  progress s!"PASS complete covering search: all512 two-variable candidate pools vs brute-force subsets; {longSearch.visited} nodes for24-cube fixture; invalid pool"

/-- Machine-readable fixtures for optional comparison with Berkeley Espresso.
The external program is test tooling only; the Lean optimizer never calls it. -/
def differentialFixtures : IO Unit := do
  let cases : List (String × Cover 4) :=
    [("regression", regressionCover), ("false", []),
     ("true", [universeCube 4]), ("xor", coverOfMask 4 26214),
     ("majority", coverOfMask 4 59624), ("parity", coverOfMask 4 27030),
     ("mixed", coverOfMask 4 19823)]
  for (name, input) in cases do
    let output := minimizeCover input
    let cubes := input.map fun c => String.mk ((List.finRange 4).map fun i =>
      match c i with | none => '-' | some false => '0' | some true => '1')
    IO.println s!"{name}\t4\t{oracleMask input}\t{oracleMask output}\t{(oracleCost output).1}\t{(oracleCost output).2}\t{String.intercalate "," cubes}"
  (← IO.getStdout).flush

private def encodeCover {n : Nat} (input : Cover n) : String :=
  String.intercalate "," (input.map fun c => String.mk ((List.finRange n).map fun i =>
    match c i with | none => '-' | some false => '0' | some true => '1'))

private def emitPyedaFixture {n : Nat} (mode name : String) (input : Cover n)
    (config : Config) : IO Unit := do
  let output := minimizeCover input config
  IO.println s!"{mode}\t{name}\t{n}\t{oracleMask input}\t{(oracleCost output).1}\t{(oracleCost output).2}\t{encodeCover input}\t{encodeCover output}"

/-- Actual PyEDA comparisons use the same named and exhaustive fixtures in
both search modes. The Lean search has no fixed iteration/candidate/node cap. -/
def pyedaFixtures : IO Unit := do
  let named : List (String × Cover 4) :=
    [("regression", regressionCover), ("false", []),
     ("true", [universeCube 4]), ("xor", coverOfMask 4 26214),
     ("majority", coverOfMask 4 59624), ("parity", coverOfMask 4 27030),
     ("mixed", coverOfMask 4 19823)]
  for (mode, config) in [("LAST", ({} : Config)),
      ("SUPER", ({ useSuperGasp := true } : Config))] do
    for (name, input) in named do
      emitPyedaFixture mode name input config
    for n in [1, 2, 3] do
      for mask in List.range (2 ^ (2 ^ n)) do
        emitPyedaFixture mode s!"all-n{n}-mask{mask}" (coverOfMask n mask) config
    for index in List.range 64 do
      let mask := (index * 997 + 12345) % 65536
      emitPyedaFixture mode s!"sample4-{index}-mask{mask}" (coverOfMask 4 mask) config
  (← IO.getStdout).flush

/-- Exhaust all Boolean functions, using the raw minimizer, not a wrapper. -/
def checkAllFunctions (maxVariables : Nat := 4) : IO Unit := do
  let mut total := 0
  for n in List.range (maxVariables + 1) do
    let count := 2 ^ (2 ^ n)
    let started ← IO.monoMsNow
    for mask in List.range count do
      let input := coverOfMask n mask
      let output := minimizeCover input
      checkResult s!"truth table n={n}, mask={mask}" input output
      total := total + 1
      if n == 4 && mask % 8192 == 8191 then
        progress s!"  n=4: {mask + 1}/{count} functions checked"
    let elapsed := (← IO.monoMsNow) - started
    progress s!"PASS raw minimizer: n={n}, {count} functions, {elapsed} ms"
  progress s!"PASS exhaustive raw Lean minimizer: {total} functions"

end Espresso.Tests
