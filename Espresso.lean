import Espresso.Core
import Espresso.CoreProofs
import Espresso.Certificate

/-!
Public single-output, binary Boolean-expression API.

Only atoms actually occurring in the input are indexed. Compilation preserves
an existing sum of products; there is no detour through all minterms. Arbitrary
input connectives can still cause exponential SOP expansion. `espressoReport`
exposes certificate rejection; the convenience function returns the original
input on rejection. All returned expressions preserve semantics and support and
may have more syntax-tree nodes than a compact input. The separate `simplify`
API also guarantees that the syntax tree does not grow.
-/

namespace Espresso

open Std.Tactic.BVDecide (BoolExpr Gate)

/-- Compile using the supplied ordered atom support. `vars` must contain every
    input atom; the public candidate function constructs it from the input. -/
def toCover {α : Type} [DecidableEq α] (vars : List α) : Expr α → Cover vars.length
  | .literal a => [Cube.ofFn fun i => if vars[i] = a then some true else none]
  | .const true => [universeCube vars.length]
  | .const false => []
  | .not p => complement (toCover vars p)
  | .gate g p q =>
    let pc := toCover vars p
    let qc := toCover vars q
    match g with
    | .and => normalize (coverIntersection pc qc)
    | .or => normalize (pc ++ qc)
    | .xor => normalize (coverDifference pc qc ++ coverDifference qc pc)
    | .beq => complement (normalize (coverDifference pc qc ++ coverDifference qc pc))
  | .ite c p q =>
    let cc := toCover vars c
    normalize (coverIntersection cc (toCover vars p) ++
      coverIntersection (complement cc) (toCover vars q))

private def cubeExprFold {α : Type} {n : Nat} (names : Fin n → α)
    (c : Cube n) (indices : List (Fin n)) : Expr α :=
  indices.foldr (fun i acc =>
    match c i with
    | none => acc
    | some true => smartGate .and (.literal (names i)) acc
    | some false => smartGate .and (.not (.literal (names i))) acc) (.const true)

def cubeToExpr {α : Type} {n : Nat} (names : Fin n → α) (c : Cube n) : Expr α :=
  cubeExprFold names c (List.finRange n)

def coverToExpr {α : Type} {n : Nat} (names : Fin n → α) (cs : Cover n) : Expr α :=
  cs.foldr (fun c acc => smartGate .or (cubeToExpr names c) acc) (.const false)

private theorem cubeExprFold_eval {α : Type} {n : Nat} (names : Fin n → α)
    (v : α → Bool) (c : Cube n) (indices : List (Fin n)) :
    BoolExpr.eval v (cubeExprFold names c indices) =
      indices.all (fun i => match c i with
        | none => true
        | some b => b == v (names i)) := by
  induction indices with
  | nil => rfl
  | cons i is ih =>
    cases h : c i with
    | none => simp [cubeExprFold, h] at *; exact ih
    | some b => cases b <;> simp_all [cubeExprFold, Gate.eval]

theorem cubeToExpr_eval {α : Type} {n : Nat} (names : Fin n → α)
    (v : α → Bool) (c : Cube n) :
    BoolExpr.eval v (cubeToExpr names c) = cubeMatches c (fun i => v (names i)) :=
  cubeExprFold_eval names v c _

theorem coverToExpr_eval {α : Type} {n : Nat} (names : Fin n → α)
    (v : α → Bool) (cs : Cover n) :
    BoolExpr.eval v (coverToExpr names cs) = covered cs (fun i => v (names i)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simpa [coverToExpr, covered, Gate.eval, cubeToExpr_eval] using
      congrArg (fun b => cubeMatches c (fun i => v (names i)) || b) ih

/-- Optimization candidate before independent acceptance checks. -/
def candidate {α : Type} [DecidableEq α] (f : Expr α) (config : Config := {}) : Expr α :=
  let vars := uniqueVars (exprVars f)
  coverToExpr (fun i => vars[i]) (minimizeCover (toCover vars f) config)

structure ExprReport {α : Type} (original : Expr α) where
  result : CertifiedExpr original
  rejection : Option RejectionReason
  /-- Cost of the symbolic SOP compiled from the input. -/
  inputCoverCost : Nat × Nat
  /-- Cost of the proposed SOP, before the final expression acceptance check. -/
  candidateCoverCost : Nat × Nat
  improvingRounds : Nat
  converged : Bool

def espressoReport {α : Type} [DecidableEq α] (f : Expr α) (config : Config := {}) :
    ExprReport f :=
  let vars := uniqueVars (exprVars f)
  let search := minimizeCoverWithStats (toCover vars f) config
  let proposed := coverToExpr (fun i => vars[i]) search.cover
  let (result, rejection) := match certify f proposed with
    | .ok result => (result, none)
    | .error why => (originalCertified f, some why)
  ⟨result, rejection, search.inputCost, search.outputCost, search.improvingRounds,
    search.converged⟩

def espressoAttempt {α : Type} [DecidableEq α] (f : Expr α) (config : Config := {}) :
    Except RejectionReason (CertifiedExpr f) := certify f (candidate f config)

def espressoChecked {α : Type} [DecidableEq α] (f : Expr α) (config : Config := {}) :
    Option (CertifiedExpr f) := (espressoAttempt f config).toOption

def espressoCertified {α : Type} [DecidableEq α] (f : Expr α) (config : Config := {}) :
    CertifiedExpr f := (espressoReport f config).result

def espresso {α : Type} [DecidableEq α] (f : Expr α) (config : Config := {}) : Expr α :=
  (espressoCertified f config).expr

theorem espresso_correct {α : Type} [DecidableEq α] (f : Expr α) (v : α → Bool)
    (config : Config := {}) : BoolExpr.eval v (espresso f config) = BoolExpr.eval v f :=
  (espressoCertified f config).sound v

theorem espresso_no_new_vars {α : Type} [DecidableEq α] (f : Expr α)
    (config : Config := {}) (a : α) (h : a ∈ exprVars (espresso f config)) :
    a ∈ exprVars f := (espressoCertified f config).support a h

/-- A report for the optional size-preserving simplifier. SOP statistics describe
    the proposed cover even if the AST-size policy returns the original input. -/
structure SimplifyReport {α : Type} (original : Expr α) where
  result : SizePreservingExpr original
  rejection : Option RejectionReason
  inputCoverCost : Nat × Nat
  candidateCoverCost : Nat × Nat
  improvingRounds : Nat
  converged : Bool

def simplifyReport {α : Type} [DecidableEq α] (f : Expr α) (config : Config := {}) :
    SimplifyReport f :=
  let report := espressoReport f config
  let (result, rejection) :=
    if hsize : exprSize report.result.expr ≤ exprSize f then
      (⟨report.result, hsize⟩, report.rejection)
    else (originalSizePreserving f, some RejectionReason.largerExpression)
  ⟨result, rejection, report.inputCoverCost, report.candidateCoverCost,
    report.improvingRounds, report.converged⟩

def simplifyAttempt {α : Type} [DecidableEq α] (f : Expr α) (config : Config := {}) :
    Except RejectionReason (SizePreservingExpr f) :=
  certifySizePreserving f (candidate f config)

def simplifyChecked {α : Type} [DecidableEq α] (f : Expr α) (config : Config := {}) :
    Option (SizePreservingExpr f) := (simplifyAttempt f config).toOption

def simplifyCertified {α : Type} [DecidableEq α] (f : Expr α) (config : Config := {}) :
    SizePreservingExpr f := (simplifyReport f config).result

def simplify {α : Type} [DecidableEq α] (f : Expr α) (config : Config := {}) : Expr α :=
  (simplifyCertified f config).expr

theorem simplify_correct {α : Type} [DecidableEq α] (f : Expr α) (v : α → Bool)
    (config : Config := {}) : BoolExpr.eval v (simplify f config) = BoolExpr.eval v f :=
  (simplifyCertified f config).sound v

theorem simplify_no_new_vars {α : Type} [DecidableEq α] (f : Expr α)
    (config : Config := {}) (a : α) (h : a ∈ exprVars (simplify f config)) :
    a ∈ exprVars f := (simplifyCertified f config).support a h

theorem simplify_size_le {α : Type} [DecidableEq α] (f : Expr α) (config : Config := {}) :
    exprSize (simplify f config) ≤ exprSize f := (simplifyCertified f config).size_le

structure CertifiedCover {n : Nat} (input : Cover n) where
  cover : Cover n
  sound : ∀ v, covered cover v = covered input v
  cost_le : costLE (cost cover) (cost input) = true

/-- Direct SOP API with a semantic certificate and a cost certificate. -/
def minimizeCoverChecked {n : Nat} (input : Cover n) (config : Config := {}) :
    Option (CertifiedCover input) :=
  let result := minimizeCover input config
  if h : equivalent (coverToExpr id input) (coverToExpr id result) = true then
    some ⟨result, fun v => by
      have heq := equivalent_sound h v
      simpa only [coverToExpr_eval, id_eq] using heq,
      minimizeCover_cost input config⟩
  else none

end Espresso
