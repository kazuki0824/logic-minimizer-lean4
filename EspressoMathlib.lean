import Archive.Examples.PropEncodable
import Espresso

/-!
# Espresso adapter for mathlib's `PropEncodable.PropForm`

The variable type is arbitrary in `Type`; it only needs decidable equality to
run the optimizer. Constants use an atom already occurring in the input.
`espressoFormula` optimizes the sum of products and may increase syntax-tree
size. `simplifyFormula` additionally checks the final, decoded mathlib AST and
retains the input when that AST would grow.
-/

namespace Espresso

open Std.Tactic.BVDecide (BoolExpr Gate)

abbrev Formula (α : Type) := PropEncodable.PropForm α

def evalFormula (v : α → Bool) : Formula α → Bool
  | .var a => v a
  | .not p => !(evalFormula v p)
  | .and p q => evalFormula v p && evalFormula v q
  | .or p q => evalFormula v p || evalFormula v q

def formulaVars : Formula α → List α
  | .var a => [a]
  | .not p => formulaVars p
  | .and p q => formulaVars p ++ formulaVars q
  | .or p q => formulaVars p ++ formulaVars q

def formulaSize : Formula α → Nat
  | .var _ => 1
  | .not p => 1 + formulaSize p
  | .and p q => 1 + formulaSize p + formulaSize q
  | .or p q => 1 + formulaSize p + formulaSize q

/-- A constant-free `PropForm` always contains an atom; retain that atom. -/
def firstAtom : Formula α → α
  | .var a => a
  | .not p => firstAtom p
  | .and p _ => firstAtom p
  | .or p _ => firstAtom p

theorem firstAtom_mem (f : Formula α) : firstAtom f ∈ formulaVars f := by
  induction f with
  | var a => simp [firstAtom, formulaVars]
  | not p ih => exact ih
  | and p q ihp _ => exact List.mem_append_left _ ihp
  | or p q ihp _ => exact List.mem_append_left _ ihp

def toBoolExpr : Formula α → BoolExpr α
  | .var a => .literal a
  | .not p => .not (toBoolExpr p)
  | .and p q => .gate .and (toBoolExpr p) (toBoolExpr q)
  | .or p q => .gate .or (toBoolExpr p) (toBoolExpr q)

theorem toBoolExpr_eval (v : α → Bool) (f : Formula α) :
    BoolExpr.eval v (toBoolExpr f) = evalFormula v f := by
  induction f <;> simp [toBoolExpr, evalFormula, BoolExpr.eval, Gate.eval, *]

/-- Convert an expression using the supplied atom only for Boolean constants.
The public optimizer supplies `firstAtom input`, never a default atom. -/
def toFormula (witness : α) : BoolExpr α → Formula α
  | .literal a => .var a
  | .const true => .or (.var witness) (.not (.var witness))
  | .const false => .and (.var witness) (.not (.var witness))
  | .not p => .not (toFormula witness p)
  | .gate g p q =>
    let x := toFormula witness p
    let y := toFormula witness q
    match g with
    | .and => .and x y
    | .or => .or x y
    | .xor => .or (.and x (.not y)) (.and (.not x) y)
    | .beq => .or (.and x y) (.and (.not x) (.not y))
  | .ite c p q =>
    let x := toFormula witness c
    .or (.and x (toFormula witness p)) (.and (.not x) (toFormula witness q))

theorem toFormula_eval (witness : α) (v : α → Bool) (f : BoolExpr α) :
    evalFormula v (toFormula witness f) = BoolExpr.eval v f := by
  induction f with
  | literal a => rfl
  | const b => cases b <;> cases h : v witness <;> simp [toFormula, evalFormula, BoolExpr.eval, h]
  | not p ih => simp [toFormula, evalFormula, BoolExpr.eval, ih]
  | gate g p q ihp ihq =>
    cases g <;> simp [toFormula, evalFormula, BoolExpr.eval, Gate.eval, ihp, ihq]
    all_goals cases h₁ : BoolExpr.eval v p <;> cases h₂ : BoolExpr.eval v q <;> simp [h₁, h₂]
  | ite c p q ihc ihp ihq =>
    simp [toFormula, evalFormula, BoolExpr.eval, ihc, ihp, ihq]
    cases h₁ : BoolExpr.eval v c <;> simp [h₁]

@[simp] theorem toBoolExpr_vars (f : Formula α) :
    exprVars (toBoolExpr f) = formulaVars f := by
  induction f <;> simp [toBoolExpr, exprVars, formulaVars, *]

@[simp] theorem toBoolExpr_size (f : Formula α) :
    exprSize (toBoolExpr f) = formulaSize f := by
  induction f <;> simp [toBoolExpr, exprSize, formulaSize, *]

/-- Only input variables and the explicitly supplied constant witness occur. -/
theorem toFormula_support (witness : α) (f : BoolExpr α) (a : α)
    (ha : a ∈ formulaVars (toFormula witness f)) : a ∈ exprVars f ∨ a = witness := by
  induction f with
  | literal x => simp_all [toFormula, formulaVars, exprVars]
  | const b => cases b <;> simp_all [toFormula, formulaVars, exprVars]
  | not p ih => exact ih ha
  | gate g p q ihp ihq =>
    cases g <;> simp_all [toFormula, formulaVars, exprVars]
    all_goals aesop
  | ite c p q ihc ihp ihq =>
    simp_all [toFormula, formulaVars, exprVars]
    aesop

/-- Using an original atom for constants preserves the original support. -/
theorem toFormula_no_new_vars (original : Formula α) (g : Expr α)
    (h : ∀ a ∈ exprVars g, a ∈ formulaVars original) (a : α)
    (ha : a ∈ formulaVars (toFormula (firstAtom original) g)) :
    a ∈ formulaVars original := by
  rcases toFormula_support (firstAtom original) g a ha with hvars | hwitness
  · exact h a hvars
  · rw [hwitness]
    exact firstAtom_mem original

/-- Semantic and variable guarantees for the final mathlib AST. -/
structure CertifiedFormula (original : Formula α) where
  formula : Formula α
  sound : ∀ v, evalFormula v formula = evalFormula v original
  support : ∀ a ∈ formulaVars formula, a ∈ formulaVars original

/-- The separate expression simplifier also bounds the final AST size. -/
structure SizePreservingFormula (original : Formula α) extends CertifiedFormula original where
  size_le : formulaSize formula ≤ formulaSize original

def originalFormulaCertified (f : Formula α) : CertifiedFormula f :=
  ⟨f, fun _ => rfl, fun _ h => h⟩

def originalSizePreservingFormula (f : Formula α) : SizePreservingFormula f :=
  { toCertifiedFormula := originalFormulaCertified f, size_le := Nat.le_refl _ }

/-- Validate semantics and support without imposing an AST-size objective. -/
def certifyFormula [DecidableEq α] (f g : Formula α) :
    Except RejectionReason (CertifiedFormula f) :=
  if heq : equivalent (toBoolExpr f) (toBoolExpr g) = true then
    if hvars : (formulaVars g).all (fun a => decide (a ∈ formulaVars f)) = true then
      .ok ⟨g, fun v => by
        simpa only [toBoolExpr_eval] using equivalent_sound heq v,
        fun a ha => of_decide_eq_true (List.all_eq_true.mp hvars a ha)⟩
    else .error .introducedVariable
  else .error .inequivalent

/-- Check the size of the final AST, including encoded Boolean constants. -/
def certifyFormulaSizePreserving [DecidableEq α] (f g : Formula α) :
    Except RejectionReason (SizePreservingFormula f) :=
  match certifyFormula f g with
  | .error reason => .error reason
  | .ok result =>
    if hsize : formulaSize result.formula ≤ formulaSize f then
      .ok { toCertifiedFormula := result, size_le := hsize }
    else .error .largerExpression

/-- Raw optimization candidate; public results are checked after conversion. -/
def candidateFormula [DecidableEq α] (f : Formula α) (config : Config := {}) : Formula α :=
  toFormula (firstAtom f) (candidate (toBoolExpr f) config)

def espressoFormulaAttempt [DecidableEq α] (f : Formula α) (config : Config := {}) :
    Except RejectionReason (CertifiedFormula f) :=
  certifyFormula f (candidateFormula f config)

/-- `none` is observable rejection, not a claim that the optimizer succeeded. -/
def espressoFormulaChecked [DecidableEq α] (f : Formula α) (config : Config := {}) :
    Option (CertifiedFormula f) :=
  match espressoFormulaAttempt f config with
  | .ok result => some result
  | .error _ => none

structure FormulaReport (original : Formula α) where
  result : CertifiedFormula original
  rejection : Option RejectionReason
  inputCoverCost : Nat × Nat
  candidateCoverCost : Nat × Nat
  improvingRounds : Nat
  converged : Bool

/-- Total interface with an explicit reason whenever a candidate is rejected. -/
def espressoFormulaReport [DecidableEq α] (f : Formula α) (config : Config := {}) :
    FormulaReport f :=
  let expr := toBoolExpr f
  let vars := uniqueVars (exprVars expr)
  let search := minimizeCoverWithStats (toCover vars expr) config
  let proposed := toFormula (firstAtom f)
    (coverToExpr (fun i => vars[i]) search.cover)
  let (result, rejection) := match certifyFormula f proposed with
    | .ok result => (result, none)
    | .error reason => (originalFormulaCertified f, some reason)
  ⟨result, rejection, search.inputCost, search.outputCost, search.improvingRounds,
    search.converged⟩

def espressoFormulaCertified [DecidableEq α] (f : Formula α) (config : Config := {}) :
    CertifiedFormula f :=
  (espressoFormulaReport f config).result

def espressoFormula [DecidableEq α] (f : Formula α) (config : Config := {}) : Formula α :=
  (espressoFormulaCertified f config).formula

theorem espressoFormula_correct [DecidableEq α] (f : Formula α) (v : α → Bool)
    (config : Config := {}) :
    evalFormula v (espressoFormula f config) = evalFormula v f :=
  (espressoFormulaCertified f config).sound v

theorem espressoFormula_no_new_vars [DecidableEq α] (f : Formula α)
    (config : Config := {}) (a : α) (ha : a ∈ formulaVars (espressoFormula f config)) :
    a ∈ formulaVars f :=
  (espressoFormulaCertified f config).support a ha

/-- Attempt expression simplification, checking the decoded AST's size. -/
def simplifyFormulaAttempt [DecidableEq α] (f : Formula α) (config : Config := {}) :
    Except RejectionReason (SizePreservingFormula f) :=
  certifyFormulaSizePreserving f (candidateFormula f config)

def simplifyFormulaChecked [DecidableEq α] (f : Formula α) (config : Config := {}) :
    Option (SizePreservingFormula f) :=
  (simplifyFormulaAttempt f config).toOption

structure SimplifyFormulaReport (original : Formula α) where
  result : SizePreservingFormula original
  rejection : Option RejectionReason
  inputCoverCost : Nat × Nat
  candidateCoverCost : Nat × Nat
  improvingRounds : Nat
  converged : Bool

/-- Report simplification rejection and return the input with its guarantees. -/
def simplifyFormulaReport [DecidableEq α] (f : Formula α) (config : Config := {}) :
    SimplifyFormulaReport f :=
  let report := espressoFormulaReport f config
  let (result, rejection) :=
    if hsize : formulaSize report.result.formula ≤ formulaSize f then
      ({ toCertifiedFormula := report.result, size_le := hsize }, report.rejection)
    else (originalSizePreservingFormula f, some RejectionReason.largerExpression)
  ⟨result, rejection, report.inputCoverCost, report.candidateCoverCost,
    report.improvingRounds, report.converged⟩

def simplifyFormulaCertified [DecidableEq α] (f : Formula α) (config : Config := {}) :
    SizePreservingFormula f :=
  (simplifyFormulaReport f config).result

/-- Preserve semantic equivalence, original variables, and final AST size. -/
def simplifyFormula [DecidableEq α] (f : Formula α) (config : Config := {}) : Formula α :=
  (simplifyFormulaCertified f config).formula

theorem simplifyFormula_correct [DecidableEq α] (f : Formula α) (v : α → Bool)
    (config : Config := {}) :
    evalFormula v (simplifyFormula f config) = evalFormula v f :=
  (simplifyFormulaCertified f config).sound v

theorem simplifyFormula_no_new_vars [DecidableEq α] (f : Formula α)
    (config : Config := {}) (a : α) (ha : a ∈ formulaVars (simplifyFormula f config)) :
    a ∈ formulaVars f :=
  (simplifyFormulaCertified f config).support a ha

theorem simplifyFormula_size_le [DecidableEq α] (f : Formula α) (config : Config := {}) :
    formulaSize (simplifyFormula f config) ≤ formulaSize f :=
  (simplifyFormulaCertified f config).size_le

end Espresso
