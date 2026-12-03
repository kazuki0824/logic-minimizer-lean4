import EspressoMathlib

namespace Espresso.Tests.Adapters

open Std.Tactic.BVDecide (BoolExpr)

private def ensure (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw <| IO.userError message

private def valuation (word : Nat) : String → Bool
  | "A" => word.testBit 0
  | "B" => word.testBit 1
  | "C" => word.testBit 2
  | "D" => word.testBit 3
  | "only-original" => word.testBit 4
  | _ => false

private def checkExpr (label : String) (f : Expr String) (config : Config) : IO Unit := do
  let raw := candidate f config
  let report := espressoReport f config
  let result := report.result.expr
  let smaller := simplify f config
  ensure report.rejection.isNone s!"{label}: valid Espresso candidate was rejected"
  for word in List.range 32 do
    ensure (BoolExpr.eval (valuation word) raw == BoolExpr.eval (valuation word) f)
      s!"{label}: raw BoolExpr conversion/optimizer changed semantics"
    ensure (BoolExpr.eval (valuation word) result == BoolExpr.eval (valuation word) f)
      s!"{label}: checked BoolExpr output changed semantics"
    ensure (BoolExpr.eval (valuation word) smaller == BoolExpr.eval (valuation word) f)
      s!"{label}: size-preserving BoolExpr output changed semantics"
  ensure ((exprVars raw).all fun a => decide (a ∈ exprVars f))
    s!"{label}: raw BoolExpr candidate introduced an atom"
  ensure ((exprVars result).all fun a => decide (a ∈ exprVars f))
    s!"{label}: checked BoolExpr output introduced an atom"
  ensure ((exprVars smaller).all fun a => decide (a ∈ exprVars f))
    s!"{label}: size-preserving BoolExpr output introduced an atom"
  ensure (decide (exprSize smaller ≤ exprSize f))
    s!"{label}: size-preserving BoolExpr AST grew"

private def checkFormula (label : String) (f : Formula String) (config : Config) : IO Unit := do
  let raw := candidateFormula f config
  let report := espressoFormulaReport f config
  let result := report.result.formula
  let smaller := simplifyFormula f config
  ensure report.rejection.isNone s!"{label}: valid PropForm Espresso candidate was rejected"
  for word in List.range 32 do
    ensure (evalFormula (valuation word) raw == evalFormula (valuation word) f)
      s!"{label}: raw PropForm conversion/optimizer changed semantics"
    ensure (evalFormula (valuation word) result == evalFormula (valuation word) f)
      s!"{label}: checked PropForm output changed semantics"
    ensure (evalFormula (valuation word) smaller == evalFormula (valuation word) f)
      s!"{label}: size-preserving PropForm output changed semantics"
  ensure ((formulaVars raw).all fun a => decide (a ∈ formulaVars f))
    s!"{label}: raw PropForm candidate introduced an atom"
  ensure ((formulaVars result).all fun a => decide (a ∈ formulaVars f))
    s!"{label}: checked PropForm output introduced an atom"
  ensure ((formulaVars smaller).all fun a => decide (a ∈ formulaVars f))
    s!"{label}: size-preserving PropForm output introduced an atom"
  ensure (decide (formulaSize smaller ≤ formulaSize f))
    s!"{label}: size-preserving PropForm AST grew"

private def rejectedWith {α : Type} (r : Except RejectionReason α)
    (reason : RejectionReason) : Bool :=
  match r with
  | .error actual => decide (actual = reason)
  | .ok _ => false

def check : IO Unit := do
  let modes : List (String × Config) :=
    [("LAST", {}), ("SUPER", { useSuperGasp := true }),
     ("no GASP", { useLastGasp := false })]
  let a : Expr String := .literal "A"
  let b : Expr String := .literal "B"
  let c : Expr String := .literal "C"
  let d : Expr String := .literal "D"
  let x : Expr String := .literal "only-original"
  let simple : Expr String := .gate .or (.gate .and a b) (.gate .and a (.not b))
  let regression : Expr String := .gate .or
    (.gate .or (.gate .and a (.gate .and (.not c) (.not d)))
      (.gate .and (.not a) (.gate .and b (.not d))))
    (.gate .or (.gate .and a (.gate .and (.not b) c))
      (.gate .and (.not a) (.gate .and (.not b) d)))
  for (mode, config) in modes do
    for (label, f) in
        [("absorption", simple), ("xor", .gate .xor a b),
         ("beq", .gate .beq a b), ("ite", .ite a b c),
         ("shared ite branch", .ite a b b), ("double negation", .not (.not a)),
         ("factored and/or", .gate .and a (.gate .or b c)),
         ("true", .const true), ("false", .const false),
         ("nonindex tautology", .gate .or x (.not x)),
         ("nonindex contradiction", .gate .and x (.not x)),
         ("4-term regression", regression)] do
      checkExpr s!"{mode}/{label}" f config
  ensure (decide (espresso simple = a)) "BoolExpr absorption did not optimize to A"
  ensure (espressoChecked simple |>.isSome) "BoolExpr absorption used fallback"
  let xorReport := espressoReport (.gate .xor a b)
  ensure xorReport.rejection.isNone "Espresso must accept an equivalent XOR SOP expansion"
  ensure (decide (exprSize xorReport.result.expr > exprSize (.gate .xor a b)))
    "compact XOR fixture did not actually exercise permitted AST growth"
  let xorSimple := simplifyReport (.gate .xor a b)
  ensure (decide (xorSimple.rejection = some .largerExpression))
    "size-preserving simplifier must report rejected XOR SOP expansion"
  ensure (decide (xorSimple.result.expr = .gate .xor a b))
    "size-preserving simplifier changed compact XOR after rejecting its expansion"
  ensure (rejectedWith (certify a b) .inequivalent) "BoolExpr inequivalence was accepted"
  ensure (rejectedWith (certify (.const true : Expr String) (.gate .or x (.not x)))
    .introducedVariable) "BoolExpr fresh atom was accepted"
  ensure (match certify a (.gate .or a a) with | .ok _ => true | .error _ => false)
    "general BoolExpr certificate improperly vetoed AST growth"
  ensure (rejectedWith (certifySizePreserving a (.gate .or a a)) .largerExpression)
    "size-preserving BoolExpr certificate accepted a larger candidate"
  let emptyTrue : Expr Empty := .const true
  let emptyFalse : Expr Empty := .const false
  ensure (espressoChecked emptyTrue |>.isSome) "Empty atom type true rejected"
  ensure (espressoChecked emptyFalse |>.isSome) "Empty atom type false rejected"
  let pair : Expr (String × Nat) := .literal ("atom", 1000000)
  ensure (decide (espresso (.not (.not pair)) = pair))
    "arbitrary infinite atom type was not preserved"

  let fa : Formula String := .var "A"
  let fb : Formula String := .var "B"
  let fc : Formula String := .var "C"
  let fx : Formula String := .var "only-original"
  let fsimple : Formula String := .or (.and fa fb) (.and fa (.not fb))
  for (mode, config) in modes do
    for (label, f) in
        [("mathlib absorption", fsimple),
         ("mathlib factored and/or", .and fa (.or fb fc)),
         ("mathlib nonindex tautology", .or fx (.not fx)),
         ("mathlib nonindex contradiction", .and fx (.not fx)),
         ("mathlib double negation", .not (.not fa)),
         ("mathlib regression", toFormula "A" regression)] do
      checkFormula s!"{mode}/{label}" f config
  ensure (espressoFormulaChecked fsimple |>.isSome) "PropForm absorption used fallback"
  ensure (match espressoFormula fsimple with | .var name => name == "A" | _ => false)
    "PropForm absorption did not optimize to A"
  ensure (rejectedWith (certifyFormula fa fb) .inequivalent)
    "PropForm inequivalence was accepted"
  ensure (rejectedWith (certifyFormula (.or fa (.not fa)) (.or fb (.not fb)))
    .introducedVariable) "PropForm fresh constant witness was accepted"
  ensure (match certifyFormula fa (.or fa fa) with | .ok _ => true | .error _ => false)
    "general PropForm certificate improperly vetoed AST growth"
  ensure (rejectedWith (certifyFormulaSizePreserving fa (.or fa fa)) .largerExpression)
    "size-preserving PropForm certificate accepted a larger candidate"
  let factored : Formula String := .and fa (.or fb fc)
  let factoredReport := espressoFormulaReport factored
  ensure (factoredReport.rejection.isNone &&
    decide (formulaSize factoredReport.result.formula > formulaSize factored))
    "PropForm Espresso did not accept the larger SOP of A AND (B OR C)"
  ensure (decide ((simplifyFormulaReport factored).rejection = some .largerExpression))
    "PropForm simplifier did not reject the larger final SOP"
  let taut : Formula String := .or fa (.not fa)
  let intermediate : Expr String := .not (.not (.const true))
  let decoded := toFormula "A" intermediate
  ensure (decide (exprSize intermediate < formulaSize taut) &&
    decide (formulaSize decoded > formulaSize taut)) "bad final-decode growth fixture"
  ensure (match certifyFormula taut decoded with | .ok _ => true | .error _ => false)
    "general PropForm certificate rejected final-decode growth"
  ensure (rejectedWith (certifyFormulaSizePreserving taut decoded) .largerExpression)
    "PropForm simplifier checked the intermediate BoolExpr size instead of the final decoded AST"
  let fpair : Formula (String × Nat) := .var ("atom", 1000000)
  let pairResult := espressoFormula (.or fpair (.not fpair))
  ensure ((formulaVars pairResult).all fun atom => atom == ("atom", 1000000))
    "PropForm introduced an atom for a generic constant result"
  IO.println "PASS both AST adapters: LAST/SUPER/no-GASP semantics and support; Espresso permits growth; simplifiers reject final-AST growth; generic/empty atoms; observable rejection"
  (← IO.getStdout).flush

end Espresso.Tests.Adapters
