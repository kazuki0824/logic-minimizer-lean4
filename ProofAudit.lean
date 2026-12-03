import EspressoMathlib

/-! Kernel dependency audit. The expected foundations are Lean's standard
`propext`, `Quot.sound`, and (where elaboration uses it) `Classical.choice`.
Neither `sorryAx` nor native-evaluation axioms are allowed in these results. -/

#print axioms Espresso.equivalent_sound
#print axioms Espresso.equivalent_complete
#print axioms Espresso.equivalent_iff
#print axioms Espresso.restrict_eval
#print axioms Espresso.coverToExpr_eval
#print axioms Espresso.materializeCube_apply
#print axioms Espresso.cubeSubsumes_sound
#print axioms Espresso.cubeDisjoint_sound
#print axioms Espresso.cubeIntersection_semantics
#print axioms Espresso.minimizeCover_cost_le
#print axioms Espresso.costLess_lex
#print axioms Espresso.selectCover
#print axioms Espresso.primeSupercubes
#print axioms Espresso.minimizeCoverWithStats
#print axioms Espresso.espresso_correct
#print axioms Espresso.espresso_no_new_vars
#print axioms Espresso.simplify_correct
#print axioms Espresso.simplify_no_new_vars
#print axioms Espresso.simplify_size_le
#print axioms Espresso.toBoolExpr_eval
#print axioms Espresso.toFormula_eval
#print axioms Espresso.toFormula_no_new_vars
#print axioms Espresso.espressoFormula_correct
#print axioms Espresso.espressoFormula_no_new_vars
#print axioms Espresso.simplifyFormula_correct
#print axioms Espresso.simplifyFormula_no_new_vars
#print axioms Espresso.simplifyFormula_size_le

-- These are theorem applications, not test-specific native certificates.
example (f : Espresso.Formula String) (v : String → Bool) :
    Espresso.evalFormula v (Espresso.espressoFormula f) = Espresso.evalFormula v f :=
  Espresso.espressoFormula_correct f v

example (f : Espresso.Expr String) :
    Espresso.exprSize (Espresso.simplify f) ≤ Espresso.exprSize f :=
  Espresso.simplify_size_le f

example (f : Espresso.Formula String) :
    Espresso.formulaSize (Espresso.simplifyFormula f) ≤ Espresso.formulaSize f :=
  Espresso.simplifyFormula_size_le f
