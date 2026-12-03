import EspressoMathlib

open Espresso

def input : Formula String :=
  .or (.and (.var "A") (.var "B"))
      (.and (.var "A") (.not (.var "B")))

-- A ∧ B ∨ A ∧ ¬B simplifies to A, with the final mathlib AST checked.
#eval (toBoolExpr (espressoFormula input)).toString
#eval (espressoFormulaChecked input).isSome

example (v : String → Bool) :
    evalFormula v (espressoFormula input) = evalFormula v input :=
  espressoFormula_correct input v

-- Constant representation reuses "existing", without inventing an atom.
def taut : Formula String := .or (.var "existing") (.not (.var "existing"))
#eval (toBoolExpr (espressoFormula taut)).toString

-- SOP minimization accepts a larger AST; the separate simplifier preserves size.
def compactXor : Expr String := .gate .xor (.literal "A") (.literal "B")
#eval (espressoReport compactXor).rejection       -- none
#eval (espresso compactXor).toString
#eval (simplifyReport compactXor).rejection       -- some largerExpression
#eval (simplify compactXor).toString              -- original XOR

example : exprSize (simplify compactXor) ≤ exprSize compactXor :=
  simplify_size_le compactXor

-- Complete SUPER_GASP enumeration is optional; no numeric cutoff is configured.
#eval (toBoolExpr (espressoFormula input { useSuperGasp := true })).toString

-- A different finite or infinite atom type works without a Fintype instance.
def sparseNames : Formula Nat :=
  .or (.and (.var 1000000) (.var 9000000))
      (.and (.var 1000000) (.not (.var 9000000)))
#eval (toBoolExpr (espressoFormula sparseNames)).toString
