import Std
import Std.Tactic.BVDecide.Bitblast.BoolExpr.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Logic.Function.Basic

/-!
Small, independently verified acceptance checker for Boolean expressions.
The optimizer is outside the trusted part of this module. Equivalence is
checked by Shannon restriction, with constant folding and syntactic equality
pruning; no truth table is materialized. Worst-case running time is exponential.
-/

namespace Espresso

open Std.Tactic.BVDecide (BoolExpr Gate)

abbrev Expr (α : Type) := BoolExpr α

deriving instance DecidableEq for Gate
deriving instance DecidableEq for BoolExpr

def exprVars {α : Type} : Expr α → List α
  | .literal a => [a]
  | .const _ => []
  | .not p => exprVars p
  | .gate _ p q => exprVars p ++ exprVars q
  | .ite c p q => exprVars c ++ exprVars p ++ exprVars q

def exprSize {α : Type} : Expr α → Nat
  | .literal _ | .const _ => 1
  | .not p => 1 + exprSize p
  | .gate _ p q => 1 + exprSize p + exprSize q
  | .ite c p q => 1 + exprSize c + exprSize p + exprSize q

theorem eval_congr {α : Type} (f : Expr α) (u v : α → Bool)
    (h : ∀ a ∈ exprVars f, u a = v a) : BoolExpr.eval u f = BoolExpr.eval v f := by
  induction f with
  | literal a => exact h a (by simp [exprVars])
  | const b => rfl
  | not f ih => simp only [BoolExpr.eval_not, ih h]
  | gate g p q ihp ihq =>
    simp only [BoolExpr.eval_gate]
    rw [ihp (fun a ha => h a (by simp [exprVars, ha])),
        ihq (fun a ha => h a (by simp [exprVars, ha]))]
  | ite c p q ihc ihp ihq =>
    simp only [BoolExpr.eval_ite]
    rw [ihc (fun a ha => h a (by simp [exprVars, ha])),
        ihp (fun a ha => h a (by simp [exprVars, ha])),
        ihq (fun a ha => h a (by simp [exprVars, ha]))]

def smartNot {α : Type} : Expr α → Expr α
  | .const b => .const (!b)
  | .not p => p
  | p => .not p

def smartGate {α : Type} (g : Gate) (p q : Expr α) : Expr α :=
  match g, p, q with
  | _, .const a, .const b => .const (g.eval a b)
  | .and, .const true, q => q
  | .and, .const false, _ => .const false
  | .and, p, .const true => p
  | .and, _, .const false => .const false
  | .or, .const false, q => q
  | .or, .const true, _ => .const true
  | .or, p, .const false => p
  | .or, _, .const true => .const true
  | .xor, .const false, q => q
  | .xor, .const true, q => smartNot q
  | .xor, p, .const false => p
  | .xor, p, .const true => smartNot p
  | .beq, .const true, q => q
  | .beq, .const false, q => smartNot q
  | .beq, p, .const true => p
  | .beq, p, .const false => smartNot p
  | g, p, q => .gate g p q

def smartIte {α : Type} (c p q : Expr α) : Expr α :=
  match c with
  | .const true => p
  | .const false => q
  | _ => .ite c p q

@[simp] theorem smartNot_eval {α : Type} (v : α → Bool) (p : Expr α) :
    BoolExpr.eval v (smartNot p) = !(BoolExpr.eval v p) := by
  cases p <;> simp [smartNot, BoolExpr.eval]

@[simp] theorem smartGate_eval {α : Type} (v : α → Bool) (g : Gate) (p q : Expr α) :
    BoolExpr.eval v (smartGate g p q) = g.eval (BoolExpr.eval v p) (BoolExpr.eval v q) := by
  cases g <;> cases p <;> cases q <;>
    simp [smartGate, smartNot, BoolExpr.eval, Gate.eval] <;>
    split <;> simp_all [smartNot, BoolExpr.eval, Gate.eval]

@[simp] theorem smartIte_eval {α : Type} (v : α → Bool) (c p q : Expr α) :
    BoolExpr.eval v (smartIte c p q) =
      (bif BoolExpr.eval v c then BoolExpr.eval v p else BoolExpr.eval v q) := by
  cases c <;> simp [smartIte, BoolExpr.eval]
  split <;> simp_all [BoolExpr.eval]

/-- Compatibility name for mathlib's point update; no separate implementation. -/
abbrev setVar {α : Type} [DecidableEq α] (v : α → Bool) (a : α) (b : Bool) : α → Bool :=
  Function.update v a b

def restrict {α : Type} [DecidableEq α] (a : α) (b : Bool) : Expr α → Expr α
  | .literal x => if x = a then .const b else .literal x
  | .const c => .const c
  | .not p => smartNot (restrict a b p)
  | .gate g p q => smartGate g (restrict a b p) (restrict a b q)
  | .ite c p q => smartIte (restrict a b c) (restrict a b p) (restrict a b q)

@[simp] theorem restrict_eval {α : Type} [DecidableEq α]
    (v : α → Bool) (a : α) (b : Bool) (f : Expr α) :
    BoolExpr.eval v (restrict a b f) = BoolExpr.eval (setVar v a b) f := by
  induction f with
  | literal x => by_cases h : x = a <;> simp [restrict, setVar, Function.update_apply, h]
  | const c => rfl
  | not p ih => simp [restrict, ih]
  | gate g p q ihp ihq => simp [restrict, ihp, ihq]
  | ite c p q ihc ihp ihq => simp [restrict, ihc, ihp, ihq]

/-- Equality shortcut plus Shannon restriction. The list need not be duplicate-free. -/
def equivalentOn {α : Type} [DecidableEq α] : List α → Expr α → Expr α → Bool
  | [], f, g => decide (BoolExpr.eval (fun _ => false) g = BoolExpr.eval (fun _ => false) f)
  | a :: xs, f, g =>
    if f = g then true else
      equivalentOn xs (restrict a false f) (restrict a false g) &&
      equivalentOn xs (restrict a true f) (restrict a true g)

theorem equivalentOn_sound {α : Type} [DecidableEq α] (xs : List α)
    (f g : Expr α) (v : α → Bool)
    (h : equivalentOn xs f g = true)
    (outside : ∀ a, a ∉ xs → v a = false) : BoolExpr.eval v g = BoolExpr.eval v f := by
  induction xs generalizing f g v with
  | nil =>
    have hv : v = (fun _ => false) := funext (fun a => outside a (by simp))
    rw [hv]
    exact of_decide_eq_true h
  | cons a xs ih =>
    simp only [equivalentOn] at h
    split at h
    · rename_i heq
      rw [heq]
    · have branches := Bool.and_eq_true_iff.mp h
      have branch : equivalentOn xs (restrict a (v a) f) (restrict a (v a) g) = true := by
        cases hv : v a
        · exact branches.1
        · exact branches.2
      have hu : ∀ x, x ∉ xs → setVar v a false x = false := by
        intro x hx
        by_cases heq : x = a
        · simp [setVar, Function.update_apply, heq]
        · simp only [setVar, Function.update_apply, if_neg heq]
          exact outside x (by simp [heq, hx])
      have hv : setVar (setVar v a false) a (v a) = v := by
        funext x
        by_cases heq : x = a <;> simp [setVar, Function.update_apply, heq]
      have result := ih (restrict a (v a) f) (restrict a (v a) g) (setVar v a false) branch hu
      simpa only [restrict_eval, hv] using result

/-- mathlib's deduplication preserves the previous last-occurrence ordering. -/
abbrev uniqueVars {α : Type} [DecidableEq α] (xs : List α) : List α := xs.dedup

@[simp] theorem mem_uniqueVars {α : Type} [DecidableEq α] (a : α) (xs : List α) :
    a ∈ uniqueVars xs ↔ a ∈ xs := List.mem_dedup

def equivalent {α : Type} [DecidableEq α] (f g : Expr α) : Bool :=
  equivalentOn (uniqueVars (exprVars f ++ exprVars g)) f g

theorem equivalent_sound {α : Type} [DecidableEq α] {f g : Expr α}
    (h : equivalent f g = true) (v : α → Bool) : BoolExpr.eval v g = BoolExpr.eval v f := by
  let xs := uniqueVars (exprVars f ++ exprVars g)
  let u : α → Bool := fun a => if a ∈ xs then v a else false
  have hu : ∀ a, a ∉ xs → u a = false := by
    intro a ha
    simp [u, ha]
  have heq := equivalentOn_sound xs f g u h hu
  have hf : BoolExpr.eval u f = BoolExpr.eval v f := by
    apply eval_congr
    intro a ha
    have hm : a ∈ xs := by simp [xs, ha]
    simp [u, hm]
  have hg : BoolExpr.eval u g = BoolExpr.eval v g := by
    apply eval_congr
    intro a ha
    have hm : a ∈ xs := by simp [xs, ha]
    simp [u, hm]
  simpa only [hf, hg] using heq

theorem equivalentOn_complete {α : Type} [DecidableEq α] (xs : List α)
    (f g : Expr α) (h : ∀ v, BoolExpr.eval v g = BoolExpr.eval v f) :
    equivalentOn xs f g = true := by
  induction xs generalizing f g with
  | nil => exact decide_eq_true (h (fun _ => false))
  | cons a xs ih =>
    simp only [equivalentOn]
    split
    · rfl
    · apply Bool.and_eq_true_iff.mpr
      constructor
      · exact ih _ _ (fun v => by simpa only [restrict_eval] using h (setVar v a false))
      · exact ih _ _ (fun v => by simpa only [restrict_eval] using h (setVar v a true))

theorem equivalent_complete {α : Type} [DecidableEq α] {f g : Expr α}
    (h : ∀ v, BoolExpr.eval v g = BoolExpr.eval v f) : equivalent f g = true :=
  equivalentOn_complete _ f g h

theorem equivalent_iff {α : Type} [DecidableEq α] (f g : Expr α) :
    equivalent f g = true ↔ ∀ v, BoolExpr.eval v g = BoolExpr.eval v f :=
  ⟨fun h => equivalent_sound h, equivalent_complete⟩

inductive RejectionReason
  | inequivalent
  | introducedVariable
  | largerExpression
  deriving Repr, DecidableEq

/-- General SOP minimization preserves semantics and does not introduce atoms.
    Its syntax tree may be larger than an input using compact XOR/ITE gates. -/
structure CertifiedExpr {α : Type} (original : Expr α) where
  expr : Expr α
  sound : ∀ v, BoolExpr.eval v expr = BoolExpr.eval v original
  support : ∀ a ∈ exprVars expr, a ∈ exprVars original

def originalCertified {α : Type} (f : Expr α) : CertifiedExpr f :=
  ⟨f, fun _ => rfl, fun _ h => h⟩

/-- The separate simplifier additionally guarantees nonincreasing AST size. -/
structure SizePreservingExpr {α : Type} (original : Expr α) extends CertifiedExpr original where
  size_le : exprSize expr ≤ exprSize original

def originalSizePreserving {α : Type} (f : Expr α) : SizePreservingExpr f :=
  ⟨originalCertified f, Nat.le_refl _⟩

/-- Detailed failure is observable; callers can distinguish fallback from optimization. -/
def certify {α : Type} [DecidableEq α] (f g : Expr α) :
    Except RejectionReason (CertifiedExpr f) :=
  if heq : equivalent f g = true then
    if hvars : (exprVars g).all (fun a => decide (a ∈ exprVars f)) = true then
      .ok ⟨g, equivalent_sound heq,
        fun a ha => of_decide_eq_true (List.all_eq_true.mp hvars a ha)⟩
    else .error .introducedVariable
  else .error .inequivalent

/-- Apply the optional AST-size policy after the common semantic/support checks. -/
def certifySizePreserving {α : Type} [DecidableEq α] (f g : Expr α) :
    Except RejectionReason (SizePreservingExpr f) :=
  match certify f g with
  | .error why => .error why
  | .ok result =>
    if hsize : exprSize result.expr ≤ exprSize f then .ok ⟨result, hsize⟩
    else .error .largerExpression

end Espresso
