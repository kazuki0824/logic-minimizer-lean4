import Espresso.Core

/-! Kernel-checked semantics of the core predicates and cube intersection.
The public optimizer additionally checks the whole returned function independently
in `Certificate`. Search quality and the internal sharp/search implementation are
not assumptions of that certificate. -/

namespace Espresso

theorem cubeMatches_iff {n : Nat} (c : Cube n) (v : Assignment n) :
    cubeMatches c v = true ↔ ∀ i b, c i = some b → v i = b := by
  unfold cubeMatches
  rw [List.all_eq_true]
  constructor
  · intro h i b hi
    have hb := h i (by simp [List.finRange])
    have hb' : b = v i := by simpa [hi] using hb
    exact hb'.symm
  · intro h i _
    cases hi : c i with
    | none => simp [hi]
    | some b => simp [hi, h i b hi]

theorem cubeSubsumes_iff {n : Nat} (a b : Cube n) :
    cubeSubsumes a b = true ↔ ∀ i value, a i = some value → b i = some value := by
  unfold cubeSubsumes
  rw [List.all_eq_true]
  constructor
  · intro h i value hi
    have hb := h i (by simp [List.finRange])
    simpa [hi] using hb
  · intro h i _
    cases hi : a i with
    | none => simp [hi]
    | some value => simp [hi, h i value hi]

theorem cubeSubsumes_sound {n : Nat} {a b : Cube n}
    (h : cubeSubsumes a b = true) (v : Assignment n)
    (hb : cubeMatches b v = true) : cubeMatches a v = true := by
  apply (cubeMatches_iff a v).mpr
  intro i value hi
  exact (cubeMatches_iff b v).mp hb i value ((cubeSubsumes_iff a b).mp h i value hi)

theorem cubeDisjoint_iff {n : Nat} (a b : Cube n) :
    cubeDisjoint a b = true ↔
      ∃ i x y, a i = some x ∧ b i = some y ∧ x ≠ y := by
  unfold cubeDisjoint
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, _, h⟩
    cases ha : a i with
    | none => simp [ha] at h
    | some x =>
      cases hb : b i with
      | none => simp [ha, hb] at h
      | some y => exact ⟨i, x, y, ha, hb, by simpa [ha, hb] using h⟩
  · rintro ⟨i, x, y, ha, hb, hne⟩
    exact ⟨i, by simp [List.finRange], by simp [ha, hb, hne]⟩

theorem cubeDisjoint_sound {n : Nat} {a b : Cube n}
    (h : cubeDisjoint a b = true) (v : Assignment n) :
    ¬(cubeMatches a v = true ∧ cubeMatches b v = true) := by
  rcases (cubeDisjoint_iff a b).mp h with ⟨i, x, y, ha, hb, hne⟩
  rintro ⟨hva, hvb⟩
  exact hne (((cubeMatches_iff a v).mp hva i x ha).symm.trans
    ((cubeMatches_iff b v).mp hvb i y hb))

private theorem compatible_value {n : Nat} {a b : Cube n}
    (h : cubeDisjoint a b = false) (i : Fin n) (x y : Bool)
    (ha : a i = some x) (hb : b i = some y) : x = y := by
  by_cases hne : x = y
  · exact hne
  · have ht := (cubeDisjoint_iff a b).mpr ⟨i, x, y, ha, hb, hne⟩
    simp_all

theorem cubeIntersection_semantics {n : Nat} (a b : Cube n) (v : Assignment n) :
    covered (cubeIntersection a b).toList v = (cubeMatches a v && cubeMatches b v) := by
  cases hd : cubeDisjoint a b with
  | true =>
    have hnot := cubeDisjoint_sound hd v
    cases ha : cubeMatches a v <;> cases hb : cubeMatches b v <;>
      simp_all [cubeIntersection, covered]
  | false =>
    simp only [cubeIntersection, hd, Bool.false_eq_true, ↓reduceIte,
      Option.toList_some, covered, List.any_cons, List.any_nil, Bool.or_false]
    rw [Bool.eq_iff_iff, Bool.and_eq_true]
    constructor
    · intro hc
      have hc' := (cubeMatches_iff _ v).mp hc
      constructor
      · apply (cubeMatches_iff a v).mpr
        intro i value ha
        exact hc' i value (by simp [ha])
      · apply (cubeMatches_iff b v).mpr
        intro i value hb
        cases ha : a i with
        | none => exact hc' i value (by simp [ha, hb])
        | some other =>
          have heq := compatible_value hd i other value ha hb
          exact hc' i value (by simp [ha, heq])
    · rintro ⟨ha, hb⟩
      apply (cubeMatches_iff _ v).mpr
      intro i value hi
      simp only [materializeCube_apply] at hi
      cases hai : a i with
      | none =>
        exact (cubeMatches_iff b v).mp hb i value (by simpa [hai] using hi)
      | some other =>
        have heq : other = value := by simpa [hai] using hi
        subst other
        exact (cubeMatches_iff a v).mp ha i value hai

end Espresso
