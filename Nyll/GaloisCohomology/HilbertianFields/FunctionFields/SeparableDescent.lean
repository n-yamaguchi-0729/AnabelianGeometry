/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.FunctionFields.EmbeddedPoint
public import Nyll.GaloisCohomology.HilbertianFields.FunctionFields.Independent
public import Nyll.GaloisCohomology.HilbertianFields.RationalDescent.Separable

/-!
# Descent from the embedded rational function field

Once an algebraic element is known to be a rational function in the
extra variable with coefficients from the embedded field, separable
descent removes all coefficients outside the field of the Hilbert point.
-/

@[expose] public section

namespace HilbertianFields.FunctionFields

open IntermediateField

variable {K U E ι : Type*} [Field K] [Field U] [Field E] [Algebra K U] [Algebra K E]

/-- Algebraicity over a smaller intermediate field implies algebraicity
over a larger intermediate field. -/
private theorem algebraic_of_le {A B : IntermediateField K E} (hle : A ≤ B)
    {b : E} (hb : IsAlgebraic A b) : IsAlgebraic B b := by
  let : Algebra A B := (inclusion hle).toAlgebra
  have : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact hb.tower_top B

/-- Separable descent for an embedded Hilbert point with one extra
transcendental element. -/
theorem mem_adjoin_of_embedded_point [Infinite K] (f : U →ₐ[K] E) {x : ι → U}
    (hx : IsHilbertPoint K x) {t : E} (ht : Transcendental f.fieldRange t)
    (hclosed : ∀ z : E, IsAlgebraic (adjoin f.fieldRange {t}) z → z ∈ adjoin f.fieldRange {t})
    {b : E} (hs : IsSeparable (adjoin (adjoin K (Set.range (f ∘ x))) {t}) b) :
    b ∈ adjoin (adjoin K (Set.range (f ∘ x))) {t} := by
  let A := adjoin K (Set.range (f ∘ x))
  let B := extendScalars (adjoin_range_le_fieldRange f x)
  have : Infinite A := Infinite.of_injective (algebraMap K A) (algebraMap K A).injective
  have ha : IsAlgebraic (↥(B ⊔ adjoin A {t})) b :=
    algebraic_of_le le_sup_right hs.isIntegral.isAlgebraic
  have hb : b ∈ B ⊔ adjoin A {t} := by
    rw [← restrictScalars_adjoin_eq_sup] at ha ⊢
    exact hclosed b ha
  have htr : AlgebraicIndependent B (fun _ : Unit ↦ t) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have hr : Set.range (fun _ : Unit ↦ t) = {t} := Set.range_const
  rw [← hr] at hb hs ⊢
  exact mem_adjoin_of_isSeparable B (embedded_point_closed f hx) htr hb hs

end HilbertianFields.FunctionFields
