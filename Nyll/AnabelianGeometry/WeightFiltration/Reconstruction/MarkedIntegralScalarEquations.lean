/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedCoefficientGenericSpan
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineEquationsScalarMap
public import Mathlib.RingTheory.Localization.Away.Basic

/-! # Integral scalar equations for marked affine isomorphisms -/

@[expose] public section

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

universe u

private theorem exists_coefficients_of_mapped_denominator
    {R S A A' E E' V J : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing A']
    [Algebra R S] [Algebra R A] [Algebra R A'] [Algebra S A'] [IsScalarTower R S A']
    [Fintype J] (g : A →ₐ[R] A') (equations : E → MvPolynomial V A)
    (equations' : E' → MvPolynomial V A') (j : E → E') (hj : Function.Surjective j)
    (hMap : ∀ e, MvPolynomial.map g.toRingHom (equations e) = equations' (j e))
    (basis : J → A) (r : R) (hr : IsUnit (algebraMap R S r))
    (hdenom : ∀ e d, ∃ w : J → R, r • (equations e).coeff d = ∑ i, w i • basis i) :
    ∃ c : MarkedIsomEquationCoefficients (R := S) (C₀ := J) equations',
      c.elements = g ∘ basis := by
  apply exists_markedIsomEquationCoefficients_of_coeff_mem_span
  intro e' d
  obtain ⟨e, rfl⟩ := hj e'
  rw [← hMap e, MvPolynomial.coeff_map]
  obtain ⟨w, hw⟩ := hdenom e d
  exact mem_span_of_uniformDenominator g ((equations e).coeff d) basis r hr w hw

/-- A single localization supplies the literal scalar equations of both marked
chart presentations. The returned coefficient families are the original
bounded-pole families mapped to the same coefficient localization. -/
theorem exists_away_marked_scalarEquations_of_genericSpans
    {R K A B Aₖ Bₖ I J C₀ D₀ : Type u} [CommRing R] [IsDomain R] [Field K]
    [CommRing A] [CommRing B] [CommRing Aₖ] [CommRing Bₖ]
    [Algebra R K] [IsFractionRing R K] [Algebra R A] [Algebra R B]
    [Algebra R Aₖ] [Algebra R Bₖ] [Algebra K Aₖ] [Algebra K Bₖ]
    [IsScalarTower R K Aₖ] [IsScalarTower R K Bₖ]
    [Fintype I] [Fintype J] [Fintype C₀] [Fintype D₀]
    (a : I → A) (b : J → B) (ra : Finset (MvPolynomial I R)) (rb : Finset (MvPolynomial J R))
    (uA : C₀ → A) (uB : D₀ → B)
    (gA : A →ₐ[R] Aₖ) (gB : B →ₐ[R] Bₖ) (hAinj : Function.Injective gA)
    (hBinj : Function.Injective gB)
    (hA : ∀ e m, gA ((markedIsomFirstAlgebraEquation a rb e).coeff m) ∈
      Submodule.span K (Set.range (gA ∘ uA)))
    (hB : ∀ e m, gB ((markedIsomSecondAlgebraEquation b ra e).coeff m) ∈
      Submodule.span K (Set.range (gB ∘ uB))) :
    ∃ r : R, r ≠ 0 ∧
      let S := Localization.Away r
      let iA := Algebra.TensorProduct.includeRight (R := R) (A := S) (B := A)
      let iB := Algebra.TensorProduct.includeRight (R := R) (A := S) (B := B)
      let _ : DecidableEq (MvPolynomial I S) := Classical.decEq _
      let _ : DecidableEq (MvPolynomial J S) := Classical.decEq _
      let ra' := ra.image (MvPolynomial.map (algebraMap R S))
      let rb' := rb.image (MvPolynomial.map (algebraMap R S))
      ∃ (cA : MarkedIsomEquationCoefficients (R := S) (C₀ := C₀)
            (markedIsomFirstAlgebraEquation (iA ∘ a) rb'))
        (cB : MarkedIsomEquationCoefficients (R := S) (C₀ := D₀)
            (markedIsomSecondAlgebraEquation (iB ∘ b) ra')),
        cA.elements = iA ∘ uA ∧ cB.elements = iB ∘ uB := by
  obtain ⟨rA, hrA, hdenomA⟩ := exists_uniformDenominator_of_polynomialCoefficient_generic_span
    gA hAinj (markedIsomFirstAlgebraEquation a rb) uA hA
  obtain ⟨rB, hrB, hdenomB⟩ := exists_uniformDenominator_of_polynomialCoefficient_generic_span
    gB hBinj (markedIsomSecondAlgebraEquation b ra) uB hB
  refine ⟨rA * rB, mul_ne_zero hrA hrB, ?_⟩
  intro S iA iB decA decB ra' rb'
  have hu : IsUnit (algebraMap R S rA * algebraMap R S rB) := by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (S := S) (rA * rB)
  let fA := Sum.map (markedRelationIndexScalarMap (S := S) rb) (id : I → I)
  let fB := Sum.map (markedRelationIndexScalarMap (S := S) ra) (id : J → J)
  have hfA : Function.Surjective fA :=
    (markedRelationIndexScalarMap_surjective (S := S) rb).sumMap Function.surjective_id
  have hfB : Function.Surjective fB :=
    (markedRelationIndexScalarMap_surjective (S := S) ra).sumMap Function.surjective_id
  obtain ⟨cA, hcA⟩ := exists_coefficients_of_mapped_denominator iA
    (markedIsomFirstAlgebraEquation a rb) (markedIsomFirstAlgebraEquation (iA ∘ a) rb')
    fA hfA (map_markedIsomFirstAlgebraEquation iA a rb) uA rA
    (isUnit_of_mul_isUnit_left hu) hdenomA
  obtain ⟨cB, hcB⟩ := exists_coefficients_of_mapped_denominator iB
    (markedIsomSecondAlgebraEquation b ra) (markedIsomSecondAlgebraEquation (iB ∘ b) ra')
    fB hfB (map_markedIsomSecondAlgebraEquation iB b ra) uB rB
    (isUnit_of_mul_isUnit_right hu) hdenomB
  exact ⟨cA, cB, hcA, hcB⟩

end AnabelianGeometry.WeightFiltration
