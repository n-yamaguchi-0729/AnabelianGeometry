/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.HighGenusFieldEquiv
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedFirstOfPlaceOrders

/-! # The full étale first quotient of a curve of genus at least two -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.GeneralizedJacobian EtaleFundamentalGroups.Tame
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.FiniteField
open ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension
  Inertia.smoothOpenCurve AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable (k κ : Type) [Field k] [Finite k] [Field κ] [IsAlgClosed κ]
  [Algebra k κ] [IsSepClosure k κ]
  {C D X Y : Scheme} [IsIntegral C] [IsIntegral D]
  (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
  [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
  [GeometricallyIntegral c] [GeometricallyIntegral d]
  (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
  {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
  (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)

local notation "π₁" => arithmeticFundamentalGroupHom k κ (j ≫ c) x
local notation "π₂" => arithmeticFundamentalGroupHom k κ (i ≫ d) y
local notation "g₁" => SmoothProperCurve.geometricGenus k c

open AlgebraicCurve AlgebraicCurve.Divisor CategoryTheory.Limits
open AlgebraicGeometry.SmoothProperCurve
local notation "F₁" => Scheme.functionField (Limits.pullback c (specMap k κ))
local notation "F₂" => Scheme.functionField (Limits.pullback d (specMap k κ))
local notation "M₁" => literalCurveModel (baseChange k c κ)
local notation "M₂" => literalCurveModel (baseChange k d κ)

/-- The marked mixed quotient realizes the full first
action on a curve of genus at least two, including the proper case. -/
theorem finiteField_etaleMixed_firstRealization_of_highGenus
    (sigma : Set ℕ) (hPrime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ ℓ ≠ ringChar k)
    (hg : 2 ≤ g₁)
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z) :
    EtaleMixedFirstRealization k κ c d j i x y sigma e he := by
  let : Algebra κ F₁ := (baseToFunctionField (baseChange k c κ)).toAlgebra
  let : Algebra κ F₂ := (baseToFunctionField (baseChange k d κ)).toAlgebra
  have : GeometricallyIntegral (M₁).toBase :=
    inferInstanceAs (GeometricallyIntegral (baseChange k c κ))
  have : GeometricallyIntegral (M₂).toBase :=
    inferInstanceAs (GeometricallyIntegral (baseChange k d κ))
  obtain ⟨hc₁, hft₁⟩ := literalCurveModel_functionField_properties (baseChange k c κ)
  obtain ⟨hc₂, hft₂⟩ := literalCurveModel_functionField_properties (baseChange k d κ)
  have hgen : 2 ≤ genusFF κ F₁ :=
    hg.trans (geometricGenus_eq_genusFF_baseChange k c κ).le
  obtain ⟨_, f, -, -, -, hpr, -, -, hfirst⟩ :=
    exists_etaleMixedFirstReduction_to_placeOrders k κ c d j i x y sigma hPrime
      (by omega) (by omega) e he
  obtain ⟨σ, φ, hc, ho⟩ :=
    exists_highGenus_fieldEquiv_of_principal M₁ c (Iso.refl _) (Category.id_comp _) hgen f hpr
  exact hfirst σ φ hc ho

end EtaleFundamentalGroups.Tame
