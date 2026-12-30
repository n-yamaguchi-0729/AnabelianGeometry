/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedFieldAffineComparison
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.HyperbolicEtaleMixed

/-! # The function field and closed centers of the hyperbolic mixed comparison -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
  {C₁ C₂ U₁ U₂ : Scheme}
  [IsIntegral C₁] [IsIntegral C₂]
  [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂]

local notation "Ω₁" => SeparableClosure U₁.functionField
local notation "Ω₂" => SeparableClosure U₂.functionField
local notation "η₁" => U₁.genericExtensionMorphism Ω₁
local notation "η₂" => U₂.genericExtensionMorphism Ω₂
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) η₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) η₂

local notation "g₁" => SmoothProperCurve.geometricGenus k c₁
local notation "r₁" => Nat.card (GeometricBoundaryPoint k κ c₁ j₁)

/-- The original mixed comparison is realized on the level of separable
closures, first quotients, and closed centers. -/
theorem finiteField_etaleMixed_hyperbolic_field_realization
    (hHyper : 2 < 2 * g₁ + r₁)
    (hExc : (g₁, r₁) ≠ (1, 1))
    (sigma : Set ℕ) (hPrime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ ℓ ≠ ringChar k)
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z) :
    EtaleMixedFieldRealization k κ c₁ c₂ j₁ j₂ sigma e he :=
  etaleMixedFieldRealization_of_first k κ c₁ c₂ j₁ j₂ hHyper sigma hPrime e he
    (finiteField_etaleMixed_hyperbolic_reconstruction
      k κ c₁ c₂ j₁ j₂ η₁ η₂ hHyper hExc sigma hPrime e he)

/-- On affine models the original closed-point equivalence and the full
statement with the given residual characteristic are recovered. -/
theorem finiteField_mixed_reconstruction_of_hyperbolic
    [IsSepClosed κ] [IsNormalIntegral C₁] [IsNormalIntegral C₂]
    [IsAffine U₁] [IsAffine U₂]
    (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hp : (p : ℕ) ∈ sigma)
    (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z)
    (hhyper₁ : 0 < 2 * (g₁ : ℤ) - 2 + (r₁ : ℤ))
    (hhyper₂ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))
    (hExc : (g₁, r₁) ≠ (1, 1)) :
    finiteFieldMixedReconstructionStatement k κ c₁ c₂ j₁ j₂ sigma p hp q hpq
      e he hhyper₁ hhyper₂ := by
  have hq := ringChar.eq k q
  subst q
  exact finiteFieldMixedReconstructionStatement_of_fieldRealization k κ c₁ c₂ j₁ j₂
    sigma p hp hpq e he hhyper₁ hhyper₂
    (finiteField_etaleMixed_hyperbolic_field_realization k κ c₁ c₂ j₁ j₂
      (by omega) hExc sigma ⟨p, hp, Fact.out, hpq⟩ e he)

end AnabelianGeometry.FiniteField
