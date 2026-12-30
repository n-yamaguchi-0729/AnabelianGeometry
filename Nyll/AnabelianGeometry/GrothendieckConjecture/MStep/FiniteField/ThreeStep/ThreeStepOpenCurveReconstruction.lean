/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverHyperbolicity
public import Nyll.AnabelianGeometry.FiniteField.GenusZeroConstantModel
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedHyperbolicType
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.ThreeStep.AffineCurves.ThreeStepAffineCurveReconstruction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.ProCGroups.Abelian.ArithmeticThreeStepCovers
public import Nyll.SchemeTheory.FunctionFields.GeometricIntegrality

/-! # Marked three-step reconstruction of punctured hyperbolic curves over finite fields -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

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
local notation "g₂" => SmoothProperCurve.geometricGenus k d
local notation "r₁" => Nat.card (GeometricBoundaryPoint k κ c j)
local notation "r₂" => Nat.card (GeometricBoundaryPoint k κ d i)

private theorem exists_invertible_prime (k : Type) [Field k] :
    ∃ ℓ ∈ (Set.univ : Set ℕ), ℓ.Prime ∧ ℓ ≠ ringChar k := by
  obtain ⟨ℓ, hbound, hprime⟩ := Nat.exists_infinite_primes (ringChar k + 1)
  exact ⟨ℓ, Set.mem_univ _, hprime, ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self _) hbound)⟩

/-- The marked three-step quotient preserves hyperbolicity and determines
both the genus and the number of geometric punctures of a hyperbolic curve.
This also detects properness in every finite characteristic. -/
theorem finiteField_threeStep_hyperbolic_iff_and_type
    (e : ArithmeticThreeStepQuotient (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticThreeStepQuotient (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticThreeStepProjection π₂ (e z) = arithmeticThreeStepProjection π₁ z) :
    ((2 < 2 * g₁ + r₁) ↔ (2 < 2 * g₂ + r₂)) ∧
      (2 < 2 * g₁ + r₁ → (g₁, r₁) = (g₂, r₂)) := by
  exact finiteField_markedMixed_hyperbolic_iff_and_type
    k κ c d j i x y Set.univ (exists_invertible_prime k)
    (mixedEquivOfThreeStep Set.univ π₁ π₂ e he)
    (mixedEquivOfThreeStep_over_base Set.univ π₁ π₂ e he)

/-- The original marked three-step quotient determines a punctured
hyperbolic curve over a finite field up to scheme isomorphism. This includes
type (1,1) in every characteristic. No affineness or target type is prescribed. -/
theorem finiteField_threeStep_open_scheme_isomorphism
    (hHyper : 0 < 2 * (g₁ : ℤ) - 2 + (r₁ : ℤ))
    (hBoundary : Nonempty (GeometricBoundaryPoint k κ c j))
    (e : ArithmeticThreeStepQuotient (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticThreeStepQuotient (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticThreeStepProjection π₂ (e z) = arithmeticThreeStepProjection π₁ z) :
    Nonempty (X ≅ Y) := by
  have hAffine := finiteField_markedMixed_affine_of_nonempty_boundary
    k κ c d j i x y hHyper hBoundary Set.univ (exists_invertible_prime k)
    (mixedEquivOfThreeStep Set.univ π₁ π₂ e he)
    (mixedEquivOfThreeStep_over_base Set.univ π₁ π₂ e he)
  have : IsAffine X := hAffine.1
  have : IsAffine Y := hAffine.2
  have : Nonempty X := ⟨x (IsLocalRing.closedPoint Ω)⟩
  have : Nonempty Y := ⟨y (IsLocalRing.closedPoint Λ)⟩
  have : IsIntegral X := isIntegral_of_isOpenImmersion j
  have : Surjective (j ≫ c) := ⟨fun t => ⟨Nonempty.some inferInstance, Subsingleton.elim _ t⟩⟩
  have : Surjective (i ≫ d) := ⟨fun t => ⟨Nonempty.some inferInstance, Subsingleton.elim _ t⟩⟩
  have : SmoothOfRelativeDimension 1 (j ≫ c) := smoothOfRelativeDimension_comp 0 1 j c
  have : SmoothOfRelativeDimension 1 (i ≫ d) := smoothOfRelativeDimension_comp 0 1 i d
  have : GeometricallyIntegral (j ≫ c) := GeometricallyIntegral.comp_of_isOpenImmersion j c
  have : GeometricallyIntegral (i ≫ d) := GeometricallyIntegral.comp_of_isOpenImmersion i d
  exact finiteField_threeStep_smoothAffine_scheme_isomorphism k κ (j ≫ c) (i ≫ d) x y
    ((geometricallyHyperbolicAffine_iff k κ c j).mpr hHyper) e he

end AnabelianGeometry.FiniteField
