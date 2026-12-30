/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedFirstThreeBoundary
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.GenusOneEtaleMixed
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.HighGenusEtaleMixed
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.HyperbolicCases

/-! # The full marked étale first action over finite fields -/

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
local notation "r₁" => Nat.card (GeometricBoundaryPoint k κ c j)

open EtaleFundamentalGroups.Tame

/-- Away from type (1,1) the mixed quotient realizes the entire first
action, including wild inertia, at the given geometric points. -/
theorem finiteField_etaleMixed_hyperbolic_reconstruction
    (hHyper : 2 < 2 * g₁ + r₁)
    (hExc : (g₁, r₁) ≠ (1, 1))
    (sigma : Set ℕ) (hPrime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ ℓ ≠ ringChar k)
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z) :
    EtaleMixedFirstRealization k κ c d j i x y sigma e he := by
  rcases hyperbolic_types_except_one_one hHyper hExc with hr | ht | hg
  · exact etaleMixedFirstRealization_of_three_boundary k κ c d j i x y hr sigma hPrime e he
  · exact finiteField_etaleMixed_firstRealization_of_type_one_two
      k κ c d j i x y sigma hPrime ht e he
  · exact finiteField_etaleMixed_firstRealization_of_highGenus
      k κ c d j i x y sigma hPrime hg e he

end AnabelianGeometry.FiniteField
