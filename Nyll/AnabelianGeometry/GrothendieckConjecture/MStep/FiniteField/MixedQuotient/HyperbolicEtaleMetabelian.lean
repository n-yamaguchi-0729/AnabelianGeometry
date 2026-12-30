/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.HyperbolicEtaleMixedField
public import Nyll.ProCGroups.Abelian.ArithmeticMetabelianMixedQuotient

/-! # Reconstruction from the full geometric metabelian quotient over a finite field -/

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

local notation "g₁" => SmoothProperCurve.geometricGenus k c
local notation "r₁" => Nat.card (GeometricBoundaryPoint k κ c j)

private theorem univ_contains_prime_away (n : ℕ) :
    ∃ ℓ ∈ (Set.univ : Set ℕ), ℓ.Prime ∧ ℓ ≠ n := by
  obtain ⟨ℓ, h, hp⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨ℓ, Set.mem_univ _, hp, ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self _) h)⟩

section

variable {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
  (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)

local notation "π₁" => arithmeticFundamentalGroupHom k κ (j ≫ c) x
local notation "π₂" => arithmeticFundamentalGroupHom k κ (i ≫ d) y

/-- A marked full metabelian isomorphism realizes the entire arithmetic first
action at the given geometric points, including the geometric conjugacy. -/
theorem finiteField_etaleMetabelian_hyperbolic_reconstruction
    (hHyper : 2 < 2 * g₁ + r₁) (hExc : (g₁, r₁) ≠ (1, 1))
    (e : ArithmeticMetabelianQuotient (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticMetabelianQuotient (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticMetabelianProjection π₂ (e z) = arithmeticMetabelianProjection π₁ z) :
    EtaleMixedFirstRealization k κ c d j i x y Set.univ
      (mixedEquivOfMetabelian Set.univ π₁ π₂ e he)
      (mixedEquivOfMetabelian_over_base Set.univ π₁ π₂ e he) :=
  finiteField_etaleMixed_hyperbolic_reconstruction k κ c d j i x y hHyper hExc
    Set.univ (univ_contains_prime_away _)
    (mixedEquivOfMetabelian Set.univ π₁ π₂ e he)
    (mixedEquivOfMetabelian_over_base Set.univ π₁ π₂ e he)

end

variable [IsIntegral X] [IsNormalIntegral X] [IsIntegral Y] [IsNormalIntegral Y]

local notation "η₁" => X.genericExtensionMorphism (SeparableClosure X.functionField)
local notation "η₂" => Y.genericExtensionMorphism (SeparableClosure Y.functionField)
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j ≫ c) η₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ (i ≫ d) η₂

/-- The same comparison at the generic points recovers the semilinear
isomorphism and its correspondence on all closed centers. -/
theorem finiteField_etaleMetabelian_hyperbolic_field_realization
    (hHyper : 2 < 2 * g₁ + r₁) (hExc : (g₁, r₁) ≠ (1, 1))
    (e : ArithmeticMetabelianQuotient (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticMetabelianQuotient (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticMetabelianProjection π₂ (e z) = arithmeticMetabelianProjection π₁ z) :
    EtaleMixedFieldRealization k κ c d j i Set.univ
      (mixedEquivOfMetabelian Set.univ π₁ π₂ e he)
      (mixedEquivOfMetabelian_over_base Set.univ π₁ π₂ e he) :=
  finiteField_etaleMixed_hyperbolic_field_realization k κ c d j i hHyper hExc
    Set.univ (univ_contains_prime_away _)
    (mixedEquivOfMetabelian Set.univ π₁ π₂ e he)
    (mixedEquivOfMetabelian_over_base Set.univ π₁ π₂ e he)

end AnabelianGeometry.FiniteField
