/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.GenericEtaleMixedTransport
public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryCount
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedFirstAtPoints
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedFirstOfAffine
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedFirstRealization
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedHyperbolicType
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient
public import Nyll.SchemeTheory.FunctionFields.GeometricIntegrality
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # The three-puncture first realization at any two geometric base points -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

open AnabelianGeometry.ArithmeticIsomorphisms EtaleFundamentalGroups.Tame

attribute [local instance] EtaleFundamentalGroups.Inertia.smoothOpenCurve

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

/-- With at least three source punctures the original full étale mixed
reconstruction already gives the first realization at every choice of base
points. Neither affineness nor a condition on the target type is assumed. -/
theorem etaleMixedFirstRealization_of_three_boundary
    (hthree : 3 ≤ r₁)
    (sigma : Set ℕ) (hPrime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ ℓ ≠ ringChar k)
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z) :
    EtaleMixedFirstRealization k κ c d j i x y sigma e he := by
  have hHyper : 2 < 2 * g₁ + r₁ := by omega
  have hTarget := (finiteField_markedMixed_hyperbolic_iff_and_type
    k κ c d j i x y sigma hPrime e he).1.mp hHyper
  have hB : Nonempty (GeometricBoundaryPoint k κ c j) :=
    (Nat.card_pos_iff.mp (show 0 < r₁ by omega)).1
  have ha := finiteField_markedMixed_affine_of_nonempty_boundary
    k κ c d j i x y (by omega) hB sigma hPrime e he
  have : IsAffine X := ha.1
  have : IsAffine Y := ha.2
  have : IsSepClosed κ := IsSepClosure.sep_closed k
  have : Nonempty X := ⟨x (IsLocalRing.closedPoint Ω)⟩
  have : Nonempty Y := ⟨y (IsLocalRing.closedPoint Λ)⟩
  have : IsIntegral X := isIntegral_of_isOpenImmersion j
  have : IsIntegral Y := isIntegral_of_isOpenImmersion i
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : Smooth d := SmoothOfRelativeDimension.smooth 1 d
  have : IsNormalIntegral C := Smooth.isNormalIntegral_of_isIntegral c
  have : IsNormalIntegral D := Smooth.isNormalIntegral_of_isIntegral d
  have : IsNormalIntegral X := Smooth.isNormalIntegral_of_isIntegral (j ≫ c)
  have : IsNormalIntegral Y := Smooth.isNormalIntegral_of_isIntegral (i ≫ d)
  have : Surjective (j ≫ c) :=
    ⟨fun z => ⟨Nonempty.some inferInstance, Subsingleton.elim _ z⟩⟩
  have : Surjective (i ≫ d) :=
    ⟨fun z => ⟨Nonempty.some inferInstance, Subsingleton.elim _ z⟩⟩
  have : GeometricallyIntegral (j ≫ c) := GeometricallyIntegral.comp_of_isOpenImmersion j c
  have : GeometricallyIntegral (i ≫ d) := GeometricallyIntegral.comp_of_isOpenImmersion i d
  have : GeometricallyConnected (j ≫ c) := GeometricallyIrreducible.geometricallyConnected _
  have : GeometricallyConnected (i ≫ d) := GeometricallyIrreducible.geometricallyConnected _
  apply etaleMixedFirstRealization_of_generic k κ c d j i x y sigma e he
  let A := genericEtaleMixedTransport k κ (j ≫ c) x (i ≫ d) y sigma e he
  obtain ⟨ℓ, hℓ, hprime, hne⟩ := hPrime
  let p : ℕ+ := ⟨ℓ, hprime.pos⟩
  have : Fact (p : ℕ).Prime := ⟨hprime⟩
  exact etaleMixedFirstRealization_of_affine k κ c d j i sigma p hℓ hne A.val A.property
    (by omega) (by omega) hthree

end AnabelianGeometry.FiniteField
