/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricPointRealizationOfPlaces
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedFirstAtPoints
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedLinearSystems
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedPointFirstRealization

/-! # Realizing the original mixed first comparison from its place orders -/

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
local notation "r₁" => Nat.card (GeometricBoundaryPoint k κ c j)

local notation "Sκ" => Over.mk (Spec.algebraMap k κ)
local notation "O₁" => Over.mk (j ≫ c)
local notation "O₂" => Over.mk (i ≫ d)
local notation "D₁" => Subtype.val (Sigma.snd (tameBoundaryRelativeDivisor c j))
local notation "D₂" => Subtype.val (Sigma.snd (tameBoundaryRelativeDivisor d i))
local notation "hD₁" => Subtype.property (Sigma.snd (tameBoundaryRelativeDivisor c j))
local notation "hD₂" => Subtype.property (Sigma.snd (tameBoundaryRelativeDivisor d i))

open AlgebraicCurve AlgebraicCurve.Divisor CategoryTheory.Limits
open AlgebraicGeometry.SmoothProperCurve
local notation "F₁" => Scheme.functionField (pullback c (specMap k κ))
local notation "F₂" => Scheme.functionField (pullback d (specMap k κ))
local notation "M₁" => literalCurveModel (baseChange k c κ)
local notation "M₂" => literalCurveModel (baseChange k d κ)

/-- The actual place equivalence determined by the equivariant Abel diagram
preserves complete linear systems. Any semilinear realization of its orders
induces the original arithmetic first comparison at the specified base points,
up to a single geometric conjugation and including the wild part. -/
theorem exists_etaleMixedFirstReduction_to_placeOrders
    (sigma : Set ℕ) (hPrime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ ℓ ≠ ringChar k)
    (hHyper : 2 < 2 * g₁ + r₁) (hg : 0 < g₁)
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z) :
    let _ : Nonempty X := ⟨x (IsLocalRing.closedPoint Ω)⟩
    let _ : Nonempty Y := ⟨y (IsLocalRing.closedPoint Λ)⟩
    let _ : IsIntegral X := isIntegral_of_isOpenImmersion j
    let _ : IsIntegral Y := isIntegral_of_isOpenImmersion i
    let _ : Algebra κ F₁ := (baseToFunctionField (baseChange k c κ)).toAlgebra
    let _ : Algebra κ F₂ := (baseToFunctionField (baseChange k d κ)).toAlgebra
    ∃ (w : (Sκ ⟶ O₁) ≃ (Sκ ⟶ O₂)) (f : Place κ F₁ ≃ Place κ F₂),
      (∀ (τ : Gal(κ/k)) (P : Sκ ⟶ O₁),
        w (originalPointCoefficientMap τ ≫ P) = originalPointCoefficientMap τ ≫ w P) ∧
      (∀ P, f (geometricOpenPlace κ c j D₁ hD₁ P) = geometricOpenPlace κ d i D₂ hD₂ (w P)) ∧
      (∀ v, f v ∈
          (CurveModel.functionFieldModulus M₂ ((D₂).changeBaseOfIdentity (specMap k κ))).support ↔
        v ∈
        (CurveModel.functionFieldModulus M₁ ((D₁).changeBaseOfIdentity (specMap k κ))).support) ∧
      (∀ A : Divisor κ F₁, IsPrincipal (Finsupp.domCongr f A) ↔ A.IsPrincipal) ∧
      (∀ A : Divisor κ F₁, ell (Finsupp.domCongr f A) = ell A) ∧
      (∀ A B : Divisor κ F₁, Finsupp.domCongr f '' {H ∈ completeLinearSystem A | B ≤ H} =
        {H ∈ completeLinearSystem (Finsupp.domCongr f A) | Finsupp.domCongr f B ≤ H}) ∧
      ∀ (σ : κ ≃+* κ) (ψ : F₁ ≃+* F₂),
        (∀ z, ψ (algebraMap κ F₁ z) = algebraMap κ F₂ (σ z)) →
        (∀ W z, (f W).ord (ψ z) = W.ord z) →
        EtaleMixedFirstRealization k κ c d j i x y sigma e he := by
  intro hx hy hX hY alg₁ alg₂
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  have : IsSepClosed κ := IsSepClosure.sep_closed k
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : Smooth d := SmoothOfRelativeDimension.smooth 1 d
  have : IsNormalIntegral C := Smooth.isNormalIntegral_of_isIntegral c
  have : IsNormalIntegral D := Smooth.isNormalIntegral_of_isIntegral d
  have : IsNormalIntegral X := Smooth.isNormalIntegral_of_isIntegral (j ≫ c)
  have : IsNormalIntegral Y := Smooth.isNormalIntegral_of_isIntegral (i ≫ d)
  have : IsNoetherian C := LocallyOfFiniteType.isNoetherian c
  have : IsNoetherian D := LocallyOfFiniteType.isNoetherian d
  have : IsNoetherian X := LocallyOfFiniteType.isNoetherian j
  have : IsNoetherian Y := LocallyOfFiniteType.isNoetherian i
  have : GeometricallyConnected c := GeometricallyIrreducible.geometricallyConnected c
  have : GeometricallyConnected d := GeometricallyIrreducible.geometricallyConnected d
  have : Surjective (j ≫ c) :=
    ⟨fun z => ⟨Nonempty.some inferInstance, Subsingleton.elim _ z⟩⟩
  have : Surjective (i ≫ d) :=
    ⟨fun z => ⟨Nonempty.some inferInstance, Subsingleton.elim _ z⟩⟩
  have : GeometricallyIntegral (j ≫ c) := GeometricallyIntegral.comp_of_isOpenImmersion j c
  have : GeometricallyIntegral (i ≫ d) := GeometricallyIntegral.comp_of_isOpenImmersion i d
  have : GeometricallyConnected (j ≫ c) := GeometricallyIrreducible.geometricallyConnected _
  have : GeometricallyConnected (i ≫ d) := GeometricallyIrreducible.geometricallyConnected _
  obtain ⟨Φ, hΦ, hfirst, w, hstages, hw, f, hf, hsupp, hpr, hell, hlin⟩ :=
    exists_markedEtaleMixed_linearSystems_of_positiveGenus
      k κ c d j i x y sigma hPrime hHyper hg e he
  refine ⟨w, f, hw, hf, hsupp, hpr, hell, hlin, ?_⟩
  intro σ ψ hcoeff hord
  have hreal := geometricPointRealization_of_semilinear_placeEquiv κ c d j i
    D₁ D₂ hD₁ hD₂ w f hf σ ψ hcoeff hord
  apply etaleMixedFirstRealization_of_generic k κ c d j i x y sigma e he
  let A := genericEtaleMixedTransport k κ (j ≫ c) x (i ≫ d) y sigma e he
  exact etaleMixedFirstRealization_of_markedPoints k κ c d j i hg hHyper
    sigma hPrime A.val A.property (sigma \ {ringChar k}) Φ hΦ hfirst w hstages hw hreal

end EtaleFundamentalGroups.Tame
