/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricPointRealizationOfPlaces
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedFirstAtPoints
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricAbelKernel
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricGenusOneField
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedAbelDiagram
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedHyperbolicType
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedPointFirstRealization

/-! # Full étale mixed reconstruction for a twice-punctured genus-one curve -/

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

local notation "D₁" => Subtype.val (Sigma.snd (tameBoundaryRelativeDivisor c j))
local notation "D₂" => Subtype.val (Sigma.snd (tameBoundaryRelativeDivisor d i))
local notation "hD₁" => Subtype.property (Sigma.snd (tameBoundaryRelativeDivisor c j))
local notation "hD₂" => Subtype.property (Sigma.snd (tameBoundaryRelativeDivisor d i))

/-- In every characteristic a mixed comparison in type (1,2) realizes
the arithmetic first quotient at the original base points. -/
theorem finiteField_etaleMixed_firstRealization_of_type_one_two
    (sigma : Set ℕ) (hPrime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ ℓ ≠ ringChar k)
    (htype : (g₁, r₁) = (1, 2))
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z) :
    EtaleMixedFirstRealization k κ c d j i x y sigma e he := by
  have : Nonempty X := ⟨x (IsLocalRing.closedPoint Ω)⟩
  have : Nonempty Y := ⟨y (IsLocalRing.closedPoint Λ)⟩
  have : IsIntegral X := isIntegral_of_isOpenImmersion j
  have : IsIntegral Y := isIntegral_of_isOpenImmersion i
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
  have hg₁ : g₁ = 1 := congrArg Prod.fst htype
  have hr : r₁ = 2 := congrArg Prod.snd htype
  have hg : 0 < g₁ := by rw [hg₁]; decide
  have hHyper : 2 < 2 * g₁ + r₁ := by rw [hg₁, hr]; decide
  have htype := (finiteField_markedMixed_hyperbolic_iff_and_type
    k κ c d j i x y sigma hPrime e he).2 hHyper
  have hg' := congrArg Prod.fst htype
  obtain ⟨ℓ, hℓ, hprime, hne⟩ := hPrime
  have hu : IsUnit (ℓ : k) := by
    apply isUnit_iff_ne_zero.mpr
    intro h0
    have hdv := (CharP.cast_eq_zero_iff k (ringChar k) ℓ).mp h0
    exact hne (((Nat.dvd_prime hprime).mp hdv).resolve_left (CharP.ringChar_ne_one (R := k))).symm
  obtain ⟨Φ, hΦ, hfirst, w, hstages, hw, -, ψ, ⟨-, hψ, -⟩, -⟩ :=
    exists_markedEtaleMixed_abelDiagram_of_hyperbolic k κ c d j i x y sigma
      ⟨ℓ, hℓ, hprime, hu⟩ hHyper e he
  have hker := geometricJacobianPic0Kernel_iff_of_equivariant_abel
    κ c d j i D₁ D₂ hD₁ hD₂ w ψ hψ hw
  obtain ⟨f, σ, φ, hf, hcoeff, hord⟩ := exists_geometricGenusOneFieldRealization
    κ c d j i D₁ D₂ hD₁ hD₂ w ψ hψ hker hg₁ hg' hr
  have hreal := geometricPointRealization_of_semilinear_placeEquiv κ c d j i
    D₁ D₂ hD₁ hD₂ w f hf σ φ hcoeff hord
  apply etaleMixedFirstRealization_of_generic k κ c d j i x y sigma e he
  let A := genericEtaleMixedTransport k κ (j ≫ c) x (i ≫ d) y sigma e he
  exact etaleMixedFirstRealization_of_markedPoints k κ c d j i hg hHyper
    sigma ⟨ℓ, hℓ, hprime, hne⟩ A.val A.property (sigma \ {ringChar k}) Φ hΦ hfirst
    w hstages hw hreal

end EtaleFundamentalGroups.Tame
