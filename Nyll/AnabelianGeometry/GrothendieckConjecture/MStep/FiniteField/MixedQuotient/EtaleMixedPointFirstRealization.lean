/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.JacobianFinitePointDescent
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalOpenPointCoefficient
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricPointRealization
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedOpenPointTower
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedFirstRealization
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtalePositiveGenusFirstLift
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.MarkedPointFirstRealization
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.ProCGroups.Abelian.ArithmeticMixedFirstMap
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient

/-! # Lifting a geometric point realization to the full arithmetic first action -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open AlgebraicGeometry.GeneralizedJacobian

namespace AnabelianGeometry.FiniteField

open EtaleFundamentalGroups.Tame

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {C₁ C₂ U₁ U₂ : Scheme}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral C₂] [IsNormalIntegral C₂]
  [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsIntegral U₂] [IsNormalIntegral U₂]
  [IsLocallyNoetherian U₁] [CompactSpace U₁] [QuasiSeparatedSpace U₁]
  [IsLocallyNoetherian U₂] [CompactSpace U₂] [QuasiSeparatedSpace U₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  [GeometricallyConnected c₁] [GeometricallyConnected c₂]
  (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]

local notation "Ω₁" => SeparableClosure U₁.functionField
local notation "Ω₂" => SeparableClosure U₂.functionField
local notation "η₁" => U₁.genericExtensionMorphism Ω₁
local notation "η₂" => U₂.genericExtensionMorphism Ω₂
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) η₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) η₂
local notation "ρ₁" => tameArithmeticProjection k κ c₁ j₁ η₁
local notation "s₁" => tameProjection c₁ j₁ η₁
local notation "b₁" => tameArithmeticProjection_apply_projection k κ c₁ j₁ η₁
local notation "ρ₂" => tameArithmeticProjection k κ c₂ j₂ η₂
local notation "s₂" => tameProjection c₂ j₂ η₂
local notation "b₂" => tameArithmeticProjection_apply_projection k κ c₂ j₂ η₂

local notation "g₁" => SmoothProperCurve.geometricGenus k c₁
local notation "g₂" => SmoothProperCurve.geometricGenus k c₂
local notation "r₁" => Nat.card (GeometricBoundaryPoint k κ c₁ j₁)
local notation "r₂" => Nat.card (GeometricBoundaryPoint k κ c₂ j₂)

local notation "Sκ" => Over.mk (Spec.algebraMap k κ)
local notation "S[" E "]" => Over.mk (Spec.algebraMap k E)
local notation "O₁" => Over.mk (j₁ ≫ c₁)
local notation "O₂" => Over.mk (j₂ ≫ c₂)

/-- On a hyperbolic source of positive genus, a geometric realization of
the marked tame point diagram realizes the full étale first action whenever
the tame first map is the projection of the given marked mixed isomorphism. -/
theorem etaleMixedFirstRealization_of_markedPoints
    (hg : 0 < g₁) (hHyper : 2 < 2 * g₁ + r₁)
    (sigma : Set ℕ) (hPrime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ ℓ ≠ ringChar k)
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z)
    (tau : Set ℕ)
    (Φ : ArithmeticQuotient tau (ρ₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient tau (ρ₂).toMonoidHom.ker)
    (hΦ : ∀ z, arithmeticProjection tau ρ₂ (Φ z) = arithmeticProjection tau ρ₁ z)
    (hfirst : ∀ z, firstEquivOfMarked tau ρ₁ ρ₂ Φ hΦ (firstMapOverBase π₁ ρ₁ s₁ b₁ z) =
      firstMapOverBase π₂ ρ₂ s₂ b₂ (firstEquivOfMarked sigma π₁ π₂ e he z))
    (w : (Sκ ⟶ O₁) ≃ (Sκ ⟶ O₂))
    (hstages : ∀ (E : IntermediateField k κ) (hE : FiniteDimensional k E),
      let _ : FiniteDimensional k E := hE
      ∃ e : (S[E] ⟶ O₁) ≃ (S[E] ⟶ O₂),
        OriginalMarkedOpenPointFrobeniusAtStage k κ c₁ c₂ j₁ j₂ tau Φ hΦ E e ∧
        ∀ P, w (intermediateFieldPointMap E ≫ P) = intermediateFieldPointMap E ≫ e P)
    (hw : ∀ (γ : Gal(κ/k)) P, w (originalPointCoefficientMap γ ≫ P) =
      originalPointCoefficientMap γ ≫ w P)
    (hreal : GeometricPointRealization k κ (j₁ ≫ c₁) (j₂ ≫ c₂) w) :
    EtaleMixedFirstRealization k κ c₁ c₂ j₁ j₂ η₁ η₂ sigma e he := by
  obtain ⟨τ, v, u, hu, hv, hbase, s, δ, hδ⟩ :=
    finiteField_tameMixed_firstRealization_of_points k κ c₁ c₂ j₁ j₂
      tau Φ hΦ w hstages hw hreal
  refine ⟨τ, v, u, hu, hv, hbase, s, ?_⟩
  apply etalePositiveGenus_first_realization_of_tameFirst
    k κ c₁ c₂ j₁ j₂ hg hHyper sigma hPrime e he u v hu s δ
  intro g
  rw [← hfirst, firstMapOverBase_apply_mk]
  exact hδ g

end AnabelianGeometry.FiniteField
