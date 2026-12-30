/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalMarkedGeometricJacobian
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalOpenPointCoefficient
public import Nyll.AnabelianGeometry.FiniteField.RayClass.TameGeneralizedJacobianKernel
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricAbelEquivariance
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedGeometricAbel
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedOpenPointTower
public import Nyll.SchemeTheory.Morphisms.FiniteExtensionPoint

/-! # A Galois-equivariant pointed Abel diagram from the marked tame quotient -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve AlgebraicGeometry.GeneralizedJacobian
open FunctionField.RayClass LocalClassFieldTheory
open AnabelianGeometry.WeightFiltration AnabelianGeometry.FiniteField
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

open scoped CategoryTheory.MonObj

namespace EtaleFundamentalGroups.Tame

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension
  Inertia.smoothOpenCurve AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C₁ X₁ C₂ X₂ : Scheme}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral X₁] [IsNormalIntegral X₁]
  [IsLocallyNoetherian X₁]
  [IsIntegral C₂] [IsNormalIntegral C₂] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsLocallyNoetherian X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [GeometricallyIntegral c₁] [GeometricallyConnected c₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  [GeometricallyIntegral c₂] [GeometricallyConnected c₂]
  (j₁ : X₁ ⟶ C₁) [IsOpenImmersion j₁] [GeometricallyConnected (j₁ ≫ c₁)]
  (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]

local notation "B₁" => GeometricBoundaryPoint k κ c₁ j₁

local notation "Ω₁" => SeparableClosure X₁.functionField

local notation "Ω₂" => SeparableClosure X₂.functionField

variable (sigma : Set ℕ)

variable
  (Φ : ArithmeticQuotient sigma
      (tameArithmeticProjection k κ c₁ j₁
        (Scheme.genericExtensionMorphism X₁ (SeparableClosure X₁.functionField))).toMonoidHom.ker
    ≃ₜ* ArithmeticQuotient sigma
      (tameArithmeticProjection k κ c₂ j₂
        (Scheme.genericExtensionMorphism X₂ (SeparableClosure X₂.functionField))).toMonoidHom.ker)

variable
  (hΦ :
    let t₁ := tameArithmeticProjection k κ c₁ j₁
      (Scheme.genericExtensionMorphism X₁ (SeparableClosure X₁.functionField))
    let t₂ := tameArithmeticProjection k κ c₂ j₂
      (Scheme.genericExtensionMorphism X₂ (SeparableClosure X₂.functionField))
    let Q₁ := ArithmeticQuotient sigma t₁.toMonoidHom.ker
    let Q₂ := ArithmeticQuotient sigma t₂.toMonoidHom.ker
    let p₁ : Q₁ →ₜ* Gal(κ/k) := MixedAbelianProSigma.arithmeticProjection sigma t₁
    let p₂ : Q₂ →ₜ* Gal(κ/k) := MixedAbelianProSigma.arithmeticProjection sigma t₂
    let e : Q₁ ≃* Q₂ := ContinuousMulEquiv.toMulEquiv Φ
    ∀ z : Q₁, p₂.toMonoidHom.toFun (e.toFun z) = p₁.toMonoidHom.toFun z)

local notation "Sκ" => Over.mk (Spec.algebraMap k κ)
local notation "S[" E "]" => Over.mk (Spec.algebraMap k E)
local notation "O₁" => Over.mk (j₁ ≫ c₁)
local notation "O₂" => Over.mk (j₂ ≫ c₂)
local notation "D₁" => Subtype.val (Sigma.snd (tameBoundaryRelativeDivisor c₁ j₁))
local notation "D₂" => Subtype.val (Sigma.snd (tameBoundaryRelativeDivisor c₂ j₂))
local notation "hD₁" => Subtype.property (Sigma.snd (tameBoundaryRelativeDivisor c₁ j₁))
local notation "hD₂" => Subtype.property (Sigma.snd (tameBoundaryRelativeDivisor c₂ j₂))
local notation "J₁" => CommGrp.X (groupScheme c₁ D₁)
local notation "J₂" => CommGrp.X (groupScheme c₂ D₂)
local notation "i₁" => tameBoundaryComplementHom c₁ j₁ D₁ hD₁
local notation "i₂" => tameBoundaryComplementHom c₂ j₂ D₂ hD₂

/-- The marked quotient determines compatible point and Jacobian comparisons
for the actual boundary divisors. Both commute with every coefficient action.
The base points can be chosen over one finite field, and the pointed Abel
images correspond for every choice of geometric base point. -/
theorem exists_markedEquivariantAbelDiagram_of_hyperbolic
    (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hHyp : 2 < 2 * SmoothProperCurve.geometricGenus k c₁ + Nat.card B₁) :
    ∃ w : (Sκ ⟶ O₁) ≃ (Sκ ⟶ O₂),
      (∀ (E : IntermediateField k κ) (hE : FiniteDimensional k E),
        let _ : FiniteDimensional k E := hE
        ∃ e : (S[E] ⟶ O₁) ≃ (S[E] ⟶ O₂),
          OriginalMarkedOpenPointFrobeniusAtStage k κ c₁ c₂ j₁ j₂ sigma Φ hΦ E e ∧
          ∀ P, w (intermediateFieldPointMap E ≫ P) = intermediateFieldPointMap E ≫ e P) ∧
      (∀ (τ : Gal(κ/k)) (P : Sκ ⟶ O₁),
        w (originalPointCoefficientMap τ ≫ P) = originalPointCoefficientMap τ ≫ w P) ∧
      (∃ E : IntermediateField k κ, FiniteDimensional k E ∧
        ∃ (b₁ : S[E] ⟶ O₁) (b₂ : S[E] ⟶ O₂),
          w (intermediateFieldPointMap E ≫ b₁) = intermediateFieldPointMap E ≫ b₂) ∧
      ∃! ψ : (Sκ ⟶ J₁) ≃* (Sκ ⟶ J₂),
        (∀ (E : IntermediateField k κ) (hE : FiniteDimensional k E) (P : S[E] ⟶ J₁),
          ψ (intermediateFieldPointMap E ≫ P) = intermediateFieldPointMap E ≫
            (let _ : FiniteDimensional k E := hE
             originalMarkedJacobianEquiv_atStage
               k κ c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ D₁ D₂ hD₁ hD₂ E P)) ∧
        (∀ P Q : Sκ ⟶ O₁,
          ψ (modulusAbelDifferencePoint c₁ D₁ (P ≫ i₁) (Q ≫ i₁)) =
            modulusAbelDifferencePoint c₂ D₂ (w P ≫ i₂) (w Q ≫ i₂)) ∧
        (∀ (τ : Gal(κ/k)) (z : Sκ ⟶ J₁),
          ψ (originalPointCoefficientMap τ ≫ z) = originalPointCoefficientMap τ ≫ ψ z) ∧
        ∀ b : Sκ ⟶ O₁,
          ψ '' Set.range (fun P : Sκ ⟶ O₁ =>
            modulusAbelDifferencePoint c₁ D₁ (P ≫ i₁) (b ≫ i₁)) =
          Set.range (fun P : Sκ ⟶ O₂ =>
            modulusAbelDifferencePoint c₂ D₂ (P ≫ i₂) (w b ≫ i₂)) := by
  obtain ⟨w, hs, hw, ψ, ⟨ht, hψ⟩, hu⟩ :=
    exists_originalMarkedGeometricJacobianEquiv_abel_stages_of_hyperbolic
      k κ c₁ c₂ j₁ j₂ sigma Φ hΦ D₂ hD₂ D₁ hD₁ hprime hHyp
  refine ⟨w, hs, hw, ?_, ψ, ⟨ht, hψ, ?_, ?_⟩, ?_⟩
  · obtain ⟨E, hE, p, _, hp⟩ := exists_point_finite_intermediateField k κ (j₁ ≫ c₁)
    let b : S[E] ⟶ O₁ := Over.homMk p hp
    obtain ⟨e, _, he⟩ := hs E hE
    exact ⟨E, hE, b, e b, he b⟩
  · intro τ
    exact geometricJacobianEquiv_comp_of_abel c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ w ψ hψ
      (originalPointCoefficientMap τ) (hw τ)
  · exact geometricJacobianEquiv_pointedImage_of_abel c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ w ψ hψ
  · intro φ hφ
    exact hu φ ⟨hφ.1, hφ.2.1⟩

end EtaleFundamentalGroups.Tame
