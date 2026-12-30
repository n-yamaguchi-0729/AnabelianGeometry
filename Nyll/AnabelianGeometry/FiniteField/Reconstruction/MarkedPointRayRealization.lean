/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.JacobianFinitePointDescent
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalOpenPointCoefficient
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricOpenPointBoundary
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricPointFieldRealization
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricPointRealization
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricPointStageOfMarked
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedNativeRayRealization
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedOpenPointTower
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.NativeRationalRayOfPoints
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientBaseChangePlaces
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient

/-! # Native ray realization from a semilinear realization of the marked open points -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open AlgebraicCurve AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open AlgebraicGeometry.GeneralizedJacobian

namespace EtaleFundamentalGroups.Tame

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension
  Inertia.smoothOpenCurve AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C₁ X₁ C₂ X₂ : Scheme}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral X₁] [IsNormalIntegral X₁]
  [IsLocallyNoetherian X₁] [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [IsIntegral C₂] [IsNormalIntegral C₂] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsLocallyNoetherian X₂] [CompactSpace X₂] [QuasiSeparatedSpace X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [GeometricallyIntegral c₁] [GeometricallyConnected c₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  [GeometricallyIntegral c₂] [GeometricallyConnected c₂]
  (j₁ : X₁ ⟶ C₁) [IsOpenImmersion j₁] [GeometricallyConnected (j₁ ≫ c₁)]
  (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]

local notation "B₁" => GeometricBoundaryPoint k κ c₁ j₁

local notation "B₂" => GeometricBoundaryPoint k κ c₂ j₂

local notation "Y₁" => (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) : Scheme)

local notation "Y₂" => (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) : Scheme)

local notation "Ω₁" => SeparableClosure X₁.functionField

local notation "Ω₂" => SeparableClosure X₂.functionField

local notation "x₁" => X₁.genericExtensionMorphism Ω₁

local notation "x₂" => X₂.genericExtensionMorphism Ω₂

local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ x₁

local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ x₂

local notation "Sκ" => Over.mk (Spec.algebraMap k κ)
local notation "S[" E "]" => Over.mk (Spec.algebraMap k E)
local notation "O₁" => Over.mk (j₁ ≫ c₁)
local notation "O₂" => Over.mk (j₂ ≫ c₂)

omit [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [CompactSpace X₂] [QuasiSeparatedSpace X₂] in
/-- The finite-stage identifications of the geometric points supply all the
marked ray maps of the descended geometric field equivalence. No hypothesis
on the number of geometric boundary points is needed. -/
theorem exists_nativeRays_of_markedGeometricPoints
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ z, arithmeticProjection sigma π₂ (Φ z) = arithmeticProjection sigma π₁ z)
    (w : (Sκ ⟶ O₁) ≃ (Sκ ⟶ O₂))
    (hstages : ∀ (E : IntermediateField k κ) (hE : FiniteDimensional k E),
      let _ : FiniteDimensional k E := hE
      ∃ e : (S[E] ⟶ O₁) ≃ (S[E] ⟶ O₂),
        OriginalMarkedOpenPointFrobeniusAtStage k κ c₁ c₂ j₁ j₂ sigma Φ hΦ E e ∧
        ∀ P, w (intermediateFieldPointMap E ≫ P) = intermediateFieldPointMap E ≫ e P)
    (hw : ∀ (γ : Gal(κ/k)) P, w (originalPointCoefficientMap γ ≫ P) =
      originalPointCoefficientMap γ ≫ w P)
    (hreal : GeometricPointRealization k κ (j₁ ≫ c₁) (j₂ ≫ c₂) w) :
    let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    let hI₁ : IsIntegral Y₁ := originalGeometricOpen_isIntegral k κ c₁ j₁
    let hI₂ : IsIntegral Y₂ := originalGeometricOpen_isIntegral k κ c₂ j₂
    let _ : IrreducibleSpace Y₁ := @irreducibleSpace_of_isIntegral Y₁ hI₁
    let _ : IrreducibleSpace Y₂ := @irreducibleSpace_of_isIntegral Y₂ hI₂
    ∃ (τ : B₁ ≃ B₂) (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
      (σ : κ ≃+* κ) (ψ : (Y₁).functionField ≃+* (Y₂).functionField),
      (∀ t, v (originalGeometricBoundaryEquiv k κ c₁ j₁ t).val =
        (originalGeometricBoundaryEquiv k κ c₂ j₂ (τ t)).val) ∧
      (∀ a : κ, ψ (algebraMap κ (Y₁).functionField a) =
        algebraMap κ (Y₂).functionField (σ a)) ∧
      (∀ (γ : Gal(κ/k)) z, ψ (coefficientBaseChangeFunctionFieldEquiv k κ (j₁ ≫ c₁) γ z) =
        coefficientBaseChangeFunctionFieldEquiv k κ (j₂ ≫ c₂) γ (ψ z)) ∧
      (∀ W, (v W).toValuationSubring = W.toValuationSubring.comap ψ.symm.toRingHom) ∧
      ∀ (E : IntermediateField k κ) [FiniteDimensional k E],
        NativeConstantCoverRayRealization k κ c₁ c₂ j₁ j₂ sigma Φ hΦ σ ψ v E := by
  intro originalCoefficient₁ originalCoefficient₂ hI₁ hI₂ hIrr₁ hIrr₂
  obtain ⟨σ, ψ, v, hcoeff, hcomm, hcomap, hpoint⟩ :=
    exists_geometricFieldRealization_of_points k κ c₁ c₂ j₁ j₂ w hw hreal
  have hboundary := geometricBoundary_iff_of_openPointPlaces k κ c₁ c₂ j₁ j₂ v w hpoint
  let D₁ := (originalGeometricOpenPairModel k κ c₁ j₁).openBoundaryPlaces
    (coefficientModelMap (Spec.algebraMap k κ) c₁ j₁)
  let D₂ := (originalGeometricOpenPairModel k κ c₂ j₂).openBoundaryPlaces
    (coefficientModelMap (Spec.algebraMap k κ) c₂ j₂)
  let b₁ := originalGeometricBoundaryEquiv k κ c₁ j₁
  let b₂ := originalGeometricBoundaryEquiv k κ c₂ j₂
  let e := v.subtypeEquiv (p := fun W => W ∈ D₁) (q := fun W => W ∈ D₂) hboundary
  let τ := b₁.trans (e.trans b₂.symm)
  refine ⟨τ, v, σ, ψ, ?_, hcoeff, hcomm, hcomap, ?_⟩
  · intro t
    exact congrArg Subtype.val (b₂.apply_symm_apply (e (b₁ t))).symm
  have hRational (E : IntermediateField k κ) [hE : FiniteDimensional k E] :
      NativeRationalRayFrobenius k κ c₁ c₂ j₁ j₂ sigma Φ hΦ v E := by
    obtain ⟨u, hu, hcompat⟩ := hstages E hE
    exact nativeRationalRayFrobenius_of_pointStage k κ c₁ c₂ j₁ j₂ sigma Φ hΦ v E
      (nativeGeometricPointStageComparison_of_marked k κ c₁ c₂ j₁ j₂ sigma Φ hΦ
        v w hpoint E u hu hcompat)
  exact nativeConstantCoverRayRealization_of_rational k κ c₁ c₂ j₁ j₂
    sigma Φ hΦ σ ψ v hRational hcoeff hcomm hcomap hboundary

end EtaleFundamentalGroups.Tame
