/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.SemilinearFunctionFieldIso
public import Nyll.AnabelianGeometry.FiniteField.RayClass.JacobianFinitePointDescent
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalOpenPointCoefficient
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricPointRealization
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedOpenPointTower
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedPointRayRealization
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.AffineCurves.MarkedFiniteFieldRealization
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient

/-! # The original arithmetic first map from a realization of the marked point diagram -/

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

/-- Descend a semilinear realization of the geometric open points over the
original finite field. The marked tame first action differs from the induced
action by a single geometric inner conjugation. -/
theorem finiteField_tameMixed_firstRealization_of_points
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
    ∃ (τ : k ≃+* k) (t : C₁ ≅ C₂) (f : X₁ ≅ X₂),
      (f.hom ≫ j₂ = j₁ ≫ t.hom) ∧
      (t.hom ≫ c₂ ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) = c₁) ∧
      (f.hom ≫ (j₂ ≫ c₂) ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) = j₁ ≫ c₁) ∧
      ∃ (s : fiber (x₁ ≫ f.hom) ≅ fiber x₂)
        (b : (arithmeticFirstProjection π₂).toMonoidHom.ker),
        ∀ g : π₁ᵉᵗ(x₁),
          arithmeticFirstMk (π₂).toMonoidHom.ker
              (tameProjection c₂ j₂ x₂ (continuousConjAut s (fundamentalGroupHom f.hom x₁ g))) =
            b.val⁻¹ * firstEquivOfMarked sigma π₁ π₂ Φ hΦ
              (arithmeticFirstMk (π₁).toMonoidHom.ker (tameProjection c₁ j₁ x₁ g)) * b.val := by
  let : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
  let : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
  obtain ⟨e, v, σ, ψ, hcusp, hcoeff, hcomm, hcomap, hNative⟩ :=
    exists_nativeRays_of_markedGeometricPoints k κ c₁ c₂ j₁ j₂
      sigma Φ hΦ w hstages hw hreal
  obtain ⟨τ, f, _, hf, s, b, hb⟩ :=
    finiteField_tameMixed_firstRealization_of_nativeRays k κ c₁ c₂ j₁ j₂
      sigma Φ hΦ e v σ ψ hNative hcoeff hcomm hcomap hcusp
  obtain ⟨t, h, ht⟩ := Scheme.exists_semilinear_compactificationIso c₁ c₂ j₁ j₂ f τ hf
  exact ⟨τ, t, f, h.symm, ht, hf, s, b, hb⟩

end EtaleFundamentalGroups.Tame
