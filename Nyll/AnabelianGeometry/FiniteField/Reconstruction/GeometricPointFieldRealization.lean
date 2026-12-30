/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Restriction.EquivComapEqOrdEqDegEq
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.GeometricRationalPointPlace
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalOpenPointCoefficient
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricPointRealization
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricSchemeCoefficientSquare
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricSchemeFunctionField
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientBaseChangePlaces

/-! # Geometric scheme realization induces equivariant field and place equivalences -/

public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve TopologicalSpace AnabelianGeometry.WeightFiltration
open AnabelianGeometry.FiniteField

namespace EtaleFundamentalGroups.Tame

attribute [local instance] Inertia.smoothOpenCurve

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
  {C₁ X₁ C₂ X₂ : Scheme.{u}} [IsIntegral X₁] [IsIntegral X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₁]
  [GeometricallyIntegral c₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  [GeometricallyIntegral c₂]
  (j₁ : X₁ ⟶ C₁) [IsOpenImmersion j₁] (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₂]

local notation "s" => Spec.algebraMap k κ
local notation "Sκ" => Over.mk (Spec.algebraMap k κ)
local notation "O₁" => Over.mk (j₁ ≫ c₁)
local notation "O₂" => Over.mk (j₂ ≫ c₂)
local notation "Y₁" => (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) : Scheme)
local notation "Y₂" => (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) : Scheme)
local notation "i₁" => coefficientModelMap (Spec.algebraMap k κ) c₁ j₁
local notation "i₂" => coefficientModelMap (Spec.algebraMap k κ) c₂ j₂
local notation "Q₁" => (i₁ ≫ Limits.pullback.fst (Spec.algebraMap k κ) c₁)
local notation "Q₂" => (i₂ ≫ Limits.pullback.fst (Spec.algebraMap k κ) c₂)
local notation "P₁" => originalGeometricRationalPointPlace (j₁ ≫ c₁) Q₁
  (originalGeometricOpen_structure k κ c₁ j₁)
local notation "P₂" => originalGeometricRationalPointPlace (j₂ ≫ c₂) Q₂
  (originalGeometricOpen_structure k κ c₂ j₂)
local notation "G₁" => originalGeometricRationalPointEquiv (κ := κ) (j₁ ≫ c₁)
local notation "G₂" => originalGeometricRationalPointEquiv (κ := κ) (j₂ ≫ c₂)

/-- A semilinear realization of an equivariant point comparison over the
algebraic closure supplies an equivariant field equivalence and a compatible
place correspondence. -/
theorem exists_geometricFieldRealization_of_points [Finite k] [IsAlgClosure k κ]
    (w : (Sκ ⟶ O₁) ≃ (Sκ ⟶ O₂))
    (hw : ∀ (γ : Gal(κ/k)) P, w (originalPointCoefficientMap γ ≫ P) =
      originalPointCoefficientMap γ ≫ w P)
    (hreal : GeometricPointRealization k κ (j₁ ≫ c₁) (j₂ ≫ c₂) w) :
    let hI₁ : IsIntegral Y₁ := originalGeometricOpen_isIntegral k κ c₁ j₁
    let hI₂ : IsIntegral Y₂ := originalGeometricOpen_isIntegral k κ c₂ j₂
    let _ : IrreducibleSpace Y₁ := @irreducibleSpace_of_isIntegral Y₁ hI₁
    let _ : IrreducibleSpace Y₂ := @irreducibleSpace_of_isIntegral Y₂ hI₂
    ∃ (σ : κ ≃+* κ) (ψ : (Y₁).functionField ≃+* (Y₂).functionField)
      (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField),
      (∀ a : κ, ψ (algebraMap κ (Y₁).functionField a) =
        algebraMap κ (Y₂).functionField (σ a)) ∧
      (∀ (γ : Gal(κ/k)) z, ψ (coefficientBaseChangeFunctionFieldEquiv k κ (j₁ ≫ c₁) γ z) =
        coefficientBaseChangeFunctionFieldEquiv k κ (j₂ ≫ c₂) γ (ψ z)) ∧
      (∀ W, (v W).toValuationSubring = W.toValuationSubring.comap ψ.symm.toRingHom) ∧
      ∀ P, v (P₁ P) = P₂ (w P) := by
  intro hI₁ hI₂ hIrr₁ hIrr₂
  obtain ⟨σ, f, hbase, hpoint⟩ := hreal
  let ψ := f.hom.functionFieldRingEquivOfIsOpenImmersion.symm
  have hf : f.hom ≫ Q₂ ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) = Q₁ := by
    rw [originalGeometricOpen_structure k κ c₂ j₂,
      originalGeometricOpen_structure k κ c₁ j₁]
    exact hbase
  have hcoeff (a : κ) : ψ (algebraMap κ (Y₁).functionField a) =
      algebraMap κ (Y₂).functionField (σ a) :=
    semilinearOpenIso_functionField_coefficients Q₁ Q₂ σ f hf a
  obtain ⟨v, hv, _, _⟩ :=
    Place.exists_equiv_comap_eq_and_ord_eq_and_deg_eq_of_ringEquiv σ ψ hcoeff
  refine ⟨σ, ψ, v, hcoeff, ?_, hv, geometricOpenIso_place_of_point
    k κ c₁ c₂ j₁ j₂ w σ f hpoint v hv⟩
  intro γ
  have h := geometricOpenIso_coefficient k κ (j₁ ≫ c₁) (j₂ ≫ c₂)
    w hw σ f hbase hpoint γ
  exact geometricOpenIso_functionField_coefficient k κ (j₁ ≫ c₁) (j₂ ≫ c₂) f γ h

end EtaleFundamentalGroups.Tame
