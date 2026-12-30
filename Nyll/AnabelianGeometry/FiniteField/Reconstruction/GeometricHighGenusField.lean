/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricAbelExtension
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.HighGenusFieldEquiv

/-! # Geometric Abel reconstruction for curves of genus at least two -/

public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve AlgebraicCurve.Divisor AlgebraicGeometry.GeneralizedJacobian
open scoped CategoryTheory.MonObj

namespace EtaleFundamentalGroups.Tame

attribute [local instance] Inertia.smoothOpenCurve
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k : Type u} [Field k] [Finite k] (L : Type u) [Field L] [Algebra k L]
  [IsAlgClosed L] [Algebra.IsAlgebraic k L]
  {C₁ X₁ C₂ X₂ : Scheme.{u}} [IsIntegral C₁] [IsIntegral X₁]
  [IsIntegral C₂] [IsIntegral X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  [GeometricallyIntegral c₁] [GeometricallyIntegral c₂]
  (j₁ : X₁ ⟶ C₁) [IsOpenImmersion j₁] (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₂]
  {d₁ d₂ : ℕ} (D₁ : RelEffCartierDiv c₁ d₁ (𝟙 (Spec (.of k))))
  (D₂ : RelEffCartierDiv c₂ d₂ (𝟙 (Spec (.of k))))
  (hD₁ : let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    (boundaryCurveModel c₁ j₁).functionFieldModulus D₁ = Inertia.openSourceBoundaryModulus c₁ j₁)
  (hD₂ : let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    (boundaryCurveModel c₂ j₂).functionFieldModulus D₂ = Inertia.openSourceBoundaryModulus c₂ j₂)

local notation "c₁L" => baseChange k c₁ L
local notation "c₂L" => baseChange k c₂ L
local notation "S" => Over.mk (specMap k L)
local notation "O₁" => Over.mk (j₁ ≫ c₁)
local notation "O₂" => Over.mk (j₂ ≫ c₂)
local notation "i₁" => tameBoundaryComplementHom c₁ j₁ D₁ hD₁
local notation "i₂" => tameBoundaryComplementHom c₂ j₂ D₂ hD₂

local notation "J₁" => CommGrp.X (groupScheme c₁ D₁)
local notation "J₂" => CommGrp.X (groupScheme c₂ D₂)
local notation "F₁" => Scheme.functionField (Limits.pullback c₁ (specMap k L))
local notation "F₂" => Scheme.functionField (Limits.pullback c₂ (specMap k L))

/-- The pointed geometric Abel diagram and its Picard kernel give the
semilinear realization on places of the compactifications. -/
theorem exists_geometricHighGenusFieldRealization
    (w : (S ⟶ O₁) ≃ (S ⟶ O₂)) (ψ : (S ⟶ J₁) ≃* (S ⟶ J₂))
    (hψ : ∀ x y : S ⟶ O₁, ψ (modulusAbelDifferencePoint c₁ D₁ (x ≫ i₁) (y ≫ i₁)) =
      modulusAbelDifferencePoint c₂ D₂ (w x ≫ i₂) (w y ≫ i₂))
    (hk : ∀ z, geometricJacobianPic0Kernel c₂ D₂ L (ψ z) ↔
      geometricJacobianPic0Kernel c₁ D₁ L z)
    (hg : 2 ≤ geometricGenus k c₁) (hg' : geometricGenus k c₁ = geometricGenus k c₂) :
    let _ : Algebra L F₁ := (baseToFunctionField c₁L).toAlgebra
    let _ : Algebra L F₂ := (baseToFunctionField c₂L).toAlgebra
    ∃ (e : Place L F₁ ≃ Place L F₂) (σ : L ≃+* L) (φ : F₁ ≃+* F₂),
      (∀ x, e (geometricOpenPlace L c₁ j₁ D₁ hD₁ x) = geometricOpenPlace L c₂ j₂ D₂ hD₂ (w x)) ∧
      (∀ a : L, φ (algebraMap L F₁ a) = algebraMap L F₂ (σ a)) ∧
      ∀ v z, (e v).ord (φ z) = v.ord z := by
  intro alg₁ alg₂
  have : GeometricallyIntegral (literalCurveModel c₁L).toBase :=
    inferInstanceAs (GeometricallyIntegral c₁L)
  have : GeometricallyIntegral (literalCurveModel c₂L).toBase :=
    inferInstanceAs (GeometricallyIntegral c₂L)
  obtain ⟨hc₁, hft₁⟩ := literalCurveModel_functionField_properties c₁L
  obtain ⟨hc₂, hft₂⟩ := literalCurveModel_functionField_properties c₂L
  have hg₁ : geometricGenus k c₁ = genusFF L F₁ := geometricGenus_eq_genusFF_baseChange k c₁ L
  obtain ⟨e, he, -, hpr, -, -⟩ :=
    exists_geometricAbelPlaceExtension L c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ w ψ hψ hk (by omega) hg'
  obtain ⟨σ, φ, hc, ho⟩ :=
    AnabelianGeometry.FiniteField.exists_highGenus_fieldEquiv_of_principal
      (literalCurveModel c₁L) c₁ (Iso.refl _) (Category.id_comp _) (hg.trans hg₁.le) e hpr
  exact ⟨e, σ, φ, he, hc, ho⟩

end EtaleFundamentalGroups.Tame
