/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricAbelClassTransport
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.OpenAbelExtension

/-! # Compact place transport from an original geometric Abel diagram -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve AlgebraicCurve.Divisor AlgebraicGeometry.GeneralizedJacobian
open scoped CategoryTheory.MonObj

namespace EtaleFundamentalGroups.Tame

attribute [local instance] Inertia.smoothOpenCurve
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L] [IsAlgClosed L]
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
local notation "D₁L" => D₁.changeBaseOfIdentity (specMap k L)
local notation "D₂L" => D₂.changeBaseOfIdentity (specMap k L)
local notation "S" => Over.mk (specMap k L)
local notation "O₁" => Over.mk (j₁ ≫ c₁)
local notation "O₂" => Over.mk (j₂ ≫ c₂)
local notation "i₁" => tameBoundaryComplementHom c₁ j₁ D₁ hD₁
local notation "i₂" => tameBoundaryComplementHom c₂ j₂ D₂ hD₂

local notation "J₁" => CommGrp.X (groupScheme c₁ D₁)
local notation "J₂" => CommGrp.X (groupScheme c₂ D₂)
local notation "M₁" => literalCurveModel c₁L
local notation "M₂" => literalCurveModel c₂L
local notation "F₁" => Scheme.functionField (pullback c₁ (specMap k L))
local notation "F₂" => Scheme.functionField (pullback c₂ (specMap k L))

/-- The original geometric open point as a place of the scalar-extended
compact curve. -/
def geometricOpenPlace :
    let _ : Algebra L F₁ := (baseToFunctionField c₁L).toAlgebra
    (S ⟶ O₁) → Place L F₁ := by
  intro alg
  exact CurveModel.modulusPlace M₁ D₁L ∘ geometricOpenPointEquiv c₁ j₁ D₁ hD₁ L

/-- A positive-genus geometric Abel diagram preserving the boundary kernel
recovers all compact places, including every missing place, and preserves
linear equivalence and every complete linear system with imposed conditions.
The genus comparison is at the original ground field. -/
theorem exists_geometricAbelPlaceExtension
    (w : (S ⟶ O₁) ≃ (S ⟶ O₂)) (ψ : (S ⟶ J₁) ≃* (S ⟶ J₂))
    (hψ : ∀ x y : S ⟶ O₁, ψ (modulusAbelDifferencePoint c₁ D₁ (x ≫ i₁) (y ≫ i₁)) =
      modulusAbelDifferencePoint c₂ D₂ (w x ≫ i₂) (w y ≫ i₂))
    (hk : ∀ z, geometricJacobianPic0Kernel c₂ D₂ L (ψ z) ↔
      geometricJacobianPic0Kernel c₁ D₁ L z)
    (hg : 0 < geometricGenus k c₁) (hg' : geometricGenus k c₁ = geometricGenus k c₂) :
    let _ : Algebra L F₁ := (baseToFunctionField c₁L).toAlgebra
    let _ : Algebra L F₂ := (baseToFunctionField c₂L).toAlgebra
    ∃ e : Place L F₁ ≃ Place L F₂,
      (∀ x, e (geometricOpenPlace L c₁ j₁ D₁ hD₁ x) = geometricOpenPlace L c₂ j₂ D₂ hD₂ (w x)) ∧
      (∀ v, e v ∈ (CurveModel.functionFieldModulus M₂ D₂L).support ↔
        v ∈ (CurveModel.functionFieldModulus M₁ D₁L).support) ∧
      (∀ A : Divisor L F₁, IsPrincipal (Finsupp.domCongr e A) ↔ A.IsPrincipal) ∧
      (∀ A : Divisor L F₁, ell (Finsupp.domCongr e A) = ell A) ∧
      ∀ A B : Divisor L F₁, Finsupp.domCongr e '' {H ∈ completeLinearSystem A | B ≤ H} =
        {H ∈ completeLinearSystem (Finsupp.domCongr e A) | Finsupp.domCongr e B ≤ H} := by
  intro alg₁ alg₂
  have : GeometricallyIntegral (literalCurveModel c₁L).toBase :=
    inferInstanceAs (GeometricallyIntegral c₁L)
  have : GeometricallyIntegral (literalCurveModel c₂L).toBase :=
    inferInstanceAs (GeometricallyIntegral c₂L)
  obtain ⟨hc₁, hft₁⟩ := literalCurveModel_functionField_properties c₁L
  obtain ⟨hc₂, hft₂⟩ := literalCurveModel_functionField_properties c₂L
  have hg₁ : geometricGenus k c₁ = genusFF L F₁ := geometricGenus_eq_genusFF_baseChange k c₁ L
  have hg₂ : geometricGenus k c₂ = genusFF L F₂ := geometricGenus_eq_genusFF_baseChange k c₂ L
  have hpos : 0 < genusFF L F₁ := hg.trans_eq hg₁
  have heq : genusFF L F₁ = genusFF L F₂ := hg₁.symm.trans (hg'.trans hg₂)
  obtain ⟨b⟩ := modulusComplement_point c₁L D₁L
  let f := geometricOpenModelEquiv L c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ w
  let ψ' := geometricJacobianModelEquiv L c₁ c₂ D₁ D₂ ψ
  have hψ' := geometricJacobianModelEquiv_abelDifference L c₁ c₂ j₁ j₂ D₁ D₂
    hD₁ hD₂ w ψ hψ
  have hk' := geometricJacobianModelEquiv_ker L c₁ c₂ D₁ D₂ ψ hk
  obtain ⟨_, -, e, ⟨he, -, hr⟩, -⟩ :=
    CurveModel.exists_extension_of_modulusClassTransport_ker M₁ D₁L M₂ D₂L
      f ψ' hψ' hk' hpos heq b
  refine ⟨e, ?_, CurveModel.mem_modulusSupport_iff_of_extension M₁ D₁L M₂ D₂L f e he, hr⟩
  intro x
  exact (he (geometricOpenPointEquiv c₁ j₁ D₁ hD₁ L x)).trans
    (congrArg (CurveModel.modulusPlace M₂ D₂L)
      (geometricOpenModelEquiv_apply L c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ w x))

end EtaleFundamentalGroups.Tame
