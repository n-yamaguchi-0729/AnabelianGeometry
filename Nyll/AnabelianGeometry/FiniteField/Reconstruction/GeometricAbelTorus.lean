/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.EtaleModulusMultiplicity
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricAbelExtension
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricAbelPointed
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricPlaceFrobenius
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.TameBoundaryReduced

/-!
# Recognition of the torus on the geometric models

A common extension splits the source boundary and defines a pair of
corresponding points. The extension can depend on the correspondence.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve AlgebraicCurve.Divisor AlgebraicGeometry.GeneralizedJacobian
open AnabelianGeometry.FiniteField NeronModelInfra
open scoped CategoryTheory.MonObj

namespace EtaleFundamentalGroups.Tame

attribute [local instance] Inertia.smoothOpenCurve
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k : Type} [Field k] (L : Type) [Field L] [Algebra k L] [IsAlgClosed L]
  {C₁ X₁ C₂ X₂ : Scheme} [IsIntegral C₁] [IsIntegral X₁] [IsIntegral C₂] [IsIntegral X₂]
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
local notation "m₁" => CurveModel.functionFieldModulus M₁ D₁L
local notation "m₂" => CurveModel.functionFieldModulus M₂ D₂L
local notation "v₁" => geometricOpenPlace L c₁ j₁ D₁ hD₁
local notation "v₂" => geometricOpenPlace L c₂ j₂ D₂ hD₂

variable [Finite k] [Algebra.IsAlgebraic k L]

/-- The isomorphism on geometric divisor classes takes the actual kernel
of the ordinary Picard projection into the corresponding kernel. -/
theorem geometricOpenPlace_toPic0_eq_zero
    (w : (S ⟶ O₁) ≃ (S ⟶ O₂)) (ψ : (S ⟶ J₁) ≃* (S ⟶ J₂))
    (hψ : ∀ x y : S ⟶ O₁, ψ (modulusAbelDifferencePoint c₁ D₁ (x ≫ i₁) (y ≫ i₁)) =
      modulusAbelDifferencePoint c₂ D₂ (w x ≫ i₂) (w y ≫ i₂))
    (hw : ∀ (τ : Gal(L/k)) (x : S ⟶ O₁),
      w (originalPointCoefficientMap τ ≫ x) = originalPointCoefficientMap τ ≫ w x) :
    let _ : Algebra L F₁ := (baseToFunctionField c₁L).toAlgebra
    let _ : Algebra L F₂ := (baseToFunctionField c₂L).toAlgebra
    let _ : GeometricallyIntegral (literalCurveModel c₁L).toBase :=
      inferInstanceAs (GeometricallyIntegral c₁L)
    let _ : GeometricallyIntegral (literalCurveModel c₂L).toBase :=
      inferInstanceAs (GeometricallyIntegral c₂L)
    ∀ z : (m₁).ClassGroupZero, (m₁).toPic0 z = 0 →
      (m₂).toPic0 (CurveModel.modulusClassTransport M₁ D₁L M₂ D₂L
        (geometricJacobianModelEquiv L c₁ c₂ D₁ D₂ ψ) z) = 0 := by
  intro alg₁ alg₂ hgeom₁ hgeom₂ z hz
  have : IsCurveOver L F₁ := (literalCurveModel_functionField_properties c₁L).1
  have : IsCurveOver L F₂ := (literalCurveModel_functionField_properties c₂L).1
  obtain ⟨p⟩ := modulusComplement_point c₁L D₁L
  let b := (geometricOpenPointEquiv c₁ j₁ D₁ hD₁ L).symm p
  obtain ⟨B, hB, q, _, hq, -⟩ :=
    exists_finiteIntermediateField_point_pair (j₂ ≫ c₂) (w b) (w b)
  obtain ⟨E, hE, hBE, hs, p', -⟩ := exists_splitBoundary_with_openPoint c₁ j₁ B b
  have : Finite E := Module.finite_of_finite k
  let : Fintype E := Fintype.ofFinite E
  have : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.tower_top (K := k) E
  let q' := intermediateFieldPointInclusion hBE ≫ q
  have hq' : intermediateFieldPointMap E ≫ q' = w b :=
    (intermediateFieldPointMap_comp_inclusion_assoc hBE q).trans hq
  obtain ⟨g, hg, hgx, hfix, -⟩ := exists_geometricPlaceFrobenius L c₁ j₁ D₁ hD₁ E p'
  obtain ⟨h, -, hhy, -, hvan⟩ := exists_geometricPlaceFrobenius L c₂ j₂ D₂ hD₂ E q'
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic E L
  let u := originalPointCoefficientMap (σ.restrictScalars k)⁻¹
  have hqfix : u ≫ w b = w b := by
    rw [← hq', ← Category.assoc, originalPointCoefficientMap_comp_of_restrictScalars]
  have hm := CurveModel.functionFieldModulus_eq_one_of_etale M₁ D₁L
    (modulusBaseMap_etale_changeBase D₁ (tameBoundary_etale c₁ j₁ D₁ hD₁) (specMap k L))
  refine CurveModel.modulusClassTransport_toPic0_eq_zero M₁ D₁L M₂ D₂L
    (geometricOpenModelEquiv L c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ w)
    (geometricJacobianModelEquiv L c₁ c₂ D₁ D₂ ψ)
    (geometricJacobianModelEquiv_abelDifference L c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ w ψ hψ)
    (geometricOpenPointEquiv c₁ j₁ D₁ hD₁ L) (fun x => v₂ (w x))
    ?_ b g h (u ≫ ·) hgx ?_ ?_ E hg hm (hfix hs) hvan z hz
  · intro x
    exact congrArg (CurveModel.modulusPlace M₂ D₂L)
      (geometricOpenModelEquiv_apply L c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ w x)
  · intro x
    exact (hhy (w x)).trans (congrArg v₂ (hw _ x).symm)
  · exact (hhy (w b)).trans (congrArg v₂ hqfix)

end EtaleFundamentalGroups.Tame
