/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPointedFrobenius
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricAbelKernel
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricGenusOneField
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricHighGenusField
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelGeometricPair
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricLowGenusField

/-! # Semilinear realization of a pointed Frobenius-equivariant Abel image -/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve AlgebraicGeometry.GeneralizedJacobian
open scoped CategoryTheory.MonObj

namespace EtaleFundamentalGroups.Tame

attribute [local instance] Inertia.smoothOpenCurve
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k : Type} [Field k] (L : Type) [Field L] [Algebra k L]
  [IsAlgClosed L] [Algebra.IsAlgebraic k L]
  {C₁ X₁ C₂ X₂ : Scheme} [IsIntegral C₁] [IsIntegral X₁]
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

local notation "S" => Over.mk (specMap k L)
local notation "O₁" => Over.mk (j₁ ≫ c₁)
local notation "O₂" => Over.mk (j₂ ≫ c₂)
local notation "i₁" => tameBoundaryComplementHom c₁ j₁ D₁ hD₁
local notation "i₂" => tameBoundaryComplementHom c₂ j₂ D₂ hD₂

local notation "J₁" => CommGrp.X (groupScheme c₁ D₁)
local notation "J₂" => CommGrp.X (groupScheme c₂ D₂)

local notation "r" =>
  Nat.card (AnabelianGeometry.FiniteField.GeometricBoundaryPoint k L c₁ j₁)

local notation "r₂" =>
  Nat.card (AnabelianGeometry.FiniteField.GeometricBoundaryPoint k L c₂ j₂)

/-- A geometric Abel diagram suffices in every hyperbolic type other than
the once-punctured elliptic curve. -/
theorem geometricPointRealization_of_equivariant_abel [Finite k]
    (hHyper : 2 < 2 * SmoothProperCurve.geometricGenus k c₁ + r)
    (hExc : (SmoothProperCurve.geometricGenus k c₁, r) ≠ (1, 1))
    (hg' : SmoothProperCurve.geometricGenus k c₁ = SmoothProperCurve.geometricGenus k c₂)
    (hr' : r = r₂)
    (w : (S ⟶ O₁) ≃ (S ⟶ O₂)) (ψ : (S ⟶ J₁) ≃* (S ⟶ J₂))
    (hψ : ∀ x y : S ⟶ O₁, ψ (modulusAbelDifferencePoint c₁ D₁ (x ≫ i₁) (y ≫ i₁)) =
      modulusAbelDifferencePoint c₂ D₂ (w x ≫ i₂) (w y ≫ i₂))
    (hw : ∀ (τ : Gal(L/k)) (x : S ⟶ O₁),
      w (originalPointCoefficientMap τ ≫ x) = originalPointCoefficientMap τ ≫ w x) :
    GeometricPointRealization k L (j₁ ≫ c₁) (j₂ ≫ c₂) w := by
  have hk := geometricJacobianPic0Kernel_iff_of_equivariant_abel
    L c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ w ψ hψ hw
  by_cases h : 2 ≤ SmoothProperCurve.geometricGenus k c₁
  · obtain ⟨e, σ, φ, he, hc, ho⟩ := exists_geometricHighGenusFieldRealization
      L c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ w ψ hψ hk h hg'
    exact geometricPointRealization_of_semilinear_placeEquiv
      L c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ w e he σ φ hc ho
  by_cases hr : 3 ≤ r
  · obtain ⟨e, σ, φ, he, hc, ho⟩ := exists_geometricLowGenusFieldRealization
      L c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ w ψ hψ hk (by omega) hg' hr hr'
    exact geometricPointRealization_of_semilinear_placeEquiv
      L c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ w e he σ φ hc ho
  have h₁ : SmoothProperCurve.geometricGenus k c₁ = 1 := by omega
  have hr₁ : r ≠ 1 := fun hh => hExc (Prod.ext h₁ hh)
  obtain ⟨e, σ, φ, he, hc, ho⟩ := exists_geometricGenusOneFieldRealization
    L c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ w ψ hψ hk h₁ hg' (by omega)
  exact geometricPointRealization_of_semilinear_placeEquiv
    L c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ w e he σ φ hc ho

variable [Fintype k]

local notation "a" =>
  originalPointCoefficientMap (FiniteField.frobeniusAlgEquivOfAlgebraic k L)⁻¹

/-- Frobenius compatibility and equality of pointed Abel images give a
semilinear isomorphism of the two compactified pairs. This holds in every
characteristic and every common hyperbolic type except (1,1). The original
homomorphism on the entire geometric generalized Jacobian is the unique
homomorphism inducing the resulting comparison of all Abel differences. -/
theorem finiteField_semilinear_of_frobenius_abelImage
    (hHyper : 2 < 2 * SmoothProperCurve.geometricGenus k c₁ + r)
    (hExc : (SmoothProperCurve.geometricGenus k c₁, r) ≠ (1, 1))
    (hg' : SmoothProperCurve.geometricGenus k c₁ = SmoothProperCurve.geometricGenus k c₂)
    (hr' : r = r₂)
    (b₁ : S ⟶ O₁) (b₂ : S ⟶ O₂) (hb₁ : a ≫ b₁ = b₁) (hb₂ : a ≫ b₂ = b₂)
    (ψ : (S ⟶ J₁) ≃* (S ⟶ J₂)) (hF : ∀ z, ψ (a ≫ z) = a ≫ ψ z)
    (hψ : ψ '' Set.range (fun x : S ⟶ O₁ =>
      modulusAbelDifferencePoint c₁ D₁ (x ≫ i₁) (b₁ ≫ i₁)) =
      Set.range (fun x : S ⟶ O₂ =>
        modulusAbelDifferencePoint c₂ D₂ (x ≫ i₂) (b₂ ≫ i₂))) :
    ∃ w : (S ⟶ O₁) ≃ (S ⟶ O₂), w b₁ = b₂ ∧
      GeometricPairRealization L c₁ c₂ j₁ j₂ w ∧
      ∀ θ : (S ⟶ J₁) →* (S ⟶ J₂),
        (∀ x y : S ⟶ O₁, θ (modulusAbelDifferencePoint c₁ D₁ (x ≫ i₁) (y ≫ i₁)) =
          modulusAbelDifferencePoint c₂ D₂ (w x ≫ i₂) (w y ≫ i₂)) ↔ θ = ψ.toMonoidHom := by
  have hg₁ : 0 < SmoothProperCurve.geometricGenus k c₁ ∨ 2 ≤ r := by omega
  have hg₂ : 0 < SmoothProperCurve.geometricGenus k c₂ ∨ 2 ≤ r₂ := by omega
  obtain ⟨w, hb, hw, hd⟩ := exists_pointEquiv_of_frobenius_abelImage
    L c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ hg₁ hg₂ b₁ b₂ hb₁ hb₂ ψ hF hψ
  have hreal := geometricPointRealization_of_equivariant_abel
    L c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ hHyper hExc hg' hr' w ψ hd hw
  refine ⟨w, hb, geometricPairRealization_of_points L c₁ c₂ j₁ j₂ b₁ hreal, ?_⟩
  intro θ
  constructor
  · intro ht
    apply geometricAbelDifference_hom_ext c₁ D₁ L
    intro P Q
    obtain ⟨x, rfl⟩ := tameBoundaryComplementHom_surjective c₁ j₁ D₁ hD₁ S P
    obtain ⟨y, rfl⟩ := tameBoundaryComplementHom_surjective c₁ j₁ D₁ hD₁ S Q
    exact (ht x y).trans (hd x y).symm
  · rintro rfl
    exact hd

end EtaleFundamentalGroups.Tame
