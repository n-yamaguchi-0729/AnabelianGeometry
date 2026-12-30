/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelFrobeniusPoints
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPointedImage

/-! # Frobenius-equivariant point correspondence from a pointed Abel image -/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve AlgebraicGeometry.GeneralizedJacobian
open scoped CategoryTheory.MonObj

namespace EtaleFundamentalGroups.Tame

attribute [local instance] Inertia.smoothOpenCurve
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k : Type} [Field k] [Fintype k] (L : Type) [Field L] [Algebra k L]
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
local notation "a" =>
  originalPointCoefficientMap (FiniteField.frobeniusAlgEquivOfAlgebraic k L)⁻¹

/-- Frobenius fixes the two origins. Preserving the pointed image then
gives an equivariant comparison of every geometric Abel difference. -/
theorem exists_pointEquiv_of_frobenius_abelImage
    (hg₁ : 0 < SmoothProperCurve.geometricGenus k c₁ ∨
      2 ≤ Nat.card (AnabelianGeometry.FiniteField.GeometricBoundaryPoint k L c₁ j₁))
    (hg₂ : 0 < SmoothProperCurve.geometricGenus k c₂ ∨
      2 ≤ Nat.card (AnabelianGeometry.FiniteField.GeometricBoundaryPoint k L c₂ j₂))
    (b₁ : S ⟶ O₁) (b₂ : S ⟶ O₂) (hb₁ : a ≫ b₁ = b₁) (hb₂ : a ≫ b₂ = b₂)
    (ψ : (S ⟶ J₁) ≃* (S ⟶ J₂)) (hF : ∀ z, ψ (a ≫ z) = a ≫ ψ z)
    (hψ : ψ '' Set.range (fun x : S ⟶ O₁ =>
      modulusAbelDifferencePoint c₁ D₁ (x ≫ i₁) (b₁ ≫ i₁)) =
      Set.range (fun x : S ⟶ O₂ =>
        modulusAbelDifferencePoint c₂ D₂ (x ≫ i₂) (b₂ ≫ i₂))) :
    ∃ w : (S ⟶ O₁) ≃ (S ⟶ O₂), w b₁ = b₂ ∧
      (∀ (τ : Gal(L/k)) (x : S ⟶ O₁),
        w (originalPointCoefficientMap τ ≫ x) = originalPointCoefficientMap τ ≫ w x) ∧
      ∀ x y : S ⟶ O₁, ψ (modulusAbelDifferencePoint c₁ D₁ (x ≫ i₁) (y ≫ i₁)) =
        modulusAbelDifferencePoint c₂ D₂ (w x ≫ i₂) (w y ≫ i₂) := by
  obtain ⟨w, ⟨hb, hw⟩, -⟩ := existsUnique_pointEquiv_of_abelImage
    L c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ hg₁ hg₂ b₁ b₂ ψ hψ
  refine ⟨w, hb, pointMap_coefficient_of_frobenius (j₁ ≫ c₁) (j₂ ≫ c₂) w ?_, hw⟩
  intro x
  have he := hF (modulusAbelDifferencePoint c₁ D₁ (x ≫ i₁) (b₁ ≫ i₁))
  rw [hw, hb, modulusAbelDifferencePoint_comp, modulusAbelDifferencePoint_comp,
    ← Category.assoc a x, ← Category.assoc a b₁, hb₁, hw, hb,
    ← Category.assoc a (w x), ← Category.assoc a b₂, hb₂] at he
  exact geometricAbel_injective L c₂ j₂ D₂ hD₂ hg₂ b₂ he

end EtaleFundamentalGroups.Tame
