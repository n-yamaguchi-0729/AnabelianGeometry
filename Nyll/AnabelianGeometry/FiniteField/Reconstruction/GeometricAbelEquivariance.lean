/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalBoundaryOpen
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricAbelDifference
public import Nyll.JacobianVarieties.Generalized.ModulusAbelDifferenceBaseChange

/-! # Equivariance and pointed images of geometric Abel differences -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicCurve AlgebraicGeometry.GeneralizedJacobian
open scoped CategoryTheory.MonObj

namespace EtaleFundamentalGroups.Tame

attribute [local instance] Inertia.smoothOpenCurve
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
  {C₁ X₁ C₂ X₂ : Scheme.{u}} [IsIntegral C₁] [IsIntegral X₁] [IsIntegral C₂] [IsIntegral X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [GeometricallyIntegral c₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  [GeometricallyIntegral c₂]
  (j₁ : X₁ ⟶ C₁) [IsOpenImmersion j₁]
  (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₂]
  {d₁ d₂ : ℕ} (D₁ : RelEffCartierDiv c₁ d₁ (𝟙 (Spec (.of k))))
  (D₂ : RelEffCartierDiv c₂ d₂ (𝟙 (Spec (.of k))))
  (hD₁ : let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    (boundaryCurveModel c₁ j₁).functionFieldModulus D₁ = Inertia.openSourceBoundaryModulus c₁ j₁)
  (hD₂ : let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    (boundaryCurveModel c₂ j₂).functionFieldModulus D₂ = Inertia.openSourceBoundaryModulus c₂ j₂)

local notation "S" => Over.mk (Spec.algebraMap k κ)
local notation "O₁" => Over.mk (j₁ ≫ c₁)
local notation "O₂" => Over.mk (j₂ ≫ c₂)
local notation "J₁" => CommGrp.X (groupScheme c₁ D₁)
local notation "J₂" => CommGrp.X (groupScheme c₂ D₂)
local notation "i₁" => tameBoundaryComplementHom c₁ j₁ D₁ hD₁
local notation "i₂" => tameBoundaryComplementHom c₂ j₂ D₂ hD₂

/-- Pointed images agree for every choice of geometric base point, with no
requirement that the base point be rational over the ground field. -/
theorem geometricJacobianEquiv_pointedImage_of_abel
    (w : (S ⟶ O₁) ≃ (S ⟶ O₂)) (ψ : (S ⟶ J₁) ≃* (S ⟶ J₂))
    (hψ : ∀ P Q : S ⟶ O₁,
      ψ (modulusAbelDifferencePoint c₁ D₁ (P ≫ i₁) (Q ≫ i₁)) =
        modulusAbelDifferencePoint c₂ D₂ (w P ≫ i₂) (w Q ≫ i₂))
    (b : S ⟶ O₁) :
    ψ '' Set.range (fun P : S ⟶ O₁ =>
      modulusAbelDifferencePoint c₁ D₁ (P ≫ i₁) (b ≫ i₁)) =
    Set.range (fun P : S ⟶ O₂ =>
      modulusAbelDifferencePoint c₂ D₂ (P ≫ i₂) (w b ≫ i₂)) := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨w p, (hψ p b).symm⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨p, rfl⟩ := w.surjective q
    exact ⟨_, ⟨p, rfl⟩, hψ p b⟩

/-- Every coefficient symmetry of the point correspondence commutes with the
Jacobian comparison, by generation of the group by Abel differences. -/
theorem geometricJacobianEquiv_comp_of_abel [IsAlgClosed κ]
    (w : (S ⟶ O₁) ≃ (S ⟶ O₂)) (ψ : (S ⟶ J₁) ≃* (S ⟶ J₂))
    (hψ : ∀ P Q : S ⟶ O₁,
      ψ (modulusAbelDifferencePoint c₁ D₁ (P ≫ i₁) (Q ≫ i₁)) =
        modulusAbelDifferencePoint c₂ D₂ (w P ≫ i₂) (w Q ≫ i₂))
    (a : S ⟶ S) (hw : ∀ P : S ⟶ O₁, w (a ≫ P) = a ≫ w P) (z : S ⟶ J₁) :
    ψ (a ≫ z) = a ≫ ψ z := by
  let l : (S ⟶ J₁) →* (S ⟶ J₁) :=
    { toFun := fun x => a ≫ x
      map_one' := MonObj.comp_one a
      map_mul' := fun x y => MonObj.comp_mul a x y }
  let r : (S ⟶ J₂) →* (S ⟶ J₂) :=
    { toFun := fun x => a ≫ x
      map_one' := MonObj.comp_one a
      map_mul' := fun x y => MonObj.comp_mul a x y }
  have h : ψ.toMonoidHom.comp l = r.comp ψ.toMonoidHom := by
    apply geometricAbelDifference_hom_ext c₁ D₁ κ
    intro x y
    obtain ⟨P, rfl⟩ := tameBoundaryComplementHom_surjective c₁ j₁ D₁ hD₁ S x
    obtain ⟨Q, rfl⟩ := tameBoundaryComplementHom_surjective c₁ j₁ D₁ hD₁ S y
    change ψ (a ≫ modulusAbelDifferencePoint c₁ D₁ (P ≫ i₁) (Q ≫ i₁)) =
      a ≫ ψ (modulusAbelDifferencePoint c₁ D₁ (P ≫ i₁) (Q ≫ i₁))
    rw [modulusAbelDifferencePoint_comp, ← Category.assoc a P, ← Category.assoc a Q,
      hψ, hψ, hw, hw, Category.assoc, Category.assoc, modulusAbelDifferencePoint_comp]
  exact DFunLike.congr_fun h z

end EtaleFundamentalGroups.Tame
