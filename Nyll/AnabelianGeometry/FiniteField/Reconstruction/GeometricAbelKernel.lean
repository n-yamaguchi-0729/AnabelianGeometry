/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricAbelTorus

/-!
# Preservation of the toric kernel on the original generalized Jacobians

A Galois-equivariant point correspondence and its Abel diagram already
determine the map on the kernel of the ordinary Picard projection.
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

private theorem geometricJacobianPic0Kernel_map
    (w : (S ⟶ O₁) ≃ (S ⟶ O₂)) (ψ : (S ⟶ J₁) ≃* (S ⟶ J₂))
    (hψ : ∀ x y : S ⟶ O₁, ψ (modulusAbelDifferencePoint c₁ D₁ (x ≫ i₁) (y ≫ i₁)) =
      modulusAbelDifferencePoint c₂ D₂ (w x ≫ i₂) (w y ≫ i₂))
    (hw : ∀ (τ : Gal(L/k)) (x : S ⟶ O₁),
      w (originalPointCoefficientMap τ ≫ x) = originalPointCoefficientMap τ ≫ w x) (z : S ⟶ J₁)
    (hz : geometricJacobianPic0Kernel c₁ D₁ L z) :
    geometricJacobianPic0Kernel c₂ D₂ L (ψ z) := by
  let : Algebra L F₁ := (baseToFunctionField c₁L).toAlgebra
  let : Algebra L F₂ := (baseToFunctionField c₂L).toAlgebra
  have : GeometricallyIntegral (literalCurveModel c₁L).toBase :=
    inferInstanceAs (GeometricallyIntegral c₁L)
  have : GeometricallyIntegral (literalCurveModel c₂L).toBase :=
    inferInstanceAs (GeometricallyIntegral c₂L)
  obtain ⟨a, ha⟩ := (geometricJacobianClassEquiv c₁ D₁ L).surjective (Additive.ofMul z)
  change geometricJacobianPic0Projection c₁ D₁ L (Additive.ofMul z) = 0 at hz
  rw [← ha, geometricJacobianPic0Projection_class] at hz
  change geometricJacobianPic0Projection c₂ D₂ L (ψ.toAdditive (Additive.ofMul z)) = 0
  rw [← ha, ← geometricJacobianClassEquiv_transport, geometricJacobianPic0Projection_class]
  exact geometricOpenPlace_toPic0_eq_zero L c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ w ψ hψ hw a hz

/-- An equivariant geometric Abel diagram preserves the ordinary
projection kernel in both directions, for every boundary size. -/
theorem geometricJacobianPic0Kernel_iff_of_equivariant_abel
    (w : (S ⟶ O₁) ≃ (S ⟶ O₂)) (ψ : (S ⟶ J₁) ≃* (S ⟶ J₂))
    (hψ : ∀ x y : S ⟶ O₁, ψ (modulusAbelDifferencePoint c₁ D₁ (x ≫ i₁) (y ≫ i₁)) =
      modulusAbelDifferencePoint c₂ D₂ (w x ≫ i₂) (w y ≫ i₂))
    (hw : ∀ (τ : Gal(L/k)) (x : S ⟶ O₁),
      w (originalPointCoefficientMap τ ≫ x) = originalPointCoefficientMap τ ≫ w x) (z : S ⟶ J₁) :
    geometricJacobianPic0Kernel c₂ D₂ L (ψ z) ↔ geometricJacobianPic0Kernel c₁ D₁ L z := by
  refine ⟨?_, geometricJacobianPic0Kernel_map L c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ w ψ hψ hw z⟩
  intro hz
  rw [← ψ.symm_apply_apply z]
  refine geometricJacobianPic0Kernel_map L c₂ c₁ j₂ j₁ D₂ D₁ hD₂ hD₁ w.symm ψ.symm
    ?_ ?_ (ψ z) hz
  · intro x y
    apply ψ.injective
    rw [MulEquiv.apply_symm_apply, hψ, w.apply_symm_apply, w.apply_symm_apply]
  · intro τ x
    apply w.injective
    rw [w.apply_symm_apply, hw, w.apply_symm_apply]

end EtaleFundamentalGroups.Tame
