/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricAbelModelDiagram
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricAbelPicardProjection

/-! # The geometric divisor-class transport and its ordinary Picard quotient -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve AlgebraicGeometry.GeneralizedJacobian
open scoped CategoryTheory.MonObj

namespace EtaleFundamentalGroups.Tame

variable {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L] [IsAlgClosed L]
  {C₁ C₂ : Scheme.{u}}
  (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [GeometricallyIntegral c₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  [GeometricallyIntegral c₂]
  {d₁ d₂ : ℕ} (D₁ : RelEffCartierDiv c₁ d₁ (𝟙 (Spec (.of k))))
  (D₂ : RelEffCartierDiv c₂ d₂ (𝟙 (Spec (.of k))))

local notation "c₁L" => baseChange k c₁ L
local notation "c₂L" => baseChange k c₂ L
local notation "D₁L" => D₁.changeBaseOfIdentity (specMap k L)
local notation "D₂L" => D₂.changeBaseOfIdentity (specMap k L)
local notation "F₁" => Scheme.functionField (pullback c₁ (specMap k L))
local notation "F₂" => Scheme.functionField (pullback c₂ (specMap k L))
local notation "M₁" => literalCurveModel c₁L
local notation "M₂" => literalCurveModel c₂L
local notation "S" => Over.mk (specMap k L)
local notation "J₁" => CommGrp.X (groupScheme c₁ D₁)
local notation "J₂" => CommGrp.X (groupScheme c₂ D₂)

private theorem geometricJacobianClassEquiv_additive :
    let _ : Algebra L F₁ := (baseToFunctionField c₁L).toAlgebra
    let _ : GeometricallyIntegral (literalCurveModel c₁L).toBase :=
      inferInstanceAs (GeometricallyIntegral c₁L)
    ∀ z : (CurveModel.functionFieldModulus M₁ D₁L).ClassGroupZero,
      geometricJacobianClassEquiv c₁ D₁ L z =
        (geometricScalarJacobianEquiv c₁ D₁ L).toAdditive
          (CurveModel.divisorClassPointEquiv M₁ D₁L z) := by
  intro alg hgeom z
  rfl

omit [IsAlgClosed L] in
private theorem geometricJacobianModelEquiv_additive (ψ : (S ⟶ J₁) ≃* (S ⟶ J₂))
    (x : Additive (Over.mk (𝟙 (Spec (.of L))) ⟶ (groupScheme c₁L D₁L).X)) :
    (geometricScalarJacobianEquiv c₂ D₂ L).toAdditive
        ((geometricJacobianModelEquiv L c₁ c₂ D₁ D₂ ψ).toAdditive x) =
      ψ.toAdditive ((geometricScalarJacobianEquiv c₁ D₁ L).toAdditive x) :=
  congrArg Additive.ofMul (geometricJacobianModelEquiv_apply L c₁ c₂ D₁ D₂ ψ x.toMul)

/-- The transport on the geometric models acts by the original isomorphism
on all geometric divisor classes, including the boundary kernel. -/
theorem geometricJacobianClassEquiv_transport (ψ : (S ⟶ J₁) ≃* (S ⟶ J₂)) :
    let _ : Algebra L F₁ := (baseToFunctionField c₁L).toAlgebra
    let _ : Algebra L F₂ := (baseToFunctionField c₂L).toAlgebra
    let _ : GeometricallyIntegral (literalCurveModel c₁L).toBase :=
      inferInstanceAs (GeometricallyIntegral c₁L)
    let _ : GeometricallyIntegral (literalCurveModel c₂L).toBase :=
      inferInstanceAs (GeometricallyIntegral c₂L)
    ∀ z : (CurveModel.functionFieldModulus M₁ D₁L).ClassGroupZero,
    geometricJacobianClassEquiv c₂ D₂ L
        (CurveModel.modulusClassTransport M₁ D₁L M₂ D₂L
          (geometricJacobianModelEquiv L c₁ c₂ D₁ D₂ ψ) z) =
      ψ.toAdditive (geometricJacobianClassEquiv c₁ D₁ L z) := by
  intro alg₁ alg₂ hgeom₁ hgeom₂ z
  rw [geometricJacobianClassEquiv_additive L c₂ D₂, geometricJacobianClassEquiv_additive L c₁ D₁]
  erw [CurveModel.modulusClassTransport_apply M₁ D₁L M₂ D₂L,
    geometricJacobianModelEquiv_additive L c₁ c₂ D₁ D₂ ψ]

/-- The group-theoretic kernel test supplies the algebraic kernel test
required for recovery of missing places. -/
theorem geometricJacobianModelEquiv_ker (ψ : (S ⟶ J₁) ≃* (S ⟶ J₂))
    (hk : ∀ z, geometricJacobianPic0Kernel c₂ D₂ L (ψ z) ↔
      geometricJacobianPic0Kernel c₁ D₁ L z) :
    let _ : Algebra L F₁ := (baseToFunctionField c₁L).toAlgebra
    let _ : Algebra L F₂ := (baseToFunctionField c₂L).toAlgebra
    let _ : GeometricallyIntegral (literalCurveModel c₁L).toBase :=
      inferInstanceAs (GeometricallyIntegral c₁L)
    let _ : GeometricallyIntegral (literalCurveModel c₂L).toBase :=
      inferInstanceAs (GeometricallyIntegral c₂L)
    ∀ z : (CurveModel.functionFieldModulus M₁ D₁L).ClassGroupZero,
    (CurveModel.functionFieldModulus M₂ D₂L).toPic0
        (CurveModel.modulusClassTransport M₁ D₁L M₂ D₂L
          (geometricJacobianModelEquiv L c₁ c₂ D₁ D₂ ψ) z) = 0 ↔
      (CurveModel.functionFieldModulus M₁ D₁L).toPic0 z = 0 := by
  intro alg₁ alg₂ hgeom₁ hgeom₂ z
  have h := hk (Additive.toMul (geometricJacobianClassEquiv c₁ D₁ L z))
  change geometricJacobianPic0Projection c₂ D₂ L
      (ψ.toAdditive (geometricJacobianClassEquiv c₁ D₁ L z)) = 0 ↔
    geometricJacobianPic0Projection c₁ D₁ L (geometricJacobianClassEquiv c₁ D₁ L z) = 0 at h
  rw [← geometricJacobianClassEquiv_transport, geometricJacobianPic0Projection_class,
    geometricJacobianPic0Projection_class] at h
  exact h

end EtaleFundamentalGroups.Tame
