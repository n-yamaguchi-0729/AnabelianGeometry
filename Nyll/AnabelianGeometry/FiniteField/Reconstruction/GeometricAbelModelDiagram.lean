/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricAbelScalarPoints

/-! # Transporting the original Abel diagram to the scalar-extended models -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve AlgebraicGeometry.GeneralizedJacobian
open scoped CategoryTheory.MonObj

namespace EtaleFundamentalGroups.Tame

attribute [local instance] Inertia.smoothOpenCurve
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L]
  {C₁ X₁ C₂ X₂ : Scheme.{u}} [IsIntegral C₁] [IsIntegral X₁]
  [IsIntegral C₂] [IsIntegral X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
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
local notation "T" => Over.mk (𝟙 (Spec (CommRingCat.of L)))
local notation "O₁" => Over.mk (j₁ ≫ c₁)
local notation "O₂" => Over.mk (j₂ ≫ c₂)
local notation "U₁" => Over.mk (Scheme.Opens.ι (modulusComplement (modulusCurveMap D₁L)) ≫ c₁L)
local notation "U₂" => Over.mk (Scheme.Opens.ι (modulusComplement (modulusCurveMap D₂L)) ≫ c₂L)
local notation "i₁" => tameBoundaryComplementHom c₁ j₁ D₁ hD₁
local notation "i₂" => tameBoundaryComplementHom c₂ j₂ D₂ hD₂

/-- The original open point map, expressed on the scalar-extended models. -/
def geometricOpenModelEquiv (w : (S ⟶ O₁) ≃ (S ⟶ O₂)) : (T ⟶ U₁) ≃ (T ⟶ U₂) :=
  (geometricOpenPointEquiv c₁ j₁ D₁ hD₁ L).symm.trans
    (w.trans (geometricOpenPointEquiv c₂ j₂ D₂ hD₂ L))

/-- The open map on the models still agrees with every original geometric point. -/
theorem geometricOpenModelEquiv_apply (w : (S ⟶ O₁) ≃ (S ⟶ O₂)) (x : S ⟶ O₁) :
    geometricOpenModelEquiv L c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ w
        (geometricOpenPointEquiv c₁ j₁ D₁ hD₁ L x) =
      geometricOpenPointEquiv c₂ j₂ D₂ hD₂ L (w x) :=
  congrArg (fun y => geometricOpenPointEquiv c₂ j₂ D₂ hD₂ L (w y))
    ((geometricOpenPointEquiv c₁ j₁ D₁ hD₁ L).symm_apply_apply x)

variable [GeometricallyIntegral c₁] [GeometricallyIntegral c₂]

local notation "J₁" => CommGrp.X (groupScheme c₁ D₁)
local notation "J₂" => CommGrp.X (groupScheme c₂ D₂)
local notation "J₁L" => CommGrp.X (groupScheme c₁L D₁L)
local notation "J₂L" => CommGrp.X (groupScheme c₂L D₂L)

/-- The given geometric Jacobian isomorphism on the rational points of
the extended models, with both scalar comparisons retained. -/
def geometricJacobianModelEquiv (ψ : (S ⟶ J₁) ≃* (S ⟶ J₂)) : (T ⟶ J₁L) ≃* (T ⟶ J₂L) :=
  (geometricScalarJacobianEquiv c₁ D₁ L).trans
    (ψ.trans (geometricScalarJacobianEquiv c₂ D₂ L).symm)

omit [IsIntegral C₁] [IsIntegral C₂] in
/-- Returning to the original points intertwines the two isomorphisms. -/
theorem geometricJacobianModelEquiv_apply (ψ : (S ⟶ J₁) ≃* (S ⟶ J₂)) (z : T ⟶ J₁L) :
    geometricScalarJacobianEquiv c₂ D₂ L (geometricJacobianModelEquiv L c₁ c₂ D₁ D₂ ψ z) =
      ψ (geometricScalarJacobianEquiv c₁ D₁ L z) :=
  (geometricScalarJacobianEquiv c₂ D₂ L).apply_symm_apply _

/-- Abel differences on the scalar-extended models are identified by the
original diagram over the ground field. -/
theorem geometricJacobianModelEquiv_abelDifference
    (w : (S ⟶ O₁) ≃ (S ⟶ O₂)) (ψ : (S ⟶ J₁) ≃* (S ⟶ J₂))
    (hψ : ∀ x y : S ⟶ O₁, ψ (modulusAbelDifferencePoint c₁ D₁ (x ≫ i₁) (y ≫ i₁)) =
      modulusAbelDifferencePoint c₂ D₂ (w x ≫ i₂) (w y ≫ i₂)) (P Q : T ⟶ U₁) :
    geometricJacobianModelEquiv L c₁ c₂ D₁ D₂ ψ (modulusAbelDifferencePoint c₁L D₁L P Q) =
      modulusAbelDifferencePoint c₂L D₂L
        (geometricOpenModelEquiv L c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ w P)
        (geometricOpenModelEquiv L c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ w Q) := by
  obtain ⟨x, rfl⟩ := (geometricOpenPointEquiv c₁ j₁ D₁ hD₁ L).surjective P
  obtain ⟨y, rfl⟩ := (geometricOpenPointEquiv c₁ j₁ D₁ hD₁ L).surjective Q
  apply (geometricScalarJacobianEquiv c₂ D₂ L).injective
  rw [geometricJacobianModelEquiv_apply, geometricOpenModelEquiv_apply,
    geometricOpenModelEquiv_apply, geometricOpenPointEquiv_abelDifference,
    geometricOpenPointEquiv_abelDifference, hψ]

end EtaleFundamentalGroups.Tame
