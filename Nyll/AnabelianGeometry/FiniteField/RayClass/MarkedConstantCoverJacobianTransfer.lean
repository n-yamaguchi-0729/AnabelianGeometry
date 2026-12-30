/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedConstantCoverJacobian
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantCoverJacobianNativeTransfer
public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedRayTower

/-! # Compatibility of the marked Jacobian isomorphisms with constant extension -/

public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.GeneralizedJacobian AlgebraicCurve
open AnabelianGeometry.ArithmeticIsomorphisms AlgebraicGeometry.SmoothProperCurve

open scoped CategoryTheory.MonObj

namespace EtaleFundamentalGroups.Tame

section MarkedNativeConstantCovers

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension

open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

attribute [local instance] constantCoverTameGeometricKernel_compactSpace

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ) [FiniteDimensional k E]
  [IsAlgClosure E κ] [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X₁ U₁ X₂ U₂ : Scheme.{u}}
  [IsIntegral X₁] [IsNormalIntegral X₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsLocallyNoetherian U₁]
  [IsIntegral X₂] [IsNormalIntegral X₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  [IsLocallyNoetherian U₂]
  (c₁ : X₁ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₁] [IsProper c₁]
  [GeometricallyConnected c₁]
  (c₂ : X₂ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₂] [IsProper c₂]
  [GeometricallyConnected c₂]
  (j₁ : U₁ ⟶ X₁) [IsOpenImmersion j₁] [GeometricallyConnected (j₁ ≫ c₁)]
  (j₂ : U₂ ⟶ X₂) [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]
  (Ω₁ Ω₂ : Type u) [Field Ω₁] [Field Ω₂]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁] [IsSepClosed Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂] [IsSepClosed Ω₂]
  (sigma : Set ℕ)

local notation "cE₁" => constantBaseChangeCompactificationStructure k E c₁

local notation "cE₂" => constantBaseChangeCompactificationStructure k E c₂

local notation "jE₁" => constantBaseChangeOpen k E c₁ j₁

local notation "jE₂" => constantBaseChangeOpen k E c₂ j₂

variable
  (Φ : ArithmeticQuotient sigma
      (tameArithmeticProjection k κ c₁ j₁ (Scheme.genericExtensionMorphism U₁ Ω₁)).toMonoidHom.ker
    ≃ₜ* ArithmeticQuotient sigma
      (tameArithmeticProjection k κ c₂ j₂ (Scheme.genericExtensionMorphism U₂ Ω₂)).toMonoidHom.ker)

variable
  (hΦ :
    let t₁ := tameArithmeticProjection k κ c₁ j₁ (Scheme.genericExtensionMorphism U₁ Ω₁)
    let t₂ := tameArithmeticProjection k κ c₂ j₂ (Scheme.genericExtensionMorphism U₂ Ω₂)
    let Q₁ := ArithmeticQuotient sigma t₁.toMonoidHom.ker
    let Q₂ := ArithmeticQuotient sigma t₂.toMonoidHom.ker
    let p₁ : Q₁ →ₜ* Gal(κ/k) := MixedAbelianProSigma.arithmeticProjection sigma t₁
    let p₂ : Q₂ →ₜ* Gal(κ/k) := MixedAbelianProSigma.arithmeticProjection sigma t₂
    let e : Q₁ ≃* Q₂ := ContinuousMulEquiv.toMulEquiv Φ
    ∀ z : Q₁, p₂.toMonoidHom.toFun (e.toFun z) = p₁.toMonoidHom.toFun z)

variable (F : IntermediateField k κ) [FiniteDimensional k F]
  [IsAlgClosure F κ] [IsSepClosure F κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F)))]
  (hEF : E ≤ F)

section NativeMarkedRayTransfer

open FunctionField.RayClass

attribute [local instance] Inertia.smoothOpenCurve

local instance markedTransferGeometricallyIntegral {C : Scheme.{u}}
    (f : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] :
    GeometricallyIntegral f := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  exact Smooth.geometricallyIntegral_of_geometricallyConnected f

attribute [local instance] smallConstantNativeModelGeometricallyIntegral
  nestedConstantNativeModelGeometricallyIntegral

local notation "cF₁" => constantBaseChangeCompactificationStructure k F c₁
local notation "cF₂" => constantBaseChangeCompactificationStructure k F c₂
local notation "jF₁" => constantBaseChangeOpen k F c₁ j₁
local notation "jF₂" => constantBaseChangeOpen k F c₂ j₂
local notation "KE₁" => Scheme.functionField (constantBaseChangeCompactification k E (j₁ ≫ c₁))
local notation "KE₂" => Scheme.functionField (constantBaseChangeCompactification k E (j₂ ≫ c₂))
local notation "KF₁" => Scheme.functionField (constantBaseChangeCompactification k F (j₁ ≫ c₁))
local notation "KF₂" => Scheme.functionField (constantBaseChangeCompactification k F (j₂ ≫ c₂))

/-- Scalar extension between native finite stages commutes with the
Jacobians' original marked isomorphisms. -/
theorem constantCoverJacobianEquivOfMarked_transfer :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    let _ : Algebra F KF₁ := (baseToFunctionField (jF₁ ≫ cF₁)).toAlgebra
    let _ : Algebra F KF₂ := (baseToFunctionField (jF₂ ≫ cF₂)).toAlgebra
    ∀ [Algebra (RatFunc E) KE₁] [IsScalarTower E (RatFunc E) KE₁]
      [FunctionField E KE₁] [HasPrincipalDivisors E KE₁]
      [Algebra (RatFunc E) KE₂] [IsScalarTower E (RatFunc E) KE₂]
      [FunctionField E KE₂] [HasPrincipalDivisors E KE₂]
      [Algebra (RatFunc F) KF₁] [IsScalarTower F (RatFunc F) KF₁]
      [FunctionField F KF₁] [HasPrincipalDivisors F KF₁]
      [Algebra (RatFunc F) KF₂] [IsScalarTower F (RatFunc F) KF₂]
      [FunctionField F KF₂] [HasPrincipalDivisors F KF₂]
      {dE₁ dE₂ dF₁ dF₂ : ℕ}
      (DE₁ : RelEffCartierDiv cE₁ dE₁ (𝟙 (Spec (.of E))))
      (DE₂ : RelEffCartierDiv cE₂ dE₂ (𝟙 (Spec (.of E))))
      (DF₁ : RelEffCartierDiv cF₁ dF₁ (𝟙 (Spec (.of F))))
      (DF₂ : RelEffCartierDiv cF₂ dF₂ (𝟙 (Spec (.of F))))
      (hE₁ : (boundaryCurveModel cE₁ jE₁).functionFieldModulus DE₁ =
        Inertia.openSourceBoundaryModulus cE₁ jE₁)
      (hE₂ : (boundaryCurveModel cE₂ jE₂).functionFieldModulus DE₂ =
        Inertia.openSourceBoundaryModulus cE₂ jE₂)
      (hF₁ : (boundaryCurveModel cF₁ jF₁).functionFieldModulus DF₁ =
        Inertia.openSourceBoundaryModulus cF₁ jF₁)
      (hF₂ : (boundaryCurveModel cF₂ jF₂).functionFieldModulus DF₂ =
        Inertia.openSourceBoundaryModulus cF₂ jF₂),
    let v₁ := constantCoverJacobianPointTransfer k κ E F hEF c₁ j₁ Ω₁ DE₁ DF₁ hE₁ hF₁
    let v₂ := constantCoverJacobianPointTransfer k κ E F hEF c₂ j₂ Ω₂ DE₂ DF₂ hE₂ hF₂
    let ψE := constantCoverJacobianEquivOfMarked
      k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ DE₁ DE₂ hE₁ hE₂
    let ψF := constantCoverJacobianEquivOfMarked
      k κ F c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ DF₁ DF₂ hF₁ hF₂
    ∀ P, ψF (v₁ P) = v₂ (ψE P) := by
  intro finiteE finiteF coeffE₁ coeffE₂ coeffF₁ coeffF₂
    rE₁ tE₁ fnE₁ pdE₁ rE₂ tE₂ fnE₂ pdE₂ rF₁ tF₁ fnF₁ pdF₁ rF₂ tF₂ fnF₂ pdF₂
    dE₁ dE₂ dF₁ dF₂ DE₁ DE₂ DF₁ DF₂ hE₁ hE₂ hF₁ hF₂ v₁ v₂ ψE ψF P
  let A₁ := tameBoundaryJacobianRayEquiv cE₁ jE₁ DE₁ hE₁
  let A₂ := tameBoundaryJacobianRayEquiv cE₂ jE₂ DE₂ hE₂
  let B₁ := tameBoundaryJacobianRayEquiv cF₁ jF₁ DF₁ hF₁
  let B₂ := tameBoundaryJacobianRayEquiv cF₂ jF₂ DF₂ hF₂
  let ρE := constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  let ρF := constantCoverRayEquivOfMarked k κ F c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  let t₁ := constantCoverRayTransfer k κ E c₁ j₁ Ω₁ F hEF
  let t₂ := constantCoverRayTransfer k κ E c₂ j₂ Ω₂ F hEF
  have ha₁ : (B₁ (v₁ P)).val = t₁ (A₁ P).val :=
    constantCoverJacobianPointTransfer_artin k κ E F hEF c₁ j₁ Ω₁ DE₁ DF₁ hE₁ hF₁ P
  have ha₂ : (B₂ (v₂ (ψE P))).val = t₂ (A₂ (ψE P)).val :=
    constantCoverJacobianPointTransfer_artin k κ E F hEF c₂ j₂ Ω₂ DE₂ DF₂ hE₂ hF₂ (ψE P)
  have hE : (A₂ (ψE P)).val = ρE (A₁ P).val :=
    constantCoverJacobianEquivOfMarked_artin
      k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ DE₁ DE₂ hE₁ hE₂ P
  have hF : (B₂ (ψF (v₁ P))).val = ρF (B₁ (v₁ P)).val :=
    constantCoverJacobianEquivOfMarked_artin
      k κ F c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ DF₁ DF₂ hF₁ hF₂ (v₁ P)
  apply B₂.injective
  apply Subtype.ext
  calc
    (B₂ (ψF (v₁ P))).val = ρF (B₁ (v₁ P)).val := hF
    _ = ρF (t₁ (A₁ P).val) := congrArg ρF ha₁
    _ = t₂ (ρE (A₁ P).val) :=
      constantCoverRayEquivOfMarked_transfer
        k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ F hEF (A₁ P).val
    _ = t₂ (A₂ (ψE P)).val := congrArg t₂ hE.symm
    _ = (B₂ (v₂ (ψE P))).val := ha₂.symm

end NativeMarkedRayTransfer

end MarkedNativeConstantCovers

end EtaleFundamentalGroups.Tame
