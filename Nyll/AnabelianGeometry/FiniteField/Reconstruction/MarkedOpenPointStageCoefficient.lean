/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedOpenPointTower
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.NativeGeometricPointCorrespondence
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalOpenPointCoefficient

/-! # Coefficient equivariance of marked point stages -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve AlgebraicGeometry.GeneralizedJacobian
open FunctionField.RayClass LocalClassFieldTheory
open AnabelianGeometry.WeightFiltration AnabelianGeometry.FiniteField
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension
  Inertia.smoothOpenCurve AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C₁ X₁ C₂ X₂ : Scheme}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral X₁] [IsNormalIntegral X₁]
  [IsLocallyNoetherian X₁]
  [IsIntegral C₂] [IsNormalIntegral C₂] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsLocallyNoetherian X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [GeometricallyIntegral c₁] [GeometricallyConnected c₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  [GeometricallyIntegral c₂] [GeometricallyConnected c₂]
  (j₁ : X₁ ⟶ C₁) [IsOpenImmersion j₁] [GeometricallyConnected (j₁ ≫ c₁)]
  (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]

local notation "Ω₁" => SeparableClosure X₁.functionField

local notation "Ω₂" => SeparableClosure X₂.functionField

variable (sigma : Set ℕ)

variable
  (Φ : ArithmeticQuotient sigma
      (tameArithmeticProjection k κ c₁ j₁
        (Scheme.genericExtensionMorphism X₁ (SeparableClosure X₁.functionField))).toMonoidHom.ker
    ≃ₜ* ArithmeticQuotient sigma
      (tameArithmeticProjection k κ c₂ j₂
        (Scheme.genericExtensionMorphism X₂ (SeparableClosure X₂.functionField))).toMonoidHom.ker)

variable
  (hΦ :
    let t₁ := tameArithmeticProjection k κ c₁ j₁
      (Scheme.genericExtensionMorphism X₁ (SeparableClosure X₁.functionField))
    let t₂ := tameArithmeticProjection k κ c₂ j₂
      (Scheme.genericExtensionMorphism X₂ (SeparableClosure X₂.functionField))
    let Q₁ := ArithmeticQuotient sigma t₁.toMonoidHom.ker
    let Q₂ := ArithmeticQuotient sigma t₂.toMonoidHom.ker
    let p₁ : Q₁ →ₜ* Gal(κ/k) := MixedAbelianProSigma.arithmeticProjection sigma t₁
    let p₂ : Q₂ →ₜ* Gal(κ/k) := MixedAbelianProSigma.arithmeticProjection sigma t₂
    let e : Q₁ ≃* Q₂ := ContinuousMulEquiv.toMulEquiv Φ
    ∀ z : Q₁, p₂.toMonoidHom.toFun (e.toFun z) = p₁.toMonoidHom.toFun z)


local notation "T[" K "]" => Over.mk (Spec.algebraMap k K)
local notation "O₁" => Over.mk (j₁ ≫ c₁)
local notation "O₂" => Over.mk (j₂ ≫ c₂)


omit [GeometricallyIntegral c₁] [GeometricallyIntegral c₂] in
/-- The marked point map of a finite stage commutes with the actual
coefficient action, by injectivity of the target's Frobenius values. -/
theorem originalMarkedOpenPointFrobeniusAtStage_coefficient
    (E : IntermediateField k κ) [FiniteDimensional k E]
    (e : (T[E] ⟶ O₁) ≃ (T[E] ⟶ O₂))
    (he : OriginalMarkedOpenPointFrobeniusAtStage k κ c₁ c₂ j₁ j₂ sigma Φ hΦ E e) :
    let _ : Finite E := Module.finite_of_finite k
    ∀ (γ : Gal(κ/k)) (P : T[E] ⟶ O₁),
      e (originalPointCoefficientMap (γ.restrictNormal E) ≫ P) =
        originalPointCoefficientMap (γ.restrictNormal E) ≫ e P := by
  intro finiteE γ P
  let _ : IsAlgClosure E κ :=
    ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := k) E⟩
  let _ : IsSepClosure E κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  let _ : IsFiniteEtale (Spec.algebraMap k E) := constantField_specMap_isFiniteEtale k E
  let cE₁ := constantBaseChangeCompactificationStructure k E c₁
  let cE₂ := constantBaseChangeCompactificationStructure k E c₂
  let jE₁ := constantBaseChangeOpen k E c₁ j₁
  let jE₂ := constantBaseChangeOpen k E c₂ j₂
  let ZE₁ := constantBaseChangeCompactification k E (j₁ ≫ c₁)
  let ZE₂ := constantBaseChangeCompactification k E (j₂ ≫ c₂)
  let _ : Algebra E ZE₁.functionField := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
  let _ : Algebra E ZE₂.functionField := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
  let sE₁ := jacobianBoundaryStageFieldAlgebra k E c₁ j₁
  let sE₂ := jacobianBoundaryStageFieldAlgebra k E c₂ j₂
  let _ : Algebra (RatFunc E) ZE₁.functionField := sE₁.val
  let _ : Algebra (RatFunc E) ZE₂.functionField := sE₂.val
  let _ : IsScalarTower E (RatFunc E) ZE₁.functionField := sE₁.property.1
  let _ : IsScalarTower E (RatFunc E) ZE₂.functionField := sE₂.property.1
  let _ : FunctionField E ZE₁.functionField := sE₁.property.2.1
  let _ : FunctionField E ZE₂.functionField := sE₂.property.2.1
  let _ : HasPrincipalDivisors E ZE₁.functionField :=
    jacobianBoundaryStagePrincipalDivisors k E c₁ j₁
  let _ : HasPrincipalDivisors E ZE₂.functionField :=
    jacobianBoundaryStagePrincipalDivisors k E c₂ j₂
  let fE₁ (P : T[E] ⟶ O₁) :=
    rationalPointRayFrobenius cE₁ jE₁ (constantCoverRationalPointOfOriginal c₁ j₁ P)
  let fE₂ (Q : T[E] ⟶ O₂) :=
    rationalPointRayFrobenius cE₂ jE₂ (constantCoverRationalPointOfOriginal c₂ j₂ Q)
  let ρE := constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  let b₁ := constantCoverRationalPointOfOriginalEquiv (E := E) c₁ j₁
  let b₂ := constantCoverRationalPointOfOriginalEquiv (E := E) c₂ j₂
  let v := b₁.symm.trans (e.trans b₂)
  have hEval (Q : T[E] ⟶ O₁) : v (b₁ Q) = b₂ (e Q) := by
    change b₂ (e (b₁.symm (b₁ Q))) = b₂ (e Q)
    rw [b₁.symm_apply_apply]
  change (∀ Q, fE₂ (e Q) = ρE (fE₁ Q)) ∧ Function.Injective fE₂ at he
  have hNative (Q) : rationalPointRayFrobenius cE₂ jE₂ (v Q) =
      ρE (rationalPointRayFrobenius cE₁ jE₁ Q) := by
    obtain ⟨R, rfl⟩ := b₁.surjective Q
    rw [hEval]
    exact he.1 R
  have hinj : Function.Injective (fun Q => rationalPointRayFrobenius cE₂ jE₂ Q) := by
    intro Q R hQR
    obtain ⟨Q', rfl⟩ := b₂.surjective Q
    obtain ⟨R', rfl⟩ := b₂.surjective R
    exact congrArg b₂ (he.2 hQR)
  have hCoeff := constantCoverRayRationalPointEquiv_coefficient_of_frobenius
    k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ v hNative hinj γ (b₁ P)
  apply b₂.injective
  calc
    b₂ (e (originalPointCoefficientMap (γ.restrictNormal E) ≫ P)) =
        v (b₁ (originalPointCoefficientMap (γ.restrictNormal E) ≫ P)) := (hEval _).symm
    _ = v (constantCoverCoefficientRationalPoint k κ E c₁ j₁ (γ.restrictNormal E) (b₁ P)) :=
      congrArg v (constantCoverRationalPointOfOriginal_coefficient E c₁ j₁ (γ.restrictNormal E) P)
    _ = constantCoverCoefficientRationalPoint k κ E c₂ j₂ (γ.restrictNormal E) (v (b₁ P)) :=
      hCoeff
    _ = b₂ (originalPointCoefficientMap (γ.restrictNormal E) ≫ e P) := by
      rw [hEval]
      exact (constantCoverRationalPointOfOriginal_coefficient E c₂ j₂
        (γ.restrictNormal E) (e P)).symm

end EtaleFundamentalGroups.Tame
