/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalMarkedGeometricAbel
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.OpenPointTowerGluing
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantCoverPointFrobeniusTransfer
public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedRayTower

/-! # Compatibility of marked point bijections under finite constant extension -/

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


/-- A point map of the original opens realizes the marked Ray class map
on rational Frobenius at this coefficient field. -/
@[expose]
def OriginalMarkedOpenPointFrobeniusAtStage
    (E : IntermediateField k κ) [FiniteDimensional k E]
    (e : (T[E] ⟶ O₁) ≃ (T[E] ⟶ O₂)) : Prop :=
  let _ : Finite E := Module.finite_of_finite k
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
  (∀ P, fE₂ (e P) = ρE (fE₁ P)) ∧ Function.Injective fE₂

/-- The marked maps at two finite stages commute with the actual point
extension because transfer commutes with both marked Ray class maps. -/
theorem originalMarkedOpenPointFrobenius_compatible
    (E F : IntermediateField k κ) [FiniteDimensional k E] [FiniteDimensional k F]
    (hEF : E ≤ F)
    (eE : (T[E] ⟶ O₁) ≃ (T[E] ⟶ O₂))
    (eF : (T[F] ⟶ O₁) ≃ (T[F] ⟶ O₂))
    (hE : OriginalMarkedOpenPointFrobeniusAtStage k κ c₁ c₂ j₁ j₂ sigma Φ hΦ E eE)
    (hF : OriginalMarkedOpenPointFrobeniusAtStage k κ c₁ c₂ j₁ j₂ sigma Φ hΦ F eF)
    (P : T[E] ⟶ O₁) :
    eF (intermediateFieldPointInclusion hEF ≫ P) =
      intermediateFieldPointInclusion hEF ≫ eE P := by
  let _ : Finite E := Module.finite_of_finite k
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
  let _ : SMul E (RatFunc E) := (inferInstance : Algebra E (RatFunc E)).toSMul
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
  let _ : Finite F := Module.finite_of_finite k
  let _ : IsAlgClosure F κ :=
    ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := k) F⟩
  let _ : IsSepClosure F κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k F κ⟩
  let _ : IsFiniteEtale (Spec.algebraMap k F) := constantField_specMap_isFiniteEtale k F
  let cF₁ := constantBaseChangeCompactificationStructure k F c₁
  let cF₂ := constantBaseChangeCompactificationStructure k F c₂
  let jF₁ := constantBaseChangeOpen k F c₁ j₁
  let jF₂ := constantBaseChangeOpen k F c₂ j₂
  let ZF₁ := constantBaseChangeCompactification k F (j₁ ≫ c₁)
  let ZF₂ := constantBaseChangeCompactification k F (j₂ ≫ c₂)
  let _ : Algebra F ZF₁.functionField := (baseToFunctionField (jF₁ ≫ cF₁)).toAlgebra
  let _ : Algebra F ZF₂.functionField := (baseToFunctionField (jF₂ ≫ cF₂)).toAlgebra
  let _ : SMul F (RatFunc F) := (inferInstance : Algebra F (RatFunc F)).toSMul
  let sF₁ := jacobianBoundaryStageFieldAlgebra k F c₁ j₁
  let sF₂ := jacobianBoundaryStageFieldAlgebra k F c₂ j₂
  let _ : Algebra (RatFunc F) ZF₁.functionField := sF₁.val
  let _ : Algebra (RatFunc F) ZF₂.functionField := sF₂.val
  let _ : IsScalarTower F (RatFunc F) ZF₁.functionField := sF₁.property.1
  let _ : IsScalarTower F (RatFunc F) ZF₂.functionField := sF₂.property.1
  let _ : FunctionField F ZF₁.functionField := sF₁.property.2.1
  let _ : FunctionField F ZF₂.functionField := sF₂.property.2.1
  let _ : HasPrincipalDivisors F ZF₁.functionField :=
    jacobianBoundaryStagePrincipalDivisors k F c₁ j₁
  let _ : HasPrincipalDivisors F ZF₂.functionField :=
    jacobianBoundaryStagePrincipalDivisors k F c₂ j₂
  let fF₁ (P : T[F] ⟶ O₁) :=
    rationalPointRayFrobenius cF₁ jF₁ (constantCoverRationalPointOfOriginal c₁ j₁ P)
  let fF₂ (Q : T[F] ⟶ O₂) :=
    rationalPointRayFrobenius cF₂ jF₂ (constantCoverRationalPointOfOriginal c₂ j₂ Q)
  let ρF := constantCoverRayEquivOfMarked k κ F c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  let a := intermediateFieldPointInclusion hEF
  let t₁ := constantCoverRayTransfer k κ E c₁ j₁ Ω₁ F hEF
  let t₂ := constantCoverRayTransfer k κ E c₂ j₂ Ω₂ F hEF
  have hsep : Function.Injective fF₂ := hF.2
  have he : fE₂ (eE P) = ρE (fE₁ P) := hE.1 P
  have hf : fF₂ (eF (a ≫ P)) = ρF (fF₁ (a ≫ P)) := hF.1 (a ≫ P)
  have ht₁ : t₁ (fE₁ P) = fF₁ (a ≫ P) :=
    constantCoverRayTransfer_originalPointFrobenius k κ E c₁ j₁ F hEF Ω₁ P
  have ht₂ : t₂ (fE₂ (eE P)) = fF₂ (a ≫ eE P) :=
    constantCoverRayTransfer_originalPointFrobenius k κ E c₂ j₂ F hEF Ω₂ (eE P)
  have hcomm : ρF (t₁ (fE₁ P)) = t₂ (ρE (fE₁ P)) :=
    constantCoverRayEquivOfMarked_transfer k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
      F hEF (fE₁ P)
  apply hsep
  exact hf.trans ((congrArg ρF ht₁.symm).trans
    (hcomm.trans ((congrArg t₂ he.symm).trans ht₂)))

/-- The compatible finite Frobenius maps determine a unique point bijection
over the algebraic closure extending the chosen maps. -/
theorem existsUnique_originalMarkedOpenPointEquiv_of_frobeniusStages
    (B : IntermediateField k κ) [FiniteDimensional k B]
    (e : ∀ (E : IntermediateField k κ), FiniteDimensional k E → B ≤ E →
      (T[E] ⟶ O₁) ≃ (T[E] ⟶ O₂))
    (he : ∀ (E : IntermediateField k κ) (hE : FiniteDimensional k E) (hBE : B ≤ E),
      let _ : FiniteDimensional k E := hE
      OriginalMarkedOpenPointFrobeniusAtStage k κ c₁ c₂ j₁ j₂ sigma Φ hΦ E (e E hE hBE)) :
    ∃! u : (T[κ] ⟶ O₁) ≃ (T[κ] ⟶ O₂),
      ∀ (E : IntermediateField k κ) (hE : FiniteDimensional k E) (hBE : B ≤ E) (P : T[E] ⟶ O₁),
        u (intermediateFieldPointMap E ≫ P) = intermediateFieldPointMap E ≫ e E hE hBE P := by
  apply existsUnique_openPointEquiv_of_compatibleStages (j₁ ≫ c₁) (j₂ ≫ c₂) B e
  intro E F hE hF hBE hEF P
  let _ : FiniteDimensional k E := hE
  let _ : FiniteDimensional k F := hF
  exact originalMarkedOpenPointFrobenius_compatible k κ c₁ c₂ j₁ j₂ sigma Φ hΦ
    E F hEF (e E hE hBE) (e F hF (hBE.trans hEF))
      (he E hE hBE) (he F hF (hBE.trans hEF)) P

end EtaleFundamentalGroups.Tame
